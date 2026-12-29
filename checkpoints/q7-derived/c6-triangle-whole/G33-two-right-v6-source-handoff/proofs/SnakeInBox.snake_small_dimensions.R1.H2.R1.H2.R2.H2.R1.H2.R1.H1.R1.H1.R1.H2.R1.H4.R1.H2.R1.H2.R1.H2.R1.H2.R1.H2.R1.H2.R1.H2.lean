import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4a9127207d48c707e41cf23e81ce07308f4235528549c43080c2456e0c683100ba465f09a82691968659099926f07bc54f07c81f1070858d06fc1be06f058916201bb157c28507ac1e60d381b406c8260097c3490d1c1af0b902e3093c24d000c21c084c21208441a2067c19b0668199 else 0x1234d081220c731228cac32ad2d44aad2790cf033f0d58c4a0d60c4609f027b325827832401d807581d50750c3f30f41d330e8c394ba52d34aa92784b48640191066226452a849d856f15d057315a85671260499258d2b74a992740c948df0c983310cac3270b04275264027409c498b) else (if page < 3 then 0x49ecd472b64adf2b6cada2af8abb3490abc2b20d262b14ac639d4a063304a1232f8e7324a096f25b8972320496d320097031fce5b4bf12ef4b952d54af52ac4a3527a20ac82920948241fecd1020187fd3454d90343c80336c071d1c54cba1c68dae18e863531f06383630c791244cb2 else 0x11184450d0100b40090013fa0fe33f80f8d3e48f8f3e3930e4c3530b4c1d2ff4bcd2e84b652b049f8dcc3084c1f30793063028c082fe0bfb36ccdb22ff0e784c152ec4b5d2cd4ab8d9b2e60b972e592db361cb8e2e40b923650b8f364cb93365ce622c24b394c112fd4b592cc4af92ad)) else (if page < 6 then (if page < 5 then 0x399512c44ad1c73880e193860dd043250c847d4dc042d51e2367cd9c36751c440a102c3ff0cff34bcd3e34ecd3d32951cc46a8be92fb0bea45e4b7c2e00b7d2df90622ca8b272a8ca8d2a1c9f2261098744cd13044bc95b23b111944447d03f646ef1bc0f86186861b188461c111044a else 0x46a0c383d40f4b3cf0f1f3c60efd3bd0ed93a50e8539e4e6d398ce293768dc93698d543320c8230b0c162ff4bab2e50ac9265c90120e08071c7863b15344920d6c2f6089cf4c3d1cf443d0cf343c6d194464d1963c48f103c3cef745fd17e4928ec43b1515e47e1146451514445391e5) else (if page < 7 then 0x28889d027009a7267494d252094524f893b24c0923246c917244490522d48c1226c88921ec8631b3c6f41b286bd1ac40001a886951a2c60f182c606180062017e45ec17a45e1176c5d217245c216ec5a10f8c43810c842d1098453107440a0fdc3ef0f943da0f2c3920e0016705e8123 else (if page < 8 then 0x31e0c722200867217085b09b426b095425007441c307001b506c01a3067819803c00b7026809809b81c906900974d153444d093414cf4ee63a94ea13c9ce493c28e453bb8e3d35bcd6a333cbcc2fa0bc62ed0b702dacb672d84b782d6cb4a2cf0b112c14b0229b4a682970a5228fca2b else 0x39d08fd2400c5331488fe3144e5d2374e4238e8e3822cc8ac39dc8ab3984e5e22a8e3919a46663270db1199cdaf32685981654c5031385963638c4d35b8d5f3574db43658d8f35b4d5e35702f50bd0cbc0bc8c94324c235089822531f4c75088cc4030f818a0550d6704dccbd32d0c7e)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x460803e4900d22344523f4904b99487d204483909744e513844dd1d6493d11f492111d46d924548f923c48e90f2491923b48e505f417905d4170ff23fc51e347711d03214fa43e8d1c53e851ad30c91e447191ba415504a41250484138fbe3db0b003b90ede3b749932658c9f2650c9d else 0x206c6f533a4d16305cd173944ae034651a2069cb7a0c0c1e0200105323188e1235905a413c7e13bbcc772e28ae13a48b451f9802505f4a9c31d07dd3980ff83cf505b41807de47e4b2343c5013026d19f0d687cb41bd0e811400b0436035916380c4049417f209882a313c2863b44d09) else (if page < 12 then 0x329d3402e1133b2e18bf04ce8aa54ce4aa72cc5338258133725889fa4cd93334cc80263c54e2336b0d573324d0332a0bf22cc89fc38d8d594cf003447a0d0638500483198c6412742c90cb11ea44191e940bcf5708182070b782dc46e40720ccc3341864d1a11f03142b4cc200c08330 else 0x3af43573afceb739547200c4520d38acd0b1f34c6512700740038851213484c01984a8129800c024008e022401e003c97b07e88e723a88e5193c57d15e8578080820107f818e1be46fb189462700244573a60edb3b70e5338b8e2d3960858215cf3a4d20d813560d8231c133f318cc71)) else (if page < 15 then (if page < 14 then 0x2e207f718cc62c18b8aac2ac07f52aa50b042c901c42b917845550c442bd0c0407d19245e9157497d260463123643152582060a0327f44812808a0018c096b120096c25909683c58f3b2fcce263b54483118c47e11c048546210dc460d1841fc481e3b008111bf028420a06f138c8073 else 0x434d0841f44a8c422d17042307091c387104229126449d177423525e2ba46fe1c0c83220cc83420dd1541fe08352bacba242c5172450514242cd18a4215086406901e4374ed63890ed4430d0c243791992fd0b8c1fe4e27439119c469d23348d125648d52573264b362cd46312cdc632) else (if page < 16 then 0x307032e1c047002cad1c9426428d2a450ad3b28ec147bd1ee1e411bd44f4ddc2b586fd014cd302b60ade24810e52168aaa2b742950174caa0c58ad13f5c29911982fd11a48392b3432d372c33224a47e73734c2b0be01ed0bfd0333d3c4901f7cbaa41507d8304c70c3d21019408c805 else (if page < 17 then 0xeb431f342881548e0d98076c096318080a2108843187c06a0eb847f412c3d20c7847434a881a38d480811c4f2811bce342100bf534a0a04347833b20703210c8044801307f00a6d0ee1c5cffa2b4031d38c10e743a499c0a24ab700d870f41340500e90eb40a747d945307da1f8c46a else 0x4d241c624b81d90748a1625a4b4307701da41581ae4164eb31f9483607741c7415c1c407206011c601c507041ba07781973ad45fe06ac8220c4c1b620f0d8d350419c0c347e40c382e207a8ace2bbca9a27ccc5f1fd87f34148b7911347f21f803183e95061)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xd913754dd5375095431a0d001e720a03190c6c3582ffd3754dd4c0b4dd431f07a01c42ff537518ac80330bc81737b045f15d8b05420832318f81c30df431d4dd41c2206085215e0d3618d81d806b92314dd45bd2008e4908808da4dd42fc2360000187432400041d03660f3120301d7 else 0x4dd53754dd53754dd4d224dd4c444dd53754dd537536ecd5e11f90434dd53754dd431e4dd41d900c81d436c93754dd472721453754dd53754dd53754dd53754dd41c10c813754dd53754dd47f44dd4dbd4dd41d142041c04dd485a4dd53752b613754dd5375306807b4dd53754dd4b02) else (if page < 3 then 0x4dd537540753754dd537540713754dd5375380d3754dd53754dd53754dd53754dd53754dd48494dd53754dd4b922e7d3754dd53754dd53754dd53754dd53754dd53754dd53751fad3750d0c5974dd5375203463d19053751fe53754dd53754dd53754dd53754dd537520b13754dd4ac4 else 0x4dd53754dd53754dd53754dd53754dd48294dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53753a7d3754dd53754dd537520ed3754dd53754dd53750cfd3754dd53754dd53754dd53754dd53754dd53754dd457e4dd53754dd53754dd53754dd53754dd5375)) else (if page < 6 then (if page < 5 then 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd43924dd53754dd53754dd53754dd53754dd4da74dd537544e93754dd53754dd53754dd53754dd53754dd53754dd537512753754dd50864dd483c4dd53754dd5375 else 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd43264dd53754dd537535913754dd53754dd53754dd5375) else (if page < 7 then 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53753b649444dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd432541d93750fa93754dd53754dd53754dd4b5c4dd53754dd53754dd5375 else (if page < 8 then 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375 else 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd4b074dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375 else 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375) else (if page < 12 then 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375 else 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375)) else (if page < 15 then (if page < 14 then 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd537506d53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375 else 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd4fae4dd53754dd5375) else (if page < 16 then 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375 else (if page < 17 then 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375 else 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x25211f9484465006801c00c00520260120022500a803400e00600290130092500a803400e00600290130023380bc04e007ce037017809f7017809c00fb80a404e007ce02f014809f501680a404b1f08cc7c2231e04f00f804001f00d005801d1e04f017804001f00d005801d1e04f017807c02000f806802d1e04f017807c02000f806801d1e04f017807c02000f805801d7403a015006db01d807c0376c03e01b005f601f00d802ed807c03a01bec03e01d00dfc03a01b005c642231804c00e004001900b00500111804c016007002000c80580291804c016007002000c80580111804c016007002000c80500115c06e017003d701b807c02f5c03e017003ee01f00b801f700c805c00f5c03e01900bee01f00c805fe01900b801f500e806402b1004801400600200088038019100480140060020008803801110048014006002000880300113c05e01f007cf017803c00f3c03e00f003cf00f803c0177807c01e00b9e02f008803e7807c02200f9e011007801e6807402200db403a011006cd0088034017d0088034017080440120050010004801800924052019004c9014804401324032011004d20190088026480a4012007a4032009003c9008802400f48044012007c8044012007,0xe520e3c0e260dc20d5e0cfa0ccc0c9e0c710c440c160be90bd30bbd0b590af50a910a2d09c9099b096d093f091208e408b7088b0875081107ad074906e506b70689065b062e060105d305a6057a054d04e90485042103f303c503970369033c030e02e002b202840257022901fd0199016b013d010f00e200b400870059002c0000) else (0x30814409e011e2061028813e8813c092011c205102781268813c09a011e205102781370814409e04da784be9e11fa784469c06e02f014009e04a023003a9c0ce03701780a004f025003b3c09e047007e781bc09e047cf028813c01f9e051027811f5813c09600bb604f025802f5816c09e04b9e04d025802f5813c09a04bc7033811c00f9c09e047003d7027811c00f8e049023801f1c0ce049023e3815c0920479e049023801f3813c092047ae04f024811e8213ba084be8211fa084467612f9d02e807c03c01d80c805401a9d02e80f403e01e00ec05401af603b015806fd01d80cc0573708fcdc2233605b00f8070037019009802d3605b01d807c03801b80c802d3605b01d807c03801b809802dd407a03500afa0350198056640b203900d8068033011004a640b203900e8068033011004b101780b40532f094cbc23f2f088cb815c03e01800bc0540260074b815c06e01f00c005e02a0134b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260074b815c06e01f00bc0540260074b015806c01e00c005a0240066b01780ac017ac07602f015f602f015802ef01680ac017d80bc05a02b,0xdaa0d7c0d4e0d200cf20cc40c960c680c520c3c0c260bc20b5e0b2f0b000ad10aa20a740a460a1809ea09bc098d095f0931090208d308a408760848081a080407ee07d807c207ac074806e406b606890673065d05f905950531050304d60472040e03e103cb03b5039f033b02d70273020f01ab014700e300b50087005a002d0000)) else (if page < 3 then (0xb88446e00f004001c40dc06c0340142e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3f81bc09e02fde06b02780bff81bc0d604fe206f02780bff81c40de02ffe071037813f881bc0ce02fe206f03580bff81c40de06be206d02680b7e81c40da04de206d03580b7881b40d604dfa07103681aed00e803c01a40cc06402400a3c81a4092029e206902480a7c81c40d2029f207103481274819c092029f20690338127881a40ce029e20690338127c81c40d2067b0853ec2141b084dec212fb084a6c211fb08466c2111b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020be057027807ff817c0ae04ffe06102f807f0817c09e01ffe06102f813ff81840be057c205f02b813f0817c0b601ffe06102f816fe81840ba01dc205d0268077e81840ba04dc205d02d8077e81840ba05bf206102c806708164092019f206102c8127081640ae019f206102c815f081640ae049e20610288047881840a204d,0xcc40cae0c4a0be60b820b1e0aba0a8c0a5e0a300a0209d409a60978094a091c08ee08c008920864083607d207a407760748071a06ec06be069006620634061e060805f205dc05c605b0059a0584052004bc045803f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0x3401600a00488238110010d0058028012208c0440042b813c090047822810c00ecf057827c11f9e0af048823f3c13e091047e682b413a08dcd056824411b9a09d048823684132091044e482a4122089c904c8244113520990488226fe17dbf85e6fe171bf8586fe14fbf8506fe137bf84befe11fbf8446fc0fe04001fc0f4076037017afc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa161be03f010007d03d01d00d803cbe03f010007d03d01b00b803cfe07b02d80eff81ec0d603bfe07b035816fe81ec0d605bfe07d03d80eff81f40f606bbc8586f213bbc84bef212dbc847ef00f804001e40ec0740340162f00f804001e40ec07402c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e2ee133bb03d80fc07803b81c80cc056ee06702b80dff81dc0ae037fe07703380dff81dc0ce057f207702b80dfc81dc0ce057fe07903b80dff81e40ee057fe07903b819ee80f403e01d40e406402a00d3e81e40ea035b88586e214fb884bee212db884a6e211f,0xc620c0c0bb60b600b310b020ad30aa40a750a460a1709e809b9098a0974095e09480932091c090608f008da08c408ae084a07e60782071e070806a40640061205e405b60588055a052c0516050004ea04d404be045a03f60392032e031802b402860258022a01fc01ce01a001720144011600b20084006e00580042002c00160000))) else (if page < 6 then (if page < 5 then (0x3e01d20e60720320150068f9074839c153e20e907382a7c41d20e7064c001c20de06e03601a00608003841bc0dc06802800c10007083781b00d00500183f81c00df06d035813c05eff06f833c13fc20df067827ffc1c20df067fe03801ba0da06a03300b9c20dd0668277f41c20dd066fc03801b20d606a03200b1c00d906b035019009802c7c03641ac0d406402600b1f20e106c83274419e0c9048e8833c19a091ee06f034019e0ca063023bb81bc0d0067832811c04eef067823c09fde0df067813f7c19e0cb027ef834419e04fec06e034019a0ca0460133ac19e0cd065f3833c1920c7be05e02ec1640aa04d00ebe817c0bc05d82c813403afa05e02ec1640aa04d00ebfc1ee0bf05bdf02e016e0b2053025806dec0be05c02dc16409601b7b02e016e0b2053025806dec0be05b82c814c09601b7a02f01700b50590290129e80bc05c02d416409401a7a02e016a0b20520250069dc0be05802bc1540a60177702f81600af055023805ddc0be05802bc14c08e0177602f01600ad0550230059740ae05602ac14408a0157502e815c0ab0510228055d60bb05782afac15e0ad055dd82bc15a0abe805c02c01520a604400a39816c0a8053828810c026e705b82bc14fce0af054829f7817c09f04d025811c01edc05e028013a09a04a0232f014009d04d025011801cdc05e02741340940460073601700a004c8258128088b8050026412c09404400636014009904b0250110018d805c028013209604a00636017009904b0250110018d0058024411c08c0440043401600a00488238118010,0x120211ac117d114e111f10c81071101a0fc40f950f660f370ee10eb20e830e2d0dd70d810d520d230cf40c9e0c480c190bea0bbb0b8c0b360b070ad80a820a2c09d609a7095108fb08a5084f07f907a3074d06f706a1064b05f5059f0549051a04eb04bc0466041003e103b2035c030602b0025a020401ae0158010200ac00560000) else (0x38e0c6e3811a02081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e1030ef817f740bbb2059d1028e68137240937e03fbd01edd80eee40736e037af017d580ae9c04f420219f00fce8076640332601391008c7803e3401b120098083f81f80f807803801010007f83e81ec0ee05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07e8003f41f40f407602f00f9fc0fb07903a81b40ba03d7f83ec1d60bbfd07d83ac177fe0fd07d82ee000f907b03d01d00b803c4001f20f607403601700788003e41e80e806c02e00f1f00f707903981ac0b603b7f83dc1ce0b7f907b839c16ffe0f907b839fc41dc0ec07403401600708003c41dc0e806802c00e1fe0ef07382bffc1de0e7067fe83b419a0adf1076833415bda0eb06682b7f41da0eb056f883b41d60cd,0x9aa0994097e09680953093e0929091408ff08ea08d508c008ab08960881086c08570842082d0818080307ee07d907c407af079a07850770075b07460731071c070706f206dd06c806b3069e06890674061d05c6056f051804c1046b043c040d03de0387033002d902830254022501f601a00149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x16c0ae04980d805d5809303280b2b01260550165b02b01260360165702b012602e0167e02a012607c0147c02a012607801454024c0e6028f0054024c0e0028a804981940515009302a80a2e815009301d00a2d815009301b00a2d015009301a00a2b815009301700a2b015009301600a3e0126078011f2824c0479c093027008ed8126036011d7024c05c023a804980a0047e009c04981c0039ca09c04980727012606500e4e024c0aa01cba04e024c07401cb604e024c06c01cae04e024c05c01cac04e024c05801ca804e024c05001cfc04c024c0f8018f804c024c0f00189804981cc031e009804981c0031ca09804980626012606500c4c024c0aa018ce04c024c09c018ba04c024c074018b604c024c06c018ae04c024c05c018ac04c024c058018a804c024c05001898049808c031380980498070031f00ae04801e005c010fc04982400f8010f804982400f00109304801cc021e009304801c0021ca09304800424c1200650084982400aa010ba0498240074010b6049824006c010ae049824005c010ac0498240058010a804982400500109c0498240038010980498240030010f804981e000bca093002db024c06c005,0xda10d650d360d070ccb0c8f0c530c170be80bac0b7d0b4e0b120ad60a9a0a5e0a2209f309d109a209730944091508d908aa087b084c081007d40798075c072006e406a80679063d060e05df05b00574053804fc04c004840448041903dd03940358031c02ed02b102820253022401e801ac0170013400f800bc00800051002f0000) else (if page < 8 then (0x2a8126681273011d60239c0472808e5806c0175806c0172c01a00bd80340171c04e0078e017003ce017003c7007801ee00f003c7004801ee009003f802400f28016a005d002c80163005c6007b003f002f16381f02377ec4358eb034ee5e325fe024c0f8073fc078024c0f8070f8078024c0f0070fc072824c0f9f809303e0197e01ca09303c7c024c0f0065e504981cfc0126070032fc024c0f0055f004981c00ab9c09302a813bc017409303800eb9417409301d5d024c0ca03aba0498154075f80b604981f006df00b604981e006d6c09303980dbc016c09303800db9416c09301b5b024c0ca036b6049815406d740b604980e806d6809303280d2e816809301d00d2d816809301b00d3f015c09303e00bbe015c09303c00bbc015c09303800bab812606501757024c0aa02eba057024c07402e,0x9a60992097e096b095809450932091108f108d008b10890086f084f082e080f07ee07cf07b1079e078c077b076a0757074407330723070b06f306db06c306ab067c0640060405d505a605770548052604f704c80499046a042e03ff03d003a10365032902fa02be028f0260023101f501c6018a014e011200d6009a006b003c0000) else (0x1ec0da06bce047013f7033809fb819c08fbc0ce047d2067013e9033811fb81a40cf9404bd40cbb40cba40cbcc047ac047cc0d79c047cc0cfac0cf94047ac0cbec0b601bb604b00dfb02d812fd817c0b7740b601bf605d02ddd02d812fb815c02f5c08e017ee057023df02b811ec815c02fdc0b2057b2057023f502add02ad902af302df302bdb02bf302adb02ad702aed0268036e813401bb40ba04d9a04b006ed026812ee81340974a06501a80b404c025802b4812401364092009d2059024d902881264811c013a4092047b2049023d180cc056027012008e006ca005ca0559a005ca04daa04dca049,0x74d072c070b06ea06c906a80687066606450631061d060905f505e105cd05b905a50591057d056905550534051304f204d104b0048f046e044d042c040b03ea03c903a803870373035f034b03370323030f02fb02e702d302b202910270024f022e020d01b60195017401530132011100f000cf007800640050003c002800140000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x2000f907283601712e05701c80dc06401f00ec06e030017808802400e0026c4072f1c0ce04fe3815c09fa70ce60e5e80717075039af00f804001e40ec06501c7f03f01f60f2075036bf01f00f507903901a9fc0f807b83c81cc0d6fa05f02ec1640aa04d7d83ac157de0eb055f683ac157da0eb065fd83b41d7ee0e7053fb83bc1cfd20e7053f4839c18fee0e9073fa8397b41cbd20e5f207503981c80a2eb073f583979c1cbe6093db049eb824f54127da0cd046ee833411bda0dd066ee834419bda0cd065f503681980cb045012ba4192089d90648227a41b20c9c90638227a41920c7e606b032018e086023728337941939a0c9b3049cd824e5c1272a093a3049c9822e4c10fcc067ec0e7dc0e7d40e7ac09602bf606b015fb035812f681ac057b40d604b,0x92e08f1083f0827080407e107bc078a073306ea06a10658060f05ed05cb05a9058705650543052104ff04dd04bb04a60491047c0440042b0416040103ec03d703c203ad038b036903470325030302ba0298027602540232021001c701b2019d01880173015e01490134011f010a00f500e100cd00b900a500840063004200210000) else (0x1fc0e004001fc0f406e03081780b805801f008362027012601cf004981c009db1412606102f813f6285f812608003f81e80dc04f01f6ee04981840be04fd34065d38170078033019008003e81e40e206e02800c37817c09f0007f83e81dc0de05f44012005001800a4040011007001ffc1ce0be05c02dc126036880240092047018008002200ece049801f62824c0be04f00ff502b81580ab049f802a00e206e03601a00a003801800a404c0249b01cc07c03801b809b1002f017009301680a404bca0ce049df02e016e0a6049e782f814009300f6c504981cf881440937e07f02000fe06e02b813c07c037b802000e206e03280c2b812607f03881bf9c17c09302700db2c12601e9303501980aa00a003001362035000bb1015c09301771c09e0499e049807bf81bc0cf00078839019e0be05802bc12608efe04981fbc41de0e4067824f771b141279e0be050027c12601ee3839c19ff80e405e02d414809301a7f83c81de0e4067828b7c19e08ff002c001fe0fd075837819e0bede04f007df028013e093047007bd817c0b805b82c812de40ef072033c15e0a2cf06682c014009d0488238021b40d6048004000b0007083781b00d00505f027803ff810007f03701840bc05702800f8040017da06b0260030005da06b02d806c005d38673002d8010006102f01600a0020b002000c205e02e01400419c0ae0478801400600200088038019e00e503869c07281840a204f,0x108d0ff60fc40f950f560ee30ea40e8c0df20dd10d870d160cc00c5c0c3a0bfb0bbf0b280ade0a850a630a2709eb09c609a5093408ea08ae0872085007fa07d507a30780075e073d06cc06aa066e0649060005dd0587053e051c050b04b40493044a040103b80355031902cf02ae022401e801ac0187013000d900b80061003f0000)) else (if page < 12 then (0x1a70ce60cc02669a339e4a31082d806d928c4792016c036c9462105d00eb2418871117e415c02ec445fbc400ae0176222fc82d0069880bf37e8ba20a80145fa2e9df805400a2fd174415802cbf05d1b50581b4c57fafc08a043002800c004ed60f803c6ef07001837603680b5ac41ac0d402b015362035019c0540276b034d833809da6819804cc900ba01d62005a00d2fc02b0059c58dda0e40326c434d83500a99c8c9355011400a00271819dc60274001fa0e106f034019a0a00306402a013c098048011004802200f00269a02601234e0394098048fe07d03d81980c805602a00880252c03d81ac07803001680325c06e01f00c005e0260077883901a80d1067d602a014bc80e106a034419fc80d4068833c123d60cf0658320144086c805402401120860046402a013008904300233015809c04682280199809c048023411400ce406a03301917e07f02000fe06403081640ae054027813007c0220027f02000fe07a02f013c07c03b01800bc05a00e9701fc09e03e01d80c005e02d0075c028013209304400636283681ac07f02f813ec00e004001840bc05c02780800233c08003081780ae05001f008003e0190075c01e00cf04001c40ca04f0185f810007f039817807dc008003081780a004902380c00400110077802b810007103701b00a003e01800bc05400e,0xf5d0f2b0f130ee10ec90ea40e720e5a0e280e100deb0db90da10d6f0d570d320d000ce80cd00cb80c6c0c470c220bfd0bbe0b7f0b4d0b280b030ade0ab90a870a550a3d0a0b09f509df097b08ff08da08a8083907e2078b074f072d06f106b5066c062305da059105480519046703d0035f031602ca025901cf016b012100970000) else (0x10007883ac1c80d406783341600709e04b007c001e20ee07603901a80cf05801c2000fd07903c41c80d406782c0144070e80717035019b2403c81dc0e406782f816003a01b00b804401e8f017807c02000f805801dbb8d8a0da06b74238183900d40660326f028813f78140093047007b4e19cc098048e406a03301900b405602a0088025c80d406603201500980480110013901a80cc06401100480140060025a40e406a03301900454b03901a80cc06401151c0e406a0330190045c80c805a02b015009804800900129607202d01580a80129981c80b405602a004b2015009804801100480140060025d40c8054026012000969032015009804800252c0c8054026012000969011004801400600242404401200500180091f07501e80dc06c0358128055cc0c803b01b80d006702c01400920460130022c20e603b01b80d0067023009afe0e603b01b80d0067023009a5e0e603b01b80d0067023009ac20da03d01780b805b025006ac20d603b01780b0057023005a6e0d603b01780b0057023005a3e0d603b01780b0057023005ae20c803401600a00490230022c20c803401600a00490230022520c803401600a0049023002222086023009802c00e004001ed415fc13801cb4c09c00e5a82bf8260031698130018b00090045021802000a0030012bf1554120010e820f207801c80e1da8e820f203974307901cba11c5c1d40e6035019ba11c0c1d40e40350193a11c0c1cc0e40330193a01c5c1cc066ba45a9051008ae8169c144022ed60fc03e76a3a1ec506d03580b4056d620da06a01680a9bb81b40d602d015b4e19cc190048d3865fd380cc0640130091a68190048,0x13051294127312021184115210b81061102f0fe30fc20f860f540ee50e760e070dbd0d730d290cba0c700c260bb70b6d0b230ad90a8f0a4509e1094a08e60882081e07ba075606f2068e062a05c6056204fe04cc04a70475045003ea03b803790347032202d6028a023e020c01da01a80183016b012c00ed00ae007c006400250000))) else (if page < 15 then (if page < 14 then (0x3c80e406ff80dc03fe40720198403e019c202100cfe03b017ff01f80bff017807f880c405f7a0ad04ede82ec13b4209d048d0827c13b7e0bb05bdf82ec15f7e0bb04ff0828413bc20a104ff082841230007f83f41ca0bbff05f82dffc17e0af8083fc1f30107f83f7fc17e0bb8083fc1c3fe0bf04fc041fe0f1a0020007c03c01c00c0041f407a02dc405e02dc405a011f407602de2031016f202900cf2037014e2029008f901c80a7101680a7880c40530207d03cc081fc0fbf407a03b8103e8186040fa071c405e0118403a011c2021008c201f008f10188046020b9b9050de82e6fc1738404201fb001f40c205c02d814009e020f107703b01c20cf05801c3c00e206c03081780b805002780bc0411e04f01780b604f017808003e01d88014005e02000880380196003881840bc05c02800837013a09a04a0230039c0c1e40ea07303900c9d00d360e406a031c0e406603201580a804c024011c044004,0xaf20ad10ab10a900a700a4f0a2f0a0e09ee09cd09ab0989096709450923090108df08bd089b0879083c081a07f807d507b20790076d074b072806d106b0069006700650062f060f05ef05cf05ae058e056d054b0529050804e604c404a40484046304430422040c03f703e203cd03ac034802f20275020401ad0156010d00c10000) else (0x3fc1c80e106e035019e0a0e106f03701ac0d40680320140098e1067827c134096047007bb81ce0be05782a411c02eb905a8266e416e0b5b905b8267d0168077d01d8077e80f403b720a904cdc82dc153f20b9054fc82e416ff20b904cc041fa0f9e40630807c03b8404201dc4043c8087d010c08086fc16e0affc07601ffc043f80c7f01cde82d413b7a0bb05ade82d415b7a0bb056fe82f413bfa0bd05dd082741334209f04cd082641234209f048de8286040fe071810388186040f2071bf05b827efc15e09fbf050df82f7f80fc077fc07e037fe03f00fc081fc0c301050c0417b0105fc041e20e18083e41c30107c83c6020fd070c041fa0f1cf065813c097f407a035f4076035e406a019bc03e010007d03c81d80b0035e406e019,0x8ea0894082407ce077807560734071206f206d206b1068f066d064b0629060705e405d105b10590057d056a055705420520050004ed04da04c704a504830461043f041d03fb03d903b703950373035e033c031a02f802d602b4029f028a026902480227020501ef01d901c301a0017d015a0137011400e500c400a4008400200000)) else (if page < 16 then (0x17e07f02000fe079033817807dfc07f03d01c40dc05e017809801d6003f818409e04d01000772405001740b604000e006002000ee2008083d016409401a71c1ce0c9ff07582ec1640af04d4f01780b803b010007c03a00e0064001fe0f207583781ac0d406782bc11c02efc06e83681a80cc04e4001fe0f207883a81ce0e406b035019e0cc0384001ca0cf05801c3fc1f40f807903c41cc0de06b033e000ff07e83ac1c20dc06a033e000f2070833c126091027807b8e0cf064c001e20eb06a033c1600addde10107581c80e00640305c01e007903881b80ce0500185800e2061028013c09a02000f8076bf024c09e02f00780134019e0c906382c0140091027f410b804041e407e037019c0a0030e8217008003c81e00eb06f033c17c07203701a00a0030c900b901b00a2000f207883901a80cf06482c01520a2d385a7072808ba097e8ba20f207583901a80cf06481c806202fe8217007903c010007203701a00a0030c900be05e02c813406e028013c05e02601000440195f81200100026c406a013809b1e04f017805e02000f806801dd08e06170078039010007103601900a004f01878833c14009104702322005002780bc0400110064001fc0f206a01fc0e404f01800b403a0118f01fc0b604f00f807402200e8003f81e40a002780c005a01d008dfa2d383b817c0af055023805c0280115c01e007f038819c0a00490184b80fe06e01800bc04c00ebf03f80fe073037017a5c07f03700c005e02a00769c08003c41dc0e406a034019807002600a3781760a004f826812c01ebf03f80fe07a03b01b80bd9201740b601fc400a0029010006402200e88014009e02900f80440111002800b403a0110074001c20de06c033c123dac1fc0f8040dc01e008003f81c40d804f008e782e413e09300f5c02d01500a0049824007362093af049824403d7e07f01fc0ec06e02f00f7c010007d03d01c40dc06b02e014006001dff07d03d81dc0de03f568274126091ee06782f815e0aa048df80fe07603701840bc01f,0x171916b5164515ee157b152f150c14c3145313c8137f12e712aa123a11d61172114f10f8109f103b0fca0f7e0f1b0ea80df40dc20d440d120c780bf80b510b1f0aed0a8909ef09a6094f08c4086007ef076f070b06b4066a06130586053004d904a7045003f903af0365033302cf0293023d022801f901a2011800cf00a000570000) else (if page < 17 then (0x5a6072035019e0b0050024411c0610108042f011e04f02000f207403401780b0057010007c01da680c2051027f002000c205e02c014007c03c01c00c0041d00e060e4e2e10007903a01cc0d805c01fc0ee057e3815c00f55011408600267306d015c098048e006b033c0ac04d0110083901ac0cf02b0134045e40e406b033c0ac04d01170832414009904b0250122018b5010007903a41c20d0067832416009604a0084030004e006482e012609001080438019e0c90498084023fa0e104e824ffc13a09303e00e80580108f01780b603b010007c01d0007903901ac0cf02b0134044020008f4038b81fc0de04fe060fc07903c01c808003081780a004f02680c0041da8e060f20720193c81c80e006d035819e0a202d015809a0220107f03881b00b4056027813404401f008f4107e03c812607ce2061027813405e02000f8047b51c0c1e40e60720192700ac04d0115f81fc08003f81b80bc05b01df4238b83a81cc071037813ee007f038813c09a02de8470307201c40de064027f4238185c029c0e404001c40bc05002781340940300075800e206102d813c09a020b883f810007f03701780b602000f803ac20fe04001fc0dc05e02d808003e00ed006782c013e0910440042bf024c09e0110078012c007103081700a004f010007f3c12008003881b00a004f02580c00400110064001fe0f607903901bc0cf05f028ac008003081780b805000ef903c41c80de06a033c1940c6051023b8185c01fc0f007202000e206c032014009e0308f02780bc03b010007c03a00ee060f207803900e00648003c81e20e406a033c1920ad0514001e40f107403901a80cf058028b1117441dc0bb04700b80591004801c40a002000880380197e07f02000fe07a02f013c05f5f822008a04301c40a0047010007c02200c0027f02000fe06e02f01700b604a01f00ec03bfe0e104f824ebf022810c04f00f803c009fe0cf049818003c0108003c41d80e406a033c1260708803fc19e093038814009e02000880333c176093048807a000ff07e83b01d60dc056ff833c12609100f7f833c14009300f4001fc0f206a01fc0e406402780b403a011,0x188317f61751171f1695167015f015cd159b155c150614bd14671404135012fa12b11282122c11d511571118107110320f9b0f1f0ee00e7e0e320e030d9f0d460cfc0ca30bef0b980b1a0a9c0a4609fa099608ff088e083707ba072006bc067005ff058e053504d1046d03d30349031a02c1027802140196015a010300c7008b0000) else (0x2000fe079035016c09c04982400fe072032013c06c02d8003f81f00d005f82d81580a804e024c12008c04001780a004f01c00dc04001f003c001fc0ac0540270126090039013c051f80f806802fc16c0b405702b015009c04982300d8068030813c098007fc07c034017e0b405702b015009c04982300d8068030813c06e007fc05a02b813809304001e40d806101f00e006002eae056024c062029fc07c02d81680ae05602a013809304001b00d006102600da000f105b824c0e0061003c982400c2051027801fa41ce0be05b824ff01f00e405d02d015c0ac04e026012606102f0140090038010007c01c007fc07003741980938003fc1e20cf05f02e016e0930384001f00ee07683a41c80cf05b824c03d9e0b704981840430007c824c0e0061003c781fc0f0072038012608003801780a002000f801ffc1f20b7049e9a072024c0c205900c801ec00f007202e0126070030808000fe00d805c027412607000c6ee34d024c0c205d02c80774d03c017609303801840bc03700f001ff81e00e404981c00c203b01b805c00f1e030817809e03e00f805800f26081030801ef016009e03e01c008003e019004001e000f907883b819e09303840019e09804981f00e0018b0047813a09303081780ac050010005801c007b001840bc0550280082e8058023c09e04981840bc05b028008804001600773024c1200660260120020007b604e026012606102c80d8045f009804981840b2057e06160070033c14209303901840bc058028578284130093008802400fb1423c09302780dc04001f00b003bfc19e0be057824c03db1423c09302780f804001f00b003ad40280130093026806002200dce6110049815009e030010004401c008d8a0eb06682bc126091038819809c030e383fc1d60cd04982440e2031e3839819a0ae04980bbb01d60bb05802b411802cce609302a0130091b14ce609303f81c40dc06802b015009803b018007eb810007f03b01b809e03e01800bc04c01fb705782a4127b1016c09301b72033c15e0a00498244118010e406782bc14009c049823004201fcf057828012601ed8a11e049813c07602000f806801d980ac0480234115b80bc0500274134094,0x190a1858174b16cd15e81510146c14301372131b12d2129611a4116810f71079103d0ff30f4e0f1f0ec60e550dff0da60d260ca90c450c160b9a0b430aec0a540a0a09630900089d085407c7077106fe06b5064205dc055c04dc0478042e03d8039902f202680239020701a4013400f8008500490000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1146 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4937 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x14004000000100000004000001009000080040010000080000040200000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4938 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4938 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4938 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4938 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4938 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4938 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4938 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4938 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4938 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4938 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4938 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4938 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4938 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4938 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4938 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4938 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4938 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 58, refAt (1088+i.val)<4938 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1146) : refAt i<4938 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_9 : i<576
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
        · by_cases he7_8 : i<512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
  · by_cases he9_13 : i<832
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
    · by_cases he13_15 : i<960
      · by_cases he13_14 : i<896
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<4938, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1146) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4938, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1146
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e1018fc009c063f0125018fc0da4063f003d018fc0c7c0ce5036981cf80da60d6a0878818fc22fc063f0125018fc2384063f0139018fc142c063f08b5018fc1424063f00b1018fc0f34063f02bb018fc00f4063f06b9018fc01bc063f06b7018fc02a4063f055d018fc0c7c06d3031701b4c0c8406d3043f01b4c042c06d30111032d40d96004e0365809280d960586036582b280d960f1e0365826280d96092e0365815c80d960dd20365839b80d9604260365801e80d960ce60365803480d9600fe0365805880d9606ca0369835c80da600de0369805480da606d204d781598135e000e04d781018135e067e04d782948135e032a04d78416814da06d302b901b4c1e3c06d3049301b4c167406d3007701b4c080c06d301f7047340d9606e6036581b280da606860369819480da60dfe0369808780da60066004881b1c12fc06c7078f01b1c1fa406c705a901b1c14d406c7028f01b1c131406c7049701b1c1f3406c7027b01b1c165c06c7067f0266408260aca020983c7808260fd20209846980826097e020982d4808260a6a0209814780826092e02098262808260cf20209833d8082611c60209804f8082609ae020982aa808260d26020981748082605ca0209845f8082605c20209824f8082609360209824c8082609860209824980826093a02098355808260b2e0209813f8082605ae0209833f80826050e0209825c808260a5e0209826a808260b720209809280826004e020983c880826041a0209810480d8e0566036382ce80d8e0b3e0363815e80d8e0572036383dd80d8e040e0363844580d8e0a520363816680d8e0d2e036383bb80d8e0ac20363825a80d8e105a0363844080d8e0a6e0363827780d8e11ca0363827480d8e007a0363833980d8e00fe0363804d80d8e06c603698037801da06c704b501b1c0d8406c7036301b4c164406d1020983c7808260e120209836180822041b04bf0106c1304041b02db013140826004e02098092808260d260209845f80826041a0209843c80826007a0209833980826017e0209809c808260a1602098104822260d6e088981b08222606ea08898360822260d8a06c6843cc0d9c10f306b7018841e460f1e0791826281e46092e0791837881e460e3e0791837e81e460a6e079181bf81e46105a07918294814e20d5704d70355c15940d5705550355c0b940d5704bf0355c16a40d57078f0355c13140d57049f0355c125c0d57049d0355c1f840d5704ad0355c09e40d5704b10355c20840d5705b90355c13340d5704e30355c137c0d5704e90355c08340d57059b0355c1b0c0d5707090355c1aac0f23074f03c8c1bf4072506ab809281aae0d2606ab845f81aae05c206ab835b81aae062606ab819081aae061a06ab810481aae0d5607918359821e20d6f0027035bc000c0d6f06b703c8c1e740f23006703c8c01f40f23067303c8c0f9c00ed0209824d8082609320209818f80826021e0209810480c1a0e1302b900fe41b0e0f1e06c3807f81b0e03fa08e082cdc15940b3707e102cdc16e40b37002702cdc04940b3702d502cdc1a4c0b3708bf02cdc178c0b37036b02cdc0d9c0b37037502cdc17a40b37003d02cdc1bf40b3705f302cdc19cc0b3705bf02cdc04e40b37089502cdc03cc0b3701150284408360936020d824c80836059a020d83a480836041a059b81098166e0d72059b837f80dca09af0565026bc155409af0693026bc12fc09af05a9026bc14d409af08bf026bc0b8409af078f026bc131409af049b026bc126409af0497026bc125409af049d026bc130409af02b5026bc12f409af0597026bc236c09af07e1026bc1f3409af04ad026bc09e409af04b1026bc208409af05b9026bc133409af0883026bc166c09af0125026bc009c09af04e3026bc137c09af02b9026bc1e0c09af01ff026bc220409af0529026bc1a5c09af02d1026bc1f9c09af020d026bc14dc09af071f026bc084c09af003d026bc19cc09af00bf026bc12d409af06c7026bc1ae409af06ff01b9412d611ce04b581b0812d60d8603628109c0494042706930109c0e7c042703670109c0cbc042706b50109c043c04270007045e4027e11c6009f82b28027e0f1e009f83f48027e0a6a009f825f8027e0cf6009f81748027e0b52009f81478027e05ca009f824b8027e098a009f833c8027e11a6009f81708027e0936009f824c8027e092a009f824e8027e0d2a009f83928027e0e4e009f81098027e0b2e009f846d8027e0fc2009f83e68027e095a009f813c8027e0962009f84108027e0952009f84408027e0b72009f82668027e041a009f82708027e013e04b5815a8166a013f0499004fc127c013f04bf004fc1314013f04ed004fc1a54013f0725004fc169c013f0235004fc0b4c013f0565004fc16a4013f08bf004fc0f44013f02e1004fc12d4013f08eb004fc23b4013f088d004fc0e84013f039f004fc0de4013f0349004fc0d9c013f038d004fc0dfc013f08af004fc03cc013f0579004fc1c24013f009f026bc1d6c09af06b5043c412d60e4e04b5834a812d60aca04b5825f812d60b5204b5845f812d605c204b58262812d6092e04b58261812d6098204b5836a812d6110e04b58394812d6111204b5829b812d6024a04b58138812d6105204b580fb812d611c204b583c8812d611e204b581ce812d6072e04b581bc812d6069204b5840080c42042707270109c1c94042706950109c238c042705650109c1e3c042707e90109c14d4042704bf0109c19ec042702e90109c234c042704c50109c125c042706790109c13b4042705a90109c0a3c042702e50109c22fc042702e10109c127c042704990109c130c0427049d0109c1304042702d70109c19fc042704b50109c12f4042702870109c12e4042704cd0109c084c09af052f026bc09ec09af04d70479c16e411e705a70479c08d411e708ed0479c1b5411e708870479c1ca411e708890479c14dc11e701250479c09c411e708290479c07dc11e708e10479c1e4411e708f10479c0e7411e703970479c23cc06f1) (ReplayFast.packedGroup 3 0x56b0001c000c0643007d003b40c360a6e030d809180c360986030d826280c3609de030d847080c36117e030d82b280c36093e030d824e80c36056e030d80fc80c360ac2030d825a80c3611ca030d827480c360d72030d803780c360376030d82b580c360006030d803e801da0377053700ddc0c840377030d00ddc0c3c0377031300ddc06ec0b25036181b8823ba063f04c5018fc125c063f026f041640c2e0932030b824f80c2e097e030b826280c2e09da030b834c80c2e0e66030b82d380c2e046a030b816180c2e117e030b809280c2e004e030b81b280c2e063e030b81b380c2e06c2030b81ba80c2e06e6030b81858135e007a04d783608135e0d8a04d7837f8135e0ce604d7805f81b1a063f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1bb8161806ee0aca01bb82d4806ee117e01bb83c7806ee098601bb824e806ee061601bb829e806ee0dce01bb839a806ee11c201bb818f806ee0a6e01bb8277806ee024601bb81b0806ee061a01bb829c806ee0ac201bb825a806ee11ca01bb8274806ee0d7201bb8037806ee000601bb8014806ee003a01bb847480c8a000704b50001c06ec0007) (ReplayFast.packedGroup 1 0x6ee093201bb824f806ee097e01bb8262806ee09da01bb834c806ee0e6601bb82d3806ee046a))))
def a0 : List (Nat × Nat) := [(1,0x7f03f01740ae05602a012609004001a00bc05002780f8070029013008001c007), (79,0x4001e20bf04981c00c2007), (221,0x2000fc07c03d81e20ea072032017c0b605602a014209304601b00d0061027813007c007), (260,0x8003c41500a004981c00c2007), (262,0xf80700364190093), (265,0x3e016c0a804c024c0c204f01f00d803e007), (399,0x8003fc1ec0e406782f813e093), (432,0x10007f02b015009c049824009e028), (433,0x2000f106782a4126070), (436,0x3e016c0a804982400d005e028013c07c036014808003e007), (602,0xae05602a0126031), (717,0xfc06482d815009303080a003e007), (859,0x5401a00bc05002780f8070029010007c022007), (900,0x1a00b00500244118088), (968,0x2000f6078839019e0be05b024c07e01f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78f00ddc1fa40377082300ddc0f240377067100ddc17040377087b00ddc15d4037708d300ddc22fc037702e100ddc127c0377049b00ddc0b2c037708d500ddc06ec04370139010dc23440437053d010dc1e4c0437072b010dc08f40437051f010dc137409d5004380018010e0af60043825f8010e075a004382618010e0982004381d88010e098a004382b28010e0f1e004383f48010e1046004381e48010e0ce2004382e08010e10f6004380218086e11aa021b836b8086e0376021b809a8086e04360235829e808d6100602358402808d6114a0235839c808d60636023581c3808d606760235800e808d60d4a02358000800ba04370043010dc1b5c043702cb010dc000c04370565010dc1e3c043707e9010dc13140437049f010dc126c04370497010dc12740437021b011ac1d3c046b06f1011ac0ea4046b0387011ac1fcc046b04cd011ac0a5c046b0219011b4086e0006021b82bd8086e004e021b81608086e0376021b809c8086e0aca021b846a8086e097e021b81d68086e0986021b82608086e0762021b82628086e0f1e021b83f48086e1046021b81e48086e0ce2021b82e08086e0aea021b84698086e07a2021b81708086e1182021b802f8086e007e021b801a8086e10d2021b83048086e0676021b82e58086e00a6021b83b98086e0942021b81a98086e041a08c880ddc1594037708d500ddc000c0377057b00ddc12fc037703ad00ddc130c037704c100ddc0ec4037704c500ddc1e3c037707e900ddc208c037703c900ddc19c4037705c100ddc21ec0377057500ddc234c037703bd00ddc22fc0377050b00ddc232c0377010f00ddc1dcc0675004380018010e0af60043825f8010e075a004382618010e0982004381d88010e098a004382b28010e0f1e004383f48010e1046004381e48010e0ce2004382e08010e10f6004382ba8010e11a6004381de8010e117e004381e88010e05c2004381cd8010e0412004381098010e008601bb80dd8086e10d2021b83938086e0b66021b84018086e0216021b83498086e1182021b809c804ba042700030109c0e6c042704bf0109c0eb4042704c30109c1304042703b10109c1314042705650109c1e3c042707e90109c208c042703c90109c19c4042705c10109c17f4042705bf0109c15ec042705750109c1e84042706fd0462406ee0aca01bb80aa806ee000601bb81cd806ee041201bb82bd806ee097e01bb81d6806ee098601bb8260806ee076201bb8262806ee0f1e01bb83f4806ee104601bb81e4806ee0ce201bb82e0806ee10f601bb82ba806ee11a601bb81de806ee117e01bb81e8806ee05c201bb8021806ee10d201bb82d9806ee021601bb8097806ee027201bb8460806ee03760213829e8084e05e2031e8104c15940413003d0104c00ec0413053d0104c200c04130739019d406ee117e01bb8469806ee000601bb81de806ee097e01bb81d6806ee098601bb8260806ee076201bb8262806ee0aca01bb83c7806ee0fd201bb8411806ee079201bb8338806ee0b8201bb81e8806ee0af601bb82ba806ee10f601bb81cd806ee008601bb8434806ee0b6601bb8085806ee05c201bb80aa806ee025e01bb809f806ee027201bb837f806ee118201bb8054806ee114a01bb803880e1a02ab02c300aac1a4c0aa90043845f8010e0aca004382608010e01a20043802180556020e015580cc805560c720155831e8055611820155828580556058608028004c234c001300030004c0ef40013039b0004c1bfc001304bf0004c0eb4001304c30004c1304001303b10004c1314001305650004c1e3c001307e90004c208c001303c90004c19c4001305c10004c15ec001305750004c22fc001303d10004c0dbc0013006f0004c002402ab04a100aac172c02ab086b00aac034402ab004300aac041c02ab019900aac18ec01510009843d800260c0200098064800260216000980048055602aa01bb831a806ee0c6601bb8285806ee0eb20076804fc0be4013f04c5004fc1304013f04cb004fc137c013f02af004fc0bc40531000384698000e0aca000383c78000e0fd2000382628000e093e0003824b8000e097e0003824e8000e09820003829a8000e0b52000381478000e0cf20003833d8000e05ca000381748000e11c60003804f8000e06c6000381048000e0376000382cb8000e04f2000382548000e099a000382718000e09c20003826f8000e09d2000380018084e05f2021381578084e05e202988001c12640007049f0001c12fc000704c50001c13b4000706990001c1ccc000705650001c125c000708210001c169c000702350001c1f84000705b90001c0b54000702c30001c14d4000702e10001c130c000704c10001c14dc000701230001c0c2c000700030109c14f4042702710109c009c0427059b0109c20a40427021b0109c1ba4042707370109c1e0c042702130190c12d40643003d0190c1ae40643006f0190c19cc064308dd0190c01fc0643009b0190c19b4064300770190c023c0643000701964086e0a7a021b80138086e0f1e021b824b8086e092a021b82498086e11c2021b80fd8086e06d2021b81178086e00de021a8001c14dc0007030b0001c048c000702c30001c22fc0007078f0001c125c000704930001c1b9c000707350001c2384000703610001c0c34000706b90001c01bc0007021b0001c08bc000704b50001c000c064300290190c0074064308e90191408be0592022e8186c14dc061b04c50186c12fc061b039d0186c0e5c061b03790186c0c44061b080101a440c2e0e42030b839180e4a0377056500ddc0d8c0377020900ddc1ccc0377009f00ddc238c0377078f00ddc1fa40377053500ddc12fc0377067b00ddc0ba4037705a900ddc0a3c037702e500ddc125c037704c500ddc19e4037708d300ddc127c037704c300ddc1274037704a100ddc0b5c0377067f00ddc12f40377028700ddc09fc0377052f00ddc1354037705b900ddc06ec061707910185c14f40617031f0185c14dc061704ef0185c1c84061707230185c090c0725) (ReplayFast.packedGroup 3 0x671010dc17040437057b010dc15d4043708bf010dc14f4043708c5010dc0ea4043708c3010dc086c046b0729011ac0e1c046b0071011ac05cc046b00a9011ac07640395021b82b28086e0f1e021b83f48086e0006021b80dd8086e0736021b80218086e0af6021b81d88086e098a021b84118086e0792021b82ba8086e097e021b81d68086e0986021b82608086e0ce2021b82e08086e118a021b81d48086e1186021b829e8086e0f26021b84698086e077a021b837f8086e02aa021b82aa8086e1196021b839c8086e0e6a021b809b8086e0676021b818d8086e0002021b80878011a0377004300ddc000c0377057b00ddc12fc037703ad00ddc130c037704c100ddc0ec4037704c500ddc15940377))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x98109800260012021b810d808d60d2602358468808d6027202358285808d6119602358087808d60ed6033a810dc010c04370537010dc234c04370003010dc0ef4043701bb010dc0e6c04370195010dc1bfc04370213010dc12fc043703ad010dc130c043704c1010dc0ec4043704c5010dc15940437078f010dc1fa404370823010dc0f240437) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x382608000e0fd2000384698000e0006000981d8800261046000981de800260af6000981d680026079200098338800260aea000982e08002610f600098021800260376) (ReplayFast.packedGroup 0 0xe117e000382b28000e05c2000383c78000e098a0003825f8000e0986))))))
def a1 : List (Nat × Nat) := [(1,0x10004981c00c2007), (79,0x10007f83e01dc0ed07582f816c093), (170,0xcf05f024c0c2021), (260,0x3fc1e009303800dc02e007), (279,0x1dc0be05802bc1540a6), (389,0xba05b024c0fe03f), (390,0x10007f02d815809c049824009e036)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30104c0f34041304970104c12fc041305d10104c2254041305c10104c0f14041305bf0104c14cc0413060d0104c16c4041306030104c17cc041303c90104c1334041302490104c17a4041306190104c177c041306130104c176c04130209010dc0bac0437054b010dc084c043707c3010dc168c043701f7012a4084e08d6021382348084e05da021380818084e0d3a017480e3c1314038f049f00e3c1274038f02cf00e3c088c038f04e900e3c0914038f02f500e3c0a8c038f02d100e3c071c1099020982978082603aa020980c08082605f20209826280826092e02098422808260a9a020981d2808260d3a0209835e808260dde020983e1808260b8a0209844c80826043e0209828e808260dc6078280d7c0754035f013900d7c049c035f071f00d7c1a4c035f02f900d7c000c035f08bf00d7c1594035f03d100d7c0b84035f04bf00d7c130c035f04c100d7c03f4035f016900d7c0344035f00c900d7c1424035f08b500d7c0734035f086d00d7c16cc035f044d00d7c18340b81005982b28016607a20059825f801660982005980048016601a2005980648016610da05b28004c16e4001307c10004c0bfc001300cf02d94000e117e000382b28000e07a2000381e68000e05c2000382628000e097e000382608000e00060009834d800260e2e0009838d8002602aa000982aa80026058200098004801660d9200598388801660a6e0059838f80166024e005980218016600b201af801e806be035e020982dc8082605fe0209817e808260fc2020984398082601aa020981f28082607d6020980678082610da0209802e808260c02020980588082603aa020982c280826032a020981d7808260bae020981da80826076e0209831081a02032b06ff00cac0654015101af8109806be0aca01af8001806be0e2e01af838d806be0aaa01af802c806be007a01af8004806be0d9201af829b806be024e01af838f806be0e2201af80aa806be0e3201af845f806be098a01af8460806be027201af80d78082603aa020982c2808260412021b81e48086e0796021b810d808d6032a023580ce808d60bae023583108185a043703cb010dc1c7c04370127010dc16140437061f010dc1e040437053b010dc05bc04370857010dc187404370621010dc1324043705d7010dc1864043706ff02784084e0aca021380018084e0e2e0213838d8084e0aaa0213802c8084e007a021380048084e0d920213829b8084e024e0213838f8084e0e22021380aa8084e0e320213845f8084e098a021382638084e0996021382978084e0b72021384608084e0272021380d78084e03aa021381048084e0792021380a58084e076a0213837f8084e032a04f08104c14dc041304bf0104c130c041304c10104c19c4041301bb0104c21ec0413066d0104c1704041301cb0104c0654075d01bb8261806ee098201bb8338806ee093201bb825f806ee093a01bb8285806ee0a1201bb845a806ee05ba01bb82e0806ee110201bb8463815f20297058500a5c187c0297085300a5c186c029705d700a5c05bc0297019500e54016600060059834d801660e2e00598004801660d9200598388801660086005982b2801660e36005982aa801660a6e00598093801660e3e005983868016602aa0059845f8016607a200598170801660576005982628016609860059826080166072a00598446801660bee005981d080166073a005981cb80166073e005981cc801660a66005982df801660c3e005981e48016600b2014b80c98052e0322014b84348052e0b5e014b83068052e0c32014b83378052e112a014b80888052e0a92014b80b78052e0216057e802cc000c00b3069b002cc1c5c00b30009002cc1b2400b30711002cc010c00b3088d002cc14cc00b303c9002cc131400b3039d002cc187c00b30399002cc0e5c00b30565002cc1c6c00b30555002cc14dc00b30127002cc1c7c00b3070d002cc0b0400b30155002cc1c6400b308bf002cc127c00b304c3002cc127400b304c1002cc052c00b304cb002cc152400b304ef002cc186c00b30027002cc05bc00b301cb002cc075400b308c1002cc017c00b3003f002cc183400b3005900ddc090c0725014b80018052e0d36014b838b8052e0012014b83648052e0e22014b80218052e111a014b82998052e0792014b82628052e073a014b830f8052e0732014b81cf8052e072e014b82b28052e0e36014b82aa8052e0a6e014b80938052e0e3e014b845f8052e0c32014b83ff8052e03aa014b806a8052e0b72014b84608052e07ce014a806ac0bfc01ab00d5017e4052e0006014b80048052e0d92014b829b8052e0aca014b838b8052e0e36014b82aa8052e0e3e014b80938052e117e014b83888052e0d36014b80218052e073e014b82628052e073a014b830f8052e111a014b82998052e0792014b81cc8052e072e014b830c8052e0ffe014b80ea8052e0a76014b82fb8052e0b7e014b81ca8052e07a2014b82608052e01a6014b84608052e0c86014b801f8052e029601bb843482252008704c50021c127c0087049b0021c1304008702cb0021c08f40087051f0021c137409d5000982b28002600060009838b800260e36000982aa8002602aa0009834d80026117e0009817080026098a0009824f8002609360009824c80026097e00098261800260982000981d8800260a06000982bd80026075a0009846580026104600098092800260272000980db80026079200098338800260b82000982fe8002610f6000982df8002611a2000982f9800260da20009836980026077e0009827680026077a000983fb800260012004381cd8010e0476004381788010e0e060043816d8010e021e0043810380cea001302e10004c22fc001305030004c1594001300030004c1c5c0013071b0004c15540013057b0004c0494001301550004c1a6c001308cb0004c04e4001304bf0004c0eb4001304c30004c1304001303b10004c1314001308230004c0f24001306710004c17040013087b0004c2344001302090004c1bf41181) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1ed838f807b6024e01ed8460807b6007e01ed8436807b6006a01ed801e807b607ce01ed81ef807b6058201ed8013807b600be01ed8001807b602d201ed807e807b6117e01ed81e6807b6092a01ed81e7807b60b7a01ed8262807b6093e01ed824d807b6093201ed824b807b6097e01ed8261807b6092601ed8285807b60a1201ed816d807b6089e01ed8304807b60c1a01ed81e4807b609f601ed8446807b60b8201ed82b9807b60bfa01ed82e5807b60b6601ed8429807b60b7e01ed8250807b6021601ed82eb807b60be601ed83b2807b60bd201ed82ef807b60c2601ed82ed807b60c5201ed8102807b6040e01ed80f68086e0e4e021b83128086e0b3e021b811d8086e0d3a021b84478086e05e2021b844881502035f012700d7c1c7c035f069300d7c0be4035f000300d7c22fc035f056500d7c0f3c035f02bb00d7c03bc035f013900d7c0754035f058500d7c0824035f01af010dc0bf4043705b9010dc009c043700fd010dc05a4043700eb010dc142c04370509010dc072c043701cd010dc1c2c0437041f010dc10fc0437044b010dc121404370659020e4082605c20209821c80826086e013280d7c1a4c035f03d100d7c0b84035f056500d7c1304035f01af0104c16e4041308730104c21b4041302ff0104c033c041307e10104c1804041300d50104c14bc041304c50104c1c7c041301270104c22fc041301d50104c16140413061f0104c0604041302f90104c0b04041304c30104c09c40413) (ReplayFast.packedGroup 0 0x1ed8349807b607a201ed8170807b60aca01ed8260807b6035e))))
def a2 : List (Nat × Nat) := [(1,0x4981c00c2007), (4,0xd8869a06a013808e007), (33,0x1fc0f805f02e016e093), (44,0x1b10d340e0049811c040007), (106,0x71c0ce007), (165,0xe0617e07f03e01e40ea07202000fe06402f013c07c037), (202,0x9b02d80fe07901f00dc04c016), (215,0x23e09303f818403e007), (221,0xddc16005e028012608003081780a0020), (227,0xe8217c07582f81760af04982000e806c), (246,0xb0024c0fe06102a013c03e007), (260,0x2c008003081780aa020), (265,0x2e008003881940c2011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf183fe803c60f5a00f18247803c601e2028f809e80a3e01d6028f810480a3e0cb2041c80dfc1594037f053d00dfc1e4c037f049f00dfc126c037f02c500dfc01c4037f088d00dfc1cac0479003b811a800ee078a003b81e8800ee05c2003b82b2800ee0982003b8436800ee0006003b8069800ee05fa003b82dc800ee02d2003b807e800ee016a003b829e800ee0f26003b817c800ee117e003b8262800ee093e003b824d800ee097e003b8261800ee05ce003b822c800ee040a003b81ff800ee037e003b8304800ee0c1a003b81e4800ee09f6003b82e0800ee0d06003b82fe800ee0b7e003b82f9800ee0076028f80b180a3e0bda028f80d780a3e0ffa028f816280a3e00e2028f82fb80a3e0e56023c80dfc000c037f00d300dfc0bf4037f05b900dfc05a4037f00fd00dfc02d4037f053d00dfc0be4037f02ed00dfc22fc037f056500dfc036c037f01bf0147c0734051f01dd0147c077c051f01e10147c03ac051f050b0147c1424051f00290147c0074051f04170147c044c051f01770147c1af4051f02490147c221c051f078d0147c1b9c0611024981bb80926061e024983c280d1a046b04bf011ac130c046b04c1011ac0f1c046b05d1011ac10b40c19020581738081605fa020582dc8081602d20205817c80816098a0205824b808160b620205833480816099a020582df808160be6020580b1808160076020582f6808160dde020580d780816039a020580eb8081603ba020583d480816091200ea80d7c1bbc035f02ed00d7c121c035f047f02c0400ee05fa003b82dc800ee0be6003b80b1800ee092e003b81e8800ee0bd2003b82ef800ee0c26003b82ed800ee0a7a003b81e6800ee092a003b81e7800ee0b7a003b82b2800ee0f1e003b8262800ee0926003b8164800ee0a3a003b8443800ee0e52003b83c6800ee03f2003b8115800ee0ef2003b839c800ee0c4a003b8162800ee0432003b82f1800ee0c52003b8454800ee0bee003b801d806be0c62079e80b1c125c02c703d100b1c17a402c705df00b1c184c02c705db00b1c0f3402c7002900b1c007402c705ed00b1c1e340f8500d3817c8034e117e00d382b28034e07a200d381e68034e05c200d3815d8034e097e00d382608034e035e00d380b18034e01a200d384368034e0ba200d381e28034e01a6020581738081608c60205822c808160436020582dc80816019202058102808d60cb6023580ea808d6037e01cc810dc1594043704c5010dc125c043702ff010dc14bc043700cf010dc16c40999020580698081608b2020582318081607a202058170808160aca020582608081601a20205843680816035e020580b18081607d2020581f28081605f20205800180816117e020581e68081605760205824b8081601fa0205806480816112a0205832d808160b7e020580df808160be6020580e6808160bd2020580ef808160bbe0205828480816116e02058309808160226062c8069c0f4401a702e10069c159401a704c10069c034401a7086d0069c06bc01a701630069c000c01a708bf0069c0f3401a704bf0069c130c01a702050069c16e401a700fd0069c034c043700c9010dc16cc043705c1010dc154c0437060d010dc07b40cc9020581e88081605c2020582b2808160982020580688081610da020580d780816079a0205825f8081609860205817f808160fc20205806a80816019e02058300808160b82020582a9808160c1a020581028199201a300d1010dc21cc0b710205824b8081607a2020580d780816080a0205820080816112a020582df808160be6020582f4808160bbe02058309808160bb6020580b18081607d6020581f280816016a0205817c8081600060205845f808160aca020581e68081603da02058081808160f86020583c6808161012020582f6808160b92020580e181ff203db046b00f6c11a403db02f900f6c0bb403db017d00f6c078403db018b00f6c073403db044d02844058e07c2016381f28058e016a016380018058e117e016382b28058e07a2016381e68058e05c20163825f8058e0982016380728058e0a76016382a58058e02c601ed82dc807b60f1a01ed817f807b60a5e01ed83f0807b610e601ed8067807b60c0201ed8436807b6116201ed82e0807b6020601ed834e807b60aa601ed8017807b60cca01ed80bf8084a035f00b500d7c14f4035f000300d7c22fc035f04c500d7c130c035f04c100d7c10b4035f042f00d7c1024035f042b00d7c1824035f060d00d7c187c035f03c900d7c13ec035f01af00f6c14ec03db01630337406be098a01af8204806be085601af8261806be098201af8216806be0c1a01af827d806be0c1201af81e4806be10a601af8104806be03be01af8217806be0c3e01af821b806be087201af817c806be05c201af824f806be093a01af82bf806be039601af817a806be08f201af8337806be037201af80e0806be0c2201af81d1806be0e7a01af83708090a016b02c1005ac1a4c016b071f005ac049c016b01af005ac02d403db03e500f6c0fa400b900b580d7802d6024e00b5838f802d60d2600b58160802d605f200b58001802d6117e00b582b2802d607a200b58170802d6093e00b5824d802d6098600b58260802d605fa00b582dc802d6004e00b58460802d601fa00b580b4802d600be00b581f3802d6007a00b5801f802d6006a00b58436802d603da00b58216802d6087200b5821b802d607fe00b5845a802d6072a00b5819a802d60c1a00b582bf802d6027a00b580ef802d60ee600b581e3802d6039600b581e2802d605e200b58334802d6047600b582df802d60dca00b583a8802d60b9200b582a0802d6016a008c80f6c1a4c03db03d100f6c0b8403db056500f6c130403db01af00f6c1c7c03db012700f6c0bf403db05b900f6c230403db003f00f6c21b403db000300f6c05a403db00fd00f6c009c03db02f900f6c22fc03db03cf00f6c0aec03db01ed0102c077c040b01430102c20dc040b05850102c0734040b00eb0102c1964040b04850102c1c2c0839) (ReplayFast.packedGroup 3 0x585018dc0cf40637031d018dc074c06370001018dc1a74005d0299800180a66117e0299810480a66062a0299809a80a6611520299834e800ba051f04c50147c187c051f04c30147c1304051f060d0147c13ec051f06090147c0f24051f02fd0147c16e4051f02ed0147c0aec051f04bf0147c1704051f06590147c15cc051f05fd0147c16cc051f041d0147c19bc051f061b0147c16fc051f00eb0147c051c051f02210147c17cc051f01890147c17a4051f01770147c1af40b8900f18261803c6098200f18306803c607a200f18170803c60aca00f18436803c6000600f1817e803c60b7200f180b4803c601fa00f1805a803c60a8e00f1817c803c6117e00f181e7803c6057600f18377803c6037e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x60d0078c13ec01e3003b0078c0f4401e302e10078c159401e3086d0078c000c01e300d30078c0bf401e305b90078c05a401e300fd0078c02d401e3053d0078c151c01e308bf0078c0f3c01e3078f0078c131401e304970078c03c4051f05410147c1474051f08870147c1ca4051f078d0147c07e4051f022d0147c1ce4051f02990147c0a3c0637) (ReplayFast.packedGroup 0 0x1e304c30078c130401e3))))
def a3 : List (Nat × Nat) := [(29,0x9303f81ac0c205e02b00f8040007), (90,0x9303f818403e007), (104,0x15c08e007), (105,0x4981fc0c205e02380f8040007), (120,0x12607f03081780b405601f008001c007), (177,0xc40093027807801e007), (215,0x15c08003d81c40dc06b02800f805e00e), (223,0xd88093017809c03c007), (246,0x2000fe07103701940c205e02d814007c020), (258,0x1a7012608003f81c40d605e028013009004601f008003c007), (269,0x1a7038e0ea049813008e007), (282,0x1ac4126056), (292,0x15c09301700b0038010)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29819e800a6065a0029819b800a6064a00298198800a600de00298014803c60f0a00f1827e803c60ffa00f18195803c6030e00f180eb803c6038600f18420803c60a9e065a801dc1e3c007704bf001dc0e6400770311001dc0d240077032f001dc168c007701f5001dc20d40077051b001dc07a40b2d001d805a800760aca001d81e88007605c2001d83c780076098a001d824b800760982001d801d8007605a6001d8390800760e46001d83798007601e2001d843680076046a001d81e280076003a01d182dc807460a9201d1817f8074605fa01d183f080746043601d18067807460c0601d1830380746099201d1844c807460b7e01d1828e819d2003b003b000ec1bcc003b0565000ec02d4003b02d3000ec1554003b053d000ec1ce4003b02f9000ec1e4c003b0721000ec1c8c003b0733000ec1cd4003b031b000ec0c8c003b03d1000ec0b84003b04c1000ec03c4003b086d000ec1b9c003b074b000ec000c003b02ed000ec22fc003b03cd000ec0aec003b049f000ec126c003b00fd000ec05a4003b001d00e8c00bc03a3013500e8c05fc03a301d300e8c082403a3050b00e8c142403a3028f00e8c05dc03a307ab00e8c22bc03a3041700e8c08ec03a3065b00e8c0bc403a3044d00e840c8e11520323800080cb2063704c5018dc127c0637049b018dc125c0637049d018dc0c4c0637030f018dc0c6406370311018dc09140637023b018dc010c06370223018dc0a54099900f1805a803c60a7a00f182b2803c6007600f18169803c60aaa00f1839a803c60e7200f183a5803c60e9200f182a3803c6000600f1845f803c607a200f181e6803c6079e00f18170803c6086200f18219803c6085600f18068803c610e600f182dc803c601fa00f180b4803c601e2031b809780c6e026e031b806980c6e003a031b81f180c6e07ba031b802380c1a01e304310078c12fc01e304c30078c10ac01e3060b0078c0f1401e306050078c0f0c01e305f90078c21cc01e305b90078c10cc01e300b50078c14f401e305650078c0b4c01e305550078c1cd401e306e70078c1ce401e3071b0078c1bcc01e307230078c1e4c01e302f90078c0f4401e304c50078c125c01e302db0078c042401e308ad0078c13fc01e306290078c0cc401e3032d0078c0c1c01e303370078c0c9401e3051d0078c184c01e301f90078c2004103900d381768034e028600d380c58034e01d600d381478034e02f200d380bb8034e090200d382108034e083a00d3832f8034e028e064e801dc0be400770003001dc0bb4007708bf001dc0f44007700d3001dc0bf4007705b9001dc03f400770169001dc00ec01e304330078c07b401e3028f0078c03c4063703fd018dc0c6c064703210191c077c064701430191c072c064701cd0191c03ac064701930191c066c064704850191c1084064706610191c05f4064701790191c0b94064706b100ab40c8605fa032182dc80c8605f20321828580c860a120321821f80c86083e032180e580c8603ba00ea818dc22fc06370003018dc034c063702fd018dc16e4063700fd018dc05a40637003b018dc07b4063700f1018dc210406370565018dc02d40637053d018dc1e4c06370029018dc007406370163018dc0814063701df018dc1fec06370249018dc221c0637078d018dc1b9c06110205821880816097e020582618081608560205830580816078a020583028081607860205817c80816093e0205824d808160396020582a78081605e2020582fd808160e56023a8078c00ec01e304310078c12fc01e304c30078c10ac01e3060b0078c0f1401e306050078c0f0c01e302f90078c000c01e300d30078c0bf401e305b90078c03f401e301690078c22fc01e305130078c159401e300b50078c14f401e307930078c0b8401e3049f0078c126c01e304c10078c03c4040b01630102c17cc040b05bf0102c2254040b01050102c04bc040b01df0102c18f4040b054f0102c0bc4040b05fb0102c1cac047500f1845f803c6000600f18069803c605fa00f182dc803c601fa00f180b4803c6007600f180f6803c6051e00f18218803c6097e00f18261803c6085600f18305803c6078a00f1805a803c60a8e00f1817c803c607a200f181e6803c6079e00f18170803c6098200f1807880816040a031b808280c6e025e031b80ef80c6e0286031b80e680c6e090a00ea8147c0bb4051f04690147c11ac02f901ed817c807b603c201ed80c5807b6039601ed821f8142a01e302f90078c144c01e304330078c10c401e302fd0078c16e401e302e10078c03c403db012f00f6c050c03db063d00f6c03ac03db019b00f6c197c083900f18215803c6086200f1817e803c60b7200f1817c803c60b2a00f18082803c603ba00f18327803c6083a00ea801dc000c007700d3001dc0bf4007705b9001dc05a4007700fd001dc0be4007708bf001dc1594007703d1001dc0b84007704c1001dc21b400770235001dc0f140077003b0078c03c403db01ed0147c0a3c06370299018dc0734063701dd018dc077c063700eb018dc112c0a110299817e80a660b720299807e80a66089a0299822980a660d0e029980a1803aa051f04c50147c10d4051f061f0147c10b4051f06050147c0f0c051f00030147c05a4051f00b50147c14f4051f02f90147c22fc051f05650147c1e3c051f04bf0147c0adc051f00290147c0074051f067d0147c058c051f05f30147c16fc051f05fd0147c13d4051f05ff0147c1704051f05330147c0f24051f061b0147c0a3c0533030f014cc1cd405330809014cc146c05330381014cc0d1c05330113040a40a3e016a028f829e80a3e05f2028f845f80a3e0aca028f83c780a3e098a028f824b80a3e0a3a028f844380a3e0e52028f83c680a3e045a028f837380a3e0446028f818480a3e0bea028f80898205201e300d30078c0bf401e305b90078c02d401e304bf0078c130c01e304c10078c183401e300f10147c00a4051f001d0147c058c051f05410147c17cc051f078d0147c16fc051f03150147c17040bf9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d70037c159400df02c30037c1bdc00df075b0037c1a8400df08d50037c00ec00df01550037c1b8400df07590037c1d5c00df074d0037c000c00df03d10037c1e3c00df04970037c12fc00df05a30037c07d400df08350037c080400df051b0037c21fc00df02b30037c07c400df03250037c0d3400df03470037c0d2c00df06130037c0d1400df01e70037c01c400df05df0037c020400df03430037c17a400df00950037c17cc00df009d0037c16fc00df00770037c054c1129002982a5800a60eb2002983a6800a605f2002982b2800a607a2002981e6800a60f1e0029815d800a6097e0029816a800a60fc200298431800a60b72002982d1800a6106a002980f5800a603d200298194800a6066a) (ReplayFast.packedGroup 2 0xa60aca0029805a800a60a7a0029800e800a605860029837b800a60eb600298350800a611aa0029801d800a6000600298443800a60a96002980aa800a60dc200298392800a60f260029845f800a605c20029824c800a6097e0029824e800a60052006f82cb801be00de00718184801c611020071825d8084200df))))
def a4 : List (Nat × Nat) := [(14,0x12607f0308178040007), (20,0x1c809303f81840bc007), (29,0xcf05b028013e09301b0070030010), (105,0x16106502000e407103701780b4054028013c08c0300110038014004), (246,0x2e208003f81b80c205e02b814007c020), (258,0x31085f817009f04982000fe06e02f015c09e03e), (327,0x2e008003881b80ca050), (332,0x7b03881b80c205e02d811804000e), (397,0x1fc0be05e02e012609001d00d805c010), (400,0x16004001fc0dc06102f015c0a004d02300f804000e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3248002c1314000b05530002c187c000b05330002c0f24000b00030002c0074000b05370002c1594000b08050002c14f4000b06cb0002c2294000b00810002c126c000b049d0002c09bc000b02150002c0adc000b004d0002c01a4000b02ed0002c22fc000b04970002c04d4000b013d0002c050c000b018b0002c0014013304cd004cc0b8c0133052f004cc16e4013300fd004cc161c013307bd004cc19bc0133083f004cc120401330483004cc03ac013303e1004cc0fac01330071004cc024c061d0081834e802060dde030e803fc01a400ff0003003fc22fc00ff04c3003fc130400ff007f0040c0444010301150040c1834010308950040c1544010301050285401fe00d2007f8001801fe117e007f8170801fe0a12007f8099801fe082a007f808082252000b001d0002c14dc000b053d0002c1b2c000b05650002c200c000b071b0002c1314000b04970002c14ac000b026f0002c15b4000b02a50002c1494000b02e70002c126c000b049d0002c0854000b02b70002c2294000b08050002c000c000b013d0002c001400ff007f01874001603160005809a80016092e000581e680016092a000581e7800160b7a0005845f8001600060005803480016009a0005800e800160a6e000582b280016100a00058401800160a7a0005839c800160dce0005836580016114a0005824d80016093a0005813780016042a0005815b80016098a000582998001607920005843b80016109a00058037800160be6000582df800160aa60005830f8001605da000580818001604260005803880016005200058002802060b720081842a8225200ff04c5003fc154c00ff061f003fc14cc00ff03c9003fc0c5c00ff0313003fc19bc00ff06f5003fc059c00ff00750047401c60206002e8037c0f4400df05e90037c17b400df05df0037c1bbc00df06130037c176c00df06290037c18b400df06250037c000400df01190037c040c00df002f0037c04d410550069800e801a60a6e006982b2801a60586006983498200a009704970025c0f44009705f30025c17a4009705df0025c184c009705b90025c21cc009704c30025c13040097060d0025c154c009702fd0025c0fac009703e10025c0fa4009703e50025c0bfc009700cf0025c0354009705650025c14bc0097001d0025c14dc009700030025c22fc009702e10025c12640097049d0025c016c009708b10025c20140097089b0025c2274009708990025c1bc40097006f0025c0b040097005d0025c01a40097007f0025c026c009700b10025c02fc009701390025c025c0097004b0038c04cc00e302dd0038c044c00e3062d0038c07bc0d09004b824b8012e07a2004b82f98012e0bd2004b82ef8012e0c26004b82378012e08d2004b824d8012e0932004b816d8012e009600718314801c6040e00718166801c60ed60071803d80db20097001d0025c14dc009708bf0025c0f44009702bb0025c127c009702bd0025c043c009705d70025c233c009705f70025c1c04009700a90025c1b1c0097004b0038c02b400e302f10038c068c00e300a50038c02cc00e301a50050401be003a006f829b801be0aca006f8402801be0de2006f845f801be05c2006f824f801be093a006f8393801be0e66006f839a801be0e6e006f8374801be066e006f81a7801be0226006f8029801be00be006f804d801be017e006f809c801be012e006f8099801be058e006f8087801be0bae006f8467801be0bee006f8380801be0d8e006f83fc801be0ede0244802dc0ae400b70103002dc1a7400b7002f002dc05fc0425004d800e801360a6e004d800180136117e004d82b28013607a2004d81e680136098a004d824b80136097e004d8261801360982004d803780136009a005b82dc8016e05fe005b817e8016e0a5e005b83f08016e10e6005b806a8016e019e005b81f28016e07c2005b82668016e10d2005b83008016e05ce005b82e08016e0aa6005b83068016e0cca005b808e8016e1006005b84028016e0586005b84588016e0206005b834e8016e005e005b80bf8084a009b006f0026c0074009b05370026c000c009b08bf0026c0f34009b04950026c0f3c009b05bd0026c1594009b03d10026c0b84009b04c50026c127c009b04970026c12fc009b049d0026c1304009b01250026c03f4009b056f0026c1454009b05790026c047c009b053d0026c200c009b08050026c1704009b08690026c1b2c009b02c30026c1ccc009b07390026c1b9c009b05fd0026c16cc009b08a50026c15f4009b05bf0026c1504009b05f30026c1bbc009b01bf0026c17a4009b05df0026c184c009b05db0026c18a4009b06250026c0004009b010d0026c1f14009b002f0026c013400b70099002dc04d400b7008f002dc04b400b70749002dc016c0089006f800e801be0a6e006f8001801be117e006f81e6801be092a006f81e7801be0b7a006f82b2801be07a2006f8170801be098a006f824b801be0986006f8260801be085a006f821c801be085e006f8204801be086e006f8215801be0806006f81ff801be0c12006f830f801be046a006f81e4801be078a006f8334801be0b7e006f82f9801be0bd2006f82ef801be0c26006f82ed801be0052006f82dc801be024a006f807e801be0a2a006f829e801be1006006f8402801be0586006f839c801be0c4a006f8096801be066a006f834e801be026a006f8000800ba0053052f0014c03540c31001d82b280076098a001d825f800760986001d826080076003a00298091800a6023600298090800a60b7200298304800a60c1a0029817e800a60a5e0029806a800a607920029827d800a60012002982e0800a6085e00298204800a60c3e0618800ec02d4003b053d000ec0be4003b0565000ec0b84003b04c5000ec1264003b04bf000ec130c003b049d000ec0074005302c30014c1d6c005301550014c1c5c005307250014c1b84005300290037c129400df04c90037c134400df04d30037c0d4400df08810037c0b7400df02690037c0bdc00df02a90037c0bd4054d) (ReplayFast.packedGroup 3 0x6f8000801be119a006f8038801be026a012e8002c14f4000b049b0002c0074000b05370002c1b2c000b049d0002c1594000b026f0002c0854000b02b70002c1314000b04970002c200c000b071b0002c20b4000b08a50002c1b9c000b07390002c2014000b004d0002c01a4000b00030002c22fc000b03cd0002c1254000b03cf0002c16f4000b05330002c154c000b03c90002c21dc000b06210002c001400df00990037c133400df05250037c213400df006f004ec01fc013b05bf02f94026600d20099800e802660a6e0099800180266117e009982b280266098600998260802660a5e00998149802660b72009982eb8026601fa00998343802660a160099808380266021e00998306802660226))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x582b28001607a2000581708001609360005824b80016097e0005824e800160a7a0005840180016100a000583658001604de0005839c80016114a0005810a80016056e0005804080016000a006f82e0801be0bfa006f802c801be0b7e006f817e801be0be6006f82dc801be0bd2006f807e801be0bbe006f8309801be0bb6006f8314801be0c4a) (ReplayFast.packedGroup 1 0x580268001600d20005800e800160a6e0005800180016117e000581e680016092a000581e7800160b7a))))
def a5 : List (Nat × Nat) := [(2,0x1c8093030815003c007), (14,0x4981fc0c2007), (20,0x1d08e061c7072033c0c8007), (37,0x76b36299201d60cd04981940c205e0270130040007), (38,0xe404981840be007), (45,0x4001c40ca061010004401c008), (52,0x498184042007), (56,0x11004801c40c2030010004401c008), (63,0x6c5339858012607d03081780a8007), (64,0xae04982400e2031)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30059c03f4016700270059c01a4016703d10059c0f34016704c50059c1264016704970059c12fc016704950059c130c016704930059c1274016704c10059c2254016705b30059c16fc016705c10059c17cc0167060d0059c17a4016701110059c044c0167044b0059c177c0167084d0059c03ac016706130059c176c0167062d0059c1a140167073f0059c0ad4016708810059c205c016706e903e14029601fa00a580c080296051e00a580778029605da00a581e680296079e00a582188029601a200a5808380296020a00a58075802960e1600a5820f802960ca200a5832780296083a00a5822e80296090200a583de8029602fa00a583588029605ca0156803ac22fc00eb0007003ac013400eb0069003ac000c00eb00fd003ac142c00eb0005003ac20c400eb0027003ac159400eb04c3003ac130400eb00a5003ac026c00eb00ef003ac060400eb00750059c0e14016705ed0059c15040167083f0059c17cc016705bf0059c0284016700eb0059c112c0167041f0059c1834016701050437401d6004e00758176801d60de200758377801d602da00758048801d60b56007582c3801d60f7a00758241801d600ea066e8052c22fc014b00070052c0134014b00690052c000c014b00fd0052c142c014b00050052c20c4014b00270052c0b04014b02ed0052c1594014b03d10052c0b84014b04c50052c125c014b04bf0052c130c014b04c10052c0294016706f10059c1bbc016707bf0059c05b40167005d0059c113c016703e70059c00fc016708510059c023c0167060d0059c061c016705c10059c05dc0167041702d940296117e00a5800380296009a00a5803480296000600a5807e802960a1600a5800280296004e00a5800e802960a6e00a582a080296014a00b3801f802ce020e00b38453802ce071200b3846780dfa014b004d0052c1504014b00070052c17b4014b05f30052c16fc014b007f0052c0e2c014b00050052c01a4014b00030052c03f4014b08310052c0b74014b08bf0052c142c014b00270052c1594014b03d10052c1314014b04990052c130c014b049d0052c1304014b08690052c1834014b08950052c216c014b01130052c0434014b03810052c0d1c014b032d0052c1cf4014b073b0440402860aca00a181e880286098a00a182608028601a200a180648028610d208948003c0014000f00270003c0134000f00690003c000c000f08bf0003c1314000f01390003c001c014305330050c154c014303c90050c187c014300a50050c02cc014305b90050c03f40143009d0050c0284016b05ed005ac16fc0be500b38013802ce058200b382b2802ce05fa00b38014802ce07d200b381c2802ce0de2005c8013c009c016703e50059c0bf40b7100a5826280296000e00a582a9802960c3e00a5829980296079200a5803480296003a00a5829b80296000600a5845f802960aca00a581e880296092e00a5825f80296098200a58052802ce0b7200b3817f802ce05fa00b38297802ce0fc200b38439802ce01aa00b38014802ce019e00b381f0802ce099a00b382cb802ce10d200b3802d802ce116200b3844d82272014b00070052c154c014b04c50052c14cc014b03c90052c21dc014b06210052c187c014b018b0052c04e4014b00050052c0b04014b004d0052c01a4014b001d0052c14dc014b00030052c0bb4014b08bf0052c1594014b03d10052c125c014b00fd0052c0284014b05bf0052c17cc014b006f0052c17a4014b05df0052c184c014b06290052c00d4014b005d0052c229c014b074b0052c17dc014b05870052c233c014b088f0052c20fc014b05d70052c178c014b015100bb40286098a00a182a9802860c3e00a1829980286079200a180c580286028600a1809c80286058200a18176802860aca00a181e880286079a00a181e780286013200a183a5802860b0e00a1841f8028602ee00a180508029600c600a58052802ce086200b38068802ce01a600b38385803aa014b05650052c0f44014b04c50052c130c014b04c10052c21a4014b060d0052c2254014b04550052c032401d500a1829980286079200a18262802860aa600a1830f80286107e00a182b28028607a200a1826180286098200a181f480286007e00a180758028610d200a183068028601b600a1844a80286028e066e804cc131401330553004cc187c01330533004cc0f24013302c1004cc1594013303d1004cc130c013304c1004cc01740133005f004cc0fa40133003f004cc21a40133060d004cc225401330455004cc10040133083f0075401be0daa006f8160801be098a006f824f801be092e006f8261801be093a006f8260801be00de0099802e80266007a0099801f802660bee00998306802660ee60099842d802660ad2009982e4802660fe604cc8003c0014000f004d0003c01a4000f001d0003c14dc000f00030003c0b84000f04bf0003c1704000f05fd0003c0164000f05bf0003c0bf4000f05f30003c16e4000f00270003c03f4000f0007004cc0274013305ed004cc1b540131009d801380276027a009d809c802760582009d8378802760dde009d80b68027600ba009d81f3816aa013302bd004cc125c013303d1004cc17f4013305bf004cc17cc013305e9004cc177c01330613004cc176c01330027004cc04d401330139004cc0b0401330565004cc0f34013304c5004cc126c01330499004cc13040133006f004cc0174013303df004cc00f40133003f004cc17dc01330869004cc233c0133088f004cc1dcc013305b3004cc178c013302d5004cc1e740133020d004cc1f0c013307370103401be098a006f824f801be092e006f824e801be0dfa006f83a7801be0bee006f82e4801be0ee6006f83f9801be0ad204cc8003c125c000f03d10003c17f4000f05bf0003c17cc000f05e90003c177c000f06130003c04dc000f01390003c0b04000f004d0003c01a4000f06290003c00d4000f08cd0003c0174000f07490003c1bf4000f06f10003c011c000f05f70003c17b4000f00070037c223c0bc5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d0052c14dc014b00750052c1b54014b02c90052c1314014b04970052c1594014b052b0052c000c014b02ed0052c22fc014b01810052c02940167083f0059c084c016705870059c0c5c016706bd0059c1ac4016707830059c07dc0167037d0059c0db4016702210059c1de4099900a580c08029601de00a5843b80296117e00a5800380296009a00a5803480296000600a5807e802960a1600a5800280296106200a580138029605da00a582b28029607a200a581e780296057600a5826280296098200a5814780296014a00b38434802ce016600b58064802d6082e00b58075802d602fa00b58385802d6089600b58240802d60cde00b5820e802d608be06588059c03bc016700670059c0b740167) (ReplayFast.packedGroup 2 0xd6117e00358003800d6009a00358034800d60a1600358002800d6004e00358160800d6003a0035829b800d607a20035825f800d6098600358260800d6080200358202800d60ae60035844a800d60b82003582df800d60be600358037800d60bd20035819b800d60bbe0035801a802ce021200b3845981832014b))))
def a6 : List (Nat × Nat) := [(3,0x2c20e404981840a8007), (19,0x7c01e007), (26,0x11e07202bc12606503081500a0007), (58,0x742381839015c093030815009e007), (76,0x36299cc29c11e072024c0e205e02a014009e03e010007c01c007), (78,0xb081c40bc04f017808003e007), (80,0x19cc1c809302a013c08e007), (82,0x742381847c1c8093030815009e007)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d83b1813fa009704fb0025c001c009704bf0025c130c009704310025c182c009703c50025c13d4009705bf0025c17cc009704c70025c1314009703b30025c187c009705330025c0f24009703cb0025c1324009708730025c16e4009708430025c0344009705650025c0f44009703cd0025c0f3c0097003d0025c151c009708050025c058c009700d30025c1a740631003d80a1800f60272003d8439800f60b72003d8068800f60862003d81e8800f6079a003d81e7800f60582003d8013800f6007e003d8075800f600ba003d8385800f60e9600d28000c0014000304fb0000c1324000300690000c1594000303d10000c0b84000304c10000c08d40003086d0000c0f140003003d0000c16e4000305790000400f6043602fc8000c0f44000300050000c08d4000303c50000c1f2c000305db0000c000c000300690000c0b84000305650000c13040003086d0000c16c4000305510000c13ec000304c30000c1834000304c90000c131c000305330000c0f24000303cb0000c13cc000304c50000c0ecc0003061f0000c0074000305370000c0bb4000308bf0000c0f34000304950000c0f3c000305bd0000c210c00030001001ec19f4007b044b001ec036c007b0455001ec1424007b061d001ec04e4007b018b001ec051c007b07c7001ec1d2c007b069d001ec1894007b0805001ec0b0400bd0001800280006046a000181e28000600d2000181e88000605c2000182b280006098200018436800060b620001806480006098e000182628000607660001830f8000600060001827d800060a66000181e4800060796000182648000610860001827a800060b7e000182f9800060aa200018261800060c1a0001800e800060a6e0001845f80006006a0001829e800061006000184028000602c60001839c800060632000180758000606720001834e800060002003d8076801c2006b00c9001ac1544006b0027001ac03ac006b00ef001ac050c006b0831001ac142c006b041700594001e0986000782608001e085a0007821581832000b00690002c0074000b05370002c000c000b08bf0002c1594000b04c50002c127c000b049b0002c130c000b04c10002c0134000b00050003c10b4000f042f0003c1024000f042b0003c0824000f06090003c187c000f01390003c0f24000f00290003c16e4000f00350003c02d4000f009d0003c001c007b0395001ec0e0c007b0619001ec1b5c007b0297001ec0864046d00358002800d607fe00358201800d608560035811a800d6078a00358334800d60b7e003582f9800d60aca00358260800d6098600358216800d60c12003581e4800d6081200358262800d6085e0035830f800d60052003582dc800d6117e00358034800d6009a00358104800d6026a0035800e800d60a6e00358001800d60a7a00358401800d6100a003580b1800d60e720035818a800d6066a0035834e800d6000200708003c06dc000f01390003c10ec000f04370003c02d4000f009d0003c0e54000f03830003c233c000f088f0003c0ebc000f036b0003c1ad4000f014500d340016009a00058034800160aca000581e880016079a0005826280016092e0005825f800160982000580028001e0b720007817f8001e05fa000782978001e0fc2000784398001e01aa000780678001e099a000782cb8001e10d20007844a8001e0c02000781738001e0b7e000782e08001e0a66000782a98001e0792000783328001e10ee0007802581882000b00070002c0014006b004d001ac01a4006b0003001ac22fc006b03d1001ac126c006b0499001ac125c006b04bf001ac130c006b049d001ac1304006b00fd001ac20c4006b050b001ac0b74006b02db001ac00f4006b00350037c0f2400df06710037c170400df05fd0037c233400df08c70037c16fc00df057d0037c17cc00df05e90037c177c00df06130037c18a400df073b0037c081c00df06970440400f605b6003d8002800f6004e003d8026800f600d2003d8001800f60aca003d81e8800f605c2003d8262800f60936003d824c800f6092e003d825f800f60986003d8260800f60c1e003d830f800f6086a003d8219800f6091a003d8248800f60aa6003d8428800f60b82003d8080800f6119a003d82d9800f60596003d837e800f6007a006f805a801be067a006f8085801be0832006f8033801be0162006f82eb801be0156006f83b1801be0ebe006f8103801be0e6e006f803880c72006b0877001ac22fc006b0007001ac0134006b0069001ac000c006b00fd001ac142c006b0005001ac1314006b0497001ac1594006b001d001ac14dc006b052b001ac127c006b049d001ac01d4006b06d5001ac0294006b00350037c214c00df00b50037c03c400df074f0037c040400df006f003fc175c00ff06d3003fc233c00ff05f7003fc0e4c00ff05bf003fc1fcc00ff007f008dc13340237084d008dc0a4c023702a10157401be117e006f8003801be009a006f8034801be0006006f807e801be0a16006f8002801be1062006f82b2801be07a2006f8262801be0982006f8085801be020e006f8434801ba0203001d0080c14dc020305650080c0f44020304c50080c12fc020304c10080c17040203088d0080c233c020305d70080c042c020301070080c21a40b6500f18034803c6009a00f18002803c6016a00f1845f803c6000e00f18001803c601fa00f18285803c6106200f18013803c6058200f1800e803c60a6e00f182b2803c607a200f18262803c6098600f18260803c600ba00f1802f803c6007e00f18227803c610d200f18306803c600de00f18446803c6021600f184678175a016b0027005ac0b04016b06fd005ac00f400b900b38160802ce05da00b38227802ce089600b3802f802ce01d600b383a5802ce031201768037c009c00df00690037c007400df05370037c131400df049f0037c12fc00df04c30037c127400df04c10037c225400df05b30037c16fc00df05c10037c183400df085b0037c044400df05c90037c213400df02a10037c1cf40485) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x495000ec124c003b0717000ec1c6c003b06d3000ec1c44003b0555000ec14dc003b0503000ec0b04003b071f000ec2044003b0169000ec144c00b9000581db800160ec60005815e8001609a6000582678001609360005824c8001605360005838d8081a000704d30001c133c0007049b0001c1264000702db0001c0424000701070001c18a4000703b70001c1d8c0007029b0001c1c6c040d0001825f800060986000181e880006117e0001800180006003a0001829b8000600d2000180028000609f600018003800060002004b82188012e10e6004b83058012e0b72004b81e28012e01fa004b82bc8012e0f96004b8025801360a16004d816d801360212004d8083801360c52004d81db801360da6) (ReplayFast.packedGroup 2 0x26c13dc009b05bb0026c047c009b04950026c124c009b004b0026c233c009b08030026c17dc009b08110026c0104114d004b829b8012e0396004b83c08012e05a60554800ec10ac003b04bf000ec130c003b0431000ec182c003b03c5000ec1404003b0303000ec13dc003b05bb000ec047c003b))))
def a7 : List (Nat × Nat) := [(0,0x24c0c2007), (1,0xb4c0e504981840b2057), (2,0xe506c0264126078), (3,0x1b14126055), (14,0x15f823c10107c8394126080030815c09e020), (26,0x4001c40dc06102f016c09e04a024808003e007), (30,0x16106782000e407103701780ae054028008003e007), (37,0x2fc0fe067828012608003b01b80c205e), (38,0x3629920afc17e08f03e414009304001d80dc06102b813c040004), (89,0x23c08003881b80d005e02e816c0a004f023008003e00e), (90,0x23c05e01b808003e007)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d70026c041c009b004d0035c184c00d705df0035c179c00d705e90035c1ad400d705f30035c01fc00d705bf0035c06dc00d7050b0035c03cc00d700f9044a401360866004d82628013610ee004d83108013609ee004d82dd801360c46004d829a801361176004d82eb80136020e004d825f801360f1e004d833d8013605d2004d824b801360cf2004d84268013606c6004d840f801360b52004d800e80136023e004d8215801360986004d8218801360c16004d81e28013605c2004d824c80136093a004d8026801ae00ea006b803f801ae0362006b80db801ae0a16006b8099801ae01e6006b807c801ae05ba006b808c801ae10de006b8316801ae0b7e006b8440801ae0d0a006b82f9801ae05a2006b8376801ae0e8e006b815a801ae097a006b82f4801ae0b8e006b83d3801ae0b8a006b80358022e0d66008a803fc10cc00ff04c5003fc21dc00ff0621003fc188c00ff0535003fc22ec00ff05d7003fc1e3c00ff04bf003fc125c00ff081f003fc0b9400ff0679003fc13b400ff084d003fc0d8c00ff067b003fc187c00ff04c1003fc06a400ff01a7003fc0bc400ff0199003fc064c00ff0197003fc11b400ff018d003fc14dc00ff0619003fc132c00ff04d9003fc1fac00ff0287003fc169c00ff007f0052c1a54014b06970052c237c014b052d01c6401fe093e007f824d801fe0932007f811c801fe0462038c803ac126c00eb0499003ac12fc00eb04c1003ac0b3400eb06b5003ac1bec00eb0329003ac163c00eb0207003ac12c404c5006f80f1801be036e006f80e5801be0cda050a8026c041c009b04bf0026c13dc009b05bb0026c14d4009b078f0026c19ec009b02e90026c125c009b04c50026c207c009b02e50026c22ec009b06790026c13b4009b011f0026c0b84009b049f0026c1264009b06990026c1ccc009b004d0037c14f400df08d70037c1ce400df06e70037c18a400df062d0037c1bec00df01190037c04cc00df01b70037c069c00df01a90037c063400df01990037c08cc0719004d8399801360e4e004d834c801360bb6004d808380136023e004d817080136093e004d824c80136093a004d81608013600d2004d8026801be0c52006f839d801be0c5a006f83b6801be0232006f8099801be0272006f80db801be0392006f8412801be10fa006f80e2801be031a006f817a801be0466006f812180e3a00d304950034c124c00d305270408401360072004d837d80136057a004d808380136023e004d8170801360986004d826080136009a0069807f801a600d2006f81ea801be0a32006f8023801be0dd2006f809b801be0c5a006f808c804ca00d302c10034c176c00d300010034c0b8400d304950034c124c00d308710034c176400d306250034c1ba400d3062d0034c013c00d301190034c018c00d301390099401360df6004d8160801360e66004d8393801360d32004d80838013609ee004d82dd80136023e004d817080136093e004d824c80136025e004d82c480136036e004d838f801360dfa004d80d3801360a6e004d80c68013611b2004d811980e32003b078f000ec1314003b0497000ec12fc003b02fb000ec1cbc003b06a9000ec188c003b067904264000e09ee000382dd8000e08560003825f8000e0986000382188000e0c16000381e28000e0f1e000383e58000e0006001d817d800760e5e07e88001c000c003b0495000ec124c003b0303000ec0004003b05db000ec1764003b042b000ec12fc003b04c3000ec10c4003b060b000ec0f14003b0501000ec1324003b04c7000ec1294003b04a3000ec14cc003b03c9000ec0f2c003b04f7000ec16ec003b011f000ec1314003b0433000ec187c003b02e1000ec1e3c003b04c1000ec04bc003b0139000ec04d4003b01df000ec062c003b001d0026c0ce4009b02610026c013400d306990034c1c6c00d307e90034c13fc00d302ed0034c210c00d303b70034c01a400df053d0037c204400df05890037c1d2c00df071f0037c1d3c00df05710037c14dc00df03a70037c1b64077500698181801a60dce0069839a801a606a20069818c801a6002a006984198206a009b042b0026c12fc009b04c30026c10c4009b060b0026c0f14009b05010026c0b84009b011f0026c000c009b012f0026c077c009b04f50026c16fc009b05f30026c133c009b04c70026c13dc009b05bb0026c1e3c009b04c50026c013400d3053d0034c200c00d305550034c221c00d307930034c14dc00d307170034c0b4c00d305ed0034c21d400d307e90034c05ac0395004d821580136097e004d8261801360862004d830580136078a004d82808013605c2004d808f801360006004d8097801360272004d824a801360926004d8181801360002004d82ed801360bb2004d825280136093e004d824c80136093a004d8160801361022004d801c801360b12004d80318013605a6004d838f801360e9e004d8027801360a6e004d81d3801360c5a004d8375801361102004d812180136054208da800ec1254003b0493000ec0c0c003b0001000ec1764003b042b000ec12fc003b04c3000ec10c4003b060b000ec0f14003b04f5000ec16fc003b0501000ec128c003b04f7000ec16ec003b02e1000ec126c003b0499000ec0af4003b001d0026c0bcc009b020d0026c013400d302070034c1a5400d307730034c155400d305f70034c204400d300410453401360f1e004d838d801360e76004d839b801360e72004d83f48013606a2004d818c801360a7a004d800a80136003e081a800ec1254003b0493000ec0c0c003b0001000ec1764003b042b000ec12fc003b04c3000ec10c4003b060b000ec0f14003b04f5000ec16fc003b0501000ec134c003b04cf000ec1324003b04c7000ec14cc003b03c9000ec0f2c003b04f7000ec16ec003b04c5000ec10cc003b061f000ec1e3c003b03b7000ec1d8c003b001d0026c1fa4009b029f0026c210c009b02f10026c013400d3073b0034c1cdc00d307390034c0d4400d303190034c14f400d300150034c007c1035) (ReplayFast.packedGroup 3 0x4d824f801360932004d824b801360982004d831180136009a006b834d801ae0e2e006b838c801ae0e36006b8388801ae0d92006b8386801ae0aaa006b82eb801ae0a6e006b8021801ae109a006b8276801ae020e006b80c9801ae0e3e006b8037801ae0e06006b83fb801ae0466006b82fd801ae0bd6006b8020801ae0bbe006b8309801ae0bb6006b8034801ae114e006b80ea801ae0c72006b807281e02009b04f70026c16ec009b00030026c14cc009b03c90026c21dc009b04c50026c10cc009b06230026c14d4009b001d0026c1884009b011f0026c10ac009b04bf0026c130c009b04310026c182c009b03c50026c1814009b03c30026c17e4009b05ef0026c125c009b03630026c22ec009b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x758158801d609da007582b4801d60e0600758119801d607220075841f801d60c3200758283801d6028a06448035c0104114d004d82198013609ee004d82dd801360006004d8299801360792004d843b80136003a004d8262801360c42004d808f801360856004d825f801360986004d8218801360c16004d81e2801360c0a004d81e1801360bf2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x75834d801d609360075828f801d605e2007582ab801d6058a0075838c801d6036e00758179801d605da00758262801d608660075830f801d609320075825f801d605ee) (ReplayFast.packedGroup 0 0x75824f801d60e2e))))))
def a8 : List (Nat × Nat) := [(1,0x362839412606102b813c044020), (14,0x1d041c80cf04982040e4061), (38,0x362824c0e006102b813c044020), (52,0x57e049813c03e00f), (53,0x6c508f024c0ae04f01b808003e00e), (55,0x5e41fc08003f81d80c205e02c013c07c020), (58,0x1c0c2c2101072038016e09304001f40f207102c015c09e036)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe781798039e08d200e78236806b200ff0069003fc10cc00ff04f7003fc16ec00ff0877003fc007400ff00fd003fc0b8400ff011f003fc041c00ff012f003fc04e400ff02c1003fc017c00ff018b003fc06dc00ff01df003fc131400ff061f003fc000400ff0495003fc130c00ff0493003fc130400ff028f003fc039400ff007f0073c017401cf01450073c054401cf03f30073c186401cf05e30073c176401cf076b0073c15a40a1d00c982ed80326086600c9827b803260b7600c9843b80326003a00c9807e8032605c200c9808f80326020e00c9809780326036e00c980ef8032605e600c98262803260c3e00c98169803260e4e00c980648039e0df600e782788039e107e00e7803f8039e0d9600e784018039e00d205888064c1c9c019306950064c126c019304990064c12fc019304c10064c18a40193058f0064c081c019304af01314022e0866008b827b8022e0b76008b80018022e0a66008b81e48022e10ee008b800e8022e009a008b807e8022e05c2008b808f8022e020e008b80978022e0316008b80db8022e03be008b81768022e0856008b825f8022e0986008b82188022e0c16008b81e28022e0c0a008b81e18022e098a008b830f8022e0002008b82608022e0be6008b82df8022e019e008b841f8022e01ca008b80a78022e028a008b84378022e0cde008b806b8022e02b6008b80bc8022e0e96008b8045803260e4e00c9803f803260dae00c98401803260bf600c9802e80326008200c98073818f2011705330045c0f24011704c50045c10cc0117061f0045c130c011705f30045c16fc011700cf0045c20fc011702ed0045c062c011701b70045c03940117014f0045c21bc011701450045c19bc0117015b0045c05e40117069d0045c1d2c011700d70045c10ac011704bf0045c10c40117060b0045c0f14011706070045c1434011706050045c0f0c011705f90045c17bc011705e50045c125c011706150045c1774011704f70045c16ec0117078f0045c1254011704930045c13040117008b0064c1a64019305550064c0174019302b70064c0094019300e70064c2044019306270064c18f4019305a30064c00e4019301ff0064c07a40c55005d8160801760286005d809c8017601d6005d822380172011705330045c0f24011704c50045c10cc0117061f0045c130c011705f30045c16fc011700cf0045c20fc011702ed0045c062c011701b70045c03940117014f0045c21bc011701450045c19bc0117015b0045c05e4011706bd0045c1a740117074b0045c124c011704950045c10ac011704bf0045c10c40117060b0045c0f140117050d0045c21c4011701df0045c04e4011702f30045c13dc011705bb0045c1814011703c30045c125c0117008b0064c032401e305c50078c177c01e306130078c176c01e305d90078c189401e308050078c1e1401e302c10078c01a401e3062d0078c013c00bd00c9826280326092e00c9827b803260b7600c98295803260a6600c981e480326086600c9830f80326098600c982f9803260b7e00c9806780326107e00c9817680326031600c980db8032601ca00c980a78032610de00c980a2803260cde00c980ad8032602f200c98377803260d3a00c9830c8032602a200c9824980326092a00c9821580326097e00c98218803260c1600c981e2803260a1a00c9843880326027200c9830280326078600c982fc803260f1e00c98064803c60c2600f182ed803c60c4a00f182f8803c6100a00f180fb803c600d200f18115803c60ef200f18035803c6043203668072c0bcc01cb02ed0072c06a401cb075f00bb4033e080200cf8202821ba019305f30064c16fc0193018b0064c06dc019301390064c14cc019303c90064c10ac019304bf0064c130c019304310064c182c019303c50064c1814019303c30064c1314019304330064c187c0193028f0064c0324019f05fb0067c155c019f05690067c0b14019f06190067c141c019f0145032240326051e00c9826280326092e00c9827b803260b7600c982958032605e600c98176803260a6600c981e480326085600c9825f80326098600c98218803260c1600c981e2803260c0a00c981e1803260bf200c982f780326086600c9830f803260dfe00c980d480326029e00c980a28032602a200c98437803260c3200c98337803260bce00c980ad8032602f200c98377803260be200c983bc80326114a00c9815b801aa011705370045c010c011701690045c072c0117072102fd401d608660075827b801d60b7600758001801d60a66007581e4801d610ee0075800e801d6009a0075807e801d605c20075808f801d6020e00758097801d6036e007580ef801d608560075825f801d6098600758218801d60c16007581e2801d60c0a007581e1801d60bf20075824b801d60d360075838b801d60e320075838d801d600ea008b82ed8022e0c26008b82ef8022e0bd2008b804580326014a00c98368803260a6e00c980b48012a014b02f30052c1314014b049f0052c1264014b04bf0052c2134014b04ed0052c1c0c014b023302f54022e0856008b825f8022e0986008b82188022e0c16008b81e28022e0c0a008b81e18022e093e008b824d8022e05e2008b80cc8022e0a3e05fa803ac13dc00eb05bb003ac1c6c00eb0717003ac155400eb0433003ac14cc00eb03c9003ac21dc00eb001d003ac03f400eb02e1003ac047c00eb0107003ac04bc00eb01b7003ac050c00eb01df003ac04e400eb02f3003ac10ac00eb04bf003ac130c00eb0431003ac182c00eb03c5003ac181400eb03c3003ac131400eb061f003ac000400eb049f003ac126400eb0495003ac124c00eb0069003ac01ac00eb00750045c0c04011703970045c17ec011705d90045c20fc0117007f0045c1b440117084d0045c13b4011707f70045c1c0c011704450045c065c011700eb0045c037c0cdd007f827b801fe0b76007f808f801fe0a6e007f80c98012a00eb0717003ac1a6c00eb02f3003ac21dc00eb04c5003ac01d400ff0043003fc1b441099) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7f841f801fe01ca007f80a8801fe0bc6007f80a2801fe0cde007f80a7801fe0bb6007f809c801fe05da007f8215801fe00d2007f8035801fe00fe00f183a5803c60de200f180bc803c60bda00f180ad803c6111e00f1844a803c60b7e05f6803fc047c00ff0433003fc13dc00ff05bb003fc21dc00ff001d003fc03f400ff02e1003fc041c00ff012f003fc077c00ff04c5003fc187c00ff01b7003fc039c00ff083f003fc1e0400ff0537003fc176c00ff0069003fc0b0400ff018b003fc039400ff0145003fc186400ff00c9003fc04e400ff0001003fc125400ff04c3003fc124c00ff04c1003fc017c00ff0589003fc18a400ff005d003fc01fc01e303f30078c1a6401e305d90078c15a40a1d) (ReplayFast.packedGroup 2 0x6702ef0019c10ac006704330019c1204006701590019c056c006700eb0019c111c006700490019c0f64006700330078c194c031d007f82f4801fe0866007f827b801fe0b76007f8299801fe0792007f843b801fe003a007f807e801fe020e007f8170801fe023e007f8097801fe036e007f80c5801fe098a007f830f801fe01ce))))
def a9 : List (Nat × Nat) := [(25,0xa7046013007503881b80da06b03201780b0057028013c090038010007403200e), (46,0x5840dc05e02b814009e04a01f008003e00e), (58,0x6c5080824c0f206102b813c044020), (63,0x6c531016981c809303c81d80e206102b813c04001f), (69,0xd8a62104981e40ec06102b813c044020), (82,0x74131117e42f00fc07202f017009304001e40ec058), (100,0x38196981c80bf04981e40ec071030815c09e020), (103,0x33983680ca057), (114,0x2f017004001e40ec07103701a00b0050), (115,0x2f008003c81d80ca058)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88d007fc0e6401ff0533007fc013401ff00c901e4403ce09ee00f382dd803ce0a7a00f383c9803ce0a6e00f38215803ce097e00f38261803ce086200f38305803ce078a00f38302803ce078600f38219803ce0f1e00f38262803ce093e00f3824d803ce092e00f3824e803ce05a600f383a5803ce0e4200f38391803ce0de600f382aa803ce0e3600f38399803ce0e6a00f38373803ce063600f38078803ce008600f3811d803ce05e200f3814a803ce0f4600f3817a803ce048600f381d3803ce0bea00f381c0803ce069600f38266803ce0bd200f3828e803ce03f200f38116803ce0f6e00f381108171201e305370078c1bcc01e307230078c1c8401e302d30078c127c01e3049d0078c0c2c01e3037f0078c0c3401e3021f0122403260a6e00c980b480326031600c981478032603be00c9827b803260b7600c9829e803260f2600c9817680326098a00c98219803260c3e00c9824b80326040a00c980e580326039a00c982f480326033600c982ef803260cde00c983098032608fe00c982ed8032602f200c983ca803260dde00c98024803260f1a05ec8054c022c0153004d0054c14dc015301690054c10cc015304c50054c14cc015303c90054c000c015308770054c1884015300330054c175c015300fd0054c0bb4015304f70054c16ec0153001d0054c10ac015304bf0054c130c015304310054c182c015303c50054c1814015303c30054c17e4015305ef0054c1794015304970054c18540153011f0054c187c015302e10054c1254015304930054c1c7c015301ed0054c144c0153028f0054c02a40193012f0064c04e4019301df0064c19cc019301cb0064c0734019305270064c20440193002b0064c066c019305db0064c19bc019306130064c11fc019305df0064c05e4019305e90064c17c4019306b10064c17ec0193088f02f3402a60e3e00a982ee802a6023e00a98000802a6093600a9824c802a6092a00a98249802a605b600a98084802a6087e00a983c0802a603aa00a98339802a60a4e00a98408802a6003e00a98012802a60c5600a98313802a60e6e00a983b18081a0117004d0045c14dc011701690045c10cc011704c50045c14cc011703c90045c000c011708770045c1884011700330045c175c011700fd0045c13dc011705bb0045c00740117042b0045c12fc011704c30045c10c40117060b0045c0f14011706050045c0f0c011705f90045c17bc011705e50045c125c011706150045c17740117011f0045c00040117049b0045c1264011704950045c124c0117019f0045c1c84011701cb0045c144c011701d50045c0764011701df0045c142c011702db0045c04240117008b0054c01ac015305270054c20440153001f0054c00940153062b0054c189c015307370054c1d8c040d008b82198022e09ee008b82dd8022e0006008b82998022e0792008b843b8022e003a008b80268022e01fa008b808f8022e0a16008b80828022e0212008b816d8022e0856008b824d8022e0932008b824b8022e0a7a008b83c98022e011600a9844a802a60b7e00a982f9802a60bd200a982ef802a60c2600a98314802a60e7202068045c03f40117011f0045c142c0117043d0045c1424011701690045c1c84011701ed0045c067c011702cb0045c0bb4011704f70045c16ec0117078f0045c1314011704970045c2104011703210045c1094011707fb0045c0adc011701790045c1e540117075f0045c1bbc011700a90045c0924011702c50045c1ca40117051d0115401d601fa0075808f801d6098600758260801d600d600758020801d601de0075809c801d60c7200758075801d6106200758082801d6083e086e8019c0134006700fd0019c10cc006704f70019c16ec006700030019c14cc006703c90019c21dc0067001d0019c047c0067042b0019c12fc006704c30019c10c40067060b0019c0f14006706050019c0f0c006705f90019c17bc006704c50019c187c006702e10019c127c0067049b0019c125c006701070019c04bc0067013d0019c01d4006700330045c0bc4011701990045c064c011704450045c1124011701970045c14dc0117008b0064c176c019306130064c177c019305e90064c17cc019305fb0064c16fc019306d70064c033c0193031f0064c147c019302370064c20fc019306190064c14f4019307690064c0b14019302190064c179c019305f10064c1ac4019306f10064c00ac0b55008b82198022e09ee008b82dd8022e10ee008b800e8022e01fa008b81708022e023e008b80838022e025e008b80c58022e0286008b809a8022e0272008b81768022e0856008b825f8022e0986008b82188022e0c16008b81e28022e098a008b830f8022e093e008b824d8022e0982008b803f8022e00c6008b81ed8022e0816008b82868022e0a1e008b841f8022e0c32008b83378022e0b7e008b836b8022e0ad2008b80758022e046e008b81668022e0f9e008b83b48022e0902008b81628022e0d62008b80a88157a00c7007f0031c03f400c702ed0031c000400c704950031c124c00c708710031c176400c7008b0031c189400c708050031c0b0400c706730031c018c0193074b0064c0fcc019305870064c20fc01d5008b807e8022e0426008b84058022e107e008b81f7803aa00ff0495003fc124c00ff0527003fc204400ff0871003fc20cc00ff08050312400ce08660033827b800ce0b7600338001800ce0a66003381e4800ce10ee0033800e800ce009a0033807e800ce05c20033808f800ce020e00338097800ce0316003380db800ce02860033809b800ce05e600338176800ce098a0033830f800ce08560033815d800ce092e00338045800ce0bd2003382ef800ce0c26003382ed800ce019200338073800ce107e00338072800ce029e003380a2800ce0cde0033803f800ce0a7a003382aa800ce0e7200338373800ce0e6a00338314800ce0c5a0033837d800ce035600338024800ce0d3a003380bc800ce02b600338019803c60a4e05b48024c130c009304c10024c14640f85) (ReplayFast.packedGroup 3 0x10782158041e092e010780848041e020a010781938041e0c52010781928041e0c26010783fd8041e0bbe0107844a8041e0bd2010782df817ca0203053d0080c13dc020305bb0080c130c020304310080c174c0203042b0080c10cc0203078f0080c1314020304bf0080c05a40203053b0080c05bc020301730080c0134020304fb0080c1704020305410080c15cc020308870080c1ca4020301f90080c170c0203071b0080c14e402030623033b403fe03be00ff827b803fe0b7600ff829e803fe0f2600ff829b803fe0e3a00ff808f803fe093e00ff824d803fe01e600ff82a7803fe039600ff8178803fe01fe01018395808ea01ff01df007fc14dc01ff071d007fc047c01ff00f3007fc153c01ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13d000ac1e3c002b02bb000ac1e6c002b0015000dc195400370335000dc0dec0037079f000dc08a40037036b000dc0874003702c7000dc0b140125000d8040800360706000d818780036065a000d82f680036068e000d840d8003600e2000d82f9800360036000d800680406112a05be807fc14dc01ff0101007f4041e0e3a010780948041e0a16) (ReplayFast.packedGroup 0 0x2b0135000ac1a24002b02b5000ac0f5c002b))))
def a10 : List (Nat × Nat) := [(6,0x8802b813809804982400e206102800b804000e), (10,0x2c20ec07402f01700ae04c024c11006e032014009804801800bc04402000e804401c006), (25,0x362824c0f206102b813c044020), (36,0x2bf024c120010), (49,0x3a11c0cafc1700a704782200ff072033c12608003881840bc04f023008002c004), (58,0xd8a67304981d80e206e030815c09e04601b808003e00e), (63,0xafc0ff067824c09e00f), (69,0x6c507f024c0c205702780dc044020), (84,0x6c507f024c0c2057027808804001f), (100,0xe0616107f039012608003881780ae05002780f804401e), (120,0x10007f02f016c09c049824009e03f), (121,0x17e07f024c0dc05e02b813c07e01e), (127,0x2c20fe04981840ae050027808804001e), (131,0x2c009c04c024c0fe06102b814009e020)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b813b805ae0dbe07ec80b3c0c9c02cf049700b3c0cd402cf04bf00b3c130c02cf04c100b3c058c02cf04f900b3c16ec02cf033900b3c18a402cf061300b3c177c02cf05e900b3c17cc02cf05bf00b3c0b5402cf089500b3c21ac02cf043100b3c182c02cf03c500b3c181402cf03c300b3c17e402cf05ef00b3c179402cf061500b3c12c402cf05fd00b3c170402cf053700b3c163402cf053300b3c144402cf078f00b3c131402cf049b00b3c126402cf052900b3c059c02d705d500b5c09b402d7086500b5c14f402d7071f00b5c1ffc02d701db03634059e097e0167819a8059e092e016781938059e0c52016783098059e0bbe016782f48059e0be6016782df8059e0bfa016782e08059e0f1e016780198059e0586016783508059e03fe030680b2c058c02cb04f900b2c16ec02cb033900b2c0cec02cb053500b2c131402cb049700b2c0b8c02cb04cd00b2c12fc02cb033500b2c0c9c02cb062900b2c184c02cb05df00b2c17a402cb05f300b2c16fc02cb05fd00b2c170402cb053300b2c1e3c02cb04c100b2c1b2402cb081f00b2c203402cb036300b2c22ec02cb04df00b2c0cfc02cb027f00b2c1f9c02cb02d500b2c09bc02cb026b00b2c225402cb053d00b2c175402cb086b00b2c1a4c006500e1826280386092e00e1825f80386066a00e18193803860c5200e18309803860bbe00e182f4803860be600e182df803860bfa00e182e0803860a6600e181e480386067a00e1830f80386066e00e1819c803860c3200e180b18038609f200e182dd803860a5600e1817c80386099a00e183c7803860daa00e180708059606760165836480596101a0165829c8059609be0165829480ab201c306d50070c131401c304970070c12fc01c303350070c0c9c01c306290070c184c01c305df0070c17a401c305f30070c16fc01c305fd0070c170401c305330070c0f2401c3033d0070c187c01c303370070c0ce401c306190070c058c01c304f90070c16ec01c3052b0070c133401c302ed0070c03d401c300e100b2c1a7402cb06bd00b2c0c1c02cb032b00b2c08840f0500f5807a805960aa208948070c0be401c303c90070c21dc01c304c50070c1f4c01c307c70070c1f4401c3001d0070c09ac0ba900738176801ce01ea00738095801ce0842017a8036c0cd400db03390036c0c9c00db04970036c18a400db06130036c177c00db05e90036c17cc00db05bf0036c12fc00db05fd0036c170400db05330036c0f2400db04c50036c0cf400db061f0036c0cdc00db06190036c058c00db00c70036c20fc00db06f10036c1bbc00db002b0036c01b400e7032f0039c01cc01c3064102d54031e09f200c782dd8031e098a00c782608031e018e00e182838038610d208948036c1bbc00db04bf0036c0cd400db04970036c0c9c00db06290036c184c00db05df0036c17a400db05f30036c16fc00db05fd0036c170400db05330036c0f2400db04c50036c0cf400db061f0036c0cdc00db03390036c186400db01630036c13e400db05bb0036c20fc00db02ed0036c21dc00db06d70036c233c00db033f0036c1cb400db006d0070c16ac01c301870070c190401c300e103e3401b60596006d824f801b60936006d8162801b600da0165811e805960ed2032880b1c125c02c7032700b1c18a402c7061300b1c177c02c705e900b1c17cc02c705bf00b1c0ce402c7033500b1c131402c704c100b1c16e402c7033300b1c0bfc02c702fd00b1c033402c7050700b1c21a41129014d811b805360d2a02388099c14cc026707150099c1b24026705d50099c1a4c0151012b841f804ae01ea00ea8094c0104025300390094c14cc0253049b0094c1264025307370094c07a4025308670094c082c025305d50094c1d8c025307730094c1a4c0253003301cf4038e01f600e3800781e72007f0497001fc10ac007f04bf001fc130c007f0431001fc182c007f03c5001fc1814007f03c3001fc17e4007f05ef001fc1794007f0615001fc10cc007f02b9001fc1e3c007f02bb001fc1314007f049f001fc126c007f0495001fc124c007f02c1001fc0184007f005f001fc111c007f003f0071c00e401c704410071c112401c700410071c0adc01c705270071c0bf401c705b90071c16ec01c700e30094c148c025308110094c00ac025300250094c176c0253062b0094c184c025307cb0094c1cdc025305df0094c168c025305e90094c17c4025301ff0094c17cc025305fb0094c14740253088f0094c1d44025302b30094c16fc025307730094c179c0253022b0094c08ec025300cf0094c181c025302c50094c1374025304cd0094c0b9c025306630094c05340c8d0121824b80486097e0121824a80486098601218249804860eba0121815f8048605820121816b80486080e0121820180486108e01218218804860c16012181e2804860c0a012181e1804860bf2012182f7804860bca0121830a804860bba012180918048600c20121802f80486088e0121801f8048605fa012182dc8048610220121800f80486004a012182ed804860c4e012183e580486024205968091c110c0247012b0091c0bf40b71012180908048e0572012383c78048e092a012382498048e0582012380308048e00be012382238048e00720123815b8048e05fa012382dc8048e0b76012384088048e04b6012383158048e0e6e01fe8090c1254024304930090c0b04024301e90090c12ac024302ff0090c16e40243012b0090c01840243005f0090c00e40243062b04084047e059e011f81fc8047e07f600b8808dc1be40237075d0192404060a1201018415804060dee03248049c05940127016703374006e05da001b820d8006e0826001b80bb8006e05fa001b80b6816e2002b0135000ac0034002b0081000ac062c002b072f000ac0bb4002b0177000ac0b94002b0179000ac0ba4002b028f000ac0004002b0497000ac1a24002b0071000ac10a4002b02b3000ac106c002b0015000dc0d340037062d000dc225400370613000dc16fc003705df000dc17cc0bd1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17b829d805ee0322017b80b9805ee0b2e017b816b805ee0cfe017b844a805ee0e2e017b838d805ee01f2017b8085805ee02aa017b8025805ee03be050a80b9c058c02e704f900b9c16ec02e704bf00b9c0ce402e705a900b9c0bb402e7033500b9c125c02e7032700b9c18a402e7061300b9c177c02e705e900b9c17cc02e705bf00b9c17f402e705c100b9c1e3c02e704c100b9c0b5402e704b100b9c225402e7086b00b9c013402e7069300b9c1a8402e7053d00b9c20d4060d016b825f805ae0b52016b829a805ae05da016b8262805ae092e016b8266805ae0f1e016b8261805ae0baa016b83ee805ae0cf2016b840f805ae06c6016b845d805ae0cfe016b8172805ae04fe016b8256805ae04e6) (ReplayFast.packedGroup 2 0x165825f80596066a0165824b80596064e01658314805960c26016582ef805960bd2016582f9805960b7e016582fe805960b82016580b1805960af20165819c805960a66016581e48059610ee0165819e8059609f2016582dd80596003a0165817680596098a0165817180596099a016583c78059605ca016580b2805ee0a6e))))
def a11 : List (Nat × Nat) := [(10,0xb082f01700ae04e026012609003881b80c2050011008002200e), (13,0xb802000e205002480c005e009), (31,0x47819009304881780ae03e011008003e01a), (54,0x1fe0e604c024c0ec07103400bc03e018), (57,0x1d08e061700a703900e206e03401900bc04f026811806000e), (73,0x1d08e060e403881bc0c802f), (99,0x339839012606702a013c08e022), (112,0x17007f839815e09804981b80d0018), (113,0x22004f02480a403e011), (122,0xce609303881500a204f), (128,0x16004e026012608003081780b8050), (141,0x9c04c024c04201f), (143,0x27403e01e00ec04601a), (144,0x8f024c09a03e011007c03a01a), (145,0x17c0ae01f), (148,0xd8a0c904c824c122057027808803e017), (149,0x3a11c0c29c0e403881900bc04f026812808c00e), (153,0x36284041e209302b813c04401f), (166,0x1ec0b7059029812c036), (177,0x98049819c09c018), (178,0x7883a413009303c819c0c2018), (179,0x4001fc0e906f834019209804982000f206701e00e0060018), (181,0xdde0f107303901bc0cf04981c80c8060), (185,0x7883a4192098049819c0c2018)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1806c803860b2e00e1816b80386112a00e180a38038602c600e1827c803860b7600e1804c803860baa00e1800e8038605be00e1807a80386066e00e1830f80386107e00e1817180386098600e1826080386029200e183e3803860dde00e18196803860f1a00e18070806360582027080a4c1e3c0293016300a4c13e4029305bb00a4c14a40293033900a4c12fc029300d900a4c165c0293017300a4c0c940293033500a4c125c0293032700a4c18a40293061300a4c177c029305e900a4c17cc029305bf00a4c17f4029305c100a4c14cc029303c900a4c21dc029304c500a4c0cf40293016500a4c188c029302d700a4c22540293014700a4c0264029305d500a4c00740293024d00a4c0b7c029300f500a4c031c029304c300a4c13040293018b00a4c0524031b010100c6c0414031b01130306405ce0572017383748146a020302b90080c1e3c020305090080c040402e702c3028d4052603160149815c805260f1e01498455805260c6e01498159807fa01b304bf006cc0cd401b30497006cc0c9c01b30629006cc184c01b305df006cc17a401b305f3006cc16fc01b305fd006cc170401b30533006cc026401b305d5006cc000401b302df006cc058c01b30339006cc0f2401b30877006cc131401b3033d006cc059401b30623006cc03d401b304f9006cc16ec01b300c7006cc187c01b304c1006cc130c01b30511006cc0cdc01b30495006cc124c01b302d5006cc225401b3086b006cc10c401b3060b006cc0f1401b30605006cc0f0c01b305f9006cc17bc01b305e5006cc185401b3062b006cc176401b300d900a4c05cc0293018d00a4c0c1c0293014900c7c0b0c031f073500c7c1ba4031f053d00c7c0c94031f006900c7c1f64031f014300954052606720149819b80526098201498261805260a220149826280526067a0149830f80526097e0149819a80526092e01498193805260c5201498309805260bbe014982f4805260be6014982df805260bfa014982e0805260a66014981e48052602c6014980638052609f2014982dd8052610ee014980b2805260c460149807a8052605be0149804c8052605aa0149844a8052610d601498218805260c16014981e2805260c0a014981e1805260bf2014982f7805260bca0149830a805260c560149824a805260926014982ea805260002014982ec8052602e6014980c680526060e0149806c80526003a01498126805260a520149841f805260f1e014980bd805260652014980a48063e0f8e018f80c48063e0256018f84088063e0fae018f844380cb2031b00d900c6c2184031b001700c6c20cc031b012b00c6c03b40a09017b815c805ee03d601fe80b9c0cd402e704bf00b9c130c02e7032700b9c130402e7016300b9c13e402e705bb00b9c0ce402e7049700b9c18a402e7061300b9c177c02e705e900b9c17cc02e705bf00b9c0b5402e7089500b9c21ac02e7043100b9c182c02e703c500b9c181402e703c300b9c17e402e705ef00b9c093402e7025100b9c14a402e705fd00b9c170402e7053300b9c0f2402e7087700b9c131402e7033d00b9c059402e7062300b9c0b8c02e704cd00b9c1e3c02e7069d00b9c1af402e706b100b9c1bbc02e7030700b9c0cac02e7032900b9c0cb402e701eb00b9c088402e701ff00b9c1c9c0f610099816f80266066a0099824b80266064e00998314802660c26009982ef802660bd2009982f9802660b7e009980b18026606720099825f802660bfa009982e0802660a66009981e48026610ee0099826280266067a009980b2802660c460099807a80266066e0099830f80266107e0099827c802660b760099806380266098200998261802660a220099824a802660926009981368026604d60099829e802660a6e0099838f802660e62009980b9802660b2e0099816a80266112a00998435802660862009980cd802660c16009980e580266078a009980ea8026603ba009980f0802660c0a009981e1802660bf2009982f7802660bca0099830a802660c5600998034802660256009982108026601b2009980bc802660bb2009983ac8026202e7033900b9c12fc02e7033500b9c125c02e7032700b9c18a402e7061300b9c177c02e705e900b9c17cc02e705bf00b9c17f402e705c100b9c14cc02e703c900b9c21dc02e704c500b9c0cf402e7016500b9c188c02e7016300b9c13e402e705bb00b9c09ac02e7053700b9c1cc402e7026d00b9c14f402e7071f00b9c093402e7052900b9c0b7c02e700f500b9c0cdc02e7061f00b9c20fc02e7085300b9c127c02e7049b00b9c0b5c02e7016700b9c225402e707af00b9c051c02e701e100b9c072c02e707ff00b9c0bc402e7019b00b9c067402e705d700b9c224c02e7032f00b9c0cc402e7076500b9c1b940475016783c78059e0d3a0167835e8059e060e016781958059e0db6016780f88080202cb016300b2c13e402cb05bb00b2c0ce402cb04c500b2c125c02cb02e300b2c133402cb033700b2c12fc02cb033500b2c0c9c02cb062900b2c184c02cb05df00b2c17a402cb05f300b2c16fc02cb05fd00b2c170402cb053300b2c0f2402cb085300b2c0cf402cb078f00b2c0bb402cb053500b2c16a402cb016500b3c175402cf07dd00b3c05ac02cf08b900b3c207c02cf036300b3c22ec02cf07df00b3c09ac02cf02e500b3c0ca402cf033f00b3c09fc02cf032b00b3c1e5c02cf06b500b3c1acc02cf06c500b34059605da016580b18059609f2016582dd8059606720165826280596092e0165817180596099a0165819b80596097e0165819a80596064e01658314805960c26016582ef805960bd2016582f9805960b7e016582fe805960b820165829980596079201658429805960f1e016580bd8059602e6016580b2806360b2e018d82eb806360e22067e80bdc12fc02f705a900bdc14d402f702ed00bdc17f402f705c100bdc1e3c02f704c500bdc125c02f704c100bdc207c02f7029100bdc1c5c02f7028100bdc055402f7059700bdc013402f702d500bdc21a41129) (ReplayFast.packedGroup 3 0x5c1004cc14cc013303c9004cc21dc013304c5004cc0cf401330165004cc188c013300f5004cc0cdc0133061f004cc20fc013304f9004cc16ec01330499004cc130c0133049d004cc1304013302df004cc026401b305d5006cc007401b300d90070c165c01c302d70070c225401c301470070c03840293030700a4c1a74029306a100a4c1f1c0293017f00a4c062c0293058b00a4c04bc029302dd00a4c04140293041900a4c18340293002d00a4c044c029302b500a4c1a14064900e1819c80386097e00e1819a80386092e00e18193803860c5200e18309803860bbe00e182f4803860be600e182df803860bfa00e182e0803860a6600e181e48038610ee00e1826280386067a00e180b2803860c46))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8309800b60bbe002d82f4800b60be6002d82df800b60bfa002d82e0800b60932002d8261800b6093a002d8260800b6020a002d820c800b60c1a002d801680366022600d9815a803660d0a0324804cc0cd401330497004cc0c9c01330629004cc184c013305df004cc17a4013305f3004cc16fc01330163004cc0ce4013304bf004cc17f40133) (ReplayFast.packedGroup 0 0x2d816e800b6060e002d8350800b6097e002d819a800b6092e002d8193800b60c52))))
def a12 : List (Nat × Nat) := [(22,0x44013009304801840ba0590280124060018), (76,0xdf04c024c0ce018), (128,0xb0033c19a098049824411c08003081780b8050), (178,0xf104c024c0ce018), (179,0xe1068033413009304701c4062018), (185,0x19e0cd058027412208e), (189,0x3401920b0054828012208e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x895006cc213401b3088b006cc07f401b30147006cc1a9c01b3032d006cc0acc01b306ef006cc18dc0f8d0051825f80146066a0051824b80146064e00518314801460c26005182ef801460bd2005182f9801460b7e005182fe801460b82005180b180146005a0051800c8014601320051827c801460b7600518366801460f320051817080146057200518407801460db60051819c801460b46005182998014607920051843b80146098a0051819e8014602ca005183118014605c6005183c78014609820051816a8014604ba0051825780146112a0051819f8014603fe0051843580146028a005180cb8014603ee0051803680cb2005b05330016c130c005b04c10016c158c005b058d0016c15e4005b053d0016c14dc005b081302ea4006601320019819c80066097e0019819a80066092e00198193800660c5200198309800660bbe001982f4800660be6001982df800660bfa001982e0800660a66001981e48006610ee0019826280066067a001980b2800660c46001980b18006609f2001982dd8006605c60019826680066066e0019842980066005a001982d28006600320051817d801460e5a00518398801460d4e005182eb801460a6e005181a0801460fca005182928014604ca00518393801460b2e0051812e8145a00330339000cc12fc00330163000cc13e4003305bb000cc00b4003305a5000cc0cd400330497000cc0c9c00330629000cc184c003305df000cc17a4003305f3000cc16fc003305fd000cc170400330533000cc0f2400330877000cc13140033033d000cc059400330623000cc0c1c0033069d000cc0264003300f5000cc0b8c003304cd000cc1e3c003300d9000cc06040033017f000cc061c003300e1000cc2254003302d5000cc165c003300f3000cc006400a306dd0028c1b7c00a3053d0028c0c9400a3001f0028c141400a3079b0028c209400a302b50028c0cac00a303310028c0a14112d0019804c80066060e0019819c80066097e001980b18006609f2001982dd800660b4a00198079800660b2e0019819a80066092e00198193800660c5200198309800660bbe001982f4800660be6001982df800660bfa001982e0800660a66001981e48006610ee0019826280066067a001980b2800660c460019834e8006605c600198266800660f1e00198260800660efa0019825c8006604ce0019825d80066064a001980978006600320051819580146112e005181988014602920051800f8014600a2088480a4c02640293033700a4c058c029304bf00a4c0cd40293049700a4c0c9c0293062900a4c184c029305df00a4c17a4029305f300a4c16fc029305fd00a4c17040293053300a4c0f240293033900a4c13140293033d00a4c187c0293087700a4c05940293062300a4c20fc029304f900a4c16ec029304c100a4c130c0293051100a4c0aec0293053d00a4c19ac0293088700a4c15540293072b00a4c0adc0293032d00a4c0b4c029304fd0197404be060e012f819a804be092e012f8193804be0c52012f8309804be0bbe012f82f4804be0be6012f82df804be02c6012f819c804be097e012f82fe804be0b82012f8299804be0792012f843b804be098a012f819e804be02ca012f8311804be01ea012f827c804be0b76012f83dc804be1036012f8196804be003e08868079c0ce401e704bf0079c165c01e704c10079c0b0c01e706a30079c1df401e7026701924038601b200e180c48038603c200e1819c80386097e00e1819a80386092e00e18193803860c5200e18309803860bbe00e182f4803860be600e182df803860bfa00e182e0803860a6600e181e48038610ee00e1826280386067a00e180b2803860c4600e18183803860d3a00e180b18038601ea00e1819b803860c3e00e1841f8038609f200e182dd80386018e00e1826080386098600e182888038610d600e18218803860c1600e181e2803860c0a00e181e1803860bf200e182f7803860bca00e1830a803860c5600e1841980386025600e1821080386084600e1841780386058600e183a6803860d3e00e18401803860a7a00e183c980386040a0536806cc0ce401b304bf006cc058c01b304f9006cc16ec01b3002d006cc169401b302e1006cc0cd401b30497006cc0c9c01b30629006cc184c01b305df006cc17a401b305f3006cc16fc01b305fd006cc170401b30533006cc0f2401b30877006cc131401b3033d006cc059401b30623006cc0c1c01b3069d006cc026401b300f5006cc0cdc01b3061f006cc20fc01b302e3006cc133401b30853006cc1e3c01b30495006cc1f1c01b30179006cc1f6c01b30147006cc0ba401b305d7006cc225401b30713006cc0b5c01b30425006cc058401b3015f006cc10a401b30597006cc0cac01b30341006cc097401b3085f006cc09cc01b30325006cc166401b302c3006cc1b7401b30897006cc14f401b30331006cc007c0fe1002d819c800b6097e002d819a800b6092e002d8193800b60c52002d8309800b60bbe002d82f4800b60be6002d82df800b60bfa002d82e0800b60a66002d81e4800b610ee002d8262800b6067a002d80b2800b60c46002d8183800b60d3a002d80b1800b601ea002d819b800b60c3e002d841f800b609f2002d82dd800b60982002d82ea800b6003a002d8350800b6005a00d983e38036602f200d980a380366112a00d9843580366084a00d98214803660b1600d9809a8036603be00d9840d80366101600d9800f8036601e600c88016c0c1c005b04bf0016c0cd4005b04970016c0c9c005b06290016c184c005b05df0016c17a4005b05f30016c16fc005b05fd0016c1704005b05330016c1754005b06a10016c0ce4005b03c90016c21dc005b033d0016c058c005b04f90016c16ec005b001d0016c1314005b01650016c188c005b069d0016c03d4005b03370016c187c005b083f0016c1304005b017f0016c0784005b018b0016c162c005b012f0016c00b401b30895006cc21ac01b30427006cc206c01b3080b006cc007c01b30537006cc03cc03d9) (ReplayFast.packedGroup 3 0xd9825d80366112a00d9810080366111600d980a380366056e00d980fa80366065a00d9829e803660de600d9837780366023600d983e380366030200d980f080366107200d9833980366039600d982248183200a304bf0028c0cd400a304970028c0c9c00a306290028c184c00a305df0028c17a400a305f30028c16fc00a305fd0028c170400a301630028c00b400a300190028c1b6c00a304f90028c16ec00a303390028c168c00a302b90028c026400a305330028c0f2400a308770028c131400a3033d0028c059400a306230028c03d400a303370028c187c00a3083f0028c031c00a3078f0028c1b3400a3077f0028c1e6400a302db0028c014401b30597006cc0b5c01b30265006cc12ec01b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd982fe803660b8200d9829980366079200d9843b80366098a00d9819e8036602ca00d983118036600a200d9829b803660e6200d980b180366005a00d9800c803660db600d9827c803660b7600d982d180366057200d9804c8036601ea00d9819b803660c3e00d9841f803660f1e00d9826180366098200d982cb803660efa00d9816b8036604ce) (ReplayFast.packedGroup 1 0x366067200d9825f80366066a00d9824b80366064e00d98314803660c2600d982ef803660bd200d982f9803660b7e))))
def a13 : List (Nat × Nat) := [(12,0x130093048019c0bc018), (22,0x362824c0be04f), (40,0x1fe0e104c024c0ce018), (108,0x1c20c804c024c0ce018)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62b007bc0cb401ef00d9007bc0c1c01ef00f7008bc1f5c022f0877008bc0264022f0623008bc056c022f002d008bc14f4022f006d008bc0b0c022f06dd008bc1b9c022f05d5008bc0c94022f01170346401b60aaa006d8401801b605a6006c8097c1c5c025f071b02aa402660fea009982dd802660f1e0099826280266092e0099825f8026604f20099804c804be103e012f829e804be0e2e012f838d814c201b304c1006cc1fd401b305bb006cc0b5401b30895006cc21ac01b305b9006cc12fc01b305fd006cc170401b3078f006cc131401b30497006cc0364025f05290097c0404025f00f30097c09e4025f00990097c207c025f053d0097c1c5c025f071b0290404060de20101837980406100a05368079c12fc01e705fd0079c170401e705330079c0f2401e708770079c131401e706230079c1f5c01e7061f0079c01b401e700890079c09ac01e7001d02ea403660fea00d982dd80366097e00d982d1803660b7200d983eb80366098200d9816a80366112a00d9843580366098a00d982fe803660b8200d9829980366079200d984298036610ee00d9830f8036600a200d980fa803660a7a00d9837880366013200d9831180366011200d9800e803660e5a00d982ea803660bae00d9812e8036605f607988044c1bbc0113015b0044c03d4011307d70044c05c4011304bf0044c17f4011305c10044c00b4011300d70044c14cc011303c90044c1254011304930044c05e4011305810044c062401130089006cc04ac01b300a102ec402660fea009982dd802660b72009983c780266098a0099824b80266097e0099813c802660266081e8036c14dc00db01710036c12fc00db05fd0036c170400db002d0036c131400db06230036c03d400db015b0036c1bbc00db07310036c06bc00db01790036c07840399005183fa801460b72005180b8801460942005182618014605ce0051824a8014605aa0051844a8014601ae00518259801460b760051812380146097e005182fe801460b8200518016801460a66005181e48014610ee0051826280146092e005184148014604ae005183118014605160051807a8014602b600518377801460a6e00518398801460de6005180bc80146035e005180f080732003304c5000cc0ce400330337000cc12fc00330335000cc125c00330327000cc18a400330613000cc177c003305e9000cc17cc003305bf000cc17f4003305c1000cc14cc003303c9000cc214c00330877000cc0cf40033061f000cc1304003302e3000cc058c003304cd000cc13e4003300c7000cc16ec00330165000cc188c0033083f000cc02640033002d000cc006400a300510036c175400db00d90036c201400db06930036c01b401e702d50079c225401e7086b0079c00cc01e705d70079c233c01e706d30079c0cbc01e701a10079c01d401e702b70079c00ac01e707ef0196401b602c6006d827c801b60b76006d825f801b6066a006d824b801b6064e006d8314801b60c26006d82ef801b60bd2006d82f9801b60b7e006d82fe801b60b82006d8016801b60032006d806c801b6100a006d8262801b60672006d8295801b60a66006d81e4801b610ee006d819e801b600a2006d82ea801b6003a006d82d1801b60132006d80b2801b60c46006d807a801b6066e006d830f801b6107e006d8063801b605c6006d8266801b60926006d8260801b60b2e006d8253801b60b42006d816b801b601c2006d812b801b6112a006d8196801b6056e006d80a3801b60de2006d8377801b600da00f383e3803ce08f600f380c3816aa01b30339006cc12fc01b30335006cc125c01b30327006cc18a401b30613006cc177c01b305e9006cc17cc01b305bf006cc17f401b305c1006cc14cc01b303c9006cc21dc01b3033d006cc058c01b304f9006cc16ec01b30051006cc175401b3001d006cc00b401b30019006cc026401b304c5006cc059401b30623006cc03d401b30337006cc187c01b3083f006cc031c01b302e3006cc133401b304c3006cc124c01b304c1006cc14dc01b300d90079c165c01e704a70079c168401e702d70079c225401e700e10079c0cb401e706f30079c1bbc01e707af0079c061c01e701e10079c062c01e708190079c072c01e7019b0079c11ec01e7060d0079c16ac01e7044d0079c0adc020100e1825f803860b4600e1826280386092e00e1828e8038603ee0256806cc14dc01b304bf006cc0cd401b30497006cc0c9c01b30629006cc184c01b305df006cc17a401b305f3006cc16fc01b305fd006cc170401b30533006cc014401b305d5006cc058c01b3002d006cc006401b30339006cc0f2401b30877006cc131401b3033d006cc059401b30623006cc03d401b30337006cc187c01b3083f006cc13e401b305bb006cc130401b304c3006cc144401b302d5006cc225401b3086b006cc10c401b3019b006cc182c01b303c5006cc181401b303c3006cc17e401b305ef006cc179401b30615006cc18ac01b300e1006cc0cb401b3078d006cc1a4c0151005180b18014609f2005182dd80146097e0051819c80146066a0051824b80146064e00518314801460c26005182ef801460bd2005182f9801460b7e005182fe801460b8200518016801460032005182d1801460132005182998014607920051843b80146098a0051819e8014602ca005183118014601ea0051819b801460c3e0051841f80146018e0051826080146098600518288801460f1e0051836d8014600a200d9829b803660e6200d9806c803ce05aa00f383ea803ce112a00f38435803ce086200f380cd803ce0c1600f381e2803ce0c0a00f381e1803ce0bf200f382f7803ce0bca00f3830a803ce0c5600f38070803ce065a00f3828e803ce03ee00f383c6803ce04ae00f3838f803ce00d200f38385803ce039600f380ee804aa01c304c50070c188c01c305370070c1cc401c304f90070c16ec01c304970070c0b8c01c304cd0070c12fc01c306f30070c1f2401c307d70070c072c01c301d70070c078401c305ab0070c11d40f8d) (ReplayFast.packedGroup 3 0x5182fc801460bde005182f2801460c2a00518315801460b7200518337801460a220051824a80146092600518196801460fae0051806c80146060e0051807b8014605820051834f801460de2005180fd80146109600518079801460baa005182d28014201ef04bf007bc0cd401ef0497007bc0c9c01ef0629007bc184c01ef05df007bc17a401ef05f3007bc16fc01ef05fd007bc170401ef0533007bc0f2401ef04c5007bc0cf401ef061f007bc0cdc01ef0339007bc006401ef0619007bc1fd401ef05b9007bc0b5401ef0895007bc130401ef04c3007bc144401ef066f007bc16ec01ef086b007bc10c401ef060b007bc0f1401ef0605007bc0f0c01ef05f9007bc17bc01ef05e5007bc185401ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x518193801460c5200518309801460bbe005182f4801460be6005182df801460bfa005182e0801460a66005181e48014610ee0051826280146067a0051830f80146066e0051800c801460c3200518260801460fea005182dd8014605aa0051844a8014610d60051804c801460c46005182618014608620051830580146078a00518302801460786) (ReplayFast.packedGroup 0 0x51819c80146097e0051819a80146092e))))
def a14 : List (Nat × Nat) := [(12,0x4c024c0ce018), (40,0xc90570260126018), (54,0x1d04ce60f006782b814009303901ac0a804f02680bc03c00e), (68,0x74233995f81e00e4057024c10007103581900a804f02680f805e004), (76,0x36283c41ce0e4064824c0ae022), (112,0x72037819e0ca06302bc126091), (128,0xcf049824407e02f), (151,0x80833c12601e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5fd0007c1704001f05330007c0f24001f04c50007c0cf4001f061f0007c0cdc001f03390007c0064001f06190007c14bc001f05b90007c005c001f05970007c0b5c001f08950007c03e4001f08770007c0074001f002d0007c14f4001f066f0007c1264001f04c30007c1274001f04c10007c14dc001f016f0007c003c00a3032d0028c1bcc00a300510045c1554011707250045c1cac011706e10045c0cbc011703310045c022c01af01c1006bc183401af01cd006bc077c01af0509006bc0b7401af0113006bc220406490051819b80146098a0051819e801460c3e0051819c80146097e0051819a80146092e00518193801460c5200518309801460bbe005182f4801460be6005182df801460bfa005182e0801460a66005181e480146003200518337801460a6e005180b780146002e005182cb8014605ae0051844a8014601f20051817080146005a0051829e80146098600518260801460e6a0051837380146060e0051819280146004200518352801460b06005180288035e0c1a00d7807f8041a00a302e10028c036c00a301130028c03ac00a3014302c54003e097e000f819a8003e092e000f81938003e0c52000f83098003e0bbe000f82f48003e0be6000f82df8003e0bfa000f82e08003e0a66000f81e48003e098a000f819e8003e0c3e000f819b8003e0672000f800c8003e0c32000f82978003e0b72000f800b8003e0b2e000f816b8003e112a000f807c8003e10ee000f800e8003e025e000f829e8003e0f1e000f81648003e0a3a000f83c68003e03f2000f83948003e060e000f81158003e0ef2000f829c8003e058a000f810c8003e0652000f83118003e065e000f83588003e02a6000f8007801460d72005183e38014603060076800bc12fc002f0335000bc125c002f0327000bc18a4002f0613000bc177c002f05e9000bc17cc002f05bf000bc17f4002f05c1000bc14cc002f03c9000bc1314002f033d000bc187c002f0337000bc0ce4002f0019000bc1864002f04c1000bc130c002f0511000bc0b54002f07f5000bc2254002f05b9000bc16ec002f086b000bc10c4002f060b000bc0f14002f0605000bc0f0c002f05f9000bc17bc002f05e5000bc1854002f062b000bc0144002f00d7000bc14f4002f078d000bc221c002f0729000bc0c1c002f02c3000bc1b74002f06e7000bc2294002f0833000bc005c01e705d50079c0c9401e705370079c04d40ff500d7819c8035e098a00d7824b8035e097e00d7819a8035e064e00d783148035e0c2600d782ef8035e0bd200d782f98035e0b7e00d782fe8035e0b8200d782998035e079200d7819e8035e0c3e00d7819b8035e003200d7830c8035e0fea00d782dd8035e00a200d7828e8035e059200d782dc8035e10ee00d782608035e05aa00d7844a8035e10d600d7804c8035e0c4600d7841f8035e0cde00d780ad8035e098600d782188035e0c1600d781e28035e0c0a00d781e18035e0bf200d782f78035e0bca00d7830a8035e0c5600d7806b803ce05ce00f38429803ce0a2200f383c7803ce092a00f38249803ce102200f380798045e0baa011783498045e0152011780198045e05f20117836a8045e0bae011781498045e119e011783698045e055e011781558045e065e0117817a8045e0a52011780358045e0c9201178163808b201e703350079c125c01e703270079c18a401e706130079c177c01e705e90079c17cc01e705bf0079c12fc01e705fd0079c170401e705330079c0f2401e704c50079c0cf401e7061f0079c0cdc01e703390079c006401e706190079c1fd401e705b90079c21dc01e704c10079c16ec01e702d50079c225401e7086b0079c026401e706230079c03d401e7083f0079c014401e7066f0079c056c01e704a10079c130c01e702e70079c125401e700d70079c12cc01e702470079c00b401e700f70079c03cc022f02c3008bc1d4c022f0755008bc1d64022f069f008bc046c022f0179008bc0c1c022f0785008bc0784022f0185008bc0384022f088b008bc0cac022f026b008bc0ad4022f05ad008bc07340a6d00f7825f803de066a00f7824b803de064e00f78314803de0c2600f782ef803de0bd200f782f9803de0b7e00f782fe803de0b8200f78299803de079200f78262803de067a00f7830f803de066e00f7819c803de003200f7830c803de05a600f7838f803de0dfa00f7829b803de065e00f78135803de0d9a00f7814b820b201e703390079c12fc01e703350079c125c01e703270079c18a401e706130079c177c01e705e90079c17cc01e705bf0079c17f401e705c10079c14cc01e703c90079c131401e7033d0079c187c01e703370079c006401e706190079c1fd401e705bb0079c169401e704950079c130401e704c30079c144401e704930079c0b5401e708950079c21ac01e704310079c182c01e703c50079c181401e703c30079c17e401e705ef0079c179401e706150079c18ac01e705b90079c204401e708770079c026401e706230079c03d401e7083f0079c014401e7066f0079c056c01e704a10079c0b9c01e700d70079c12cc01e702470079c00b401e7078f0079c036401e700170079c038401e701f70079c1b6c01e7026b0079c05ec01e705370079c0ca401e707310079c1ac401e701790079c060401e701890079c19cc01e7044700954005e066a0017824b8005e064e001783148005e0c26001782ef8005e0bd2001782f98005e0b7e0017825f8005e0bfa001782e08005e0a66001781e48005e098a0017819e8005e0c3e0017819b8005e06720017800c8005e0c32001783fa8005e0b720017843b8005e0982001782dd8005e05aa0017844a8005e10d60017804c8005e0c460017807a8005e00a2001782618005e0862001783058005e078a001783028005e0786001782fc8005e0bde001782f28005e0c2a001783158005e0a220017824a8005e0926001781838005e0d3a001782828005e005e0017800b803ce114200f384548176201b30067006cc03b401b30673006cc111c0255) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x53d0007c0ce4001f04bf0007c005c001f05970007c0cdc001f04c50007c0cf4001f061f0007c0cd4001f04970007c0c9c001f06290007c184c001f05df0007c17a4001f05f30007c16fc001f05fd0007c1704001f05330007c0f24001f00190007c19bc001f02e70007c1864001f078f0007c126c001f04950007c1274001f052f0007c04bc001f05b90007c003c00a305d50028c169400a3026d0028c204c00a307e30028c1dec00a306dd0028c09d400a307a50028c0c1c00a301f90028c155400a304b90028c099c00a304bb0028c0cc400a3032d0028c1c9400a303250028c021c00a306a50028c1ecc00a302250028c08a40655000f825f8003e066a000f824b8003e064e000f83148003e0c26000f82ef8003e0bd2000f82f98003e0b7e000f82fe8003e0b82000f82998003e0792000f82628003e067a000f830f8003e066e000f819c8003e0032000f830c8003e0a5e000f82dc8003e005a000f80978003e0a7a000f83c98003e002e000f82cb8003e05ae000f844a8003e0cde000f843b8003e0f1e000f824d8003e093a000f800e8003e01f2000f80078014604de005184028014610060051836580146063e0051810a80146060e00518399801460dce005184528014609aa0051814980146056e0051819680146103e0051819f8014602e2005183118014602160051800a8142a001f04bf0007c0cd4001f04970007c0c9c001f06290007c184c001f05df0007c17a4001f05f30007c16fc001f) (ReplayFast.packedGroup 0 0x1f))))
def a15 : List (Nat × Nat) := [(7,0x19e098049808003c018), (11,0x648260126018), (108,0x1d08e0611107201c40c805e02b813c09a04a01f008003e00e), (123,0x38419e09804980fc03e018)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0017c00bc008302dd0020c0994008304b90020c2134008300870020c14ac008300410076c060401db00c50076c0bb401db083f0076c1a7401db06a70076c056402f100c58028803160f1e00c5834780cea011704810045c12140389004183668010600a20041813580106098a0041824b801060672004182958010605f20041801880106064a004180078010601ee004180108010605820041825f80106066a00418193801060c5200418309801060bbe004182f4801060be6004182df801060bfa004182e0801060a66004181e480106067a0041830f80106066e0041800c801060c3200418297801060b7200418016801060986004182608010611460041802f80106104a0041802980106066200418306801060d9e004180208022e0556008b814b80cba010f076d0043c007c010f00fb0043c00b4010f04c30043c1304010f05370043c05bc010f01b90043c1ab4010f01cd0043c0754010f01dd0043c0794010f07b50043c0714010f060d0043c1204010f00c50075400be097e002f819a800be092e002f8193800be0c52002f8309800be0bbe002f82f4800be0be6002f82df800be0bfa002f82e0800be0a66002f81e4800be098a002f819e800be0c3e002f819b800be0672002f800c800be0c32002f8028800be0a5e002f82dc800be001e002f8183800be003e002f800b800be0b2e002f816b800be112a002f807d800be0baa002f8018800be064a002f807b800be0b4a002f8010800be005a002f8337800be10ee002f8260800be01ae002f829b800be010e002f80b7800be0f36002f8045800be0656002f8017803b60efa00ed8127803b6049600ed8174803b6051200ed8143803b6109a00ed8311803b6037200ed8356803b60f2a00ed80f080732005f000f0017c0c1c005f04bf0017c0cd4005f04970017c0c9c005f06290017c184c005f05df0017c17a4005f05f30017c16fc005f05fd0017c1704005f05330017c0f24005f04c50017c0cf4005f061f0017c0cdc005f03390017c0064005f06190017c0144005f052f0017c16e4005f00170017c165c005f02d70017c2254005f00e30017c0ca4005f066f0017c14dc005f016f0017c03ec005f002d0017c0b9c005f08530017c21dc005f07270017c00bc01db02e50076c237c01db027b0076c09f401db032f0076c188c01db07970076c052c01db069d0076c078402ed002f838d800be0d32002f8007800be060e002f825f800be066a002f824b800be064e002f8314800be0c26002f82ef800be0bd2002f82f9800be0b7e002f82fe800be0b82002f8299800be0792002f8262800be067a002f830f800be066e002f819c800be0032002f830c800be00a2002f8297800be0b72002f800b800be0b2e002f816b800be112a002f8071800be0652002f8337800be02de002f800f800be01f6002f8010800be10ee002f83c7800be103e002f8311800be0d3a002f8398800be005e00ed8159803b6083600ed810e803b60f8e00ed8162803b6042e00ed80c3803b60b56032c806bc0ce401af04bf006bc014401af0335006bc125c01af0327006bc18a401af0613006bc177c01af05e9006bc17cc01af05bf006bc17f401af05c1006bc14cc01af05d5006bc169401af0017006bc0f2401af04c5006bc0cf401af061f006bc0cdc01af0019006bc186401af04c1006bc09ac01af06cd006bc1dfc01af0277006bc1c9c01af02db006bc097c01af029304164022e0672008b825f8022e002e008b82cb8022e097a008b815a8022e066a008b824b8022e064e008b83148022e0c26008b82ef8022e0bd2008b82f98022e0b7e008b82fe8022e0b82008b82998022e0792008b82628022e067a008b830f8022e066e008b800c8022e0c32008b80288022e0a5e008b82dc8022e001e008b81838022e003e008b816b8022e112a008b807d8022e0042008b83c78022e0f72008b840d8022e065a008b819d8022e0a3a068e8043c14dc010f016f0043c007c010f00fb0043c00b4010f04c30043c1304010f00670043c03b4010f01d30043c228c010f07b50043c1834010f00c50043c1124010f00eb0043c12140f4500318028800c6001e0031807b800c600420031825f800c6066a0031824b800c6064e00318314800c60c26003182ef800c60bd2003182f9800c60b7e003182fe800c60b8200318299800c6079200318262800c6067a0031830f800c6066e0031819c800c600320031830c800c60a5e003182dc800c6005a0031800b800c60b2e0031816b800c6112a00318337800c610ee0031824c800c6093a0031815f800c60dbe00318133800c610be003183bf800c60d0a00318426800c60a6e0031815a800c603de003180f9800c6037200318356800c602de00318183800c60656003180e6800c601f60031800f800c60d82003180e9800c20043000f0010c0ce4004304bf0010c005c004305970010c0cd4004304970010c0c9c004306290010c184c004305df0010c17a4004305f30010c16fc004305fd0010c1704004305330010c12640043049d0010c1a4c0043069f0010c046c0043075d0010c1754004303070010c07bc0043026703424003e097e000f819a8003e092e000f81938003e0c52000f83098003e0bbe000f82f48003e0be6000f82df8003e0bfa000f82e08003e0a66000f81e48003e098a000f819e8003e0c3e000f819b8003e0672000f800c8003e0c32000f80288003e0a5e000f82dc8003e005a000f800b8003e0b2e000f83378003e0f1e000f824d8003e093a000f829e8003e001e00218161800860e9a002183a9800860eb2002182aa80086100600218443800860dc20021829b80086065a002181988008602de002180e080086010e002180e68008603ae0021804880086056e002180108022e0ef6008b81838022e0baa008b828d8022e0eb603248028c0cd400a304970028c0c9c00a306290028c184c00a305df0028c17a400a305f30028c16fc00a303390028c12fc00a300170028c165c00a302d70028c225400a305bb0028c14fc0665) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x41826280106067a0041830f80106066e0041800c801060c3200418297801060b720041800b801060b2e00418337801060f1e0041816e8010609720041825d8010604020041844580106056e0041812980106065a004180628010602e2004181768010601ea0041837780106035e07888017c12fc005f03350017c125c005f03270017c18a4005f06130017c177c005f05e90017c17cc005f05bf0017c17f4005f05c10017c14cc005f05d50017c00c4005f03250017c0144005f000f0017c03dc005f03c90017c1314005f033d0017c187c005f03370017c0ce4005f00190017c1864005f052f0017c16e4005f00170017c165c005f02d70017c2254005f066f0017c21dc005f03070017c03ec005f) (ReplayFast.packedGroup 2 0x106097e0041819a80106092e00418193801060c5200418309801060bbe004182f4801060be6004182df801060bfa004182e0801060a66004182ea80106005e0041836d8010605720041801880106064a0041802880106001e0041807b801060672004182d2801060792))))
def a16 : List (Nat × Nat) := [(7,0x4c024c03c018), (16,0x4c024c042018), (23,0x9804982400c0018), (24,0xe104e8260126018), (32,0x37413009304001f40c0018), (40,0x670260126018), (69,0xbe03f010007d035817009603c), (98,0x3b81d80e104c024c0e0018), (107,0x1fe0dc04c024c0c0018)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x589000cc10440033074b000cc20f41129001782998005e0792001782348005e001e0017837b8005e0006001782628005e0aa60017830f8005e09960017830d8005e05c60017841f8005e05ca001780198005e01fa001783978005e024a001780848005e0a16001780c58005e026e0017809c8005e0072001780038005e0002001781768005e0576001783808005e00d6001780238005e004a0017820d8005e0caa001783268005e02b6001780ab8005e0d6201788007c1314001f04970007c12fc001f03350007c0cf4001f06290007c0ce4001f03370007c0c9c001f061f0007c184c001f05df0007c17a4001f05f30007c16fc001f05fd0007c1704001f05330007c0f24001f08530007c0064001f06190007c0144001f052f0007c16e4001f000f000bc0084002f002f000bc005c0063004d0018c00cc006300a90018c00c4008305d70020c1b4c0081001780438005e097e0017819a8005e092e001781938005e0c52001783098005e0bbe001782f48005e0be6001782df8005e0bfa001782e08005e0a66001781e48005e098a0017819e8005e0c3e0017819b8005e06720017800c8005e0c32001780288005e0a5e001782dc8005e002e00c582cb8031605ae00c5844a80316005e00c5807c80316000200c5801080316001e00c58016803160cde00c5826080316098600c5828880316092a00c5824980316046a00c5830680316078a00c5806d80316022200c580de803160d2200c58302803160c7e00c581e18031600ae00c582fc803160bb200c582f7803160c5600c582f281852010f00510043c0d04010f00870062c0cec018b070d045c4021e066a0087824b8021e064e008783148021e0c26008782ef8021e0bd2008782f98021e0b7e0087819c8021e097e0087800b8021e0b2e0087816b8021e112a008782628021e066e008782fe8021e0b82008782998021e0792008784298021e0062008780a78021e0082008783b08175a006303370018c12fc006303350018c125c006303270018c18a4006306130018c177c006305e90018c17cc006305bf0018c17f4006305c10018c14cc006303c90018c13140063033d0018c187c006303390018c0064006306190018c01440063052f0018c16e40063083f0018c0bb4006300170018c165c006302d70018c22540063002f0018c03e4006308770018c0074006300210018c003c0063002d0018c00c4010f001f0043c1a74010f01770043c05fc010f018b0043c227c010f04190285400c6066e0031825f800c6066a0031824b800c6064e00318314800c60c26003182ef800c60bd2003182f9800c60b7e003182fe800c60b8200318299800c6079200318262800c6067a0031830f800c606720031800c800c60c3200318028800c60a5e003182dc800c6107e00318176800c6002e003182cb800c605ae0031844a800c6005e0031807c800c610ee0031800e800c6060e003180188021e0f8e0087835e8021e0d62008783778021e0656008781948021e065a008780f88021e0a3a008780fb8021e11160087839381de2008303370020c12fc008303350020c125c008303270020c18a4008306130020c177c008305e90020c17cc008305bf0020c17f4008305c10020c14cc008303c90020c13140083033d0020c187c008303390020c0064008306190020c01440083052f0020c16e40083083f0020c005c008305970020c0b5c008308950020c00bc008300f90020c21dc0083001d0020c0b84008300210020c003c0083002d0020c214c008304c10020c0b940083014f0020c105c008301530020c175c008302610020c142c008303290020c077c008307670020c0a74008302f10020c0a4c00830781029b400c6066e0031825f800c6066a0031824b800c6064e00318314800c60c26003182ef800c60bd2003182f9800c60b7e003182fe800c60b8200318299800c6079200318262800c6067a0031830f800c606720031800c800c60c3200318028800c60a5e003182dc800c6107e0031800b800c60b2e0031816b800c6112a00318017800c601f20031843b800c6003a00318170800c6004200318007800c6005a003183c7800c6098600318260800c60302003180c5800c6026200318285800c6081e00318082800c6082e00318306800c6016600318089800c6056e003180b980c92005f000f0017c12fc005f03350017c125c005f03270017c18a4005f06130017c177c005f05e90017c17cc005f05bf0017c17f4005f05c10017c14cc005f03c90017c1314005f033d0017c187c005f03370017c0ce4005f00190017c1864005f00510017c14bc005f05b90017c00b4005f00170017c165c005f066f0017c1e3c005f05d50017c1694005f00f70017c00c4005f03250017c00bc008302b90020c1b6c008300410043c0d04010f070f0043c16dc010f08b90043c14a4010f026b0043c0bb4010f083f0043c03d4010f01670043c0804010f05370043c0ad4010f01f10043c1cc4010f032b0043c1dc4010f015d0043c209c010f01e10043c0614010f05ad00e64010600a2004182628010606720041819b80106097e0041819a80106092e00418193801060c5200418309801060bbe004182f4801060be6004182df801060bfa004182e0801060a66004181e48010610a6004180208021e05f6008783578021e0d4e008782eb8021e06760087829a822ea008304bf0020c0cd4008304970020c0c9c008306290020c184c008305df0020c17a4008305f30020c16fc008305fd0020c1704008305330020c17540083002f0020c1b6c008302b90020c01440083000f0020c03dc008303390020c1694008303c90020c13140083033d0020c187c008303370020c0064008306190020c14bc008305b90020c00b4008300170020c165c0083066f0020c1e3c008304c10020c0104010f00d70043c1df4010f05370043c14a4010f02510043c05bc010f01b90043c0804010f01cd0043c12f4010f01f10043c0784010f00c50043c0cac010f02ed0043c03d4010f06bd0043c0564104d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x380008000e05da000383c78000e05760003824b8000e092a000382498000e0066000380548000e00060013830a8004e10ee001382ee8004e0c42001382eb8004e119e0013800c8004e0b7e001380678004e0a1a0013800b8004e107e001383e38004e0e96001383af8004e0d3a0013835e8004e0d62001384518004e008e0013815b8004e004a001380348004e0566001383258004e0c4e001382ed8004e0026002f82d1800be0c26002f816a800be0406002f82f0800be03e20596800cc125c003305f3000cc17dc003305e9000cc01ac003305df000cc01a40033061302ed4005e08d2001780078005e0dee001780018005e01fa001783978005e024a001780848005e0a160017801c8005e098a001782a98005e0c3e001782998005e0792001780038005e09820017800b800660c32001980638006608e2063c800bc001c002f04bf000bc130c002f0431000bc182c002f03c5000bc1434002f0469000bc003c002f06f7000bc02a4002f0033000bc154c002f04c5000bc14cc002f03c9000bc000c002f0877000bc1884002f05d7000bc233c002f0605000bc0f0c002f00fd000bc1cbc002f0125000bc0424002f050b000bc062c002f0143000bc04d4002f0139000bc13dc002f05bb000bc00e4002f061f000bc0b04002f0001000bc125c002f0495000bc124c002f04cb000bc186c002f0017000cc17ec003305e9000cc177c00330613000cc176c003305d9000cc01fc00330063000cc037c0033) (ReplayFast.packedGroup 2 0xe000e0003825f8000e0986000382188000e0c16000381e28000e0c0a000381e18000e0bf2000382f78000e0bca0003807e8000e0e5e000380928000e001e0003837b8000e0212000382858000e03160003809b8000e02720003827b8000e0b760003801c8000e098a000382a98000e0c3e000382998000e0792))))
def a17 : List (Nat × Nat) := [(1,0x6c504c024c0e206102b813c04401f), (7,0x260126018)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1783748005e11060017800b800660bb6001983098006608c2001982328006608ce0019830f819ba002f04c5000bc125c002f0495000bc124c002f04c1000bc1764002f0049000bc0f4c002f0859000bc213c002f05bb000bc14dc002f07f5000bc1334002f028304034000e024a0003807e8000e001e0003837b8000e0e5e000380008000e05c2000382628000e09320003824b8000e092a000382618000e09260003824e8000e0982000382998000e0aa6000380038000e07920003830f8000e0796000380098000e0006001783068005e00320017800b8009608160025820080096080a002582348009608d60025844a800960b7e002582f9800960bd2002582ef800960c26002582ed8009600d2002582ec8009600ae00258012800be0262002f816e800be0222002f8089800be0772002f81a7800be0e7e002f8342800be1102002f815a800be0dd2002f818b800be0426002f80bf8206a004b02c10012c0bb4004b01390012c062c004b005f0012c1d2c02e90019811a80066078a001980928006601fa00198160800660dee00198397800660002001981708006605da0019824a8006609260019826080066098e00198264800660606001982ac800660f96001984218006610da001982ed800660b6200198034800660bb2001980868006601ba0019802b800660a160019809c800660286001980c58006600be00198075800660e9600198208805da002f0013000bc125c002f0003000bc08d4002f03c5000bc1814002f03c3000bc17e4002f05ef000bc1794002f0615000bc1774002f04c3000bc1304002f060d000bc1314002f0553000bc187c002f0533000bc0f24002f0007000bc0494002f00fd000bc003c002f06f7000bc1cbc002f0001000bc0bb4002f078f000bc1254002f0493000bc21dc002f083f000bc005c003302e3000cc13e4003304cd000cc16ec00330869000cc0064004b05bf0012c1434004b002f0012c031c004b08950012c17fc004b01390012c050c004b018b0012c0b54004b010d0012c051c004b07c70012c18d4004b074b0012c1a74004b06bd0012c0acc004b00390012c0adc004b00250023c01a4008f06270023c176c008f02590023c184c008f02030023c07c40bc100398160800e601d60039822a8017a00330125000cc03f4003302c1000cc1cbc0033049f000cc125c0033049d000cc17cc003305e9000cc177c00330613000cc176c00330069000cc00640073085b001cc1724007300390023c1424008f00410023c1fcc008f02a50023c1b3c008f05ed0023c090c008f068b0023c1bac0c590041841b814da0073085b001cc0b04007304c5001cc127c0073049d001cc04440073044f001cc21340073005f001cc0a8c0073073d001cc0b4c0485001982ed8006601fa001983978006605c20019817680066098a0019824c80066093a00198077800660272001980c08006602620019816e8006602220019808980066089600198426800660c5a00198075800660e7e00198239800661102001983e3800660dd20019834e80122002f0533000bc0f24002f04c5000bc154c002f061f000bc20fc002f0877000bc130c002f04c1000bc004c002f0003000bc1834002f0125000bc03f4002f000f000bc1bdc002f072f000bc0b84002f0499000bc125c002f049d000bc19bc002f0619000bc036c002f0017000cc16fc003305f3000cc17a4003305df000cc184c003305db000cc01a40033001f000cc006400730067001cc03bc00730139001cc075400730131001cc0b740073044d001cc044400730113001cc15dc0073084d001cc18b400730537001cc1cfc00730685001cc2204007302b5001cc1ba4007300e9001cc202c00910019800f80066092e00198009800660be6001982f4800660bbe00198309800660bb60019803480066024a0019816080066001e0019837b8006605c20019802f80066003200398227804c2003f05f3000fc127c003f049b000fc1bc4003f071f000fc1bf4003f05ed000fc14dc003f05f7000fc0864003f029700a640066026e001980ef80066001e0019837b80066092e00198009800660be6001982f4800660bbe00198309800660bb60019803480066024a0019842d800660b92001981608006600020019824a800660926001984518006600be0019801b8006600ae0019822b800660bee001982ec800660aee001983728006607aa001981ec800660a6e00198467800660ad20019818280066059a0019808780112002f04c3000bc1304002f060d000bc036c002f0533000bc0f24002f0877000bc004c002f0497000bc08d4002f03c5000bc1814002f03c3000bc17e4002f05ef000bc1794002f0615000bc001c002f0553000bc0494002f00fd000bc0b04002f06f7000bc1cbc002f0001000bc0bb4002f04c5000bc12fc002f0495000bc124c002f050d000bc00bc002f0139000bc077c002f0143000bc062c002f0031000bc0b54002f053f000bc165c002f05bb000bc005c0033085b000cc03ac00330411000cc1f1c0033017d000cc1d2c0033069d000cc1af40033047f000cc05640033005f000cc15dc00330053000cc015c00330537000cc17640033085d03174005e092e001782fc8005e0bde001782f28005e0c2a001782ee8005e024a001781608005e0dee001780008005e0f1e0017824a8005e09260017815b8005e003e001780158005e004a001780348005e0c4e001782ed8005e02e6001783098005e0c5e001782ef8005e00a6001782f48005e0be20017800b8006600320039801b80182006302350018c0f14006304c10018c2254006306070018c21ac006307f502dd400be01fa002f837b800be0e5e002f841d800be0a16002f8086822520033078f000cc127c0033049b000cc17ec00330751000cc08640033014d000cc136c0455001783c78005e05a60017838f8005e0dfa0017829b8005e0bf6001781468005e0432022a8009c1314002705530009c187c002705330009c0f240027045b0009c1184002704650009c0d740cdd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6b10017c0d54005f088f0017c02b406b1002581e380096078a002582fe800960b82002582018009607fe0668800cc116c00330461000cc119400330467000cc187c0cdd0017825f8005e0a860017827d8005e024a0017807e8005e0dee001783978005e0002001781708005e098a0017824c8005e092e0017824a8005e09860017824e8005e0982001780988005e0a160017845a8005e05ba001780848005e021e001780868005e0b82001782b98005e0bfa001782d98005e0c02001782df8005e05ae001782128005e1076001783ec8005e022a001782f98005e0c12001782be8005e0bd2001781e48005e0d0a001782ef8005e10ee001784298005e109a001782eb8005e0e7e001783b08005e1102) (ReplayFast.packedGroup 2 0x14e05e20053814b8014e039e05368028c12fc00a300250028c16fc00a305f30028c13ec00a304c50028c127c00a304970028c127400a306f10028c1c7c00a3074f0028c007c00a305ed0028c14dc00a305c90028c1fcc0999004781658011e0e0200ac8017c0fec005f03f70017c1d7c005f))))
def a18 : List (Nat × Nat) := [(1,0x1b14130093038818409e01f), (9,0x1b14126023), (11,0x3620580126071030813c03e019), (12,0x38183c81c8023), (15,0x648073824c07e01f), (18,0x1b10ce60d4), (23,0x9b02bc12607101f00c4046016), (24,0x339839c1c809302b0150090022), (28,0xa704780dc05e02d814009e04601f008003e00e), (32,0x2c20fe04982000dc05e02d808003e00e), (35,0x4d807c0370190098032016), (40,0x362024c07e01f), (41,0x17e07b839c16e09304001e80bc03e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23003dc1bbc00f702c9003dc127c00f7049d003dc024400f7054b003dc14dc00f70077003dc01ec010705c90041c0a9409d1007b837b801ee097e007b8012801ee0b7e007b8015801ee0046007b8377801ee0582007b8397801ee00aa007b8030801ee00ca007b8363801ee006e007b8166801ee00f205f6803bc12fc00ef0025003bc16fc00ef02c1003bc1b3c00ef06d7003bc172400ef088d003bc015400ef00370032400ae0046002b82f9800ae0bd2002b8160800ae093e002b824e800ae0106002b81f8800ae010a002b82e2800ae00be002b82e4800ae024e002b83a0800ae048a002b8367814da002f04bf000bc0094002f05bf000bc17cc002f05e9000bc177c002f0543000bc000c002f000f000bc1bdc002f072f000bc0004002f049f000bc125c002f0495000bc124c002f049d000bc04e4002f0141000bc04d4002f013d000bc077c002f013b000bc005c005706130015c176c005705d90015c00ac00ef06ef003bc008c00ef0077003dc1b1c00f702cd003dc1c1400f70701003dc171c00f705f7003dc01e400f702c7003dc020c00f70085003dc171400f705c9003dc1d0c00f706e50122401e60dde00798164801e6093e0079824d801e6012e00798048801e6058a007982a5801e60472007982ab801e6047e0536803bc008c00ef06ef003bc0b2400ef0497003bc124c00ef0011003bc13ec00ef04c5003bc16e400ef052f003bc133400ef07e1003bc168400ef04bf003bc165c00ef0025003bc16fc00ef02c1003bc126400ef0495003bc127400ef02d1003bc018c00ef02c7003bc139c00ef04e5003bc024400ef054b003bc14dc00ef0067003bc0b3c00ef076f003bc015400ef0227003bc15f400ef005f003bc1e1400ef01f3003bc0b7c00ef01fb003bc083c00ef04b7012a4019e093e0067824e8019e0b92006783678090a00c702d10031c12fc00c700250031c16fc00c7072f0031c127c00c7049d0031c018400c705c90031c090400c702f50031c0a9400c705370031c049c00c7054b00e64018605a20061825f80186004a006182df801860be6006182f4801860f1e006183b7801860d7e006182be801860b8a006180f980186050a0228802bc127c00af049d002bc09140b91002b824a800ae0926002b825f800ae0a86002b8000800ae092e002b8012800ae0b7e002b82f9800ae0bd2002b82ef800ae0c26002b82ed800ae0bb2002b827d800ae098a002b82dc800ae0022002b8297800ae099a002b8438800ae0582002b837b800ae0e5e002b83c7800ae0bda002b8005800ae0e02002b801b800ae0a3a002b80158015e008a005783638015e009e005781168015e0f060057815b8015e0092005780328015e0206005781f68206a009f05f30027c17a4009f02210027c088c009f05c50027c1afc0b910045834e801160d7a00458312801160b8a0045811081e0a005702c10015c1b54005706e30015c14dc005705c90015c049c00570055003040046097e001181d58173a001704970005c12fc001700250005c16fc001705f30005c17a4001705df0005c184c001705db0005c13ec001706f70005c1cbc001700010005c13140017049f0005c126c0017049d0005c1304001705f70005c223c001707510005c178c001705490005c1aec001706b10005c1334001706c70005c0b9c001702d10005c00440017000b0015c0b140057014d0015c155c005707650015c1dd4005704eb0015c171c005707f30015c1c1c0b91001183e0800460b720011817e8004608d2001182398004602a6001182d9800460b82001182178004608560011832e81032001704bf0005c0094001705bf0005c17cc001705e90005c178c001706bb0005c124c001704950005c150c001708710005c1f04001703c70005c13ec0017078f0005c1314001704970005c01dc001700790005c0acc0017000b0008c0044005706250015c16cc005705cd0015c1474005705a30015c07dc005707830015c07fc005702210015c1a640057055b02e24005e027e0017809d8005e097e001780128005e0b7e001782f98005e0bd2001782a18005e0006001782dc8005e05fa001780008005e001e001781e98005e07ea001781fb8005e07f6001782308005e08ca001781ad8005e00a6001782a28005e0fc2001781ac8005e0b82001783008005e021a001782098005e08220017800b800ae06ae002b8447800ae0bc6002b835d800ae0d620078800bc0d64002f03f7000bc0fd4002f03f9000bc06dc002f013b000bc04dc002f013d000bc0504002f05f3000bc003c002f06f7000bc1cbc002f049f000bc1264002f02c9000bc1bbc002f0095000bc152c002f0537000bc233c002f035f000bc1bec002f01a7000bc1b1c002f0045000bc01ec002f02ef000bc029c002f02d1000bc1f3c002f023302e34000e001e0003824b8000e097e000380928000e00060017800b800ae0282002b809e800ae03be002b809d800ae027e002b8012800ae0b7e002b82f9800ae0bd2002b82ef800ae00a2002b8027800ae0bb6002b8309800ae07ee002b81fd800ae00a6002b802b800ae06ae002b80b6800ae0056006383778023a00af0359002bc0fdc00af03f5002bc1bdc00af072f002bc127c00af049b002bc223c00af0751002bc178c00af06bb002bc1ac400af0079002bc1b1c00af0151002bc0d7c00af08cf002bc1d9400af0537002bc08ec00af0169002bc0bc40f15005381658014e0e020053801b802b2009f00510027c12fc009f00250027c16fc009f00170027c077c009f013d0027c04e4009f05430027c13ec009f01250027c0b04009f06f70027c1cbc009f00010027c1314009f049f0027c126c009f04970027c1254009f04930027c1274009f00690027c1764009f005f0027c19cc009f004f0029c015400a703f10029c00dc00a7057d0029c172400a705f70029c1bac00a706e50029c091400a702430029c0bd400a704e70029c133400a70053002bc147c00af014d002bc1f3c00af02c5002bc086400af06b1002bc025c0a81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7b82df801ee0be6007b837b801ee0e5e007b803d8020e0136008380ea8020e00c6008383638020e059a008383828020e0e02008382e38020e0bee0083803c8020e010a0082803dc008c00f703d3003dc1bbc00f702c9003dc12fc00f70025003dc16fc00f705f3003dc0b0400f706f7003dc1cbc00f702bb003dc127c00f7002b003dc01ec010f00bb0043c075c010f00630043c1b1c010f06fb0043c1c14010f07010043c171c010f05f70043c020c010f02cf0043c0154010f00b70043c02e4010f005f0043c123c010f04510043c110c010f01270043c028c010f05370043c195c010f08cf01d74020e0b92008383a28020e0dca0056803dc1bdc00f704bf003dc009400f705bf003dc00ac00f7) (ReplayFast.packedGroup 2 0xbf02c9002fc1bbc00bf0023002fc024400bf054b002fc14dc00bf02eb002fc0b0400bf02cf002fc015400bf00b7002fc017c00cb0065003cc0bd400f302df003cc00dc00f3056d003cc17dc00f3069b003c401ee0046007b8377801ee0592007b825f801ee004a))))
def a19 : List (Nat × Nat) := [(1,0x130093038818409e01f), (5,0x36205002500af04981c40c204e01f00d8044019), (8,0x362033812604e), (11,0x3620584130093038818407c01f), (21,0x192023c0aa049818407c02f015808003e00b), (34,0xbf057e2aa83b81d60cf05f02bc0e2031), (39,0x64807582bc15603d), (41,0x4d807c037019009803e019), (43,0xc900be05e02a812603a), (47,0x32404e825c11e05f024c0e203e01e00ec05e02a010007c03200b), (48,0x1b101d60cd055024c07a03b), (49,0x36205f81d60cd05702a812607103080f807a01f), (51,0xc900ff07d02f012603a), (59,0x1b1023c0ff05f824c07c02000f806401c00b), (61,0xd881400758334154093038818408e03e017807c03200b)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x7870011c21dc004702f10011c008c006f0439001bc10bc006f0409001bc10dc006f043b001bc187c006f0621001bc04b4006f0619001bc0b64006f0103001bc11dc006f0473001bc11f4006f0255001bc1894006f02b7001bc07dc006f0541001bc0234006f009b001bc06cc006f0077001bc15b4006f06d3001bc06b40bad0023825f8008e00560023816f8008e024e0023829b8008e09f6002382628008e092e002382668008e09ca002382738008e0f0e002381788008e0982002382218008e09860023808e8008e0c12002381e48008e004a002382df8008e0be6002382f48008e0bbe002381738008e00be002381e98008e0c260023837b8008e0e5e002381708008e0576002382e08008e0ae6002382d98008e1092002380868008e0aa2002382088008e019a002380968008e0cce002382478008e0916002382488008e00aa002382a08008e004600378031800de055a0037836b800de00ee00378446800de016200378380800de006e00aa8031c0b7400c704990031c127400c707190031c1c6c00c706d10031c220400c703c10031c04640c59005582728015609ce0055816380156044600558027801560daa005582e4801560ada0055802a8018e016e006383698018e036a006380d68175a005706f70015c1cbc005702090015c1704005705b30015c04340057055102854002e09f6000b82628002e092e000b80088002e097e000b80128002e0b7e000b82f98002e0b72000b817e8002e0a5e000b82668002e0fc2000b82cb8002e05fe000b83e08002e05ce000b802f8002e0056000b82f68002e0a3a000b82f48002e0bbe000b81e98002e0c26000b82ed8002e0926000b824a8002e0a86000b84388002e0dee000b83978002e05c2000b83c78002e0886000b80938002e023a000b829b8002e0daa000b80228002e045e000b83c18002e045a000b81628002e0092000b815b8002e0206000b80058018e08720063821b804b2001704970005c12fc001700250005c16fc001705f30005c17a4001705df0005c184c001705db0005c0124001704fb0005c1314001705b90005c00440017052f0005c1334001702e70005c1f04001702fd0005c0bfc001706f70005c0aec001705c10005c15cc001705b30005c0334001705670005c199c001700bd0005c01f4001700af0005c12440017005300054017e097e005f80128017e0b7e005f82f98017e0bd2005f82ef8017e0a86005f827d8017e0dee005f83978017e0002005f82628017e092e005f824a8017e0986005f82498017e0982005f82ec8017e0bb6005f83098017e08c2005f800c8017e0a8a005f81e48017e0b82005f82d98017e021a005f82a88017e0196005f82858017e023a06088015c1bbc005702c90015c12fc005700250015c16fc005706f70015c127c0057049d0015c008c0057007b0015c02fc005700c10015c030c005701db0015c00ac00bf0063002fc024400bf054b002fc14dc00bf0077002fc017c00cb05c90032c0a9409d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5f0005c0f4c001706130005c176c0017002b0005c0b7c001704430005c049c0017011d0005c002c004705370011c1824004702c70011c139c004704e50011c0f240047) (ReplayFast.packedGroup 0 0x17052f0005c1f84001704cd0005c1684001702e70005c005c0017))))
def a20 : List (Nat × Nat) := [(5,0xd885d02aa871c1e40e407003681ac0d4067831c1440980498218100071030813809804701f008003e019), (21,0x36205801a80710308178098019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s21 := by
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
  exact h21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1146 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1146 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1146 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1146 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1146 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1146 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1146 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1146 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1146 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1146 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1146 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1146 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1146 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1146 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1146 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1146 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1146 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1146 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1146 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1146 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1146 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1146 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1146 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1146 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1146 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1146 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1146 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1146 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1146 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1146 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1146 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1146 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1146 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1146 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1146 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1146 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1146 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1146 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1146 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1146 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1146 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1146 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1146 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1146 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1146 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1146 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1146 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1146 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1146 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1146 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1146 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1146 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1146 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1146 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1146 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1146 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1146 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1146 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1146 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1146 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1146 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1146 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1146 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1146 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1146 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1146 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1146 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1146 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1146 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1146 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1146 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1146 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1146 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1146 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1146 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1146 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1146 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 53, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1146 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4981) : outRef i%2≠0 → outRef i/2<1146 ∧ newAt (outRef i/2)=i := by
  by_cases he0_39 : i<2496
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
    · by_cases he19_29 : i<1856
      · by_cases he19_24 : i<1536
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
            · by_cases he22_23 : i<1472
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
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
            · by_cases he27_28 : i<1792
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
      · by_cases he29_34 : i<2176
        · by_cases he29_31 : i<1984
          · by_cases he29_30 : i<1920
            · have h := routePg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := routePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
          · by_cases he31_32 : i<2048
            · have h := routePg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · by_cases he32_33 : i<2112
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
        · by_cases he34_36 : i<2304
          · by_cases he34_35 : i<2240
            · have h := routePg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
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
  · by_cases he39_58 : i<3712
    · by_cases he39_48 : i<3072
      · by_cases he39_43 : i<2752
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
            · by_cases he46_47 : i<3008
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
      · by_cases he48_53 : i<3392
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
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
    · by_cases he58_68 : i<4352
      · by_cases he58_63 : i<4032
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
      · by_cases he68_73 : i<4672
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
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4981 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4981 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4981 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4981 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4981 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4981 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4981 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4981 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4981 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4981 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4981 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4981 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4981 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4981 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4981 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4981 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4981 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 58, newAt (1088+i.val)<4981 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1146) : newAt i<4981 → wantedMask (newAt i)=get4 s21 i := by
  by_cases he0_9 : i<576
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
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
  · by_cases he9_13 : i<832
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
    · by_cases he13_15 : i<960
      · by_cases he13_14 : i<896
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
