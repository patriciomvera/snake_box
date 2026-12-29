import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0xce82b5017c2c602042bf0af80480bd004701182ec01102eb0b3c2c7073816f0830172091c1732b08196042410704180d507cc0bb07a805a06bc03d00f01a500e4056034c058015c13400d803400cc0b402c412b00c403000bc0af02b80ad03b80ea02900a201f007801d0021008001f else (if page < 2 then 0xea424d09443a5094c3a712242020850371083c472084836f2cfc1e307ec34307d83ec07e434111301d60ca41d10ff842c075032706681b70be01b20fa01b50bd836905f8b032b141130b88117045811504d41390e84ac403582b603642ce0b300f60b2c2ca0ce40c60d000c50cec0c2 else 0x8bc25a0970257164025e0960592097c259164c5cf163c5ed164456b07681d914bc52e14b4194063452b064018a149c526064852914a0b4e2c24acb046011e046c56814fc53e019004f012cb792db0b4b2d00b2d2c18afc2bb4ac809902650ed4269099c2660a0424e09483a609503a8)) else (if page < 5 then (if page < 4 then 0x2f68b91110844111006b310dc439174843810e85d42f80bc42e14b220fd43f62fa8be62e8cb902d54b332b403bb0edc3ba0ee43b816c46710eb83ab0ec05950eb03b2165c3ad0ecc59418f059619603730de056f0dd856d19583330cac33014d053218e42e52f04bb42c3059a09c0bc0 else 0x1c5877603947741db875c01a874a1c3470c00684c2130c4c7187c4c4132062013306221a204c5132462113346231a244ce189068a1b10bf52fc4be82f70bba2e4cb812dccb582d20b362c48ad31258495125049319d0bf02f6cbb92e48ad2120047f11f86cb11e447b17c047c17c865b) else (if page < 6 then 0x24587ed236c9021fc09010e743910e5839224283620d808b222c48af23bc8f623c478723c075822b075722a875622a48a522f82e81cb48cb23008a60b7c2dd09cc2751fa88611fa07e72188239090023c08ec23a202083b1e0480d1c8c7eb058816405a01661d2c79d1c6c71a1de8779 else 0x13644db21a891a219086c247086521a086d24748662574869246497821ac91b25689831208485120c90925d890725d446711a884323e894421088f92104942110c44611108e625608e32564956108481220548cf25048ce204c93e0fcc3c10efc7f51fbc8de1fb87f224107f11fb07f4))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x275c8eb29288ec295062618706161868617222c607180c60618108712820801273c7fe1ff49ec20007ff27dc7f927309cb27a45871600581161058316089be27b4560156455a27607921e389da148851b147876226d07341cc09b612e44be12f04bb135c4d013444d513604dd13484d6 else 0x29b86d81b546d21b4c98929ec97f25f8980299c6c21afc6bc1af497429e09642594a5924a068319fc6821a0468b1a3c6931a4069124d869428246921a64a5c19b866c248891f24909fe24809262800a0127f4a69197865f243891327d0a4d24489f324449f22988653297464519088ee) else (if page < 10 then 0x13049390f848a20af06ee1b986da1b346c51ad467719a4652189460c16c859915c454a14d850b129c49111f445510ec3dc0ed03790d242ff0a3426208041950500102022c99a266c99e290c99c267ca442918a7126749a029149a2291ca72268ca4829cca7a1b886e11b806df1b78a3d else 0x325cc963250c933094c2432403f93234c8c3224c883214c843058c150a68c7c31ecc093020c770820c0531cc1c931b4c6c2ffcc6b31a809e2ff4c690064bfc1b8c6d71b046a41a1461d1620562148c4bf11b84280e783650c7489d0ad024205ac2d60b44bfb2fe4bf729d0a700000999)) else (if page < 13 then (if page < 12 then 0x7f85ea06f45d014185cb16cc20b07b807e073c07b069c5c408441d307280c802f40b302c00a8028404a010003e00d4032009802300780d2014c02932f8c4832ec6543110c4332dc6363100cb3189ccb132c0c3c30eccad17a4c3932a45ca32a0ca73298ca5328cca23280c9f3268c99 else 0x26906cc0b70c9d3270c7031bc90027a09e729949e6298ca6123549c72718a582954a532958a4c2924a1526c0a142848a13284453913d84f7253c705216882e1e347851e0c7751dcc7701db072f1c9c7251c707131c387150d2065919542fe0bf02da18b82d8197464118cc29807fc5ee) else (if page < 14 then 0x1850260102c76905e01831e58a17008826300b0395224cbfa043c00e1be82910e6843413780411ee4092058402d07d010826042370fc043028601750e504331a6c6c61b1c6b01ab86af225889423948920438a16103026c1c5038d092069a00347b71c18c4f1bbc76832d095c2fe0518 else 0x33103d919f494510f08da092885f1d047c215786d1225c89515747f70f683db244031f16383ca23645200e608630300268))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x3420d080ffc4951fe8d080364d0809f0d08099427111ccd08297066011107430a7881100046ef1af07061c146ae059c4e61c1c650194816909f46f5046c18806cc13d044015801603f1124c12f09e470b04f03c91ab48d51c6416304c812d134c3cc17083cd115872a274c0c818d8111 else (if page < 2 then 0x342098823685023420a8d3420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d08112c5ab1128a571690d083420d082664d083420420119ca5a136c6f618fc4490d1c49616b416e09c870c19003a53420d083420d08 else 0x3420d083420d083420d083420d083420d083420d083420d0834208d73420d08342075405b0d083420d083420d081d54d083420d080bb47a63420d083420d083420d0834207be3420d081224d083420d083420d083420d083420d083420d083420d0834203a934205373420d083420d08)) else (if page < 5 then (if page < 4 then 0x3420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d08 else 0x3420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d08) else (if page < 6 then 0x3420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d08 else 0x3420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d08))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x3420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d08 else 0x3420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d08) else (if page < 10 then 0x3420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d08 else 0x3420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d08)) else (if page < 13 then (if page < 12 then 0x3420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d08 else 0x3420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d08) else (if page < 14 then 0x3420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d08 else 0x3420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d083420d08))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 7 then (if page < 3 then (if page < 1 then (0x1d80bc05a02b9402a00d003801800a404c0249402a00d003801800a404c008d2039014809790148094013a4052027012f20290138097380bc04e007ce037017809f7017809c00f9c052027003e701780a404f780a404e007dc05e029013d2819405a025a503280a404b8408202100ce101080640238408202100ee101080740238408202100fc1010807c0231f088c7813c05e01f008003e01a00b47813c05e01f008003e01a00747813c05e01f008003e01600747813c05e01f007c03401600747013805c01e008003a01a0065b01d807c037d807c03600bec03e01d00dc6013005801c00800320160045701b807c02f5c03e017003ee01f00b801f700f806402ff00c805c00f10048014006001100700300111004801400600200088038019100480140060020008803801110048014006002000880300113c05e01f007cf017803c00f3c03e00f003de01f007801e780bc01e00bbc03e00f005cf017804401f3c02200f003de011007801fe011007801e7804401e00bbc02200f005fc02200f005cd016804401b3403a011006cd0088034017d008803401724052019004c9014804401324032011004c9008802400f48044012007c8044012007,0xdd90dac0d480ce40cb60c890c5b0c2e0c000bd20ba50b770b490b1c0aef0ac00a910a630a350a0709d909ab097d09670903089f083b07d707730745071806eb06870659062b05fe05d105a5054104dd0479041503e703b9038b035e0330030302d502a7027a024e022001f301c70199016b013d011100e300b500870059002c0000) else (if page < 2 then (0x7f02080fc05f0407e02f00fc101f80dc03f0407e037017c101f80ec03f0407e03b017c081f408203d9e02f00f803d01d00d005801cfa04101e8077e810407a02d8203d0168077e810407a03b8203d01d8076080f407602d9d84b6740ba03d00f807803b015006bd80ec06601bf603b01980afb01980ac037ec07a03b019fa03b019806fd01d80cc0570207902080e7c8104072019f204101c80a6080e4052019f204101c80d7c81040720378203901b8066080e406e0299b02d80ec03e01c00dc04c016ee037019805fb80dc066027dc06602700bf701c80dc067c80dc066017e406e033013f101880bc05b880bc05a01197847e5e1119702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9702b80dc03e01780a804c00ebc056027007ef01880bc01fbc07e031017cb42232c05600f006002d01500900192c05601b007803001680a80492c05601b007803001680a8019b407a02d012ed01880b404b880b404a00df406202d012ed01680ac04b880bc05a02bd602f015802f580ec05e02bec05e02b005eb01780b4057780b405600b,0xd670d390d0b0cdd0caf0c810c530c240bc00b920b640b360b080ada0aac0a960a320a0409d609a9097b094e092108f208c408960868083a080c07de07b0074c071e06f006c306950668063b060d05e005ca05b4055004ec0488042403c0039303650337032102bd025901f501c70199016c013f011100e400b60088005b002d0000) else (0x5781bc07e030017c0b405600f7f02f813c03ffc0be05700fdf02b813c03ffc0be057027ff02f816c03f7c0b604f00fff02f816c09ffc0c205f00fe102f813c03ffc0c205f027ff030817c0af840be057027ff030817c0b7840be05b027fd030817409be40b204900ce102c8124033e40c2059024f902c815c093840b2057024f10308144023c40a2049008f10308144093c40a204d008d10268124023c40a204d024e10288134093c40a204f008f1028813c093840a204f024d3c25f4f08fd3c2234e06701780a004f025011801d4e06701b80bc050027812801d4e06701b80bc050027811801dc40da051026eb02781340976c09e04d025d2019006802c014009204600467027811c00f3c092047003d042774109bd0425f41096d042534108fd0423b4108cd0422340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c00418204101e8087f80fc05e01ffe03f01b807ff80fc06e02ffe03f01d807ff80fc07602f,0xcb30c4f0c210bf30bc50b970b690b3b0b0d0adf0ab10a830a550a2709f909cb099d096f0941091308e508b70889085b082d07ff07d107a307750747071906eb06d506bf06a9064505e1057d054f052104f3048f04610433041d040703f103db03c503af03990383036d030902a5024101dd0179011500e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x5e42c3790a0de01f008003c81d80e806801c5e01f008003c81d80e805801c5e01f008003c81d80d005801c4081fc0f2077fe07702b80dff81dc0ce037fe077033815fc81dc0ce037fe07903b80dff81e40ee057ba858eea153ba84f6ea125ba03d00f007503901900a8034ba03d00f807503901900a8034b885aee2167b88526e2141b884bee2129b88446e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3c4102071028c081fc0e206ffe06f02780bf7819c09e02ffe06f03380bff81bc0ce04fde06b02780bff81bc0d602ffe06f035813f881bc09e02ffe07103780bf881bc0ce04ffe071037819f881bc0d604ffe07103781af881b409a02dfa07103680b7e81c40da04de206d03580b7881b40d604dfa07103681aed40ea03d01b80d806b02500ab881a4092029f207103480a7c81c40d2049e20690338127c81c40d2067b303980ec06e034019c08c026b1854ec214fb0847ec00e004001840bc05c02c0142c00e004001840bc0580280082be153,0xcdf0cc90cb30c4f0beb0b870b580b2a0afc0ace0aa00a720a440a2e0a180a0209ec09880924090e08f808e208cc08b608a0088a082607c2075e06fa069606670638060a05dc05ae05800552052404f604c8049a046c043e041003e203b403860358032a02fc02ce026a023c020e01e001b201840120010a00f400de007a00160000) else (0x4f824411e0879f048823c117980ac04e02341140840066682b411a08bad0488234117d20c90548227201500980448218108008c9054824411392091044821ea4122089043e3029812c08e044021c00d020710308106040f2061020c081e40e20418103c81c40c30207d0308106040fa071020c081f40e20618103e81e40830207d03c8186040fa079038c081fc0c20418103f81c40830207f0388186040fe079020c081fc0f20618103f81e40e30207f03e8106040fe07d030c081fc0fa0718103f81f40f37f0bcdfc2e37f0b3dfc2c37f0a7dfc2837f09ddfc26f7f097dfc25b7f094dfc23f7f088df81fc08003f81e80ec05e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f5f81fc07f03d01d80dc05e01f7f03d81dc0df7d0b8df42c37d0a7df42837d088df01f808003e81e80e805c01e5f01f808003e81e80d805c01e5f01f808003e81d00d805c01e4081fc0fa07bfe07b02d80eff81ec0d603bfe07b035816ff81f40f603bfe07d03d816ff81f40f606b,0xbdf0bb00b810b2b0afc0acd0a9e0a480a1909ea09bb09650936090708d808a9087a084b081c07ed07be078f07600731070206d306a406750646061705e805b905a3058d05770561054b0535051f050904f304dd04c704b1049b043703d3036f030b02dd02c702b1029b0285026f020b01a70143011400e600b8008a005c002e0000)) else (if page < 6 then (0x3c41820b1057d882bc152091c105882bc153e20b105782b6c415e0ad048e082c415e0adee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0af055029811c02efd07682f415bd80bc05802b415408c0167602f015a0aa0520230059da0b10568296f41620ad052de82b41560a5b105782b4157d60bb05782afac15e0ad055d782b415608bbb05782b4157d20a90528227a41720a9052dc82a414a089e905882a414b620a90528226e41620a9052f482a414e0a5b105782a414fcc0b6054029c1440860137382bc14e087e705b82bc14fce0af054829ec415a0a9052f282a414a025ad054829404b800a104f027013009001070030014209c04c0240041c20c10508247841820a104ff0828413e091c1050827c123c20df050827f7814009f04d025811c01ede05f028013e09a04b007b7817c0a004f826811c01ede05f028013e096047007b7817c09f04d025811c01ea104f826c12f7e0bb04f826eec13e09b045df82dc13e097b704f825c10fc20d10508246c01400910470230110010d0058024411c08c0440043401600a00488238118010d0058028012208e044004344162091044e8828412208dcf04f823c10f5e09f047821f3c13e08f045d7827c11e08b,0xe7e0e4f0e200df10dc20d930d640d0e0cb80c620c0c0bdd0b870b310b020ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f0870084107eb07bc078d075e072f070006d1067b062505f605c705980569053a04e4048e043803e2038c035d032e02ff02d002a10272021c01c60170011a00eb00bc008d005e002f0000) else (0x30417e0b9020e082fc17a041ff05f82dc13ffe0bf05b82befc16e0af04fff82fc17609fff05f82ec15f7e0bb057827efc1760b704fff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16f0107e830417b800bd05d02d015809c01e7e030017a0ba05a0270079f80bd05d02d015809c01e7e830417a0adfd06082f4177820bd05d82b70417e0bd05ddf02f01760b20550268075f40be05e02ec15409a01d7d82ec16609bfb05d82cc157f60bf05d82cefc1760b304ddf82ec1660abbd05d82cc1377e0bd05d82cf001720b605a02a0130038f806002e416c0b404c00e3e01720b605a02a0130038f906082e4153f20c105c82df041720b7054fc83dc1720b7c105f82e416f7c0b805b82c814c09601b7b82dc14e097f705b82cc12fee0b7059829fdc17e0b7059df82dc1660a7b905b82cc12f7e0b905b82ceec16e0b3019f803001620ae05602a0061e00c005882b8150090018788304162091f105882a4123e20c105882a7041620a9048f882c415a091f106082c415b820b10568246c415a0a9048f882c415e091,0xd6e0d3f0d100ce10cb20c830c540c250bf60bc70b980b690b3a0b0b0adc0aad0a7e0a4f0a2009f109c1096b091508bf089008610832080307ad0757072806f906ca069b066c063d060e05b80562050c04dd04ae047f0450042103cb039c036d033e030f02e002b10282025301fd01a701780149011a00eb00bc008d005e002f0000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x1f20f10748327c41d20e5054fc83c41d20e5f1074839c153f20f1074839fd01d80e807283101480648003841bc0dc06c03400c1c20de06e03601a00a00304001c20de06e03601400608003841b80d806802800c1010708344143fc0e006f83681ac0ce02f70037c1b40d606702780bdfc0e006f83681ac09e02f7f037c1b40d606702780bdc20df067827e020f10708347c41c20d1048f883841a20c9f10688334123c20d10668247c41c20d1066f8834419e091e1068833c123e20e1068833f4419e0c9048f8834419e0c9e1068833c193c20d10678337b81bc0d0067832818c04ede068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eee06f033c1940c6047013b7c1a20cf063f883b41a20cdec06e034019a0ca0620133b01b80cd065031011804cec06e034019a0c404601334419e0cd065f5833c19608bcf066832c117d60cf066832fa01b00d00648318188048d8068032418c0c40440123a01b00d00648310110048e9064831c113a20cf064831f9c19e0c7043e7832418e087e7067832418f820be05e02e01600a00204001820be05e02e016004080030417c0bc05802800810006082f81700b00500102020c10588107041720a1020e082f4142041c105e82c4083820bd05c8106020c105f81070417e0a1020e082fc162041,0xf990f6a0f3b0f0c0edd0eae0e580e010dab0d540cfd0ccd0c770c210bcb0b750b460b160ae70ab80a890a5a0a2b09fc09cd099e096f0940091108e2088c083607e0078a073406de06af0680062a05d4057e054f052004f104c2046c041603c0039103620333030402d5027f022801d1017a014a011b00ec00bd008e005e002f0000) else (0xff07d83dc1df0007e83e81e80ec06e01f2000fd07d03d01b80bc03e7e83e81e80ec06e02f00f90007e83d01d80dc05e01f3f41f60ed05ec041fe0fd07dff83ec1d60bbfd07d83ac177fe0fd07d82effc1fa0fb075c001f20f607a03a01b00788003e41ec0f406c02e00f1f20f607a03a01b00b803c4001f20f407403601700788083e41ee0b98083fc1f20f7ff07b839c16ffe0f907b82dffc1f20f7073c001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e1e20d105881c6020f105881c6020f106881c7c41d20d1038f883b41a20718083c41da0b1f107683a40e3e20ed0748347c41de0d1038c041e20ef038c041e20ef074ff03c01de0ea07302b80ddfc0f0077839819c0ae0377f83bc19e0afef073833c15ffe0ef07382bffc1de0e7067f783ac19e0afff07783ac15ffe0ef075833ffc1e20ef067f883bc1ce0cf8083f41e20edf007683a81c80cc05601b3f01da0ea072033015806cfd076833415bfa0f107682b7f41e20ed066fe83c41da0e5fd07683ac15bfa0ed0758337c41da0eb056f883b41d60cdfd07883b41d7f40ee07603ac1940aa0354041f20f1074fc03c01d20e607202a00d1e00e907303901900a80347c83c41d20a9,0xee00eb10e5a0e030dad0d560d270cf70cc80c990c6a0c3b0be40b8d0b370ae00ab00a800a510a2209f3099c094508ef08980841081207e207b207830754072406f506c606970667063705e1058b055c052d04fe04cf04a004710442041303e403b4035e030802d902aa027b024c021d01ee01bf01900161010b00db0085002f0000)) else (if page < 10 then (0x382040d982cb66032d282934a024808207fc0fffa07dfb03dfc81e7dc0efde06fed036f481a7840c3be05fd1028e7813f3409b9604bc9024e3811efc07f7a03dbb01ddc80e6dc06f62031af017d680b6ac0574e027a1010cf807e6c037220118f007c68036240130107883841830107c83841830107c83c41830107c83c41c30107e83841830107e83c41830107e83c41c30107e83e41c30107e83e41e30107f83841830107f83c41830107f83c41c30107f83e41830107f83e41c30107f83e41e30107f83f41830107f83f41c30107f83f41e30107f83f41f30007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f7f83dc1de0df,0x8aa0894087e08680852083c0826081107fc07e707d207bd07a80793077e07690754073f072a0715070006eb06d606c106ac06970682066d06580643062e0619060405ef05da05c505b0059b058605710541051104e104b104810451042103f103c1039103610331030102d102a102710241021101e1018a013300dc0085002f0000) else (0x32618e72518df1c18971b188f12183c46b888c1a235c4460f8d0168034c1c5fbc185f9bf45e7bf05e5bcc5d3bc85d1ba45bd111dd02dd888e22051008ade16a6dd169ed4164c43b698b2221db4c59387013801cb2457d10cd902bec3009800c5682aad662a9d5429f882eaa1506a914fe0a045002aa014ac40f4f8a5703021800d4a840bfc0d503f7e03540f9f00d503c6a81cfc01aa070e006a81835419c04ed5066013354190048d506001035417403ad505b00db5415c02ed505600b354150028d5051ea808f5413c01ed50480043c41820a5038810404be20b305281c4066025f80707e81b20d2f003641a4fa83d3e20f0f881c3820c0,0x7c207aa0792077a0762073d0718070006dc06c406ac0694067c0664064c0627060205de05c605ae05890564054c0528050304eb04c704af04970472045a0442041e03f903e103bd03a503830361033f032a030802e602c402a20280025e023c021a01f801d601b4019f018a0168014600fd00b4009e007b00580042002c00160000))) else (if page < 13 then (if page < 12 then (0xba05b00ddf02e816fb815c02fdc0be057be057023df02c815ea407202d01580a9e808403be807403764032009b202100cc2019004c201900bea8157500eea019e8066580ac0175806c0175803c017b007802eb006802fc01a00b8e027003c700b801e700b801e7007801ee00f003ce009003dc012007f004801e2c0170e007b003f563a1f4239689afa11cbe6a07501ab971c644cfcb0e2e267e587199981cc066e30703132f16381cc80e4032704378f02377ef036d896f771b644b7bb8db72d03680b5b68d8a257db06c59581ac056d8c6b3d886b1d6469fd6069dd3c68bd38689d14677d10675cc064dcbc64b,0x770074f072e070d06ec06cb06aa066d064d062d060c05eb05cb05ab059605830570055e053d051d04fd04de04be04a0047f045e043e041e03ff03df03c003a2038d03780367034f032a031202ee02c902a4028c02680243022b020701ef01d701b2018d01750151012c011400f000d800c000a80090007800600048003000180000) else (0x3a01b00d00648318189d08db60ea06d01fc0fa07bd505602a014a025cec661ce865fafc569af8567fb07582afec1d60cbef075832fec1de0ebed075832fec1da0ebef07683afdc1ce0a7f7073831fbc1ce0c7f7077839fdc1d20e7ef074839fac1cfd60e5e7072fa83575418bba0d5d906aed83575c1abd40da066032c11404ae606b032018e08602373035819c0c7043011b5416baa085d504eea82672c15608bcb04d822eac13608bcb046822eac11a08b9b046822e3c11a08bc7053821f1c12e087a704b821e9c11e087c7044821e5c1120878b043fb03580afd81bc0d7bc0da06bee067013e9033809fa819404bd40da065d2065012f581af9c0cfca065b101c80d4066032008af816c037ec0be05b,0x886083d07e407a807900778076007480726070406e206c0069e067c065a0638061605f405d205b0058e05790564054f053a0525051004fb04e604d10488043f03f603e103cc03b703a20380035e033c031a02f802d602b402920270024e022c020a01e801d301b201910170014f012e010d00ec00cb00b600a1008c004200210000)) else (if page < 14 then (0xde06a83341400910306c506a81840be01fd9835406baa0b3055826c1156a01aa0410108047b81aa0be05982c01520a501800b8023d80d506683281195fc1abd00e606a8338110086008802400f4008083c41c20d501f00dc0600208803c41c20d506880c0040011007001fb81aa0be05982c015208e0177883bc1c80af0517d03801b2a703380e406e02f01500a004f026812404400ea703380e406e02f01680a80500278088036017007001a0404249014806401a00b004a022ee06a82f81660b0054827c05d7807c02000f20760340160082037d283040834e03701780a004f024807c00fe20e705802bc1540a90477b03901580a803a00e006c015a00b005002441160880086e02f014009e03e013808003e00e003df81fc0ba04001b80bc05b01f007c0372e07d02f01760b4057028813406e01f00dc06002f00b803a000fd07a03b01b80bcbe05b028013e09a04c023810c01efe06002fc1660ae04f00cf6603b01bec706ada82be827013002100f8047b81aa0be058029811c02ebf02000fe076038817809e04101bce4072fc07d83a81b40ba03d7f03ec1d40da05d01ebf81f00f706b02d80edf00f7073035816c076fe07b83981ac0b603b7503981c80a2ba05b02d01660a28003e41e80f106c02e0153820bf05a02cc15e0a28883c41800ae038810407c03801800bc0540200074b425606ae9406ba20b6059818409e03b01077034019e0ca044821fb817c0b0057829810c0840175a82be8270130041010807fe81a507881c6aa14ac014006be050027c1340960476b02d8130097043757139d1022810c084da05d027013608ae84705d982ec16ff00d274034019e0c9062024410e048,0x134412fb12bc1299125d121e11a11165114d10dd106c0fee0f8b0f4f0f2c0e940de20dcb0d740d110ca00c7d0c190bc30b610b0b0a8f0a110952090808980842081f080707ae075806e706d00687063e05f505ac0563053404f804a1045803b3038f0379032302da0277021e01ee01bc01730137011f00f000b4009c007900630000) else (0xf880c405e029e406a82b40630007883b81a00b005682340e1fe0fb07c83dc1c80d5059de010007903b01a00c204901c69415a0a9b500d5030808403ffe0f107383541820b7054827bc41dc0ea07383541a00cf06602a011c089d5067824411fe20d50568244099e20d506082b40f9fe0f10778390145e20ef072033c145d80d506802b412204cf10708354182091f006a82b4063aa0af018e941ca0adc405a029e806a82200e2051027ea8104063e20e506a82b4153e20d50548244091dc0d505f02cc1600ad04700bb5417e0b3057827e020d506000ec06002000f802e8010106a830012208701f00ec060020,0x7680738070906a5064f05eb05c805890526049c046d043103f503b9037d033402f802c902a702840264021b01f901bd0181011e00e2007e0000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<924 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3268 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002820000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3269 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3269 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3269 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3269 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3269 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3269 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3269 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3269 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3269 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3269 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3269 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3269 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3269 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3269 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 28, refAt (896+i.val)<3269 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<924) : refAt i<3269 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_7 : i<448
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
  · by_cases he7_11 : i<704
    · by_cases he7_9 : i<576
      · by_cases he7_8 : i<512
        · have h := seedPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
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
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<3269, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<924) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3269, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<924
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5170052c157c014b06bf0052c164c014b058f0052c162c014b05870052c19e4014b05830052c15fc014b057b0052c18fc014b06510052c141c014b04ff0052c1b94014b06fb0052c15c4014b05770052c15bc014b056b0052c159c014b05630052c1574014b04fb0052c1bc4014b06750052c152c014b063d0052c1b7c014b05390052c14c4014b05e50052c1454014b072b0052c0424014b002d0052c1b8c014b013f0052c0504014b004d0052c013c014b00a500b6c1b3402db00bd00b6c1a4c02db052100b6c011402db06850291404ee0e2a013b828f804ee0e2e013b828e804ee0166013b8289804ee016a013b8297804ee07a6013b8295804ee0a06013b8341804ee09ee013b8388804ee0a36013b827c804ee0576013b8047804ee0e1a013b8292804ee0e32013b8296804ee0ca2013b8283804ee09fe013b8372804ee0992013b828c804ee0c92013b8323804ee0c7e013b831d804ee0a6e013b824e804ee0e3e013b809d805b60d0a016d8196805b606ce016d804f805b6072a016d8156805b606a6016d828a805b60e52016d80b6806de0d5601b781f3806de08d60486809dc1c540277051f009dc1c5c0277051d009dc02d40277052f009dc1c3402770525009dc14dc0277049d009dc079402770519009dc140c02770683009dc13dc02770711009dc146c027704f9009dc0aec0277071f009dc00f4027700b3009dc144c027703d9009dc0f4c02770093009dc1c6402770651009dc141c027704ff009dc1b94027704fd009dc132402770649009dc191c0277063f009dc18f4027706a9009dc0d840277013b00dbc1384036f03e700dbc0ab4036f039100dbc0b44036f015700dbc0a4c036f027d03454055e055a0157813f80a4a02770503009dc1a0c027704f7009dc13e4027702bb009dc121402770487009dc13ac0277046d009dc11c4027706af009dc1074027703f9022a404c6055a0131813e81a42007b0715001ec147c007b0717001ec1474007b00b3001ec144c007b00b5001ec14bc007b03d3001ec14ac007b03d9001ec137c007b0503001ec1a0c007b04f7001ec0244007b070d001ec1494007b0719001ec14b4007b0711001ec146c007b0709001ec1464007b0517001ec157c007b06bf001ec164c007b058f001ec162c007b0587001ec19e4007b0583001ec15fc007b057b001ec18fc007b0651001ec141c007b04ff001ec1b94007b06fb001ec15c4007b0577001ec15bc007b056b001ec159c007b0563001ec1574007b04fd001ec1324007b063d001ec18ec007b027b001ec18ac007b062d001ec0a24007b061d001ec18bc007b0157001ec14dc007b049d001ec0794007b0533001ec056c007b020f001ec1cac007b009f001ec05b4007b06a9001ec1a74007b003d0098c04ac026301830098c09640a69012b81b0804ae08da012b81a780d1a013f032d004fc0d9c0721003d828c800f60a2e003d82af800f60d7e003d82c9800f60b1e003d82c5800f60b0e003d833c800f60b06003d82bf800f60af6003d831f800f60ca2003d8283800f60e1a003d827f800f60dca003d837d800f60ae2003d82bb800f60ade003d82b5800f60ace003d82b1800f60aba003d838a800f60a3e003d838b800f60a3a003d8059800f60a26003d8292800f6016a003d8297800f60e32003d8296800f60a06003d8341800f609ee003d8048800f60c76003d81ec800f60c7a003d813d800f60c56003d8316800f60512003d830e800f602ae003d829b800f6041e003d8395800f6097a003d8388800f60a36003d8384800f607a6003d8295800f60dbe003d829c800f60de2003d833a800f60a96003d82e0800f60d26003d8095800f60056003d8294800f609be003d827c800f600c6003d8298800f60bca003d80c3800f60312003d8371800f60276003d80db800f6013e003d80de800f60262003d8026800f60c0a003d801e80866031605f28107c1c54041f051f0107c1c5c041f051d0107c02d4041f052f0107c1c34041f05250107c1274041f06510107c141c041f04ff0107c1b94041f04fd0107c1324041f06390107c1454041f036d0107c1a44041f03910107c0c6c0d890157838a8055e0a3e0157838b8055e0a3a015780598055e0a260157805a8055e0a5e015781e98055e0a560157831e8055e0dbe0157829c8055e0de20157833a8055e0a96015782818055e0d060157827b8055e01220157831d8055e07b20157813d8055e0b82015783498055e00560157830e8055e0512015783168055e0c56015782948055e09be015783868055e0a4a0157838c8055e0a5a015783888055e0a36015783848055e0a320157828b8055e0abe0157835f8055e0b26015782c78055e0b16015782c38055e0cf2015782c18055e0afe015782bd8055e0c7e015783288055e0a0e0157827f8055e0dca0157837d8055e0ae2015782bb8055e0ade015782b58055e0ace015782b18055e0aba015782988055e0c92015783238055e0c72015782f28055e09e6015780b58055e037e015781f48055e0dc6015780c48055e0432015780ab8083e0a6a020f82538083e03ca020f82998083e02b6020f81268083e0306020f83958083e0a2a020f81528083e0552020f81b281a3a03cb071500f2c147c03cb071700f2c147403cb00b500f2c14bc03cb071100f2c146c03cb070d00f2c149403cb065100f2c192c03cb033103534055e0e2a0157828f8055e0e2e0157828e8055e0166015782898055e016a015782978055e07a6015782958055e0e1a015782928055e0e32015782968055e02d6015781ec8055e0a520157826f8055e0a06015783418055e09ee0157827c8055e00c6015780498055e011e015783888055e0a36015783848055e0ca2015782838055e09fe015783728055e0df6015782988055e0bca015782788055e02c2015781238055e0422015780c28055e041e015781018055e02ae01e580ad8079603be01e580f2817ca0e2f0715038bc147c0e2f0717039ac1cd40e6f070b039bc1c4c0e6f051b039bc1cdc0d05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4a7009fc12b4027f0535009fc14cc027f0161009fc056c027f01eb009fc0614027f023b0111402960e2a00a5828f802960e2e00a5828e80296016600a58289802960e1a00a5829280296055a00a5805a802960a0600a583418029609ee00a58047802960e2200a5828d802960ca200a582838029609fe00a5837280296099200a5831f802960c7600a5834280296065a00a581b280296072e00a581c88029606b203528045c1c540117051f0045c1c5c0117051d0045c02cc011705130045c02d40117052f0045c0f4c0117052b0045c04ec011701bf0045c1c34011705250045c1c640117052d0045c05ac011703d90045c14a4011704df0045c1c440117051b0045c1c240117008b0052c1464014b) (ReplayFast.packedGroup 2 0x9fc1c54027f051f009fc04ec027f008b009fc0294027f0521009fc0414027f0717009fc1474027f00b3009fc144c027f00b5009fc14bc027f03d3009fc14ac027f01bf009fc1c34027f0525009fc1c64027f052d009fc05ac027f04f3009fc0f64027f0529009fc137c027f0711009fc146c027f0709009fc13d4027f))))
def a0 : List (Nat × Nat) := [(30,0x6a834411a031), (69,0x6a834413c031), (79,0x8003fc1820b705802a4140040), (82,0x6a82dc13e031), (149,0x3fc1fa0c105d82a813403a), (152,0x30417c09f04d025812208b), (157,0x6a83440fc031), (159,0x8083541a2031), (171,0x6082c013e091046022010e010), (242,0x8003e41aa031), (907,0x35415a031)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bf0047c060c011f023b01114022e0e2a008b828f8022e0e2e008b828e8022e0166008b82898022e0e1a008b82928022e016a008b82978022e0e32008b82968022e0116008f828a8023e011e00a180b780282011f01e50047c00f4011f07150047c147c011f07170047c1474011f00b50047c140c011f06830047c13dc011f07110047c146c011f04f90047c0aec011f052f0047c1944011f05070047c1c34011f04ff0047c1b94011f05250047c1324011f05190047c191c011f05370047c1c7c011f044f0047c1144011f03f90047c1aac011f06670047c023c01730685005cc0d840173048b005cc13ac0d5d008f838a8023e0a3e008f838b8023e0a3a008f805a8023e0a06008f83418023e09ee008f83888023e0a36008f827c8023e0576008f828c8023e0a5e008f801e8023e0992008f838f8023e089e008f81fc8023e0d56008f809f8023e05a6008f8047802e60ca200b98283802e60e1a00b9827f802e60dca00b9827e802e60a4a00b9831f802e60c7600b98354802e606a600b981b380e52014301e50050c14cc0143003d0050c1c5c0143051d0050c1c540143051f0050c02d4014305030050c1a0c014304f70050c13e4014300630050c1c440143051b0050c0aec0143052f0050c1944014305070050c1c34014304ff0050c1b94014304c90050c14c4014305190050c145c014305e50050c028401730521005cc1a1401730523005cc02e4027706ab009dc1824027703f9009dc113c0277013b00a0c050402c301e900b0c082c02c3020900b0c17cc02c3018b0302402e60ca200b98283802e60e1a00b9827f802e60dca00b98050802e60a4200b98342802e60a4600b9838a802e60a3e00b9838b802e60a3a00b98059802e60a2600b98292802e6016a00b98297802e60e3200b98296802e603ca00b98299802e6049a00b9828c802e60a2e00b982af802e60d7e00b982c9802e60b1e00b982c5802e60b0e00b9833c802e60b0600b982bf802e60af600b9831f802e60df600b982b8802e60aee00b982b7802e60ad600b982b3802e60ac600b982ae802e6011600b9828a802e60e5600b98388802e60a3600b98384802e602b600b9801e802e6099200b9809f802e60a6a00b98102802e6028200b98228802e6081a00b98294802e6029200b9805c805860436018280a0c1c540283051f00a0c022c0283051500a0c04240283071700a0c1474028300b300a0c144c0283070d00a0c1494028300b500a0c14bc0283071900a0c14b4028301e500a0c14cc0283024d00a0c13cc0283051900a0c145c0283055f00a0c1afc0283059300a0c163c0283058b00a0c161c0283067900a0c160c0283057f00a0c15ec0283063f00a0c19440283050700a0c13fc028306e500a0c1bec0283057100a0c15dc0283056f00a0c15ac0283056700a0c158c0283055d00a0c1cac0283071100a0c146c0283070900a0c056c0283050300a0c1a0c028304f700a0c13e4028302bb00a0c13a40283071d00a0c08940283052b00a0c08ec0283014300c1404fe007a013f838a804fe0a3e013f838b804fe0a3a013f805a804fe0a5e013f8264804fe0ca2013f8326804fe09e2013f8205804fe08a2013f8335811f201730717005cc147401730715005cc147c017300b5005cc140c01730683005cc13dc01730093005cc023c017300b3005cc144c0173070d005cc14940173052f005cc1c640173052d005cc14d401730205005cc0584042100a1838a802860a3e00a18045802860a2a00a18084802860e2e00a1828e80286016600a18289802860e1a00a1829280286016a00a18297802860e3200a182968028603ca00a1829980286049a00a18279802860a3200a1828b802860abe00a1835f802860b2600a182c7802860b1600a182c3802860cf200a182c1802860afe00a182bd802860c7e00a18328802860a0e00a1827f802860dca00a1837d802860ae200a182bb802860ade00a182b5802860ace00a182b1802860aba00a18395802860e2200a1828d802860e1200a180ad80286007a00a18281802860d0600a1827b8028609f200a1815d8028609f600a182648028603d600a1809d80286089e00a182288028609ca00a181fc802860d5600a18206802860a5200a180a480286030600a180c38028603fe00a1811d802860e5e00a1811180286017200a180508013202770715009dc147c0277008b009dc145402770109009dc1c5c0277051d009dc02cc02770513009dc1c3402770525009dc02d40277052f009dc1c640277052d009dc079402770533009dc0934027704f3009dc146402770517009dc157c027706bf009dc164c0277058f009dc162c02770587009dc19e402770583009dc15fc0277057b009dc18fc02770651009dc141c027704ff009dc1b94027706fb009dc15c402770577009dc15bc0277056b009dc159c02770563009dc15740277072b009dc1c440277051b009dc1c240277015b009dc140c02770683009dc13dc027704f9009dc0aec027704e9009dc1c7402770223009dc14ac0277023b009dc050c0305008b801e8022e0e2a008b828f8022e0e2e008b828e8022e016a008b82818022e0d06008b827c8022e0e22008b828d8022e0166008b82898022e0ca2008b82838022e0e1a008b827f8022e0dca008b827e8022e0a4a008b82648022e0a32008b831f8022e0c7a008b81568022e014a008b83548022e06be008b81c88022e05a2008b81468022e0d9e008b813f81a2a007b0715001ec147c007b0717001ec1474007b00b3001ec144c007b070d001ec1494007b00b5001ec14bc007b0719001ec14b4007b0503001ec1a0c007b04f9001ec1c44007b051b001ec1944007b0507001ec13fc007b06e5001ec13f4007b04c9001ec1464007b0649001ec191c007b063f001ec18e4007b03d3001ec14ac007b003d0045c04ec011704f30045c05ac011703e90045c022c027f04bd009fc0ab4027f00a5009fc1aa4027f035f009fc04fc0283039100a0c0e4c028302d100a0c0cec0283015700a0c1a3c054d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2d82c7800b60b16002d82c3800b60cf2002d82c1800b60afe002d82bd800b60c7e002d8328800b60a0e002d827f800b60dca002d837d800b60ae2002d82bb800b60ade002d82b5800b60ace002d82b1800b60aba002d8298800b60c92002d8323800b60bca002d828a800b607ca002d8395800b60212002d8048800b609ba002d80a1800b6037e002d80168024e011e009380c18024e03d6009380c38024e03120093811d8024e0a42009380278024e009a0093836a8024e0d0a0093836581b82012307150048c147c012307170048c1474012300b50048c140c012306830048c13dc012307110048c146c012304f90048c0aec0123052f0048c14640123052b0048c1c74012307150048c147c012307170048c1474012300b30048c144c0123052b0048c1c940123070d0048c1494012300b50048c14bc0123008b0048c129c0123003d0048c140c012306830048c13dc012307110048c146c012304f90048c0aec012300930048c1324012305190048c18f4012303bd0048c0efc012300910050c1aac014303f90050c0e74014304530050c1a2c014303ab020e4024609aa0091838a802460a3e0091838b802460a3a00918059802460a260091839280246007a0091805a802460a06009183418024609ee00918048802860a5e00a18388802860a3600a183848028609ae00a18264802860c8e00a1831e802860c7600a1832b80286075a00a181d48028604f600a183218028604da02908047c050c011f) (ReplayFast.packedGroup 2 0xb60e2a002d828f800b60e2e002d828e800b60166002d8289800b60e1a002d8292800b6016a002d8297800b60e32002d8296800b60e22002d828d800b60e12002d8045800b6095a002d8299800b602b6002d824e800b60a6e002d827a800b60a32002d828b800b60abe002d835f800b60b26))))
def a1 : List (Nat × Nat) := [(22,0x6a82780bc031), (30,0x3541a2031), (69,0x4001aa031), (71,0xfe07002000fe07603081780b004f02480f805e020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3982ca800e60b36003982d081662001700a10005c15e40017057d0005c1604001706770005c1614001705890005c1634001705910005c1bf40017052d0005c19340017064b0005c1384001700b30005c14ac001703d10005c0fcc0017049b0005c02cc0017052b0005c00f40017063b0005c18e4001705190005c145c0017055f0005c1afc001705930005c163c0017058b0005c161c001706790005c160c0017057f0005c15ec0017063f0005c0284001705790005c15f4001705810005c19dc001705850005c16240017058d0005c1644001706fd0005c14b4001700a50005c15c4001705770005c15bc0017056b0005c159c001705630005c15740017063d0005c1b7c001705390005c14f4001705430005c1524001706730005c1494001706970005c19340017064b0005c1384001703d10005c0fcc001704f50005c1244001705350005c125c001705330005c0344001700fd0005c085c0017011b0005c00dc001705310005c1adc0017068d0005c16ec001706870005c1694001706490005c191c001705050005c14bc001706830005c01ac001705f90005c1654001705990005c16840017059b0005c1804001705fd0005c04ec0017015f0005c01040017000b001cc146c0073072d001cc1474007300ed001cc068c042100378328800de0a0e00378280800de0dca00378016800de0de20037833a800de0a960037831e800de0dbe0037829c800de00720037801b804fe0a42013f8349804fe0d0a013f83818148a02770505009dc1a0c027700b5009dc14bc02770533009dc14ac02770725009dc193c0277064b009dc149c02770109009dc02e4027703a5009dc04ec0cfd00b98295802e60a3200b9831e802e6073200b981cd802e60d5600b98345802e6084e00b981d680efa00d705050035c1a0c00d700b50035c13dc00d7052f0035c02cc00d7052b0035c00f400d7063b0035c18e400d705190035c145c00d7055f0035c1afc00d705930035c163c00d7058b0035c161c00d706790035c160c00d7057f0035c15ec00d7063f0035c028400d705790035c15f400d705810035c19dc00d705850035c162400d7058d0035c164400d706fd0035c14b400d700a50035c15c400d705770035c15bc00d7056b0035c159c00d705630035c157400d7063d0035c1b7c00d705390035c14f400d705430035c152400d706730035c149400d706970035c193400d7064b0035c138400d703d10035c0fcc00d704f50035c124400d705350035c125c00d705330035c034400d700fd0035c07f400d701210035c1c9400d705310035c1adc00d7068d0035c16ec00d705b70035c193c00d706470035c02e400d705f50035c057c00d705ed0035c165400d705270035c166400d7059d0035c168c00d701090035c07ec00d706110035c169c00d705ab0035c16cc00d7006b009fc04ec027f03a5009fc0e64027f039b009fc1aac027f068b009fc109c027f03ad01df404ee0a0a013b8341804ee09f2013b816a804ee0742013b8202804ee085a03bc8035c149c00d7002d0035c18f400d706df0035c14e400d706f10035c19d400d7054b0035c151400d7053f0035c193c00d7064b0035c0e9c00d706810035c0e8c00d703990035c14ec00d702710035c16b400d7051b0035c01ac00f501098293804260c9e010983258042609ca010980ca804260746010981388146a017301fd005cc14cc0173063d005cc1b7c01730539005cc1bc401730675005cc152c01730545005cc14fc0173064f005cc192c017300b90084c07dc021300370084c1394021301930084c14ec021305270084c0e6c074d00fd8392803f60a4a00fd8016803f6021e00fd8086803f609a600fd807e8042601ee01098076804260a3e01098291804260a3a0109817b8042608660109816b80bba01730533005cc193c0173064b005cc18e40173011b005cc07f401730041005cc07dc017304b3005cc139401730193005cc0e8c0a4d00b5827c802d609ee00b58389802d60576067a8059c0284016705790059c15f4016705810059c19dc016705850059c16240167058d0059c1644016705310059c1adc0167068d0059c16ec016706870059c1694016706490059c191c016701790059c05cc016705950059c166c016705a102cc400f60142003d82bc800f60afa003d82c0800f60cee003d82c2800f60b12003d82c6800f60b22003d837e800f609c2003d801e802ce011605368052c1a7c014b06fb0052c1a0c014b05090052c1414014b07190280402860a3200a1828b802860abe00a18050802960ab600a582b0802960aca00a582b4802960ada00a5831e802960dbe00a5829c802960a7a00a582a1802960a9200a58339802960c7e00a5831d802960c7200a582b9802960ade00a582b5802960ace00a582b1802960aba00a582ba802960ae200a582f0802960bc600a582a6802960aa600a582ac815420143063d0050c1b7c014305390050c14f4014305430050c1524014306730050c153c0143063b0050c18e4014305550050c155c014305510050c154c014305df02a64024e0a56009383928024e09720093828c8024e0c7a009381888024e07a6009382128024e051a009381478024e077a009381df8024e0c420093831881a2a0117064d0045c192c0117052d0045c0acc0117049f01f7400f609c2003d8326800f60c96003d80b7800f602fa003d8296800f60a56003d8159800f607a203f08016c1c34005b05250016c1c54005b051f0016c1c5c005b051d0016c02cc005b00b50016c144c005b052f0016c1c64005b052d0016c022c005b049d0016c14dc005b003d0016c1454005b016f0016400f6007a0093838b8024e0a3a009383888024e0a360093838a8024e0a3e009380598024e0a26009383288024e0a0e009383868024e09fe009383728024e09fa009382928024e09920093828c8024e0c8e0093831f8024e0c7a0093831c8024e055a009380528024e0d52009381af8024e0122009383458024e0d1e0093814d804c20123026d0048c09fc0519) (ReplayFast.packedGroup 4 0xb82a18002e0a92000b83398002e0a62000b835b8002e0d1a000b82dd8002e0d0e000b82d28002e0a32000b828b8002e0abe000b83288002e0a0e000b83268002e0c96000b83248002e0c8e000b831f8002e0c76000b831c8002e014a000b82b88002e0aee000b82b78002e0ad6000b82b38002e0ac6000b82ae8002e007a000b82808002e0a4a000b83728002e0d2e000b81e88002e0e4a000b81f98002e09ea000b824d8002e00160049824880126092e00498282801260a5e0049809d801260a9a0049829a801260a6600498341801260326004982a8801260ab2004982a98012601de00498035801260222004980ea8012603fa00498024803de0b3600f782d0803de0b3200f782ca803de0bf200f780ac803de03ee00f7836c803de019e00f78290803de0a3600f78342803de0e5a00f78291803de0a3a00f78381803de034600f782a0803de038a00f780e6803de029600f78274803de0a5200f781d580efa009306030024c1804009305fd0024401ae0ca2006b8283801ae0a02006b8372801ae0a4a006b807b801ae01f6006b8291801ae0d0a05208024c14d40093064f0024c19340093063b0024c0474009302170024c012400d702110035c12d400d704e70035c068400d703b10294400e60142003982bc800e60afa003982c0800e60cee003982c2800e60b12003982c6800e60b2200398298800e60d6e00398346800e60b7600398343800e60b4a00398324800e60c8e003980bd800e602ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb80598002e0a56000b80508002e0af2000b82be8002e0b02000b833b8002e0b0a000b82c48002e0b1a000b82c88002e0dfa000b82968002e09c2000b80168002e0c7a000b836f8002e0a72000b829e8002e0de2000b833a8002e0a96000b82a38002e0d7e000b82c98002e0b1e000b82c58002e0b0e000b833c8002e0b06000b82bf8002e0af6) (ReplayFast.packedGroup 0 0xb801c8002e0a6e))))
def a2 : List (Nat × Nat) := [(5,0x6a82440be01f), (22,0x1aa031), (27,0x4041aa0c0010007c032017), (28,0x6a81fc0be01f), (53,0x6a830007e01f), (69,0x1fe0de06a8304122060), (72,0x6802c01520a004f824410e010), (73,0x7f83c41bc0d5060828012204e), (80,0xc440d5), (82,0x708354122035), (89,0x6a817c09e01f), (90,0x6941ca0d5), (92,0xff07203781aa0d0064831c11c04e), (132,0x3541a009103c81c40d2048)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5450097c14fc025f053b0097c1414025f06830097c02d4025f064f0097c192c025f06470097c17dc025f05f50097c1904025f012f00a1c135c0287067f00a1c0e94028704e500a1c09d40809012f8297804be005a012f8293804be0326012f8002804be038a012f80eb804ba027700a1009dc15e40277057d009dc160402770677009dc161402770589009dc163402770591009dc14c4027706b7009dc1a34027705bb009dc1a1c027705a5009dc192402770647009dc058c02770167009dc166c02770595009dc16840b31003d8279800f60016003d8270800f60ca2003d8283800f60a32003d8323800f60c7e003d831e800f60c76003d831c800f609ba003d802c800f60286003d8280800f60dca003d827e800f602be003d80ad800f60d16003d808e800f60d52003d80b0800f60d06003d805a800f601f6003d809d800f60922003d8239800f60906003d801e805ae08ba016b825f805ae056a016b8355805ae075a016b81df805ae0776016b81e6805ae09aa064280b0c146402c3063f00b0c194402c3050700b0c050c02c3050100b0c1b9402c304fd00b0c002c02c3005900b0c057c02c3015b00b0c047402c306a900b0c18f402c3068b00b0c137402c304f300b0c12f402c304e100b0c140c02c3050500b0c109402c3048f00b0c112402c300b300b0c0efc02c3048300b0c18d402c3032301504057e0a32015f831f8057e06f6015f81ba81aa202b7061d00adc194402b7050700adc050c02b7050100adc1b9402b704fd00adc002c02b7005900adc137402b704f300adc12f402b704e100adc04fc02b7068500adc056402b700b500adc1a0c02b7050300adc141402b7042500adc125402b7044900adc050402b703bd00adc120c02b7062700adc0d14054101598279805660a32015983238056601f6015980a5805660cae01598238805660906015982758056608be06ae80a5c1874029704dd00a5c14640297064900a5c1aac0297039d00a5c0ef4029703bb00a5c1364029703af03224050e00160143802c8050e09ba014382798050e09c2014383288050e0a0e0143828c8050e0c92014381b68050e093a014382498050e0932014382828050e0a1a014383418050e0dca0143805a8050e09fa0143807d8050e02760143830e8050e027e014383428050e0282014382418050e08e2014383558050e073a014381de8050e07760143826c8050e075e064480a0c13740283064900a0c191c028304eb00a0c1abc0283065700a0c1984028303bd00a0c0eec028304d900a0c0ebc0c89013f830e804fe0016013f825e804fe09c2013f828c804fe0c92013f831f804fe0c76013f8354804fe0d12013f814b80a8202770519009dc03ec027704fd009dc002c02770059009dc1374027704f3009dc138402770647009dc18fc0277063d009dc1a2c027700b3009dc120c0277011d009dc1aa40277045d009dc1aac027703ad009dc0efc027703bb009dc13540277039f0321404760a32011d831e804760d16011d800580476097a011d8270804760c8e011d831c804760d0a011d814d804760d1e02a08059c13f40167000b0059c0164016704bd0059c1384016706490059c191c016706390059c13bc0167005d0059c1ad4016706850059c0d140167068f01504017609ba005d832b801760cde005d81df801760776005d826a80176073e0642802cc146400b3063d002cc0a1c00b302830345400f60016003d825e800f609c2003d8323800f60c72003d830e800f60506003d8151800f60646068e801cc18f4007306df001cc14e40073053d001cc150c00730549001cc19cc0073063b001cc18e400730059001cc017400730553001cc15340073055902a84002e09c2000b80508002e0af2000b82be8002e0b02000b833b8002e0b0a000b82c48002e0b1a000b82c88002e0c9a000b83258002e0a2a000b837e8002e0a5a000b80598002e0a56000b801c8002e0a6e000b8005800f60a26003d801e80476097e011d802a8047607de011d824f81492007b0515001ec144c007b0015001ec14dc007b052d001ec00b4007b06f1001ec19d4007b054b001ec18f4007b06df001ec14e4007b0651001ec141c007b0519001ec1934007b064b001ec00f4023b04ff008ec1494023b06e5008ec127c023b04fd008ec0fcc023b04df008ec0f3c023b03c9008ec0f1c023b0505008ec14bc023b0527008ec14a4023b0683008ec02d4023b00f7008ec03ec023b001b008ec1214023b0487008ec14cc023b0193008ec03f4023b0535008ec0684023b0257008ec0714023b01cf008ec00c4023b0033008ec0014023b000f0349403f60a3200fd831f803f608da00fd8235803f60d5200fd822e81aaa01f7042d007dc109c0d5500f78328803de0a0e00f7827f803de0dca00f7827e803de0a4a00f7828c803de0c7e00f781b3803de06c206a8800dc14dc00370485000dc1cc4090d00158378800560cea001582a5800560c7a0015836f800560a720015800d80056002a0692801ec14b4007b064d001ec192c007b063b001ec18e4007b0049001ec0adc007b03ef001ec13d4007b052d001ec1934007b064b001ec18ec007b0639001ec0124007b02b7001ec0fbc007b0491001ec14d4007b03f1001ec0f3c007b052f001ec0f1c007b0529001ec0684007b0497001ec14cc007b03c9001ec149c007b0193001ec1414007b0683001ec137c007b0651001ec141c007b0501001ec1b94007b0515001ec01ac007b002d001ec00f401ef00e9007bc03b401ef01c5007bc148c01ef051d007bc075401ef0685007bc1cb401ef010f007bc148401ef00c5028d401260a5a00498326801260c960049824f801260dae004981f9801260d06004981e781412007b052d001ec1454007b002d001ec1934007b064b001ec18ec007b0639001ec01ac007b02b7001ec0444007b03f1001ec0fbc007b01d5001ec137c007b03cf001ec0f24007b03c7001ec1244007b0497001ec14bc007b0527001ec14a4007b0535001ec14cc007b0193001ec06840389) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x12f8050804be0af2012f82be804be0b02012f833b804be0b0a012f82c4804be0b1a012f82c8804be005a012f8298804be0d6e012f8346804be0b76012f8343804be0b4a012f8324804be0c8e012f8241804be08be012f822e804be0646012f8150804be0546012f8319804be0c6a012f825f804be055e012f8158804be07d6012f8289804be0a4a012f80a3804be003e012f8074804be0d56012f8305804be0812012f8273804be025e014382ca8050e0b32014382d08050e0b36014383008050e0bfa014381088050e042a0143810e8050e0062014380e28050e09660143827281bba025f052b0097c14bc025f01470097c14cc025f063d0097c1b7c025f05390097c1bc4025f06750097c152c025f) (ReplayFast.packedGroup 2 0x4be0c7a012f836f804be0a72012f8378804be0cea012f82a5804be0a8a012f829f804be0a76012f828c804be0d16012f801e804be0a56012f809d804be0a5a012f824d804be0a0a012f8341804be016a012f8248804be0a6a012f8297804be09ea012f8279804be0016012f825e804be09c2))))
def a3 : List (Nat × Nat) := [(5,0x35413c05f), (10,0x6a807c02200f), (13,0x10007c83b81c80de06a82f816607e), (28,0x5a806a8184042011), (30,0x10107f835419e05f), (36,0x3fc1bc0d506783040c0041), (44,0x6a833c13e08f), (46,0x7d83b81d60de06b033c11c086), (89,0x1b307e03ec1dc0d506782f810c05f), (123,0x7f835417e040), (125,0xff077839019e0a2), (126,0x3fc1fa0fb07b83901aa0b3), (142,0x6cc1aa0be05d823810c05f), (151,0x8083fc1f40ee06a82f816e0b304702180be03b), (157,0x6a81840be04f), (159,0x35417c0ba059823810e05f), (160,0xf807b83b81bc0d506782d811c08a), (165,0x7703a81c80de06a833c11c087), (172,0x4041fe0e406f035419e0be05d82d811c087), (175,0xff06a82fc16609f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10d80968043609ea010d8297804360922010d829a804360a32010d828b804360abe010d835f804360b26010d82c7804360b16010d82c3804360cf2010d82c1804360afe010d82bd804360c7e010d834f804360ae2010d82bb804360ade010d82b5804360ace010d82b1804360aba010d80a380436027e010d8342804360a42010d8064804360c7a010d836f804360a72010d8378804360cea010d82a5804360b7e010d8349804360c3a010d8298804360d6e010d8346804360b76010d805a8043600c2010d82d38043600c6010d82d1804360b56010d82d7804360b72010d82db804360b66010d827c8043609ee010d825e8043609c2010d80168043602b6010d828f8043602c2010d80b1804360cae010d8161804360b6a010d8176804360d76010d80cd8043605ae010d837c804360a3a010d833d80436054a010d807680436059e010d816680436097e010d80868059e0e1e016780ea8072202c7052100b1c14cc02c704f300b1c146402c7064700b1c1aac02c705ad00b1c11c402c701ed00b1c1abc09050161821480586085e06aa80adc149402b700c900adc141402b7068300adc00b402b704c700adc009402b700f900adc056c02c300a900b0c029c02c3008100b0c019402c3051d00b0c1cb40a35015b82928056e0a0a015b83418056e0a5e015b82968056e005a015b83268056e0c96015b80928056e03a6015b80898056e021e015b80768056e097e015b828e8056e07e2015b83968056e09be015b828d8056e032a01c680a3c18f4028f06df00a3c14e4028f06f100a3c19d4028f054b00a3c16fc028f069300a3c1494028f002d00a3c12dc028f027f00a3c0a14028f051300a3c147c028f06f700a3c051c02b701b100adc04bc02b7052100adc1a1402b7052300adc03a402b700f500adc021402b7011100adc04940151012f8064804be01f2012f8087804be0232012f8092804be0066012f82ea802a2025b063d0096c1b7c025b05390096c1bc4025b06750096c152c025b05450096c14fc025b053b0096c1464025b068b0096c00f4025b052b0096c04ec025b052d0096c125c025b05330096c127c025b05250096c126c025b052f0096c13d4025b000b0096c12f4025b04e10096c00b4025b06470096c18fc025b06390096c13f4025b012d0097c1484025f06a90097c1a3c025f00c90097c0a6c025f011d0097c0a9c025f04b70097c0a04025f04bf0097c147c025f01b10097c03e4025f006d0097c043c025f01250053404b60a32012d828b804b60abe012d835f804b60b26012d82c7804b60b16012d82c3804b60cf2012d82c1804b60afe012d82bd804b60c7e012d837d804b60ae2012d82bb804b60ade012d82b5804b60ace012d82b1804b60aba012d827e804b60c7a012d836f804b60a72012d8378804b60cea012d82a5804b60a8a012d829f804b60a76012d8345804b6007a012d8295804b60276012d8296804b6092e012d8299804b6093e012d8292804b60922012d829a804b60936012d8297804b609ea012d8005804b609c2012d8016804b60d0a012d8291804b601d2012d8097804b6025a015b825b8056e04fa015b81408056e0a26015b828f8056e0dee015b80a38056e01ea015b80d88056e0222015b808c8056e024a015b80188056e0b8e00a68097c14c4025f06b70097c1a34025f05bb0097c1414025f06830097c02d4025f00610097c169c025f00630097c168c025f05ab0097c16bc025f05b90097c1494025f04f70097c14bc025f002d0097c16dc025f064f0097c192c025f04e90097c04bc02b704e500adc064c02b7014300adc149c02b7065700adc10bc02b7065f00adc19fc02b705b500adc147c02b704df00adc066c02b7008700adc03d402b7002b00adc072402b701d30054404be09d2012f8292804be01d2012f8298804be0d6e012f8346804be0b76012f8282804be0d06012f805a804be00c2012f82d3804be00c6012f82d1804be0b56012f82d7804be0b72012f8297804be005a012f80978056e0cae015b82178056e0b6a015b828f8056e0336015b80438056e01ea015b80158056e039a015b80e9802a2025f04e90097c14c4025f06b70097c1a34025f05bb0097c16dc025f05050097c1a0c025f00b50097c0184025f05a70097c018c025f05a30097c16ac025f05b30097c1494025f052f0097c14b4025f002d0097c1464025f064d0097c192c025f06ab0097c16b4025f04290097c147c025f00f50097c00ac025f00710097c029c025f01250097c074c025f01110097c071c025f04bf0097c137c07e1012d8291804b6007a012d8295804b60276012d8296804b60922012d829a804b6093e012d8292804b601d2012d831e804b60dbe012d829c804b60de2012d833a804b60a96012d82a2804b60a7e012d829d804b60a32012d8345804b60a62012d835b804b60d1a012d82dd804b60b6e012d824d804b60a0a012d8341804b6016a012d8030804b60b4e012d8031804b60b46012d82d5804b60b66012d824b804b60a66012d827b804b60a5e012d827a804b609e6012d8327804b60c9a012d8324804b6025e012d8277804b60d6a012d832b804b60cde012d8333804b60ce2012d82d6804b6035a012d80968056e02b6016180a18058602c2016380d08058e0346016382948058e0a3a0163813c80eca02c3053100b0c1adc02c3068d00b0c16ec02c305b700b0c141402c3068300b0c02d402c3006100b0c169c02c3006300b0c168c02c305ab00b0c16cc02c305ad00b0c14d402c3052f00b0c002c02c304bd00b0c138402c3002d00b0c179402c301cd00b0c076402c3021d00b0c063402c3021100b0c17e402c305fd00b0c17cc02c3018100bf4056e0982015b80388056e05da051e8031c028400c705790031c15f400c705810031c19dc00c705850031c162400c7058d0031c164400c705970031c167400c7059f0031c16640d410061827c8018609ee006180308018e00c6015b828d8056e0e5a051c80a1c18340287018f00a1c169c028705ad00a1c16cc0b55) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5070096c1464025b064d0096c192c025b063f0096c16fc025b014b0096c1a4c025b052b0096c04ec025b052d0096c0fbc025b03f30096c12fc025b02af0096c0ac4025b04df0096c144c025b05010096c1494025b00190096c1b94025b00c90096c13f4025b015f0096c1aa4025b04850096c121c025b06630096c03f4025b03430096c14d4025b025b0096c0434025b04c70096c03e4025b010f0096c0464025b00330096c003c025b012f0096c14a4025b01b10096c0f540a5d010d81768147a007b000b001ec1384007b0063001ec168c007b06bf001ec164c007b058f001ec162c007b0587001ec19e4007b0583001ec15fc007b057b001ec14c4007b06b7001ec1a34007b05bb001ec16dc007b0519001ec145c007b055f001ec1944007b0507001ec18fc007b04f5001ec00f4021b052b0086c04ec021b052d0086c126c021b04910086c1414021b052f0086c14d4021b06830086c02d4021b049f0086c125c021b05330086c0184021b05a70086c16ac021b05af0086c16cc021b05b90086c1a7c021b050b0086c15c4021b04fd0086c15dc021b015f0086c15bc021b012d0086c15ac021b05670086c158c021b055d0086c051c021b013f0086c1a14021b010d00adc13a402b701a900adc058c02b7065702da40436007a010d8295804360276010d829680436093e010d829280436092e010d8299804360ca2010d8283804360936010d8282804360d06010d8285804360016010d827e8043602be) (ReplayFast.packedGroup 1 0x96c1484025b06570096c194c025b003d0096c13cc025b000b0096c1384025b002d0096c1bc4025b06750096c152c025b063d0096c1b7c025b05390096c1944025b))))
def a4 : List (Nat × Nat) := [(30,0x8083fc1aa05f), (48,0x6941aa065), (49,0xddc0d5), (134,0x3b81aa0be055029811c02e), (150,0xff077039c1aa0b6047021c0f205f), (161,0x3971c0c1cc0e403c81c40d2025), (163,0x2d406cc1aa0c004f823c10e08003e81e40e204f), (176,0xff077839015e0a2)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d80a3801f60a6a007d807e801f60c0e007d805a801f60d06007d8281801f60a0a007d8132801f6082a007d8363801f609a2007d81ab801f60222007d8262801f60e16007d8090801f603fa007d828d801f6032a007d8067801f600ce007d80fd801f600fa015f80ee8057e0a1e015f80f081b72028f04f300a3c00f4028f04e100a3c002c028f015b00a3c1214028f012d00a3c13ac028f064700a3c13b4028f06af00a3c1944028f050700a3c1404028f06e500a3c1a14028f052300a3c1494028f012f00a3c13f4028f032100a3c1464028f063d00a3c04fc028f068b00a3c12f4028f032300a3c0a84028f063300a3c0434028f00f500a3c131c028f02a300a3c12fc028f062d00a3c12ec028f06df00a3c14e4028f06f100a3c19d4028f054b00a3c1514028f053f00a3c14ec028f048700a3c13bc028f002d00a3c1934028f064b00a3c1924028f063f00a3c18ec028f04f100a3c096c028f00e900a3c02cc028f06b500a3c0d54028f011100a3c14ac028f066700a3c0464028f012900a3c04ec028f002b00a3c0384028f052d00a3c01fc028f03f300a3c0abc028f051d00a3c144c028f02e700a3c0ba4028f06eb00a3c0af40625012f8270804be007a012f8279804be0016012f80ad804be090e012f8242804be005a012f8378804be0cea012f82a5804be0c7a012f836f804be0a72012f8328804be0a0e012f8326804be0c96012f825b804be00b2012f8295804be0276012f8296804be07de012f81f9804be055e012f8158804be097e012f826f804be0a26012f8280804be0a4a012f8372804be025e014782908051e0d0a0147822d8051e0a46014782998051e028e015f82e08057e0502015f83498057e0a3e015f807a8057e02be0163829a8058e04b6016380748058e02220163808c8058e024a016380188058e0dd6016382e38058e0a5e016380d88029a02bf065100afc141c02bf050100afc1b9402bf04fd00afc149402bf002d00afc193402bf00fd00afc02d402bf068300afc140c02bf050500afc099402bf044500afc1bac02bf06c700afc046402bf04d100884051e0ca2014782838051e0a02014783728051e09fa014782928051e0a260147826f8051e00b2014782958051e096e014780168051e0c7a0147836f8051e0a720147829e8051e0de20147833a8051e0a96014782a38051e0a32014783458051e0a82014781428051e0a3e0147807a8051e010a014780a38057e0a6a015f807e8057e016a015f83418057e0a06015f82828057e0362015f81ea8057e0152015f82948057e015e015f8007800ca028f052500a3c1464028f063d00a3c1a2c028f028500a3c147c028f00f500a3c1b7c028f053900a3c14f4028f06f100a3c19d4028f054b00a3c151c028f054100a3c145c028f055f00a3c1afc028f059300a3c163c028f058b00a3c161c028f067900a3c160c028f057f00a3c15ec028f063f00a3c1944028f050700a3c1404028f06e500a3c1bec028f057100a3c15dc028f056f00a3c15ac028f056700a3c158c028f055d00a3c144c028f04df00a3c0164028f052b00a3c12dc028f002d00a3c096c028f00e900a3c051c02bf011100afc14bc02bf011900afc0f5402bf003300afc003c0a51012f8328804be0a0e012f8005804be09c2012f801e804be0c9a012f8325804be00b2012f8295804be0276012f8296804be07de012f8158804be0a02012f8372804be09fa012f8292804be055e012f8289804be07e6012f826f804be097e012f825b804be025a012f8279804be02b6012f8242804be09d6012f8243804be005a012f831e804be0dbe012f829c804be0a7a012f8378804be0cea012f82a5804be0a8e012f828c804be0c8e012f831f804be0c72012f8265804be0d5e012f8354804be09da012f800d804be08da012f805a804be0a6a012f8341804be0a06012f8282804be04be012f8226804be088e012f81ea804be08c6012f8294804be099a012f819b804be025e015f83858057e0db6015f82a08057e0a3a015f82638057e01f2015f80078057e0102015f8351800ca025b04f30096c00f4025b04e10096c002c025b015b0096c1214025b04eb0096c121c025b002d0096c18f4025b06df0096c14e4025b053d0096c1bc4025b06750096c152c025b05470096c1afc025b05930096c163c025b058b0096c161c025b06790096c160c025b057f0096c15ec025b05190096c145c025b055f0096c1944025b05070096c1934025b064b0096c18fc025b06530096c1164025b045d0096c14cc025b05210096c04b402bf04b700afc016402bf052b00afc04ec02bf052d00afc0fbc02bf03f300afc0abc02bf02b100afc12fc02bf04df00afc144c02bf050100afc149402bf06e500afc032402bf04fd00afc1bec02bf00fd00afc15c402bf053500afc15dc02bf025b00afc15bc02bf056b00afc159c02bf056300afc157402bf012f00afc1a2c02bf054100afc0a1402bf014700afc147c02bf052f00afc03e402bf03d500afc043c02bf052900afc046402bf000f0019404be0a4a012f8289804be096e012f8290804be005a012f8378804be0cea012f82a5804be0c7a012f836f804be0a72012f82e0804be0502012f8349804be0a3e012f807c804be00da012f8087804be0232012f8093804be0062012f82e28030a025b04f30096c00f4025b04e10096c002c025b015b0096c1214025b045d0096c1484025b04590096c14cc025b05190096c191c025b063d0096c18e4025b012d0097c1a2c025f068f00974056e0ca2015b82838056e06da015b80af8056e0a02015b827e81b92025f06570097c00f4025f04f30097c002c025f04bd0097c1384025f06510097c141c025f064d0097c1924025f04850097c121c025f02a10097c0a8c025f06610097c13bc025f029b0097c18d4025f05230097c1ad4025f06c10097c13c4025f050b0097c1424025f06830097c13fc025f05010097c140c025f05050097c0ac4025f038b0097c14b4025f04770097c04ec025f04450097c0f140a55) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf5004cc01fc01330529004cc0384013301a5004cc038c013300990090c025c024305110090c004c024303f50090c144c024304470147401f609e6007d801e801f609c2007d8005801f602b6007d8242801f6025a007d8275801f60c8e007d8276801f60d5e007d8097801f6090e007d825e801f6005a007d831e801f60dbe007d829c801f60de2007d833a801f60a96007d82a2801f60a7e007d8328801f60a0e007d8298801f60a32007d828b801f60c9a007d831f801f60c76007d82f2801f60a02007d8292801f60dca007d827d801f609fa007d837d801f60d0a007d8190801f60646007d8291801f6027e007d8150801f60546007d8345801f60a76007d8319801f6097e007d8086801f601ea) (ReplayFast.packedGroup 2 0x4cc13440133051d004cc02d401330683004cc141401330503004cc181c01330523004cc002c013304bd004cc13840133002d004cc19440133064f004cc19240133063b004cc0e240133038b004cc0a8c013302a5004cc0c94013304bb004cc1a240133062d004cc18d4013306bb004cc1bcc0133))))
def a5 : List (Nat × Nat) := [(62,0x1fe0ee06a83000f205f), (76,0x3dc1dc0ec07283541820be05e82e816e0ac04701e80be041), (150,0xff077039c1aa05f), (151,0xff077035411e05f), (173,0x7f835417e09f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4890001c1974000706ab0001c16b40007066d0001c1994000700e30001c14cc0007045b0001c1484000700f90001c01bc000700a70001c02bc000700330001c00c4000704b50001c1bcc000705290001c003c000700130001c1a4c0007051d0001c000c01eb072d028d4038e09d600e382928038e0a3e00e382978038e00c600e382d18038e005a00e382988038e0d6e00e383468038e0b7600e382db8038e0c8e00e382768038e04ca00e380a18038e0d5e00e380e38038e062e00e380e98038e03aa00e382918038e01ea00e380548038e01aa0110803bc146400ef00b5003bc058400ef051f003bc03ec00ef052b003bc144c00ef0021003bc149400ef0531003bc1adc00ef068d003bc16ec00ef0063003bc168c00ef0061003bc169c00ef05ab003bc16bc00ef05b9003bc1c7c00ef052f003bc13a400ef002d003bc11fc00ef066b003bc1aac00ef0659003bc16d400ef009d003bc099400ef00770071c1a1401c7046d0071c148401c705350071c03e401c700c90071c066c01c7010f0071c0754039100778298801de0d6e00778346801de0b7600778031801de0b460077805a801de00c2007782d3801de0b56007782d7801de0b72007782da801de09de00778292801de0a260077828f801de0a5e00778016801de0ca200778326801de0c9200778291801de0d6a00778043801de01ea00778278801de015200778057801de024a007780e9801de0062007780e4801de00ee00e38273811da013b0651004ec192c013b04690299401de0a4a0077827b801de005a0077831f801de0c7600778268801de06ae0077808a801de0e5a0077803b8146a0133007d004cc00f4013304e1004cc19340133064b004cc140c01330505004cc10940133043d004cc14ac0133013b004cc0fcc0a59007d8005801f602b6007d801e801f609e6007d8270801f60a32007d8328801f60c9a007d8325801f6090a007d8243801f6025a007d803e802660a660099822d802660a420099804c8027608da009d8235802760a46009d8355802760d82009d805a802760a12009d83418027609fe009d8280802760a0a009d81fd80276082a009d823180276070e06c6804cc13cc0133003d004cc13840133000b004cc056c01330485004cc01f401330533004cc116c01330521004cc04bc0133012d004cc121c0133002d004cc1bc401330675004cc152c0133063d004cc1b7c01330539004cc146401330651004cc19340133064b004cc191c01330639004cc14d401330099004ec11c4013b06ab004ec02d4013b0683004ec140c013b0505004ec0fec013b0463004ec1334013b009d0071c1a3c01c7061f0071c189c01c706250071c16fc01c7061d0071c1a4c01c700b30071c04ec01c7070f0071c14b401c703ef0071c0fcc01c702af0071c0ac401c704bf0071c113401c703d50071c144c01c705250071c1aec01c705290071c005c01c7025f0071c03e401c7000f0071c043c01c701190019402ce0c9200b38295802ce077600b381de802ce09b200b381d781912013b04bd004ec0a84013b02a3004ec0d14013b04fd004ec1424013b04ff004ec0e340a01009982908026609de0099800580266097a00998270802660ca200998283802660c9200998323802660c7600998291802660d6a00998360802660cde00998285802660a1200998280802660132009d8150802760546009d8344802760562009d830e802760a5a009d802e802760276052a804cc194401330507004cc148401330523004cc1b040133050b004cc142401330501004cc002c013304bd004cc138401330649004cc191c0133063b004cc18e40133068f004cc189c0133061d004cc1a24013302a5004cc0ac40133052d004cc04ec013303bb0295401f6025e007d8096801f609e6007d801e801f609c2007d8005801f602b6007d8242801f609d6007d8243801f6097a007d828c801f60c9a007d8325801f60c8e007d831e801f609da007d8357801f60132007d8278801f600fa009d815180276054a009d814b802760d16009d814d802760166009d8295802760276009d81f7814b200fb0651003ec141c00fb000b003ec056c00fb04f3003ec00f400fb04e1003ec121400fb0487003ec04bc00fb012d003ec13ac00fb0647003ec13b400fb06af003ec01f4013b0099004ec13c4013b009d0071c142c01c706830071c141401c705090071c13fc01c705190071c18f401c702b10071c0e2c01c7038d0071c14b401c7013b0071c14ac01c700b30071c133c01c704710071c038c024302970090c0c8c0243029f0090c1a2c024303490090c18dc024303bf0090c0eec024303cb0090c13540c8500e382958038e099600e380058038e097a00e382708038e0a3200e383248038e0c7a00e381508038e053600e381a28038e0d1600e381938038e0c5200e381dd8038e077a00e3826c8038e075e06448059c13bc0167000b0059c12f4016704e10059c1924016706470059c18ec016706b50059c01740167061d0059c0a5c016706890150402760016009d825e8027609c2009d827e802760d0a009d819180276027e009d8151802760166009d8158802760a56009d809d814b20133007d004cc13cc0133003d004cc13840133000b004cc056c01330485004cc04b4013304eb004cc191c013304ed004cc1abc0133012f004cc121c013304ef004cc12f40133002d004cc18f4013306df004cc14e4013306f1004cc19d40133054b004cc15140133053f004cc194401330507004cc14640133064d004cc14d40133046d004cc11ac01330523004cc1aac013300b5004cc1a0c01330503004cc141401330721004cc10540133051d004cc1b1c013304d1004cc0264013b04ff004ec1b94013b04fd004ec0c84013b0323004ec04fc013b02a1004ec0a8c013b068b004ec14ec013b0633004ec18b4013b0635004ec12fc013b02ad004ec0ac4013b010d004ec1bcc013b0513004ec14b4013b007f004ec14a4013b0155004ec0074013b0013004ec0694013b0097004ec02740065) (ReplayFast.packedGroup 3 0x218294800860322002180e380086039e002180198008600620021800780086000a06928001c002c000704e10001c018c000705a30001c00b4000706f10001c19d40007054b0001c14c4000706b70001c1a34000705bb0001c16dc0007063d0001c1b7c000705390001c1944000705070001c14640007064d0001c192c000704f30001c00f40007015b0001c01f4000704e90001c02640007050d0001c1a0c000704f70001c02d4000700610001c03ec0007071f0001c0584000705a70001c14ac0007051f0001c16ac0007013b0001c16cc0007052d0001c0fcc000703ef0001c0abc000704df0001c12fc000702b10001c144c000705250001c0084000706e50001c13ec000704fd0001c01dc0007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f8298801be0d6e006f8346801be0b76006f8343801be0b4a006f8324801be0c8e006f80bb801be02e2006f82ca801be0b36006f82d081662007b0659001ec1974013900218297800860a260021826f8008609d200218016800860de20021833a800860a960021831e800860dbe0021829c800860b5a0021821a800860792002181e3800860a4e) (ReplayFast.packedGroup 1 0x1be0006006f829b801be0142006f82bc801be0afa006f82c0801be0cee006f82c2801be0b12006f82c6801be0b22))))
def a6 : List (Nat × Nat) := [(1,0x3fc1aa05f), (16,0x26607f03c01de0e607083541a20ae048020004000e), (30,0x100077839c1aa078), (55,0x3540be04f), (78,0x10007b03a01aa078), (89,0x7703a81bc0d5063023811404e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5930044c163c0113058b0044c161c011306790044c160c0113057f0044c15ec011305310044c1adc0113068d0044c16ec011305b70044c1464011305170044c157c0113063f0044c137c011303df0044c14140113052f0044c1a0c011301af0044c1a7c011300b50044c0184011306d70044c15c4011305a70044c15dc011305ab0044c15bc011305b30044c15ac011305670044c158c0113055d0044c1bdc011300770044c02bc011301cf0044c03d4011300a70044c071c0113053b0044c184c0113014b0044c195c0b590077803e801de0a5a00778037801de0a56007781e4801de0a4e0077826f801de01c600778289801de005a00778378801de0cea007782a5801de0c7a0077836f801de0a720077804c801de00620077800281a4a004300e30010c144c0043007d0010c14b40043006f0010c14ac004300030010c018c004305a30010c1afc004305930010c163c0043058b0010c161c004306790010c160c0043057f0010c15ec004305310010c1adc0043068d0010c16ec004305b70010c1464004305170010c157c0043063f0010c01dc004304f50010c04b4004305050010c1a0c004300610010c02d4004305a70010c00740043069f0010c16ac0043051f0010c15c4004305b30010c15dc0043056f0010c15ac004305670010c158c004300170010c1574004300890010c03e4004306f70010403e6001600f9803e803e60a5a00f98326803e60c9600f98270803e607e200f98158803e6097e00f98037803e60a5600f9803b803e6025a00f98282803e60d0600f98030803e60a5e00f9827a803e609d200f98071803e60a2600f9802c803e6000600f9829b803e600c600f982d1803e6005a00f9831e803e60dbe00f9829c803e60de200f9833a803e60a9600f982a2803e60a7e00f98298803e60d6e00f98346803e60b7600f982db803e60a3e00f98044803e601fe00f9821b803e6024200f9832a803e60cda00f981e1803e60b4e00f982d5803e60b6600f982d6803e601f2012f829d804be0d26012f81cd804be0a4e012f80c8804be038e012f80e7804be03a6012f8019804be0baa00a8807cc13d401f304e9007cc03d401f1012d828c804b60876012d838e804b60a06012d805a81a0a024304e90090c038c024305130090c000c0243064f0090c19340243052f0090c10dc0243014f0090c19b4024306650090c0ed40a5100f9828f803e609ea00f98274803e60a2600f98016803e60c9e00f98325803e6006200f98259803e6000a00f982e3803e60a4e00f98053803e6074600f980e9803e609ca00f9821c803e6038e052e807ac147c01eb0651007ac141c01eb0501007ac1b9401eb04fd007ac13ec01eb002d007ac02bc01eb0119007ac02a401eb00a7007ac044401eb006d007ac035401eb0521007ac0c5c0a4500e3803e8038e0a5a00e380378038e0a5600e380058038e09c200e383268038e0c9600e381e88038e055e03f08044c1464011305170044c157c011306bf0044c164c0113058f0044c162c011305870044c19e4011305830044c15fc0113057b0044c18fc0113006f0044c14ac011304230044c1414011306830044c1a7c011305710044c15dc0113056f0044c15ac011305670044c158c0113055d0044c195c011305310044c1adc0113068d0044c16ec011300630044c168c011306530044c0184011305a70044c16ac011305af0044c16e4011305b50044c14bc011306590044c197c011300030044c14dc0113051f0044c03fc011300770044c13d4011304e90044c01f40113052d0044c00b4011305130044c1bdc011300890071c038c01eb04df007ac0f2401eb03c7007ac149c01eb0529007ac001401eb019d007ac00c401eb01cf00e44038e0c7a00e3836f8038e0a7200e3829e8038e0de200e3833a8038e0a9600e382a38038e0b7a00e382a08038e0a2600e382978038e001600e380378038e0a5600e3802c8038e09c200e380168038e0c9e00e383258038e078600e3833f8038e075600e382938038e0a5200e380a98038e000a00e380ce8038e006200e380e780722011305130044c14bc0113051f0044c002c0113006f0044c14ac011300590044c13840113002d0044c18f4011306df0044c14e4011306f10044c19d40113054b0044c15140113053f0044c193c0113064d0044c192c011306490044c14ec011306930044c1874011300890071c02a401c700af0071c074c01c700990071c0f0c01c7067f0071c136401c705270071c191401c701530071c136c01c700330071c072401c704b50071c139c0761009982898026600fa009982968026600de0099829580266005a0099826f80266078e0099801980266001e0528803bc13a400ef007d003bc14b400ef006f003bc14ac00ef0003003bc14dc00ef04e1003bc018c00ef05a3003bc00b400ef06f1003bc19d400ef054b003bc14c400ef06b7003bc1a3400ef05bb003bc16dc00ef063d003bc1b7c00ef0539003bc146400ef064d003bc192c00ef03f3003bc0fbc00ef04df003bc0a5400ef03c9003bc0f1c00ef03cf003bc12fc00ef0513003bc149c00ef0529003bc141400ef052f003bc1a0c00ef0253003bc02d400ef0061003bc169c00ef05ab003bc16cc00ef001d003bc147c00ef0077004cc005c0133003d004cc064c013301c7004cc073c01330033004cc00c40133000f004cc00140d25001d821580076086206aa800bc1bc4002f0675000bc152c002f063d000bc1b7c002f0539000bc0074002f00170349401f60006007d829b801f60142007d82bc801f60afa007d82c0801f60cee007d82c2801f60b12007d82c6801f60b22007d8298801f60d6e007d8346801f60b76007d8343801f60b4a007d8324801f60c8e007d80b4801f602ca007d82ca801f60b36007d82d08166200ef051f003bc000c00ef04e1003bc1bc400ef0675003bc152c00ef063d003bc1b7c00ef0539003bc193400ef064b003bc138c00ef03f3003bc0fbc00ef0295003bc12fc00ef0513003bc008400ef001d003bc005c0d25) (ReplayFast.packedGroup 4 0x7828c8001e0a2e000782af8001e0d7e000782c98001e0b1e000782c58001e0b0e0007833c8001e0b06000782bf8001e0af60007831f8001e0ca2000782838001e0a02000783728001e0df6000782b88001e0aee000782b78001e0ad6000782b38001e0ac6000782ae8001e01c6000782898001e002e000780378001e0a56000780168001e0c7a0007836f8001e0a72000783788001e0cea000782a58001e0a8a0007829f8001e0a7a000782a18001e0a92000783398001e0c760007831c8001e0a76000783498001e0736000782938001e0132000780198001e0062000780068001e000e00af82a9802be0a9a00af82ac8154201330651004cc141c01330501004cc1b94013304fd004cc13ec013304f5004cc000c01330537004cc03fc0133007d004cc14b40133002d004cc0464013301cf004cc044401330095004cc1294013306ed004cc14d401330521004cc03a401330317029140256005a00958282802560a5e0095834180256035e009580e480256038e0095827b80256012a009980cb802660a3a009983968146a011304f50044c038c011305130044c147c011300170044c000c011305370044c03fc011300210044c01f40113052d0044c002c0113006f0044c14ac011300590044c1384011300630044c168c0113002d0044c18f4011306df0044c14e4011306f10044c19d40113054b0044c15140113053f0044c1afc0113))
def a7 : List (Nat × Nat) := [(3,0x2020d506383000be05002080bc040006), (11,0x6a80bc02200f), (14,0xef072033c15e0a2), (16,0x7783540be041), (59,0x2200d5068817c04000e), (62,0x3540c205f), (68,0x2020d506882b80be041), (74,0x170078035410007f028012407a02f), (76,0x22210106a83000be050024810405e020), (113,0x35412205f), (122,0x4441aa0c005702000dc04101f008001c007), (150,0x10107883bc1aa0cf)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xff8037803fe0a5600ff802c803fe09c200ff828c803fe0c7a00ff8281803fe0a0a00ff81ef803fe089600ff81de803fe077e00ff835d803fe05de00ff8314803fe0c6e068a807cc1b5c01f304b1007cc14140d0500f58285803d60a1200f58341803d60a0200f5825881412015f06510057c141c015f03850057c1c14015f05010057c13f40dc90099801780266000e009982638026600420099803e802660a5a009980058026600de009982958026600b20099825e8026609c20099803b80266013200af816d802be05de00af817c802be0a0a00af8341802be09f200af8172802be015e00f58314803d60c4a00f581de803d607d602a28057c182c015f000b0057c01bc015f052b0057c0164015f04e10057c1464015f06470057c18f4015f068b0057c0174015f03ad020440266001600998037802660a560099802c802660042009980038026600ee0099801780266098e00998328802660a0e0099828c802660c7e0099804c802be0c3a00af816c802be05de00af817c802be071e00af8282802be0a0200af8341802be0dca00af805a802be09fa00af808e802be0d5600af816081aa20133000b004cc01bc0133052b004cc0164013304e1004cc14640133063d004cc1a2c013306290059401de098e00778086801de05be06ba8017c001c005f04c70017c0084005f00e30017c144c005f007d0017c14b4005f000b0017c01bc005f052b0017c0164005f00030017c14dc005f04e10017c018c005f05a30017c00b4005f063d0017c1b7c005f05390017c1bc4005f06750017c152c005f05450017c14fc005f05310017c1adc005f068d0017c16ec005f05b70017c1944005f05070017c1464005f064d0017c192c005f063f0017c0fcc005f03ef0017c137c005f03c90017c0f1c005f03cf0017c12fc005f02b10017c149c005f05290017c1414005f052f0017c1404005f06830017c094c005f06e50017c02d4005f00610017c13f4005f05a70017c1c14005f05ab0017c16bc005f05b30017c16e4005f00110017c073c005f00770017c0264005f014b0017c1aac005f053b0017c0474005f05c30017c1aa4005f002f0057c0b04015f00130057c0434015f06990057c0b7c0a39009980168026600060099829b8026600fa00998296802660c9a009983258026609c2009981f98026609be00998037802660a56009981e78026607920099829380266078e00998294802660a5e00998129802660a620099835b802660d1a009982dd802660b6e00998031802660b4600998282802660d060099805a8026600c2009982d3802660b56009982d9802660b5e009982dc802660022009980e880266001600998003802660ca2009982838026607de00998158802660a02009983728026609fa0099838280266098e009980108026601c6009982898026600b20099832b802660b5a009980c880266013200af8396802be05b600af828d802be080600af8086802be001200af8260802be00f600af8266802be019e00af8231814ca013304e1004cc01f40133052d004cc19340133064b004cc0fbc013304bf004cc0fcc0133002d004cc000c01330537004cc137c0133006f004cc14ac013303cf004cc0f2401330527004cc0f1c01330529004cc14bc01330253004cc14c4013306b7004cc1a34013305bb004cc16dc01330063004cc168c01330505004cc1a0c013300b5004cc0184013305a7004cc16ac013305b3004cc16bc013305b9004cc0044013301cf004cc01dc0133000b004cc001c01330651004cc141c013302b1004cc1404013306e5004cc13f401330705004cc13e4013304f7004cc131c01330021004cc038c01330513004cc01640133063d004cc1b7c01330539004cc1bc401330675004cc152c01330545004cc14fc0133051d004cc19ec01330013004cc1ba40133002f004cc0b1c013305c3004cc04340133053b004cc0b74027d00898328802260c9a00898209802260e0e0089817181b1a0023000d0008c16d4002306570008c16b4002301ab0008c0644038d000d80d380036033a01c88003c038c000f05130003c01f4000f052d0003c01bc000f052b0003c000c000f05370003c002c000f04e10003c00b4000f064d0003c192c000f051f0003c03fc000f00170003c001c001b03f30006c0fbc001b04df0006c0f24001b03cf0006c12fc001b02b10006c149c001b052f0006c01dc001b02530006c0464001b01cf0006c02540221000780108001e01c6000782898001e0016000780378001e0a560007802c8001e09c20007828c8001e0c7a000780448001e077a000781df8001e000e000d8006800460d16001181d68004607560011829480046029e001180a6800460a0600118293800460d06001181cc80046016a06aa8006c038c001b05130006c002c001b006f0006c14ac001b00590006c1384001b039b0006c149c001b01530006c0534001b05030006c14a4001b06830006c0ea4001b00b500a54001e0a320007828b8001e0abe0007835f8001e0b26000782c78001e0b16000782c38001e0cf2000782c18001e0afe000782bd8001e0c7e000783288001e0a0e000780058001e00fa000782968001e0c9a000783258001e09c2000780448001e07e2000781588001e0a02000783728001e0df6000782b88001e0aee000782b78001e0ad6000782b38001e0ac6000782ae8001e097e000780108001e00de000782958001e00b2000781df8001e077a0007827a8001e01c6000782898001e0a3e0007800b8001e00060007829b8001e01fe0007831e8001e0dbe0007829c8001e0a7a000783788001e0cea000782a58001e0a8e00078003800360b7a000d82a080036075a000d81d5800360a52000d80008003601ea000d804c80036035e000d8293800360a06000d81cc800360d06000d805a81aaa000305130000c00b40003063d0000c1b7c000305390000c14f4000305430000c1524000306730000c18ec000306390000c00cc000300310000c0044000300010006c154c001b054d0006c15640aa1) (ReplayFast.packedGroup 3 0x5190010c18fc004306510010c141c004304ff0010c1b94004304fd0010c1a94004302a50010c19340043064b0010c0fbc004304b10010c1414004306830010c02d40043001d0010c04640df10007803e8001e0a5a000780058001e00de000782958001e00b2000782708001e0ca2000782838001e0a320007831e8001e004200078003800be098e002f801780266015e0099804c803fe01ea00ff827e803fe01fe011d83418047609ee011d827c80476016a011d833d804760dd2011d816380476021a011d808c804760d16011d80a58047605ba013e808cc12f402330637008cc18cc023303bf008cc0fac054900ff8005803fe000e00ff8017803fe015e00ff8263803fe004200ff803e803fe0a5a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21805a8008609f20021827b800860ca2002182838008609fe002183728008609fa00218037800860a560021802c800860a320021831f80086098e0021800e800860d4a00218010800be05de002f817d800be05ea067a8010c002c0043007d0010c14b4004300070010c1494004302b10010c12f40043006f0010c14ac004300590010c13840043) (ReplayFast.packedGroup 1 0x8600fa0021829680086000e002182928008609c200218326800860c9600218005800860562002181f780086096200218282800860d06))))
def a8 : List (Nat × Nat) := [(0,0x5a80880354120050026808001c007), (3,0x3540be041), (6,0x17007802000fe071035814009a030), (8,0x9a84cc17007802000fe0710280134092030), (16,0x35415e05f), (59,0x3b81aa0be05782b414c08e), (68,0x4001fa0ee075835417c0b3056829411c02e), (122,0xfa06c82020e1), (124,0x808384182041)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7982c0801e60cee007982c2801e60b12007982c6801e60b2200798298801e60d6e00798346801e60b7600798343801e60b4a00798328801e60c9a00798324801e60c8e00798111801e6044a00798277801e6040a00798105801e60a6a007982cd801e60832007982d0801e608fa007982cc801e60942007982ca801e603d205328039c149400e705230039c14dc00e700030039c00b400e706510039c193400e7063f0039c18f400e7063b0039c147400e7027b0039c039400e703570039c01cc00f30225003cc13bc00f30205003cc14d400f30417023c401be0a6e006f8292801be04aa006f831e801be0dbe006f829c801be0de2006f833a801be0a96006f82e5801be0d26006f82e9801be0a3e006f800b801be0a26006f8291801be0006006f8016801be0ca2006f8326801be0c7e006f831d801be00de00798187801e606120079828d801e60a3a00798072801e606ae00798039801e6044a00798277801e6040a0079829a801e608f200798221811ea00e7022f0039c08dc00e7009b0039c01cc0225006f829b801be0a4a006f812a801be0a3e006f831e801be0dbe006f829c801be0de2006f833a801be0a96006f82e5801be0d26006f8012801be0a56006f82a2801be0a7e006f829d801be002e006f8289801be096e006f8001801be00c6006f82d1801be005a006f8298801be0d6e006f8346801be0b76006f82db801be0a0a006f8297801be0d06006f805a801be00c2006f82d3801be0b56006f82d9801be00de0079818a801e604da00798135801e60736007981ce801e60a4e007982d6801e602a200798309801e60c2a007980e3801e6047e02228037c14c400df06b70037c1a3400df05bb0037c018c00df05a30037c141400df06830037c02d400df00610037c169c00df05ab0037c16bc00df05b90037c16dc00df05b30037c13e400df052f0037c18f400df06df0037c14e400df06f10037c19d400df054b0037c172c00df06930037c009400df052b0037c151400df053f0037c14ec00df00170037c144c00df04b70037c14dc00df00030037c00b400df03030037c0b9400df051b0037c01a400df05ad0037c195c00df039d0037c16d400df026b0037c082400df028b0037c09bc00df02250037c1c6c00df05270037c08fc00df01490006400d6002e00358289800d6096e00358328800d60a0e00358280800d60dca0035827d800d60a4a0035829b800d6000600358016800d60c7a0035836f800d60a720035829e800d60de20035833a800d60a96003582a3800d6010a0035803f800d601aa0035806e800d60a8200358349800d60a3a0035830e800d604ee00358015800d60b8600358295800d6005e00358184800d6060600358282800d60a5e0035828d800d60d0600358129800d609ee0035827c800d6044a00358172800d6046e0035811f800d602260035803c800d6039a003580e3800d6026a0035826f81c6a005f05130017c18f4005f06390017c0a3c005f02930017c0f4c005f03cd0017c1414005f02730017c1cb40d05000782918001e02b60007829b8001e09a6000780018001e005a000783788001e0cea000782a58001e0c7a0007836f8001e0a72000783288001e0a0e000783608001e0a16000782848001e0d060007827f8001e0a02000782818001e0a0a000781c28001e06fe000781c18001e06d2000781c08001e04a60007828f8001e035e000780058001e0446000781188001e005e000780428001e00fe000783498001e0a3a000780368001e000e0035825b8029a005f051f0017c00b4005f00ab0017c0194005f051b0017c02a40043063d0010c1b7c004305390010c1bc4004306750010c152c004305450010c14fc004300170010c144c004305cb0010c14ec004306930010c0094004300910010c0f4c0a55000b83288002e0c96000b82758002e03d6000b8233814ca000f05370003c1944000f05070003c148c000f06c10003c142c000f06830003c140c000f051f0003c06bc000f05090003c13fc000f02530003c1414000f05010003c000c000f002d0003c18f4000f06df0003c14e4000f053d0003c1bc4000f06750003c152c000f05470003c1c84000f02050003c03a4000f02250003c08c4000f02350003c0014000f05410003c1a4c000f006d0003c029c000f002b0003c005c000f052b0003c144c000f03d30003c09dc051d00058042800160152000582eb80382000706510001c141c000705190001c18fc0007000b0001c001c000704ff0001c1494000706e50001c13f4000700030002c0d7c000b036503544000e00060005829b8001600fa0005829680016000e000582928001609c200058326800160c9600058005800160562000581f7800160962000582978001600420005828f80016035e00058071800160a260005800b8001609520005829a8001600de000582958001607e2000581e3800160a52000580d08001609be000580168001609ea00058257800160a66000581e4800160a4e000580c980016038a000580e980016039e00058282800160d060005802c80016097a0005831e800160dbe0005829c800160a7a00058378800160cea000582a5800160a8e0005815180016054a00058002800be0a3a002f8396800be0a36002f8004800be006a002f8007800be0a82002f8349800be0536002f8033800be0a46002f80808029a000b00030002c14dc000b007d0002c14b4000b00070002c1494000b04e10002c1934000b064b0002c002c000b02b10002c0fbc000b04b10002c14bc000b00210002c147c000b01af0002c038c000b05130002c005c000b04a90002c14d4000b006f0002c14ac000b03f10002c0f1c000b05290002c0684000b04df0002c00b4000b04f50002c12bc000b05330002c0f24000b05270002c064c000b01c50002c074c000b01cf0002c18f4000b06df0002c14e4000b06f10002c19d4000b054b0002c1514000b053f0002c004c000b00350002c0014005f053b0017c1a4c005f02970017c0204005f05210017c04140151) (ReplayFast.packedGroup 3 0x21834980086004a00218295800860ba6002182eb800860a8a0021829f800860a760021830e800860a460021801a80086002e0021828980086096e00218292800860a6e00218328800860c9a002183248008607a600218010801f6051a007d8147801f60a36007d8039801f600f2007d811a801f6046e007d803e8026601c2009982688026601d20099829a8026608320099823c802660d8e00998359802660cde0099809681a6a00fb0651003ec141c00fb0501003ec1b9400fb04fb003ec149400fb002d003ec193400fb064b003ec13bc00fb00d9003ec081400fb0113003ec14d400fb00cf003ec106400fb0533003ec11f400fb04070232401e60a6e00798001801e60142007982bc801e60afa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x693003ec009400fb052b003ec175c00fb0545003ec14fc00fb053b003ec005c00fb0513003ec12dc00fb0523003ec14dc00fb0003003ec195c00fb039d003ec16d400fb026b003ec082400fb026f003ec089400fb0527003ec08d400fb023f003ec054400fb00950070400860c7a0021836f800860a7200218378800860cea002182a5800860b96) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5a3003ec141400fb0683003ec02d400fb0061003ec169c00fb05ab003ec16bc00fb05b9003ec14bc00fb063d003ec1b7c00fb0539003ec1bc400fb0675003ec152c00fb) (ReplayFast.packedGroup 0 0x3ec14c400fb06b7003ec1a3400fb05bb003ec018c00fb))))))
def a9 : List (Nat × Nat) := [(1,0x1aa05f), (2,0x9d04b81740ae03d01b807c03c01d80c005e00b), (3,0xd505f82e813e037), (5,0x2000d505c01fc0ee037), (16,0x7f03d81e20d506002e81700b0050027c10006e01f00bc04e00f), (23,0x1aa0cf05802b414008e0460218020008), (26,0x1fc0d506002800dc03e01d80bc05600f), (55,0x1fc0d506002e81620ae05302580dc06101f00a804e00f), (57,0x3f81e20d506002e815808d04502000dc03e01500a404e00c), (60,0x17e07f03c41aa0ad04001b807c03b), (62,0x3f81e00e706a82e814c09604001b80c203e01780a801e006)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97820e8025e09e2047a803ac149400eb0521003ac14dc00eb0003003ac00b400eb0651003ac192c00eb0647003ac01d4012f04eb004bc1ac4012f065b004bc13b4012f0463004bc13d4012f04a1004bc12ac012f0223004bc14d4012f052d004bc08dc012f0067004bc016c012f00c5004bc0444012f051b004bc03b4012f072d028e401d60a4a00758290801d60a6e00758001801d60ca200758325801d600fa0075802f801d600ce00758111801d603d600758005801d60a66007582038119200cf04f70033c146400cf05170033c157c00cf06bf0033c164c00cf058f0033c162c00cf05870033c19e400cf05830033c15fc00cf057b0033c18fc00cf06510033c141c00cf05010033c1b9400cf06fb0033c15c400cf05770033c15bc00cf056b0033c159c00cf05630033c157400cf05250033c148400cf002d0033c18f400cf06df0033c14e400cf053d0033c150c00cf05490033c19cc00cf064d0033c192c00cf063b0033c18e400cf02330033c08dc00cf02410033c043c00cf01130033c12fc00cf06f70033c016c00cf05f10033c144c00cf052d0033c154c00cf03dd0033c156400cf03ed0033c154400cf04ab0033c129400cf054d0033c14cc00cf05350033c17ac00cf05e70033c07ac00cf00ed0033c1b6400cf00c30033c147400cf00750033c1cb40a35005f83288017e0c96005f80628017e0192005f828d8017e0a66005f81fc8119200b70519002dc145c00b7055f002dc1afc00b70593002dc163c00b7058b002dc161c00b70679002dc160c00b7057f002dc15ec00b7063f002dc194400b70507002dc140400b706e5002dc1bec00b70571002dc15dc00b7056f002dc15ac00b70567002dc158c00b7055d002dc149400b7063d002dc1b7c00b70539002dc14f400b70543002dc152400b70673002dc18ec00b70639002dc017c00b7005b0033c153400cf05530033c15640aa100218031800860b4600218298800860d6e00218346800860b76002182db80086035e002180dd80086036a00218281800860d060021805a8008600c2002182d3800860b56002182d7800860b66002182dc800860b5a0021832b816d2000f015b0003c14dc000f04d30003c018c000f05a30003c14c4000f06b70003c1a34000f05bb0003c16dc000f06510003c141c000f00070010c1484004303650010c0ddc004302990010c14040043051f0010c1b94004304fd0010c0c740043031f0010c0c64004300210033c06bc00cf01bb0033c06d400cf05030033c1a0c00cf00b50033c018400cf05a70033c16ac00cf05af0033c16cc00cf05b90033c16b400cf065702da400860a6e002182928008600fa0021828c800860a2e002182af800860d7e002182c9800860b1e002182c5800860b0e0021833c800860b06002182bf800860af60021831f800860ca200218283800860a0200218372800860df6002182b8800860aee002182b7800860ad6002182b3800860ac6002182ae800860a3e0021829180086000600218016800860c7a0021836f800860a720021829e800860de20021833a800860a96002182a380086012a00218118800860472002180108019e0152006780538019e010a0067803f8019e00d2006782a08019e0d260067828e8019e097e0067837b8019e0c3a006780338025e0ba2009782e38025e0a260097828d8025e04fa0097813b8025e0606009781478025e005e0097826f8025e026e052a804ac14dc012b0003004ac018c012b05a3004ac0284012b0579004ac15f4012b0581004ac19dc012b0585004ac1624012b058d004ac1644012b0531004ac1adc012b068d004ac16ec012b0687004ac1694012b05b7004ac1944012b064b004ac1924012b0647004ac088c012b0225004ac0814012b0209004ac082c012b0535004ac166c012b05a1004ac1664012b0595004ac07a4012b01ef004ac14cc012b0467004ac1284012b0505004ac1a0c012b00b5004ac0184012b05a7004ac16ac012b05af004ac16cc012b05b9004ac16b4012b065702da401f60ca2007d8325801f609ea007d8127801f608ce05328010c147c004300170010c144c004306510010c141c004305010010c1b94004304fb0010c1494004305230010c14dc004300030010c00b40043063d0010c1b7c004305390010c1bc4004306750010c152c004305450010c14fc0043064d0010c18fc0043063b0010c008400fb04bf003ec0abc00fb052d003ec095400fb0069003ec02ac00fb05cb003ec00d400fb053b003ec1a4c00fb05d3003ec01bc00fb0123003ec08dc00fb0225003ec01e400fb04ef003ec036400fb0205003ec147400fb0357003ec025c00fb0535003ec139c08f1006f8292801be005a006f8328801be0c9a006f8380801be0222006f8268801be01ca006f8074801be0a3a006f829a801be083206c68034c194400d305070034c140400d306e50034c13ec00d305250034c14dc00d300030034c00b400d300d50034c037400d301110034c08dc044900358298800d60d6e00358346800d60b76003582db800d600c6003582d1800d60a0a00358341800d6016a00358030800d60b4e003582d5800d60b660035829b800d60a4a0035812a800d60a4600358001800d6005a003582e5800d601460035803e800d60b5a00358034800d60c2a0035828d800d6044600358396800d6046e0035828e800d601ca01108010c147c004300170010c144c004304b70010c1494004305230010c14dc004304bd0010c018c004305a30010c00b40043063d0010c1b7c004305390010c1bc4004306750010c152c004305450010c14fc004305310010c1adc0043068d0010c16ec004305b70010c19240043063b0010c00d4004300ab0010c172c0043053b0010c1a4c0043061d0010c0094004306890010c14ac004302a90010c0f840043052d0010c09540043006f0010c0084012b0505004ac1a0c012b00b5004ac0184012b05a7004ac16ac012b05b3004ac01f4012b05ad004ac01a4012b051b004ac0244012b026d004ac0ee404d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x537004bc147c012f0021004bc000c012f002d004bc0494012f0237004bc02ac012f00bf0111401d60a4a0075829b801d6000600758016801d6040200758076801d6044a0075811b8044a00cf06570033c14c400cf06b70033c1a3400cf05bb0033c018c00cf05a30033c194c00cf00610033c169c00cf05ab0033c16bc00cf05b90033c16d400cf04f90033c14dc00cf00030033c18fc00cf06390033c14bc00cf00750033c133400cf03350033c0cdc00cf04ed0033c100400cf072d0033c0b2c00cf00970033c027400cf04f50033c128400cf0067004cc14d40133020101124025e0a5e0097832b8025e0ca6009783288025e0c9a0097832e8025e08c20097822a8025e089e009782738025e076e) (ReplayFast.packedGroup 2 0x99829b802660a3e00998010802660ca200998283802660a02009983728026609f600998292802660a4200998016802660c9a0099831f802660c720099826680266066a0099819b802660e5a0099828e8026601060099803a802660a6a0099804b8026608f60099825180266021e0099802d814b2012f))))
def a10 : List (Nat × Nat) := [(3,0x6a82fc17409f), (16,0x6a81fc0de02f), (26,0x1fc0f006a83001740a604b01b80c203e017809c04000f), (45,0x6a83000c2021), (47,0x7b03c41ce0d505c0104072037), (51,0x6941fc0fa07383541800bc05b01c00dc03e), (52,0xfe06a830010006e01f00ec056020), (55,0x2800f106a830012208704000f8076020), (58,0x1fc0d506002000fa06e03580f807002d), (62,0x1ec0d505c02040fe041), (74,0x17e07f03d81aa0b804001b807c03b), (75,0x14107f035415c08001f00dc06602a), (76,0xd283f81f40d506002f01720b605702000d603e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53b0012c1a4c004b051b0012c09fc004b026d0012c026c004b052b0012c0094014700a90051c0204014705dd0051c1474014701390051c0c0c014704df01464026e0a5a009b83268026e0c96009b81f08026e07a203f08015c147c005704bd0015c00b40057063d0015c1b7c005705390015c14f4005706f10015c19d40057054b0015c151c005706470015c18e4005700ab0015c029c005704b70015c1764005705410015c1a4c0057061d0015c00ac0137068f004dc14ac013703e10154402660a6e00998001802660142009982bc802660afa009982c0802660cee009982c2802660b12009982c6802660b2200998298802660d6e00998346802660b7600998343802660b4a00998328802660c9a00998324802660c8e0099811180266044a009980f98026603d6009982ca802660a66009982cc802660b42009982cd8026604060099829a802660946047a803dc14dc00f7051f003dc008400f70003003dc018c00f705a3003dc16a400f700a1003dc15e400f7057d003dc160400f70677003dc161400f70589003dc163400f70591003dc14c400f706b7003dc1a3400f705bb003dc1a1c00f705a5003dc16dc00f70651003dc193400f70649003dc191c00f70237003dc01ec01330223004cc0894013301f3004cc07ac013301f1004cc165401330533004cc16b401330599004cc16cc013305b1004cc1684013305ab004cc16e40133059b004cc16d401330203004cc195401330535004cc169c0133047b004cc0184013304a1004cc14140d050067829b8019e0a3e006780108019e0a4a006782908019e0006006780508019e0af2006782be8019e0b020067833b8019e0b0a006782c48019e0b1a006782c88019e0a620067835b8019e0d1a006782dd8019e0c92006783238019e0cae00678033802660d0600998281802660a0a009981298026600ea0099804c8026e046e009b81118026e044a009b82758026e03e6009b80f58026e0b2a009b82998026e0b32009b81fb8026e0cfa009b804e8026e09420534804cc149401330253004cc146401330517004cc157c013306bf004cc164c0133058f004cc162c01330587004cc19e401330583004cc15fc0133057b004cc18fc01330651004cc141c01330501004cc1b94013306fb004cc15c401330577004cc15bc0133056b004cc159c01330563004cc157401330003004cc00b40133063d004cc1b7c01330539004cc14f401330543004cc152401330673004cc19340133064b004cc18ec01330639004cc043c01330113004cc12fc013306f7004cc016c013305f1004cc144c0133052d004cc154c013303dd004cc1564013303ed004cc0fc401330551004cc12ac013303e1004cc153401330533004cc14ac013305eb004cc07ac013306b9004cc0904013301f7004cc064c02110075829b801d60a4a00758281801d604a600758282801d60a320075828b801d60abe0075835f801d60b26007582c7801d60b16007582c3801d60cf2007582c1801d60afe007582bd801d60c7e00758328801d60a0e00758280801d60dca0075837d801d60ae2007582bb801d60ade007582b5801d60ace007582b1801d60aba0075827d801d6000600758016801d60c7a0075836f801d60a720075829e801d60a86007582a4801d60ce600758325801d60c760075831c801d6099a00758062801d601920075805d801d6018e0075828d801d60a6600758111801d60a9a00758353801d6046e007582a8801d6094200758255801d60ab20075829a801d60a5a007582a9801d600b6007580778044200cf06570033c194c00cf05370033c147c00cf00210033c194400cf05070033c140400cf06e50033c13ec00cf05250033c148400cf00030033c018c00cf05a30033c00b400cf05310033c1adc00cf068d0033c16ec00cf00610033c169c00cf05ab0033c16bc00cf05b90033c16d400cf0067003ac094c00eb0099003ac01ec00eb0075004dc0314013700b7004dc02ec0137051b004dc088c0137072d004dc08c40137051d004dc020c0155007b829b801ee0a3e007b8010801ee0006007b811b801ee012e007b830d8089200eb0537003ac149400eb0021003ac019c00eb0253003ac194400eb0507003ac1a5400eb0657003ac14c400eb06b7003ac1a3400eb05bb003ac018c00eb05a3003ac194c00eb0061003ac169c00eb05ab003ac16bc00eb05b9003ac16d400eb0519003ac145c00eb055f003ac1afc00eb0593003ac163c00eb058b003ac161c00eb0679003ac160c00eb057f003ac15ec00eb063f003ac140400eb06e5003ac1bec00eb0571003ac15dc00eb056f003ac15ac00eb0567003ac158c00eb055d003ac148400eb0003003ac00b400eb063d003ac1b7c00eb0539003ac14f400eb0543003ac152400eb0673003ac192c00eb063b003ac18e400eb010f003ac044c00eb005b003ac17c400eb052d003ac154c00eb0559003ac154400eb054d003ac17ac00eb05e9003ac179c00eb0075003dc147400f7072d003dc146c00f70065003dc026c00f70201003dc089400f7022d003dc08cc00f7007b0051c030c014704e50051c0654014704eb0051c11940a65009b829b8026e0006009b82988026e0ca2009b83268026e0bca009b829a8026e01e2009b823d8026e03c6009b82518026e03ba009b82998026e03d6009b81118026e048201f8803ac016c00eb052d003ac146400eb0517003ac157c00eb06bf003ac164c00eb058f003ac162c00eb0587003ac19e400eb0583003ac15fc00eb057b003ac18fc00eb0651003ac141c00eb0501003ac1b9400eb06fb003ac15c400eb0577003ac15bc00eb056b003ac159c00eb0563003ac157400eb0525003ac1bdc00eb0513003ac12fc00eb0537003ac094c00eb0657003ac194c00eb0003003ac00b400eb064d003ac131400eb019f003ac01d401370535004dc11ec01370479004dc128c0137041f004dc14cc013703d7004dc1bfc013701eb004dc0f8401370223004dc14ac0137023f004dc0724013701cd004dc05140211) (ReplayFast.packedGroup 3 0xab0046c1474011b052f0046c02340399002b8328800ae0c9a002b827a800ae0492002b823d814d2004b05370012c147c004b00210012c1464004b05170012c157c004b06bf0012c164c004b058f0012c162c004b05870012c19e4004b05830012c15fc004b057b0012c18fc004b06510012c141c004b05010012c1b94004b06fb0012c15c4004b05770012c15bc004b056b0012c159c004b05630012c1574004b04fb0012c1494004b05210012c000c004b002d0012c18f4004b06df0012c14e4004b06f10012c19d4004b054b0012c1514004b053f0012c01ec004b010f0012c12fc004b06f70012c016c004b05130012c14b4004b00990012c08c4004b02390012c00ac004b006d0012c0194004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29d0012c1484004b051f0012c1404004b05250012c1b94004b04fb0012c13f4004b03410012c0ce4004b00210012c019c004b002b0012c009400eb04cd003ac031400eb00c9003ac02dc00eb00bb003ac01d4011b051b0046c14cc011b02230046c1ab4011b06830046c1194011b02310046c08fc011b04f70046c1cb4011b04e50046c1004011b) (ReplayFast.packedGroup 1 0xf04d30003c000c000f002d0003c1944000f05070003c192c000f06470003c056c000f05370003c001c004b04cf0012c0dbc004b03710012c0d7c004b))))
def a11 : List (Nat × Nat) := [(3,0x35417e09f), (21,0x1f40d505e02040fe041), (51,0x3f81f40e706a83001780b6057027c07c03a), (61,0x5041fc0fa07303541780ae04000f806e033), (76,0x2fc0fe07d03841aa0bc04001b807c037), (77,0x1aa0cf050027c122060)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb782c6802de0b2200b78298802de0d6e00b78346802de0b7600b78343802de0b4a00b78324802de0c8e00b780f9802de03e200b782ca802de0b5a00b782cc802de0cae00b782d0802de0b6a00b782cd802de034e00b7810380892015f04d30057c1944015f05070057c1404015f06e50057c13f4015f03390057c1494015f03410057c01d4015f03730057c14dc015f002b0057c18ec015f00070057c1454015f06390057c18f4015f06df0057c14e4015f053d0057c150c015f05490057c19cc015f05190057c145c015f055f0057c1afc015f05930057c163c015f058b0057c161c015f06790057c160c015f057f0057c15ec015f063f0057c1bec015f05710057c15dc015f056f0057c15ac015f05670057c158c015f055d0057c1a5c015f002d0057c0444015f02370057c085c015f011f0057c13ec015f03170057c1484015f00030057c0284015f05790057c15f4015f05810057c19dc015f05850057c1624015f058d0057c1644015f05310057c1adc015f068d0057c16ec015f06870057c1694015f06490057c191c015f05e50057c13c4015f00af005bc00fc016f01f3005bc0304016f01f1005bc1654016f0051005bc1664016f05a1005bc166c016f0203005bc17fc016f0225005bc0844016f0213005bc185c016f060f005bc1814016f01e700ef400fe015e003f8299800fe046e003f8093800fe023e003f8328800fe0a0e003f8280800fe0dca003f827e800fe0672003f8292800fe0682003f803a800fe06e6003f829b800fe0056003f8263800fe09f6003f818b800fe0a42003f819e800fe0c76003f8003800fe0a2a003f831c800fe0c7a003f836f800fe0a72003f829e800fe0a86003f82a4800fe0ce6003f828c800fe0a2e003f82af800fe0d7e003f82c9800fe0b1e003f82c5800fe0b0e003f833c800fe0b06003f82bf800fe0af6003f831f800fe0df6003f82b8800fe0aee003f82b7800fe0ad6003f82b3800fe0ac6003f82ae800fe0d2e003f8269800fe0006003f8050800fe0af2003f82be800fe0b02003f833b800fe0b0a003f82c4800fe0b1a003f82c8800fe0de2003f833a800fe0a96003f8298800fe0d6e003f8346800fe0b76003f8343800fe0b4a003f8325800fe0c92003f8323800fe0446003f8113800fe09d2003f8101800fe0b36003f82d0800fe0b32003f82ca800fe007e00b78026802de00a200b7825b802de002a00b782eb802de0a2600b78349802de0b9600b78061802de099a00b78062802de0a3600b7817e802de05e200b7815f802de0d5a00b78232802de059200b78200802de09f200b7828281a0a015f02370057c049c015f011f0057c1944015f05070057c1404015f06e50057c13f4015f03390057c1494015f03410057c01d4015f03730057c14dc015f002b0057c13ec015f03170057c1484015f063b0057c001c015f05150057c18e4015f063d0057c1b7c015f05390057c14f4015f05430057c1524015f06730057c1464015f05170057c157c015f06bf0057c164c015f058f0057c162c015f05870057c19e4015f05830057c15fc015f057b0057c18fc015f06fb0057c15c4015f05770057c15bc015f056b0057c159c015f05630057c1574015f06970057c134c015f00030057c0284015f05790057c15f4015f05810057c19dc015f05850057c1624015f058d0057c1644015f06f10057c19d4015f054b0057c14c4015f06b70057c1a34015f05bb0057c1a1c015f05a50057c1924015f06470057c07ac015f00c90057c089c015f02030057c166c015f05a10057c1664015f05950057c00fc015f004d0057c0144015f00c30057c172c015f05d70349402ae09da00ab829b802ae0a4200ab8328802ae0c9600ab8323802ae001600ab8233802ae08c600ab832d81ab2014704ed0051c1484014706510051c192c014706470051c1334014700bb0051c119c014704630051c196c0d5900758328801d60a0e00758280801d60dca0075827e801d609f60075818b801d60a420075819c801d606820075831d801d6000e0075828a801d60c7200758292801d60c7a0075836f801d60a720075829e801d60a86007582a4801d60ce60075828c801d60a2e007582af801d60d7e007582c9801d60b1e007582c5801d60b0e0075833c801d60b06007582bf801d60af60075831f801d60df6007582b8801d60aee007582b7801d60ad6007582b3801d60ac6007582ae801d60d2e00758269801d6005a00758325801d60d860075803a8028e004e00a3827a8028e011a00a3812f8028e04b600a380798028e0a5e00a382998028e022a00a382668028e018a00a383538146a011b06510046c1934011b047b029a401d6000e0075828a801d60a3e00758011801d60c760075831c801d60a4a0075831e801d60dbe0075829c801d60a7a007582a1801d60a9200758339801d60a320075828b801d60abe0075835f801d60b26007582c7801d60b16007582c3801d60cf2007582c1801d60afe007582bd801d60c7e00758328801d60a0e00758280801d60dca0075837d801d60ae2007582bb801d60ade007582b5801d60ace007582b1801d60aba0075834b801d609f600758269801d6000600758016801d60de20075833a801d60a960075808f801d6024a00758026801d6009e0075801d801d6017a00758349801d60bb600ac8013c1464004f05170013c157c004f06bf0013c164c004f058f0013c162c004f05870013c19e4004f05830013c15fc004f057b0013c18fc004f06510013c141c004f05010013c1b94004f06fb0013c15c4004f05770013c15bc004f056b0013c159c004f05630013c1574004f05250013c00b4004f063d0013c1b7c004f05390013c14f4004f05430013c1524004f06730013c18ec004f06390013c043c004f01110013c0324004f00c70013c14cc004f054d0013c0094004f05510013c03bc004f055902a94008e0de20023833a8008e0a960023831e8008e0dbe0023829c8008e004e0023801181a4a004b06510012c1934004b05350012c123408f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5170057c157c015f06bf0057c164c015f058f0057c162c015f05870057c19e4015f05830057c15fc015f057b0057c18fc015f06fb0057c15c4015f05770057c15bc015f056b0057c159c015f05630057c1574015f06970057c134c015f00030057c018c015f05a30057c00b4015f05310057c1adc015f068d0057c16ec015f05b70057c1934015f01110057c08dc015f00af005dc14d40177008d005dc11e401770421005dc14140177052f005dc1a0c017700b5005dc0184017705a7005dc16ac017705af005dc16cc017705b9005dc02dc01770223005dc06ac017701a7005dc16b40177065702da402de0a6e00b78001802de014200b782bc802de0afa00b782c0802de0cee00b782c2802de0b12) (ReplayFast.packedGroup 2 0x57c1944015f05070057c1404015f06e50057c13f4015f03390057c1494015f03410057c01d4015f03730057c14dc015f002b0057c13ec015f03170057c1484015f063b0057c001c015f05150057c18e4015f063d0057c1b7c015f05390057c14f4015f05430057c1524015f06730057c1464015f))))
def a12 : List (Nat × Nat) := [(17,0x6a80bc03e00f), (18,0x1fe0fa07c835417807c), (19,0x2800ff07d03541800bc04000f806e020), (31,0x5041aa0c005f82ec0fa076), (58,0xd506002fc1760ae), (70,0x10007d035417807c), (81,0x4001fc0f906a82d8072033), (85,0x2000fe07c83541700b6), (87,0xd506002fc17603c), (91,0x4d42660bf03f81aa08003b81c407c037)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70014c1454005306390014c18f4005306df0014c14e40053053d0014c150c005305490014c19cc005305170014c157c005306bf0014c164c0053058f0014c162c005305870014c19e4005305830014c15fc0053057b0014c1bec005305710014c15dc0053056f0014c15ac005305670014c158c0053055d0014c1a5c005304fb0014c134c005300030014c00b4005306f10014c19d40053054b0014c15140053053f0014c00a4007f0095001fc08ac007f0237001fc0104007f0111001fc0054007f00d7001fc144c007f0051001fc01bc007f05c9029d400a60ca200298283800a60a0200298372800a609fa0029827d800a6000e00298361800a6098e0029828c800a60c7e00298015800a60d520029818c800a60a4a0029818f800a60a6e0029803e800a6063a00298291800a60c760029828a800a60c720029831e800a60dbe0029829c800a60a7a002982a1800a60a9200298339800a60a2e002982af800a60d7e002982c9800a60b1e002982c5800a60b0e0029833c800a60b06002982bf800a60af60029837d800a60ae2002982bb800a60ade002982b5800a60ace002982b1800a60aba0029834b800a609a600298001800a60142002982bc800a60afa002982c0800a60cee002982c2800a60b12002982c6800a60b2200298016800a60de20029833a800a60a96002982a3800a60a620029835b800a60d1a002982dd800a60d0e002982d2800a60c9600298324800a60c8e00298274800a6043e0029801f800a602220029808f800a6025200298020800a6096e0029800a800a60a2600298180800a605e200298261800a601c2002982eb800a6008e002982a0800a60d26002982cd800a60c6e00298014801d60b4200758295801d60b32007581e9801d60b2a007581df801d603d2007581f2801d60a66007582558119a0083002b0020c148c0083063b0020c001c008305150020c18e4008305250020c18f4008306df0020c14e40083053d0020c150c008305490020c19cc008305190020c145c0083055f0020c1afc008305930020c163c0083058b0020c161c008306790020c160c0083057f0020c15ec0083063f0020c1944008305070020c1404008306e50020c1bec008305710020c15dc0083056f0020c15ac008305670020c158c0083055d0020c1a5c008304d30020c000c008300a10020c15e40083057d0020c1604008306770020c1614008305890020c1634008305910020c14c4008306b70020c1a34008305bb0020c1a1c008305a50020c1924008306470020c01340083004f0020c17ec008300470020c16540083059b0020c16840b31003f8263800fe0a46003f831d800fe0c72003f8292800fe0c7a003f836f800fe0a72003f829e800fe0a86003f82a4800fe0ce6003f828c800fe0a2e003f82af800fe0d7e003f82c9800fe0b1e003f82c5800fe0b0e003f833c800fe0b06003f82bf800fe0af6003f831f800fe0ca2003f8283800fe0a02003f8372800fe0df6003f82b8800fe0aee003f82b7800fe0ad6003f82b3800fe0ac6003f82ae800fe0d2e003f8016800fe0de2003f833a800fe0a96003f82a3800fe0c9a003f8324800fe09a2003f8072800fe01d2003f828e800fe0a6a003f817c800fe0832003f823c800fe0d8e003f8359800fe0ce2003f8381800fe05e2003f8174800fe0c5605408015c18ec005700070015c1454005706390015c14940057063d0015c1b7c005705390015c14f4005705430015c1524005706730015c1464005705170015c157c005706bf0015c164c0057058f0015c162c005705870015c19e4005705830015c15fc0057057b0015c18fc005706510015c141c005705010015c1b94005706fb0015c15c4005705770015c15bc0057056b0015c159c005705630015c1574005706970015c13f4005704fb0015c134c005700030015c00b4005706f10015c19d40057054b0015c151c005705310015c1794005704cf0015c0c5c0057033d0015c0d04005703390015c1484005700750015c131c005703730015c14dc0057002b001fc02bc007f00a3001fc043c007f011b001fc047c007f0237001fc00fc008304eb0020c07cc008301eb0020c0304008300bf0020c14cc0083004d0020c0144008304b70020c0054008305d70020c17bc008305130020c1504008306930020c154c008306d10020c1874008305c30020c1564008302250020c1544008304e90020c153400830041005ec02ec017b0301005ec0bc4017b00bd0061c0b14018707090061c10040187015d0061c0274018704ab0296402f60a6600bd8328802f60c9600bd831f802f60c7200bd81fb802f60da600bd819b8119201770063005dc168c01770531005dc1adc0177068d005dc16ec017705b7005dc14140177052f005dc1a0c017700b5005dc0184017705a7005dc16ac017705af005dc16cc017705b9005b4028e0a4200a3828c8028e0a2e00a382af8028e0d7e00a382c98028e0b1e00a382c58028e0b0e00a3833c8028e0b0600a382bf8028e0af600a3831f8028e0ca200a382838028e0a0200a383728028e0df600a382b88028e0aee00a382b78028e0ad600a382b38028e0ac600a382ae8028e09f600a382928028e0c7a00a3836f8028e0a7200a3829e8028e0a8600a382a48028e0ce600a3831d8028e0c7200a380628028e019200a380638028e0a3600a382998028e0a9a00a38051802ee0aa200bb82ac802ee0aa600bb8077802ee01d600bb829a802ee0a3a00bb8250802ee0e5a00bb828281a0a007f0651001fc141c007f0501001fc1b94007f04fd001fc0ce4007f0525001fc0d04007f0075001fc0dcc007f0537001fc00ac007f04d3001fc000c007f0063001fc168c007f0531001fc1adc007f068d001fc16ec007f05b7001fc1934007f0237001fc00fc01770223005dc089c01770535005dc023401770619005dc11e401770421005dc14140177052f005dc1a0c017701ab005dc02d401770061005dc169c017705ab005dc16bc017705b3005dc16e4017705ad005dc195c0b69) (ReplayFast.packedGroup 3 0x56f001fc15ac007f0567001fc158c007f055d001fc1a5c007f04d3001fc000c007f002d001fc1bc4007f0675001fc152c007f064d001fc0054007f0513001fc00fc0083011f0020c08dc008302270020c13bc008300d90020c0814008300df0020c14d4008300510020c1724008306930020c1c0c0083008d0020c11f4008302eb01ab400fe0602003f8292800fe005a003f828c800fe0c7a003f8088800fe00de003f8268800fe01ca003f8074800fe0d16003f828e800fe0a6a003f816c800fe04ee003f820c80ba2005306510014c141c005305010014c1b94005304fd0014c14640053063f0014c00ac005306a90014c0c64005305250014c0c7c005305370014c01f4005305230014c18ec0053))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x525001fc0c7c007f0537001fc01f4007f04fb001fc001c007f06c3001fc148c007f063b001fc1454007f0639001fc18f4007f06df001fc14e4007f053d001fc150c007f0549001fc19cc007f0517001fc157c007f06bf001fc164c007f058f001fc162c007f0587001fc19e4007f0583001fc15fc007f057b001fc1bec007f0571001fc15dc007f) (ReplayFast.packedGroup 1 0x1fc00a4007f0651001fc141c007f0501001fc1b94007f04fd001fc1464007f063f001fc00ac007f06a9001fc0c64007f))))
def a13 : List (Nat × Nat) := [(20,0x1fc0f106a830017e077), (21,0x6a830017e0bb), (31,0x1fc0f106a830017e00f), (81,0x1fc0d506002d807a039), (93,0xbf03f81e00d504001dc07c037)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x521002bc00b400af0041002bc134c00af0047002bc010c00af0117002bc08dc00af011f002bc00a400af037f002bc0df400af0385002bc001c00af0515002bc000c00af06f1002bc19d400af054b002bc18f400af06df002bc14e400af0057003ac0dac00eb051f003ac008c00eb004f003ac013400eb0045003ac00ec0d25005780018015e0a6e005780058015e044e005782778015e040a008c8028c00b400a300410028c134c00a300470028c010c00a301170028c08dc00a300290028c1b5c00a306830028c140c00a3037f0028c0d9c00a303630028c0d6c00a305370028c147c00a305230028c06bc0129004380148010e070a004381bf8010e00aa004380238010e0dae004383418010e0a06004380038010e0a2a004382698010e00060043835f8010e0b26004382c78010e0b16004382c38010e0cf2004382c18010e0afe004382bd8010e0c7a0043836f8010e0a720043829e8010e0a86004382a48010e0ce60043828c8010e0a2e004382af8010e0c7e0043831d8010e0c72004380288010e0a46004380648010e01a2004380658010e0a42004382a68010e0ae2004381b38010e06c6004382a88010e0aee0043829b8010e0a3e004382b78010e035e004380118010e0ad60043804a8010e0ace004381158010e0ac6004380278010e0aba004380218015e0ab20552802ac194400ab064b002ac119c0a65005180148014606fe005181c28014606c2005181ad801460a420051805580146019205328023c00a4008f06d70023c1a0c008f05050023c001c008f05150023c0154008f00570023c144c008f071902964010600520041836b801060d06004182818010606fe004181c280106000e0041828a8010609a60041800180106005a00418378801060cea004182a5801060c7a0041836f801060a7200418085801060056004182918010606c2004181ae8010606b60041829b801060a3e0041829080106035e00418011801060016004181118010604560041811880106009e004180268010601520041801d801060bb606928015c1b5c005706830015c1414005700e50015c03a400570721028e400a6000e0029828a800a609a600298016800a60d7e002982c9800a60b1e002982c5800a60b0e0029833c800a60b06002982bf800a60af60029831e800a60dbe0029829c800a60a7a002982a1800a60a9200298339800a60a320029828b800a60abe00298328800a60a0e00298325800a60c7e0029831d800a60c7200298280800a60a4a00298372800a609fa0029837d800a60ae2002982bb800a60ade002982b5800a60ace002982b1800a60aba0029834b800a6005600298291800a60d520029818f800a6063200298014801060082004780238014609a2005180728014601d200518073801460a3a0051829a801460aa6005182ac801460aa2005182a68014600a200758087801d601a200758299801d6091a04668028c194400a3064d0028c192c00a304f50028c1b1c00a304190028c14bc00a302650028c119c0a65004782928011e005a004783288011e0c96004780888011e022a0047827a8011e01a600478233814ca008300070020c1454008305190020c18fc008306510020c141c008305010020c1b94008304fd0020c00ac008306a90020c00a4008303790020c147c008300230020c148c0083063b0020c18e4008305250020c18f4008306df0020c14e40083053d0020c150c008305490020c19cc008305170020c157c008306bf0020c164c0083058f0020c162c008305870020c19e4008305830020c15fc0083057b0020c1bec008305710020c15dc0083056f0020c15ac008305670020c158c0083055d0020c1a5c008304fb0020c134c008300030020c00b4008306f10020c19d40083054b0020c047c008301250020c013c0083004d0020c036c008300450020c02b4008305cd0349400a60ca200298283800a60a0200298372800a609fa0029828c800a60c7e00298015800a60d520029818c800a6063e00298291800a60c7600298003800a60a2a0029831c800a60a4a0029831e800a60dbe0029829c800a60a7a002982a1800a60a9200298339800a60a2e002982af800a60d7e002982c9800a60b1e002982c5800a60b0e0029833c800a60b06002982bf800a60af60029837d800a60ae2002982bb800a60ade002982b5800a60ace002982b1800a60aba0029834b800a609a600298031800a60b4600298298800a60d6e00298346800a60b76002982db800a60a6e0029803e800a6005200418282801060a5e0041834180106016a00418030801060b4e004182d5801060b5e004182d9801060b720041801f80106046e0041804a801060356004180d3801060b5a0041832b816d2007f0519001fc145c007f055f001fc1afc007f0593001fc163c007f058b001fc161c007f0679001fc160c007f057f001fc15ec007f063f001fc1944007f0507001fc1404007f06e5001fc1bec007f0571001fc15dc007f056f001fc15ac007f0567001fc158c007f055d001fc1494007f002d001fc18f4007f06df001fc14e4007f053d001fc150c007f0549001fc19cc007f063b001fc18e4007f010f001fc0444007f00e5001fc039c007f051d001fc154c007f072d001fc1564007f051b001fc1544007f00cd02a6400a60ca200298283800a60a0200298372800a609fa0029828c800a60c7e00298015800a60d520029818c800a60a4a0029818f800a60a6e0029803e800a60a460029831d800a6000e0029828a800a60c720029831e800a60dbe0029829c800a60a7a002982a1800a60a9200298339800a60a2e002982af800a60d7e002982c9800a60b1e002982c5800a60b0e0029833c800a60b06002982bf800a60af60029837d800a60ae2002982bb800a60ade002982b5800a60ace002982b1800a60aba0029834b800a609f600298269800a6000600298016800a60052003f801f801060082004780888011e01ae0047806c8011e009e004781158089a0083011f0020c08dc0083004f0020c037c044d) (ReplayFast.packedGroup 3 0x37f001dc0e1400770007001dc1454007704d3001dc00b400770651001dc192c007704cb001dc014400770361001dc0dac00770523001dc147c00770023001dc00ec00af011f002bc045c00af00c5002bc032400af051b002bc14cc00af04010231400ee000e003b828a800ee09a6003b8001800ee0de2003b833a800ee0a96003b831e800ee0dbe003b829c800ee009e003b8026800ee008a003b801d81a4a00a304eb0028c191c00a300ab03584010e008e004380208010e0052004381bf8010e070a004382698010e0006004380168010e00860051808b80146046e005180288015e0a420057802b801d60a46007581b0801d606ba0075829b801d60a3e00758005801d600420222802bc014400af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b831e800ee0dbe003b829c800ee008e003b8021800ee09d6003b801d801060a42004181b38010606c6004181ad801060a6e0041828f801060a4600418011801060042004181118010604560041811880106009e0041802680106014e00418022801060b9a0692801dc010c00770047001dc010400770029001dc1b5c00770683001dc14140077) (ReplayFast.packedGroup 1 0xee0052003b8003800ee0a2a003b8269800ee0006003b8016800ee0de2003b833a800ee0a96))))
def a14 : List (Nat × Nat) := [(20,0x3541800bf), (21,0xd5060810407a03b), (29,0x6a82fc100041), (31,0xd285001aa0c004000f8076020), (40,0x2000fe07b83541700b6), (42,0x10007b0354170078)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa70023c0e4c008f020d0023c02c4008f02310023c12fc008f02b10023c0884008f05150023c030400990043829b8010e0042004382638010e09ea004380018010e005a004380fa8010e04860043829a8010e0e42004381a78010e0a3a004380468010e09de004382378010e0442004382da8010e046200438041802a2008306d70020c13e4008304f70020c14dc008304f50020c001c008300510020c0154008302430020c14d4008307210020c0d3c0083067b0020c0c3407290029838c800a60a2600298328800a60a0e00298286800a60dca0029829b800a60d0a00298291800a6008200298080800a2008306510020c141c0083050d0020c1b94008304fd0020c1a0c008306d70020c02d4008304f90020c13dc008304f50020c001c0083002d0020c14640083064b0020c147c008302ff0020c1b9c008306f50020c19ec008307210020c090c008305330020c0cbc008304670020c0e54008303210020c0b8405e500298328800a60a0e00298286800a60dca00298342800a60a460029838c800a60a2600298031800a60b4600298341800a6016a00298030800a60b4e002982d5800a60a6e00298010800a6002e0029801d800a6016200298118800a2007704c7001dc14c4007706b7001dc1a34007705bb001dc16bc007705b9001dc16dc007705b3001dc00b4007706f1001dc19d40077054b001dc18f4007706df001dc14e4007700a9001dc029c00770085001dc021c00770693001dc16d400770071001dc195c0b590029829b800a6004200298341800a609f20029827b800a609ea00298001800a60ca200298325800a60052003b833d800ee0e42003b8121800ee041a003b8299800ee0442003b8197800ee09d604668014c1c64005305130014c005c005305370014c0084005306510014c141c0053050d0014c1b94005306850014c148c005304fb0014c1a0c005306d70014c13d4005300070014c000c0053064b0014c0cb4005306a70014c0c34005303910014c14cc005304bf0014c0ac4005301f50014c1454005302210014c037c009d000780018001e005a0007835f8001e0b26000782c78001e0b16000782c38001e0cf2000782c18001e0afe000782bd8001e0c7a0007836f8001e0a720007829e8001e0a86000782a48001e0ce60007828c8001e0a2e000782af8001e0ca2000782838001e0c7e0007831d8001e0c72000782698001e000e0029828a800a60052003b801d8010609ea004180218010609fe0041807b801060dca0041829b8010609f60041827e801060df6004182b8801060aee004182b7801060ad6004182b3801060ac6004182ae801060d4a0041828f80106004600418010801060082004782908011e0d0a004781948011e063e004782918011e00aa004781258011e049a004780fa8011e0486004782978011e0a5a004783908011e0e320047828e8011e0a260047803f8011e0d7a004780548011e0162004781188011e009e0047806f80882008300430020c03dc008305370020c14640083063f0020c00a4008306510020c141c008304ff0020c1b94008304fd0020c1a940083051f0020c0084008300070020c1454008300230020c145c0083055f0020c1afc008305930020c163c0083058b0020c161c008306790020c160c0083057f0020c15ec008306fb0020c15c4008305770020c15bc0083056b0020c159c008305630020c1574008304fb0020c00ec008304f50020c134c008300030020c18f4008306df0020c14e40083053d0020c150c008305490020c19cc0083063b0020c18e4008304cb0020c1aa4008303410020c0d2c0083008d0020c0104008f02470023c0914008f020d0023c02c4008f02310023c14b4008f052f0023c0884008f07190023c0304008f05130023c1af400990043801d8010e09ea004380148010e0ca2004383268010e0c96004381bf8010e0dae004381c18010e0d06004382818010e0a0a004381348010e04ca004382968010e0a66004382318010e088e03ec8020c001c008305150020c008c008304c70020c00ec008300290020c134c0083002d0020c1bc4008306750020c152c0083063d0020c1b7c008305390020c0084008300a90020c029c0083006d0020c0194008306930020c146c008300810020c14740083072d0020c1a0c008305030020c1414008302450390400ee0052003b8003800ee0a2a003b8269800ee0006003b8016800ee0ca2003b8283800ee0a32003b831f800ee00760041827f8010601ee00418372801060a6e0041827d8010609fa00418352801060a3e00418011801060042004180208010e0a42004380218011e0162004781158011e014e0047805f8088a008704d30021c00ec008700f70021c1944008705070021c13fc008706e50021c13ec008705190021c18fc008700290021c13f4008706a50021c001c008705150021c147c008700230021c0104008705210021c1aa40087034b0021c0cfc008703410021c010c008f05170023c157c008f06bf0023c164c008f058f0023c162c008f05870023c19e4008f05830023c15fc008f057b0023c1bec008f05710023c15dc008f056f0023c15ac008f05670023c158c008f055d0023c14dc008f00210023c000c008f002d0023c1bc4008f06750023c152c008f063d0023c1b7c008f05390023c0134008f004b0023c1cac008f052d0023c0264008f02310023c02a4008f00a70023c176c008f006d03494010e0a6e0043828f8010e0042004380018010e005a0043828c8010e0c7e004383648010e0182004381188088a0083003b0020c03dc008305370020c14640083063f0020c00a4008306510020c141c008304ff0020c1b94008304fd0020c1a940083051f0020c0084008300070020c1454008300230020c13ec008304d30020c000c0083002d0020c1bc4008306750020c152c0083063d0020c1b7c008305390020c1a14008303290020c0c7c008305230020c02540083022b0020c08c4008300a90020c029c008300850020c036c008306930020c17340095) (ReplayFast.packedGroup 3 0x47831c8011e0a3e0047817f8011e0dce0047837a8011e0cf6004781998011e05ae004783838011e09da004781798011e0982004783118011e058a004781fb8011e0cc6009c8021c1a0c008700290021c14640087063f0021c1944008705070021c1434008706e50021c13f4008706a90021c0104008705210021c1c64008705130021c14c4008706b70021c1a34008705bb0021c018c008705a30021c02d4008700610021c169c008705ab0021c16bc008705b90021c13ec008706d70021c13e4008704f70021c14dc008704f50021c001c008700030021c00b4008704c70021c0084008700170021c010c008f05330023c0cc4008f051b0023c19ec008f00650023c0d34008f07210023c0c1c008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5070014c1434005306e50014c13f4005306830014c14dc005304f50014c14640053063f0014c1c64005305130014c00a4008305210020c1aa4008300410021c011c0087010500214011e099a0047828c8011e0c7e004783288011e0a0e004782868011e0dca0047827e8011e0d52004783418011e016a0047827c8011e09ee004780038011e005a) (ReplayFast.packedGroup 0 0x14c19440053))))
def a15 : List (Nat × Nat) := [(3,0x1aa0bf), (20,0x7c01fc0f10708354182081), (29,0x38c84b81aa06e01f00ec05e00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41829a80106081e004183558010607ee004182998010604b20041812d801060a5a0041838c8149200330503000cc1a0c003300b5000cc13e4003304f7000cc144c00330519000cc0f4c00330725000cc00640083067b0020c0c24008307330020c1c8c008304510020c0a44008304db0020c103c008307270355400660a26001983928006607a60019826e800660a060019834180066016a0019827c8006609ee0019828c800660c8e0019831e800660c7600198187800660572001983848006608a2001982278006609ae001981fc8006605aa0019835580066052200198206800660cd20019825a8006604f6001981e0800660c3a0019826a8190a001304f50004c000c001300630004c168c001305310004c1adc0013068d0004c16ec001305b70004c14640013064d0004c192c001306490004c191c001305370004c002400330525000cc09540033024f000cc092400330253000cc14b400330533000cc14d400330503000cc14bc00330683000cc13dc003304f9000cc02d400330061000cc169c003305ab000cc16bc003305b3000cc16e4003300190020c144c008303dd0020c0fcc008303ed0020c0aac008303e30020c1c740083001f0020c19ec008304010020c0c3c089d001f81848007e08320450800cc146400330517000cc157c003306bf000cc164c0033058f000cc162c00330587000cc19e400330583000cc15fc0033057b000cc18fc00330651000cc141c00330501000cc1b94003306fb000cc15c400330577000cc15bc0033056b000cc159c00330563000cc15740033052d000cc14940033064d000cc192c0033063b000cc18e4003304b9000cc1bdc00330019000fc0fcc003f03ed000fc0aac056d0019825c800660de20019833a800660a960019831e800660dbe0019829c8006609be001981ed80066079e001981ea800660a4e00198295800660a52001980078006600660019800f80066003206928019c14ac006700030019c14c4006705170019c1794006700010019c04f40dc5000f80d98003e0372000f82da8003e0cae05ac8004c14dc001304f50004c001c001300030004c1afc001305930004c163c0013058b0004c161c001306790004c160c0013057f0004c15ec001305190004c145c0013055f0004c1944001305070004c19340013063f0004c0024001f05050007c14bc001f050d0007c1a0c001f02530007c0704001f02510007c0914001f024b0007c1b94001f04f70007c13e4001f069f0007c14b4001f05350007c14cc001f04fb0007c13f4001f05710007c15dc001f056f0007c15ac001f05670007c158c001f055d0007c004c001f032f0007c0cc4001f05210007c1aa4001f067b0007c0d3c001f008d0007c1b1c001f04ef0007c106c001f02e50007c14a4001f03930007c12fc001f02b10007c0acc001f05150007c144c001f00150007c041c001f014f0007c0004001f00530007c08a4001f004d0007c030404410001828980006005a00018378800060cea000182a5800060c7a0001836f800060a72000180008003e0066000f800781a4a002705330009c1414002706830009c13e4002704f70009c1944002705070009c1434002706e50009c14dc002700070009c192c002700ab0009c118c002700550009c1a140027065b0009c13ac002705230009c00c4002705130009c004c008301030020c0404008305150020c147c008302b10020c0e44008302f50020c0b3c0cf500318003800c60566003181c8800c6060a00318185819ea002705050009c1a0c002700b50009c1464002706ab0009c1394002705170009c157c002706bf0009c164c0027058f0009c162c002705870009c19e4002705830009c15fc0027057b0009c18fc0027069f0009c15c4002705770009c15bc0027056b0009c159c002705630009c1574002700630009c168c002700610009c169c002705ab0009c1944002705070009c1434002706e50009c13f4002705350009c13e4002704f70009c14bc002705370009c001c002700030009c00b40027064d0009c00a4002700130018c0884006304ef0018c02340063047d0018c0d44006304e70018c1044006306650018c19ec006305290018c0b3c006306f50018c053c0063003b0018c074c039500298003800a6002a0029800b800a60a2a0029828f800a60562002981c8800a605f60029817a819ea002702310009c14c4002706b70009c1a34002705bb0009c16dc002705b30009c16b4002700070009c00ec0027051f0009c004c005305150014c0ac4005303910014c0bec005302f5033d4004e047a001381158004e0006001383788004e0cea001382a58004e0c7a0013836f8004e0a720013829e8004e0a86001382a48004e0ce60013831d8004e0c720013825e8004e0d7a001380278004e009a001380228004e0d26001382e68004e0b9e018c8004c14dc001304f50004c000c0013002d0004c1944001305070004c19340013064b0004c00a4001305030004c094c001301c10004c0944001301c30004c09140013024b0004c13fc0013052d0004c14d4001305330004c1b94001307190004c13f4001305130004c004c001306850004c0cbc001305230004c118c001300550004c1a9c001304470004c1104001303ff0004c13ac0013051b0004c0fb40013047d0004c149c001304bf0004c0ac4001304ef0004c0024006305150018c0054006301030018c00c40083022901104004e0a5a0013838c8004e0a26001383908004e0a3a0013829a8004e0a6e001380018004e005a0013828c8004e0ca2001383268004e0c960013831f8004e0a42001383548004e069e001380468004e0d8e001382778004e0882001382228004e082e0013804e8004e07da001382948004e09d60013825f8004e056200138009801060a2a0041800a80106020e0041801980106045202208014c14dc005304f50014c19440053064b0014c1a0c005304f70014c13e4005300290020c14b40083024d0020c091c008305330020c1c840083067b0020c0cc40d4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x418283801060a1a004183728010609fa004182798010609ea0041800380106000600418324801060c8e0041831f801060612004180208012e07ba004b82968012e0086004b822a8012e008a004b82998012e0036004b81fb8012e07ce004b83558012e008e004b81308012e0a4a004b81568012e0722004b81c98012e065e004b81a681aa2008f00090023c13d4008f06510023c1934008f05350023c11ac08f90045812c8011604ce0045839081492008700090021c13d4008705190021c10640087040f0021c10fc008705350021c1aac008702590021c14cc00870459004e4010606120041828c80106001200418281801060d060041805a801060e3e0041827a80106003e0041822880106089e) (ReplayFast.packedGroup 2 0x4b81878012e0a32004b80048012e0a06004b83418012e016a004b838f8012e09ea004b8025801360a5a004d838c8013607ba004d829280136089e004d812d80136080205328025c13d4009706510025c192c009702610025c0964009705250025c14cc009703310353401060a3200418004801060a060041834180106016a0041838f801060ca2))))
def a16 : List (Nat × Nat) := [(0,0x2d404401aa090028013404000e), (4,0x3f81aa081), (7,0x26a13301fc0de04f), (9,0x4001fc0f007083541820b803e01e00dc040), (12,0x4001e20ee06a833c0e0010), (15,0x8003f41e20ee06802b4122070), (20,0x2000e106a83041700a5020009402200f), (24,0x10007083541820b80528244080025), (25,0xb500d506702400dc050026812404000e), (32,0x3c41aa0ce0568244102070), (33,0x7883b41c80d506882b4102061), (34,0x1e20d505682040f2061), (35,0xec075835410207c), (37,0x3c41aa0a904882040fa070)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x578236811ea00a705190029c110400a700470029c0fdc00a703fb03554014604ca00518131801460a4a0051838c814b2009705350025c14640097004b0028c0fe400a304410028c0ff400a3004703554012e0096005181878014600120051827a801460a3200518326801460c96005180288014e0a5a005381f98014e0e32005382928014e04ca005382998014e013a0053822c8014e09020053822b8014e082a0053820581aaa00a304f50028c194400a3064b0028c098c00a302690028c14cc00a304630028c0cc40a49004b827a8012e0ca2004b83258012e088e004b81ee8012e0a5a004b81318012e04d2004b82998012e08c6004b819881492008305130020c0024008304f50020c1944008305070020c1464008305030020c1434008306830020c1b94008304f70020c13e4008300b50020c13f40083071f0020c0064008300410025c19ec0097030f0025c012c00a305350028c013400a303dd0028c14b400a3004f0028c115400a3040b0028c1aac00a300510029c099c00a705330029c116401390051829a8014600120051827a801460a3200518328801460c9a0051831f801460a4a005180288014e065a005383548014e069e00538236811ea00a305250028c002400a304f30028c13d400a300070028c000c00a306490028c191c00a303950028c0e4400a304750028c0ab400a303e702434013e0a32004f81fc8013e087e004f802381aaa009b04510026c113c009b040b0026c0fe40d55) (ReplayFast.packedGroup 3 0x4b82838012e0082004b82828012e0a1a004b83728012e09fa004b83418012e09f2004b827b8012e0a5e004b82898012e09ea004b80038012e0a32004b831f8012e04be004b812e8012e04ae004b82928012e0a5a004b82998012e0062004b81598012e065e004b81988012e0d52004b833d8012e060a004b81a680e4a008305130020c01040097004b0028c097c00a3025d0028c149400a3071902964012e00a2004b82998012e0012004b827a8012e0ca2004b82838012e0a32004b83268012e0c96004b831f8012e0c72004b829a8012e0096005780298015e013a005782318015e0656005782668015e066e0057838c8015e0a5a005781348015e09fe005783728015e09fa005783548015e069e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x318283800c6008200318282800c60a1a00318372800c609fa00318341800c609f20031827b800c60a260031827a800c6000e0031828c800c60c7e00318292800c60062005781598015e00a2005783548015e065a0057833d8015e060a005781a880e4a00a305350028c002400a304f50028c194400a3064d0028c0d3c00a3046d023d4012e0ca2) (ReplayFast.packedGroup 1 0x2bc14ac00af0529002bc01ac00af0697002bc06a400af0133002bc051400af01cb002bc075400af01db002bc045400af00d500cc400c600960031829a800c60ca2))))
def a17 : List (Nat × Nat) := [(24,0xe106a8204080010), (32,0x788354102010), (37,0x6a82040fa010), (38,0x2000fd07883b81c80d005802a4144070), (39,0x7883a41c80d506882a410207c), (40,0xd506082ec10207c), (41,0x3e41e20e906a82040f8071), (43,0xb5057d07803a81aa0ce066030013809803d01c40d806b034012408203b01c00cc06001f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<924 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<924 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<924 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<924 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<924 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<924 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<924 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<924 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<924 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<924 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<924 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<924 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<924 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<924 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<924 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<924 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<924 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<924 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<924 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<924 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<924 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<924 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<924 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<924 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<924 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<924 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<924 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<924 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<924 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<924 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<924 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<924 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<924 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<924 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<924 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<924 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<924 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<924 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<924 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<924 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<924 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<924 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<924 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<924 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<924 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<924 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<924 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<924 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<924 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<924 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<924 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<924 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 8, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<924 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3336) : outRef i%2≠0 → outRef i/2<924 ∧ newAt (outRef i/2)=i := by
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
    · by_cases he39_46 : i<2944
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
            · have h := routePg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
      · by_cases he46_49 : i<3136
        · by_cases he46_47 : i<3008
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
            · have h := routePg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3336 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3336 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3336 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3336 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3336 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3336 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3336 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3336 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3336 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3336 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3336 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3336 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3336 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3336 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 28, newAt (896+i.val)<3336 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<924) : newAt i<3336 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_7 : i<448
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
  · by_cases he7_11 : i<704
    · by_cases he7_9 : i<576
      · by_cases he7_8 : i<512
        · have h := newPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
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
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
