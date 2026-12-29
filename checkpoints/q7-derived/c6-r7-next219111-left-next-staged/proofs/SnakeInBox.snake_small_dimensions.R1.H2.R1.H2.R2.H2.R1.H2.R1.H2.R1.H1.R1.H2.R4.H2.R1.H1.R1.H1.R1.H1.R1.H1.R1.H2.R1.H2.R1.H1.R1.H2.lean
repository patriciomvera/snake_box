import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4d81352908a4104d0a3c28ec13328e89a7018006202b80aa02a49a0267c0a7266899902989981c98185061c189110c18a0680191091c2451954567090855c156c59515a40e104b4566158456004a0127049855915604e601644e702804b202744ac129c4a6026c09a026449f1278098 else 0x13789c43fa04dd104c4183fc0fe23f84fe08700a080e8c3c20eb4ee00fc4a5729583ef0fd0cb40fcca4b86fc3090c3032b0c70dc726e43640da8ca90d8c2b50ad8cb632cccab329cca232861be074896a07541e8077024f095ca44265824e2650a4703980e703a013c2954a5404dca45) else (if page < 3 then 0x3afd18c201480620b0dc8207d0b8208cdaf4b688263714dc342cd0b22088dae36f90aa42a45d32efc6851a112501c947232ef0bbb1a0c6ef2e1067f42906ee2e0c7082e7c68146187072e7908f4239188460ca1614dc52714b45792998577297858a29710a61188478119847227344b9 else 0xae82bc59d16695999665598966189a624788f21f487102175294218088821c09ac265099026a09a54bc879a1b203b40ee03bc149051d531051553005081415452262867806401940ba02dd4d402d14c652fe1c322a08a3226c909491c83f2100ee1215d19a2164ec03b4d18d4654858)) else (if page < 6 then (if page < 5 then 0x150c5a816945b854fc5a663dc5b6608a28d871d88861f187752a04801224481121450d53984f861f54e25385879141d82013d54de141441d107d828609581760598158a321c653f83cf0f403e10f6440854d040159c95288a2e1c50cd14a70cd43360d2433e0de8378599c373533e274 else 0x8ad62a78a8228f89ba24c88621f987248db23bc8435eb8863642c866218579a5e8d8ff5e5d7ab6420865641579963fa1e9203570b20c588a20d16fd5bf188720cd8855bed704620d88217cd87f1ead5f361ec7aa61e95f21ee47a861cd5f061ca28e872190963ec53e541453f1528540) else (if page < 7 then 0x6251bf7444189f6a590ee626d10b6269bd58b322bb8ada2a88a8629089be24d890a22688661fa87297e53e80f7f3e6cf8d3e19abe6b01b0a6af4f3c5f0cf176d48f385ef97b76a94f335ee9aee3504e225c80dfd6c60e1f5c78e195c59a9238717196ba8ab23004c5758a5625589e2ba else 0x66452c14af52bb4ae52f966e12ed6c85b236fed2fd66da2384a1d2856629bdd4a7998d6bcdbdc8b6e2cd8af22a98a46270893a24387ee1cb488193e48e523148a9267497126a657592347591d347d19226451c1a47c591e6aa591b6f622c589f1bfa41050f162910f044458a243bd103))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x17305c676105ca7609d8117245c87a345c37601d7f7a25e8875f848a122c491148051a1465d5a7999d58755c51d1471d567555e5d79703e40d400f201a544951794625191bb86ef22e38b759cf4cd93334cc53304ca13684d7536e4d793714d7d36c67c1b558b8a2dc8b3a2bd8a4a271 else 0x3264c9a3490d223485f9a7e64ae42c48ae62bccaea31fcc7e31e5f4b31f0c7b7d98c767d0ca292a60a917630a90762ca967db9d8a2a3ca947d95d882a4df61761df6026249fd27f1d6228049fa27fdd5e27f9d5d7d1484b2039ebe768c616185c62f188c7fa1ff87f8796854c154454f) else (if page < 11 then 0x7aedf847ff9f817ff6012457117545a115d458115f4805e967a51ff37a65f718009fff795506141fd06f418d06541a1e6e79d1e707d50fd73f60fd93f6903140bd02e7fadfea78b8e783a48e793a18e7f3d38f4c7dbde383d35e3a7da5e377da0d633604d6435ccd6c7884e3b788de07 else 0x759d4f7759a07a75960754f213df4f493ce4f2df1c8099f1f809df1b8109f1d809533a4df137f7f213817f2a0174dedef44df9ef67f1d3807f26016810d30c7b6530f7ecdedd4c2dfb64c3a0057b69fb24c45fb58012036800d23c49dd27b7add27a7ad9eba7e0deb47ae5f827af1f85)) else (if page < 14 then (if page < 13 then 0x615185662b1e7a62ade8079e5e7e79dde7c603d81060f983c83ee0fa5fade2f5da576b5dd57705f6d7ce5f55e4179017d878fe09678596c05b096cf5b2d73a789de0883060ba82c5dab563958f5655592593164b592a078824e090824550c5549d91555dd908249556763e08e82354f2 else 0x671dee16729ee37b7e0d16735ee57b820d46725ee2844a0d0834d9c884460cf672e133834a11065119677b15ecb65bdec482c1ec865b5ec2843a0ac7b29ec382bdec984720ae842e0ab63b18d263618d3635992b7aa1ea164b9e9f8279ea48275ea77a9a11b8402113843d869614d85d) else (if page < 15 then 0x6f9e007701600a702a00f84621176f41b416d01b3c6d95b697f45fcf6c01fbb7ee1fbd7efdab76ad5ab07e39f8b7e31f1668fda4b691da43690a1297c9213d84a19d467619d76755a007bf5a037bfd9fd7bee0e1680611f837da067c059ff8391a027bfa120838213584799966655994 else 0x8c0e3048c1a30b74aa05f74ee152854e1917431d0b7429d0974221477359cd57351cd2734dce88115cec84fdceb73ba141850e17873be14280d1c987271c9e84ddca084e5ca280fe13b808dc677199c627195c6480a5c7c80a9c7f80b602b704dc117035c0f709601b70ca0228499bed)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x1a4c51014004c774b21958652192864218d705a1896fc217f85e9b4485d1abc6962145667212784658f3842587183e1813836d78f832a0b956dd51281c53e4813d34481052cf809124645edffc422dfe83f75fc23a8dfaa7e60c9f7dedf5d28cdf407aa9e831551e5712522f78bfe301 else 0x17c45e817845dd176c5d172c843d70dc43c686043a6324438614043710d56d610d1e4f5288442455042f10b8e8910b0d7910ac44118fc4260b5c2d6685c2d40b482d10b41e110b742c90b202c70b002db69c5a6f696d62157ed2f44b88dee33dccbc31bcbd12f28b532c98b1e1b6c69f) else (if page < 19 then 0x5b794930001394452114644fd13c44e113744d917644cd050413d04b4129049410103f421103d40d4e5f3978e573954e533920e9a3914e4038f4d583558d4b3528d493620d3234acabf2c61cb57100962693495c63998645b5df36528c96845c495441e060e181c60218005fc17ec647 else 0xaf82bd09dc2590918244022c089021c11b046411704f412f04b012002bc14d02f4140049011c8d8e3628d5234e8d1e33f70cda126845a0e682d8c263058bd6129848610d8425d457505d197415cf96ab5aa96a25a856a05a7556d735d49f71a149e6eb9a5352618e8525d4965e15494)) else (if page < 22 then (if page < 21 then 0x32e8ccd3fdd2903eccb6e3698eaf253494c2440654206064e214864f21783ea0fa056f214c8290d744b312c4819205d9904a8886c20f0868216c836209481510d980c3f189222454905097824c0dc836108f43fd0fb023e0d6840f0fe83e90f9c12304843810dbc35e0d7009602502ce else 0x752dd757615d8375e5d77758dd5b7565d51753dd4d74f5d8e7591d5c754dd4260e90296f5dbd433ecd165a3968d5a31aec29d4a88552d54a6a809dc27d54ee27d1a9353b1a8e6f81af76ab1a986bc949a6aa1aa46a5568360b5677661d9835a019805fe95e45bd979452554923340ff9) else (if page < 23 then 0x7cd1f2f7cb9f207abdeae7b59ed47aadef07be9e3578cde937a49e317b79e1c79a1e677861dda80e9f007be1ee47b71ed21101e507935e497921d997f85f227c65dc77701db878b5e267875dad7915e3e78d9dae785de3d78d1e3275f1d7a75e1e25786de197549d507539dbf76dddb4 else 0x861dff87e960c97e9e0c87e9a0c785b5f778589f78828a15f8575f5a82261578555f2c7cfe06f7cfa06e7cf606d858df3c81b215b856215484da0c584120c4840e13282a60cd829a0dd829e0cb529206a81a6068819dfa47fd9fa180e5fa37fd5fa27fd20357dfdfaf7df1fc47df5fab))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x116dd9603c13de7cad9a52bbd3dc24c5dd868c061c565caee4f81a130be10362b50612453c633668c3d4733c63a43e5f952ec185e476883b03adf375c040b118f1dd9358118266746224c9013f62f06375b3840b0078f77564d59168c908d43d07c72e49bf6544cf9e7fddffa7fe6107 else 0x6d83e06c4401b487402a07941b906ddc58281123219259f73740dd477853c770fc34c77f20b70d35f3a5e8080277a07b6776d8c40950e625d51cb96351fa94678ab30cbc3010d00d843aa0ad7123cf8503f184d5abc3dd415531a767c4580999dce6abdcae7684ee2356862a77c85ed) else (if page < 27 then 0x6e9a5501a006600ed70a1819d9b03f89bb7675d453d2822a052d8a706e05684a355075419ac755f107e35a00e91179e027105c4a0815d432e3909a7511a0c6835a0701acf7b76b0d506bf06136f44e5643f4605195c811002028b0a08ad801a90c06889df8566867e74f913503f5e01 else 0x73f98e914eddd32515e535b81cdf6c558dc53f55a15680f932aa1dd708e51f322c17e15d84548316423408248d6222dcc956a9762773c8a114ccef45d913ba569c339284c7130064a9a779ddd45e2906e6b8088221e55ad5e09b1300b0afa56c55a92bac1c3080c1f96c7402077992d9)) else (if page < 30 then (if page < 29 then 0x8e9b1456bdf8a082d868057d75f2beda2845d003923ac0de00a5da55634028081107172ed1697afc88665f087221d9f44001c1e00c1496e5ae45f926c9e854594f751becd700154e9541b106d038803f6c4873f56b1f5e0a1d4183a117c13a1dcca714023171398df674cd5707d11fd else 0x523148e4a3d28e4221087363197e65fd870695e3648d8235e8d7635b8d6a3588d5e3538d4a34f8d3634c8d223468d0233e8cf233b8ce23378cba3288c9e3238c7e31e8c563148c463108c3a30d08f1c6d74ada4568dc25c2be5ac9670db1608281c57da958b43d4d7123e158c09d4237) else (if page < 31 then 0xe3c14f0be41650590158044411001fc07e02000725f797dd5f717ef597965d54414b252c5341490d2423d68f593e98fa564ed949652194728bdaba676c8ff23f9af911104920b780370ac442301580db6f49bd36a1da9c6ba1a886a7c83d2528949252084e213c814204c812192148d else (if page < 32 then 0x73c8d85b6996c5690d2d415022e085421607308c50704ddf5e216e207101bb56ac1fb584dad07d7d59d0b64556729ca382a39bf96cec5cd24fc93924dc93324c82a70a842a00a6c299001004200d403300c403000bc02e00b402b009c0260094024008c0220084fce3f44c942890983 else 0x8d941ce5efcd473a088c622adc4371241cb02f823363ac1c734f488f34d1cfa34a1fcc7bb1dfd084cd480a0541211f4a61521d6ba21d56b53d8161b))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x19f018357c25500609c59954016630c8e5e5b0c3dd0469b561caa55049bc0ab71ad3d5037dacb63581dd5adcf5112e84b900045a039111382c78e4304219e372e05bb02b18c5054c00500b005271b1a1d87406f645f0f8732d95cc02bd58969f072629887324918a657a011632ebd4bf else 0x7d9ceb62845e2849e80bb3e016a208603e3502cabc761e55063d5f8601e443b81294ce594d04027cdbe06035f1838965501ec9e1424b41c4004802e07c8448007115d95404829541a5b7d79b2438bca182bf65509541a0e69608f638c0bad95415d349489d1005da5a46a08fd638c6b0) else (if page < 3 then 0x70413e0b5c92a1ac420495404f695400bc38e4e643da82105951f737c5d5f495402fa1131c6d0e74e360c39802603180107e98fc0a0c071499e550474903b0adcc3945125504d45e087e156c43fd9bc525386f495405a363943d81a319ef0e69a844c294551355dfe03c1fb84f5cf07 else 0x1f01d050438efc4eb255095425507c4d1a76e3d2910dd180f6039cbe2b386dd4f51ed82bbe10953d584600c820b53b0126157469c021e5507f919a16f745cf0eb06a668316c70d35f4662e65506f71bf09515ae40e79807632a0a622d931d04dc67b6cea55057bc0130d484310849894)) else (if page < 6 then (if page < 5 then 0x1ac82c04f5991f6edc5b723659da4d089257b39c6f673444e0159ecd5b284c99541e9f65a25504084050354c5df774d45695405c195411362135a0019bdc7653f4057099c26867f8993954255095402661c4c6c61a8447713f1e932b9065b0e1401495425507a4981460659dd1f04679 else 0x6a3c4b00c706e2454946c1a6c6e17e318a4629413067fc869954255057c65506cf53f46b28b720814ab726e1b807dc15012eba55029bd7c419ddf799540138398ce1f394000c95406195b615040220bb454559fb2598bcd62ea55061e00ae5ba402201dc00410957051adc5c57ec8031) else (if page < 7 then 0x2a4d2714a480335aee550954125610fc6705bc65509542550954007603b6550141a5509542550954146b3d05295008c195242585b7d55ecf0ea59df63ccbc619ba55095403994854ae70f509c204e4ae910c2550954059f9541b8c2b98678593c4851a198c05bccfca3f24bc551c0186 else 0x95416c5954255095408b33de80183d540535bf0ff501540ee642805419ca5319542550954255001cda8a04316c8001d4dd12643db4ead1644d0c00b1bf8e59605d50867998d03baa55095402f50bd89d06c94671548003575e9bbf57c9a6a6b30e157f946a25b24e4b658c7cf490442b))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x6cec8c101ea55049cce5619e9fb18049f19013c058044655002545050e6e5500e9e5509542550954066795411624b3e550954188010b25506e34432954115f4d1002804a25509540e17954255053216bd6896550954044d49646b6689c5e695406b55b18f4623ce55027c49f24ed838b else 0x954255095418c49541e9d95425509542550954255073fd1760094096676419995407d027a65504ee08f49540a12321e5503230c345bc255095425509542550954255030cc18495425503914f4f19b540423d55cf73fa5507fdd510954113728365509541a1e9542550954113f62ed877) else (if page < 11 then 0x954255025b5fb7954255095425509542550954255095420b395408f1954255060465503e0a55095425509542550954015c003a550954255011ee550954255095425509542550954255095425509542550954255095425509542550630e550631a55010fa550954255095400ef7a12550 else 0x9542550954255095425509542550954255095425509542550954255095425509542550954255095425500e5e55095425509542550954255095425509542550392655095425509542550954255095425500afe550954255095425500e7255023ca55095413b5367015d9542550085d8dc)) else (if page < 14 then (if page < 13 then 0x954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509541bcb95425509542550140655095425509542550954255024e25509542550954255095425509542550954255095425509542550 else 0x9542550954255095425509542550954255095425502fea55095425509542550954255095425509542550954255095425501a16550954255095425509542550954255095425509542550954255095425509541de995425509542550954255095425509542550954255095425509542550) else (if page < 15 then 0x954255095425509542550954255095425509542550954255095425509542550954255095425509542550080e550954255095425509542550954255095425509542550954255095425509542550954255095425509541c68954255095425509542550954255095402cb95425509542550 else 0x95425509542550954255095425509542550954255095425509542550954255008765509542550954255095425509542550954255095425509542550954255095425509542550954255085ce550593a5509542550954115e9542550954255095425509542550954255095425509542550)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x9540e489542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550 else 0x9542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095418004a196ff95416eb4a1655029fe5507ea0b28954255095425509542550) else (if page < 19 then 0x95425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550 else 0x95425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550)) else (if page < 22 then (if page < 21 then 0x9542550954255095425509542550954255095425509542550094655095425509542550954255095425504d0255095425509542550954255095425509542550954255095425501f5255095425509542550954255095425509542550954255095425509542550954255095425509542550 else 0x95425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550) else (if page < 23 then 0x95425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550 else 0x95425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425506faa55008665509542550954255095425509542550 else 0x95425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550) else (if page < 27 then 0x95425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550 else 0x95425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550)) else (if page < 30 then (if page < 29 then 0x95425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550 else 0x95425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550) else (if page < 31 then 0x95425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550 else (if page < 32 then 0x95425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550 else 0x25506fbdbee9542550171a5509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550954255095425509542550))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x14e029013801f380a404e007a701b80a404f9c06e029013ee029013801e9c05e029013e701780a404f780a404e007dc05e029013d482940520259202900c802c01400940440049202900c80340160094044004a501a809400ba80b404a005a5014809400b4a0350148097280d4052025d4052025002d280b4052025ca02d0148096d014809400ba80b4052025f205901c80663005801c008003201600a00223009801c008003201600a00223009802c008003201600a00223009802c00e004001900b00523009802c00e003201600a00223009802c00e004001900b00223009802c00e004001900a0022640b2019004cc80e40320099902c80840333205900c805ec806402e009b202100c805f9010806402fdc0ae03700bcc825c0320178b02580ac03600f005c024006ae03700b801e5c0ae01900bcb80dc032017ae03700c805e5c032017003d700c805c00fb806402e007ae01f00c805f700f806402fd40aa03500ac5012805401a006002a0120024a815406a015aa03500a8016540aa01d00ad500e805400b2a05500c80565406a01900ad501a806402b2a01900a8016a806402a005d4032015002d500e806402ba8074032015e806402a005,0xdd90daa0d7c0d4d0d1f0cf20cc30c950c680c3b0c0c0ba80b440b150ae80ab90a8a0a5c0a2f0a0009d209a50978094a08e60882081e07ba075606f2068e065f0630060105d205a405760549051b04ec0488045a042b03fc03ce039f03710344031602e902bb0257022801fa01cb019d016e013f011100e200b400870059002c0000) else (0xea0350198057a80d4066025ea03d01a80cfd01a80cc02b3203900e806c03401980880253205901c80740340198088025cc076037019d980dc06a033e603701a80cfb01b80d40672f08ccb815c06e01f00c005e02a0134b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260075781bc07e02faf017809c01f5e03f017809f780fc05e027fc05e027007ef01780ac01fbc07e02f015fe02f015803ebc05e02b013cb42332c05600f006002d01500900192c05601b006002d01500900192c05601b007803001680a80192c05601b007803001680900195a06d01e80b7680f405a025f405a025006d680b405600dad01e80b4057680ac04a00d9502a80d403a01600ac04400a9502a80d403a01700ac04400aab03580bc0575603b01780aeac0d602d015d580ec05a02bd602f01680afb01780b40572908cca00d003801800a404c0240044a015006801c00c00520260124a015006801800a404c0240044a015006801c00c00520260044a015006801c00c0052024004720290128026a4052027004d480e4052027a9014809c04b4809c04a009e4052027012d4829c0520279302980cc02e014009c0440069302980cc036014009c0440069302980cc036017009c044006a701b809c00f4e037017809f380dc05e027dc05e027003d3819c052027,0xf780f4a0f1c0eee0ec10e5d0df90dcb0d9c0d6e0d410d2b0cc70c630bff0b9b0b6c0b3d0b0e0ae00ab30a850a570a2a09fb09e50981091d08b90855082607f807cb079c076d074006dc06780649061a05eb05bc058e0561054b04e70483041f03bb0357032a02fb02cc029d02700243021401b0014c00e800b9008a005c002f0000)) else (if page < 3 then (0x8203f01b80be080fc0760379e02f008003d01d00d005801c9e02f00f803d01d00d005801cbd03e80f403b7a07d01e80b7e80f405a01dbd03e80f406bf407a03500efd01e80d405b7a07d02080f7e810407a01dbd02080f405bf408203d016de810407a035fa04101e80d6080f406a01d8203d01a80b7e80f407602dfa03d01d80d6080f40760359c02e00f003901b00d0050018b903c80e4053720390148067c80e4052019b903c81040737204101c8067c8104072019b902080e4053e4082039014c101c80a4033e407203500cf901c80d4053c80d4052019f204101c80d6080e406a0198203901a80a7c80e406e019f203901b80a7901b80a4033e408203901bc101c80dc03304072037014f901c80dc06b0407203701af903b80e406f0407e03901bcd816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601c00dc06402600b4d816c07601f00e006e02600b5b80dc04e017b701f80dc04ff80dc04e017b701b80cc04ff80dc066017fc06e033013f903a80e406b3405a00f007003501900900293405a01d007803801a80c80293405a01d007003501900900293405a01d007803801a80900296a07501a8097a80d404a015,0xddc0dae0d800d1c0cb80c890c5a0c2c0bfd0bcf0ba10b720b440b150ae70ab80a8a0a5c0a2e0a0009d209a40940091108e208b408850856082807f907cb079d076f0741071406e606b8068a065c062e060105d305a505770549051b04ed04bf045b03f70393032f030002d102a402750248021b01ed0189012500c1005d002e0000) else (0x2940ca035016809804b021002a940ca035016809c04b021002b2c0d604f025e581ac09a04bcb02d8134097ac0b604d025eb02781340976c09e04d025d242834909bd2426b49094d242334803401600a004902301100114806401a00b005002481180894806401600a004902301100114806401a00b005002481180114806401a00b00500248110011a40b2049004e4812408a009d2049022802724092047004e9024811c013a4092047022d1c24f4708bd1818c066027012008e04200351818c06602b012008e04200351818c06602b013808e04200363815c08e007c7027811c00f8e057027811eb813c08e007ce057027811eb812408e0079e049023801eb813c092047a284fe8a115a203100c804c0240114084004a203100c80540240114084004ca0550228016a813408a005ca0550268116a812408a005ca0550248116a8134092045a08466800c0040010407c03c0180082800c0040010407c0380180082800c00400104078038018008204082039010c101f80f40733e05f010007e03a01b00b803d3e05f01f807e03a01b00b803d7e07f01f80bff80fc05e01fbf03f80fc06ffc07e03700fff01f80dc05ffc07e03b017ff01f80ec06f7e04101f80de080fc06e01f,0xe320dce0d6a0d3b0d0c0cdd0caf0c810c530c3d0c270c110bfb0be50b810b1d0ab90a5509f109c3099409660937090908db08c508af084b07e707830754072506f606c8069a066c063e061005fa05e40580051c04ee04c0049204640436040803f2038e032a02c602970269020501a101720144011500e700b9008b005d002e0000))) else (if page < 6 then (if page < 5 then (0xab03580ec05e02c015c08c016ee057023805eb814c08e017d702c815c02fae05902b811ec815c08e017d702f81640af7c0b205700bdf02c815c0a7550a4d54233f40ea05d02af903a81640ab840ba05902ad501a807402e01600aa0520225501a805c02c01540a404400a5501a807402e01600aa05200a5501a807402c01540a404400a5501a807402e01600aa04400a6a81d40aa015d503a815408bd40aa04500aea81d40b2055d502c815408bd40b2055022ea81740b2055d502a814c02baa07502a814ea814c08a015ea0550298116e81540a6015a901c80b405602a014c084012a903480e405a02a014c084012d3039815c0a7a605b02b814f4c0ae055029f302b81540a76c0ae055029d3c2934f08cd3819c06e02f014009e04a02353819c05e028013c09404600753819c06e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460076f02f813c01f9e06f027811f7813c08e00fde05f027812f7813c096047a685269a119a601b00b8050026812808800ca603300d805c0280134094044a603300b8050026812808800ca603300d8050026812808800ca603300d805c028013409400ca603300d805c028013408800cda05d02680376813409600dda05d026812e6812c08a00dda04d025811696145,0xee80e840e560e280df90dca0d9c0d6d0d3f0d110cfb0ce50cb70c890c5b0bf70b930b2f0acb0a670a380a0909db09ac097d094f092008f108c208940866083807d407700741071206e306b506870671065b05f70593052f04cb04670439040a03dc03ae0380036a035402f0028c022801c4016000fc00ce00a00072004400160000) else (0x2c2155b0853ec214db08526c2141b084dec212db084a6c2119b002000c205e02e01600a0020b0038010006102f01600a0020af03780c005f02d015809c01edf03f817c09ffc0be04f00fef81fc0be057fe05f02b807ef815c09e01ffe05f02b813ff817c0b604ffe05f02d815ef816c0ae04fdf030817c09fbe06102f815f0817c0ae01ffe06102f815f0817c0ae04fc205f02d815eba127ae03700f806002e81680a801cdd03e817409bf40ba04d00eee81f40ba055fa05d02a8077740ba055026fd02e815409bba06102e8157081740aa01dfa06102e8157081740aa04dfa05d02d8137e81740b6055c205d02d8156b00d803001640ac0540240063640f205902af902c8154033e40b2055024ec81840b2055c205902a8067c81840b2055c205902a8127c81640ae019b205702a8067c81640ae055b205702a8127081640ae055ab8526ae119fe07702f815fc81dc0b2057ab01d80bc05802b814808c016ab03580ec05e02c015c0a4046ab03580bc05802b814808c016ab03580ec05e02c015c0a4016ab03580ec05802b814808c016,0xc860c700c5a0c440c2e0c180c020bec0bd60bc00b5c0af80a940a650a370a0809da09ac097e0950092208f408c508960868083a080c07de07c807640735070706d806aa067b064d061e05f005c2059405660538050a04a604770449041b03ec03be039003620334030602d802aa027c02660250022201f40190012c00c800640000)) else (if page < 7 then (0x3c81d40ca055f503e81e40ebf40f207501afd03c81d40abf40f2075032f5039815406bf40ea07302af903a81cc06be40ea07302afd03c81d40e7710b0dc42af710aadc429f710a6dc4293710a0dc426f7109adc425f71096dc42537108cdc01e008003881b80d80680285c01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500184081c40da0698103881bc0d30207103781b7881bc0da069ef03881bc05fde071037813f881bc09e02fef03f81c40dffc0e206f017ff03881bc09fc40de067027ff03881bc0cfc40de06b017f103781ac09ffc0e206f035db01d807c03681a80c804c0167681c40da02ded03881b409bc40da04d016f681f40e206dfa07103680b7e81c40da04de206d03280b7881b40ca04dfa0710368197881b40d602de206d0358137e81c40da06bb403a00f00690330190090028e206902480a7c81c40d2029f20710348127881a40ca049e20690338126c2157,0xbea0bbc0b8d0b5f0b310b030ad50aa70a790a4b0a1d0a0709f109db09c509af09990983096d09570941092b091508ff089b083707d3076f070b06a706780649061a05ec05bd058e05600531050304d504a70479044b041d03ef038b035c032d02ff02d002a202740246021801ea01bc018e016000fc00ce00a00072004400160000) else (0x2f80fc04001f40f40740360172f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3f40fa06d01efe81f40ea05dfa07502e80f7f40fa075036fe81f40f606dfd03e81ec0ebf40f607501efd03d81d40bb7b099de81f407e03e01ec0d405a01d5e81f407c03d81c80d405a01d7f03d81ac0b7f607d03d81cff81f40f603bfe07d03d816ff81f40f606bfe07d03d81cef2171bc8586f2157bc853ef2149bc8506f2137bc84d6f2129bc8466f008003c81d80e806802c00e2f00f804001e40ec0740340162f00f804001e40ec07403400e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3e40f206901cf903a8164073e40ee07501cf903b81d40b3ee07f03b815ff81dc0ae037ee07302b80dfdc0f207701bfb81e40ee057f2077033815fdc0fe07903bff03c81dc06ffc0f207702bff03c81dc0cfe40ee07302bff03c81dc0e7750aedd428bf20f503c81d6e80f403c01d40e406402a00d3d40ea05501afa81f40ea055fa07502a80d7d40f207501afa81e40ea055f207502a80d7c81d40ca035,0xd160cb20c4e0bea0b860b220af30ac40a960a670a380a0909db09ad0997093308cf08a108720844081607e807ba07a4078e07780762074c07360720070a06f406de067a061605b2054e04ea04bb048d045f0431040203d403a603770348031a02eb02bd028f02610233020501ef01d901aa0146011700e800ba008b005c002e0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x1ae0b704b805f5c12e08700beb82dc12e087b704f825c02fae09f04b821edc13e097043eb826412e017b704c825c02fae0b704c825e6412e08700beb826412e087b704c825c10fae09f04c825edc13e09904bcf826412e087b404e026012a09204200535013809804a8248108014d405a027013009504900535416a09500aea825410a015b504a821402baa0b504a82175416a09d04aea827412a085b504e825410baa09904a8056d413209500aea826412a085b504c825410baa09d04c8256d413a09904ae702b813c08f045021801d980ac04e023411408400663029812c08e044021c00d880a404a02301100850024081c40c20418103c81c40830207d0388106040fe071020c081fc0f20718103f81f40e37f0bcdfc2e37e07f02000fe07a03b01b80bd7e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807d7e07f01fc0f4076037017807dfe07f03780fff81bc0be03fff03f81dc07ffc0ee05f01fff81fc0f603ffe07b02f80fff81ec0ee03ffe07b03b817ff81ec0ee06fbe85e6fa171be8586fa157be8526fa141,0xd410d120ce30cb40c850c560c270bf80bc90b9a0b6b0b3c0b0d0ade0aaf0a800a2a09d4097e094f092008f108c2089308640835080607d707a80779074a071b06c5066f061905c3059405650536050704d804a90493047d041903b5035102ed0289022501f601c80199016b013c010e00e000b20084006e00580042002c00160000) else (0x1d40ba05602ac14408a0157502e815c0ab0510228055760af05580aeec15a0ab015d782b415602beb05782b4157760af05682aee01600a90530290110028e805c02c01520a605200a3a01600a90530290110028e805c02c01520a604400a3a01700b00548290110028e905c82a4053d20b105480a7a41520a5014f482e41520a5e9054829c053720a905380a7a41720a9053d4829c14a029e9054829c14bcc0ae054029c1440860137382dc14e027b7053821c04fce0b7053821ebc14e087013f382bc14e087b7057829c04fce0b7057829edc15e0a7043d4829c10e027b7054829c04fce0b7054829edc1520a7043d782a414e027e705782a414f5e0a9053821edc15e0a9053f202d01580a50510210049ca0a50428096d414a085012f282d414a085b5056829404b520a50428096d41520a5012da82a414a085ad054829404b5a0a90528216d415a0a9052ef02f814009f04b023803db80bc050027412808c00e7c8364172099d805c028013209604a0222e014009904b0250110018d8050026412c0940440063601700a004c8258110018d805c02801320940440062e413209500cec826412e0199904b8254033b209904b8256d813c09804b824810c016d605b0278130097049005b5816c09e04b824810c016,0xea50e4f0df90dca0d9b0d6c0d3d0d0e0cb80c620c0c0bb60b600b310b020ad30aa40a750a460a1709e809b909630934090508d608a708780849081a07eb07bc078d075e072f070006d106a20673061d05ee05bf059005610532050304d404a50476044703f1039b036c031602c0026a021401be018f01600131010200ac00560000)) else (if page < 11 then (0x6082e416e099c105c82dc153f20b905b82d6e416e0b5054e082e416e0b5c105f82e416f7c0b805b82c814c09601b7b02f81700b7059029806dec0be05c02dc16409601b7b02e016e0b2053025806dec0be05c02dc14c09601b7b02f816e0b2053025806d7e0b704b80defc16e0a704bdb82cc14e097f705f82dc1677e0b7059825efc16e0b3053fc83d41720b5c105e82e416be80bc05c02d41640a404a5e02e016a0b20520250069e80bc05c02d41640a401a7a02f01700b50590250069e80b805a82c814809401a7a02f016a0b20520250069e80bc05c02d414809401a7a82d414a095f505e82d412b7a0b50598256f416a0b3052dd02d81680b30510248065e40b605a02cc1440920197902e81680b30510248065e40ba05b02cc1440920195d82dc166033bb05a82cc0676e0b505980cfcc16e0b5059dd82dc16a0b3ee05f02c015e0aa053023af81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02ebf057823c05f5e0a704780bfbc17e0af053df82bc14e08faf055823c05f7e0af055823fbc15e0ab053d782ac14e08fbf05782ac14f780b005682a814808c0167602f01600ad0550290059d80b005682a814808c0167602f01600ad0550230059d80bc05802b414808c0167682b414a08ded05882b405bda0ad0558237a81740ae05602ac14408a,0x102b0ffc0fcd0f9e0f6f0f400f110ebb0e650e0f0db90d630d0d0cde0caf0c800c510c220bf30bc40b950b3f0ae90a930a3d09e70991093b090c08dd08ae087f082907d3077d072706f806c9069a066b063c05e60590053a04e4048e0438040903da03ab037c034d031e02ef02c00291023b01e5018f013900e300b4008500560000) else (0x72832418a085d5064831408baa0c90628217941aa0c9062e6832418a085d5066832418b820be05e02e01600a00204001820be05e02e016004080030417c0bc05802800810006082f81700b00500102000c105e02e01600a00204041820b9050c041820bd05cc041820bf050c041820bf05ce082fc1720a180830417e0bdc105f82f4143820bf05e82e7f817e0ba05b02b813c03eff05f82bc07ffe0bf05b80fffc17e0b7057ff82fc17603fff05f82ec15ffe0bf05d82df0417e0af01fe082fc15e09fc105f82dc07f820bf05b827f0417e0b7057e082fc17603fc105f82ec15f820bf05d82de020fd06082f7f417a0ad01efe82f415a09dfd05e82d407bfa0bd05a82b7f41820bd04ee082f415a03dfd06082f415b820bd05a80f7f41820bd05ae082f416a09dc105e82d415bfa0bd05d80f7f417a0bb056fe82f41760b5fd06082f4177820bd05d82d7e01720b605a02a0130038f905c8264073f20b905480e7e41720a904ce082e4152039c105c82a4133f20b905a8267e41720b5054dc82d4152099c105c82d4133820b905a82a7e41720b704cfc82e416e0a9,0xcdb0cac0c7d0c4e0c1f0bf00bc10b6b0b140abd0a660a0f09df09af097f094f092008f008c10892083c080d07de07af07800751072206f306c4069506660637060805d905aa057a054b051c04ed04be048f04600431040203d303a403750346031702e802b9028a0234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 14 then (if page < 13 then (0x3d01b00d50690310128054f406e03601aa0c404a0153d41aa09502afa835418a095dd06a82540abea0dd06a8257741aa0c504aee83641aa095d5069831412bba0d50698257c81b40d40698308124052f206d03581a60c2049014bcc1aa0d3029eb83541a6053f306b83541a7b60d706a834fc01c00d10670330190050ee06f034019e0ca063023b781a00cf065031811c04eee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bbc1be0cf027e7831c11e04fef067831c09fde0cf063823f7c19e0c7047f7833c19604fcf065831c11fde0cf065831fb01b80d0066832818808cdc06803341940c40460133b01a00cd065031011804cec06e034019a0ca0460133b01b80d0066831011804cdd068833409b9a0cb0628237a81b40ce066032c18408aeb06d833c197b60cf066832fe41d20d9064f403601a00c90630310111b00d006483181880880247403401920c60620220091d00d8068032418c0880247403601a00c90620220091d20d90648127a41a20c9024ec8344192049e9068832418bd20d9064831fa41a20c9063ec835c1920c7e606b033818e0c2043011b2418e087023f3832418e087d7064831c08fae0c9063821f9c1ae0c9063e7832418e047cf064831c10fce0cf064831f5c19e0c9063e4831410a045,0xf1a0ec40e6e0e3f0e100de10db20d830d540d250cf60ca00c4a0c1b0bec0bbd0b8e0b380ae20a8c0a3609e0098a095b092c08fd08ce089f08700841081207bc0766071006ba06640635060605b005810552052304cd0477042103cb03750346031702e802b9028a025b022c01d601a701780149011a00eb00bc008d005e002f0000) else (0x7e837419a05dfd06e833413bfa0dd06a8177f41ba0d504eee835419a09dfd06e835419bfa0e106e8177f41c20dd04ef0837419a09dfd070837419bc20dd06a8177841ba0d504efe83841ba0d5e106e835419bfa0dd06d8337741b60d502efe83741b60d5dd06d835419bc20dd06d8177f41c20dd06df083741b60cde106e836c1abf00e006c83581a809802c6c8324132059f906c8324133f20e106c8267841b20c902cf08364192099f90708364193f20d906a8267641aa0c902cec8354192099f907083641abc20d906a8327e41b20d704cec835c192099f906c835c193c20d906b8267e41c20d906bf083641ae0c9f906c835c1abb20d706a8327d81bc0d806b834818c056de06c035c1a40c604b015bd81bc0d806b834812c056f606c035c1a40c604b015bd81bc0d806b831812c056df06b825c0afee0df06b825f7c1ae0c704beb834c18e057d7069831c12fee0d7069831f7c1ae0d304bef835c1a60c7f706c835c12fbe0d906b825fdc1be0d906bef83641ae0d3fd07a83741abf20f506c8357d01b80d806a8348188054dc06c03541a40c404a0153d01b80d806a8348128054,0xd1f0cf00cc10c920c630c340c050bd60ba70b780b490b1a0aeb0abc0a8d0a5e0a2f0a0009d109a209730944091508bf089008610832080307d407a507760747071806e906ba068b065c062d05fe05cf05a00571054204ec0496044003ea039403650336030702d802a9027a024b021c01ed01be018f01600131010200ac00560000)) else (if page < 15 then (0x1f00f507903901a80b403a7a83941aa0b5fd07a83540ebfa0f506a82d7f41f20f503afe83e41ea0b5fd07c83d41abfa0f50798357e81ec0f40798348164072fe07803bc1d40e606701bbf81e00ef075039815c06ef007783a81cc0ce05701bbfc1de0af037ff83bc19e06fff077833c15fde0eb06782bff01e00ed075039015806cfd076833415bda0e506682b7f41da0e5056fe83b41d60adf807803a41cc0e406401a3e01e00e90730390150068f007483981c80c805401a3e41d20c9054f483941920a9e907383241530007083781b80d80680283841bc0dc06c03401400608003841bc0dc06c02800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c03401400608083841ba0d9e106f836414301070837c1bbc20df06e8367801be0da06b033813c05efe070037c1b40d604f017bf81c00df06d033813c05efe06f83681ac0ce04f017bfc1be0cf02fff837c19e09fff06f835c0bffe0df06b827f7c1ae0cf02fef835c19e09fff06f835c19fbe0db06b817ffc1be0db06bef836c1ae0cfff070837c0bffe0e106f827f841be0cf02fff83841be0cfe106f835c0bfc20df06b827ffc1c20df06bf0837c1ae0cfff070837c1b7c20df06d835ff01c00dd06d035013805cfc07003741b40cc04e0173f01ba0da06a033013805c,0xf210ecb0e9c0e6d0e3e0e0f0de00db10d820d2c0cd60c800c2a0bfb0bcc0b9d0b6e0b180ae90aba0a8b0a5c0a0609b0095a092b08fc08cd0876082007c90772071b06c4069406650635060605b0055a050404ae047f0450042103f203c3039403650336030702d802a9027a024b021c01ed01be018f01600131010200ac00560000) else (0x10007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d035c1ac0d506a034c1a40cc06583290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ac0d506a034c1a40cc06583290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a034c1a40cc06583290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d206603290107f03f01f00f00700202020fd0708306020ff07c8206020ff07c8386020ff07e8386020ff07e83e6000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1f40f6077037817c07eff07b83bc1bf0007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e7e83b41ba07dfd07a837417bfa0f507681f7f41ea0ed06ec041fa0dd03ec041fa0ed03ec041fa0ed06ec041fa0f506ec041fa0f5076fe83ec1ea07dfd07d83d41bbfc0fc07d83c81d40da05d7e83ec17607bfd07d836c0f7fa0fb07581eff41f60eb06dfe83ec1e607bfd07d83cc1b7fe0fd07d81effc1fa0fb05dff83f41f60db8003e41ec0f407403601710007c83d81e80e805c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c83a41b20b9f907a83640f3f20f506c82e7e41ea0e903cfc83d41d20b9f907b8364173fc0f807b83c81cc0d603b7f03e01ee0f207302d80edf00f707903981ac0b603b7f03e01ee0e606b02d80edee0d705b81dfdc1e60d705bff83e41ee077ff07c83dc16ffe0f907b835ff01f00f507903901a8074,0x167d1485128d10950e9d0e460e160de60db60d860d560cff0ca80c510bfa0ba40b750b1e0ac70a700a1a09c3099409650936090708d708a708770847081707e807b907630734070506d606a706780649061a05eb05bc0565050e04b70461040a03b303840355032602f702c80299024301ed01970141011200e300b4008500560000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0x6f82a413205f0148067e41c209503c818402bf20c904a81e4092015cf054825409e02900ac02080ff83fbfa0fcfd83ebf20f8fb83dbee076fa83d3ea074f883c3de0eef781bbda0ecf481a3c2060ef837bba05cec8363ae0d6eb815baa0d4ea8153a60d2e9814b9e0cee7813b9a0cce5832b92048e3811b8a0c4e081037e0bedf80fb7a0bcde80f3720b8dc80e36e036da82d36a034d982cb66032d782bb5e02ed682b3560aad580ab520a8d3829b4e026d2829332098cb825b2e016ca82532a0148003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d03641ae0d606a83501a60d2066032c194,0xbf30baa0b610b180acf0ab80aa20a8c0a760a600a4a0a340a1e0a0809f209dc09c609b0099a0984096e09580942092c0916090008ea08d408be08a80892087c08660850083a0824080e07f807e207cc07b607a0078a0774075e07480732071c070606f006da06c406ae06980682066c06560640062a061405fe05e803f001f80000) else (0x4c010c0316c09801b0062d013003400c57026005c018ac04c00b00313002300c7e024c0f9f807c009fc024c0f1f0078009f0024c0c1c0060009eb024c0adac056009ea024c0a9a8054009e70138027980930266601300278609393021e1804ed8126036b601b004ed0068013ae04980bab805c013ac04980b2b0058013a3009cc024c03130018009fe01f0017f0078005f0022c0c1c0060005eb0158017a8054005e701380178608bc3005db00d801768034005d700b801730018005c9802ffc1f20e103f81e40c3fa0f907081f40f2061f907683840f206d030fc83841920790308127e41aa0c903c8154093f20e105e81e40c203de106482f40c204901efc832415a07902480b7e41920ab03c81240578e0b3055811c06602bfd07c82a40fa079014fc82fc15207901f80a7e417a0a903c80f40536e0af05480dc05e029cf05582a409e02b014d982ac15203301580a72c16609902580cc033660ab04c80cc056019,0xb170af50ac60a970a680a390a1709f509d309b1098f096d094b0929090708e508c308a1087f085d08480833081e07fc07da07b80796077407520730071b06f906d706b506930671064f062d060b05e905d405bf059d057b05590537052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 19 then (0x66030c0999804c021e4030c091c00c00300103f016c07c01b7c02d80f0036e005b018006dac0b602b00db5016c05401b6702d809c036cc05b013006d860b601b5b010c06df80b403e00d3e016807801a7002d00c0034d605a0158069a80b402a00d33816804e01a6602d0098034c305a00d2d0086034b605a00d8069f80ae03e00bbe015c0780177002b80c002ed6057015805da80ae02a00bb3015c04c0176182b805d5c0430175b02b806c02eb405700d005df80ac03e00b3e01580780167002b00c002cd60560158059a80ac02a00b30c15802cb605600d80595c0ac01700b3801500600146182a0051f80a303e7c028c0f1f0078011f0028c0c1c0060011eb028c0ada80a302a66028c099860a3a3021e1808ed8146036b601b008ed0146034fc04c01f0031c009803000635813005600c6a02600a8018ce04c01380319809802600630c130018,0xa470a250a0309e109b209830954092508f608c7089808690847082507f607c707980769073a070b06dc06ba06980669063a060b05dc05ad057e054f052d050b04dc04ad047e044f042003f103c203a003710342031302f102cf02ad028b026902470225020301e101cc01b701a20180015e013c010d00de00af0080005100220000) else (0x1e00bd005c48026480a401324032009a403200992009002d2009002e401200592009003d2009003e40120078e027003c700b801e700b801e7007801e2809400b0e00785002c3003cc00f6007e2c703e046efc9c63bc48611bf45e7b4c593fc07c01f00f1fc0e003f0183f01c007c0307c03800f0060f007001c00c1f80d603e015be01ac07802b7003580c0056fc06a01f00a9f00d403c0153801a806002a6b03500ac054fc06701f009df00ce03c013b8019c0600276b03380ac04ed4067015009df80cc03e0133e01980780267003300c004cd60660158099a80cc02a01333819804e0267003200c0048fc06181f3f00f8043f806181e3e00f0043f006181c380186060e0030010f58186056d602b010f500a8043ce061813b3809c043,0x8ed08dc08cb08b60895087408540833081307f407d307b30794077307520732071206f106dc06c706b306a1069006780660064806300618060005d105a205730544051504e604b704880459042a03fb03cc039d036e033f031002e102b202830254022501f601c70198017601540132011000ee00cc00aa00880066004400220000))) else (if page < 22 then (if page < 21 then (0x76033015fa03b015fa03b019fe03d01df102080c7880c4053c406202de2031017ce02394047840820218202100cc10108076100e80660808403f0807c0337c07e01fbe01f007fe01f007fe01f00bdf010807ee80f403be807401b7403a015f403a015ba02100efa02100eed816eec0773e01f9d00edb00ff601fb601dec03bf00ed3009e88146c406342021a2021c4043880261004e200d8401ba009c401f0803fc013e00d8f007cf017803e7807c01f7807c01f3c01e007bc01e0078d006cd01680366807401b6807401b3401a005b401a0059600b,0x6ab068b066b064b062b060a05e905c805a7059405810560053f051e04fe04dd04bd049c047b045b043b041a03f903d903b80398037703570342032d0318030302ef02dc02c802b502a3028f027a02650250023c02290216020301f001dd01cc01b901a601950184016f014e012d010d00ec00cc00b7009600750055003400140000) else (0x192089042e4822410f8e097043d3825c10f4e08f043cb823c10f8a0a5042e2825410b4a095042e2823410b4a08d042ca823410b840a2049022810c084c3043e182168c10b2608587042fb039814fa81cc067ec0ea073ee075039eb02580afd81ac057ec0d604bde06b025ed035812fd81b40d79c08e027ee067013ef033811f4819c08fbc0d2067ca045012f50328097a819408bb40ca025ea06d032e90328117681a40cbe6073eb035f3819f940cbcc0d79c087cc0cfac0cfcc0cbec0b604bf605b029db029812fd817c0b7ec0ba05bba05b025df02e816f881840a3c40a2049e2051026f1028813e9810e5810fd80ec057ec076033,0x7ad078b076907470725070306e106bf069d067b06590637061505cc05b705a2058d0578056305420521050004df04be049d047c045b043a041903f803d703b60395037403530332031102f002cf02ae028d02780263024e02390225021101fd01e901d501b40193017201510130010f00ee00cd00ac008b006a0056004200210000)) else (if page < 23 then (0x1660a3a7051d2828f841820a1e1050826704142099e105082770414209da104e82670414209fdf05f827f7c13e08fbf04f823f7c13e097bf04f825e7c12e08fdd05e82777413a08ddd04e8256f413a0959d04a82376817409e04e0248115b60bbdb04fdd827f6c13b7609d9f04ec9804f4c1276609397049ca824f401600a00470230111a20b1d1050d882874411362089a1044e88236c411b4208d8d044e8823ec411f4208f8f044c782373c15e08fcf04f823ebc13e08fcf047821ebc11e0879f047821f3415a08dcd04e8236b413a08dcd0468216b411a0859d046821724152089c904c8226a4132089,0x7550740072b071606f406d206b0068e066c064a0628060605e405c205a0057e055c053a051804f604d404b204690454043f042a0415040003eb03d603c103ac0397038203390324030f02fa02e502d002bb02a60291027c02670252023d0228021301fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x3ec1ee0f3f507982cfac1960abfb075832fbc1d60abef075832fb41d60abed075832fbc1da0ebe7063829fdc1de0e7e9073829fa41ce0c7f7074839fbc1d20e7e90728297a41ca0c5f50748397b41d20e5f207503981c80c205179828fcc187d60a3eb061f3828f9c187e60e7e5051f2830fcc1cbd60e5e7072fd837c1b7be0db065ef836c1a7ba0db065ee836c1a7be0dd06df08344193c20d1066e88334193c20d1067e8833c193a20cf066e1810f4c187960c3c7061e2830fec1760abfb05d82ceec1660abfb05f82eefc1760abbf05d82cef41760abbd05d82cefc17a0bbc105882a7041620adb105682a7041620afb105782a6c415e0ad,0x7ca07a8078607640742072006fe06dc06ba0698067606540632061005ee05cc05aa05880566054404fb04e604d104bc04a70492047d04680453043e0429041403ff03dd03bb0399037703550333031102ef02cd02ab028902670252023d0228021301fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0x3801a80a2049021810808003a01700b00500220080029a00b0050022c111d00d5064831814c096044021c090006fd07083041700b50580103ec1d40e6072034c1840a2fd07083601a00c10300177941920ad0548298110028fd07083041700b005681022e07203501980c80420117e83741aa0ba04f027012408afd07083601aa0d006082800c1c20c904c825812808800c7403601aa0cd0648220091700b505682a414c0880147e83841820bc05c02c0081c00a20490218108060b882700b803c010007402800cbc05d01f00f404001f00f207603901a00c803801a5402181080289804302100316c08604200db841920b804c8258110018e106f036c1b00d005001800bb4e06701b80c2057028013c08c00efd07a03b01d60dc06d82f00f9b00d506082d41400990440062f80fc05e82000fa074036017006bf40be05e02ec1640aabc03e010007f03c81d00d0037014fe83d01b60d806b8354128054df06b02d812e092043015c06fb40ba04f024811401da303180ac048023810804e006d40660314147c80d4066031418408402a8136500a803400e006a0300148017601ae0c105b828013208800c70837c1ae0ba04f027012408abc058028c11802cbc03e010007f03c81d00d003801bf083601ae0d506802800c005f02eec02dc14009904a02200317e07f037c10007f03b01b80ae03e9402a00d003801800bc052007f607083781b00d706a834014009604a81800adb00d505a82a41400990440063f41d80d5068033419208c0267702c014604f007f203501980c804201100480140060025c01e008003f81c40d004f0186c03541a00cd0648318110048d806b834019e0c906202200910007c83841b80d006482800c17807c028c10007f03e81a007003701aea02d013809504902100aa035d604f026012e092043015c0337807c02000fa079034016006a029b405181f40f2075d806b83401920c4044012008f70078030c10007d03c81b80a0030f306982cfec1e60b3f707982cfdc1e60d3,0x16ee163d16011584152e14d81482142c13d6137f131c12b91263120d11b71161111810b4100f0fe00fb10f820f2c0ec90e580df50d920d210cd80c670c040ba10b580af40ac50a6209fe099b093808fc088b081b07c5075406f0065905f60593055704db0477041403b1034d02cf026c02090198015c00f900880066004400220000) else (0x11804c01600aa03801a8080032008a703380dc05e02b814009e04900760828c0fa071036ea03301900ae055029810804401200500180097807c02000fa07903401600aa038a381080440120050018009f00a804001e40e806802c00e006002901300223009802c015c0700370100064011c009804001840b005702780e006e02000c8022000ff07c83a01ae0c905c01e2500a803400dc06a03001680a404d7807e83d416a08003c81a00b0038d706482dc1520a004c8063841be0a303f817ef80fc04001f40e805c026810405b7c07e02000fa074036017008202dff07e83ec1b409e04e02481150006082ec1700b00500102000ff07c83a01ae0b804c81e2980cc03601ac0b80500278134019fa0dd06a82e813c0920457d03781b80db069032a980d5066032418a06c02e014009a00cd6067031c147cc0d6067031c18408602b813edf164c13c09c00f0073681820bf05b827012408ad404e026012a0920420154033be0dd05d02781380920456b0218108056f005702000e206e03400f805e026004d7021810802ece043021009d0007e83e81e80f007503901780ac03e7f83601ae0d206302580ade00ed07503901980acbc03e010007903401600ae04101bf403541a00c905c02c015208804381200514c06601c40b8050026811005a00ca6033013007d03881700a004400c0032980cc03e81c40b80500268110019fa0cd05e02c015a0a40165c01e008003f81c40d005001800bf9c1920b805802a41100870146a02d01380950420052c20f004001c40d806802800c33c1920a604b022010e006d404302100a99808604201329c0ce03f81c40bc050027811801d6808604200d2fc0fe07002000ec071030015c09e03ed006682b41520a00470223801a808003a01840b805802a814008802000a5381c00ce0300178094046004fe83ec1cc0e4065830814409e04e0248115f00f007483981aa0c906282a00d1fa0f407603a81cc0e406a83081780ba051027813809204501f3341920b0056828011c088fe05f82d807e02fac0430210059ae0c905c02801320960440063ec1be0bf04e0248115a80c905c026412c08803c8164080018,0x1899182817b7177b16e51674161d15861515147e141a13a9133812e212a6123511c41161110a10a610350fdf0f960f180ee90e860e3a0de40d810d2b0cfc0c7f0c500c210ba30b4d0b040a930a090998091a08a9085307e2077f073606d2067c064d061e05ad057e050004aa041303af032502b501ea01940158012900c6007d0000)) else (if page < 27 then (0xf804c02000f206802b80e006e02000c8022000e106f03701b0060a203800c806002a012008a004a2035419206402a012008a0420024602280d505a82600b005401c00d00320160090020009e80d806a831012807d02e8137801b00b7050025011006000c68030415e09f04602232418c0af053025810e006e005482940c002d012e783341600a004e8238111aa0cd05a82b4152088042f483941780ba05802b815a0a4051023011402fa403200d005802a8134092008a403200d0058028013c092007fc07003741b40d404e01f40abf009804001e40d005802b80e006e02000c80225c10e01900be4a31082e80755606b01fc0e605e02c015c0aa046ab03580ec07302f01600ae05502368032418c0c404401e40e2069e807083541a00c90440214091aa0bc05c02d41640a401a7602ec1600ad05202300592605b82bc0cc036017009c0440069a02d00fa07901e00d405202400a7403081700b005482981480a2049022a000fd07c83d81d00b505481e2000fd07c83d81d00b805a81e3c019007103701b00d0058028012408c0300046a8324148094046022010b7807c02000f206802c015406a029bc03e010007903401600aa03801ae6832414809404402178013209504281e40ea060e004b821c0fe07903b8183bc1c00af03881bc0c19a0c405202501100850025c01e008003881ac0d00500186102a41440920450227f01e00e406602f01600ad05202300d802cfc07803b41c80cc05581b3601aa0b8050026411008500c7d03d81e80f306d8354164072e005f02c01540a6047018005dc80e005a02b014a08403000d7801700b4050027013209604402100c0018b7c59304f0270042019dc06082b414009d04a0072d010807402200f007002400a0030013f81f40f6066032010804401e00e0048015c80d4066032016808403a011007803801200574039c1820b505802a410e028c405682a412808c0440214009f80e004001f40e806c03081700b005002080d6000e106a834019a0a004c8183681820bd05a827812408ae806c035c19e0c90440122f00f807b82dc10c08404001f40f206801c00d4052019e405a02b014a0860425b023410c04c01b6302bc152096046821c00db40c105d028412408a,0x197018e6189c183817c7171516b2164f160615b01567151114bb142413c0135c12f91262123312011190111f10bc105910030fad0f3c0ecb0e4e0dea0d860cef0c990c280bb70b6e0b180ac20a790a2309bf097608ec0896083307d0076d070a0680063405de056204d9044303e0037d02e60282022c01d6012400db009f00490000) else (0x8003fc1fa0f607702ec15e07ef606f0360186056d606182fc12e03700b6d030417e0af04f027012408abd81c80d40660320108045b80c1056828013a094ec06e030c099fb03f81f77018607d03881b7fc1f20d806182e813809902b52013208903401600a00490237083601860990246c03401860990245c01e00e106182000fe06802800c3a01860b8052025c1100370147083741aa0ba04f027012408aa403841a20c303401600ae05000470836018607903b80de800c306002000fe07101c00dc0417007f830c0fa06102f815c0a1dc0d0065031818608e0275581ac07603081600ae04f024805b6018607103480a6900c806181a00b0057028013c01161078032018608003e81a00b005702800c001160070030c15e08003881840b00570280082800c004001f408203801a80c00410007f83f41e80dc05e02ec0f9d00c30588123fc1a00ca063030c11c04eda05782b415609e04e02481154006001f408203e01c00c00413605b01d807c03801b80bc052016a703380dc05e028013c08c02fde068030c11c04e80030416a0b005682a4140040f906a830c152048a603300e206b02e014009a0440064b815c07102780f805e0268003fc1ec0ee06f035c18609803f015806e019e4066032013c09a04b021008802400a0030013a01860b805a82c015208801600a3fc1b40bf057827012408aff06d02fc15e09e04e0248115dc0de067832818c04efd07a030416a0b20548250069f00e906181a6800c306002000700370178082800c004001f40820380168083a01b00c302477034019e0ca06302bc09d9e0c303e81c40db53021008802400a0030013a01860b80580298110028e806c032418c0c40246c030c162048e806182e01600a404400a2300f606c035c186098030816007003700c8022500c305401a00700370178022500a803400e006e02f0148023841ba0d506181c40db15021008802400a0030013681820bf057827012408ac305a01f408203d,0x1678161415d8158f152c14d5148c145d143a13fe139b133712fb12bf124e11eb1188111710ce105d0ff90fa30f320ef60e850ded0d620cf10c8d0c5e0c080ba50b410ad00a6c0a3009cc0990091f08c80830079a072a06d40671062805c50596053204ce049f0449040d03b60360031702e8029201fa0196013200e90092003c0000))) else (if page < 30 then (if page < 29 then (0x29010007f83e41b80d806182800d006002800234018607d03881b7e41d00e10618123e41c20c906182a6820f00708320186080034015c060008c302a5240a00300100038018008ee068033c1940c6046813ba01860b805a82c015a0a904400a2000ff07083701a00c305d0280138060d705f02e016e0b205300db0c0ac03600f005c00c004b0038018608002e01600a00208b02dc13203600f006002e012003514084022009002800c004d806b82e016e0a004c8250111d00d006182200913f021008802400a0030012500c305b82bc14e06801c00c0011e80bc05d82e016e0b504a00d2000ff07e83d01d80bb05681f3d817c0bb05c02dc16a09601b7403601a00c90618266800c004001fc08203c01780837719d41b405aa003b01800b0056829011808002080e006a0300160082800c0040010407003501680830c1680a8052cb0158084036011007802e01200500180092806182a00d0038018009001140096030c1800b805b82d41600ac04402000de06c02080f00600280100032580ac03781b007e03c01780b4049d80d0065031018608c0265201fe0fd07d837c1b00c305c028013806802c0140092018ec05e02d41600ad04600b004bac0c304f026012fec0c105c02dc15e0a904b00dae00f0070830c10006802801380617807c02000fa079034016006a019ec05e02d41600ad0548230059c80d4066032015c092047021008802400a00277033c17c0b0057829805de80c105c02d415a0a904a00d3f41e80b805a82b415209401a4581ae0b702b00d803c017009001a300e406a0330190098042016008803800d00500132418607d03881b6e012807803801860b704001f40d005c0248104033f00f00708360186048c305702a014f7e07f02000fe07d03b01b80cc06402100f804401e00e0048015e00e006182dc1600a904702000d005c02c014009e041ff07702dc1600af054823805d860be05d82c015a08e03881bc09fdc0be05d82c015e0ad04700ba000ff07e83d01d80bc05d81f2000ff07c83d01b00b805b81e2900fc078037018606802c015c0a004c0047f83e41d00e106c02e016e078f906c030c16e09902b7f03801be0da05b826412e05e8003f41e80ec05e02c015a09e04e024811808a03e00b2500a803400e006a02d01480237c1ac0c305b026412e037,0x1a5619be19821946190a188c1877182017ca175a16dc1686163015cc155b150414a11465140e139d133a12d61273122a11c6119410e2107e104f0fc50f610e6e0dfd0da70ce80c850c490be60b750b040aa10a0b09b5095208ef087e07da079e06f906b0068105b5050404a1043103ce036a0306027b021801cf016c00ba00560000) else (0x19d0c960c202164f061010b27189417403ac9862305d00eb1d1844168034c485fb05a00d30917a415802cddc6c506d016b6383680b5a7c1a8054dde0e003076a3a1eee363ec634fec434ee9e33be9c33ae76327e74326e4c312e4a311e3a309e222fde202fce102f4df82e8dbc2cada42becea261cc224dc9a22fc9822ec32205c061efc041eefb83b5ed871fda0e376219dec0339ce86279c0c471016ae1c2d3b48110008ed60f803c4eb0800203fc1fa0e106d83401400608003fc1c20dc06782800c1f20e106180a4013860b805a82b414c08801468032418c0c406181e40e2069fc078038418605de106181f40e206dbc83c01c20c806182000d005802b81400600088c02600c205702080dc032008c305b02b814fd00cd0618220091a80b404e025410805501af6030416a0b005682a411802cb003fc1f20e006c030c10006102e0140041b00d00618220091900c304c0218108009a404001fe0f906e030c140068030014009e008,0xb510b1f0afa0ac80a960a640a320a0009ce09a90984095f0947092f091708ff08e708cf08b7089f0887086f0857083f0827080f07f707df07c707af0797077f0767074f0737071f070806f106da06c306ac0695067e06670650062c060705e2058c053504f904a30440040403c8033002cc029d0261020b01a8011d00e100980000)) else (if page < 31 then (0xb882780bc03e010007c02c00e9c02e0140078030010007402800e0060022f209c02e00f004001d00a0032e2050018008001c00c0045840a003001000380180088c8140060020007003001171043011804c016007002000f61043011804c016007002000f710420110048014006002000b610420110048014006002000b790420110048014006002000b190420110048014006002000b0d08120d206801480a10c880e0d206801480a10c080a0d206801480a10d08160d002840a1f083280950207be0ca02540a1f0831808df00edc188044f7876a0c40227bc3b505f00fbb61c682e0071da0e2c170038e386c60b205800c8061c60d841640b001900c38c1b182c0061c50d841600308bc43306e03600b80588bc43506c01622e10cc1b00588b443106c01636219c829804d2688ba0e803449822d83780bd9d0c44140020ce061e0a001049907703b00dc06cc485a609604a0058029880b4c128014b5011c08c0070032ca0248114086042004801400600257c049022802400ab24569049004ab4022810800a0025680450218014006ed474107901cba183c80e5c0c1d40e607201a80cc064e8471707503980d4066e8071707501aba11c0c1cc0e40330193a01c5c1cc066ba05a5051027804401ebd05bf051008af316f4144022ba05a7051008adf165413c01eb785a704f007adf165413801cb7859304e0072d315f413801cb2457d04c00633b1934184042,0x106810040f7a0f160ebf0e680e110dad0d490ce50c810c1d0bb90b6d0b210ad50aa30a710a3f0a0d09dc09ab097a0949091808cd08820851082007d407a20770073e070d06db06a906780647060805bd058c054e04db049c046a042b03ec03ba0395033c02f002be0272024001f401c20190015e012c00fa00c80096006400320000) else (if page < 32 then (0x70032018608003401840b00500268124040008b003fc1c00dc06182000c205802b8140041fa0dc06182b4099fe0f9070830c152059f90618284091860a905282181080340165682a414a08604200d29010007f83f41f20ee06e83201860be03f01a00b005002781240117108003fc1fa0e807003701860a904001e00c205802801040111806182d013008604201840aa0410047f83e41e00e006e030c10006c03401840920300100022c00ff06e030c10006102c014009c04c01046013006102a810406a01900453019806c02e014009a044016ff83b81c20c30277e83b01c20c302646013005802b810406e01900446013005802b810406e02000c8023e41860b10244a015006802080dc05e0290047f83e41c20c302c8127a4186071034e182d81500a7e8061823409114086042002e5c10801800bfe021810807ca704200a004f520a7042009fd416a07903afe83b40db4007203501980c8060021010004402100f00700315f03901a80cc064021008a8a07203501980c80420114f40e406a03301900840229381c80d406603201080452503901a80cc064021008af605a01d007803801200557c0b403a00f007002400aae816807401e00e00480154502d00e803c01c009002a7a05a01d007803801200546013008402c011007002400d005001800925046013005801c00680280097b021008802400a0030012ea04201100480140060025b4084022009002800c004b4810804401200500180095f021008802400a0030012ba0420110048014006002564084022009002800c004a5810804401200500180093d021008802400a00300127204201100480140060024cc084022009002800c004958108044012005001800927021008802400a00300124a042011004801400600245c084022009002800c004a483c80f407603a01cc0a4032b083c80f407603a01cc0a4032b883a80f406e03601ac09402ab883980ec06e034019c08c026b883900e806c0340194088024,0x169315fc1571153514ec14bd1467141e1345127911fb114a10bf105b0ff70fbb0f7f0f1b0eaa0e7b0e170dce0d9f0d700d410d120ce30cb40c850c560c270c050b610b0a0ab30a5c0a0509ae0957090008a9085207fb0771070d06b6065f060805b1055a050304ac045503fe03a7035002f902a2024b01f40190012c00c800640000) else (0x2000ff07e83e41d80e106183001600ad043021010007e03e01c40de05702a814009e04d024010808203001600880400120050023fc1f20f0070830c1700b004001e00d004d0248104040008ff06d030c1600af056827813809204702280e206f027ff83f41f20ec07083741860b005401f80e206f02780b3fc1f20f7077030c17c0b005782a011c02eb002000c205802b81540a004f0268082e20ff07e83e41c20c305c02000f006802801340820300104001fe0fd07c83601700b705a81e2000fd07c83d81b00b805a81e2e20ff07e83e41c20c304001a00a004d02480c0040008bb030817c0ae04d021008802400d005001a900ff07c83841860a90340134011fe0f9070830c0adfe0f907803841860b805802000d006002681240820280100022f00ff07e83e41d80e106e830c1600a904001f80f207103781a00c005802781040594008003f41f20ec06e030c1800ad04001f008203901b80c0041fe0fd07c83b01c20dd06182e01600a903f01e00e206f030013c0820390164001fe0fd07703841ba0c305f02f415a07eff07e83e41dc0ec07083741a20be05c02c015e0ad05481f80f002e0167f83f41c20dd06182fc15ffa0e106e830c17409efd07083741b40ba04f0248115fe0f907803b81c20d0064030c17c09f04001f80d006002080e0011d80c305f02f01760b003881bc09e02cd4066032015c0aa05302100e804401e00e0048015fe0fc07c83c01c20c304001a009a041aa03500be05c02c015c0aa0470220053fc1f20c305c02dc15009601f80d804ffe0f00618304083fa0d00618230099e00e006182000d0058028013406002d0106e030c11204c8003fc1fa0f807803841b80c305e028010007903001300920380184001f00f007483841b80c305001a00c0049,0x144e12b211f41143109210080f8a0ecb0e5a0df60d440cba0c490c0d0b420a350969087707ec070706b106680605052d04b0040d0390031202950259021d01930164008b0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2082 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9061 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x1a20010020000000900012000000000515002800000a1a1060001100500040500
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9062 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9062 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9062 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9062 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9062 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9062 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9062 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9062 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9062 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9062 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9062 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9062 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9062 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9062 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9062 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9062 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9062 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9062 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9062 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9062 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9062 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9062 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9062 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9062 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9062 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9062 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9062 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9062 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9062 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9062 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9062 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9062 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 34, refAt (2048+i.val)<9062 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2082) : refAt i<9062 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_16 : i<1024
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
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases he24_28 : i<1792
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9062, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2082) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9062, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2082
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa47068d41056131e039102ad829dc1512034701b0840ac1fae0dd10363825fc176207f1020a81bb420120b2b073f410561cea098f054480e440ab60a7701a380d841fae102b00db80794034e0dd1036382b8c15ca05d1062d8102406be097f05d881fc420160bd105e382e8c173e0997074b838340dae06ef020a818fc0ebe0547044a805941b3e03f7009580e2c11170e0f04b44151e1cea036107eb840ac036e01e500d28069c1ba206c7057182b940ba20c5b04bf82ec40fe208d9045881e5c02560145009b8050c12d20c9b048081e1416ee0b03024781e9c0e820c8b02a3815240e2e0713050c8110410fb0dc3028841e5e06aa035f048a82e9c15ca0ae30457823541c8a019b00b0805a4193604ab003483e341f520a1107bc41056132e040901af82ec4122a0ba7057282b8c115e08d5046c822c416560a0d058881d041ef20c87038b82844142e0a1500b28367c16aa0e5d04a280fe4033e012b05238173c082a019282e8c40ac1ff20e7906e84156e1d2a099707e183f820723102b04c7829dc15ca0ae3054580e440b46055b04c1838d41fc6076301a980d5406c20cc108168316c028e0fd904b48160c18b20a6903ed4156e072205a308088263c1516102b03f88402c14ee0e75057282b8c0ab60a6b0149840e405ee02ef017c80dac0f320ddf06e880d1c06920de5062d81b1c1f860e9501908051c207a07db00cd8394c1bd2089703cb81f5a0ab7039102d184044131e0a8b081581fc414ee0e75057282b8c11b208b102ad828c4144a0a6904808164c0932058d02cb8316c1bd2095707248068c1fae01b70823807940e8a073f00f480d840e12071705978380c068e093307e1816de1a9e050902db82d520b470ae5057183a7412560e7902c983a0a0ab7039108088263c1516102b03f88402c14ee0ae505718156c12f60ff705d981b1c1cf20741039f837a418b60717080d8051c0fb601a101a9806740336034701a4817440b460fc30190840520fb70e75057182b9418b202990023801140052000d04b481e760af60c9a82adc0e442022098f0545840ac0fe2100b053b839d415ca0ae3046c822c403460fd70818806dc068e034900f283f0c1d2a0321019c807bc03ce093304a281e6418b6088b00a380674033605d702dc81f5c0fb6101503cd8156c16e50799857282b8c0b2a058102c9825a419e20c5881c8c4044131e0a8b081581fc414ee0e75052780a5c072209fb051483a7412560e7904bd827dc0346090105bb81b34091e079904c1838d40e260bad01b380dac06c2074903a08078c0dce06f3043e8403c05d9079981c883a7412560e7904bd827dc12020b77073a8068c1452102b052780a5c2022098f0545829dc036e01e301e580be406c2103901a380d241bca0fc3019081e7207230a4f08088263c15160a7705d182e8407220a6b03cc8260c1c6a071305d68196c2062089d85908226612f606c7074241e66202208a10451829ac1cea102b014b8263c151607f10805829dc15ca0ae3081c80bdc05f2036b081683744068e0349062d81b1c113a089f0190805141b3a103d00cd81e64113207d681c8c1fc407220a310534824040d9a104d073a80e4414d209010366837a403460a250518840ac149e029708088263c151607f1053b82b9415c608d900db80794079601e901b080d1c06920de507e180c840676033904a281e7418b6104700a281d140e7e00a1038b81c34164e0b35024883f34090205d30446c13240a49079d819c82514067609010366839d42056029703f882b9415c608d905808409c09220745039f83f34206d039188088263c151607f1053b82e8c1742039104c1838d40e260bad032d840c41646097b036381d0207230391052781fc4111a079d04bd83fdc182f0bb3060b41e7615c60ae5062d805141cea102b014b84044131e0a8b03f88402c14ee08d904588068c206201b701a380d2403ca0fc3074a80c84067201ef049982514033a019b02dc8175c0fae07db080a81e740eea0b7383d6835f41c92071702848223e161a0b548446c293c15c60ae501c88316c028a0e75081580a5c2022098f054581fc420160a770445825ec1fee0e7b05d981b1c0f32074106f481c5c2036088d082280d1a111b0ae30572831641cea035f01a98066c008e004502d1800a4001a001104b4839641935088b84c782a2c2062104701a380d241bca0a0b07e1840f207230e7508158293c052e101104c782a2c0fe2100b053b8236411620e790816825ec1d260e7701b0840a4068e034906f2838d4028a088f07e180c840676033900ce8066c204e094504468222c202a07d703ed81e74072207ad06be80efc0e2e0ddd05aa825a416e604b5039f82c9c0a490a4f880881fc4131e0a770527828c4144a0a290535829a4120206cd06f48405c208210470826c260c209707130824c2eb40e811047837681bcc1fae0e7500d18263c1516102b00db807940436036101068411606920de507e180c8420791041848081b340fe20bc7057282b8c179a08d9039f835f4166a0bb3038b81c340922075107e68382c090110178527829a4120206cd0535828a41462101104c782a2c0fe20a77057282b8c11b2102d058080d840922034701a4837941c6a0fcd07e180c840676033904a28405c0e7e0d7d081bc2c9c0e2e070d0811c385c0901101784c780ce4128a0933019d839e40fe2101d08118407c20421017080a8406a149f101104c782a2c205607f10805829dc1cea091505d382b8c115e08d5081b80d1c06920d3106f2838d41f860e95018b80c840662104104fd83a7412560ff9073c825ec13ee09f304f68068c036e090107cb8307c03c60b770366808dc03de026d017c80a440922048f081c83f34149e0d7d03868410e0e3202848527c3fe406720945049980cec0fe20a77073a81b9c0de6101d0811809842042019d00cd8293c00320a7900bc44106131e0a8b053b84044206e03470190824cc1d2a0fc3071a837940692102b03f88402c1cea091505d382b9415c608af046a841042085) (ReplayFast.packedGroup 2 0xae505718174418b602b704bd81b1c1bd20c5900a180a64008e0029005080674082b002d0806825a2056f098f01c88156c14ee0a8901a380d8406d6097f05d8840ac0fe20e75048a82e9c115e08d5046c822c41fae01b706e8807940d8e01a7020a80b3405da02ad074b80ae4056e1009059582834161e074907bc81c240e2e0a11050a82d540a8f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2cd015c80bb20ba30a89073a82454174e08af046a81c340e320713011380a1406560331067c40ade131e039102ad829dc1512034701b080d5406a6035f08158402c1cea) (ReplayFast.packedGroup 0 0x384c1d040e92))))
def a0 : List (Nat × Nat) := [(347,0xff07c83c01c20c305c02c01000680278104040008), (456,0x1fe0f907803841860b004001a009a041), (522,0x3fc1f20c305c02a00ae03f01b009c032017), (675,0x17605a021008803c01c009002800c004), (685,0xe106181c40da04c), (721,0xf9070830c172009), (731,0x3f41d80da05802b414809e049023011402c), (744,0xab05381fe0e106f830c0e206402c015c09e04600b003800c004), (900,0x2c010007083781b00d005002000b005702a814009e020), (971,0xb8830c1800ad054023010007d03401900a004f02601040700300160080010004), (972,0x11807c830c1720a902c015c040008), (974,0x1f20b905b8218108034), (1005,0x11807c830c17209802b80e0040008), (1086,0x6d02f01600af056829013c09c049023011402c), (1093,0x10007f83e41e80d806182e00f0036), (1094,0x7702f816e0b0057823805c027), (1095,0x3681740ad04f024811a08a), (1100,0x1f20e1068030c110048), (1102,0x1f20e1068030c11e048), (1547,0x4001f20e106e0324140060), (2065,0xff07703581600af054827812e092047021805c016), (2080,0xff07c83c01c20dc06182e01500a003c01a00c0018), (2081,0x2ac0ff070837c1ac05802b814808c016), (2084,0x4001c20de06c033c140060), (2085,0x4001fe0e106c033c140060)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d905728246415c602b7063082a3c14d60a77009b825fc03be097b05d78099406d6034707118265c20120b2907e88228e0c5e0e848132c25fc12f60baf046c82b9412320ae30630839d4059e02b90132840141ffa0e8501e8c1adc131101df809b825fc131e08d905728246415c602b7063082a3c14d6100b053b839d4122a0ba7045782354053a089b016780bbc07a202f901b580d1c06920d3104518077c132e07ed07e1822841be60331037181bf40e4e0baf03678188c0d6e1009062c83f9c13120a0d05888326c1d2201b707bb8321c0eea096900f2828440632078500d381ea4183e01490527c0dbc077f039901df4077e131e08d905728246415c60c610547829dc06d6034901a380be405e202f7073a80a7414d60e23073e8366403ba01df06e782cbc197e01a70110806e413120f77035d8225418b20e210517c04b412d108a384c78236415ca0919057180adc18c20a8f053b829ac026e089b016780dac06920347017c80bc405ee0e75014e825fc2016071d04cb81fb41f860df3037181bf411420c1d019d80ce40e4e094505d78402410f60b2b058f8316c0256078502e981f940fd60525071e8050c1cb508a184bf82e8c1742098305d481d941ce210088393c1fb4131e0349046c822c4183a033b019c83fc41b560944838ec263c06d6034901a380be41cea091505d382b9415c608af046a8236411620ba505d08388c1cfa031d06cc8077403be0dcf059382cbc12660cbf00d38088403720989019c83ddc0f0606ab038e81c9c128a0fab0521840fa113708d905728246415c60c61073a80ad40572099707f5808261f860df2809bc263c11b20ae5048c82b8c056e0c610547829ac20160a77073a80acc059e02f7017780bc406d6034701a4834c40646031b01908265c126607ed0104825ec026e06cf035b818bc18b20fe704c483f4419360e9103ba816cc12d2050903c28127c095607a9062d80524013d013784bd824cc14d60a77073a82b9415c60ba105cf836740e9e0c5b009b8379c0c560c5907f382ca402860c9b07228224e0b660e3a809bc2b8c15ca0c5b03f6829dc164e0bab065f80cec06720945009581e140ba60525009b8396a02570945057182b9418b6096907e9804ac0c3f0525014fc175c0339029384bd81fb412660a6b073a82b9415c6029f015180a4c05420d9d04c4824040e9e078307048379c18b607a704b482cbc0eea012b04ab839241c99039180b1814220413031b04cb81fb40642093301918236415ca091905718318414d60a8f073a80acc059e02f9017782f4411620ba305d08068c053a0fff00f2808240c3e06cf031181adc18b20fe704c48326c036e0e9103ba816cc13060969072b81d940f0a065903d482c7c163a050b0449813f2041308d905728246415c60c610547829ac1cea02b3016780be4053a01a300f282b0c1ffe031b04cb81fb41d460ec7076283b0c06420317019180bc405ee0a77048a82e9c115e08d5045882e8c173e0f450104826240f060dfd039081c740e4e0cbf019d80ce4043a022100dc825141eee0a0507c78307c07220f6107af83d6410f608a107048226c1fa60b2305b7836a40a4908a1857182b9418b60945017880bbc122a0c5900a18363401420d4d04b44226e15c60ae5062d824cc14ee0bd5046c824641c120b0304b483a9c02560ea900508067403360f53079b8043c030605b9075883d34202a053a843dc2e84173e07ab83a782c140c59039183c18236415ca09190571831841cea029d03f682ce4166a0621067681eac06de089b03ba8325412ae000d043d8123c120102098561839d4034607ed017882454174e0ae50571822bc11aa0ba305d282e84173e01b700dd8260c17560765032c82c8c16420a19058e83a9c0c5a0f77066083aa40e9e0a05010483cdc18b60c1f075883f64046e0f4904b483d9c0f0a0f5d07ab83d44026f013700a2840cc193502cf846c82b9412320ae30630839d41cce02a3074340ade2016098f053b839d415ca0ae3046c81fc42056039104bf82ec40ab602b702d180d3c06c202cf0518828bc14d60a690445824040e1a0713024c816340b060d0f065f837a40e7e095704b4806dc1fae06ef07008077c1bd60c13063440d3e131e034701a782a2405a3098303b283f8a059f05a3081580d4c059e0ff903cc40b3e06a6035f057282b8c18b6014703ed8066c0b1a095707248392c02c201630499832b4132d02b784c780e440ab6097f05d8840ac0fe2100b053b839d4122a0ba704578235411b208b105d182e84173e02b704c183f8c0e260763032d81d9416460b21050c82c7c1636034f08048190406d60997074b81b5c0dde0b55052382264151a0fd7044580b3c144609f704f9827b4120206cd024781d0405da02d101658346c02d20015062f4222e14d60a6903a081b34120102cf81b080d5406d6040901af83de412fe0bb105cf82e8c0c8206d70458823640dde0b5505238402415ca0ae30660840ac0fe20fd7045081d0405da02cf016880b2c11160e79062d838741fb2096903c2817340fd20b9b02b84222e132e0e75048a82e9c115e08d500ee8077c034e01bb044a8346c14a603f700cf80de4071601230445422861fae097f05d882e7c17460641036b822c411b206ef05aa84024132e102b073a82b9415c606cd035981b1c18b20e3900ee8077c034e01bb044a804b402720969064d8227e0f0a089782e683952112b091505d3822bc11aa019b06cf805a41f5502b784c780e440ab6097f05d8840ac0fe20a77073a82454174e0ae304578235411b208b1054480d1c06ca036101b480adc14620a29050f829ac14c60a67053483a04120206d7037781b341bd2074107eb806dc0e2e070d038c81c4c03ca0deb05aa8089c034a0491052380cac06620fcd080980a120e130235068b40ade131e039102ad829dc1512034701b480d8406d6036504bf82ec4205607f1073a82b8c056e09fb050e83a7412560ff9073c825ec1ac609f704f9806dc120201e305bb81b34092201a507e6817440e11) (ReplayFast.packedGroup 2 0xc380618066a16e7013704c78236415ca0919057180adc18c20a8f05358402c14ee0e75015980b3c05ee02ef017880dac068e0349019180c6c06420997006d82dbe0b26058b07f64299e1fce0956806dc24cc15ca0ae3062d8051c033a019b0050839140b7200db04a281d9c0bae01df028482c7c02560a63872d8149203bf04ab0724404de131e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa8f053b829ac16e6089b016780dac06920347017c80bc405ee0e75014e825fc026e100b038e8265c11420fc306f981b8c0dfa072705d7821ec18b600db00a38304e013e) (ReplayFast.packedGroup 0 0xdb857180adc18c2))))
def a1 : List (Nat × Nat) := [(97,0x2800c004001b408203801800b404a020), (109,0x3fc1f20f006c030c1600a204902181000710340124082008), (149,0x2800ff077030c1800b605802a011c08002080c005c020), (155,0x1fe0f9078030c1700b004001a0082008), (239,0xc305682a014a025), (260,0xfd06e030c0da04c), (306,0x2c00ff07c83801860800280130090020), (329,0xa003fc1fa0f9076030c1800b805802000c2059024010406002c), (335,0x2800ff06002fc15e08002080e0060020), (347,0xff07c83c01c20c305802000d0041), (359,0x16007f83e41c00c304001700a0020), (360,0xff070830c0de04e), (423,0x17007f83c01c20c304001b00d0030), (456,0xec05802b414808c02080f406a02c), (479,0x17804001e40e807303401600ae038), (488,0xf906c8324186056), (783,0x2800ff07703001600af053023810004101c00c005c020), (900,0xe406a03301900ae055029810807402200f007002400a), (981,0x3e41b00d006483181880a9), (1085,0x1f20d806803241860a9), (1093,0x10007c83841bc0d00618280082021), (1097,0x7e83b016a0b00568230058025), (1098,0x2800c3060023010007d0260104070030010003400c004), (1099,0x7f83d81760b805b82d412c036), (1101,0xff07c83c01c00c304001a00ba04c02480c0040008), (1103,0x7f83e41760b805b82d412c036), (1104,0x1fe0fd06181bc09c04c), (1105,0x3e41d20d0064830c110048), (1303,0xc305b0104072019), (1319,0x17804001e40e606802c015c0aa038), (1329,0x128077030c17c0b705802bc11c06801c00c005c008), (1331,0x11806182d013006102a8104032008), (1463,0x4601f20c305c82a410c0840308154082008), (1465,0x1fe0f9078030c1600800340134082008), (1545,0x28012806002a010006d034010407003001680a4040008)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x945038e81cd60e5a0e0b070b81d420e5b0e7504b481c9c025a0029002881bfc002204968393c2b8c09220fcd037f41c76131a070d03c1835f4203a07e4837fc25a41c02027f06fd81a860f0e07e4832fc263c003a043504cb810dc0fe60bc705e680c8c06420933031c81dd4056e075103d0418e60872098d0815810d4132e043703f9839d412ae0499009c8003400a20029031c825a20933095704c6839d415ca0ae3046c81244091e0fcd000c812641afa07170386812040c73078503d381dcc0c5f0777012d412661cea0957000c82b8c0de20d87065340ade0b660e30806dc39d415c60e8b04ab400d6046e03a901404007601b609fb000e825fc05260137001a40a4e12f60e8d05d78228a006b001d04bf8036c143a098f046c82b9412320ae3015b83184151e0a6b053b839d4122a0ba7045782354053a09f904fb827cc13da092b048083e64052606cf035d82624006a02ad017c80c0406d6034701a4834c41cfa0997045083f0c201202cd00db80cc41be60b1f00f181bfc034a0e19060f825a40897023701d480a1a055b08d905728246415c60c61073a80b3c045b02b907fe400d6131208d905728246415c60c61073a80a7412fe098f0547829ac14ee0ba7045782e8c164e0ba9065f80b34036e02eb017e80c0406d6022d0698807fc055a0235070c80a14050e003504b440a4e003a097f022582ebc0525044b84c7829dc11b20ae5048c82b8c056e0c610547829ac003a0e75014e80bc406d60d3101a480d1c060200db04fb8240413f2092b04f6827cc12fe09fb048a82e9c115e08d5073e8265c0fda08a107e18402402560c1d019880cec06720df3059582c7c161e0b1104a281bfc09220c87070c83f3406320969060f8112c051301b7011b80a2205e308d905728246415c60c61073a80b3c05d602b9009583fa2052700db04f9822bc122a08d505d3827b41f3209f70480827e4125608d905728246415c602b70630839d4053a001d04bf8287413f6098f0547829ac14ee0b39059382ea40922048f065f83f34025602eb017e80be40602036b01a380d241a620c1d019880cec06720945014981fb41f860df3037f81bf41c32096901788112e13120ded03c1837fa05e30ae50571832fc115e0915046a82e9c1f320e7505d1806dc03c6022d00d2807fc183e02350144c0ea405110293846c82b9412320ae30630832fc02560a8f073a82e9c115e0ba304cb80ad41bde067705ad81c1416a60a4906f6807fc04cb01b70116404ae059a02d504c481e0c1bf9001d806d827ec131e08d905728246415c602b7063082a3c14d6100b053b839d4122a0ba7045782354056602cf017b80c0406d6034701a4834c4062e001d009b825ec025602a303cf812640d6e0e5f062c82624164e0bab04fa827bc13d20cbf049580cc41c3202cd060f825a4046e002901d480a0a0257013704bd827ec14ee0ae5057182e84173e0d9d031581d3c164e0bab062d832fc13ea033b019c824040b06012a809bc27e413ee092b02c982402003b098f046c82b9412320ae3015b83184151e0a770535839d4056602cf01b580d1c06420933018d8265c062e0323069880d2405ea02f7006d827ec2016091505d3822bc11aa001d04bd80a4c026e06cf031781adc18b20e5f04c4827d413de09e9059382eac125604eb06c7832fc1f8e049f01988386412ae0c1f04b4804e4044700ef001480ea402390137800e83fdc12f6098f046c82b9412320ae3015b83184151e0a770535839d4056602cf01b580d1c0636099703f680d2405ee00db04fd8402c17420b9f06ce818ac0e9e0b2705d58316c197e09f5060e80cec06720901024882514025605d303c28382408de046503f281fac059a07ad039a40076131e08d905728246415c602b7063082a3c14ee0a6b073a80acc059e036b01a380c841266031b04cb80c5c1a620349017c80bfc01b6091505d3822bc11aa01a3014e827e413ee09f304f6824ac12020137036781aec0d8a01e304c482b0c183e023701308098c0eee001d064d8071e08960e28809bc036c13f2092b04f6827cc11b20ae5048c82b8c056e0c61073a80a740346098f0547829dc14d602b3016780dac068e031b04cb81fb41d460ec7076280c8412660317069880d24143a09fb051182454174e08af046a82f5417420b9f009b807540e9e087b079e8363c16720b27059782eac1e86049f0797832fc1d7e0957075580cc41c320f5b079c8307c12d20f590759803bc1d6e053f07a7404de01b609f304578245411aa0ba704f6833d413ee0901046c82b9412320ae3015b831841cea029d00d18263c151e0a77053580acc059e036b01a380c6c132e07ed019080c5c06460d3101a480c0405f202fb017f827ec14460ba305d08078c15860c1f009b80994130601c703b28369c046e0659039681c840e560b23024883f340902028303c28088a04cb0e7500d1824cc17460b9f019c806dc043a0945010982c440c8606fd06f6816840b9e1014809bc036c13da08af046a827cc131e0a77046c82b9412320ae3015b83184151e0a6b073a80acc059e036b069882e9c122a0347018b80d24034602f9014e8078c15860c1f067a827dc120209f9049580c6c132e07ed0190824cc06460301017f80bdc143a09fb05118402c17460ba1059c82c9c165e0491079783f341d560f39075983d2c026e098300e381d941b4e0237035081cb4050607870111c0e6415aa07a703b98098a026f0b27075183b1c1d8a0ec304cb839d411b20ae5048c82b8c18c202b304c782a3c14d60a7705d182e7c0446021d070c8197c12d20639081283d1c1ea60ebf07af83d6201b7098f046c82b9412320ae3015b83184151e0a6b053b804dc16e6097f006d825ec04ca0baf01b580d1c1c460997080482ca41fa2079f07424036e16e6013704c78236415ca0919057180adc18c20a8f05358402c14ee0e75014e8226c059e02f7017780bc401b60499062c83f9c02960047064d806740af6058b04b48316c028f011500504036e131e08d905728246401b5) (ReplayFast.packedGroup 2 0x491082083f342045089b81a681e9e040e022e83cfc39d415ca0ae3062c81d3c1936077503d381e141fba096883a7c04e419fd065f84c7800740872098d081582b9415c60bad065f806dc1fae0a8d06ef80a440436026d00f382ecc17620b35059782c9c16720e7500d1810d4132e0433021b81fcc14ee0bc705e68197c042a0d43010f80cec0672))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb35059382ce4086a09970219810dc0fe60a77073a82f1c179a079f032f80af41afa070d038c8226c06760339039a8251211470945059a82c9c1672098d057282b8c11b2) (ReplayFast.packedGroup 0 0xcbf029101198079c1766))))
def a2 : List (Nat × Nat) := [(14,0x7f83e41e00c305802000d0041), (26,0x15606b01cc0b005702a811806e016), (109,0xd406182d0138095), (149,0x3fc1f20d806181840be04f), (155,0xf906182e4092009), (163,0x2500a803400fc07003701800a402e008), (227,0xfd07a02e016a0ad0548264068015), (273,0x13605b01cc0ae03801b80d404c019), (278,0xb003fc1c00c304001840ba05802b81540a0020), (306,0x14e06701780ae050027812809200e), (324,0x2ac07302f01600ae055027812406e016), (329,0xf9066830c110048), (342,0x2c00ff07c838018608002c015c0a0020), (347,0x7e83b016a0b005682a411802c), (376,0x5801fe0f9070036018608002c0140098020), (549,0x15606b01cc0bc05802b815408c037), (588,0xaa04001fe0fd07c83601860b805a028013208803c01c40da06002e0160088018), (791,0x2a80fd07c83d41a805c02c0154088014), (796,0xaa04601fe0f906c030c1700b4050026411008103881b40b80580220104040008), (815,0x2e014907f83e41e00e106c034419c0c305c02c010207103401800b0057028013c09a0490230104040008), (848,0x8003fc1f20ee06f02f80fc077), (895,0xab04001fe0f907703581860b604c825c0fc05e02c015c08c016), (910,0x4001fe0fd07c83b81b00d706182bc0fc060), (915,0x5582000ff07c83b81b00d606182e016c0a004c82200fc05e02c015c08c018), (918,0x2ac11808003fc1f20ee06c03581860b805b028013208803f01780b00570230104040008), (935,0x11804c01600aa04101a8080032008), (975,0x4602000ff07e83e41b00c305c02600f005802b8104040008), (979,0x29c0ce03701b40bc05d028013c09a046), (1105,0x1fe0f907803b81b80d806b03441860b80580278132078034018005c018)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3530445814140f320c5907058160e1fbe09688201c24ac1cea0e7b081580a540fe20ae505718100c03ce0505062c829a41fbe07990705825a20a0b09970495839d415ca0ae302c982c040f420d8f01c58338c07ee093300b083fca003b0997073a839ec0346092b073c80a5415ca0ae3059a82ec4175a0cbf00db80784080601e7010d80834144a0a0b03cc824cc0f420d8f01c58127c1b0203f6800cc263c14ee0e75057282b8c11b20ba305cf8246400320b3b059683f6c151a001d0630810e414d6050504bf840240c820997015c839f40af70ca50167414161fb60e75046c82b9412320ae3063080a74131e0a8d059282cec17460ba101598401c059e093301b582e0406920cc100d2c0cf406720dd6800ec263c00320fdb054682cb41676100b053b839d417a20bc7057282b8c17460b9f081583f5c07c601b7000e825fc0ab61009031f81904132e075f037281b5c0dde043505c082e1c0a0a034f06608387418b6035501b083a741ba206ff07ec81b1c034e01a504b481e140b1a090102c1815ea0b1b0ae305728316c14d2014303cb415ee12d20b33059b8236411620c2d02488036c08ca0b5501a6c14c403d305cd02b8400762056001907ed80f8c036e0fd703f88263c151a0a77073a82f1c15ca0ae305e68068c003a06ff00f380d840b1a06bf036681b1c18b209f7053481d3c1fbe0c9b04b481dd40f0a057b00f480ce4128a0b8305c081d44190e07a90190810dc068d01e984c7829dc178e0bcd01a480d34086e043500f481c760ea207a8837fc079403c60e9d0373c39e41255058d81f182cec166e098f053b82b9415c6021b01b0816340672094505c08321c06420a0b01a3810e40b9f073f02cbc1bb40de6020c82c6c0d84046603e3059d82cdc131e0a77057282b8c0692034d021c80c840e820933038c81c4c17020227029fc285c198103e3859282cec1306071306dd40076131e0997021a840420033098f053b82b9415c6001d03f9810dc08660435021c8265c131a102b000c825ec1fee0bb30363839e40e82073f044c837a418b60717038981bb413f60b210594831640286101b065f8327c0f5e0a8901f18124c01520353072280b4406990493873a82b8c15ca0c59014c829a40fb6079e81f1c0cec0672094502e7840ec0fd502d1819180c84126601df06a740066131e001d021c826342056043504cb810cc0fe60a77057282b8c151a0fd7000c81b340d8e0c5904fb80b4412fe055b05d881bb420120b2b058781d0c1cda071303d7832fc036e0e8106a18079c0676033907ef8251412d205d301a0c1e140fd502d1857182b94131e001d021c82634003206cd062c829a413ee06c7035981afc1fae0a8d0815810d4132e043703f9829dc1cea0bc705e68359403ce036103a78326c0eea0fdf04b481e140af607a903a8807a4069a02bd816880a2612d2033b019c825141c2e05d3025a82c641c72056a80f4c2b8c15ca0c9b062c8265c1cea08d9019080664126606f10664838a203330997019180c840fae05b3049940066131e001d021c82634086a099703f98006412fe0bb100a5c1bb420120b2b039f40066131e001d021c826341fae0a8d081581fcc1cea0ae505718068c033205a3000c8316414d2014b03ed8079c1bbe0734800cc263c003a043904c6806640b460e7500d183f5c151a102b021a8265c0fe60ae5057182f5411b2091905bb8164c0b1a059702c18316c12ae0969000c81d040e7e071703898406c197e07af00db8079403d20e0306c5824cc128a04f302d08407403db0c490078814fa0033019902c98160c1fa6096902c68392412ae0ae305728316c0b2e098f000e810e4131a0b7702d183f5c151a102b021a8265c086607f3053b839d4122a0ba7045782354164e0b2f059a82eb417660ddf065f807a4052201b700508391418720e0306c5801dc00f2005f04a2800641a86032b019d8307c0e3a0525011b80ea4050e101d00f5c1c641af900198499822bc122a08d505d383e9c052201eb00f6825a412ae0997073a82b8c17aa0323018881424183e05b9011b80ea406ea00ef07c4804240f62000d000c8124c1f9a0289008f80b5c02fa03e280ccc263c003a043904c6810d4132e0433021b81fcc14ee0ae505718236403320a2304fd828741d3a09f704958240416ee0491024783f34057a0741039f81c5c0e1a06f1037381204206a00da815ec2b8c1202098d05bb812441f9a0e79073a8068c1fae098f0546840ac0fe60ae5059382ec4175a0cbf00db8078c04360291015e80d04067603390108825141c2e021f038e81bfa057b098d073c8263c151a0e7500d183f5c20560ae5057182eb4197e01b700f180d840466026d05978240416ee034d011580c8c06420207049980adc09310199873a8068c131e001d021c826341fae0a8d0815810d4132e043703f982b9415c60199015e8316414d2079f00f381cd603ca01b704c181c4c0cbf0dbb031cc2c8c0e8102bd80cc839d40346098f000e810e4131a0fd70546840ac086a0997021981fcc15ca0ae305bb81d040e7e0717038681c640e2606ed015e8406c197e07af00db8079403ce021b0148818e40682033b019c80834128a0a25050584074126607eb070a81e141642072c831cc39d40346098f0546800740872098d07eb840ac15ca0ae303f98066416ee07410389832fc036e01e501b0808cc04da01e7021a8265c0e7e0717080d80af40e320a7701a68089c06460321050f8285c12660945072b8168409e60775028582ca40c710199873a8068c131e001d021c826341fae0a8d0815810d4132e0433021b81fcc14ee0ae5057182ce4165e0b3505d882eb41bbe0cbf01368086c046601e901b08197c144a0a1f00cc829a41202073501a080cec0672020d04a280af40e3a0d7d038b8228a0e6b090104c6840ac15ca0ae3065f806dc1cea01a307eb8263c151a034d011580c8c064202070499812640b6602b70284812ac1c89065f84c7800740872098d081582b9415c60bad065f806dc1fae0a8d06ef80d840cbd) (ReplayFast.packedGroup 2 0x91505d3822bc11aa01b700dd8260c1fc6071305d681d941b76034b0591828641636036b03a081d241116101b015980bb4205e0f788282c281408070a09068d400761cea098f000c83f541cf601a30185824ac1cf20a8d0183840ac052a07f1053b82b9415c60997074b810d41d2a001d020180784036e098307f181c4c0eca0dbb01a582c8c0812))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7f102c981e8c0f06058d0512829a40422021f039341636205607f1073a840e40e5a0719010f81d140de602148176c263c00320fd5073d82a341cea102b014a81fc414ee) (ReplayFast.packedGroup 0 0x21f881580a5403c20291017c8086c03ce))))
def a3 : List (Nat × Nat) := [(12,0x1fe0f9078030c0d0041), (14,0x3fc1f80f907803841b00c30580134082008), (165,0x10007e83841b00d0066830c0c004c), (204,0x10007a03701860b503e01c40da04d), (210,0x68032818c0c304701c40de02f), (244,0x7f83d81760b805b82c814c036), (245,0x4001fe0e106e03600c005f), (246,0x7d03c817c0bc05d82d81680aa051024806e035), (271,0xff07e83e41dc0e807083601980c806182d81520a004c822010007e03c01bc0d8055028013c09a0490230110082008), (324,0x7f83d81ac0c305c02c015209803881bc09e036), (350,0x7f83d81c20d606182e01600a904c01c40de036), (360,0xc305d82c015008c03881b409a025), (374,0xff07e83e41e00e106c030c10006c026811c082008), (416,0x8003fc1f40f907702f816e07e), (422,0x7f83d81760b805b82d414c036), (497,0xff070830c16204e), (513,0x16809a04201d008803c012006802800c004), (585,0x11808003fc1fa0f906c030c13007802b8104070008), (642,0xb404d02100e804401e0090034014006), (671,0xae043021009e00f), (701,0xff07c83c01c00c304001c40d806802e0140060020), (705,0x11806182d813005802b8104032008), (715,0x14c07e83841ba06c028013408800c), (743,0x14c08003f41c20d806802800d8060028013408800c), (796,0x4001c20de06c034011e060), (815,0x8003841bc0d8068030c0c004e), (883,0xf90708324186028), (910,0x8003e41ec0f407803981c80c805c02a00f0068)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe75081580a540fe20a77048a82f1c174e0ae50571822bc11aa014b03668316414d2016901a1810d408720997080481bb416560a0d059482c3c1622074307368321c0e320713052381ebc197e01b7010c8255c1a0e074f00ae8363c019e023107ba803240f3600c701178285c142207dd003282b4c016f0f9105c8802da043307750105c167c0fb90169857182b94029606cd062c829a4003a097f05d88263c00320fd5073d80c2c12560e75081580a5420160a77010582b8c15ca014b03668316414d206b3000e825fc1762098f02ad800641faa0e7b0185824ac151a0307073a840ac052a07f1053b82f1c02d21009050682ca416220d8f06838351c0f0a078704b483f7c0052028f01a983dd4069608a100db8089404fd0169857182b94029606cd062c829a4003a097f05d88263c0ab6001907ea839ec0616092b0546839d420560295053b82f44178e0ba305cf805a413060fe3038981d941b76034b059082c7c06a60d8f031f81d3c1fe6075e80b4c3a5c132e0ae305728052c0d9a0c59053481acc131e001d02ad800641faa0e7b0185824ac1cf20303018282a34060e0e75081580a540fe2100b053b806dc02d2096903c281ea40512038b01a580d7c0812035301ac80d8407ee01e100758069c1b1e04ef059483f1c096a0cc106d98285c032e0f790023800941129016980db82b8c15ca0c590534825fc131e0a8d073a80a5414ee091505d3822bc11aa0fdf0096800a4034201e7014780d4c1b3e00350091807840696093300b48069c06560b1107128307c02fb0a1107ba4052e003a097f05d881fc4131e017d021a810e40296099680bec007412fe0bb104c7800641faa0e7b0185824ac060e0e75081580a5420160a77057282b8c0b1a0165062c829a402fa020b82c5816040b2a079904ab825a403420e4b0091824cc02c20b110103c4024132d017d857182b9418b20a6908158263c00320fd5073d806dc003a055b018180c14151a0307073a80a540fe2100b053b82454174e08af046a81e8c1c16078303c3825a41fbe012d001480684051e035300ce800d404fe012301a5805f4030202d7011280cac1a2e017f852983dd202cb001d04bf82ec4131e001907ea839ec0616092b018381fc4178e0ae505718164c16020d8f03d0805942012077505888341a02cb098f000c83f541cf603070185824ac0b260e0b04b481fc40f46078303d082c0416ee102b00db8007412fe0bb102ad82a341cea02950805829dc132e0e9701c5803ac07ee04010202810240696033b01998048c14d2088b038c81c9a0247019b00918067a01d70ae505718058402ca0ff4800ec263c00320fd5073d80c2c12560e79054680c1c0fe20a77073a82f1c15ca0ae300d180074166e0b3b059980f8c17060b8706608321c06720a170505803ac0b4609f7048081b34091e049103d08382c12d20de302a48341a01d7102b00db839d4052a07f100f0808cc1ce6088b038c802e60e260226800ec39d4131e001907ea839ec0346030b0495839e4151a0307081580a540fe20a77057282b8c003a06cd03598316413ee0a69005c8078403ce036103a783f7c0f320c9b04b481e141a8e0997021a83a54057a034a805cc2b8c15ca001d03668316414d2098f000c83f541cf609f7035f839d40346030b049580c0c060a0a8d081580a540fe20a77048a82e9c115e08d505d182e84036e01bb04c183f8c0e260bad032d81d940ec60b23059082864163e0b1b06608081c0416034b0219810d40872099703a181bb40de6101b052381ebc04d60969074783f7c02fe0d950075808641eea00e503ca8085414160a05056981fa41f220b95005c409ae0f0a026182e681fa204170ae305728316414d20a77073a82454174e08af046a83a540646031101908265c126602b704ab81d3c001a026b07ba8281404160c1f010dc08dc04c10207850c82c8415c60ae5062c829a412560e7501a983de40e9e07990505836b41935001d84c7800641faa0e7b018580c1c0fe20e75057282b8c11b2001d04fd8168c13ee07a103d18382c1b1e090103c182ddc091e0491033d815241f9a00db05a481202003b0e7504c7800641faa0e7b00d180c2c12560e79054680c1c2056029503f882f1c15ca0ae3000e8081c068603450219810e4043e01b700f08079c0436023301488124c16ee0593058081e840f460e0b06c7813ac0ee6077503c1825a41a0e026d039f81d040de20e01006d8125a04db0e8f03c182ddc0fe2021f081582eb404da0499038c8089c143e072c824cc1d14203a07c103f3409b617620b2f03f08145c0e8a06f303e781f4c041a0a0b02854087e1306071305d68197a040f001d073a8263c00320fd5073d8068c0616092b073c82a34060e102b014a81fc42016021f019f81634036e01e100f78079c04da0233017c80a4409260b7702c982c040f4207a30705813ac0eea078304b48255c024e0207024c829a4111606c78700812420933096903c182ddc205607f1073a840e41bb60741038c81f840e59020784ab825a4024e07f108158124c1602059305bb80c8406460bad03638287c14d60a6901158081c093106c7859783a3c12d207f108158124c1602059305bb824cc14ee0e75081c83684033a019b06ed8175c0b72050b028b81cb4203e01ea82c6c24ac1cea0e7b081580a540fe20ae505718260c1fc6071305d681d8c1b760cc105918222c05da079902c08165403420da104b440bb613060bad0389836ec16420fe303b1824ac1c160e8f02754087e003a0e7504c7800641faa0e7b00d180c2c12560e79054680c1c2056029503f8829dc05da01e100f380d840696049302c982c041c1604eb074781d9c1fc60339019981634043d0493857282b8c18b204930534816540f3d021f849581fc4178e0ae5057182e8c173e0b7702c982c040f420e0b06c781dd4043e0d07037682c440eba064282c6c25141cf20e75073d8068c2056029500f08079c15ca0ae3059c82c9c166a0bb1070b825a4043e0fdf062c4087e1cf20e75073d8068c043d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa0b072140076131e001907ea82f44178e0ba305cf839ec0616092b000e825fc0ab60bb1003282cb4170e014b88048033e0ebe063e8032c007412fe0bb104c7800641faa0e7b018580c1c0fe2006504fd8168c13ee090105bb81b3405da07a307058124402ca078304b483804087207408032c007412fe0bb104c78156c00320fd5073d80c2c151a) (ReplayFast.packedGroup 1 0xb2c3ddc128a078305028385c183e096901b9804b41b1a03ff03578057615b602628032c265c12560e75057282b8c1b1e00eb01fb8048c07120969064d8127c190e))))
def a4 : List (Nat × Nat) := [(14,0x1fe0f90780384186041), (50,0x5f028012c07e03a01860c005c02c011008003781b00b804d02080c0050020), (91,0x5e82ec0d404201d00b8056022009002800c004), (92,0x29c0ff070837c0dc05e028013c08c00e), (103,0x7e03c01d40e406803341940c405602300d804c), (117,0x1860a905281f408203d), (145,0xa0030010004101e00dc060020), (165,0x7803a81c80d006683281880c305602300d804c), (174,0x15406a01ec0e807302e01600aa044), (178,0x5f02c215408c03fc1f80f9077035c1860b0054826011c08003e81b00d406603201840b805802a814009a044021010406002e01100800320120070028010006), (190,0x8c814009e0300100030010007), (191,0x8c814007a030010007401c008), (259,0xd006182300f804c), (261,0x8003f41f40f406e02ec16a07c), (268,0x8003f41f40f906e02ec16a07c), (269,0x15406a01cc0b805802b8154088014), (271,0x4001fe0e106c030c0c004e), (304,0x8003fc1f40f606f02ec16e07e), (309,0x8003fc1f40f906f02ec16e07e), (588,0x10007f83f41ea0ee07083781b00c305782800fc060), (867,0x37c1b00d606182e016c0a004c822006e018)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1f016a80f740fc5006584958263c11b20ae5048c82b8c003a0c610547829ac0872100b073a80194018a058b02c98165402d20957062c8068405de02a107258399c126602b9015983fea018b098f000c8007412560065009681fb411b20ae5048c82b8c18c20a8f0535810e41faa100b073a8363c09d600d707e18031418b202a1007c825fc1be602b9016780bbc1fce0c9b009580a4c060e0d468095c2b8c15ca012b062c403e615c60ae5062c8236412320c610547829ac08720e75015980c84059e093301778127c14cd00c587e180cfc1562012d03f68236415ca0919057183184151e0a6b021c83f5414ee0e7505e380a24060e0303007c825fc1be602b9016780bf419b60989006281e14096a0d4706608341c1622100905d4832fc036e01278166836f2018b02f704bf83f0c1be606fd03718074415c60fc703f6829ac178e0ae5046c822c417460ba104b483a3c024603f5006281d8c163a0ba9032e8325c0e560c87068382d5402ce07750708403160fda0cdb04c4807441cea0289014e82b9415c60cbf0136806dc034e0ae50571832fc07ea0301017e83f0c0fda0e75048a82f1c174e08af046a82e8c059a027b011783e641f460acb00ff80c9c183e0235006280ea41a0e028703c18351a01f308d905728246415c60c61073a80a24053a0fc303f682a3c14d60439053b8245417a20bc705d3822bc179a08d5015980c44064201a3016783c7c126602ff017c82744093e04a307738255c1dca0ee1076e8005c01f2078503d481e8c0d0e0777035d81b3c04c6098901478078201f308d905728246415c60c61053580b3c05f202f7073a80a24053a0fc703f682e8c1742096907478048c024e015700b180674030201bb007c808cc1306076306cd406ee05f20933073a80a24053a0915057282b8c115e08d5046c822c417460ba1048c82ce4165e026d02858260c09e6051705d58369c1df601e1039081cac139a09890767806ec1e260f0d07964005e1cea0ae3000b80a56140a0f6c8096c1fb411b20ae5048c82b8c18c20a8f0535810e41faa0e75059a82ca4160a0b010804825ec18b202b3018380a74059e02ef07f38326c1a8e012b83c181e1401df058304c44035e00ca07ed04958263c11b20ae5048c82b8c003a0c610547829ac0872001907ea829dc1cea0d8f027583f1c01ae097f014980c1c053a00ef01a58228406720333019580cec128a04b504b48074402560c590096833bc1312078306d88351c0e52095701758060e05de0fe68095c236415ca09190571831841cea097f014980a7406060305018382a3c14d6043907ea804ac030501d1859582ce42011012b818080bbc12d20e75014e82454174e0ae504578235404da01d100d3804ac0d7609890166809ec0523044b060f409ee1422002f801783dc202570a6b03d1804ac0f06072d04c44060e11b20ae5048c82b8c18c20a8f017883734022306bb04c4403be11b20ae5048c82b8c18c20a6b073a80dac1fde02b907334035e0fda098f046c82b9412320ae3000e83184151e0a6b021c8006420160a77073a82f44178e0bd5015980b3c05ee02ef017980dac069601830077831641fce02a1064d81dd4093e04a706438282c1eee00c70065816d401ae0cbd04a281ebc096a096900968011c033a00450088800440a7605508077c2afc11b20ae5048c82b8c18c20439053582a3c1cea02b3016780be405ee0fc703f683f5414ee0ba305d080a24060e0305014e8068c052209690747803bc02460767007c808cc1b360982807cc25a411b20ae5048c82b8c18c20e75014e829ac059e02f9017a80bfc0fda07a303d0821ec0f06078703b981dd40eee01e104c48255c18fe02630093803e404f6011c8148c236415ca09190571831841cea0289014e82a3c059e02f9017f81fb4122a0ba70457823540f0a04b506a381ea40f460cc104ab81a1c071a06bb036780cb418fe026304c480784002e028f811b838ba01df0fd50144825a41d1e0767007740a2612f606cf06ce403be16720abf017c80bec1cea02b3054783f54122a0ba704578235417aa0ba305d080c1c060a029d00d1809b413060bab06d382ea403c20721010a8083413120acd0505828140376093307cc8307c093e01fd011b80ea412ae0a9d01ba803bc1f0d026d873a80a74060202f9011981e8c0442078303c38262400520dd48119c1aec0d9e023184c480896036e01e08110c39d4053a0ae303d1812440f06078707e6806e61baa098880c1c1fb41faa0a77057282b8c01d6019b00cf8048c076a041d04b481e14096a05d503d4833040f860139819e81faa00cb092b04c78236415ca091905718007418c20a8f0535810e400320fd50805829dc1cea0997015a80b3c05ee02ef017e80dac02d20065019f839f41c460d9906f780c7418120b39059a825ec197e093306c7813ac01d6049f00cd8048c12ae0969009c81e14096a090106608285c030606bb04c48376419f901838480839d4091e07a5033d82d6c01b500658032825fc11b20ae5048c82b8c003a0c6104958263c08720a6b0547839d4132e02b5016780bbc02d2036b01798101c05ee001907ea8402c14ee0bd105e382e8c17420b9f01a580594166a0b21059482c141602063f04bd81d7c053a0dc5057182b941cea0c5907f38326c093e0a6b021c829dc17aa08d9048c80ce406760945070b825a4025a012300228011c1b82016b00088044403060555070a814ea02cb09970495839d415ca0ae306c7813ac01d603f700cf8048c07120969064d812d4094e049f066083904190d0065846c82b9412320ae3000e831841256098f021c829ac151e0e7504cb80ad4059e02ef00b480dac05e60407017b800641faa100b053b80c6c069601650032405a61cea0ae5057182dba02cb0abf017c82a3c1cea0ba305d082cd416420b050580825ec060a029d00d1807841b8a0e7500d180a7415c60ae5062c8265c063602ff01778101c056a0a8f0535810e414ee091505d3822bc11aa01b7011080ce40656033b00dc805941311) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x41062c827dc12f60e2300b280d2a008308d905728246415c6001d0630829ac131e04390547839d4132e02b5016780bdc20160cc10728829dc033e012304b4817540f0a001900cd80ed405fa0407050e83f54122a0bd105d3822bc179a08d5002080a2403b603050181827cc13da01d307ca8055407120d1101fd80cfc1b32030f065f81da4044e) (ReplayFast.packedGroup 1 0x83091905718007418c20439053582a3c1cea0997015a80b3c06d602f3020380bdc00ca09fb0495800641faa100b053b8363c09d600eb0091825a4096a))))
def a5 : List (Nat × Nat) := [(11,0xb0830c09a04401a8090010005), (23,0x161043015c08c0370130038010007), (32,0x7f83f01f20f006182e016009204301c4082028), (50,0x7f83e41e00c30580104050008), (119,0x11806b030c16c09802c0104032008), (136,0xf906c830c132056), (147,0x14e06701b80c2057028013c08c02f), (149,0x11807f83e41ee0c304c0160082008), (156,0x10007f83e81ec0be03f01c40de02f), (193,0xb082600c205502080d4032008), (220,0x15606b030c0ec06102c013c092016), (232,0x7e830c14204c), (272,0xab04001fe0f907403601860b80500264110078030813c092018), (274,0x14806401600ae0500278124088008), (280,0x2900d6064030c0b00500278124088008), (281,0x5201f20d906182640b00500278124088008), (324,0xf9074030c132048), (327,0x6a03301900ae055029812408e0420110048014004), (328,0x15606b01a80cc06402f01600ae055023010806e022009002800c004), (330,0xb0821009a0440120050010005)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9b01c2806641cae101d080d829140e2e0b19024e81f9408ca03a704b44059e131a098f000c8264c060e0e75015280074028a015504cb827e4086e100b053b80d8402c2014d05bb82c0c0082012a80aac263c00320993021b829dc1cea0e9501bc80d3c025f03d301db4007600320993073a80a94131e030704c6810dc14ee091505d3822bc11aa0ba505d0800740fde015504fd827dc13e609ed048082ddc025e0e9502ad80c841f860311018b8068c12660167071a80d241bca0331019c80cec183e094501b78065c025601d304c481c340d6a0cbb0233812641afa0e57080d4074e036e039900f180686079603bc80cbc263c06720945019d824cc131a07ef04c980c1c178e0bcd046c822c40eaa06230310840040e820ea10378840740e2e1021080a82d5202cf093304c6827dc12020b7704f6827cc143a09fb000e81fbc1256001904c9839d4054a098f0183810dc178e0ae5057182f3407a6036501b4804ec19360589015b8127c165e04e903aa8188c03aa0c55010f81d041f9a070d02e882622025f098d00aa827dc12020b7704fd8288c003a07ef04958006413260e7501528263c060e0437053b82b9415c6034f01e980d8c06b2035701b0804ec1936058900d0804ac1b1e04eb024f8129c1f920c8700638059c03a6097f03768400c1d3e012f00cb832fc12d204b500ebc36cc198101d384c682ddc0fde0e75057282b8c034601e302cb83a7c197e01b704c4806ee0e1a01a7835a835f2034b0bad03a140686131a09f7048082ddc1446098f04c980c1c178e0ae5057182f340eaa100100ec81bb40de6019f81068327a02ab098d000e81fbc1256001904c9839d4054a098f0183810dc20160a77057282b8c11b208b100aa8316414d2014900b28326c033e0161071a80d1c06920de502ad80c841f860339019d824cc056e094502d98127c16560b2f059482c7c161a050f027683a841c2e04f30289825a416aa0d5f052281c5c1312074103f281a440939016184c982b8c15ca0c5900a4829a41cea02a501a980f4c06c20045002380ee4076e025500ee8058403ca06b1013e82622033f0ae30572839d40032099304c7810dc060e02a500aa8316402ca0c9b04c6800741256100b053b82f1c179a0755031180104165601d100d180584068e01818190805ae1f860169815b824ca02cb0a69009d80f040e9d016184c982b8c15ca0c5900a4829a41cea02a501af80d4c07a6036100ce80114008e03b900f28002413ca0a5906ee809f41cd1015584c6800741256001904c9839d4054a098f0183810dc14ee0ae5057182ddc160200410095805340796036101a38156c06420933009d8326c0b120e6e809dc04ec1a79014d84c682ddc0fde0e75057282b8c1aca097f05d881bb40e7e0743035a81c4c0287098906e8832fa02570ba105cf82ecc01c306c9031640106131a07ef000c8264c1cea02a504c780c1c086e0a7705e382b9415c60bcd046c822c40eaa0623031084004043e0741075081bb40de2071703868327c16aa098900d1806dc03ca03cb01b0832dc068e034904b480c841f8605cd0499816842029001d84958006413260e7501528263c060e0437053b82f1c15ca0ae305e682f54132e0e97074a80de4069e040901e980fdc076e016100b5803ac029a014900978326c1202096905bb82c0409d204f103aa8188c18aa0c2502b181e040aa5001984c7829dc15ca0ae3046c82e8c173e0919000c8007418c20439053582a3c00820b3b059282cb41fb6030b049582e0c170e0cc1064380194059e036b006a80d2c06420325071f4035617460ba100d2401961cea02b501598081a0083098f046c82b9412320ae3000e83184151e0a6b021c800641faa100b053b839d4122a0ba70457823540082030901858374c12f60fd1014480a8c0d6e0c5904c4827d4028602ad017b80bbc06d6019d009581d3c1fbe07db00228011c14b20c9b04b480024005a002502ea839740ad6056f029880194132e00c583f68351200cb098f053b8402c08720a6b00ce825a40baa019b053c82a3c17a208b1048c8388c1b3e016b01a5824cc083a01930070803541c3a04fd026c814420083098f046c82b9412320ae3000e83184151e0a6b021c800641faa0a77073a824ac00ca09fb002080314026e058b02c08164c0b2a097b07468367412ae0969062c8327c054606b7000680acc131202cf001480bbc009500c5850e827ec1446092b04c78236415ca0919057183184151e0fd5073a8363c09d600c5062c827dc13de09e90150825ec1d1a0d9d072f836dc193e06b705d580acc13120cbf016780b3405fe02fb017e80c0406d60165055880cfc02ae022905608080c02a9016584c482b9415c60c9f04578245411aa0ba707d08263c1faa0e7501a580834041e0abf019582acc043a0c1f0186808dc02c703990143403160fda0a1d04fd8288c131e08d905728246415c60c61054783f541cea028901838076c060a030304fb827cc13da01d700e98336c131202ad017f80bec05fa030101b580314067e012d00ab8058c0566015480b1c26240fda0e75048a82f1c174e0ae50571822bc11aa0ba305d0825fc17521009058f82c44190e0d0701898351c183e078503c3808dc1d1e028703b180b4c0cb90157857282b8c18a20cbe80aac39d4122a0ba704578235406220321060f824cc046e049f013180dd412ad012d8362803e60ee607a08062c1fb419b6098904c782a3c1cea091505e382e9c15ca0ae3045782354069600c5015c80acc1ff608a1068380cac059a0d47060f81e1c1aad00c583f68336c131202890547839d4122a0ba7045782354018a021700e8822840656022101668307c0d8a023701318035e15aa02868062c2624115e0915046a82e9c1f320e7505668307c046e00c5014381e1c15aa07a903d181a1c04c500c585d3822bc174602cb0166807f20083092b04c78236415ca091905718007418c20a8f0535810e420160a77073a8265c056a02cf017b801040b16059506e58255a0083098f046c82b940081) (ReplayFast.packedGroup 2 0x98d053b8059c068e055b0190824cc028a015504cb83f0c178e0bcd03a980104165602b680a6c2634131e001904c9810dc060e0a7700b3838d40692033904a280cec1bca0347073a80a94003a014500aa8265c13f20b7700208065c0796014d00ccc2c0c0255019785bb8156c0642093304cb83f0c0fde0993021b839d415ca0ae3009d80edc0772))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa69048a82e9c03de01e701e58066c033a004501db829e4000a036f00cbc3eec02f10041857182b941cea001904c98263c086e030701528007413f2014d062c805941936) (ReplayFast.packedGroup 0 0x3a70ae30572839d413260c5900b28326c0b66))))
def a6 : List (Nat × Nat) := [(12,0xff07c83c0186041), (14,0xff078030c1600600280124082028), (32,0xff07803a41860b00300140092041), (50,0xd006182300c205d), (98,0x7f83f41f20f607402e016a078), (106,0x1a00c304701c40de02f), (107,0x15606b01d40e605e02c015c0a4046), (112,0x7403841a00c90630310132088), (124,0x8003f41f20e806c0354170078), (149,0x1d00e1064830c132088), (150,0x8003f41f20e806a82e0132078), (151,0xb883e010007903a01a00b0038), (157,0x17807c02000f206802c0154082035), (161,0x5201ac0ce064030c10c08403401600a0008), (166,0xff078030c1600990300140092041), (170,0xff078038418607d0340160082038), (171,0x14e067030c0dc06102b814008c00e), (176,0x17107c03841860c004c02000d00500248104060008), (177,0x15606b01e40e605e02c015c0a4046), (178,0x3e013008003c81a00b005502080d4032008), (179,0x17107f83c01860b00300140092041), (180,0x7e83b01860b505802a411802c), (181,0x7e830c16a0b005482300da02c), (192,0xfd06182d41600a904601c40da04d), (203,0xbc03e01c80d4066032010807a03a01a00b004401c), (204,0xe80708324186099), (207,0x14c066021810806c02e014008800c), (208,0xa483e010007903b01d00d0058), (210,0x4001c20de06e033c140060), (211,0x4001c20de06e035c132060), (221,0x4001fe0e106e035c132060), (233,0x5241fa0f8061830015a09804001f00d406803301900b004101c00c0058008), (235,0x9702b810c084038813c07c026)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff809a80ee203bb0b6d0591826fc138a09ab019982664125a09c301bc826cc13420baf01bd825840b0a0cb503a6817d406fa09390218823ac117604bd00ee813c40c560d6d03068184c137202dd01ce8089c08520a1b01f48031a03df0999049682684175e097904b081614196a074d02fa824e413ba09c104df810c411d608bb030382c5c0c5606ad0360826e41216039d01dc804d412e604bd02788328c1ada047500ee82cac141a05eb00f3c16ac018d01dd859e82dc403ba01e5831d8078e0c8201e185f881d7a03bb06dd033882d541a1a0e5880edc24e413ba092d04e0825e4124603b701de81644024a039d01d0834dc12e609b9025e8183409d604f1021e815b40e9a0d6d0591812cc03a7054302f5406de125a09c504e0825e4036e037901bd826cc12c205a506dc81614093e0d510632817c416da04b7025e82e4c0bb20c8904a6406de13ba092d04e080edc077a0591009280e741a6e097304dc812f40c1a0c65021e8258416460e3306738242a02bf03d3045d823ac1246092d06978270c1382043104cc80c54063a030f018d80c7c127209a105d782c4402be09ab00db826cc0bea063b037b83a2412c20e3301bd8242c077a0b7502c781b041a52090b0491823ac11760ae7069b83482036f09a1058882ebc06b203d3045d823ac1246092d06978270c1382043104c58248406f203b701de81644024a039701cd83ee403460ae704ed817dc1a26063b031f82d6c0582067705dc81c120347097301cd80e84125a092104ee834dc097a0e370046815ac129a05c706d94057e127209a1058882664175e08bb04758248c1a5e09c304e08057c1366037901db80ef4024a097300cd82b9c13b605f70689818ec0c7e0b5b00cec2ee41ac1019b84ee834dc032704bd06514057e127209a1058882664175e08bb04758248c1a5e09c102fa818ec0dba015f05738276c1ad20d1300b0c258408920e3304854057e133205f5049c82c44175e09c10475822ec0c0e0b1703158322c0d820d0104858353c1c66049f04b040556137e08eb045d80d1c06920c1d018e80c6c063e0335019b826ac127209a104a682eac163a0b110645835c416e2001d05aa805360c620149831e80516176a0656800ec16fc1c250015800c8264c131e0ae5057182e84173e098d000a828d415120a8b05468260c12f60e1f038981b240d960dbb062c82c84163e014906aa8402402aa0996800ac00641326098f000e82cec1666001506d180c1c1cbd001584c68007407c60b2d059982cec131e001904c9810dc20160a7705e382b9415c60bcd00a2825ec1b8e0d91036481ac40ea606cb062c8262409ca0b8305c38052419820c8700aa80ce4142e099701a484024029a032104f7827a40029014584c68007407c60b2d059982cec131e001904c9810dc20160a77073a82f1c15ca0ae305e680a9402be0c5b03a9827e4028a015504cb8402402c2034701a480c840672093305c08251202c30993073a80a9406c2016100958359202bf098d000e80f8c165a0b3b059b8263c00320993021b829dc1cea0ae5057182e0c170e0cc1064380ce4142e0349020480d8c06ca015f03f78402403460a0b01908165c1d3e0743038681c6419fa098880afc263c086e0e7504cb83a5c1d2a0379067040076131a001904c98263c17420b9f000e825ec17660e99000c8264c15c60ae504c68007412f60e1f03648316402920a690358826240d7a06cb05d98263c086e100b053b839d4122a0bd105e382e9c115e0bcd046a82f5411b208b1048c80554132e07ef00e9827ec143a09f504f7827a412560f2d000a8156c06420fc3018880c5c1266019301e480f4c0336019d071a80d241bca05b9053c80cc40672033b078f8307c128a09d101b780e640bae0ee7080a83b941dc20edd077d827341d9e0f1300af80adc036e0b2b058681e3c1cda01d9839b81f9202bf099705e382f5412ae077f00af81f5c0de20f0880c9c264c1cea091505d3822bc11aa03b701dc80dbc017b03a3060f40056122a0919057282b8c11aa08d90458822bc1e5a0ecb07888272c1da60ba7072e83e5c1256098d000c8264c12f60e1f036483164029206cb00aa8265c0fde0a690358826240d7a0bb304c7810dc20160a77073a82f1c179a0bd501a780d7c07a6019b00ce804ec076e03b9065b829e408320c9b01c280dfc06de03a501d1825a40b6a0f21060f815e41e3209d1000a802f412fe01d1080481bb4161e0dc90736402f612d205d504c68265c0fde0193059181cec1b7607e903d6802f20327096902ea82634132e07ef046c822c41d4200bd04c181c4c1d3e0dbb03f481bc416360cde805ec25a40baa099702da829e406b2098f05e882f1c03e6032b005e832f40f5e07b1077c83e141db600ad076f8064c1dc60179852083bc2017b092b02bc82b9415c600bd074d83f24096a00e7066040056132e0ae305728326c0b6a0e75046c824cc02f20e2905218005408bd01d3800c8264c15c60ae504bd8387c0d920c5900a481b2c02aa0997053481ac413120bb304c7810dc20160a77073a82454178e0ba7045782f3411aa0ba105cf805941afe0c9b04b4805341c6a034701a4834c40ab6032107e180c5c06620339019d824cc128a05b302e9806dc18b6075307e8818a40a120b2100ef81494013e04c90054833cc008a004701b780024004a0c1e80dbc0adc02cf0b1f070b4053613260ae305728316402920a6906bf825a41cea0165064d8265c122a0ba704578235406be035301e980d540336019d00228011c07720ce902da829e40baa041900048001400220a590012800b4074a0f97072e805e40326014d062d802841c8a00d90060c03041ef1014d84b482b8c15ca0c9b04bd82c140af20e5f0020c152c09ae056a800ec2634131e001904c9810dc20160a77073a82e84173e030701528007413f2014500aa8265c0fde0167071a80d1c06920d3102ad80c84062e033100d180534008201d306b280794176601b704c481c340d62074100eac2cc40c5901d384998074c132d) (ReplayFast.packedGroup 2 0xc706b6813c41f9204b704a68085e142e0191007140776138a09c104df810c40fee097904cc8270c02aa03d301ab806dc06fa037b01bc826cc03de092d04d082ebc12c20585065a81d340bea08eb045d807740bda05eb059e82d9c1a1a06dd00f240776138a099904e0826fc086209c300aa80d5c06ca03d3021582dd4121601dd04b98080e073e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x43104e1822ec11d609230496834bc02aa015f01ab80d6407a607f70573806dc127201db01bc80df406f609b304b08161403de09ab01998077416560a0d02f6817ac0b56) (ReplayFast.packedGroup 0 0x3df0b7506734077612f209bf04e2826641382))))
def a7 : List (Nat × Nat) := [(10,0xff078030c0c0041), (14,0x7703041760b005782b411c02e), (32,0xf607a03a417c0bc05c02dc16a0a904b025006c034), (94,0x3c81dc0e406a032015c084022009002800c004), (96,0x17102800f406002d012808001c008), (162,0x7703741b60d0067832811c04e), (164,0x3b81d80db068033c19a0ca047023009c04c), (166,0x1dc0ec06d834019e0cd047023009c04c), (170,0x2e00f007003241820b004402000fe07d03401800a0030), (175,0x5c41f80f807003081820b003f81c40da0680300160090028), (176,0x17807c03801aa0b404a821410007d03c81a00c0058), (179,0x7f83b816e0b005782a411a02e), (188,0x3771b141b401f), (201,0x67832416e0a904b022010e006), (205,0x38019e0c905b82a411008703f81e40ee060), (206,0x7e03801ba0d406582700fa055), (209,0x25c126070030417008703f81e40ee071030013c06c028), (219,0x17808003f81f00e006482c015a08804382000fa0680300160080028), (233,0x10006082e016a0b30580294140040), (234,0x3a01b00d006483181880a1), (236,0x10007f83d81dc0e106e836417c07e), (237,0x2f010007c03801920b0056022010e08404001fc0e80680300160080028), (238,0xfe07e03e01e00e006102c010806803001600a004c0240100060028), (240,0x3f01e00ed072032c15806c), (241,0x7e03c01da0e406e034019a0c405602300d804c), (242,0x3f01e00e406e034019a0c405602300d804c), (243,0x2580c105e82d415806c01800b404800c), (247,0x35c1920c105b82a4132018), (255,0x17807c02000f2076034016006e019), (257,0x17807c02000fe079034016006e019), (267,0x12e05f82b80fe06e02780c005e026)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x331822a812941a66054b033e819fc134205a70162819840e05008d84cc817ec13b603590496827040862097901dd80e7c0736097302be8023412c204550252813c4087604b5026082cac165e094d02f6818ac0b8e06030196c36cc1355008d8496825e412e6057d04cc817ec13b6035901b2810241386098b0490823a41172032d0185818ac13420b3905d580c6c0bda05eb04d58170c0b8e017101998253407fa0a1706d98103c0982022704f383e3c0119032d81ab80d940812092d04e18180c0c1e09ab019980c9c09e204a90250824e4063a016d01fe8031c081e032b850d8089a064f09ab019980d6406ca04b5026082534064b0db3050b80c8e082e02268182c266412f209c504e0810c4125a02f904d981b0c117608eb049180bbc15ce02df017e80df406f6096102c28087c053609b9030680c0412e6030502f6817ac1b72018d02d58169c1272031d0185826841416043f00638129c09e204b7057b8130c129a0b3d018bc36cc061b0bab04d540c2e175e0c1a8182c25cc125a097904b081614133209c5059c82db40c5605fd02fa8268406360305049c8282c041a03f101f38031c094e04f1025b82534061303350183c0624084d030582c28127c0b4a0c6502f88154c096e018d0181c2e4c0bb1030184dc8183412f2058504ee8271411d608bb025e811ec05ff0d6f0651810f4129a09ab059182c4c066a05ed02f5834340b8e0661021080b9c0d5102fd83618270407760053010f80bec12c102df84e280e7c12e6057d016f40bee1382090b05ba8163c09220d37023480eec02520972817cc22ec11d6092301778270406f20297015380aa41372090b00f782dd40b1e097302488123c073e046b01dd82b9c025202f782238258205df0afd057f82b9a054709bf053a8270c138209c502188248c11d608bb00aa80f4c06aa0c0f04b080a8c05ea037901be826cc043e014f0101827d4077200a1004f825cc073a09b9035680b5c15ce09db02fd81154095e02ee816bc2714073a09b9035680e8413ba0d370306813441946043d035281a8c13560b13016b40bd6138203b701de8053c0266039d048580bce12e609b90178c2dd40d720c368151c270413860c0f04b082714124608eb045d816140546037901be826cc043e014f010180ee4073a09b9035680b7c15ce09db02fd8129408aa02ef833e819fc1a660d4105db8268405db0b070175c35d40e0502df84e280e74137206ad01d0825cc13ba0d37025e8066c0c1a056b04d5810f40d4a06a305b380b5e0cc202b9817381cc2054709c101db80ef4029e013301ce8049612e601ef04dc403a6138209bf04e2810c40fee09c304cc825e4124608eb045d824b41a5e00e90515828b414420a7105398253412720125020580f04079a03d30151826cc0572096102c280b56093e05a506dc813c40be20b2b015940ae6117608eb0491834bc05720b0902508098c1a8202d380a08003c08920044815cc2534117608eb0491834bc1242098b077583b9c1dca0ee1078083b64139a0ecf0789826fc08620ae7058a812dc057209a1018d80d440666033704d5800740a4a0bab0303817240cb2065505de80b3616aa02cb868080af6161a0b3c815cc2c5413ba08eb045d823a411720baf05888322c1ae20b7505b88242c0282004500238000c000e0d5d07938328c087a0f2904d5818340c260ccd0199826e405be02268151c24e4117608eb0491824b41a5e09c304bc80de405460ae7058481284055a01b704b0816140b4a04f1015ac17c405670513028840ab6125a097905ba8163c04fa05ed0152c147409e102a384e180de4125a0979058a812dc04fa01b70150c2584053b05850632409f61386097905ba8163c0bd60c8b02d78268404f7031b00edc0aec07ed01b78485805d602820cfe8092c22ec11d609230496834bc1382097900db82b9c161204a100928058606f2037b04d98258402bf045506a040496125a09c101db80ef40b2201250278812d412e500e9845d823ac1246092d069782704137e09c5021881fdc1386099904bc8262c124208e9045c805540812042b01b380f4c06b2035700af8058402ea09db00ed826cc04c60e3301018258412e604a502c28115409e20d410260812d416560b0904a6817b40bd60939019a815740b8e05c502d5834340a9e00e90071829241f8a00ab05078284c07ee02c3068d4076e13b6092d04e18270412f2098b0490823a411720379015d80edc077a03ff01fb81644024a039d01cb80e6c0822040d01eb825cc137201ef071982584094a05ab0278817c4098204b502ae825340aaa0d5100718004404b60a0f00d48307a02eb08bb04758248c125a0d2f04c583bac1dce0ee5077083c04138209c50218825e415ce01b7049c8076c1416037901bd826cc12c20585010f8080c12e604bd00ba813c40bd60d6d00f3405d612f20b6d05b8824b406f6096102c2824e4138a0431045c823a411d608bb07958248c124204bd0278835b4018e017300ad805d407d20f0502f8816f40b8e05c3077c825341da6033504e58109c08460f1100cd83c2c04db02e504d54087e12160b7500eec1b041899016184bc826fc138a099904e0810c4138608bb04758248c125a0d2f00aa8057c06b203d301a9810240fee09a100ee8276c0bee0161010f826cc04c60e3304b08129408aa0d328131c242c16ea044902c7808860d82048e810fc26840bee0b0b04ed82ebc125a09c304e0826fc0862037901db80ef40b22012501ce825cc137201ef071982584094a0d330274813c408aa044f03a681304096a094d019a806740ebe0bef05f88190405820d6105da80ffc08220db30071826ac043b0a19032b406760c76019d031f405860bee0b0b04ed824b4138209bf02188344c043a09b306b480582043b092d02508276c138209bf0218825e4131609210474822e406f203b701de81644024a039d0278825cc137204c1025a82534066a01ef07198004412c205a506dc8111c0be20a3102b28171c01c60cc305078284c1c8e004c80f7c07bc1215) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9b9030680c2c087a09a1023d8357408d6031b04b98013c06a20007019780cdc1f1e0525004780cee0b96011a8150c2584125a0979048582dd40b1e049102f58123c09e2046900b8811340946097300948041204fb02a7013e8242a011b00e904968270c117608eb04918266405de09c104df8271408620979017c826cc011a0a71053982534127202a105738276c04c605fb05848128400a60d13022a8258406f603bb01cf825cc0673057d0182c12d409e102a1849682714138202df025b80bf406f602a08046c03a41332097904e282704137e043104e1824b405f209b3036181fdc117608eb049180bbc02aa042b01b180d6406ae030504ed8098c0bf6029b0029826e4011a037d01bd825840b0a) (ReplayFast.packedGroup 0 0x2a1849c828b41456098b0490823a411720961015080a6c00a6))))
def a8 : List (Nat × Nat) := [(70,0x2f00fe07e03e01e00e006102c00d00600280120080028), (116,0x1fc0fc07c03c01c00c205801a00c00580280120080028), (146,0x7003241820a9030015806c018), (175,0x3541920b50520230110085), (176,0x1c00c9052023011008503e81e40ea060), (186,0x11804c01e40b005501a8080032008), (206,0x7e03b01c00d4068033418809c04601f40aa04c), (219,0x2300e004c01e40c005802a80d4040008), (237,0x17c07e02000fa074036015409a03c), (238,0x6a83241820b50500264110018), (247,0x70035c1920c105b82a40c0018), (270,0x3b81bc0d0067832809c00f), (271,0x7003541920c105a82200c0018), (272,0x6a83241700a004c8250110018), (305,0xe006a83241820a904402140c0018), (310,0x1c00ce03f81800be01f), (317,0x17c07e02000fa074038815409a03c), (318,0x2f810007e03801920b005682a411c08804001e40e807103001640aa040), (334,0x30416a0ad0548298110028), (336,0xb804d826811808003c01c00d806a83241820b405802bc14c08e044021c10007f03e81e40ec07403881a00c0059028012008003101700b0050006), (337,0x3f81f80f807803801920c206082c011006803001600a0029), (338,0xbf05c02c015e0a9052023c110028), (342,0x2f810007e03801920b005782b414809904402000e80710300154080028), (345,0xbf05e02c015e0ad053829011802c), (346,0x8003041780b805802bc15a0a7052023008002c), (348,0x7f03801be0da06702780fe04f), (350,0x3401600ad050027411c088), (357,0x3681a00c105d02c015a09d0490238114088), (358,0x3681a00c105d02c015a09e0490238114088), (361,0x2300d504a82140f205801a8080032008), (362,0x8003041700b505802bc15a0a90440100058028), (363,0x3f81c00d506482dc11008703c81dc0c0027), (367,0x3f81c00d5064830415208804381e40ee060), (373,0xfc07a03801ba0da06c03541980c404e02500fa04d), (374,0x1f80f407003741b40d806a833018809404682140fa04d), (375,0x1920c20510248114089), (376,0x35c1920c105b8264110018), (377,0xe00648304132088030015806c018), (378,0x17807c03801920c104402000fe07403401800b0029), (379,0x1c009904a82140c0034), (380,0x2f00f807003241840c105482000fe07d03401800b2055), (381,0x5e01f00e006c030415208804382000fe074034018006a018), (382,0xbc03e01c00d5064830415208804382000fe07603a01a00c0059), (383,0xbf04001fc0e006c035c1aa0c906303041700b705a82c014c096049022811008704001fc0ec0710300158080006), (384,0x5f82000fe07003601aa0c905b82d41600a9044021c10007603881800ac040), (385,0x3f817e0b605982b813c03e), (386,0x5c02dc1600af0548290110028), (387,0x17e07f02000fe07a03b01b806e02f), (388,0x17e07f02000fe07a03b01c406e02f), (389,0x3601aa0cd0648318110048), (390,0xe006883240c004e), (395,0x25c0e0068832415c07103000f805e026), (401,0x29c0ce03f81dc0dc050027811807e00e), (402,0x14e097033815c07f03b81c40dc050027811805e026), (403,0xb8838019c0b7054829c0fe07703881800a0046), (405,0xa703380dc05e028013c08c00d), (406,0x12e070033815c07103000f805e026), (408,0x1f80f407003601ae0d506203041700b5054822010a07d0300150068004), (412,0x6082dc1600af0548290110028), (413,0x26c0c105f82d815e07601c00dc04c016)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d1017f40b0e137e09c304cc822ec11d609230177826cc13720a7504bc8271402aa0355010f827d4013e00e9057381834061609a1018d827740142036301a9810ac131609210474822e41b12007b003c825341ade047706ae811ac074a093905058015c183e0e63019480f5c1af60427010680614031602c30158c0ac41a3503a584df8270c133208bb04758248c05de09b304dc803a415ce060d01858268406360979010f827d4138a0eeb04c58248411d208b902d2812ac074a03b502fe817e4078a020d016180ac4058a0681033083bc41dc60edf077f83b5c1da609cb078880f241a5a0057079383ca41e0e0b71068e40f2616560b0d06fc817ba078b0a0d0505834b2076b099904d980c2c134209c304e2825e4131609210474822e40c56067d033f835d416720bab0330817bc1356070300c680ccc1486042101d4c109c074f02e5068c40e9608a6045b0027828c414c20a6502f783464031a05bf02138109416aa0333019481c7c14920fbf0174403a6136609c304ed817ec08aa04af06a0819f40cfe0d330583803a2020f08bb04758248c133202ef04e0826fc138a043104bc8041c13660297015380aa41372090b017c8311c12e5010784df829d4138209c5021881fdc117608eb04918266405de092104c583bac1dce0ee5077083c041db209cd076783c4c12f20107057380e640747013f00a78087c12c10399836182714138203bb014580e7c13720973016b8028413ea038d848580be616ea0c368083c26640d8609c104df810c412f2010704858087c16ea044904b0830b4027e0c3104b94041e133205fb04ed81b0c137e0a7504e18270408620979015380a6c029e09f504dc80284013e03bb056280e7c072e03a104b98041c12c204550257815dc1a820d33059582cbc134205eb031581894063605ab030581d4c07ee0bdd06ba4041e12e609bf053a827d41382014f004f8028415ba09db04e1810c4133209790491823ac1176098b0490823a411720e0300308017c12720b0906a081144089204590083825341852007507928307c1e520aad018780f5c07fa05af0288802d409fa0b4f02de82e641a3e0569023f8013a020f0999049c82c241a8204590224811440bf609db04e182704137e043104bc823ac1176098b0490823a4117205c3008380c6c05f2038d02d780ff407ee03d901ed80f5c05860c1f068b8278c14c2004e81c6c17bc0a120d2d059c80dae17b6062481b0c0f5c081e0c1f0180c2844044d02f985d78319c06160d7105f381d4c0eb60bdd06a782d5405430661036e81a12020f093904cc823ac117609a105d78319c06160d7105f381d4c0eb6063b06a7804160dba0b54805fc0d5c06aa036301e980d4c08560a7504e1822ec11d6092304cc80bbc1242098b077583b9c1dca0ee1078083b64139a0ecf078982704138a043104bc823a4117202f904d981b0c017e037d01bb80dec076603af04b081614043e029b04fa826e4020a0ae704ee80c040c1a097301858268406360107049c8282c06be094d01a180a8400da04e300638364c07e20cd281afc282c06360a75019a8062400de0427005380f9c00ae020d01a5c398c1af1034384ee812dc1add02a18505811dc1aba046b01508152c1a1a0661033f81a04067f05fd0198c0b14041902a184fa8114c08b6004f05188347c0bd60f2902d5809f61e4e016d802b8031a020f060d04ee827d40b0a05a506dc838ac093e05f102a9828c416720b7505b68116c031a0b9300278189c0bb2047d026f835ba020b096102c2826cc138609db02fd80cc201d30661017582682017f097904e2826641382043104e180f4c05f209b3045d823ac124602ef005f82b9c05be02fc805fc2664136606c301e981024138609c10218825e411d608bb04ed8098c0bf6029b00a7826e40776039f04b9815f4017e04550252835041a660b2b0583826840bda0cdd02f580c6c0b8a0b5502d580fdc0cc206e10341402fe12f2099901318053c06b60357053a82584017e0939018e805b400aa010500638003c141a0a0b06a08268409c60c66805fc2584073e097301d0825e41332026304fa8053c0bf609db01ad80d6406ca0353053a82c2409420d1302248116401d2094d019a809f414620b390027818ac08fe06030307826ac142e0f79011380c9c082e0107005f80392020f0a1702be829d40ad6056d02e3817741b66051100728025c110a0106813ec253412c2097902be829d40bda05eb02e3805c41a9600970071836cc143209ab00b0c2eac167900e984bc80e7c12e6057d019e8170c009e008d8518817b200d709c104df82714086207f704e1822ec11d6092304cc80bbc1242098b077583b9c1dca0ee1078083b64139a0ecf0789825e4125a00e900468102c078203c501e380f4c02aa0a73049c809f415ce0b09025080584125a09bf04bc82664086209c301e98055414e60939025082c2413b60a7104a6828b4145603c1020580a84136606c30131817ec1a82029b0029811440892045904dc8013c0696045504cc824b40e9a09bf04bc8270c07a601550539824e414e2094d01e2823ac1176098b0490823a41172034302be825cc0046001f079283e341e52033f026d801ac1342031b01a8834b40666033702ed80d3e1c5a09aa8035c2584137e01550539824e414e2094d049082ebc19160d71058e801ac1999034b84cc826fc1a160c6704d582684068b0333018d80d420687096104df825e4133203d300aa829cc12720a7104a6828b4144e03c50496823ac1176098b0490823a4117204f1025a825cc0046001f079283e341e52033f02f6817ac0b92051d00b88333419160f7b016182682067f096104cc826fc12420b3905b6818ac199a06030035c05bc135601050199801ac156e0350819ec0e7c0742097302be80ab608fe0e368150c0a9c055a090a813ec26fc12f209c504cc810c4138601550539824e414e2094d049682c54096e029d04b080dec04fa09b3016f826640d8609bf04bc810c402aa0a7104a6824b4096e0b1504ee829cc0541) (ReplayFast.packedGroup 3 0x76705fb022a812bc0aee067d06a082cac0f9a05ea81d2c1de40b5208bb04758248c133202ef01f780ddc06f603f3017f82b9c13b605fb022a812bc1a820d3302a582834134205770106825cc00ee02a2817fc2664131609210474822e413ba060d0185826840546020d05058041c058704ab049c40a8e131609210474822e413be0e6306bd4041e140a0a0b005fc3e3400d1006b845d823ac12460999017782704137e09c50218825e4138607f70035829d4054601550204810ac06a603d301aa802fc020e037901be80ddc06f6036d01d980ebc1366096103618087c053609f504dc80284013e00e90573827740c1a02c304b9811ec0aee))
def a9 : List (Nat × Nat) := [(53,0x7f03f01f00f007003081600680300140090040), (70,0x4001820be05c02c0080021), (95,0x2900c804201a00b004a022009002800c004), (116,0x7e03d01c00d806b832416a08804281800a8025), (130,0x6e835419a0ba04f027012408a), (131,0x2900c804d02100d004a0220090034014006), (176,0x33c1920b00500238118088), (182,0x12c05601b007803001680a4018005), (318,0x2b404b015808a04201b007803001680a401800a), (336,0x7a036c1b00d706a8334188054), (337,0x7001900c0054024011404a006), (342,0xf606b83041700b705782a406c017), (344,0x3e817409a04201d008803c01c009002800c004), (353,0x1c00b50528180058025), (380,0x3601ae0c105b8264110018), (383,0x14c07003601ae0d505a822010e06c03201800b80540280120068025), (384,0xa703380dc05e028013c08c007), (408,0x14c06e83300fa06c028013408800c), (414,0x1c00d706082bc15207f03c81dc0c0017), (415,0x5301ba0d5066032418a07d036014009a00c), (417,0x1920c605782a412c087), (418,0x2e00f004001fc0fa071034014009e04d), (421,0x6a83240c80540240114084022009002800c004), (423,0xee07002f81600af053018009c02e), (431,0x2fc14c09403f81aa0cc06482000fe07d03b01d40e206803201500a004d024010807003701780b40520220090028010006), (432,0x29c0ce03f81f40f607703901b80cc064028013c08c0420110048014004), (437,0x7683941b00d00648310110048), (454,0x7003601ae0c105b82200c0018), (460,0x5e02500fe07c03801aa0c906082a011008704001d00d006002c80e0060029), (465,0xe006a832418208803c8180072029), (466,0x5301fa0e006c035c1aa0c206082d40fa07903a81800a805002400a404e025), (467,0x3f81f40f6066032017c09e042011007002400a), (468,0x17e07f02000fe07d03b01b80cc06402f813c08403e011007002400a), (473,0x7e83d01b00d506483041780b705a82c011008503e8150080025), (482,0x3f01e00e406602f01600ad05201b009a00d), (484,0x8003681820bc05802bc15a09e0490234114040)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90b01e680a9c16720b2705d580ed4135607c503e480ccc0d0a066301fa82f62012b099903618055400d608bb04758248c05de09c504bc803cc0766090b05ba8025412e60d7302bf811240922046905734025606aa09bf053a82584187209c101c08099c1172092104748262c133206c301d780a8c13d60e6306bd8288c1216037103bd80d5c06c6042b04e2810c4124608eb045d8025412720ceb002a801bc00f6007904a68307c065202710189809d401960ae7005882b44162a0d250087c0634084d009581aa826fc14ea0961061c8270407020267045c8248411d2098b04cc81b0c075e02a304f58398c1af60f9d051182714086208bb04758248c05de0371013b826e412160b7503bd80d6c06c6042b004a8029400de007904a68307c06520271013a82b9c162a0c8b04d080c440802020d054982b3c058e0a51052a8109c0217010f0085409d60bf60d39033e409c60dea06fb06da82682012b090b05ba826640d8608bb04758248c05de09c10030809e415ce0419007e8025413d60a1d04e080ebc133206c301b280d74137e03df0090811b404ea027100c482534083a0bab03038328c0c4e062b02658323a083b0c9d04d540a8e12160b7501b880e0406aa09bf053a830e4117608eb04918266405de098b077583b9c1dca0ee10780823a41172009f0701803f400c2093902d6832b404f20ae7079383ca4139202a304b9810660afe04118234812420547035504df829d40142035d04cc827141b12007b003b82534162a02a306b7811b408c6040d02348047a081b094d049182484030a018d00c58349408170f0b0203c13cc080b0f110201c3be407bb0ed304e540a8e06aa0d8904a682c54134209bf045c823a414ea00a1003b8262c12420079060f80c44138a03290556801ec13320611030381db4135603dd0294409e616120d3906a0409de12160355053a830e4133206c301b280d7406c6042b04e28262c124208e9045c80be412e602a30511827ac1cc60f9b06bd80aac04e60277013c80f7c014a0079060f80ca408520ac905678324c0c06030b0200c0844134103df804a8047601fa011c8151c0d5414ea0c3901b1810ac138a098b0490823a4117200a1004f8380c00ee00790030824e405460f9b060f816b4055603290656809cc13420421021480c44030a018b056780f7c0806021081d9c270401e6096101b880e0406aa09bf053a830e4075e077b0133826640d860365045d823ac124602ef04bc8262c124208e9045c80a6c13ea09b900508027c1c060101007e80184127205ad06568268407660ae702fd82c240a12051107e181d640eae03cd059c82c9c175609ab01ee80ccc12e603b503e481a140cc60bd9055580fd60c1604d306c982f8c07e20c2904a680fce0b86052481f8c3e3c19ea0c1f0045830fc03e603e9850b808aa07bb09a1053a80d54013e00a101b18262c124208e9045c8362400ee007904a680a8c1f3a0c1f027b80ca403e60215010883e140df60a09054a80b1a079b062b03128182c0ea503b381aa829d413ea00a104dc825841872036504cc8262c124208e9045c827740c1a0cf5061f80ecc12e6047b0268835bc1946043d04a6826ac14320335003980f2e1b5e022a81d9c183413ba09f501aa80d7406a6097906c4801ec129a0d6f023d8357408d6011f002781664031a03a58518817ca01e709c101d781dec04ce0999036180d5406c609bf053a822ec11d609230177825e40b52021f014d827d40142009f055d8040c058600f305738276c0bf6045506a0819f41a66054b050682c240df609a102bb824e412e60321003b80a8c041900f384df829d406aa097904cc8087c13ea009f016180284137205a904ee81834076600f304b9811ec0aee04d1021e8152c1aa20b230593817cc0c56056101cac19bc0d4900f3845c823a41242098b04df829d406aa0999010f827d4013e09dd04dc81834061609a101618041c054600a101b180d4c1b12007b04a6835bc1aba046b01e5826e413ba09990306825341ade04770185826840b5209c104df810c411d608bb007983f0c06420509028782cbc161a04f303158189c16aa05f903a981b7c0cc20be503ec80bfe177e06aa8079c27741332060d04a6835bc08d6021f06ae811dc08f60b15045c823a41242098b018582684020e02a302d480d7406c603d301a98270405fe0211037d82a4c074a045b00278298414ca02c701ca83ec418ba00f300c28047a074b094d0475822ec0a96068102f1817a40cc20d25027980e920767099903068277406aa0a7504bc8087c13ea00a102d480ecc12e6047b02bb81344087a0b2302f540ece1332060d04ee829d406aa0979010f827d4013e02c300508362400f6094d06b7811ec08ee0d5d023580eca0587005b016140ece1332060d01858268413ba02a304bc8087c13ea036301a98262c124208e9045c8041c076603cb849c80c8400ae02ff010883e740df60a9301638293414a2004e81d9c26640c1a030b04d0825e40b5209c10218823ac117603b307e180c840fae0509036f80f22076708b9047482484131609dd04cc81834061609a1008380a8c12f2021f02d480d7406c603d301a98270411d608bb017f808440df60a9303ee80ecc08b6004f05188298414ca05ef016380634072a0fb1008f803cc18b903b382a681a0417360661068080e961bea0b5480aac26fc14ea006b045d823ac12460999017782704138a043104bc8055407a6036301aa80ecc181e02f504b080de4043e014f04fa80ee40142009f01ce826e40d5a03a481d9c22ec11d6092304cc80bbc138a09c104bc81b0c07660961009f80dec07760399014580e7c15ce09b904b980e34133205fb009f81b0c117608eb049180bbc12f202a704fa8027c1c060061049c816b416120509028881f2c0faa07d103ac82fcc0d0a066305ec8182c0c560b3901dac17ac0aea05ee81d9c26640d8608bb04758248c05de09c504e0825e40b520779010f80a9c0536014f04fa826e40142009f01d280eec0732039f057380ecc12e5) (ReplayFast.packedGroup 2 0x2ef04e0827140862097903618025407760399014580e7c072e039b0573826e412e6038d04fa8027c0162096102d481de401e7045502bb80b0c0a9500b184cc817ec13b6097304dc81b0c06aa036504df829d4117608eb049180bbc1382097904c58248411d208b900508027c1c060061002f824e40b5a0b090656835040a1209a1022481d640eae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf28080c276c13ea097304dc8262c124208e9045c8380c02020061049c809e40163004500248298408fe09e307234025606aa03d304df829d400d608bb04758248c1332) (ReplayFast.packedGroup 0 0x79c027c05ae0ae70080825840b52))))
def a10 : List (Nat × Nat) := [(74,0x17107f03e01e00e006a83081600a803401800b20500240100070029), (88,0x11806b82dc13005802b010807003601380880320140090028010004), (121,0x25011807f03f41e80e006a83241840c105b82a014409204502200f207703a81a00c005802b00e006c030014809c032008), (133,0x2680b401f80f007003701a809c048014), (135,0x17e07f02fc10007f03d01d80dc037), (142,0x26c0b603b01d407003701a809804a016), (312,0x5301fa0e006e83540e206b030014008800c), (314,0x7a03801b80d806a832413208503c81d40c0054), (353,0x1c00b50528180052025), (383,0x7d83d81b60d806b834818c056), (458,0xf606c035c1aa0c6062825812a056), (466,0x30417c0bc05c02c0080021), (474,0x4001820bc05b82c0140040), (485,0x14e06701c80dc066032014009e04d0230108044012007002800c004), (486,0x7c03c01c80d806b83401920c405402200d0048), (494,0xc445e7), (500,0xa703380dc050027812808c02f), (504,0x14e067031814c07203701980c8056028013c09a04802100d804e022009002800c004), (505,0x77030416e0b0057829811c02e), (512,0x14c07003300d8060028012808800c), (513,0x326179c17403a), (514,0xc985bd05d0288074022), (515,0x32616f415e0ad0558288074022), (517,0xc985a705782b41560a204f00e804401e), (518,0x64c2d383801600ad053027811c07f03000fc06e02e), (520,0x6c02e016e0a004c822010e018), (524,0x6c030416e0a004c822010e018), (526,0x29c0e006701fc0e206002f014008c00e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33b04a68285c11d208eb045c822ec15ba0f2507948272413b6092104c58398c12f2097302be80a9c06b2036301e9810ac14ea092301dd81dec08a60475021c812640b8e05c502de8109c084200e5017282a0c09a3040507854133607ba0f10821cc276c1172092104748262c1f16097304cc826e40bf604c304d580d9406a609f5051882ce40c56062503078138c083a0d410172811641c4e004e819dc276c1172092104748262c1f16097904b9815f4133206c3014d826e40bf604c304d580d4c085609f504e28170c09320a31059582ce40c4a04e306a081164009e033d023f800c414b202e5021040486137e09c504cc822ec11d60923017781b0c1382029b04dc817ec098609ab019982b7413b602a701ac80f4c06a6042b004a801ac13160eeb077383b941dc20f010218825e4124208e9045c80e7c077604c7019d804841e4a0277055a83ca408720493024c8139c0b0a0d930633825840c1e060b04d080dc406220c1f0265c01e41f0504c784a681316031204b38037836ca0243036304cc817ec0ef609db045c8248411d2098b07318114c08ea092304bc83bac117608eb017780d4c15ba0f250794810e4137e09c50261826ac0666035501ae810ac13ea0a75077383b941dc20f0102598124c0312006f044481264024200a702c2803f412c104c385d5830620677035d04fa801dc00460a1107b98183c0c560d93059c8139c093205c3019d412ce137e09c5019981dec133205fb056e8276c06c603530215822ec11d6092301778262c1dd60ee7077283b841e0209790490823a411720f25073183ca408720453023a8124c093204dd02738364c0c4a060b0593812a60a4a0d25024fc2fdc0ed9049982f6816ec0be5049384e483b64139a0ecf07898172c0b9205bf021080b941e160f1104e583b4c1df20a3b0666811440b62047d837c8126a08eb0a0d058582ba41342067d022fc1bec04190453855c835ea087309c902fd827d41dce0ee5077083c041db209cd076783c4c14620b2b059c82dc416da062502718350408b2004f000f80fd6199a0f0b051e828ec1e2209cb076980f0e1dae0ef9077f82d4c1c9d00a9877883b8a012b09bf053a801ac138209c50218825e4012a03f501a380d241a620c1d019a80cbc066e094d00548054c027e014f0099825841216097302d482dd4055305c302f9402a6129a09ab058e82664175609b304df829d4117608eb049180bbc138209c502188262c124208e9045c802a412160b75059e809dc15ce09dd0303819540cb20bbd0154810940d7209b9017181ccc16d60525026680f0c086f039d01dc40f0e078603cf00508029413e20ab7060f810d619ea043380e583562084b09b3045d823ac124609990177818ac0c4e0bdf031b830ec134102a984cc8181c13ba0bab04e080a5c055209b90685818ac08d60bdf06b78055617d207528054c253413560b1d04cc82eac137e0a75045d823ac124602ef04e0810c4054e09f500aa825cc0b860525026281324098e0ae706798028404ee038301c2802a407860b3d04b080ee414620b7502d4815dc073a004504dc800440c06054b0579812b40ea6062880aac27d4138202a704a6826ac163a0bab053a822ec11d6092301778248413160eeb077383b941dc20f01076c827341d9e0f1302188080c078203c30050801ec00ee052502e4816fc000a0ae70303819540cb20bbd068082d54167a0b0d06b580552000b08eb045d823a411720add013b83c94167a0f29051882dd416e2004700228007c000a0ccc81fac02541366006b045d823ac12460999017782704137e09c50218825e4085603d301518054c027e014f0099825841216097302d482dd40be605c302e3817140b7a094d019a80bcc05ea03b101c281084076606b904dc8326405c609ab05d580f7c090e0447022182b9c16aa09dd030382c5c1946065b032a8133c0c66076a81efc15440abe049481d9c242c124608eb045d812441ae60469022382b9a05e70297015480e34137102a381e9822ec11d6092304cc80bbc138209c5021880a8c121603a301dc80e74073e02f281d1c2704052e02a90133826e40776038d01ccc0e7c12e502a381ac80d5406ca03d301a9829d4117608eb04918266405de09c104e2810c413160921047480a9c13ea0203017a80ee41a7e00a1004f825cc1576036f01c280e740742039b04b0826e40b52057701618152c002200b10573827740c1a0d3702688328c1ade043d02b5826ac129a0a1905898171c06660279007281ae4008a00490530800c4039b01cd06378072405170ad30115409e60d4606a505dd80ae2016309b904b98262c124208e9045c8276c1a7200b0804ac22ec11d6092304cc80bbc1382097901d1826fc14ea08bb04758248c133202ef04e08271408620979004a80d1c06920c1d019a80cbc066e09ab04a682eac163a028b048582dd40d820b3d0079809dc04f209b88145c0a2c129a09ab058e82664175609bf053a822ec11d60923017782704138a043104fa80a8c0d5a06c104dc80e74077203c101e1802840732094d04e08262c124208e9045c8276c04ee0b3d05188011c1abe002504b983e3c1a9902a384fa80a2c129a09ab058e82664175609bf053a822ec11d60923017782704138a04310079826e4073a03b901e080f0c0142009f015180e6615ce09dd0303813340cb20655065182ef405af02e30166c2d940e6502a384cc826fc0bf602770312818ac167a0be7051882dd40ea600450258811641a81028b84a6826ac163a099905d5822ec11d60923017782714137e09c10361803cc1372029b048582dd4167a0277013cc2b9c13ba060703158189c0cb2065502fc82ef405c6075303998132c16ca0ca2813bc2c2416160155849c80406064209a08079c253413560b1d04cc82eac11d608bb030180c2c0caa09a1038d81c8c06420939000e80b32012b09bf053a801ac117608eb04918266405de09c104e2810c412f2035301e980d54012a02f501dc81dec073a039f04dc825cc0d5a038d04fa803cc0141) (ReplayFast.packedGroup 3 0x102c3c941e52033b04a68285c08ea03af01cb80e6c0872049902e3817140b7a0db3007281104040a04e5850682c1c09b90205804b80244133208bb04758248c05de09b902fd8130c13560a170474822e415ba0f2507948272413b6092104c5833d40666036504fa829d41dd60ee7077283b841e020ed904e683b3c1e260b3d05d78268409b20d9300e480fc40e9a04e3011583e041a8202050228813761a3e0f78826cc26ac142e098b077583b9c1dca0ee107808248c11d608bb04908183c0c32041d06a480b9409420f0b049c8135e1e2200ab02014134e1df20ed2821cc2cac0871047584cc81b0c1382029b04dc817ec098609ab04e2810c40666))
def a11 : List (Nat × Nat) := [(2,0x2df04601c00d006082c013c08e04402140e206d03001600aa03801b8064010006), (74,0xfe07c03c01c00c205802a00d00600280120080029), (84,0x3771a741b405a), (88,0x4601c009504281e40ea06002c01580700360138064028008), (121,0x1dc0e006c035c1aa0c105802200e206d030013809002e), (128,0x1c00cc03881b40c002d), (144,0xb883f81f00f007003541840b004c02140d006002c814009004001c00dc052019), (170,0x3e01e00e907202a014e068), (230,0x14e08b833818c07203701980c8056028013c090042015808801c006), (258,0xc985be0b884b81fc0fd07c03801b00d506703081820b805b82c0152098049022811008604282000fe07903881b80d806803001640ac050027812008003801b00c00520190090028010006), (315,0x1c008d04281c40da060), (316,0x7f03d81c00d806b833818c09e04b01fc0ac04f), (325,0x14e06701b80d6050027811805600e), (337,0xb883f81fa0f807003081820a803881a00c00550280120070029), (340,0x6082f01700b705802bc140040), (358,0x3f81c00df06d035812e05e), (363,0x7f03801be0da06b025c0fe057), (377,0xe006082dc11007903001640aa018), (413,0x5c41fc0fd07003541600af054826011008504001e40dc06002c812008003801b00a4032006), (460,0x1c00b603f81e40ee060), (465,0x17807c038018208804001fc0d006002c8154070018), (473,0x1c00d806102e016e0b505002200c0018), (481,0x1bb8c98623061016808403a), (495,0x7a02fc1780b805b82d414009904a0220068018), (506,0x3771930b7c5a72c9830814409e04e010804401e), (530,0x3801b00d4068032c18c0c204682100c0048), (537,0x55828c0d606301fc0e606602f01600ae0550270120084006), (538,0x2ac0d606301fc0e606602f01600ae0550270120084022009002800c004), (539,0x17807c02000fe07903401600ae038), (540,0x17107003601aa0a9050826011008503f81c40c00560280120070036014806401c006), (553,0xa203800ea06002a012008a004), (559,0x2980fd06e835419806c028013408800c), (574,0x7e83541780a004e825011801c), (585,0x1930b2617e07f03f41aa0c105f82bc1440a0046021410007f03b01b809e022), (588,0x3f41820be05c02c0140040), (591,0x3f81e00ef073033815606e), (596,0xfe07803981c00ce05f02c015e0a604701b80c002e), (601,0x9702b80e204f01f00dc05e029), (609,0x3601ae0cf0648310110048), (610,0x9702b80fe07102780dc05e029), (611,0x12e07002b80fe071030013c06e029), (613,0x17107301d80dc068033811806e029), (614,0x31116f4144022), (616,0x326169c1740a204f00e804401e), (617,0x32617ec17403a), (619,0x32616f41740a201780b4056022), (620,0xb4e14e070035c1a20ce064831c1840ba05c02c01520a604f02140fe071030014005e02b), (622,0x16f8b2617104f02700a003000c8038018008), (626,0x16f8b2617104f023410a050018006401c008)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2704858087c04c60b7502c781b04091e096105738126409220445022680b7c08da0b63023482be408d60afb057a826e4061609a1004d80d1c06920c1d019080cd4066e09ab049c825340a520bab0279816060cb2065502bcc2ef416a9009b84e2825cc031a09c1021882664124608eb045d8248411d208b9021580f4c06ba0c9901dd809d4023e011b04d58253401fa00ed004d82eac0b7e0ef9059e818ac1da60a0d02fe8272c1ede0f11079383ca40acb09c907838158614720f0a8013c0254137e0a750035822ec11d6092304cc80bbc138209c50218825e413ea002701a380d24183a0335019b826ac129a0b1d02a1815240a76097302abc12d407e5054984d582c74175608bb04758248c05de097905ba8163c167a0499013b8172415ce0607032c81954177a087f03994150e133206ad0079414ee129a09ab058e82eac117608eb049180bbc138209c50218826e405360d5f051882cf404ee0ae704ee8181c096e0d03032c819540a4a0b63017ec2ef400ab02e303994009e012a09bf053a801ac117608eb04918266405de09c104e2810c412f2042b01e980d7406b20027057380b7c077202fd036180a9c053609b903068025c12e60055001e811ac04ea034304a64025e133209b9030682774117608eb049180bbc138a09790474822e40afa04bd023d835bc087a0ca3063d8253416460a190589826ac0e96074d019a8126404f205c702de81e24084e0421007282f6407d60ad7054180b6c05ca02e7056881ee40d5203e10330831041f690055845d823ac12460ae704cc826e40c1a0979017780b7c06ae035901ae80d4c085609bf04e2810c400aa009704a68131c066a018904d58108417560d0b058b81c940a2f074b0289c196c09f306550273c2fd40ed5009784cc822ec11d60923017782b9c1372060d01858268412f202df04ee80d9406ba036301a9810ac13ea09bf04e2810c41dd6098b0490823a4117204b7058a80d0c08f6047706ae809d4012e04e702c28364c1a16096102fe826ac06e203810199813dc0a4a0d2505fb81db415560003002782894143e0a610532813e4030a005d067a8346c0392050f816d8107200bb005d07b7413e606ba042b008f8109c084200fd007682a5c1ede0d1a8001c0ccc01fe000700018047c19ea0c1f00c28062c039201f301888346c045e0a91010a413de031a05bf0277c1364023d0097845d823ac12460ae704cc8183406860d5d023b811ec162a02ef01858268406ae035d01a9810ac13ea0a7504908262c1dd60ee7077283b841e020ed904e683b3c1e2609c504bc823a41172049900c6816fc023e011b004b8136413560bab06858130c167a04e302fe8283409de004f07b78298414ca0f27079482724199a0f0b058683c44127209cb01908032c1da60a7f077c413be0ef6000f007f8258409cb05a902a5413661dce0ee5077083c041e560ec901998109c08420a97054080b941df20f15076983b3413960ed107888356c1e160eff04e483b7c1e520ee3079383bc4169a0f050102c29940002004e802ac2664117608eb049180bbc1372060d01858268413ba09f504e2828c416460b3903158189c0bf2074b02718137c09ce043d023d83574009e0275000782534164609b903bd826fc14ea09c50491823ac1176020504d5810e40a4a0d2503b082f640cc60681036f834040b3a0b99027d80152001f045b00078258208730b390591816fc01220d01019b80cee0e3606548102c1dec138a09bf0475822ec066600910102409d603120dbe8102c26fc138a03330591826e414ea09230475822ec0a4a0d2505fb81db417b2087903298221c0cc60681035581b7c18060d0102ce8015609e60557049c8258414160321002a8032a0123077b02f281774031a05bf02138340407d606df03dd81f72004f03d3004a801ac117608eb04918266405de09c104df827140862097900138080c05ea03b904b980e740afa09b903568024416ea0449073040246138a0999045d823ac124602ef01ce826e40d5a05fb0261826ac0666097904b9815f4073603a101cb82b7406b2035304fa829d41242098b077583b9c1dca0ee1078083b64139a0ecf0789823a41172012104a68285c040a049902e3817140b7a0db300728110401220071079283ca404ea04e5059e409d611d208eb045c822ec15ba0f2507948272413b6092104c583614138a0999049180bbc137206ad02fd8130c1356033304b980d9406a60baf026c8268407e2027901bf80e0408fe0d7704b0408160bf609f5051882cac1672004503128116409c60d408090c0e741372097902be8170c067a0499005dc28c4008d002784e080a6c137202a704cc81b0c06b203d3004a801ac117608eb049180bbc137e09c50218825e40bf604c304d58009c16ea058f022481264092e04670237825cc073e04c701dd816fc0ef60cd7013a4009e137e09c504cc822ec11d60923017781b0c1382029b04dc817ec098609ab019982b7406b20365004a829d400d6043104bc823a41172012104b9815f4004e0f25019d808141e52094d07e1809dc13920a17021c812640b8e05c502de836cc01ca0441004882cf4175e04d904d08364c064204e30053c24e400db05ad02844009e12f2097302be82664117608eb049180bbc0d8609c1014d826e40bf604c304d580d6406aa035304fa8284409de094d00388039c01c600a702e3801b409320a31059582ce41ef20d410312802ec08aa0459026f824e4009e0e6b02d68009c0a22056b0442813e41806053c8277c25e412e6057d04cc817ec1382029b04dc81b0c06aa03d301a9827d4117608eb049180bbc0b8604b5024c839ac14620b2b059c818ac0c4a060b03a68138c1a820455022c82584009e033d04f18009c077600a7071b803f400aa0c03049c82f640a7a047583ab8353a040b097904b9815f4138a0999045d823ac124602ef036182704053609b902fd8130c13560333056e80d6413ea0a7504908262c1dd60ee7077283b841e020ed904e683b3c1e2604310474822e40409) (ReplayFast.packedGroup 2 0x35304b980484129a097904b081614073a09b901d0822ec11d6092301778285c01360ae704ee834dc033604bd0306809e40ad60b67021e4026e129a097904b0816140b52097301ac80d4c094a054b022b802c4008a00e305188171c09310027804a826fc14ea006b045d823ac1246099901778262c1dd60ee7077283b841e0209c104e2810c412f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x41d00048138e19ea01c88058c25e412c2058502d482714073a09b904b9827d4117608eb04918266405de00b104d58066c1a1604c305738138c089b0af102a5402c6138a) (ReplayFast.packedGroup 0 0x2c4c0b94008a))))
def a12 : List (Nat × Nat) := [(1,0x538298136067033018c0b603f81d80ea07203881980c8056028013c09a048022010807003701a808803201600a8048014006), (7,0x1c00d504a8180032015), (19,0x1fc0f807803801aa0c205801a00c00500240100070029), (42,0x7f03801be0da06b02780fe057), (46,0x171042011006a02900a0030010005), (54,0x7e83b01820b0056829011802c), (72,0xbf03f81fa0d506082fc15e0a1049022810007f03b01d40dc037), (75,0x17e09703f81fa0e006c03541840b705802a410e08003b01d40e206002b0120080030), (77,0x5c41fa0f407002c015c0a904c02140f207503701800b005602000e006c034018006401c008), (83,0xfd07603801820b005202300c002c), (88,0xb883f81fa0f407003601840b005482600f207703a81b80c0058024010007003601a00c0052019), (93,0x8c028413005801c006402c008), (144,0x11807e838016e0b005782a413007f03c81dc0c005802000e0032008), (258,0x8c026007001d00c8058010005), (314,0x13605b01fc0ec03801b80bc052016), (382,0x7f03801be0d606582780fe057), (413,0x77036c1ae0d0067831811c04e), (540,0xbf03f81fa0d706a833c18c0c105f82bc14209204502000fe07603a81c409c037), (550,0x7a03141780b805a829010a034), (570,0x7e83ac1760b0056829011802c), (620,0x1bb82fc11807f03081740a204f026012408a04202000fe076038813c08403e01c00cc04401900b0048014008), (625,0x3180cc056024011c084022009002800c004), (626,0x7e83d01820b805a8290128034), (627,0x3f81e00ef073032c15c06e), (631,0x6ee0bf04d82300fe06102e816c0a204f026012408a04202000fe076038813c08403e01c00dc04401900b0048014008), (635,0xddc17e09b04601fc0c206082fc16c0af0510278130092045021010007f03b01c409e04201c00dc04401900b0048014008), (636,0x7f03c01cc0de068033c1960c605702380dc04e), (647,0x5381c00ce03f81c40c005b028013c08c00e), (649,0x3f81e00e606f034019e0c605702380dc04e), (651,0xfe07803a41bc0d0067832418c0ae05482380dc04e), (669,0x7f03e01dc0e006b03241840b005482600e206d034018009c03801b80b8032008), (673,0xee070035c1aa0c105802200e206d030013809002e), (676,0x1fc0fd07703801ac0c906102c015e0a904c81c40da0600270100052019), (683,0x77030416e0b005782a411c02e), (688,0x2de169c13c01d), (690,0x2de164c13c09c), (700,0x37c1960ba04f027012408a), (704,0x3b81a00cf06302e813c09c049023811404e), (708,0x5382300e0067031813007f03881980c005802b01540a004f0240108070022010007c0320120070028010006)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42b02138108415020725054b80ba400630f9f07d9827bc04090003814d826e40ef602a704cc81b0c138a039f01ac80d7406a6042b0496822ec11d609230177826fc08620eeb04bc8262c124208e9045c80ccc0006094d053880624142e0db302138108401ca008500438020c07d60ad7016d80b9415060ad1006682b9c0c1a009701858268401f60505001c8047c0572003b024c8161412c20381001880f9613de0c1e801dc17641696003a815cc2c4c08ee043c801dc2b5c013205d9079482e5c17260f2701f0827bc07ca0031007a400e60076003907bc403ee117608eb049182b9c06ba0b2305b6810f41aba02b9008f4033615ba05fb07928137c05ce0f290778816541dc60091876f83bfa000709bf04e280ccc1372077b01cf80d5c06b2035d01a9810ac125a08bb04758248c133202ef021883bac12f2098b0490823a411720003053880624142e0427021080b6c05ca059f0573827740c1a0343004b80c2c1aba047704d08046c023e0091006882a040572049902c28258401fe00f1007e803ec019a0b4b05218136413de0d1a8066c3bac124608eb045d8262c124208e9045c8026408c20f2902ce81ef41e4e0c490502813cc019a0938815cc27140666042b021080b9406a60eeb0491823ac1176098b0490823a411720b71015c8026401e20f2904b083c9c0a6e09ef026c4167e06ba02ef056e817ec09be02e706c183bc41dc60edf077f816541e520f2500418008c0b12011b0307815f40c560b39024c416561dae0ed304e583c4413920099078383c3c169e0593851d816361d9a0d5b0768416260106002302a4c27a41ee5000384dc81dec138a039f0496822ec11d6092304cc80bbc137e04310775825e4131609210474822e400060bab058e8342c0986060303a581d340bf605f50573812dc06860d5d023d811dc01220525069281d840ca60bd9033181aac17fe0c03015c81264167a058504b080dec09c205b1058681be40a070cb903ec41386141a043f02d6813cc0a060c6d03ec40ae606a60eeb0491823ac1176098b0490823a411720a3105b88048401320f290793827bc009e000f00038369412c1001f82c281542000709bf04e280ccc1372077b01cf80d9406ba03630496822ec11d6092304cc80bbc08620eeb04bc8262c124208e9045c8007c15ce09dd025b81834162a043d01858357408f6047704d0802440a4a0d25025482f8c15560bc105f5834541b2606270276825840bfa0b3901b880e041a46000302798118414860b4d037c834740cde02b903554118616aa04610622404560cc206808048c2b9c13ba033301ae80d4c085605cb027b8109c0842011f04f782a0405b602e507938346c01130f29052180262003f09bf04e280ccc0ef6039f045d823ac124609990177810c412f205fb026f80b9c01220d83024c8161412c2037101c08007c0c560d93059381d2c09b604a8800fc26640bf60add04ed826fc138a033301b280d4c117608eb049180bbc117208e9079583bac1316092103078182c003e011504f482844044e0f73016d80b9401120ef1025483b8c164e0b1f058c83b7c0c4a0eff027083b5c1a820ed3022c8272c009e0f110229c299407eb0f0b078240246133205fb056e826fc138a03330215822ec11d60923017782ce40122062b03078182c07e902e7836f808be0cc20684808ac26fc138a033301b2822ec11d6092304cc80bbc1dd6098b0490823a411720e6307928114c1e52011502548286416320227017280262022b036501b182664131609210474822e409b604bb063383e0c13420c1f0188807cc04560a1b02004007e06ca042b00158007c00460f250794802641632049d0173810840852022f008a82b3c0a770f83060f4137e0df20451033e40fd6137e09c5019983bac124608eb045d8262c124208e9045c828c416460b7105b68048401320f2907928008c13d20a1107b98022409510121850a8007c031600ed817283dfa013309c9077383b941dc20f01076c827341d9e0f1301fa4025609e204eb0575818641679003181c0803b401fe0d1705328013a004f006b045d823ac12460999017782704137e09c50218825e414ea0095001381644027e014f004c804cc12c2090b04b9816a4043e0b7500f7826cc093203b304dc80bcc0b8605c701ce82534066a0349021580f4c06b20c99017a8038c13560385050780f7c090e044700c982b9a004f009504df829d400d608bb04758248c133202ef04e082714086209790013826cc0062034701a483074066a033704d58253417560b1d00908242c16ea058f024c82cf40b92027705738181c06860659032a811ac177a0125802a826e20243097904a6826ac163a055704b98048413560b1d04cc82eac117608eb049180bbc12f20b7502a482cf40d720603013b810940cb1012184e082714086209b301538080c078209f504a6826ac163a099905d5822ec11d6092301778248413160eeb077383b941dc20f01076c827341d9e0f13029d8180c0cb20655039181c6c0242068f01a182b9c000a02770011802ec1679012184cc8180c129a0b1d05d5822ec11d6092301778342c09be052502df83404167a02770212400c6117608eb04918266405de09c104e2810c412f203d30018802c6074603b901ce80e7c0249003181e9822ec11d6092304cc80bbc138209c50218825e4054e03b9069f8080c05ea039d01d08258412e609b902c2800c416ea046f035c81264092e05c5022382b9c0336060d004dc09e41355003184bc825840b0a05a904e280e741372038504b980a9c13ea0353053a822ec11d6092304cc80bbc0242094d019a802c40c2e003104d58066c15ce04a5004d8152c143e01cd822b80112006303530153825cc0242094d019a825e412c2058501bf80e14073603a101cb80e7406b20365045d823ac1246099901778262c124208e9045c8285c01360ae704ee834dc033604bd02b58171c01ca01cd02c4800c4009200110004838a4183e058b8056824e20b13036501a98262c124208e9045c829840b11) (ReplayFast.packedGroup 3 0xfb849c81a7c0642065b00fb808420063077b04d5822ec11d60923057382c5c13720663016382abc13ba0353021582714131609210474822e400620085021480fac0f6a00fa8163c2dc40df20271859e8081616ae0680807dc22e411d2092104c5822ec11d609230573827741342050501b180d4c1dd60099027083ca4167a0f270518827bc009e000f000081a041f6a027101f0402160e4a02e8801dc0d740076011e8041c26841372099904d58180c175609c501cf80d7406c6042b0218823ac1176098b0490823a4117205cb021c8046c023e0b3d056c828340076032f019480cdc011e0543032a8196405920fb90106808440e3601f701bb81bec1b060a430163400ee06a6))
def a13 : List (Nat × Nat) := [(1,0x2e20fe07e83c01c00d506102c013007903a81a00c0059028013c09004001c00dc050019), (15,0x7a03041780b505902a4128034), (19,0x7f03e01e00e006102c00d00600280120080029), (24,0x5c41fc0fd07983801b00d506803301840c105802bc15609e04c022010808003b01d40e206e03001680ac054028013808803a01c0078032016), (28,0xb881640a003000c805c01c00c), (29,0xb883f81ae0cf05b026010007f03b01b80c0056027010807c03801b808803c01900b0048014006), (65,0x17107f03f41c00d5066030417e0b605802bc14c09804702200f207503881800ac054028013809004401c00dc05c02800f006402c006), (66,0x15e06b833c0c005f02d015809c01e), (68,0x1bb8ad20c20510278124042011007803a012), (72,0x34e192c184042), (74,0x32418e0b805802a414c0a0047022010a028), (76,0x6ee2c9830814409e04e010804401e), (77,0x7f03d81c00d806b833818c09e04b01fc0c0056), (88,0x5e01f00e0064830415208804001fc0f20680300154070018), (102,0x37703f41e80d806b83541920c2051024811408502d015008402200f0048014006), (118,0x17104f01fc09e03e010007c02c00e), (125,0x5301ee0e006b834019e0cc06302b012e08e03881800b6050027013408800c), (138,0x7a03701b60d806b8354128054), (144,0xb882780fe04f01b808003e019), (146,0x7f03801be0da06b02780fe060), (230,0x2300b504c025410a05801c0080032008), (258,0x7a03701b00d5069027411a054), (279,0x7a03701b60d806b8354188054), (312,0x7a03701b00d506903401600a004e8238110054), (348,0x35c18c0a604f822010e006), (355,0x7e83d01b00d506903401820b004e8238110054), (371,0x7e83d01b60d806b8354188054), (498,0x1c80d406603201080440190090028012006), (506,0xb7857d04f027003c01c), (553,0x16f0afa09e04e008403c019), (560,0x3f41e80d806b83541740b404f027013009204502100a8014), (623,0x7e83d01b00d5062027410a054), (641,0x3f41f40f407803a81c80dc06602f015807c), (669,0xb883980ec07203701a80d0064023010804c022009002800c004), (676,0xb8821808c02600c805801c007), (708,0xb8821808c037017806401c007), (709,0x1c00ac035818005e02b), (710,0x325174417403a), (713,0x325174417401d), (714,0x6ee325164c1840a204e010804401e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b701a180ae41aba046b00418094c058e0467007980cd407df03370292403ce1356077b04cc81ab4117608eb049180bbc137e034901a8829c414e60fc301f7803cc1a4a093903b0813cc0b5a0c8c827ac1b7c0fb10253812c8094c0406004b81e08012600920a2900254119e1356092d04df823ac117602c706c18119c0e36029d032a80dc612720d3500fcc29cc0691006783bd82664117608eb049180bbc0d5a09c504e0826fc0862092d006682b9c0c1a030b04d082774131609210474822e406660c1d01a88289c14560a2d0538829cc1f8603ef055a80c44129a0939025b82c540686029d015c831cc1aba046b04b0835fc0706037100fc834940a4a04f3003382fdc09520bd905d5819240ca60663016381aac16aa0bff036f8335200cf0aab03a58307c1b2604ed00338001c09c305fd0231c3da4009d01f9845d823ac12460ae704cc824b40c1a03430235824e405de04b70639827740572029d02d682c540d5a01f902318119c0df20b0d03eb82cf40bc6061d02754119e0b7e08eb045d8360c08c206df03308003c0d01046382d681ab405de062b06c980b9c165e074b06c18142c0df204f503ec831dc0d0901f982d682cac16e205e5070240336133206ad04df817ec098609ab0043c0ccc183a0351053983f0c04ee09390021c16b4007b04a102844000e004e092d0035822ec11d6092304cc80bbc138209bf04e2810c412f2042b01e98000c1216021f013182dd40b1e06c104b082b9c09320491024780bec05be0ca902348118c15f2046b057d82bd4088a077b01bd825cc09d604f104dc806340e9a0c990691826ac0b5a0bab059e818ac0a0e067303ec8320c1922065a8001c0d6407a6042b0013824b400d608bb04758248c133202ef04e0826fc138a043104bc81364137206ad0001825cc0afa03eb04d5807e416ea046f024c8125c0b86044904a682b9c14e202df004b80eea0007099904e082714137e043101e981364137206ad01ac80d74085600270496801ac117608eb049180bbc12f2098b0490823a41172039f01018000c077602a7001f800f416ea058f002181dec0932018d006682b9c13ba060d023580c2c068609a104a6829c4066a00970213810840236011f054b8021c15020ca3015c810f413560121050c814141ef100cd82c782dd4133206ad0215822ec11d609230177827140bf6044902618137c05ce049704d58360c199604670199825340bb2042105388285c0b3a00cc826cc0e74053603b881f5c0bbc0d5a06030261817ec15ce09dd0193c2c5c097a02e9823d810f203f3092d04bc825cc0afa035901e9822ec11d6092304cc80bbc138209c5021880ccc05d203b701dd81b0c054e029b01d080b7c13720ae702fd8130c03f2094d05388285c07d606890193818ac16720b2f024c8171c1b6604c1027882bbc0d060661024d8332a064f05fb0496825cc0afa08eb045d8183c064e04f1057582bbc0d060661034c815ac0b7a0ccb06808126e148605b1024d407e6133205fb014d826e4054e06c30496825e412e6057d045d823ac124602ef02e1812d41c6e0499027882ce415de01f9031581a24067b0699034140ba6138a03330496825e412e6057d01e9822ec11d6092304cc80bbc1382043103bd80ba4129a0a71050b80cf40772039d016f826e415ce03eb01c1825840b520477822a810e6094a054a81f5c2664117608eb049180bbc0d5a05fb0261825e40afa0365026f80b9c19960499051882ce416da0d010315816740c1e00cd011340cf60ef6097902be80d6406ca042b045d823ac12460999017782714086206c3015380a6c075e09b9004b82b9c0bf604c3026f80b9c19960499051882ce416da0d0102ce803340c56060f020e403360bf602e7026f822e411d208eb045d83cac1dd6092304c58248405b602e50778803341dc609e9076f83bfc1dae0ed304e583c441ef20f0b078282824140e09a1049c81284195902e983bd824b412f2097302be80f4c06a608bb04758248c133202ef04e2827040b8604b5024c813c414620b3900fc80ee4073a02df04dc82b9c0d5a033d000580964009501f984b9822ec11d6092304cc80bbc0d8602a7014d826e400160ae7007fc183408f603428005c15f40bf60aef0315819fc0d320697071b4000e07a6042b0013824b400d608bb04758248c133202ef04e0826fc138a043104bc80e7c040603bb036180a9c053609b90001826ac17560d0b02618180c0e9605fb057382c5c0016094d019a80624084207250289400c609ce065a8005c26ac117608eb04918266405de09b90261817ec15ce0b1704ee817d4134205fd04968342c0e9a074b030182eac0ef609c104e280e7c06ba042b02188262c124208e9045c812dc068602b906ae811ec010602c70005829c4066a0189021381084023e003b01f5829740e4a0a97052b8196c0d560c9103c88300c00620a05007ac27bc1ef10031854082b5c1342036301a98262c124208e9045c83e4c1f4e00f501f0803fc159201f900278288c0801000b8491826e41356099905d58180c125a08bb047580bbc1a16074b03a68130c0bf60ae7058b80d0c0106047b06ae82774096e02b902fa82684138a039f01ae80d4c0856098b077583b9c1dca0ee10780810c4124208e9045c800c414820a3f00c5829840236011f056c8002c1a4a052505fb834d417b20427021081ed407d60a5d01088281413de004f07bc8001c14e602c984b080a741271021187c783e9c011e01f7855080f8200170a39051f81dec0b7e0439077c82cf41da6000b007dc272c1e210083833181a5417b20761032a4002e141a05bf01638360c087e0f07036f80a741e52068102308002c1e4d0031845d823ac124609990177826e4135604c302fd82b9c125a060301a1811ec1aba09dd025b80ae4162e05f504d0817f41a16074d03a582eac0ef609c501cf80d8c08620eeb04c58248411d208b90041834940a4a0bf7069a82f64155e0663001d80614058e0099079483c9c140a0031052482d5417320b9d0279803ec0edd) (ReplayFast.packedGroup 2 0x8b9060e828ac145a0a73027b8013c12720d25014e813cc12c20007079383ca41392040d02774019e117608eb049182714138209bf02188266405de092d006682b9c0c1a025304a680d0c08f609730033803ca04a70a710655403ce1332092d0356822ec11d609230177826ac1a16074d03a582704137e0431006682b9c162e0bab03bd8183413ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8b9015380124001a000904b083e3c053a008f049c80cbc03f1000784b9822ec11d60923057382534162a092d025b8262c1dd60ee7077283b841e0209c504df8248411d2) (ReplayFast.packedGroup 0 0x79c2fec0a51000984df810c404a6092d04c58248411d2))))
def a14 : List (Nat × Nat) := [(1,0x2e20fe07c03c01c00d506102c00d00600280120080038), (3,0x17e0b804d82300fe07803801840c105b02c013c0980440210100076034018009e03801700a0032016), (4,0xb804601e00e0060829813008803f81e40d006002a8140070028013806402c006), (5,0x7a03601ae0d506803241820b705782a414a0880428150090036), (24,0x7f03c01de0e606f034019e0c605702380dc04e), (30,0x7602f01600ad054823010a02c), (33,0xfd07603041600ad054823010a02c), (36,0x46013005801c006402c014), (37,0x5e413005801c006402c014), (51,0x5c01fc0fd07c03c01c00d706a83081820b003a81a00c005002400e0050019), (65,0x1cc0e406b83541a60d006783181840af051025c11c04e), (67,0x5c01fa0f007003041600a904282000fe07103401800a004f), (102,0x17007e83c01c00d706a83041600a9044021410007f03401800a0048), (121,0x7703ac1960b0057829811c02e), (122,0xb8814006002000c8038018005), (125,0x2fd16f4144022), (127,0x1ae0c905b82bc152087), (251,0xbd03e80f807b039019c0b403a), (252,0xb803c010007103701a00a002d), (264,0x7d02980f807b039016808403a01700a004e022009002800c004), (297,0xb803c010007f03881a00a002f), (356,0xe006082a414c08803000d0058028), (372,0x6b831816e0a6047022010e006), (403,0x6b833c18c0b7054822010e006), (414,0xdc06c035c1aa0c7062025c128054), (440,0x5c01e00ef07002bc15808003881a00c0050), (501,0x35c1aa0cf064830816e0a90510248114048), (503,0xbe05802bc14c08e03f81c40de02e), (540,0x7a02f01700b5054825010a034), (561,0x4c0210088038012008003201600a0030010005), (563,0x17007e83d01e00e006c035c1aa0d206803181820bf05802bc14c09e04c023811008404001a00c00540280138050019), (571,0x7a03541780b805a82a410a034), (589,0x3f41b80c1050027412808c), (620,0x17807c02000fe079034015c070019), (624,0x1aa0c90628260108038012008003201600a0030010005), (634,0x7e83e81e80ec06d835417807c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e9045c80ccc193202dd021482b5c00260a1700c7802641e520f2704f7800ce14060f788009c26e4162a096104ee80da406a608bb04758248c05de098b0490823a411720d250292812a417ee0ca305ec835740a66028302a88199c1536045b011f8013413de0d968004c164404c6014104b0800160b520779023b40006004e092d0035822ec11d6092304cc80bbc138209bf04e2810c412f2000104d9803c404a6094d00028277415ba04b7058a80024121600b105ba8163c085a03c101e3832a409d604f1024c81d340b8605cb02e4825cc073e003304d582eac0c0e0ca3020682cf408da046b05ec828340236011f04dc8004c066e029b832a806ae05fa06588009c2abc085a09bf04e28094c125a098b0490823a41172034901a88109c08420a2b053982b2407da07b5054080b6405c20939010880f84191604a307da82684002601ab07b5400ce12f2092d04858163c136609bf04e2810c41932003304dc811ac1901000984df827141382043104cc801ac004e000104d9803c404a6094d000282c54125a04b7045d823ac124602ef04bc80a9c00120525069a80d24145a0a73049c80a7412c2038301db80f04053601cb85ba8163c0931000984e0826cc054e09bf04e2810c404a6094d058a824b4096e0add04ee822ec11d6092304cc80bbc0b8605cb04b980e7c0406042d01e080f1c006609ab05d58181c19460d5d008d8002416ea046b024582cf41372042500dbc19640cb60d350615400ce125a04b704df8271408620c1d064c828ac145a0a7304dc824e40c1a029d01a18258408d601b68002c26fc1382043104cc803c404a6094d0496822ec11d609230177825e415ce000f04d582eac163a01cf059e82dd412160979045d823ac124609990177826fc1382043100788094c129a092d05738003c13560b1d05d58073c167a0b7105ba828c41ae2003301e380f041242098b077583b9c1dca0ee1078083b64139a0ecf0789823a4117202a700e580a6c096a04bb04b980e7c000a03370164826e400520d5f008d827a4031603cf879280c4601320f288164c253413560b1d0293812e412f208bb04758248c133202ef05d58073c167a0b7106b8826fc0c060655032c81c6c17f60b5502ce8007417320b9d049c829cc068e0fc30190826840bee04c30314818ec0d16068d03a68136c17b205f10011c2abc0f8e076e8002c073c167a0b750518826fc0692035105158011c00460004814dc2534125a09bf0292834d406920a2b0539806dc059101cb84e080a9c137e043101298253413560b1d05d58073c167a0b750518824b40b8605cb04b980e7c039609b900148357c023609e9025d80022039708bb0475826fc04a6094d04d582c74175601cf059e82dc41b0605e102df824b40c06071b00e5819540a3e04f080e7c26fc04ee0b0901a3829cc127101cb84df8094c129a09ab058e823ac11760aeb025082cf412720d01053981c6c0692019b819b8195201e3092d045d823ac124602ef04e0810c412f2098b049080f4c06b200b10153803c4040603b901db82b9c12e6039701d080e6c06fe0383069b8066c0afa04bd04b0815b413560ca900d1813ac0a660fb903a682ab417b100b180588270201e309db01e980d4c125a08bb04758248c05de09c104bc8262c124208e9045c80a9c040603b901db825cc072e039b01c280dfc0706057d04b0816a4094a05530278813a40a960533025f815740e9a0447022b82f6409320aad05188307c13d200448019c24b41382097900198242c07460b7502c780ee40932039f0047c170c12e50033849682704054e020301db825cc0706057d025a82584000704a5027840006004e092d0035822ec11d6092304cc80bbc138209bf04e2810c412f200030129825340002090b010f8098c16ea058f03608258415ce0491065481264091e02df025b82c5408d60afb02348172c0b7e04450275813c41372030b04b981e341b06074d0691826840b5a003304d582eac081a062b05ec819e4155e07b306938021e01e205408019c1b7c138209bf04e2810c412460333064c80d44085a0fc3018d80eec0ef60c4f0003c1f640f660bd88000c26fc138a09c102188000c04a6094d0013824b400d608bb04758248c133202ef04bc8262c124208e9045c8001c1372039d014d81364085a03c101e380f3c006609dd025b82c54010e0b7502c781b041952049902758170c0b96074d04b983264005209ab008d8047c17560607020680c2c17b209a1000080cbc066e008f032a8073c05c601cb013f40006155e025301a480d44084e04210515828b406360311054081ed405b202e1002880f840422000107da4021e137e09c504e0810c404a6094d058a824b4096e09b9026c80f04085a029b01ce8021c0a4a0d3501a4828ac145a0d5f0023825cc005a057d02b5832a4083705730125c300c0f25008784ee826e411d605c302e58172412e60c990014826ac00cf04830651400ce137e09c5012982534125a08bb04758248c133202ef04bc82b9c00ce0b7502c781b0408920499024b8170c0b92003302404019e137e09c501298253412f2092d0007826ac163a099905d5817ec137208bb04758248c05de0067019b8155c12e6002900248021c0caa0659031480b8c177a073305b582db40a4a04db024c4021e08b20b1d02ab82eac0bf602ef03048181404fe0281020d80b8c02360657025d814940a520bfb012580b1c0e9a061b05ec81dc4010d02c78275813b40bc200cd857582cf2010f04df033e81b7c1b05006784ed826fc069203510515828b414e602770022824e408b20d128007c021c137d000784df8271413820431012982534125a08bb04758248c133202ef03568033415ce09dd030680b7c096e0b1501a180ae41aba046b023d8019c0776042d01e080f1c000e09ab05d58342c0e96074d00418103417b207710233834940a4a0d3501a4828ac145a0a7300278011c1272000f0153813cc0d0202c706364119e12e609bf02188094c129a018d0233800240235040d83b0803cc0cb1) (ReplayFast.packedGroup 2 0x1384dc822ec11d60923057382c5412e6096104ee80bbc138a0eeb04c58248411d208b90009826ac0c0e0ca306ae803c417b2076102978046e17f606588078c2b9c13ba036901a982abc0a66057102a88300408b6004d04f783c9c1b2e0f29004c8290405c200b1811f80a0a002709b904df829cc117608eb049182b9c085609c507758262c1242))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x98b0490823a4117205c3024c828c416720b7505b882db401fe09b900098095c04b20249011f80b8401320f290793827bc14060f6e811fc0a0c050e0d5d0078c184c0685) (ReplayFast.packedGroup 0 0x2704bd04bc825840b52077b01b4827141dd6))))
def a15 : List (Nat × Nat) := [(0,0x7f03e01e00e006102c00d00600280120080038), (1,0x5c02d41600a9053022010a028), (2,0x7e83541820b805a82a410a034), (3,0x7e83d01d80ea07303901b80db06102f014407c), (4,0x3f41c00d5064830415208804281e40c0039), (7,0x2e00fd07803801820b0054821410007f03401800a004f), (9,0xb883f81fa0f007303901c00d506483081700b705802bc1520a2049022810e08404001d80ea06002c014008003601a00b4048019), (17,0x8083f41f40f607983741a40b2), (25,0xb8814006002d0100038010005), (51,0x6b033c1920b60530278130092044021c02c006), (67,0x5d02d81680b3051024806e035), (71,0x1c00c105f82bc0c0036), (88,0x2ac15206b03480ec07202f01680b005702a010802c012), (102,0x3401600a50500238110085), (120,0x1920af054825810e047), (141,0x7703ac1a00cf06302ac11c04e), (205,0xde068033c18c08e03f81c40de04e), (213,0xfe07703801be0d6068033c18c09e04701fc0ae04e), (219,0x17e07f03801a00cf065031815e08e04001fc0ec071030015c09c03e), (229,0x3f41820be05802a4132040), (231,0x170078038011a08504001a00c0050), (287,0xab03581920af054821c0ec05e02c015c0a4019), (293,0x3f81f00f70730358166076), (333,0x7f03b81c00d6068033c18c09e04701fc0ae04e), (355,0x3a01a00c105f82c01520a6047022010a028), (392,0x1bb8ad20c20510278138092021008803c012), (487,0xddc0c20510278138092045021808402200f0048014006), (518,0x1d60d006783181600af053023809c02e), (525,0x7f03e01ee0e606b02f81700b705302580ec036)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49d004c4039e032205c5021080b84013100ad84ee80d6406aa036504a680cd4125a098b0490823a411720a17016e8061c00ea04cf0073802b400ae0189860f8028e037a0f82802bc27c400ae00a280c3c27741946043d0309810720113092d04a682704137e043100448242c00de097302bf811a4050e049104dc81b44086d006f819a8362400de0189066140226125a09c104fa813641b1200a104dc825cc00ea01ac8009c26fc138a09c102188094c06d203d3021580cd4125a08bb04758248c133202ef04c58248411d208b905738276c00260153009f8053c026609610485825cc043e03b30223826cc0da206b9024a80bd413720471023280ec4070a037f01bc80dbc138605a902a581544095a0af302998022413560141031481d4c17c60659032a80b8c177a0e0680a0c18240c0a0bd90556801c4183e0135803983e0a00e309eb00388283c1ee5008984dc822ec11d6092305738276c138a0eeb04c58248411d208b9064c80b74030e018f0141809fc046a01bf068d802241e49001381aa80f4c125a08bb04758248c133202ef04e0826fc138a04310009826cc054609c301bc80edc054e03a28009c24b4133205fb0009827d4121601298360801ae0892062b03128350400b70be70013c2f840ea5001384968380c013e000f84b08002600b6015e8000c22ec11d6092304cc80bbc138209bf04e2810c412f2006b0013824b40002059100048094c129a000f0573812dc162a0013048582dd4093205c304b9804a412c2029d049c829cc068e0349060e80c84066e09ab04d082eac0c0e0d6b059e8014e03de06588009c2534125a09bf00a0804d412c20973014e80dc40aad000f84df810c404a6094d049681644001e01cf04d582eac163a0b3d05ba8242c0282013504b0825cc094a03048004c25e4004e092d00008164400d608bb04758248c133202ef04e0826fc138a0431021580f4c0012001304ee8014c12160b75024c80a1c137201a301ce825cc097a046902e38328c049101a3849681644117608eb04918266405de0ca904e0826fc138a043101cf804a4031a026304a680cd40345028782358321204c7096102d482dd4117608eb04918266405de092d065482b7413ba09b304e0826fc138a0431025b82c5409d6029d03a6802ac13720297064c80ef41356038501bc82eac0c0e0ca3059e80434084a048702a8807bc1ad60b5d013182fe417e207d88131c2f64180a050280f7c28341b0601b78318810fa021b0c9904d5806dc138900ab8306811ac0685005384bc824b40b2208bb04758248c05de0ca9056e826cc138a09bf04e08014c0282013504b0825cc097a04eb027881d34094e01ef04a6802ac09320b2305ba82dc4199201ad04dc80e7416720b2304b0816a412e603d304e082714086209230475822ec077a038501bf80de406de05510298814cc1a020bd9052482ab40f6e079302b58357415f6010d04d5818cc0cb2065b05f780966176a07d880d6c27740c1a02e88055c2714137e094d019a804d412e6042b02188171c015609b901ce8068e04b204208055c04d412e605bd02e28171c138a094d019a822ec11d609230177824b402820961025e80a7412720a73056e8277406b20591021883bac131609210474822e40c1a047b0651810f413560a190072802b40156026301cb80e6c076201a307c783ee4035a031907c04098e1dce0ee5077083c041df20ed304e583c4408560f2b07648109c08420a97017283c541e160ecd04e483b441e520d5b079383bfc13de0a03076f83de41dc60a65077882d341e0901ef84b9812f412f2096102d482b74136603d304e082714086209230475822ec0b860b15007f8126413720b3905ba82dc4073a03bd01c280dfc06f2036f0664815440a620533068081e4c17b20a4903db838dc155a0d5d057d80134021a09ab03b0818cc0cb1010d84e280cd41372036902158262c12420c99016e8061c0852027f01f08034e037a0df68026c349417ee05248009c26cc07a60979049681644117608eb04918266405de09c104df810c415ce0013048582dd40932004d04b9807bc05e609b901ce80ef4021a0385069c825840b5203de8026c242c16ea059104e080e7c0252096102d481294088e048f02a581b44070a03bc8009c22ec11d6092305738276c1366035901e980d4c12f2092d02c88266405de09c104df810c41dd6098b0490823a41172005300a0804d412c2097302d48129409e204e9025f812d40982074d04a6829c4066a0013024c828c416720b7505b882db4050e026304dc81b4c073a03bd01c280dfc06de055302a5814c40a66045705788034c17b2004d0315826ac155a00250304814ea04c70b750518825840b520973045d823ac12460ae701e980d4c1382043101318154c0aaa0385022b80ef4009a03a1023f815ba050f033504f48330c1e4a018f01884098e16da0b71059c82c8c146205a90491823ac1176053102998340417b200d304d58180c0e3600e383198196a01a7094d053880d6413160eeb077383b941dc20f01045c823a411d608bb07958248c12420db3050b8061c031e0ef9004c83b4c1e5209cb079283c4413d20f0b07bc83c1414120a070065c2684012f0cad049c4004e15ce019102e28157401c6055505078284c089e03ce8004c0f4c000200270496801ac117608eb04918266405de09c104df8271408620979000482b9c0026090b010f81b0412c2010d017d4004e12f200270496800040b2208bb04758248c133202ef04e0801ac00120ae7065480b7c06ae03d304df8271408620eeb04c58248411d208b9002980504026a03bd04b0825cc097a04eb027880a740e9a04a7049c829cc0026094d004b80644031e0499051882cac16720b7105b6802641e520f2704f78280c1ef200d3006583f0c06420c2304d04025e138a09bf04a680cd40856099902108025c13720259864c80b8c13560bab058b8181c0a25009781ac810ac133209230475822ec0d5a03eb004b80926193209aa8009c22ec11d6092305738004c12e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x74103a381fd4037e0235845a82384130a09b700e7c0f5c183d01bf836a81ba41b05018f85bc82ecc18fa0b3d058382bb40c5604c301e68182c178a0bc303c8802b41b06018782928039e066e076c8056c1c1c011307470009c2edc0d4d0001845c823a41242098b045d823ac1246097904e083bac137e09c504cc810c405de0001059b82cec14660b25059682e24170a0b8b049c82534125a03350129810ac07a6035501b48004c13ba0add00448054c027e014f00998258412160973010f80a1c08d209b30640826e4092a02f501ce8110c06fe036f0056826ac19460075002b83c9c1f160f2900738061c0842018f0732802640b2a028305a883bfc037b023507274068e1dc60ede80c3c0b8c05c2) (ReplayFast.packedGroup 0 0x263821082b5c0e22))))
def a16 : List (Nat × Nat) := [(0,0x1fc0f807803801840680300140090040), (4,0xd506482d411808804280b4052025), (7,0x3801aa0c9046022010a06001a00b4052025), (9,0x7b03781ba0db06c035c12c056), (19,0x3e01e00e907302a014a068), (38,0xeb07002f81600af05302380c002e), (41,0x3b81a00cf063030417e0af056027012408e046822810804e), (43,0x9402a00d003001680a404c005), (45,0x3e01e00e906382a014a068), (53,0x1f00f006c03541a00c906202a013208c04402140d0048), (55,0x9403c015c0a804001fc0e206801c00dc05e029), (56,0x5c410c04601780a402c007), (68,0x3d81c20de06d83601ae0d005002580c0056), (75,0x7e838019a0bc05802900c002c), (81,0x17107301d80dc068033815c09e026), (85,0x1ae0c905782a4132087), (86,0x1ec0e106d83601ae0d005002580c0056), (101,0x7e83801780b0052018009802c), (105,0x17b03901a80c8057027811c084022), (113,0x7583781b60d0067831811c04e), (115,0x7f03c01de0ea07303380fe071), (134,0x2fc0fe07003401940c6057823810007603881800ae03e), (148,0xf807803541a00c906202a013208c04402140d0048), (154,0x17107301d80dc068033811805e029), (160,0x2e20f2072033c1920c7061028810c07603901b80d006402100bc05202200b0048014004), (195,0xfe07803a81cc0ce05f02c015e0a604701fc0e202e), (196,0x17107301d80e406e03501a00c8057027810804c022009002800c004), (199,0x1fc0f807803841b00d7064830416c0b005782a014c096049023811008503f81d80e2068030015809002e), (209,0xd88675), (214,0x35c1920b70530238110087), (219,0xdb067832c15809c046822810800c), (222,0xddc67506d015c0aa053), (223,0x7083741aa0c105f82bc12408a), (231,0x3f81f40f60720330190084022009002800c004), (247,0x33c1960c105f82bc15809c0490234114084), (282,0x3f01a807f03d81c80cc06402a008800c004), (292,0x2fc0fe070033810007603881800ae03e), (300,0x7e83e81e80ec06f836c17807c), (305,0x2fc0fe07083601ae0d006082fc15e0a0049022810007f03d81d80ea06e03301900c005401f008800c004), (323,0x6b83241700a004c822010e018)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8304b780ece0daa067c81bfc213413b60001035882de417660c7d01b280d8c10720b3d06b882c7406fe096f04d38170c06660227038881d040e8e07f504db80dec12ba04af02bb817cc1cd605a5068681514126a06d7036d810ec063a099d01d7c18041fc9037f85d982de4167a0b1d06b88202c18fa0f2b0358810c407a604d90428820b406a60c6b00c58115408920459022880124009e03af0530829941e0a0f0b07888272c06e205c301bf80ccc135e03b181bd8256a06ff086b05d981ac403160455059e82c741576087701b2810ac06fe037b068c8256c1dea0429076c81c4405b60f0103a383b840daa03a3877783b9206ff0bb303588062c0892080f022a821cc167a0b1d063e8216c135e09650113803f40e220823042c8063c0e8d037184bb80dec12a50319800082de417660c7d05738276c0d62002b00a780d5414ea09f50050829bc013e036501b1804640b8604c9018c822d411c20985077683c941f1e0ee107948022c1e020aab019782b1c06a20b1f0576814940a5a04c3024f40d461db209cd076783c4c139205c305bc82cf41ae20a19058e8269c044e0711017281d040e8e0f0b03fa83c44136e09cb01bd83b4c12ba057702f982d7c0b3603478666828ec1df1031980a780d5414ea09f5005080d8c013e0a6f05bc82ecc18fa0ae7008c813240b860abb04ed81ac406ca05fb06358354c0c5604c301e682f9c0c1e0bc302588039c0a4a0a19058f8057c068e02fd01cd80c62068f0b7905d9831f415ce0d530358817ec079a0bdd053a8053c06aa09f5004f812c41786062b030782f9c09860c6b005080d8c14de011902648170c157609db021880d94167a0d7100c58057c14320459022880bf406320aa3055280cbc1dfa076d017d8273c0a560f2507c683e941e52034701bd8256c1dee0069011383b3c0e2202e5078981d1c199a0d1f03758281c0693017307be40d1e13ea014f01aa80d9407a60c5d04d78380c044e093d0388813cc1bc20746818cc29bc0116027f00c280bec1f1d02fd846780dec11e102fb8500808ac116501858542808ac13010119855d8276c0d620bb305bc8259c11a2096f045683e341cc605fb06358354c079a01af04bb812c417ba037b04a9801a402be0455018e8283416160d05008bc35d40419002b80a780d5414ea09f50050829bc013e043101e98136400020b7905d9831f406c6042b01cf8080c00ee03bb036580a9c1576002b057383f3c198a0ca105bd82f24179e08c5048b831ac079a07530494817f40bea0d0b01bd833ec12360cbf008380834066606eb01f381d1c19ca04288015c29d4029e035504fa8027c07a6043101cf80eec157602030153800040d9600a1003b8362414de04d905d980d8c16f209db00158232c1286094b0454825241f1a0e6302fd831ac1aa603cd00d78254409620bdd01bd824fc00d2015f022a80c74141a0b0b033e8251c022706eb0106400ae13b60a7500a780d5413ea009f01e9810c4073e03bb055d8080c054e000103658028400ee007b003c8362414de04d90428820b41766042b05bc820e4005605c3008b8044c02320823040580614116e08e504c3826c418d609bd01b68307c065202f581eb8109a030b09db042682aec10d60431043b82de417660c7d042d80614163e0b19058e809fc084e0421056b81c4410b2074103a381fd410e6023500c58063c0892080e80c7c2184108e0837042a82054103e081705d9821bc107e085d043a821940bf60d5300c581b540dca06e90375820ec0c5603cd05f38115408b20aef033a819b416aa0843042b8183c17860bdb04148201c102208690425820f40eda0635042f814ac10820b910279813ec173a0833040e8206410e208008015c276c14ea014f01aa827d4013e03d3021880e7c07760abb010180a9c0d9600a1003b801ec00f20d890537813641766036305bc800ac031e08b704728261c13620e6302fd8112418d60d530315806bc137a0be703a980df406da04b1033e8307c1a760d41037580c3c133e02df850680832031f043101e98080c007e09db053a8053c06aa09f5004f80e7c07760abb015381b2c01420077003d801e41b120a6f026c82de417660c7d02158061414320b1f058e83de404fe026300c7812340b0e018b04ae8380c06f6093504db80b260b5a02a383fa817ba031f042b05d982de418fa0431055d8276c030a0b1d013f8098c13fa0b1f0151812240932018b047082614136e037b04ae812bc1a76010704ce4062e0bf60d41025880f32030b09db021882de417660c7d059e82bb40c5604c301e68182c04fe0bc301318062a005709db01e9810c4073e03bb055d8080c054e06cb026c82ecc06c60b79016481664020604af07e2800ac116e08e504c3826c41f1a0e6302fd831ac08aa015f033e801a4035e09bd069d828340dd6031d01068267a005702c902ac8276c1576043101e98080c054e06cb01cf82ecc16f20185059e8063c15da002b03158130c079a04850305809fc178605c900c5c1db40a49018582578040c13b60abb01cf810c416f20bb3063e810ac14320b1f058e809fc04c605ef03fa8057c116a08e104c28269c136e0f8d01b6801a4183e03d70213810a4030a018b016d8346c14ca0a0707bc40b2613b60abb021880f4c040602a7036582ecc08120b790164822dc11ca098704d883e340bf60c6b06a9818ac137a0be703a980df406f6036d02588257c00d20c1f022a8152c0b56031d01eb819f405b306eb01fc40b26086203d3010180a9c0d96039f05d980a8c0056048502e482c641ae2052d029282bb4066e0bf703158130c0c16076c8151c276c1576043105bc82ecc18fa042b02048063c163e0b19058e809fc04c6049902f980a8c116a08e104c2826dc06f6036d04ae8307c1a1a05ab018780f5c0e0e0c5301fc40a8e13b60bb3063e817ec1aa6062b01e682f9c178a0bc3025881e440eda043b0056814ac08a2028385c882d5204ff0b79019980ca411be09a704598260418d60c1f01b6826ba04c705cb05bc8098c084d) (ReplayFast.packedGroup 2 0xf8e81f6c2de40fea05ef03a0816740b620c3481f3c259c07c308d1045683e3a06ff06b105d982de418d6018b022a825920633000105bc82ecc18fa0ae70358800ac029e0355053a827d401420a6f004f80c6413ae09d504ec8279c13c609e1003e801fc06fe0b1f058382ba415da062b03128130c079a060b05e182f7401ce03c7829280f060b86))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x43b0023826940c020a2506594110e16f2096d04bb80ccc044e07f5021fc1c440e81042d8537810b40115043d82648147407da09768216c0f9c0b8603ed045f8265411e2) (ReplayFast.packedGroup 0 0x88b074702d2834340a8a046f049e81b5c0db6))))
def a17 : List (Nat × Nat) := [(21,0x5c41fc0f807803241840c105802a012408804301fc0f207103401800a004802000dc052019), (137,0x2980e106e835419806c028013408800c), (139,0x14c07a03601aa0cc06202500fa06c028013408800c), (140,0xa603e01e00e106b83241820b6054022010c08503c81d40e206803001500a004801b0094044006), (194,0x53819c06e028011808600e), (197,0x3e01e00d806b83541a00c9054025011808804281a0090025), (199,0x8003f81f60f007783ac1d40e006e03641980cb03f81f00f007083741b00d706a83381920c205f02c015e0a8053027812408c045022010a06e034012005c025), (305,0x5f81fc0e106c035c1a00c105f82bc12408a04001fc0ec07503701980c806002a008800c004), (319,0xe106c034019c0c103f81e40ea07103781980c806002a008800c004), (321,0x36817a0ab04f027012408a), (337,0x7e83841820be05e02c0140040), (356,0x7e83841820be05802b4140040), (364,0x2f80fc07083741aa08003e81e80d803c), (367,0xa6033011a06c02e014009a044), (378,0x17e07f02000fe07d03b01b80d603e), (381,0x53819c06e028011801c00b), (382,0xfc05a01e40ea013), (396,0xb883f81f00f006b83241840c105802bc1500a2049022010c07f03c81d40e206803001500a004802000b8052019), (419,0x326188cb7c59305d027813801e), (420,0x4e01f40b805001800b404001d00a0038018008), (424,0x64c2c985381c20d806b83501a00c105b82c015e0a204602200fe07903a81b80c00540280118080022), (440,0x1f80b605a01e40ea036), (447,0xf807803841ae0d5064830415008c04402140f80680300120068025), (465,0x1a7c1b405a), (471,0x2980cc064831410a06c02e014009a02d), (472,0x19c0b403e81e40ea04e), (473,0x7a03841b60d806a8310128054), (480,0xf407083601880c105f82bc13809404902280a8036), (483,0xf407703841b00c406082c015e0a604e025012408e045015006c02e), (496,0x49c16c04201b008800c004), (499,0x24e0b601b008800c004), (502,0xfd07083601ae0d006082f816009e04902280c0040), (534,0x7083601ae0d006082c015e0a604f024811407c0330180080036017009c00c004), (542,0xe106c035c1a00c105802bc14e09e049023c11407c030010006c027), (543,0x8003841b00d706802800c005f), (545,0xa703841b00d706803381820b603f81f00e2060028011806c00e), (546,0x14c08c03f01c20de06c035c1a00c906082f416e0b5059829014009e04b824811808a04402140f807103001600a003800c8058010004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x811040e818ac0c4a04c301e68183c15520bc305ed82f7410be0039008c800fc1996070703a081d1c0fea06d5036d822d411c2098504db824d4133a0313873180c7401bd003f819a810c410ee0363042d820fc107200d9001f827fc142e08df04d382604133609af0731819f40dd6031b006fc06bc0419003f81b283de414c20a65001f4036616f207f501f6803460e1e0740801fc21cc007e09b701b68037a007f0b79033f81a5c0d32080d02b5803440afe080e801cc0cd414de043101e98136410a2082d043b80d9416f2086f042e821d4076e03bb01cb80e84007e0185017d8037c00720c6b033e806440daa0ccb0468825dc06a20c1e801fc0cd414de0b7904ff8285c01b208df04d382604183e0c6b01a8826ba0073036505bc8216c1ef20039053082994007e080b04078037c18d6087300684037e05f6018504708269c0796099c806ec07cc045500d1841b821b410d2083d0423820ec1012084304268205410c208550415819f40cfe06eb036a819940d260699042b818d410920859024e8210416aa0a470236815a40a620b9905cd814e4171e0829040d821c41046083303fe4013e00020b7905d9831f415ce09db0358800ac029e0355053a827d401420a6f021880d9407a6004f019a830a400ea00d1006f80374141a0b1f057582c1c16120ae9057683de40c560625026180f3414c20a6503078182c17860bdd00c280bec01ce0efd07928273c062603b701dd80a9c074203c10297813fc148e0b990236815a40d32067f0470811ac134d046d817d8061411a2096d0235c346c06df02db011340c4e176606b1031280f3417ba0bc303158183c0986043105bc831f406ca03d3018980a9c1a7e037902218170c0a5e04ff05a782e44173203ed02a68259206270ed505d981ac40c4a03cd05ee82f0c029e0355053a827d401420a6f004f82de418fa0363008c80f040a5e04ff05a782e4407da05f302bb80bf41e520d1f078983b3c1de60e03077b40376029e0355053a827d40142004f006f8034401ba00750039830a4066a000105bc82ecc18fa0ae704ed81ac400560a6f021880f4c09b20365020482cf41ae20b1d02918146c07da031301db80eec054e039701b7822d411c2098504d3826dc19ea01fb02fb82674063604450233c0724044d044583888103c08f6074680fdc269c130a08e1045a818ac0c4a03cd030782aa417b6022b060f807cc03f6063f04ce40dbe17660b79059e82c7413b606b101aa829d401420a6f004f80d940bf60d5300c5818ac079a045505778183c15520bdb00c280bec08da0351060f8233c1c06050d046340d4608560409018780f5c07fe0c2f021140c660e2207468189c2ecc16f20c7d0358835c407da0ae704ed8053c06aa0a7504fa8028414de009f021880d5c07a60353055d80c64054e0d3f01bc80dbc07720977045f823c4132a0965060f80e841f1a04af02bb801a40ad605f30189811fc08de05a502d58011c06530a25006440c6616f20bb3063e82b9c13b606b100a780d5414ea09f50050829bc013e043101e98136406ca0363008c80c64116a08e104c283bb41e4a0cf5077083ca41e02035100e4c183c03910319853a8053c06aa09f5004f82aec17660b79059e82c7413b606b10050829bc06ca05fb06a98062c0c5603cd022a8183c17b602fd00c280bec08da037b01b68256c183e022b00fd807cc0c7e09588027c000416f20bb3063e82b9c13b606b100158053c06aa0a7504fa8028414de043101e98136406c60409018c80edc077602a701cb80e840736004f058f82c1c16120b0b057482bb40c560625026180f340c160aa905e182f7401ce03c102928132400fe09670468825bc115a0d05060f8111418d6031b06ba8063e07ae03fe8027c2134000206b101aa829d413ea00a1053782144013e0b7905d9831f406ca0409041c82cf41ae20a19058e8119c065209d704ea8276413ce09e302358170c07da046d00278269c0666022703888103c0e8e018f02fb826740636047b816280ffa031f05c301aa829d40142009f05d982de4167a0467058e835c413b606b1063e818ac0c4a03cd030582f0c09620bdb0073810ec0a560b5b00c7825740aee04518735815140be5018f81aa810241c0609350284813cc02e20b55036d80fea009f0873040582ecc167a0b1d043681ac4105a0877063e80d4c081205fb06a98062c0c5603cd05f38112408b20451055482f0c009e00e70530829940a560d19023d81d1c031e06e5037580ccc0907099b0240c0c6c07fd047b838381a7416aa047785cc815a2031f0bb303588062c0892080f022882cf4163a0c7d042d821640e8e018f036a8209408e30b9905aa411b617660b79059e82c7414320d710358829d406aa009f063e80d94136e09af02fd8354c0316037f01998089c079a045105778380c0e220bdb049e81d1c0a1a04f306f0411ae0d620bb304b7825b4031603330113811240e22048506134119e0d620bb302648145412de05fb06a98062c079a0455057782f6c12a60e030216c14341261032985d982de4167a0b1d050c835c413b606b101aa829d401420a6f004f831f406ca042d004580f9c0b8603ed0234817ec0316062b01e68115415de060f0554810f41f720329017d83e3c119e0e030233411a6116a08e104c283e3a08cf09db035882ecc06ca040902fd8354c0c5603cd030782f6c087a0fb9019480c3c07ae02fb01fe83e3c02e205090463410f61302033300c240c6600020b7905d9831f415ce09db0358800ac14ea014f01aa827d4013e00a1021880d9406c603d3055d80c64054e0d3f01bc80dbc077203a101cd810f4163e0b09058582bb40c5604c301e68183c0c160bc300738111413c2007f01f98110a088b0b1f0506829bc088a04c904b382344115a096d0682825dc12620c1f01908116e18ea0cd88222c10b40b920524821ec276c0d620b7905d9831f406ca036301a982cf41ae20a19058e810f4085a09e704f18110c0b8603ed04d782594066602270257815dc0e2205f30735811140ad5) (ReplayFast.packedGroup 3 0x4830ad9007e8307c12b600dd04ac403de1042082b040e814041036080303ff8208c10620ad9007e829ec01ed018b84ed81ac41766036501b180e5c0742018b02618342c0c06070b02fd817fc0bee0601035581d1c116a08e104c2826dc0ea6099d05db8365c1796031b0162819ac042a0a9901204062e143209db035882ecc08820b51038782d840e8e06a703518183c030a02fb001f8238412de09a706cb815a4044e0c07016d809040cd5003f83368062a007309db000081ac414de043101e98136410a2082d040b82de417660c7d01b1821bc107e085d043a8219410720a0d058f82bac160e0b09058582ba415da))
def a18 : List (Nat × Nat) := [(28,0x5c41fc0f8078035c1920c206082c01500a6049023411008604281fc0f207103401980c0054028012008003801b00c005e0270128064010006), (31,0x7c03c01ba0d806b83541a60d006482a011808804281a0090025), (39,0x17107f03e01e00d706483081820b005782a014409204402180fe07903881a00c00500240100052019), (104,0x8003841b00d7068028013e060), (108,0x7e83841b00d7068030417c0b004902280c0040), (110,0x14e06701b80d6050027813408c00e), (111,0x29814406603100d806402e01500a004d0240108018004), (123,0x4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0dc06d03501a60d2066032c19409903a81740ae056028811407501b0094044012), (197,0x5c41f80f807803841ae0c906102f815c0a8053028012408f046022811008604281fc0f207703881b80d006002b01500a004801b0094044006), (199,0x17c07e02000fe07d03a01b00d605c), (228,0x14606b83240cc056024011c084006), (253,0xa703e01e00d806b83501a00ce064831015008c04401c80dc06803301500a0048011003800c004), (288,0x53819c0cc05a01d40dc066032014008c0420198094044012007002800c004), (393,0x5301980c403e81c40c805c02a014009a04802100b4044012006002800c004), (396,0x7083701b00d706802800c005f), (404,0x9602b00d803c01800b4054021), (424,0x2e20fe07e03841b00d706a834014008003f81f40e807103701ac0c003e), (439,0x14e06701fc0dc05b028013c08c00e), (534,0x7602d81600aa052023006c02c), (542,0xa703380fe071028011808600e), (546,0xbe03f01c20d806b834014008003f81f40ee07403601800be04d), (552,0x6b830417c0b805b82d41600a60500254080036), (557,0x2980fd07083601a00cc06081b00d6060028013c09a00c), (563,0x53828c0d706703240dc06602f01580a004f024010801c006), (564,0x24e0d402a008800c004), (568,0x3681660ab04f027012408a), (571,0x7b02f81760b7055829812c036), (576,0x17c07e02000fa07a03a01c40b804d), (577,0x5f01f80ce06602000fa07a03a01c40b804e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3fe819bc276c0d620bb30554817fc18160250815fc23fc029e09668128c0d94066602fb021581024066e0c1f01b080abc058202bf018780ff40e8e071102118089c14b60a79068d40936078e007f04ed81ac414ea0bb301b280d8c08120b7902fd8093404a20d5303158130c079a060f010082aa417c2033301898283416160213017d80cdc06c209eb050880fec07fe022707bc8292c061e02e507e040bee13fe02fa81e3c2304029e08d08109c2a140426097c819bc0ccc06ca0409060f80d84061e03fe8189c1ac417660b3d06a0828640cee0319011340a9e06660355053a8029406ca040906148285c030a02fb011381c44082e040f03a380d4407fe06e5060f80c6c11b5003f803f81ac417660191001f817ec1aa6033705f18130c079a01fd85e181db200ff090d00a7825da007f06b100c8817ec09860201019982ecc1aa603cd05ee818ac0c1e0355053a8029415c2043105bc831f406ca01fd008b8275c13aa09d904f5828441e5600a1004f8089c00fe0711016e80b6c05ca0747036a81ba40dd606e5077783b941dc20f01076c827341d9e0f13001f82c7c15d2067f034c831a4078e08f8801fc2ecc1aa606b102fd80f3417c2043101e98102416f20d41001f8057c08920d71047d8240c1e060ccd01bd80c6c04e7016f01fb40806120a014f04b6407f606aa0a750052810c4066a0c29008b4029614de0a6d005240646120e096f00a7c15fc08de0c54808bc276c0d620bb301b1817ec1aa6062b01e682aa417ba0be1008b8283416120b0b0574819fc0cfa06990375831a411fe08a70460823dc06260902808bc17ec0c56060f02618276c06ca03d3059e8350402be0a190224823ec030a02fb046082414181e0f9b0113809cc0555002b821880f4c0002002b056f8045c054e0d3f01018326c11a6006302bb831e411e5011782188053c07a604d9047381ac411ae08a505a382b7c168a0b3f01aa829d413ea00a105378027c1766036305bc8238c18d608f30027817f40bea08dd018d8018c073e007701dd82aec06f6037d064d81a040dd6020d05058041c095608c88031c10c4029e03d3026c8239c11ae08a505a382b7c16860b41059f80d5414ea09f500508234c00c608cd02e181324022d006380a780d5414ea09f50050829bc013e043101e9810ac066a0c290039801d4022e019102ba815b40f160d0901dd8109c19360abb01b680df407ae054f00318307a022f014f02b4839ac1a1200b582bb8326a009f062501e6800e617ba067e8015c10c4029e03d3026c800040056003904b88013c054e0d3f01db8257c06f20577063c826f2009f043100a780f4c09b20cc504ed825c4123e0987045b829d406aa09f5004f8028416f20bb3063e80d8c081209b1035e817ec18d60d530315826f417ce0753055482f14178604b105ed82f74009e094b02e181324016a0b1d059e814b40a4a0a0d058482c2c15d2064f0322824dc133e067d033f8380c063a0d75036a819a412be020f0106815dc0a960a9900d78166c0b560201027f80fe415a201fc805ac25c4129604c906628276c130e08e5045b829bc1352061505638070c01170f8f00454013e0862014f01e981364136205fb04ed8261c11ca08b701aa829d413ea00a1053780d8c185200730731806bc009e0a0d058482c2c15d2093704cf80c74022d004f84ed8247c130e08e5045b831f406aa03d3059e8057c12be0e0301bd824dc07760d4f028680e5c0a360c1f005a813f20073002b00a7810c400020b7905d9831f406ca036301e981ac400720ae105e482f3c17a603cd03a98342c0c4e0cbf00738183c06660c21011381c440e82074703fa824a419f6004f048e80e16054e0cf68027c244c16fe0b7d02fe817d40daa06e903758246c1996020d073582834141605e70619400e60056014f02188000416f20bb3063e80f4c15ce004f001c82504070a02a7069f80edc127e037902bb831e412a1038584548250c1196094104ed81ac4029e0355053a827d401420a6f004f810c407a604d905bc82ecc18fa036304a4817ec18d60d53031580f3412a20aa905ee800fc141a0b07058482c2c15d2092f04a3819f40cfe0e03018e835d40daa0697034c824fc041a0ccb02bb806bc0ad6007f0731400fe0d620bb302fd80f34096204c3063e82cf402be0a19049f8110406f6070f05b080eec0e8e03a1001f81a9a0073004f000082de417660c7d05738276c0d62002b00a780d5414ea09f50050829bc013e043101e98136406ca03350614801cc00ea00390153834fc077203b701cb80e841576038501bc80904167a0b07058582bb40c560625026180f340c1e0bdb01f681fd401b20741038381c3c19060b5505c681f7a07db08bf04ca826bc11e209a5050b80f2a048306b105bc82ecc18fa0a1901208110409860603038582bcc15e206ab03a081d1c176e07f504bb825940aee03c186868152a04830b6705b08036412ee0965007bc15dc0ad50039800082de417660c7d057381ac414de043101e98136406c60039059e8286401ee0b6702208130c0e1605fb02ff82bcc0bee060103a081d1c133a07f502ef826dc063602c500c5c0834078a01198505824d201ef000105d982de4167a0335063e82b9c0d6208510416810c410ee036501b180f4c107200d900c5821ac07760abb008c803dc0986070b02fd82bcc0bee060103a3822d411c2098504db8267406f6031b0162807ee020e020c807bc2ecc16f20b3d050c831f415ce06b1042d81104169e0b4905a881c3c16c2085903a081d1c101a00f702fd817dc136e099d016281c0201ef0bb305bc82cf41432084d04ed81ac4102e086f041f8217410ea0865041d818ac0c4a03cd030782f14178604b103df810ec10e200f704db80db403f500f785ee821a417b6085f02588204417660b79059e8286405f60185041e82f0c178a0847055d821cc106e081504308276c0d620855063e8057c0dd606e503368112408b20829017e8215c1086063504258203c100e0f930420803dc1ace05e70735809040a79) (ReplayFast.packedGroup 3 0x237c278413ce016f023d8130c0c06070b057681a8c167a0b1d047c811bc1281047b80a780afc078e007f035882ecc06ca040905bc8080406660227038880b6c05ca040f03a380b0408fe03ff01fd80c74156e0fb700ac801a202df04b1057980f3202b3015900b78345a062b014f015f80f1c00fe09db035882ecc08120b7907cb833d40392047b02618180c0e1605ff02fb818040e8e06ab016082edc0e020a4305af811fc183e031507c080ffc07ee005f002c80f6c02f5047f81878063a08f702bf01e3801fc13b606b105d982de404020337023580f341432046d857682cf2029f08a700a7822b208d7033301b28102404a20227018a8108e0e22040f020bc1d1c0582))
def a19 : List (Nat × Nat) := [(21,0x17107f03e01e00c906103041600a804402180fe07903881a00c00500240100052019), (28,0x7483941b00d50690310128054), (31,0xb883f81f80f807803841ae0c906103041600a8049022010c08503f81e40e206803001500a004801c00d8052018), (39,0x3e01e00d806b83541a40d0064831015009404401a00a8048), (49,0x5c41fc0f806082a012608603f81f40f207103400d8052019), (63,0xfc070835c1920c104401f006c018), (69,0x2980cc04201b00b804e022009002800c004), (82,0x4a015006801c00c0052023), (90,0x1820b905b8218108034), (123,0x7b030417c0b705a829812c036), (139,0x2e20f807803841ae0d506482c01500a0044021410007d03c81c40dc06803001500a00480148088030006), (140,0xd4056015009a00d), (167,0x70835c1920c104400d803000b), (172,0x7d03901a80cc06402d010807a035011007802400a), (183,0xf807803601ae0d006482a014a08804281a0090025), (197,0x5301f80f007203501980bc05802900d805c02a014009a044), (200,0xe106b83501920c1044015006c018), (253,0xa6033014806c03201700a004d02201080680250110048014006), (254,0x3f81e00ef073039419c06e), (256,0xe106b83381920c1044013806c018), (265,0x53019805c028011008600c), (288,0xf607a03841ae0c906082c015c0a6049023c11008604281f00c0056024010006c034), (294,0x5c41f80f807803841ae0d506483041600a8044021410007f03b81d00e407103401980c005902a814009004001b00a4044018), (296,0xb883f81f80e106c035c1a00ce05002000fe07d03b81d00e407103301900c0055028013c08c042011004800c004), (313,0x17c07e02000fa074036017006a01d), (339,0x2e20fe07e03841b00d706a834019c0a805002000fe07d03b81d00e407103401980c806002e014009e04601c00bc052004), (351,0x70835c1920c1044010c06c018), (381,0x29c0ce037014008c00b), (393,0x29c0e106b835419c0c9058029014008c04402140dc06002a814009e046), (394,0x2e20fe07e03e01ec0f0070835c1a80c906082c015008804282000fe07703a01c80e206803301800ac05502801200800360148088030006), (411,0xb883f81f80e5070835c19c0c9050022010a08003f81f40ee07403901c40cc06002a814009e0480210088024006), (450,0x17807c02000fa0790340154070019), (480,0x3d01b40c105c02d414809e04a0248114034), (483,0x70835c1920c104400d8030013), (502,0x5381f80ce06601f00e406e03301900a0046017808800c004), (523,0x2f80fc07083781b00d005002000fa07a03a01b00c0055), (529,0xbe03f01c20d806b834014008003f81f40ee07403601800be055), (565,0xb883f81f80e106c035c1a00ce05002000fe07d03b81d00e407103301800aa0500278118084022009003800c004), (566,0x34018a0b00500238110085), (567,0x17107e03e01ec0f007083601ae0d006483041600a8050022010a08003f81dc0e807203881a00cc06002b01540a004801b00b804e025011006000e004), (573,0x2e20fc070835c19c0c9060829011008003f81dc0e807203881980c0055028011806c025011006001c004), (575,0x17c07e02000fe07d03a01c40d605c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7d009f81fd418d60741039f826c4120e0bb5017181bc4052e057f01bb8310c18d10377857482bc4167a062b032582da40e5d029782488126419ba0b6502b380656031a0d8302ec404fe13b60bb3009f806540702037b01c3826dc117e09950478817ec1aa604490731818ac17ce0753033e806bc17c206eb037283504134a0a0d0584808340642093c80cac276c17660b79019b817ec1aa604490626818ac17ce0753045582554119e0965055482f8417ba0e6301d0834ec0cfa01af05068256402a706eb0657404fe13b60bb3047f8229c1182090704868398c0bf60d5301bd80ddc06fa01af031582f9c0ea608fb05f08115402be067d069d828340dd60cb0800dc00fc00560431000082de417660c7d02158006c15ce0cc5062c8315c16fa0b7f05e482f3c17ae039d0364830b40afe075303c9818940c4e057106688170c0b8e0cc1019a810840e2a074705ad819cc199606d7061e4006e007e002b021880f4c0002019500a9804fc003606c9035e823ec120e0c7900e24006e027e0153021882de417660c7d01e98006c047607f5024c8318c0e82073f066e82dac0b620cc6811dc0714091e044704af806cc12c901c58484824340367039d014b8027606f203bc800dc276c14ea0b7905d9831f406ae0363020480fec066e05fb06358354c0c56047305f381d4c15520bc505f082f7407420a0d058f82c1c16120b0b0574819fc0cfa048f05db819a40dd608f5047f8229c118208fd047d823dc1206023b06658152c063a020d02f6816ac1a1a01af039c8031c07f20a45024e806cc1cc6009d004980f6c08f2001b00e283dcc1f5e0a1f062f40656007e002b021880f4c00020195036581b24061f03b900dac0e7412110195801f800ac0862000105bc82ecc18fa03d300ca80c3c0fea0741039f82ed40de2038301db80a5c121201b504b840e0e04ce038301dc80e741212097101b6c257c088e0c2c8187c0d5414ea00a504ed810c416f20bb3063e80f4c0812026f01db80eec052e039701cd82424116e08e504c3825c4137a0c2d02bf82ba415e20447024882cf40c56062504af8119417ce075305548070c0c960b1d03a38252c05820c29023f8307a03870a1904de8261c11ca08b7030a826a4088201c302e18307c0be6030f01eb80cbe02e203fc8137c099c06f203b901ce826f2032b000105bc82ecc18fa019503fa831ac0e82073f0483825bc176a06f100dac15fc1996049880cac0f4c08620b7901fd80e74077603b904ed82ecc08e6037701bd80db406fa033702fd8354c0c560be703a982f1417c203a1050682c1c16160ae9033f819f4176e06eb0334828dc150e026f00ca83134185a095280cac0d5414ea00a501b1810ac081208a7047e823ec12060ccb02bb8152c0636020d02d583434035e03f90522806d41cc603db01eb830a4032a0fbd01978108208e7090d04db809fc12ed03fb8484825c41362027f8224830b2022f090900e082412007f002b02188000416f20bb3063e80d5407a606b1001f81fd418d600d903a081cfc0e22070b038381c3c0de20ccb06c182d540b820cdd00a98045c073e006f01dc80eec04ce0948808bc0d5414ea00a5021880d6406ca042b062b80f1c057e014f01008250413b6033306148285c1b660cf502108089c00e6039d00e4400fe000206b10015810c416f20bb3063e80f4c007e0ae7062c83f2c05f2091301cf804cc182a03b901dd8243c04ce0c4d048e400fe000206b10015810c414ea0bb301aa80f4c16f2003f01cf804cc077203bb00528099c00ee027f01bd8045c066e02ab82fd8130a04ff09db0486826dc117e09950478811240bf60f9b0027818ac0d3602aa808bc276c0d62043105d982de406ee037b019b8045c065e027e819bc241c12ba017782c380206088e048e803bc27ac00ee00a0801fc00040d62002b021882de417660c7d01b280d8c0812007f01e380afc029e0f2b001f8054c027e047301bc80854066e0201004080ccc1422048b00bb8183c0c160227038880b6c05ca074701608129c11f604b101fd80f340bee0601018a80c6c041a03ff01fb8282c141203db02d5805ee1f5a017a81fdc23ec0bfe04ad031282f6c07f504b181cd801f600fa0f828253c0be4092a048e81fdc11fc15c20f03047d8129c07fe03fb018e816ac11ee04ab858481422094f0bc305e282aa407aa0d1907908290c1e3a04a304e982742084f042b02048109c07f605c70252c16ac0be504a3804c8165416a204a1872783bfa066f04c30301817ec02ed008183588085400fe0379021882ecc08120b790100802040666060f0245805da042b08f5017c8244202ef062b0313817fc15e605f7057881d4c062a048f05e580aec063608fb03c08121a010302010199801fc06f2014f015f80f1c0d62043105d980d9406c6040905bc80204079a05f7030082bb4062a0b3d015d80c6c042a020d050c80ffc03e2022701ed80b940a090081810080ccc00fe037900a780afc078e09db0358810c417660b7905e082f0c0bfe00e7031282f6c17c20177019b80e6c1f0600810039811440876048f058f823f407e608f88228c114405f2049582238254a08a308fd047d823e40b86045080bbc0ccc06f209db0218810ac08120b7901ea80e5c084e0429052f81c4405b60747016080ffc07f6031d018d829e4062a0d1b0585805dc0a1205f302e3824c2066f0aa901998276c0d620bb3021581024066e0c1f01eb811fc0852048d816080c6209170201003f81ac417660365020482de40bf60d53031580f3417ba0be1030780c4c16160ae9018a8123c0576031b047d8121e07ee048582d58152a08e706b105d982de4032205fb06a9818ac079a0bdd05f080e84163e0ae9033f8123c0d3208fd047d8153c0a620b07033081a4c19960b550237c2914093903a186a08057c089208fa818ac240c05f2096a8126c11cc18a9003f8000800ac00fe09db0358810c414ea0bb301aa80f4c16f200a5001f80de4076e03bb014b80e5c0742039b012680c54185209eb0050811bc013d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x99104b18115402be067f033e834ec141a0bb7033481bac1346023d018d80e3c041a039300d7401d617660b7904da831ac138e042f02fd818ac12ea0355053a80284007e009f04778249c18fa036502048130c0c1e09ad0199800ac1c06093b0584814241a9e0b3d050c8089c0e22074103a38177c0bce06eb03728268c063605af00af839ac07ee00fd029e400fe0992007504a7400ae136a05fb04778258c08aa015f02bb819fc163e0b0702a5819840d26069906868332c08dd001b8000800ac00360b3f05a0831a41185001b8015810c414ea000105bc82ecc18fa035501b180f4c007e001b01cf804cc00ee00a501dc80eec0d960267009f82b9c18b20ca1063583134181a0fca809fc2de41766) (ReplayFast.packedGroup 1 0xa5e1a820b59029e82d54027e0b6902f381d0204cf06d503a3808f617760684809fc332c16aa0b6102b9404ce137609b502fd8276c11de))))
def a20 : List (Nat × Nat) := [(13,0xb883f81f00f006483081820b0054022010c07f03c81c40d00600280120080029), (21,0x7c03d01b00d7064831c1820b7052028011408804281e00a8034), (31,0x1f00b705381e0052027), (58,0x5c41f00f407903b01c20d806b83241820b0054029011008503f81e00e206803001500a004801c00d8052008), (59,0x9402a00d003801b80c0052007), (62,0x17107301d80dc0680338118052007), (64,0x6c02e016a0a004c822010a018), (78,0x17807c02000fa07903b01a00b0055), (139,0x1ac0ce063826008e018), (153,0x14c07c03d01e40e106c03581920c2052022010a07d03c01d40e206402a0140090034), (159,0x6d03041740b805b82c814c09c049023c114036), (169,0x5301c20dd06a83300fa071028013408800c), (187,0x6c030416a0a004c822010a018), (189,0x2f00b404001e80e806802c00f007002400a), (202,0x7f03681820bf05d02d813c09c04902280fe037), (217,0x17807c02000fe07d03c81a00ae055), (218,0x1ac09803f81e40ee018), (225,0xbe03f01cc0d6067031c1840c105c02dc1600a004f023c11408604001fc0e807203881980c805602000d4044004), (226,0x5e01f80f806b026010007f03c81a00aa018), (266,0x3601ae0c104400d8046018), (285,0xbc03f01f00d806b02e014008804282000fe0790340154068018), (286,0x7a037c1b80db06c0354188054), (294,0x70835c1920b804c8220030017), (307,0x1e80e106d83601aa0d006202800c0054), (311,0x5e01f80f806b02000fe07903a81a00aa038), (319,0x6c035416e0a004c822010a018), (331,0xf207083681b00d506803241820bd05d02dc1680a605202881400920478230114088042818006c032), (341,0x6c035c1aa0cf064822010a048), (391,0x5e01f00d604c02000fe0790340160070018), (394,0x6c035c1980c1044013006c018), (407,0x17c07e02f410007d03d01d00d8035), (411,0xd806a03041400880428150068018), (438,0x1b00d605b82801320880428158068018), (443,0x1fc0df06d03601ac0d006482c014009504402140bc048), (464,0x6a832414808c0440214068018), (531,0x2e20fe07e03041700b705a82c014008003f81f40f407603a01b80b8040), (552,0x3601ae0c105c02c014c0a004a822010a04001b00d005c018), (567,0x1bc0be050027c12c08e), (569,0xfc06c028011008503e015006c018), (578,0x7a03041700b5052025007a034), (579,0x2f80fc07a03041700b5052025010007d03a01b00b8034), (582,0x1c20d806b834014007d030017c0ba055), (586,0x16c09904a821406c034), (592,0xddc64b06d03080b4042), (593,0x6ee2c9830814409c02d010804401e), (594,0x6082f81700b5058028008003d), (595,0x3601ae0c105c028013208804280d8068018), (597,0x3b01780b0056829010a02c), (600,0x2e20e603f81e40dc0680338118052007)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97504778249c16f20bb3063e80d9408120ae9057880e0c0c560bed001f813541ae205c302f9816940b56038f0686824ec0e8e06db007ec0c7407ed009385d9804f412c600c700a8831e4104e0975043a803f4012500c78579812b40799009384e3809a40716042f009e8258c02a209f50753823bc14ea0b7905d9831f406ae036302048095c1a76054f02a58268c0b4a05a702d580c6c127603f9050580834018e0601012280954049e0093031581894098603cd07988182c135a0bc305ed83ab4066600e7079a80e3c070e0eb507a583acc1e7e0eaf079c8158c006e0f32807ec31e4138e0269042b80e2c10d2042f043b837c410e6082f04ba820ac10aa08ef04938205c16f20bb3063e80d940812086f042d820fc10ba0865041c82ba415e20aef000880e0c088e0455059e820ec0c560625026180f341022080705f6800fc101e084f050c8183c108e09ad05ed8204c09aa083d01998217c1ae205c3028a8148410c20227041b817cc1036081f038880b740b4a05ab02a28343410b2074704288207412760831041281b5c176e0bb9018e8210c1096084101fc81fe4081e086a8015c271c17660363020482de4136a05fb06a9818ac17ce0753055482f1417c20bdd0015804cc06f10075800d825d413ea000105bc82ecc18fa08ef049382b9c14ea035501b38027c00ea00fd04dd80a640212057f02bb8258c001a0e030030824ec161201b101cf8271c0712035a81cfc2de40fea023782d680ed203630b0905d982de415e2062b031282f9c0ea60bdb028482d640bce045d033b81cfa02130001000d827d400ea0b7905d9831f411de09270573803f41376029904ba80d5414ea00a1001f8027c06ce023700068380c00c20397049d82c2418e209c701ad806c40211035b84ed834ec1a82043b04d18180402e302bb012d404261612000d05bc82ecc18fa035b01a982bc40c56062505f381d4c178a0bc305ed80e4c0a120d4f028682d6402e20109012e811740912056b02b68170c110204fc812ec0a6416f20449033b801240e7e002d02ef815aa046f0a7504fa80d54013e00a104ba82de417660c7d04778249c15ce09db04c8823b4124a08bd01b18102412c60c7902578271c085e03fd00d8834ec134602bb018d811fc07fe03f701ea816ac0be605c304a7830a400e60c1f055482af400b2020d049d828341a5901b184dd80a6411de092705738276c132208ed0492822f406ce0353057880044088e045501cf80124153e023700128097404be0e63015d806c207fb09c70217829d413ea0355004f823bc124e0ae704b1812bc137602990050825d413b608ed045e83cac13220ea5049280d8c06a6040901c580dcc04d2039f069d8153c0a9609a30298814cc0b4a05a702d580c6c1e46093b01fc8282c07b203db01eb808340c02025503158189417ce075305e183c6c13a609d1077383b941dc20f01077c83b4c13960f1100288125c07f7004900228008407a7002501dec29941a35005180168012400a2046501ddc298408a5039f84dd80a6412ea003f04778249c15ce0991047683a94124a08bd057880044088e044f03158189400920be7001680084004a0753079282f141e520f2301c9815ac0b8605c504a78026400e609d1078b8274a072703ad03c94095e04d2045500af8095c1a760a0d06578268a01fb0a7504fa80d54013e097504ed823bc16f20bb3063e8102402de00fd01c980e7c0afe057702ba8258c01b2000d07018271c1276042f058480eec16120af1022e81894079a0b5901dcc2f6c0a11039f84fa825d401fa0bb3053a80d54013e016f0050800fc13b6036501cf8380c12760b0906388271c0772038302d2834ec087605090288817fc063e0d2a81dcc24ec161209db02048271c085e03b901ddc34ec087609a302ff80aec06360c4b069640ee6138e042f05d982de412760b09059e82864001a0975047780d6c06ca04090578818ac0c4a04c301e68183c17b609ad028480ccc16b201710113808ac08ba0109038881d040e8e05df0160839ac07ee0883018d80ede0c7e09a281cfc25d4007e09db04c8823b4124a08bd053a80d5406ca040905bc8258c18f2038304e3834ec085e09a3015d80c6c08fe03f701ff816ac07aa05f302a5815540b860bfd04a781e041852007301cec2aa4183d039384ba823bc16f20bb3063e80e4c0aee057504b180364071209c681c9c25d401fa0bb3053a80d54013e016f0050800fc1d4e039704b180e4c18f2039b82178271a072f038907018271c18e2093a81c9c23bc16f20bb3063e80d9406c6040904b1831e4138e038b013480e0c1a76054b04d1816940b4e05ab018d824ec07f20a0b010681804048a02550127818ac0c4a04c301e683cc40c1609ad05e182f6c1d5a0333007383ac41e6a0f4907a880e1c071f0707038783432070f0eb9075d83b041e860b7903a081d1c0bbe070105db83d8c1eca0f41075e83cec08260f5481c1c25d416f20bb3063e82ba415e20b3d03158130c1432060f04d680e0606660227038881d0406fa05f305b38170c0881037d82a280dee0bbe0e6a807ec2ecc14ea0355004f805bc06ca0363020482de40bf60c6b06a9818ac098603cd04e38183c135a0bdd021780ccc06260a0d058482c2c15d2093b04d180c741c0602bb01068258c04ae05770243401d612ea0b7905d9831f411de0927057380d54136a05fb06358354c0c5609c705f381d4c085e0aa905e282f0c17b60be105ee801d404ce00fd01bd815dc12c60e03049d82c240a120d4f059e8350416b205e705aa82da40e81037b84da825d406aa0a750050800fc16f20bb3063e823bc124e0ae701ad8102406f20e03049d82c240a120d4f0286816bc167a0d4100af82d6416aa0459009f82c6416360109027e822440c29037984e3826d40bf60963022a819f41a76054b03758268c052f05ab0081c0c6c07ed00fd85bc82ecc136a05fb0133831ac138e097501aa829d40142003f004f823bc124e0c7d01b1804cc1c060103007e824ec1612050906a780a5c1679) (ReplayFast.packedGroup 2 0xb550419817cc1ace0823036b82edc0b8e055f040e814041086084b041a82034103608048127c249c007e04d48084c26ec199e09ac8063c15c40ada05c506084024e02a2013d04b1831e4138e042f05d981024018e00930084834ec134602bb018d80fdc0b56054b02aa82ff40362078102ff82f740c4901b182fd81df407990109863c8271c085e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x81104038203c109e0be703a982f1417860bdb01c98217c10da0109030482c741636064b03268191c107a082104a7821640e8e086304208093c102a00c70298815140a6a) (ReplayFast.packedGroup 0 0x18ec1154089e0b3d041d818ac0c4a))))
def a21 : List (Nat × Nat) := [(21,0x5c41f80f807803841b00c906103041700b7054022811008504001e00e206802a0140090034), (40,0x2de15f42300b704e025c0b005701c0064028008), (58,0x5c41fc0f807803601920c206082c015008804301fc0e2068030014009004001c00d8052019), (73,0x5c41fc0f807803841b00d706483041600a8044021810a07f03c01c40d006002a814009004001c80d8052019), (99,0xf606b03041700b70590298130092043015c06c019), (126,0x17c07e02000fa074038817007802d), (129,0x17c07e02000fa074038817009a03c), (132,0x7c03981ac0ce063830810c078), (184,0x15406a01f40e805802a8134088014), (216,0x1f00f507803601ae0d5068032416a0a804402140d0048), (283,0x8003f41820b705802b4140040), (295,0xf807302dc15c0a805382180f0029), (299,0x2980f806a832416a0a404402140fa07803a81c40aa050), (302,0x8c03d81c20d806a83401820bd05c02dc14c09504281800ae05501c00d8032014), (331,0x5f01f80c105e82d410007d03a01c40b804d), (398,0x10007f83f81fa0fc07d03e01e80f007703b01d60e407003701b60da06a01fc0f807803841b00d606803241880c206082e016e0b505802a01480a2050026012a092046022811008604281fc0f0068030015c09004001b00a4032014), (429,0x2a80f8064829012808c04402140fa07803a01600aa014), (444,0x2f80fc07c03d01c20d806483041700a4044021410007803a01c40a8034), (445,0x10106b830417a0b805b82c814c036), (446,0x2020d706082f41700b705a829812a036), (448,0x29c0e106c035c1a00ce06082e016e0b50580298140095047822810c07f03881800a004f023010006c00e), (449,0x5381f00e106c035c1920c105c02d41600a604a822010c08503f81e00e20600280120080036), (451,0x126076a0fc07083781b00d406803301820bd04e01fc0f606002e01600a4050), (455,0x70837c1ae0c105e82d412408a), (457,0x7f03e01ee0f207303580fe057), (459,0x9403e01c20c105c02c015007803a81a00aa04001c00d4052008), (461,0x1f80f804081fc0f0071), (462,0x1ca0720350198084022009002800c004), (463,0x3f41c20c105b82c015a040), (475,0x7c03b01a00ca06202300f004c), (476,0x7483941780b0056829011802c), (477,0xb7857d04f0270042019), (478,0x16808403a011008403c019009002800c004), (489,0x2d015c08403a011008403c01900b8048014004), (509,0x46013005a02c015c08403a01c00880320140090028010004)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f501aa8027c12c604af005081af4136a06b104dd81b240d9609db05bc82ecc18fa036304ba815dc18f209c70012834ec1346031b015d80184087605ff030080e5c00f7020d02d2801a61416093a8030c271c134602bb018d810bc13ea0355053a80284007e096302bb8027c095e09db04c8823b4124e0925045e80d8c06a60409050682c7c1612020d049d80184129e05c302f9814940a5a059b02d582fdc09fe03f701fc802bc04aa03d901fd401861346036304e380c6c0576020d00d4824ec041e042f04b1815dc14ea09f501aa8027c01420991047682494117a0c290039800b40b56017302f9800440b8e05c50010c008414c202e10022c284c1efd002d81ab81024019203f70569800ae06e60c1e8012c25d4007e096302bb812bc137609f504ed82de418fa0353057482bc408ae044f018e82cf4008a002d001080094144a0a6500158253c0b8605f3002fc15140ae5002b850c8258c12ea0577063c8271c085e003f04778264411da0925045e829d406b2042b020482de4066a00730008800ac076a05f3039e8170c0b8e05c506658110401ca0a4903188346c0c86064101ed829f4063e0059815d80fe20057097502bb826ec11de0991047682494117a05a502a2824ec018e0573002c80eb40b8e0e1a8008c264411da0925045e83e34138e042f01b1810241346031b015d8083c041a01a900348346407fe03f901b98056c183e01f5068d4003613ea000105bc82ecc18fa001b04778249c15ce09db04c8823b4124a08bd053a80d5406ca03670008804c400ee0d8900508027c1e4a0e6304a7801e400f60f29009e800ac1376002900b78258c1c06005f0030824ec16120b3d050c82c74135a0333016e8089c045201c10315817ec0bfe05f70300826d413460093000680a6403e60c75012d80dd4183d016f84dd82de417660c7d04778249c15ce036301a98103c063a058702ac834ec02de029900248011c144a01af02ff8180415da0397059e835c40fea0b1d03a081cfc05c606d90397406be1a7609a304dd8276c06d2036303158189408760be705848042412760609019080a14048e018781218083202df0bb30207834ec134609db04c882de4136a05fb06358354c02be062b012f819f4138e0be7050680b1406360753010682aa4035d002b84a7829d406aa009f04778000416f20bb3063e80d9402de002b04b18380c12760b09059e835c4163a09ad0199808ac1a76018706a0817fc0c0209b50049803640b5a0389828c81442012709a301b181024138e0397021780c6c05760389016d400ae129e08ef000082de417660c7d01b280d8c0056009302ac834ec030e05ff030082bb41ae2039703fa803640e82073f02df81c1c2031039784d18271c063602bb01068282c078a093a80c3c276c16f20bb3063e818ac098603cd021d8182c17860b1f05838039c0a4a05e306c181c1c0e81013d800d823b411de08bd000082de417660c7d01aa829d400220131003b83c941e5209f50050801ec00f20d8904a78027c124e0ae704ed82644124a042b009e826ec005203ab00c38380c00be093b0584831c4167a09c7058e810bc135a0333016e810a406f303d70140c0f54183d018784dd82de417660c7d04778249c15ce036301a98258c18f2040f04e3810bc063a0d3b04d180c6c06f20299015d8061c138e09630207834ec134602bb04dd8276c06d203630204818ac0c4a043b012f82f9c141a054b0084808340b56060901fb80916048a028081bcc271c17660963020780d8c081209b502fd8097c0cfe054f01bc8301c15760132818ec115c088e0455002480b96053209b4809ec253c14ea0355004f8276c00020bb301b28102416f2016f009e8380c12760b09063882cf41ae209c7058e810bc135a03330115834ec1a82043b04d1826d40bfe02bb018d80e5c1a5a02db82d780fda045709ad05d9824ec16120b3d050c83a941dd208ef04c88249c124a0c7d0578818ac0c4a03cd03058183c17860bdb01158089c1a9e0509038880b6c05ca0b5903a38128c16aa09d1036b8274c134602c180f983c72027b094f0477800041766036501b182de412c60c7904e3800ac01260d3b04d180aec0636013d00c3c17fc0c020aed01068282c1276015182d2834b2027b09db05bc82ecc18fa062b026180f340876025f030582f0c163e054b007380e3c0a4a05df03a04024e1d4a0ee904c88249c124a0ae905788113c167a062b026180f341432060b0307826b4178a0bc301998089c05b602e502518274413a60075878e83c5c006f0aa70791400ae129e08ef05bc82ecc18fa09b502fd8354c08aa015f00d8818ac098603cd05f3819f4163e0bc300df8061a0023000105bc82ecc18fa001b04778249c15ce03670204825d400ea0151009e8209c12c60c7904e3810bc10ee002b00498103c00220037069d8268c0576031b01fb816ac0a96055505fe8097c0bf605ff03c04097e0c56062505f3808e617ba07528008c2ecc16f20c7d04778249c15ce040f0408826ec05320853063c8271c1be208730417825d410560855040b821bc10b6083f042e821d410ca0839057482bc400220447022a8113c063a0b3d041d818ac0c4a080704078213c10ce0be703a980424178a0bdb030482c741636064b03268191c0ca20393042f820f41042094f0127821640e8e086304208211410da0815006380b040a620545029a8215c04be0b550419817cc1ace0823011c81b5c0b8e055f040e8212c10860835040681fea081f0af301fec12b40717062b0312809a617ce0752801bc271c04d2038b04dd80a64085e096304ed8264411da0925045e80da406c60409069d8152c134605a502d3816ac0636093b01fc8282c07b203db010681804048a025503158189417ce0109030480a14006e0021001280a3618be0d1a8142c0a14051a0280818ec31e4138e0269042b80e2c10d209bb0429837c410e6082f04ba820ac10aa0b7905d9831f411de092705738205c10de085b041f8217410ea0865041c82ba415e20aef00088111c0639) (ReplayFast.packedGroup 2 0x8bd05bc82ecc18fa035701b280d7406a6042b04b1812bc004a007706c4800a40756007904a78011c063a0a25050f8298414ca0d3b00088268c0fea0c7902d4817bc0aee018d008f80184167a0b1d04d680ccc05ba0229020f807c415020d1a8030c276c11de0991047682494117a0b0705848360c12760a4901908346c14fe0a7b00644009614ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb5902f9814240a2205c3018f82fcc129e04fd0039802cc1a320d1b0012c0abc07fd0011853a827d406aa009f005081af4136a06b104dd81b240d9609db04c8823b4124a) (ReplayFast.packedGroup 0 0x14c22f41696))))
def a22 : List (Nat × Nat) := [(6,0x17107f03e01e00d806483081820b0054022010c07f03881a00c00500240100052019), (8,0x5c41fc0f807803841b20c906082c015008804302140fe07803881a00a004001c00d0052019), (16,0xb882780fe05701f00bc03e019), (18,0x17c07e02000fa07a03a01b00b6055), (20,0x2f80fc07c03041700b705802b41480a2050027412a08c04502000fe07d03c01d00e206402a810808002c014809c04401e00e004800c004), (21,0x3e81d40d40660320154084022009002800c004), (22,0x17107e02b010007d03601980c805c02a812c08403c01800b4044012006002800c004), (27,0x3b51d041e406b), (34,0xb882780bc03e017808003e016), (44,0x17c07e02000fa07a036015409a03c), (47,0xbe05e82e016e0b5053025812a036), (52,0xf805601e009a00d), (58,0x1da8e8471707903a81cc066), (61,0xa603e01980c105e82d40f006c02e014009a044), (168,0x7e03c01c80cc06082d41600ad05202300d802c), (195,0x2980cc03601540a6050026811002a00c), (215,0x5c41f00d806b03401920c4061029012808804302140fe07803881600aa050024005802a00c), (284,0x3e01ea0f00748398150068), (290,0x2ac0d603b01d40b005702a811808a016), (303,0x3e01ea0f006c03401920c405402200d0048), (308,0x3e01e00e9072031c150068), (320,0x3f81f40f606a0330190084022009002800c004), (322,0xab03580fe05802b814808c016), (326,0xb882700b805a02100f00740220100078028012006002800c004), (352,0x3a11c5c1d40e6033013c09a04b), (365,0x2f80fc06082f415a08003e81d00d805c), (370,0x1f00d403c01640ae019), (398,0x2300f805a825410a07802b80e0032016), (444,0x1fc0fa07b0330190084022009002800c004), (452,0xbf05e02c015e0ad052023c11802c), (453,0x3e01e00e406c03401920c405402200d0048), (459,0x2980fc07c03c01c80cc05e02c014807803881540a0044), (510,0xf807803601a00c906202d41500a504402140d0048), (519,0x7c03c01b00d006482d41500a504402140d0048)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x23c16f40b860ccb05f98253c09fa0a4900598346a005309c70217824ec132208ed0493824940051
def a23 : List (Nat × Nat) := [(20,0x5f01f80f806082e016e0b0052028013a09504602280fe07803a01c40c805502000b005202700f007000c004), (35,0x3e01da0c105f82dc1560a204e0248114078021008803c01c009002800c004)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s24 := by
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
  have h24 := step23 h23
  exact h24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2087 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2087 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2087 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2087 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2087 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2087 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2087 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2087 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2087 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2087 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2087 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2087 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2087 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2087 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2087 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2087 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2087 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2087 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2087 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2087 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2087 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2087 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2087 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2087 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2087 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2087 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2087 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2087 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2087 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2087 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2087 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2087 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2087 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2087 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2087 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2087 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2087 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2087 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2087 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2087 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2087 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2087 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2087 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2087 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2087 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2087 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2087 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2087 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2087 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2087 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2087 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2087 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2087 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2087 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2087 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2087 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2087 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2087 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2087 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2087 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2087 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2087 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2087 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2087 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2087 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2087 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2087 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2087 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2087 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2087 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2087 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2087 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2087 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2087 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2087 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2087 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2087 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2087 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2087 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2087 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2087 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2087 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2087 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2087 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2087 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2087 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2087 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2087 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2087 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2087 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2087 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2087 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2087 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2087 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2087 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2087 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2087 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2087 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2087 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2087 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2087 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2087 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2087 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2087 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2087 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2087 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2087 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2087 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2087 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2087 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2087 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2087 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2087 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2087 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2087 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2087 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2087 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2087 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2087 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2087 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2087 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2087 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2087 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2087 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2087 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2087 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2087 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2087 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2087 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2087 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2087 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2087 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2087 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2087 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2087 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2087 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2087 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2087 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2087 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2087 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2087 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2087 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2087 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2087 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2087 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2087 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2087 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2087 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2087 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 16, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2087 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9552) : outRef i%2≠0 → outRef i/2<2087 ∧ newAt (outRef i/2)=i := by
  by_cases he0_75 : i<4800
  · by_cases he0_37 : i<2368
    · by_cases he0_18 : i<1152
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
        · by_cases he9_13 : i<832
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
          · by_cases he13_15 : i<960
            · by_cases he13_14 : i<896
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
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
      · by_cases he18_27 : i<1728
        · by_cases he18_22 : i<1408
          · by_cases he18_20 : i<1280
            · by_cases he18_19 : i<1216
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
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
              · by_cases he25_26 : i<1664
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
                · have h := routePg26 ⟨i-1664,by omega⟩
                  rw [show 1664+(i-1664)=i by omega] at h
                  exact h
        · by_cases he27_32 : i<2048
          · by_cases he27_29 : i<1856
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
              · by_cases he35_36 : i<2304
                · have h := routePg35 ⟨i-2240,by omega⟩
                  rw [show 2240+(i-2240)=i by omega] at h
                  exact h
                · have h := routePg36 ⟨i-2304,by omega⟩
                  rw [show 2304+(i-2304)=i by omega] at h
                  exact h
    · by_cases he37_56 : i<3584
      · by_cases he37_46 : i<2944
        · by_cases he37_41 : i<2624
          · by_cases he37_39 : i<2496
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
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
          · by_cases he41_43 : i<2752
            · by_cases he41_42 : i<2688
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
            · by_cases he43_44 : i<2816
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
        · by_cases he46_51 : i<3264
          · by_cases he46_48 : i<3072
            · by_cases he46_47 : i<3008
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · by_cases he49_50 : i<3200
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
          · by_cases he51_53 : i<3392
            · by_cases he51_52 : i<3328
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
            · by_cases he53_54 : i<3456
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
      · by_cases he56_65 : i<4160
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
              · by_cases he63_64 : i<4096
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
        · by_cases he65_70 : i<4480
          · by_cases he65_67 : i<4288
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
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
              · by_cases he73_74 : i<4736
                · have h := routePg73 ⟨i-4672,by omega⟩
                  rw [show 4672+(i-4672)=i by omega] at h
                  exact h
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
  · by_cases he75_112 : i<7168
    · by_cases he75_93 : i<5952
      · by_cases he75_84 : i<5376
        · by_cases he75_79 : i<5056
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
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
          · by_cases he79_81 : i<5184
            · by_cases he79_80 : i<5120
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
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
        · by_cases he84_88 : i<5632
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
          · by_cases he88_90 : i<5760
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
            · by_cases he90_91 : i<5824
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
      · by_cases he93_102 : i<6528
        · by_cases he93_97 : i<6208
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
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
          · by_cases he97_99 : i<6336
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases he99_100 : i<6400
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
        · by_cases he102_107 : i<6848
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
              · by_cases he110_111 : i<7104
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
    · by_cases he112_131 : i<8384
      · by_cases he112_121 : i<7744
        · by_cases he112_116 : i<7424
          · by_cases he112_114 : i<7296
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
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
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
        · by_cases he121_126 : i<8064
          · by_cases he121_123 : i<7872
            · by_cases he121_122 : i<7808
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
              · by_cases he124_125 : i<8000
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
          · by_cases he126_128 : i<8192
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · by_cases he129_130 : i<8320
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
      · by_cases he131_140 : i<8960
        · by_cases he131_135 : i<8640
          · by_cases he131_133 : i<8512
            · by_cases he131_132 : i<8448
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
          · by_cases he135_137 : i<8768
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · by_cases he138_139 : i<8896
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
        · by_cases he140_145 : i<9280
          · by_cases he140_142 : i<9088
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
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
          · by_cases he145_147 : i<9408
            · by_cases he145_146 : i<9344
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · by_cases he148_149 : i<9536
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9552 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9552 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9552 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9552 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9552 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9552 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9552 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9552 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9552 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9552 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9552 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9552 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9552 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9552 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9552 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9552 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9552 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9552 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9552 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9552 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9552 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9552 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9552 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9552 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9552 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9552 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9552 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9552 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<9552 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<9552 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<9552 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<9552 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 39, newAt (2048+i.val)<9552 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2087) : newAt i<9552 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_16 : i<1024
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
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases he24_28 : i<1792
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
