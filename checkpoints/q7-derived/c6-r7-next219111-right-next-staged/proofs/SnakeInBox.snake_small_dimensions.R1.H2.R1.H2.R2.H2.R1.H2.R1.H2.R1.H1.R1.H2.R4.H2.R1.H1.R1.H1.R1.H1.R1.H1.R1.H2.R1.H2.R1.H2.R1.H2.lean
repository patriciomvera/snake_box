import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x2c6ca602978b1f047411e047c1802cfc17e05f417a2cb8b2d2c64b1805d8b132c481752c44a74021408603780dc036ca852a100d829c00d70358a6c29aca6629900d4298c7d607441d307a81da147c62017a85e905a416817845e0059c565033c0ce14a4524148c0c8031c51c146c0c6 else (if page < 2 then 0x320872b4674797318d2b82bac5b916a05ae18046142cd8b352cf0b3447111b613c04ea2a6d1c514d455b2a44a9043e0486122d0f643a50e343884031010ad91014424103c45e366cb210d6835d0df436d0f043c50f00a760c10d9d3664d913634d893620d87088422408dc22b0a64a6e else 0xe243a30e4561b586a46991743080c297cc5f197c55f0e3cf0490125063d692063818d5a0418b5a023eb8ef6387587c08a022c0ea03a40e85885620246cfe2244d2ba2454fbf3f512ad3af08d347208d8235cea33a88eb146e865d2de07db328c72f1cb91b81e68c68319c7284aac7b4)) else (if page < 4 then 0x64b1aa323bd87e23988ea68908e961b88e461b5875686d86b5ad868e1a4487e216daa121a88586825aad6a7c5d117105c95a4c63c5a2168f6a6c63a6889a1457cc4f914104fa13fc57758c8576688c58958b962d684458415cd62a91aa45e124049466a59a0667964a10e045011115ee else (if page < 5 then 0x719130f6afdd9f91951fd4895a40480521468c522268f9200484da3076f522168edc5047fd21d68dd21c68d9d9c929249f924648a90da42b903e4028f8e3b3411594c406d03540e1d1740f5947718194372b8ef3622cf193bc9cda3c598927130f136235caa24a1937247daaf2489923 else 0x4ac08f7605d7c75f9d8278ee4c66ded46d51a14665195496525d4a46e81d1a9315b3c4fc93ee4fb13ea5081429508942a50c1b6273864674ebd3b0797d3cb6cd9cb3768e4c46b993614d253594d493926c16472777d24c4c5dac74bdd3076ae53106b013164bd93066ae1de14c4dac2))) else (if page < 9 then (if page < 7 then 0x2db9f632d9df622db214d7d84b6b7d82148294cacc7ce0ad27cd8aca7cd4ad084c9f347ccc9062309f801ae86d21b1c8ae22a45d817545d619586507d720777d6465381cc64d7d61f5781be06e7d5a05b142050e142459e16605977cc204c7cb9f2d1655f2c7cae0428105f2a114c3ad else (if page < 8 then 0x4c9132a81f132e81e932d877207f856532387a116e463517d45c117245d522d814d22b815e13d81461d8815a13c436d0dc87520133dd4f763df50528075053807000039d0e523972004801a00335fcd803830e0b38221827e20bc02f48bc83594d5f84ccd62853a12b2c08b6a2da5f65 else 0x89ed6a77da627657e16407d01f3e58f9f3d590df3c898d6427cee25f897950a5459511543620f884222b51c94b352da0de86c14b886ca1ff4fe1445831543e830144187ba0c2866d443887e19d87b13644e793a282713a5827e16a828616c879a1fb819d2764a5128349dd27b49e5331)) else (if page < 11 then (if page < 10 then 0x821e0858a1e08a8bae28667f19e267b99e4679da476949a4b817e271817626e818a2e889b59976661999671a2e48b8d8ee63c18fd63dd955809a025809182f60c583a629e00c89ae00e802e2667fad7bb5ff57fb8a8d6ed5bb96f55bca26489f225d59716a57db9f6c5a8df6b5aa1f6a else 0x87c21f17419d047409cc57309cc07299c7871d617485d5bf97005bfd6ff22d88c4a2d98c4e3266e09bab6ebe0e46eca0e68b25bb48b2e3076d020cd6dca0c88af5b75832a2fb8ae5b778c722bb8be5b1f6c5a0ab82ba2956c6e0b08a5e2f36a41a7269e1a7369d9acf6b49ade8239ad7) else (if page < 12 then 0x8d8dd098d75ccb71f5c128cba3256d223108c09a978bc9a078b8599c8b119178ace2a25c69662896952988e222a500620d4db929b879519987450df86ae1933a1218136161632ff21452c2a1288242069176e03c14464d7936e4e493bdf00892221d7769dd877b62038811db476cddc4 else 0x129c4a345984a23e2449f2f8c49e12d849a7b103280c9c3260c943220c843200c7d6fd0c755e80c603173d9ce4a0c543130c3c4b433d4cd4334ccd232a4c7231acc693164c58314cc522ff4a7a1e1c7501cf873a1ce07371cc072c18586071505efe8dfa37d8de6376777637276de368)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x3860e133840ba92ea0ba42e80b952e50b912e3cb8e2e20b7f2decb772dd1ec928b8a2d7828a2c28a8a252890a235c24a2157a8a1e4618a1d39c0a171ab46ab1a9c6a51a7869a1a586951a4c68b1a0067319a4666198c65c7b144b312c9e0012c5d4312bc4ac67784ab640584512a1700 else (if page < 15 then 0x6069818605580860198035b596d45b496d05ae96b95ad16b1579d5e657955e357795dd576125f497925c495524f492d24a492524749151594561157455515145411474519145450d13a3d74f5b3d68f593d38f4c3d20f3f3cf4f3c3cdcf343904e4038f8e3d38b8e2d38b0e2a3890e23 else 0x23244aa12849c50a983cf0ef828611b045b0a1c3b71200469116045605901620f883cc0eec3b903100c20c782be0a300b3056015605fc16305840c328c419303b254e953653894c252879c1dfc77edd3c74e5d376989a616981a5e67599d5674d9d167318d463498d1633d8b862d581b)) else (if page < 17 then 0x7d1df397cc5f2f7c9df257c8df207c79f1c7c3df5f7d51f4d7cc9f297c55d9e3784dfc5fc4dfa2d34b605a70ac558e9cb7719dc52718dc5f713dc4b5f999b75f697e46cb17e357715d736d8da14f110fa4f00db33144e993058fae30bce852858a151bcc6f56ce53cf24a48f02490917 else (if page < 18 then 0x862a18c877a18b877611c845e11684220e2806a01881e6078805a0c68001ffe813a04d7ff1fbd888e0e8838203083320c482ea03580ca02e80b5f757e9e0117e3602a7e39ffb808a019805df537d45f4f8025fff7ff5f287c99f240ca9ff27e7df217d31f487d99f5d7d6df527d41f4e else 0x4d886c5516418169646f07f3c030744919b46691b008f82303dbc878834918731d56630b661e0878a2f08dc21e18bbe36c86422b1863e2b0857e1608a2e3488d1a1438d0e14289ca3408cfa114849e1268d6e1258d3234984923448d0633d8c7e2ae8bb631d8ab62ec8c6e2928ada2c6))) else (if page < 22 then (if page < 20 then 0x864929e0d4c3932ec850c04d99d86078366457145004b841d62dcb8371b9f7e3f8ce422e31dfd1a49f716741de55b4c129548c3783d155212e59be61afdd8054943860d20bac1abd2655b5d3aa2c2c6de3e3ce6d48252ff39b812261c80e0471837a5b859f84ac1bf64a893f16d25b4d else (if page < 21 then 0x7f24a99703c05a61f5f7704ec3fa17c53ba5b658234630e5780e450d1359fe37c58c717c680917e2d46f38dc6b31bfc8c500344280b542cc28dc0907f6ceab492013a734da9350d99f90100ae27f811881bb8b9939195090f862a00eac3a864a48b47f2dbdf698c29c3d79d3e6355c77 else 0x7b99eac953e54b9526548951a54494f653c94de53694ca52f949e521944a4fd93e428578e4e6228f0bb745ad27049453d14a4c2f700fc3800b5102d2c9d4584a007a61e9517a44f51c0304d810090c9f0282deaf13900bd5138fc76df1fb03fdc41a28e93533f3cae50109fcd0920107)) else (if page < 24 then (if page < 23 then 0xb842e00b7c04b010c04100f003b00e803900e0d7a0504afa0264a4d0fc419606b414f029d96651e936b4da90a942a1af12c19cba732450f0bfc49601e01107665c56710dca87109c5a711929823dca132840a0f242c8c723195d457495d54ef13bb4655b276ca1a966815a065c61719 else 0x5759fe1bd08f62eb4f8263180ab16dc1992848c8730cd6f073f9510283550471b530a1ad4f7a00616c854203db1b8807603b5f550ea439902f0ae95bccfca7e30bcd4f51f171f04374603dcbe00700ef6858ed30ca45dd79cdec22c3ddbf5beca032804a0027fc9f927e02e70b982e3) else (if page < 25 then 0x19e007a0be9b3b0c3804f6894677014031c126564f19f0679286067b1ca87cf014d13645915ef04380795338111620146b6e3012661dce1701604320e9c42c015525612c146c57c4056015dfe4761da5b52fc0df30c8c391adc3ac7d189f37c60f4612e47d05bf1f6749198c502ec138 else 0x95400521c995f016800051cc834d57c8031167ce365b296c600105c577f87b25b1ceb6548050601cdacc65a181700d5fe5658d24110ad27161e19cd499d1442c78cb65aec39d19bc69c6830087485534219e868c19b86b1060818419b54c823d465b199da1e8048671)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x4180c3e1348dac782830a610c42026784a8310e0f4312871a4dd83ea58b0bd460f181148e50b04d8414804adfa904c43cd1ec8f00048d0f3051c02b9c483bc0158c3c003581002e46e4756d23802dd43131ed62e01dc67f0915a2406017ad5814f962c793710c1e1600414149581d606 else (if page < 2 then 0x38d8270fbd41b0c154287df547a7a8d31623d06cf78242894e79e084e1de066b643c120f872c49350237560b3120e924313bdbe015c45592ae551d256982031806db1be2712256c07b04903064de06e541419703c10b2a04d271259acc6d1b5851d24386ff4124c5a9c4884a6f65240 else 0x9c490521ba81824a554210edd04b31fa71204ca7124c9d35e698c6f24e1473465f5d740220c7a1bea1b62e94f066d0060d129c1021b9905d808474332b486b9c4a71241727126b8d3a7407c3d32c4018d0550ae64de53be0001ccd00c52af9c49e736e3542320e5b3c5200c3b9c482fd)) else (if page < 4 then 0x47a7127d541a69c4947b9c488870f75e5e9c4a7129190c5f30c925112659849c49a3066084f39c4903b58e060c2ba81ea0471bf968fd3c49c498399c4a71231181216f5538386858287ea12483ecc13023f07d383dd2ba1ca84844151372414c4b40f0821b15ca71249167121b5d36f else (if page < 5 then 0x9c483b567fa71258be7129c4a7129c4a7129c4982176a83fb9c4a7129c4a7129c4a7129c4a7124c4e7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a71240906df2a64a9a04f67129c4a7120f395450f1d11e5885f651b8e7129c4a712182dbdb9c4a7120bee7124a267129c4a712 else 0x9c4972805100f39c4a7129c4a7129c4a71274327129c488fb14ce71203c8b259c481259c4950b155e0fb0ee81299c4a7129c4a7129c49bdc9c49c009c4a7129c4a7129c4a7129c4a7129c4a7129c4912b4db67124cc27129c4a7129c4a7129c4a7129c496190eda7125d2a7129c4a712))) else (if page < 9 then (if page < 7 then 0x6d267129c48b996cfe7129c4961b9c4a1319c493cc58cd61110dd2fd037e7129c4a7126f5d12a9c48c4c6f9a7129c4a71266667121c9c24489193679c49beb9c4807530d80f49c4a7121e867122691be4782d2649c48ae95635417584e7120c044014d901424cca7124d8a16f86de712 else (if page < 8 then 0x9c480161eedd811cfd01e2c460c34d967129c48c4b4e767120389e1a9c487cb00567121ca428731a926254e06f6477412c219e7129c4a7129c483fc31e449807927129c49fea861a7129c4a7129c4a7129c4a712582671238427129c4a7129c4802d31627129c4a71249190d79c4a712 else 0x3e54ba69c48f829c4843a04a9d0f10927129c4a712412271200867129c4a71217c67129c4a7129c4a7129c4a7129c496419c4a7129c4959a9c4a7129c4a7129c4a71252050229c48d851ca27129c4a7129c4a7129c4a7129c4a7129c4a7129c4a71204ba71243d12779c4a71259ec63c)) else (if page < 11 then (if page < 10 then 0x9c48a9301e16309c497a875704009c496369c4952f6d2a7129c4a7129c4a7124081c059c4a7129c4a07156d104a41da7129c48dab9c49d8814b9bdf707053008253639c4a7129c492739c4a7120391b709c4a7129c4a7129c4a7129c4882c9c4901b9c4a71212c44b09c4a7121096712 else 0x9c4a7129c4a7129c4a7126e2cd569c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7126cfa7129c4a7129c4a7129c49d8d9c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4961a9c4a7129c49d7b) else (if page < 12 then 0x9c4a712410a7129c4a7129c4a7120fe67129c4a7129c4a71206067129c493229c4a7129c48d1c9c4a7129c4a71201fe7129c4a7129c487129c4a7129c4a7129c48d399c4a7129c4a71286d27129c4882e9c4952e9c492d94b027125ea92599c4a7129c4a7129c4a7129c499759c4a712 else 0x9c4a7129c4a7129c4a7129c4a71249ee7129c4a7129c4a7129c4a7129c49d85757a7129c4a7129c4a7129c4a7129c4a7129c4a712834cd479c4998f9c48a9f874e71277d89af9c4801a9c4a7129c4a7129c4a7129c4a71277cd9a10c0a7129c4a7129c4a7129c4a7129c4a7129c4a712)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x9c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7124cc67129c4a7129c4a7129c4a7129c4807d9c4a7120f1a7129c4a71248ea7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7126f9471d9c4a712 else (if page < 15 then 0x9c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c48fb29c4a712 else 0x9c49d8301fa7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a712023e7129c4a7129c4a7129c4a7121f367129c4a7129c4a7126e227129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a712)) else (if page < 18 then (if page < 17 then 0x9c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a71200227129c4a7129c4a7129c4a7129c4a71266027129c4a7126dd27129c4a7129c4a7129c4a7129c4a7129c48fb99c4a71233f6712340a7129c4a0f59c4a7129c4a7129c4a7129c4a712 else 0x9c4a7129c4a7129c4a7129c487cf9c48d889c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c49b899c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a71211f27129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a712) else (if page < 19 then 0x9c48fb49c4a7121b4a7129c4a7121e0e7129c486d1361c14f9c4a7129c494559c4925a9c4a7129c4a7129c4a7129c48d869c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7124f846259c48d049c4a7121c9a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a712 else 0x2e7e7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c492479c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a712266dd849c4a7121e127129c4a7126d667129c4a7129c4a7122e767129c4a712))) else (if page < 23 then (if page < 21 then 0x9c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c481f59c4a7129c4a7129c480799c4a7129c4a7129c4a712609a7129c4a7129c4a7129c4935f9c4a7129c4a7123e0e7121ed27129c48c3a9c4a71210867129c4a7129c4a7129c4a7129c494799c4a7129c4a7129c4a7129c4a712 else (if page < 22 then 0x9c4a7129c4a7129c4a7129c4a7121cb9b439c4a7126dda7129c489540dfa7121ce52ae9c4a7129c4a712024a7129c49c129c4a7129c4a7120e8e7129c4a7129c4a7126e767129c49f549c4a7129c4a7129c4a7120ece7129c4a7129c4a7129c4a7129c4a7122bae7129c489329c4a712 else 0x9c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4807213809559c4a7129c4a7129c4a7129c4a71283227129c4a7129c48f0e9c4a7129c4a7129c4a7129c4a16e9c4a71254ce7129c4a7123c367129c4a712)) else (if page < 25 then (if page < 24 then 0x9c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c49b419c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c48fb79c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a712 else 0x9c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c496769c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a712) else (if page < 26 then 0xc4000b0031518003d51e66827129c4a71207d27129c481f39c4a7129c4a7129c4a7129c4a7129c4a7129c48f189c4a7129c4a7129c4a7129c4a7129c4a7129c4a71201ea71205367129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a7129c4a712 else 0x86167129c4a7129c4808014c52669c4a7129c481a49c49b429c48dae545a71236b486a546847011d0473)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x2a4072029013d480a404e025e4052027012d4829c0520279302980cc02e014009c0440069302980cc036014009c0440069302980cc036017009c044006a7033809c00f4e06701b809e9c06e027003e701b809c00f9c05e027003d380dc05e027ce037017809e9c06e029013e701b80a404fb80a404e007a701780a404f9c05e029013de029013801f701780a404f520a50148096480a403200d00500250110012480a403200d00580250110012940ca025002d280d404a005ca03501280169406a02d012e501a80b404ba80b404a005a503280a404b4a0290128017280a404a005a501a80a404b9406a029012d280b4052025ca02d0148096d014809400ba80b4052025f205901c80663009801c008003201600a00223009802c008003201600a00223009802c00e004001900b00223009802c00e004001900a0022c80840320159702b80dc02f2e03700c805eb80dc032017ae01900b801f700c805c00f5c03e01900bee01f00c805fe01900b801e540aa03500aca80d402a005aa03500a8016540aa01900aca80d4032015aa03500c8056a806402a005d4032015002d500e806402ba8074032015e806402a005,0xd6e0d3f0d100ce30cb40c500bec0b880b590b2a0afb0acd0a9f0a700a420a1309e509b80989095b092e090108d2086e080a07db07ac077e074f072106f406c5069606680639060b05dc05ae05810554052604c2045e03fa039603680339030a02dc02ae02810253022601fa01cb019c016e013f011000e200b400870059002c0000) else (if page < 2 then (0x1e4072037014f20370148067c80e406e035e406e03500cf203701a80a7f81dc07e0379b02d80ec03e01c00dc0640269b02d80ec03e01c00dc0640169b02d80ec03801b80c804c0169b02d80ec03e01c00dc04c016ee037013805fb80dc066017ee037019809ff01b80cc04f6e03901b809f901b80cc04ff40ea03d01af903a80e406b3405a01d007803801a80c80293405a01d007803801a80900296a07501a8096d40ea03d01afa0350128057a80d4066015ea0350198097d01a80cc04b6e0b301b80ce6407201d00d8068033011004a640b203900e8068033011004acc0e6037019d980ec06a033e603701a80cfb01b80d40672e03700f806002f015009801d2e05700f806002f015009801d2e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801df80bc04e00faf01f80bc057f80bc0560279602b007803001680a804800c9602b00d803001680a804800c9602b00d803c01800b405400c9602b00d803c01800b404800cf405a025006fa02d0158036d015809401be80b40560259502a80d403a01700ac04400aab03580bc0575603b01780aeac0d602d015d580ec05a02bab01780b4057ac05e02d015f602f01680ae5006801c00c00520260120022500a803400c00520260120022500a803400e00600290130022500a803400e00600290120022a4052025004d480e4052025,0x1059102b0ffe0fd00fa30f760f480ee40e800e1c0db80d8a0d5c0d2e0d010cd20ca50c770c490be50b810b520b230af60ac80a9a0a6d0a3e09da09760947091808ea08bd085907f50791072d06c906650638060905dc0578051404b0044c041f03f203c503980334030502d602a702780249021b01ee018a012600c2005e002f0000) else (0x53019806c028013409404400653019806c02e014009a04a00653019806c02e014009a0440066d026812c08b7409a04b022d2c28f4b0a2d2819406a02d013009604200552819406a02d01380960420056581ac09a04bcb0278134097ac09e04d025db027813409747093d1818c066027012008e04200351818c06602b012008e04200363815c08e007c7033815c08f9c0ae047003e3813c08e007c702b813c08f5c09e047003e702b813c08f45095d1424b4508add02a813408b44062019009804802281080094406201900a804802281080098a05502280172815408a005c5026811400b8a05502681172815409a045bf03f80fc03f7e07f01f80bff80fc05e01fbf03f80fc06ffc07e03700fff01f80dc05ffc07e03b017ff01f80ec06f7a07d01e80b7e80f405a01dbd03e80f406b7a03d01a8077e80f406a01dbd01e80d405bf407a035016fd01e80ec05bf407a03b01ace017004001c80d806802800c4e017007802000e406c0340145c81e4072019b903c80e4053720390148067c80e4052019b903c80e406be407203500cdc80e406a029f203901a80a7901a80a40337207901c80dfc80e406e019,0xd570cf30c8f0c2b0bfd0bcf0bb90ba30b3f0adb0aac0a7d0a4f0a210a0b09a70943091408e508b708880859082b07fd07e707d107bb078d072906c5069606680639060a05dc05ad057e0550052104f304c504970469043a040c03dd03ae03800351032302f502c7026301ff01d001a101720144011500e700b8008a005d002e0000))) else (if page < 4 then (0x1fc0be05b027ff02f816c0afba07d02e8077740fa05d026fd02e813403bba05d02a8077740fa05d02afd02e815403bba05d02a8136e815409a01dfa05d02a8137e81740b604dfa05d02d8156e816c0aa04dac03600f006002c81580a8048ac03600c005902b0150090018ac03600f006002c8158090018d903c8164033e40b205500cec81e40b2057f205902b8066c815c0aa019f205902b8157f81dc0be057f207702c815eac0d603b01780b0057029005aac0d603b01600ae052023005aac0d603b01780b0057023005b5c0ee057023f702b814c02fdc0ae053023eb81640ae047d702f81640af640ae05300bfd03a81740abe40ea05902ad501a807402e01600aa0520225501a805c02c01540a404400a5501a807402e01600aa05200a5501a807402c01540a404400a5501a807402e01600aa04400a6a815408a015d503a815408bd40aa04500aea81d40ba055ea05d02a8057540b2055022f502c815408baa05d02c8157a81540a6015aa0530228057a81540a6045a9851ea6145a901c80b405602a014c084012a903480e405a02b014c084012d303981540a7a605702a814ed815c0aa053a703380dc05e028013c094046a703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ea603300d805c0280134094044,0xf2d0eff0ed10ea20e730e450e160de70db90d8a0d5c0d2e0d000cd20ca40c400bdc0b780b490b1b0aec0abe0a900a620a340a0609a2093e08da08ab087d084f082007f107c3079507670703069f063b05d705730544051504e704b8048a045b042d03fe03d003a20374035e034802e402800251022201f40190012c00c800640000) else (if page < 5 then (0x1fc0f2077033f903b81cc06fe40ee07302bff03c81dc0e7750a2f5032815406bea07d03a80d7d40fa07502afd03a815406bf40ea06501afd03a81940abea07903a80d7d40f207502af903a815406be40ea06501af903a81940abea07d03c81d7e81e40ea035fa07903a8157e81e40ea065ea07302a80d7e81d40e6035fa0750398157c81d40e6035f20750398157e81e40ea073b8855ee2155b8853ee214db884dee2135b884bee212db884a6e2119ef03f81bc05fde07f037813ff81bc09e02ffe06f03380bff81bc0d602fef03f81c40dffc0e206f017ff03881bc09ffc0e206f033f103781ac09ffc0e206f035fd036813405bf40da065026f681c40da02de206d02680b7b40fa071036fd03881b405bf40e206d026fd03881b40cbc40da06b016f103681ac09bf40e206d035ef81fc0be01fdf03f817c09ffc0be04f00fef81fc0be057fe05f02b807ff817c0ae04f,0xa850a570a2909fb09cd09b70989095a092b08fd08cf08a108720843081507e707b9078a075c072e070006d206a406760648061a05ec05d605c005aa0594057e05680552053c0526051004e104b204840456042803f903cb039d036f0341031302e502b70288025a022b01fd01cf01a101730145011700e800b9008b005c002e0000) else (0xc6053025811c088043801b10148094046022010a0048082040f20718103e81e40e30207f03c81c6040fe07d038c081fc0fa079bf85c6fc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbf81dc0be03ffe07b02f80fff81ec0ee03ffe07b03b817ff81ec0ee06fbe85c6f80fc04001f40f40740360172f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3e81d40ba03dfa07503680f7e81ec0ba03dfa07b03680f7e81ec0ea03dfa07b03a8177e81ec0ea06dbd8516f40fa03e01ec0e406a02d00eaf40fa03f01ec0e406a02d00ebec0fe07d03dff03e81ec077fc0fa07b02dff03e81ec0d7fc0fa07b039de42e37807c02000f207603a01a00b17807c02000f207603a01a00717807c01e40ec07403401600717807c02000f207603401600717807c02000f20740340160071e40ee07501cf903b81d40b3770a3c081fc0f2077bb03d80f007703901980ac036f703f81dc06fee07f03b815ff81dc0ae037fe07703380dff81dc0ce057fe07703980dff81dc0e6057f703c81dc06fe40ee05701bf903b819c06fe40ee06702bfb81fc0f2077fe07903b80dff81e40ee057,0xf300eda0e840e540e250df60dc70d980d820d1e0cba0c560bf20b8e0b600b320b040ad60aa80a920a2e09ca09660902089e08700842081407e607b8078a075c074606e2067e064f062105f305c505970581051d04b9045503f1038d035f0331031b02ec02880259022a01fc01ce01a001720144011500e700b9008b005c002e0000)))) else (if page < 9 then (if page < 7 then (0x16e0af053809edc15e0a7043d4829c10e027e7054829c10f6e0a9053809f9c16e0a9053db82a414e087af054829c04f5e0a9053821edc15e0a9053f202d01580a505102100496a0a504280979416a0a5042da82b414a025b5056829410b520a50428097941520a5042da82a414a025e505a82a414b6a0a90528216b41520a5042ef02f814009f04b023803db80bc050027412808c00e6c02e014009904b0250111b00a004c825812808800c6c02e014009904b0220031b00b8050026412808800c5c826412e0199904b8254033ac0b604f026012e09200b6b02d8130097049021802dac0b604f025c12408600b6b82dc12e017d704b821c02fae0b704b821f5c16e09f04bdb827c12e087d704c825c02fae0b704c825e6412e08700beb826412e087b704c825c10fae09f04c825edc13e09904bcf826412e087f506a82d412ba809c04c025412408400a6a02d013809804a8248029a80b404c025412408400a6a82d412a015d504a821402b6a09504280575416a095042ea82d413a095d504e825410b6a09d04a82166412a08500aea826412a085b504c825410baa09d04c8256d413a09904ace826412a085ce057027811e08a043003b3015809c046822810800c,0xe090dda0dab0d7c0d4d0d1e0cef0cc00c910c620c330bdd0bae0b7f0b500b210af20ac30a940a650a360a0709b1095b090508af0859080307d407a5074f06f906a306740645061605e705b80589055a052b04fc04cd049e046f0440041103bb0365030f02e002b102820253022401f501c6019701680139010a00db00ac00560000) else (if page < 8 then (0x17e0b704b80defc16e0a701bdf82dc14e097f705b82cc06f6e0b3053825efc16e0b301bfb82fc16e0b3bf05b82cc12f7e0b7059829ee416e09701be082f41720b5bc05c02d41640a404a00d3d01780b805a82c8148034f405e02e016a0b204a00d3d01700b50590290128034f405e02d41640a404a00d3d01780b805a8290128034bd05a825406b7a0b50528256d416609501afa82d4166095f505a82cc14b6a0b30528257d417a0b5059de82d4166095bd05a82cc14be40ba05a02cc1440920197902e816c0b30510248065e60b705a82cfb817c0b005782a814c08ebe05802bc1540a604700bbb81600af055029811c02eee05f02c015e0a604700babc14e08f017df82bc14e08faf055823c05f5e0ab053823ef01600ad055029011802cec05e02c015a0aa05200b3b01600ad055029011802cec05e02c015a0a404600b2f415a0a5046de82b415608dad055829411bd40ba05602ac14408a0157502e815c0ab0510228055d60bb05580afac15e0ab015dd82b415602bbb05782b4157d00b805802a414c0a40445c02c01520a60520220051d00b805802a414c0880147402e01600a90520220051d20b905480a7a41520a5014f482e41520a5e9054829c053d20b9054829fa41520a7052f302d815c0a7051021804dce0a7043809edc14e087013f382dc14e087,0xf410f120ee30eb40e850e560e270df80dc90d9a0d6b0d3c0ce60c900c3a0be40b8e0b380b090ada0aab0a7c0a4d0a1e09ef09c00991093b08e508b60860080a07b4075e072f070006d106a2064c05f605a0054a051b04ec04bd0467041103e203b30384035502ff02a9025301fd01ce019f01700141011200e3008d005e002f0000) else (0x73835c1920c7cf064831c08f9e0c9063821f5c19e0c9063f203501980c50610210089aa0c50428117941aa0c5042ea833418a085c9062821408bca0c90628217541920c5022ea832418a085e506a832418b9a0c90628117341920c5042f283341920c5d5066832418b820be05e02e01600a00204001820be05e02c014004080030417c0b805802800810006082f01700b00500102020c105e82e6020c105f82e6020c105f82f7f817e0ba05b02b813c03ec105f82bc07f820bf05b80ff0417e0b704fe082fc16e0afc105f82ec07f820bf05d82bf0417e0bb05bfe02f41740b40560270079fa0c105e80f7f41820bd04ee082f415a03dc105e82b413b820bd05a80f7f41820bd05ae082f416a09dc105e82d415b820bd05d80f7f41820bd05de082f41760adc105e82ec16bf00b905b02d015009801c6082e4132039c105c82a4073820b90548267041720b501ce082e416a099c105c82d4153820b905b8267041720b7054e082e416e0b5c105f82e416fec0be05c02dc1640a604b5f02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806dec0b805b82c814c09601b7b02f81700b7053025806dec0be05b82c814c09601b7b82fc16e037,0xe0f0de00db10d820d530cfd0cce0c9f0c700c410c120be30bb40b850b560b270af80ac90a730a1c09c5096e093e090e08de08880859082a07fb07cc079d076e073f06e906ba068b065c062d05fe05cf05a005710542051304e404b5045f0430040103d203a303740345031602e702b80289023301dd0187013100db0085002f0000))) else (if page < 11 then (if page < 10 then (0x37c1ae0c704beb834c18e097f706b834c18fbe0d7069825fdc1be0d7069ef835c1a60c7f406e03601aa0d20620153701b00d50690310128054f406e03601aa0d204a0153d01b00d50690310128054f406e03601aa0c404a0153741aa09502afa83741aa055dd06a83140abba0d50628257d41ba0d5062ea834c18a095f506a834c18bba0d50698257d41ba0d5069ee83541a60c5f206b03501a60c2049014bc81b40d40698308124052f206d03581a60c2049014b5c1aa0d3029f9835c1aa0d3db06b83541a7bc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809d9e0c7047813fbc19e0c7047ef833c18e08fcf065831c11fb80d0066832818808c02676034019a0ca0620230099d80dc068033418808c02666831411a04ddd066831411bda0dd06683177419a0cb046e6832c18a08ddd066832c18bd40da06703301960c20457503681980cb0610228095b60cf065812f6c19a0cb025ed833c19a0cbd8068032418c0c40440123a01a00c90630310110048e806c03401920c60440123a01b00d00648310110048e906c832418bd20d9064831fa41920c7062f3035819c0c7061021808dae0c7043811f9c1ae0c7043eb833c18e087c9063821c08fce0c9063821f5c1920c7023eb832418e087,0xf1a0eeb0ebc0e8d0e5e0e2f0e000daa0d540cfe0ca80c520c230bf40bc50b960b670b380b090ada0aab0a7c0a2609d0097a094b091c08ed0897084107eb079507660737070806d90683062d05d705a80579054a051b04ec04bd0467041103e203b30384032e02d80282022c01fd01ce019f0149011a00eb00bc008d005e002f0000) else (0x7a83941aa0b5f5079835416bfc0f007783a81cc0ce0377f03c01de0ea07302b80ddfc0f0077839819c0ae0377e03c01da0ea07203300d9f80f007683a81c80ac0367e03c01da0e406602b00d9f40ee07603ac1940aa0357c03c01d20e607203200d1f00f007483981c80a80347483941920a9e90738324153c20de06e03601a00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500182020e106e8346020e106e8366020e106f8346020e106f8366020e106f8377f81be0da06b033813c05ee106f827c0bfc20df067817f841be0cf04ff0837c1ae05fe106f835c13fc20df06b833f841be0db02ff0837c1b60cfe106f836c1aff80dd06d035019809c02e7e83841ba09de106e83340bbc20dd0668277f41c20dd066f083741aa05de106e835413bfa0e106e8357841ba0d5066f083741b605dfd07083741b7c20dd06d8337841ba0db06afd03781b80db06903280b5c20d90648167841b20c904cf083641aa099e106c8354193c20d906b8167841b20d704cf083641ae0c9e106c835c1abec0de06c035c1a40c602b6f03601ae0d206302580adec0de06c035c1a409602b7b03601ae0d206302580adec0de06c035c18c09602b6b831c12e057df06b825c0afee0df06b815fdc1be0d704bef835c18e057,0xefb0ecc0e9d0e470df10d9b0d450cef0c990c430bed0b970b680b390ae30a8c0a3509de09ae097e094e091e08ee08980869083a080b07dc07ad077e074f072006f1069b066c063d060e05df05b005810552052304f404c504960467041103e203b303840355032602f702c80299024301ed0197014100eb00bc008d005e002f0000)) else (if page < 12 then (0xf783bbde06ef683b3da06cf481a3c2060ef837bba0dcee8173b20d8eb835bae056ea8353aa054e9834ba6052e7833b9e04ee68333960cae481238e046e2831382040df82fb7a0bcde80f3720b8dc80e36e036da82d36a034d982cb66032d782bb5a0acd680b3560aad580ab520a8d480a34e0a6d3809b4a0a4cc82632e096cb805b2a094ca8052000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83581aa0d406983481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83581aa0d406983481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407103801be0de06e036c1b40d906b83581aa0d406983481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d406983481980cb0652020e10608206020fd0708307f81f80fb07903a81b40bafe07c03dc1e40e606b01dbf81f00f7079039816c076f706b82dc0efee0e706b82dfdc1e60d705bfe03e01ea0f207203500e9f80f807a83c81c80b403a7a835416a075,0xee00eca0eb40e9e0e880e720e5c0e460e300e1a0e040dee0dd80dc20dac0d960d800d6a0d540d3e0d280d120cfc0ce60cd00cba0ca40c8e0c780c620c4c0c360c200c0a0bf40bde0bc80bb20b9c0b860b700b5a0b440b2e0b180b020aec0ad60ac00aaa08b206ba04c202ca029a026a021401be01680139010a00db0085002f0000) else (0x190048009db00d80276809301a5a00d00275c0930175600b0027500930145400a0027460139800c004ff811607efe03f002ff00f800bf803c002fc00e000bd602b002f500a800bce027002f3009800bc804581232009000b8b021db00d801768034005d7022c05d5808b0165600b001750028005cc006001716013d306582a40a604b014ea831c15205502380a74c18e0a9029811c0539a0c7054813408e029cd05e82a409a03d014ea82d415205501a80a71c16a0a902380d40537e0b505480fc06a029d505982a40aa033014e982cc15205301980a6fc1660a901f80cc0537a0b305480f4066029b305582a406602b014e282ac14a04501580974c16609902980cc033960ab04c812c056019df05482640be02900ce982a413205301480673415209902680a4033960a904c812c052019bd054826407a02900cdb82a413203701480674c16609702980cc02f660a904b80cc052017c5054825408a02900ac02080ff83fbfa0fcfc83e3ee0f6fb81dbea0f4fa81d3e20f0,0xbbd0b9b0b790b570b350b130af10acf0aad0a980a760a540a320a1009ee09cc09aa0988096609440922090008eb08c908a7088508630841081f07fd07e8079f0756070d06c4067b063205e905a00557050e04c5047c043303ea03a10358030f02c6027d023401eb01a20159011000c700b0009a0084006e00580042002c00160000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x16c0ac01b00b2d01580340165702b005c02cfe05401f8051f80a803e00a3e01500780147802a00e0028d60540158051a80a802a00a33815004e0146602a0098028c80540120051500430145b02a006c028b405400d00515c0a801700a2b015002c0147f028c0fdfc07e011fe01f0047f00a303c7c01e0047e0070011eb0158047a8054011e70138047900a302464012004746043b601b008ed0146034b401a008eb014602ca8014008ff813007e00c7e02600f8018f804c01e0031e009803800635813005600c6a02600a8018ce04c01380319809802600632013004800c4c010c0316c09801b0062d013003400c57026005c018ac04c00b003150098014006260046018fe04981fbf80fc013fc03e004fe0126078f803c004fc0126070f0038004f580ac013d40498153500a8013ce049813b3012604ccc026004f20126048,0x9f909ca099b096c093d090e08df08b008810852082307f407c507a307740745071606e706c506a30681065f063d061b05f905d705b505930571055c053a051804f604d404b204830454042503f603c703980369033a030b02e902ba028b025c022d01fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (if page < 15 then (0x1f80cc03e0133e01980780267803300e004cd60660158099a80cc02a01333819804e0267f03200fc048fc06401f0091f00c803c0123c01900700246b03200ac048d406401500919c0c802701233019004c0247f01f8087f807c021fc01e0087e0070021eb0158087a8054021e40120087fc0b603f00dbf016c07c01b7c02d80f0036f005b01c006dac0b602b00db5016c05401b6702d809c036cc05b013006d900b602400dad8086036fe05a01f8069f80b403e00d3e016807801a7802d00e0034d605a0158069a80b402a00d33816804e01a6602d0098034c805a01200696804301a5b02d006c034fe05701f805df80ae03e00bbe015c0780177802b80e002ed6057015805da80ae02a00bb3815c04e0176602b809802ec8057012005d5c0430175b02b806c02eb405700d005dfc0ac03f00b3f015807c0167c02b00f002cf005601c0059ac0ac02b00b3501580540166702b009c02ccc0560130059900ac02400b2b008602c,0xb310b020ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f087d085b0839081707f507d307b107820753072406f506c6069706680639060a05e805b9058a055b052c04fd04ce049f04700441041f03f003c1039203630334030502d602a702780249022701f801c9019a016b013c010d00de00af0080005100220000) else (0x1f00ed3009e6013c4043880271006c200dd004e200f8401fe009f006c7803e780bc01f3c03e00fbc03e00f9e00f003de00f003c68036680b401b3403a00db403a00d9a00d002da00d002cb005c48026900c80272009002d2009003e40120078e027003c7007801e7007801e2803400b4602387003c280178b1c0f811bbf121846fd179ed3164ff81f807e03e7f03e00fc078fc07c01f00f1fc0f003f01c3f01e007c0387c03c00f0070fe06b01f80adf80d603e015be01ac07802b7803580e0056fe06a01f80a9f80d403e0153e01a807802a7803500e0054d606a01580a9fc0ce03f013bf019c07c0277c03380f004ef006701c009dac0ce02b013b5019c0540277f03300fc04c,0x83908270813080007ed07da07c707b407a30790077d076c075b07460725070406e406c306a3068e066d064c062c060b05eb05d705c205a20583056305440523050204e204c104ac04970482046a0452043a0422040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 17 then (0x12e089043e2829410b8a095042d2825410b8a08d042d2823410b2a08d042e2822410b4a089042ca822410b840a2049022810c084a3043c9821e2c10f4608593042c38217d81d40e7ac09602bf606b015fb035812f681ac0579c08e027ee067013f7033811fa819404bd40ca045eb035f3819f940cbcc0cfac0cfcc0cbac0cbec0b604bf605b029db029812ef816c097ec0ba05bba05b025d3021c7021fb01d80afb01980afd80fc077f80ec067ec07a03bf407602be2031014f101880b7101680a7880c405f880bc053880bc05b3808e5011c201d00cc201f00ced816eec0773e01f9d00edb00ff601f,0x7490727070506e306c1069f067d065b0639061705f505ac05970582056d05580543052e050d04ec04cb04aa0489046804470426040503e403cf03ba03a50391037d036903550334031302f202d102b0028f027b026702460226020501e501c401a40183016201420121010100e100ce00bb009b007b00660051003c002700130000) else (if page < 18 then (0xbb05982aefc1760abbf05d82cef41760abbd05d82cecc1474e0a3a5051f08304143be0bf04fef827c11f7e09f047ef827c12f7e09f04bcf825c11fba0bd04eee827411b7a09d046ee827412b7a09d04ace825411bb40ba04f027012408adb05ded827eec13f3e093db04edd82767c13ba6093b3049cb824e54127a00b00500238118088d1044e8823634113a208f8f044c782373c15e08fcf04f823ebc13e08fcf047821ebc11e0879f047821f3415a08dcd04e8236b413a08dcd0468216b411a0859d04682162c0175608bc9054822724112085c9044821e64112087c7053821f1c12e087a704b821f1c11e087a7047821e5c11e087,0x7b0078e076c074a0728070606f106dc06c706a506830661063f061d05fb05d905b7059505730551052f050d04c404af049a04850470045b04460431041c040703f203dd0394037f036a03550340032b031602f402d202b0028e026c024a0228020601e401c201a0017e016901540132011000ee00cc00aa00880066004400220000) else (0x2f00f807b835c16e08003c81d00d0038d805b82801320940440062fc0fe06f82000fe076037015c07d2805401a007003001780a400fec0e106f03601ae0d5068028012c095030015b601ae0b70548280132018e106f83681ae0ba04e0248115c80d406603201080440120050018009520a303f81c40df7807c028c10007f03e81a007003701ade01f008003f81f40f206801c00dc06b7807c02000fa07903b01a00700359401a007003701a80c005e02d01480225006801c00d406002d01480980117c0b0051823805dac09e04c025c12408602b8067841ba0d505d028c13df80f807903901780b805a828c0697807c02000fa079034016006a029d806b83401920c4044012008f9406a02d013009604201d007803801200579834c167ee0f3059fb83cc1a7f60f7079fa83cc167ea0f3069fb83d41e7de0eb055f783ac197da0eb055f683ac197ce0c7053f4839c14fd20e7063fb83a41cfde0e9073f6839414bea0ed072f4839414bd20e5062fa83a41cbda0e9072f903a81cc0e4061028bcc147d60a3f3075f3828fcc1cfd60e7e5051f98397ac1cbce0e5fb06f836f7c1b60cbdf06d834fec1ba0dbdd06d832f741b60d3df06e836f841a20c9e10688337841a20cf,0xe1e0da00d4a0cd90c750bde0b880b250aa90a6d09ef097109000882081107d50772072906b9064805e5055b0539051704f504d304b1048f046d044b0429040703e503c303a1037f035d033b031902f702d502b30291026f0226021101fc01e701d201bd01a80193017e016901540132011000ee00cc00aa00880066004400220000)))) else (if page < 22 then (if page < 20 then (0x3c01da0ea07203301597807c02000f206802c015c070037a6033013007d03881700a004400c0032980cc03e81c40b80500268110019ce0c905c02c015208804380a35016809c04a82100299e0c905302581100870036a0218108054cc04302100992c05601c409a03c01800b404800cb404302100697e07f02000fe076038817809e03ed7067829812c08e044021c00d2e06402b80fe07102400f806002600764831c10e0560276082fc15007f01f80a3e01e00e907303541920c505401a3341920b0056828011c088fe05f82d807e02fac0430210059d00d806803241700b0054822010e0480147c030814408604201e38417009904b02200f004800c6802c014008b0446a02b80fe0710378153f81ee0d603c81dfe01e00e907303901900790247403541920c60530258110087024001bf41c20c105c02d4160040a6033015006c02e014008802800647821c09c02efd07083041700b00568103841b00d506803041500a003e0180051fa0e106c03541a00c105001838419209904b0250110018e106e03601a00a004081e40e3fa0e106082f01700b00205301980c803601700a00480220032e209c02e00f004001d00a0032a010c0840144c0218108018b6043021006d900860420122fc17a07f03e810007f03e01d80e406e035016807c03ad4053815006c028013ec03541820b50500264110018ee05f02c014602eb0051827412a02cbe03f017a08003e81d00d805c01adf81fc0bf04001fc0ec06e02f00ded41600a304e80b28c0c602b012008e042013801b901a80cc0628308108055026ca015006801c00d4060029002d8028c11807d01e80d6580ac03600f006a03001680a4019ba0d806a83401920c604a8220091b80d806a83481880b502a5f81fc08003f81e40dc05e01f00df841b80db06c035c1a00a00305e01f008003f81e40e806801c00def80fc07083601ae0d5068028010007d03d01d00c005f01e7083601ae0d506802800c005f02ef083781b00d506802800c005d,0x16ca168116101592152114be1475141f13f013c11350132112b0124d11cf1193114a10da1084104810190f8f0f460ee30ea70e5e0e220dbf0d420cec0c7b0c4c0bf60b790b160ac00a5d0a0709960932090308d408a5087607c4077b071806dc06a0062f05be0582051e04bb0457040e039d032d02d702660203019200d300630000) else (if page < 21 then (0x3681820bf057827012408abe03f016a08003e81b00b8035012c001c20de06e03600c11808a035416a09802c015007003400c80580240080027a03601aa0c404a01f40ba04dd006082bc13e08c04464831815e0a604b021c00d4e06701dc0dc057028013c02e00e97043806402f928c420ba01d7403841aa0d0064822010a048ec07083541a00cd0460214099aa0bc05c02d41640a401a7602ec1600ad0520230059b80cd05e028013a094b404c025412408d00a4d016807d03c80f006a0290120053a01840b805802a414c0a40510248115aa0c90520250118088042de01f008003c81a00b005501a80a7341920a404a022010b9a0c405202501100850026102a41440920450227f817e0b6055829c13c03efc07803901980bc05802b414808c03600b3601aa0b8050026411008500c5be2c9827813802100cee030415a0a004e82500396808403a011007803801200500180092e05701ec0dc06b01f00c005e00efe07d03d81980c804201100780380120057203501980c805a02100e804401e00e00480152c05601b007802d01500931015a0a904a02301100850026d030417a0b504f0248115c80b4056029414408401a80b6d811a08602600db1815e0a904b023410e006c105181f40e206df606f03741b60d806b83180ad820bd05181f407bb80db06c035c1aa0c405a81528e04201100480140060024b815c06e02780f806002f0137e83681820bd04f0248115e80bc05c028c069ae0c905b82a414009900c7c03c01700b005181a0051780a304480b2000c105d82e01600a00206802c014008e0440037e81bc0dc06d8348195b40cc06082f413c09c04902341140840065301aa0cc06483140d805c0280134019cc0d6067031c18408602b813edf164c13c09c00f0073681820bf05b827012408a8003601a00bd05d028c14009e0306b0218108056f005702000e206e03400f805e026004d7021810802ef004302100e19c086042013be01e00e9072032018e068,0x168a163415c3157914c71464141b13c51354132512f31290122d11d71181113810ef107e10010fab0f3a0ef10e9b0e520dfc0d720d0f0cc30c6d0bf10b800af70a610a0a09a7095108ee08b2085c082007bd0781071e06c70663060d05d1057b052504f6049f0456040d0383030502a202560200018f016000e300b4008500560000) else (0x3b583f80fddac1f807ced4743ddc6c7d8c69fd8869dd3c677d38675c98625c94623c445fbc405f9c205e9bf05d1b4857d93445f8103e1d806739c0c46d20440023b583e00f1d80c105a82c015a0a904600b2580ac04681b00780300168092fc1700b705a82cc1600a904a82200517e0bc05c02dc16a0a70520250069ec0be05e82e016e0b504b025406d7e07f03d81820b805b829812c08003f81d80dc05e01b4001f80c105c02d01600ac050027008003cd705f02e016e0b205300da7c0fe07d03d81980c8042011007002400aa2810804401200500180092c05a82b01520a503600f006002d0065f81fc08003f81f40ec06e03301900bc04201100780380120055f81fc08003f81e80ec05e017df02dc1600af055023805c027bf04001fc0e106e034014008003f81e40ec06e02b80fbd81820b805b82bc15209601b5e01f008003e81e40d005801a8066f00f804001e40e806802c00d4033e80c105c02d415a0a904a00d2f817407e03d010007d03c01b00c805c02a00f0069820be05c02c014007d02000f406b2c05601b009a03c01a80c005a029d0066832818808c03e81c40da04c9402a00d003801a80b4052008fa03f01ec0e406a03301900b404201d008af607203501980c80420117ec0fe07dfc05a02000fa074036017007803801a80900292c05601b007803501800b4018005bf03f810007f03b01b80ae04f01f5f81fc08003f81d80dc05e01b80befc0fe06082fc15e08003f81d80dc05eda05782b415609e04e02481154e06701b80bc050027811805f2e05701fc0e2037017809801d2c05601b009a03c01800b40497807c01f40f20760340160071cc0b6057029c14408601b80be5c0ae038813c07c02f01354c084022009002800c004df06d02fc17409c049022a500a803400e006e02f0148022500a804201a009404401c00a8048014006,0x153a151514f014d814c014a8149014781460144814301418140013e813d013b813a013881371135a1336131112ae124a11cd115d10ed103b0fb00f5a0ed00e790dfb0d2f0ccb0c680bb60b530ae20a710a0e096908f90888081807b4072a06d306b0061905a8053704c6044803e50381031d02b9025501f2019b014400ee008a0000))) else (if page < 24 then (if page < 23 then (0x4ac0b403a00f007002400a93816807401e00e00480152502d00e803c01c009002af60420110048014006002564084022009002800c004a58108044012005001800939021008802400a00300126604201100480140060024ac084022009002800c004938108044012005001800925021008802400a0030012e20ea03d01b80d806b02500ab9810c07603701a00ce046013005801c008003dc41cc07603701a00ce0460137202100e806c034019408802400a0030010005b883900e806c0340194088024b882780bc03e010007c02c00e9c02e0140078030010007402800e0060022e2050018008001c00c0045c410c046013005801c008003dc41080440120050018008002c3420483481a00520287c03b705f00fbb61c682e0071da0e2c170038e306c60b001871436105800c22f10d41b0058d886720a601349907703b00dc06c9360ec0366202d304a0052be02481140120055922b482480255a01140840050012b4022810c00a00376a3a083c80e5d08e2e0ea07301a80cdd08e060ea07201a80c9d00e2e0ea03574238183981c806603274038b83980cdd00e060e403264c31182d806d740b4a0a204f008803d7a0b7e0a20115e62de8288045740b4e0a20115bc2d3827803d6f0b2609c00e5a62be82700399d8c9a0c2021674325830808593c184042c9c62505d00eb26188c17403ac485fb05a00d3771b141b405ad8e0da02d6c706b015b631a741a8054d3e0d402a69e33a83200919dc190048,0x10eb1094103d0fe60f8f0f380ee10e8a0e330ddc0d850d2e0cca0c330bcf0b380ad40a7009e6098f092b08c7087b084a081907e807b707860754072306e406bf068e064f061d05de059f056d052104d504a30457042503f303c103750343031102df02ad027b0249021701e501c0018e015c012a00f800d300ae007c005700250000) else (0x5c410c04601b80bc03200e003fa03701b60d806b8354188054b882780fe04f01b808003e019ddc593061028813c09c021008803d920c705c02c01520a6050023811008501477030416e0b005782a411c02efe07803981bc0d0067831815c08e037013ae208402200d4052014006002000b3605b01fc0ec03801b80bc052016b7c5930b88278138050018006401c00c0046222de82880457107301d80dc068033811806e0299702b80e204f01f00dc05e029d806b833c1920c40440123f81e00ef073033815606efd06082f81700b0050010326164c2fc0fe07e83541820bf057828814008c04282000fe076037013c045820bc05c02dc1600af0500103e01e00e907202a014e068bf03f817e08003f81e80ec06e01bec02e016e0a004c822010e018ee06082dc1600af053023805d4e067031814c07203701980c8056028013c09a04802100d804e022009002800c004f807803901b00d706803241880a804401a00910006082f016e0b00500103f01e00e406602f01600ad05201b009a00dd806b830416e09904400629c0ce03f81f40f607703901b80cc064028013c08c0420110048014004bf05302500fe06a833019208003f81f40ec07503881a00c8054028013409004201c00dc05e02d014808802400a004001b2418c0af054825810f4c06e83541980c906281f40d80500268032980dd06601f40d805002681100192c05601b007803001680a4018005a704b819c0ae03f81dc0e206e028013c08c02f0136c035419a0c906302200917e07f02000fe07a03b01c406e02fc9061028812408a044e082d415a0a905302200517c07e02000fa074036015409a03cd506482d414808c0440216f00f804001fc0f206802c00dc0332c06082f416a0ac03600c005a0240067e03c01c80dc06803341880ac04601b0099f80f007683901960ac0365e82ec0d404201d00b8056022009002800c004b404d02100e804401e00900340140068003841b80d006482800f205902ad3019806c02e014009a044016c5021810800b97042006002ff808604201f3f810c08403f538210050027f505a81e40eb320890245640e406a0330190084022a581c80d406603201080454703901a80cc064021008a8a07203501980c804201149c0e406a03301900840229281c80d406603201080454702d00e803c01c009002a8a05a01d00780380120054e40b403a00f007002400a,0x1b3f1adb1a781a1419a1191718b4182a17b9174816bb1689161815b4155e150814b213bd135a13041293123011cd10c010290fd20f480ef20e0c0c8a0c410bb60b450ad40a2f09d90968091f08c9085808020791071306890633059c052004af044b041c03ed03be038f03600331030f02b80261020a01b3015c010500ae00570000)) else (if page < 25 then (0x1b00d7066030411004c01b0062e20fc070835c19c0c9060829011008003f81dc0e807203881980c0055028011806c025011006001c004fa07203501980c805a02100f406a02200f00480157c07e02000fe07d03a01c40d605ce106b832418208801b00600177107f03f01c20d806b834019c0a004001fc0fa07703a01c80e206603001540a004f023010804401200700180097c07e03841b00d7068028010007f03e81dc0e806c030017c0abc20d7064830411004301b0062e20fe07e03841b00d7068033814008003f81f40ee07403901c40cc06403001540a004f023010804401200300129c0ce037014008c00be106b832418208801b00600274e070835c1aa0ce06482c01480a0046022010a06e03001540a004f0237e03841ae0c906082200f803600c70835c19c0c9060822009c03600c4a015006801c00c0052023e106b83501920c1044015006c018b883f81f00c1054024c10c07f03e81e40e206801b00a40337807c02000fa0790340154070019a703f019c0cc03e01c80dc066032014008c02f0110018009ec0f4070835c1920c105802b814c092047822010c08503e01800ac04802000d8069e80da06082e016a0a404f025012408a01a5301f80f007203501980bc05802900d805c02a014009a044a6033014806c03201700a004d02201080680250110048014006a605101980c403601900b805402801340900420060013f41c20d806b83401820be058024811406002053828c0d706703240dc06602f01580a004f024010801c006be03f01c20d806b834014008003f81f40ee07403601800be04db883f81f80e106c035c1aa0d005002000fe07d03a01c40dc06b03000fb841b80d806b834014006002fd181ae0c90330158090047021001af80fc04001f40f4074038817009bd80b605802a814808c01b00b24e0d402a008800c004a703380fe071028011808600ea603f41c20d8068033018206c03581800a004f02680329c0e106c035c1a00ce06082d80fe07c03881800a004601b003a4e0b601b008800c004fc05b02d00f207501b7e02d00f2075009df81fc08003f81f40ec06e03580fa980cc04681b00b80500268112fc0fe07083601ae0d006082fc15e09204502000fe07603a81b80cc06403001500440060027e03500fe07b03901980c80540110018009c20dd06a830417e0af049022bf81e00ef075039819c07f038fb03841b60d806b8340140096030015bf81f00f007003080d006002801200812805401a006002d014809800b2807802b815008003f81c40d003801b80bc0537107301d80dc068033811805e029d706482e0140099044021c031b60cf06582b013808d0450210019ae0c905b829811c088043dec0e406a032015c09e047021008b401600a50500238110085eb068033c18c0b0057829811c04e01746013005801c006402c014bc03e010007f03c81a00ae03800ceb835419e0c906102dc1520a20490228091ae0c905b82bc152087f406c035c1aa0d0064830416e0af054829411008502a012006dfc0f007783981bc0d0067831815c08e037013ae2050018008003200e00600175c18c0a604f822010e006,0x23a5234221f4215120e0207d1f151e491de61c7e1c341bd11aeb1a7b1a0b19b41944188518141755164915bf15001434138212eb122c1160107a10170fa60f350ed20e880e240d720ca60c5c0c130bd70b660b0209db095108ee088b080e0791072d0695062405c1055104fb048a043403b7036002ef0265021c015100ba00560000) else (0x3e01da0c105f82f016e0b0056829014409c049023011407802100b004401e00e00480140060025f01f80f806082e016e0b0052028013a09504602280fe07803a01c40c805502000b005202700f007000c004b883f81f00f007083641920c105802a011008604281fc0f0071034014008003801a00a40334c07c03301820bd05a81e00d805c02801340897104f017807c02f010007c02d7107e02b010007d03601980c805c02a812c08403c01800b4044012006002800c004b883f81f00f006c03241840c105802a011008603f81c40d0060028012008002900cdc41f00d806b03401920c4061029012808804302140fe07803881600aa050024005802a00ca603f01f00f007203301780b005201e00e20550280113f81f40f606a0330190084022009002800c0048c03e016a09504281e00ae03800c805bf01e00e4066030416a0b0056829011806c0167c03d41e00d806803241880a804401a0091f00f006c03401920b505402941100850340122e209c02e016808403c01d008804001e00a004801800a0030012ac0d603f81600ae052023005be01cc0d6067031c18408603c7b03581820b805b82c814c09804902180ae03600cfc03d41e00d806b83541a00c905a82a01100850340122f80fc04001f40e807102e00f005bfa0e106082dc1600ad0205501f00c9052025011808804281f40f007402c0154029680ae04201d008804201e00c805c02400a0027f03e01ee0f207303580fe057a603e01aa0c905a829011008503e81e00ea07102a8143e01d80d006503101180780267281c80d4066021008802400a0030013841be0d706082f416a0920454981da83f01c20de06c03501a00cc06082f413807f03d81800b805802901429c0f807083601ae0c906082e016a0b0053025411008604281fc0f0071030014009004001b5381c20d806b834019c0c105c02dc16a0b0053028012a08f04502180fe071030014009e04602000d801d0106b830417a0b805b82d414c09501b5f01f80c105e82d410007d03a01c40b804df4070836c1b00d5068031014006002a6d03041740b805b82c814c09c049023c114036a603e01e80f207083601ac0c9061029011008503e81e00ea07103201500a004801a7c02dc14e078014809ee20fe07c03c01920c206082c015008804301fc0f207103401800a004802000a7f81be0da06c03581a00c9058028012a08804281780914c07083741aa0cc03e81c40a004d0220032f00fc07c03601ac0b8050022010a08003f81e40d005501a0062f00fc07c035813008003f81e40d005500c5e01f008003f81f40f206802b8156f80fc073035819c0c706103041700b7058028013c08f045021810007f03a01c80e206603201580800350110012f80fc05e82000fa07a03a01b006b7807e03e01ac08003f81e40ea06802a80e3f01b00a004402140f805401b00635819c0c704c011c031b00d4060828011008502a00d0031b00c105a82801320880428062500a803400e006e030014801ee20e603f81e40dc0680338118052007d806b83041700a004c822010a03601a0062e20fe07e03041700b705a82c014008003f81f40f407603a01b80b8040ddc593061028813805a021008803db00d7060822006c02300c6c035c1820b80580298140095044021408003601a00b8031c20d806b834014007d030017c0ba055de05f028013e0960476a832414808c0440214068018,0x2692255f240422dd224521e120d41fc71ea01dee1d581cda1c431bb91b221a5619f2198f18eb183a17c9177316c1162b15c8151614b3143613d312de11b710690feb0f600ee30e4c0d3f0cf60bf60b450aba09ee096308f2078a0719068e061e05d505650502049e0420039602b0023d01e7012900ac00630000))))))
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
noncomputable def rootMask (i : Nat) : Nat := if i<9552 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x100200000000002908120141004140001000000000000040000100450040450
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9553 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9553 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9553 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9553 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9553 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9553 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9553 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9553 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9553 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9553 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9553 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9553 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9553 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9553 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9553 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9553 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9553 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9553 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9553 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9553 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9553 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9553 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9553 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9553 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9553 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 60, refAt (1600+i.val)<9553 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1660) : refAt i<9553 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9553, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1660) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9553, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1660
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ef04828274405b60cad036b81a5410d6009f035b81484192a073d0060803dc0212075101a582f2c10e6087b043c80c34117a049d024b81e4c1276056b066b824ac097a04bb02b0815940b26059503d3809bc03e60cc5010a8064405a100c1835b8148411de090504e881a540dae086b011f808ec0182041703a8805e4137601ab02c9815840abe08e7029e814ac11aa042b022d8110c0e4e0a83002b81fac152101ab83af81a4c0daa066503db808ec103e0751064982b0c0e7a0905011e809140f4e02f500d581e4c150e07db044d81c3c16270033055fc047c153f0217005242a1e0ea20695045e8238c133e0a4b03cd80096004a034084cfc1e9c04de07b7012280b6c14ae02fd03be811b408de021500f58267c19cd0a4b843e806b6092e093105e8406ae0f4e073d03db81d7c120a046905358127419be093b02b58211412620a57052d81df40fb6089b010a829dc0e1e017b00198047c028e01ab00d682a7a02f30693034a8199411de090504e8808ec103e06b700608105c0ea20c93059c82cf40e7a0521036b821ac0f6e0873043d80c34060a030f045e81274092e07e7049d805e40b26056102af823ac097a052b01818335c0a130a7f0627405e6120a06b7029081274092e093b02b58245c108a07e703c981d7c0d2606d50332808ec103e0c93056182ddc048e07a7017a809bc02f203a5066b822bc183e072681d2c2f940906078900efc08a40771017983d380bd4120a06b7029081274092e093b03c982b5c15f6075f036b81b54048e0249016d81e6c03be0be5024181e240452018700c18152c03fe020702b28322c03e607b3063c806bc0f6a014900bc82cd418960be88060c1adc0a4208ef0482827440d2a06d7043580d2c13a60873043d821e4061a03050187822f4093a04970471824ec0ad6092b00608164c0abe0a1d01b3c14ac11a900c1839e81e9c05ea00c100c8c047c024e03af0387403060f26073d03d3809bc11de08bd0471827440d2a06d7043581edc103e0241016d8036401b6003303878299411aa080b00608142419ae04bd02b2807cc0a5202d10088c08540ef900c183c9809bc0d6e075f034981b540cca023b0124823bc0f360bcb027e813fc0ea2056506498030403e60b7705438064403be01b2804fc32b40ebe0b150611823bc120a09d1034a81b5c10d60693056b81b540cca081f0125808f4048a0239016d81f2c19d6052302908145c0a3a079b03c980e9402220105007e81cf40ea209c703d380bd4157e009f03938111c08ba04590217810d40ab6070f010b80d8c014a007b01b4800dc14ae077d00f5805ec05a602d100be80acc04e2019900d480f8c078e0b3701b38007c005a0cd904068203c02b60a4281b3c1e9c05b60435021781c3c042e02f5016980ad40572023d0053833e408620727034a81b5c10d607b703af81a4c0daa0665059c82dbc16ea0ced059e8026c108e0227014980e8416ca0b3100a981ed40f12016f03d98128c19160807051d40d8e0e1e07b703ed81f640efa0463052a80286097204b501b382ea2013f0111008281cf4138e07a7017a803f40ea2051d03c98145c0f360521029181f2c103e0905011f808ec05b608ef01158027c179e045d02ad81104088e044b022480284011200b9005980da40fce0a5701ef822f40efa0271044d8085403d6070f004ec027405a100a1811581e9c05ea0105039e804440f2607cb03db81a540ebe0693036b81b540cca081f04e8808fc05b6005b002c82ce4167a0caf043a80d8c117a070f03f38085c016a008d058981ec415ce0b25052582d6c01420cb3867c802b21497080f01a98292a195f07a7017a81cf40f2607b703af81a4c0daa0665052b80f7c07d2077d0138825340b0a021500f580b64108a0c7906724027e0f4e02f5008281cf40f9607b703af81a4c0daa0665040f808ec048a02db0217810c4086a070f010b833e4015a008901b48295c0efa01eb03ec805ec05a602d1015c806a4013e07ed03ee81f8419b500ad811e801ec00b200a5051f833f40fd207d5005680234148e0807000d8080c16bd0abf8088804140e7a09c703d380bd401fa075103e581edc0ebe0693036a81994103e08ef04e8808ec048e02390178821cc10f60879018c80c44117a07e7065981c9c115e044703c481174045202010217810d40306018503878055402a6021705b6832bc01120037068482d6c005a07d5000d829c4157d0d09816d81fcc101a080f06768290c1a0f01bb016b432be0ea206d50657801ca196707e70088804140e7a09c7007e81d440f96081f011f808ec11de022b065980224013e0d05822e8340e088e0d018225802ca013f022b03d380bd40f96075f034981b540cca081f011c80b6c085e04350387800dc042e0cf9004f8007c16b2002d00ad82034101e0cff8521802f605ae01bb01694027e047a023f011c833f416b6002d004f81f54003600bd00978291a19fb07f304068203c014e0cfb80468291a19f301e7067ac0adc05a50cb383f380444020a073d04e381e9c01fa075103e581a540ebe0693036b81b540cca081f011f808e411de007b06578016416720b3d065982f3c08ba055b02208111c08960449050780c0c016a080b004b82c4c0f620ae705928292c16b6002d000d82e940efa0cf3824f812e2012f008d004b83336076a070e8659c1d440d2a075f034981b540cca023d011c8109c085e043501e781c3c19660217040580294147e07f303ea80234005a0853800d8291a074b051d03c98145c0f360521029181f2c0f6e069503af81a4c0dae06d503328207c11de090504e8808ec048e0249011c80b6c010e0085067982a9c0076003d000581c3c181e0029044d800840036001f03f68203c117a075105b6832bc199e07a7017a809bc199a0cf5020980c84119208d901d780ed40432094301d281c9c00e608af01138214c0f1203b981008060a074b005b01dc8290c074a02d9004b833de03ce0a46867ac1c3c0f26069503af81a4c0dae06d50332833d40642042f022e833dc075d) (ReplayFast.packedGroup 3 0x60c125c0726038d0477821cc117a07e7024e8043c05ee02b1060682184103e09d1012381ce417ca0483039a808a40306054b00ff8081c0ac205650293814d40a5e0733010a8030408ba0c2900c8c23a4060500c18399819e40e5e065103608043c05620c0d039c81f9c0f9607b7011c80b6c08a200c1014180ab404b200c9016980ae4021207f305d2805e6003a002e8084c091402f60b5b00a3803de101e0b828064c04ac087206fc8060c19e40e5e0651036081f9c10c207b70431808fc056202db039682b1c11ee08d504558238c0e2a040502c58161c055a03cb0126818b405a602b90171803240166005905b84027e1846))
def a0 : List (Nat × Nat) := [(18,0x6b02d813c09704902180ae037), (75,0xf805e02c014808c03c00ec05e02b), (78,0x2f80fc04001f40e806c02e00b4056025), (79,0x5c41fc0f807803241840c105802a011008603f81c40d00600280120080029), (80,0xfc07803701a00cd06202d41580a504602140d804c), (86,0x5c415807f03601680ae04201e00e406002f01680a404e02200c8048014004), (94,0xbe03f010007d03d01b00aa03c), (96,0x17107e03e01c20d806a83401920c406082d01600a904e026012a08804302140fe07d03c81c40d006002a014009004001a00a4032014), (100,0x1820bd05a01f407a034), (123,0xa2816807402100f006402400a), (132,0x2e20cc06201b00c805c02d01500a004d024010807403000f006402400e0060028010004), (136,0x1f00cc03e81e00e206d), (188,0x11804c00e006e02000c8050010007), (200,0x33817e0ae047822810c00e), (214,0x7c03c01b00d706803241880a805282200d0048), (239,0x14e06701fc0e2057028013c08c00e), (433,0x1f80f807803701a00c905a82b012808804281e00d800d), (435,0x7e83841ba0ba04f027012408a), (466,0x5381f00d806b832418e0c404401fc0f007102b814009000e), (476,0x14e06701fc0dc057028013c08c00e), (644,0x1fa0e106d03601ae0d006082c015e09c04902280c0040), (1065,0x2d015c08403a0110070032017009002800c004), (1231,0x17107e03e01e00c9058029012808c044021410007803881540a0035), (1317,0x7c03c01b00d706803241500a504402140d0048), (1359,0x12c05601f40e203c01800b404800c), (1375,0x12c05601f40e203501800b404800c), (1417,0x12c05601f40e203501800b405200c), (1623,0x17c07e03e01a80c905e02e014809404402140fe0780388198068006), (1625,0x5f02e20fc05602000fe07d036015c0aa04201e00e406002f01680a404e02200c8048014004), (1638,0x7c02f01600aa05202300f002c), (1657,0x6e036c1a00cf066831011804c), (1658,0x17c07e02000fe07d03601700b603c), (1659,0x3e81740aa04201d008803c01c009002800c004), (1660,0x17c07e02000fe07d036016c0aa03c), (1661,0x2d010805e02d015808803c01c009002800c004), (1662,0x9602b00d805a02100f006002f0168088042019009002800c004), (1663,0xbe03f010007f03e81b00cc06402a810807802200f007002400a), (1664,0x25c0c105f82dc15c06e01800bc04c00e), (1665,0x12e06082fc16e06e01800bc04c00e), (1666,0x12e06082f01700b705802800dc04001800bc04c00e), (1667,0x17c07e02000fa07a03601740aa03c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98984778283c08ba0cc1051d818de100e0631819c80d52032b0469020c8043c05ee02b1060682184103e023d062e8065404ba063701568262407a302830477824141a2a02f7012380b6c08f20cad022e8283c14fe0c5880cac23bc120a0469068a80d6408320861043180bdc048a02b1061e81c2c042e03d1014180ab404b2025f00ca80f8c07be04ed047b8255409a2063101e440f4611de0d15043081d3407a20d178507811721a2b052702b2820de121e098c81e8c1d340e16021703bc80bdc103e023d012280ac405b608ef021a80294006e0195015680b441a1e0285053b8157c07a204510205406560ef2075b0346821840f6e024d012f80f8c09da0cb5053b80f1c09a2017b00be820dc0326019500a3430f605ee09050158823bc0a5a04790241830f4050602ad012f80f7c09da0cc10689c28ec09fa05610686c201c08a20354861ec23bc0a5a02f7012380ac405b60cad022e80f7c14fe0a0f05ca81c5c0e920747061e80ab2195b08ef0296810d419820a3b02b081594100e045101aa80ce409fa0747027682e541a1d0967808780bdc1846090501588259c082a03930535832b41a130c5d039b825ac0e950967817b80ac41846096706568308c12ce090506888043c05ee02b106068218411de09d1012280bc405b60c5d03c781cdc0eee025d010a80ab4050602790142809fc1896074b068681174088e044b0390808ac05d20d1305078201411320d0b01a9811b410fa046f0687807e402f6011f06844344e0eee0215036781d640d12065f03c781edc120a0247016d815040aca0d0f04848047c0a260709023c8120c11360357052781e0c108a0bc88686c08540d9e075904308218c103e023d011f80b6c11de0127068780b4405ae05650419807dc05ba02e102a082c2c160e0af1058b82bb415d607af05918343414920aab03844343611de056502a381e0c0a92074b03448197c167e0b1b068682c7c00f2036d03f1802cc0e410967848283444021e02f70158830340f960861040f823bc13a2023d011d811a41a1607db044c8226c1a26079d039f81dfc0e22052d00198086c014a0121022e8283c14fe075304b381ca21a27010f017b80ac4181a0c5d058943446113a046306854343e042a01f901684343611de055f02b2811440a820b1502054342e0f6e049701c880bf21627081f0482808f414d60391052d81f6c11360367039c826261626070a81b3c241414d60391052d8226c113207db052b80e340ace0469024e821840f6e02f7047782744047e0247015880b6c17ca048301b3811740a5a0a0f053f8262404ba02ad0141831660e920747038b830f6045202150564c312c15250989839a81cb40e2a013505f3414b60a4e098881b3c0bdc103e023d015880d9c04ba0127015682b24087e02830228823dc158e0747037f8085413210367817b8207c047a0245015881b040e5e0735037e81ccc01920229010b802941592043f003e800dc08a208f701b380a0c055a0b6501268097c14ee017b00be8051c02d20b8a81b3c2b1c0e5900c184308027c184608ef04828274410e6087b045e8125c072600c102c9826dc17c2055f050e8236411d203668060c027c18460905043d8125c0726038d0477821cc117a010f017b80ac4181a0861011c8030406160319018b814b40f3a079500ed82ebc055202a7052c8303c0ea60285013380cfc156e0c588296c308c013e00c1018880c5c06320905043d8125c0726038d02b4823bc10e608bd03f38127410f2010f017b80ac4181a07cb04308207c13a202470178831740f1e065f034481d64160a0be5024182cfc15e60783058c808a40306054b00ff8081c0ac20565061e8117411d208110181814a40a5a0447022681ddc0e960215014180bb4055a025d015c81ddc0d9e075903448197c0f6e0863016d8096404be03e7047d80b1c02120ceb0684c2f340e110c3d818b81a2410c2065f059f81b3c06220319043981f2c10c6081f011f80b6c084e042f021a81c24042e0c3d066d829d411aa052d0675c0b4c05720b11057581ebc16460b1f058d83396101e07d505ae4336e11560720861ec32e40e9500c18482821ec092e039301c68043c10c202f7047782744056200c101a380c34060a0c3d0656c1cfc0f2a01db052c430f6181a08ef062e81e3c0e6e025d015680a0c050a074b0612810b6141e04048060c241410f6049701c980e3411de0873045e81f9c093a010f017b80ac4181a086104e88091c0182079d039f82f940906000d03c5808a4030e018302a5815840aca08db01908149c09b6052f03bf805a41022045d021680ab40506028503a98143c08160ba9847182c5611ee08d48408c1f9c11d20a7f0181410b60e7e07e704308207c047a023f011d8114410220a87053a8235408520711001981f640436042d005242a1e0e5208ab802b82a421023073f01288098c0d2e0761033381b640f96010f043081edc10c60c350563823dc11aa08ab047181ca4080a058701e58033c011607fb802c818b600b609708060c241410f6049701c980e340ace08ef0439822f40fce010f017b80ac4181a086104e8831740182025d000680ab40506062d03c780c840e960be504638236417ba03028316c003410f608730189818b2018302b1017b8043c18ba00c1039b418b6120a08ef045e81f9c093a010f017b80ac4181a086104e880974055a0283013c80a1404fe01ab03a6818b408ba08e902238283c06060527032dc12f40ac9062d83a68097410c207b7017b8090405b608ef00938297c007600330385810a40b2a056102b2811440a4e04050471823520b2b06d1025e823ac194101ab8482823bc117a07e7024e8218413a20be50241806ac08ba08e90181829fc1852098880d5c091c187a027f0142809e40506025d03db80bdc048202db04778049c14be00db0408800ec0ff601ab010c8085414d20775032d808a41792098500c1406ae048e02db047780b4405ae0535016f80b740abe056500c18114409fe040503a440306063603130482821ec0181) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x47f0241815a40f0605650114807e402f6017d00b4834941a1e0435008f834821a4b025901268051c17160c9105614348e0f1e0359020c824141a220861047782744048a02b1045e8342c0fce046d02378347408ba08e905078111c1a42030302a08097408f20565015682424050a05128690c0f7c07d20b95068fc0f1c0b090d1d83bb823bc085e0cc1038481594178307d905e04065606b20419048283444021e02f701588303410c207b7047782744048a0469053582ec4093a038d03ed822c41132089b00ca81b640f3a066703b081a5c0efe07110296811e40906021b03c5826240ea6028305d780ab40b020d1900ed813ac1586053500bd8346e10960146868cc1f2c00be001d062cc1f7c16b1) (ReplayFast.packedGroup 0 0x691c2744048a02db069181f6c1162089b043b826240e12049d024b82f940a82))))
def a1 : List (Nat × Nat) := [(96,0x5c41fc0f807803601920c206082c012a08804302140fe07903881a00c00500240100052019), (202,0x2e20fc07c03841b00d506483081820b505802a412808804302140fe07903881a00c00500240100052019), (213,0x5c41f80e106c035c1aa0c906203041700b4058029813808c044021810a07f03e81e40ee071030014009004001c00d4052014), (435,0xb883f01f00e106c035c1aa0c906082e01680b0054825011008503f81f40f207103401800a80500240100070029), (488,0x2e20fc07083601ae0d5066032418e0c406082e016a0b004e025012408e04501fc0fa07903b81d00e206002a014008c040), (534,0x3d81b40c105c02dc14c09c04b0248114036), (662,0x70836c1b00d706a8340140060), (714,0x2f80fc073037c1ac0c706103041700b7058028011e08a04302000fe07403901c40cc06402b010006a004), (790,0x3901a80c804201780a404e022009002800c004), (792,0x6f035c17c0b7050027c11c01e), (795,0x3781ae0be05b828013e08e), (813,0xe106e03601a00cf063828011e060), (1021,0x1c80d406402100bc0520270110048014004), (1032,0xda067030417e09c049023c114086), (1051,0x6f83701b60d806a831016a054), (1109,0x9702b80fe07101b80bc05200e), (1203,0x17107f03f01f00f006c03241840c105a02c015209404402140fe07903881a00c00500240100052019), (1220,0xe106d035c1820b805b82d416009c0490238114040), (1347,0x12e07e02b80fe07c03880dc05200e), (1380,0x2f814e07e03841b00d7068033814008003f81f40ee07403701b00c0050027813408c02f), (1417,0xb883f01f00e106c03541920c105c02d01600a904a022010a07f03e81e40e206803001580a80500240100070029), (1418,0x36817a0b304f027012408a), (1492,0x6d02f416609c04b824811e08a), (1504,0x14c06e83300fa06c028013408802d), (1566,0xb883f01f00e106c035c1aa0cc064831c1880c105c02d41600a404e025012408e04501fc0fa07903881a00c00540280100070034), (1580,0xb8821809e0460130058010007), (1622,0xbe03f01c20d806b83541a00cc06383101820bd05a825012408e04502000fa07903881800a8036), (1645,0x12e06a02b80fe07102a00dc05200e), (1650,0x2700b805001e00c005a01d00c805001c008), (1653,0x1930afa17c07e02e814409e04e02000fe07d03601700a003c01800b404401e00c805001c008), (1668,0xbc03e01a80b605a02000fe07d03c81a0070019), (1669,0x3601a00c906202a412808c0440214090029), (1670,0x8083781820bd050027c12c08e), (1671,0x17c07e037410007d03a01c409a03c), (1672,0x1b00d006683241520940440214090029), (1673,0x7083781b40d806b834c1a00c706082f416a0a00490238114060), (1674,0x1c20db06c03541a00c405a82800c0054), (1675,0x3681820bc05c02dc1600a004e0248114040), (1676,0xb8821809e04601b80a4032007), (1677,0xa203100ea0540240114084004), (1678,0x2980e106c035c1a80d0066030417a0b504902280fa06c03001500a0044), (1679,0xfc07c03d41c80d405b82d4166074), (1680,0x7e03e01c80d405e02e016e0b505202500f2034), (1681,0x17107e03e01c20d806b83501a00cc06483041700b705a82c01520a40500270128092044021810a08003f81f40f207103601a00c005602a014009a04802101000700290110048014004), (1682,0xb8839818807f03e81e40ea06e03501a00a804802301140840290110048014004)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8cd814081eee03a602ae8343c26bc020e025d04b680ab4135a02810342c288c1415032585cd80bdc0562010f019281054083209ad04b5827aa064b02b1017b82e6c021e0c5d04f88303411de090504e8808f4187a0325034280ab4050a028304778282c0a5a0b9b040f82744047a023f016d826b40d0e086b035f823cc11ea0a330466831640fb6099b044f81b1e023e0990835fc21ac11e608f5048d8249c12ba0431062c41a1613e2081f012e8097c156209d9010b819bc10d608c50461813b407c603e5022f80154086a0a8f0342419be11e208f501f140c9611de0905008780bdc05620c0d05058317413e2052d03e582744173e023b012280bc4117e03150192821ac11e608f503dd82484124a066f0363825bc18b2028304b680ab4144a02590217833040d7e056102b28114409c6052f024e82f9413de04830501815ec1a320bc704d143166135a0a0f0563430f611de010f017b80ac4181a0a0b05cd8317413e2052d0120808fc13d6025d015680a0c050a09ad00d58257c10d6068784628230411860ab7028781024080e067702a38112c00f20a8903434257e11de08f3047a8246c124e0ac702038160c088208e504af82f760aca0993827c813ba119b09ad050582e6c11de09d1045e81f9c1326086b046282304119a0ab702878151c0605099383f3823bc11e608f505198264c158e0407016882394088e05350181826860a8e056480d5c26b413d608bf0006821ac11e608f505638283c11ae09a104c98030600660a5e8041c0bdc013e0c2304778241413a2023f0158821840182008302c9815840abe053d0295806ac06ce0415020f81a9c05060421020c81a940c7f0265015640d9e17c20a1d0542406ae120a08ef02c98157c0a56056104de8218413a20967035880814083e034d01a58141c19550083861182414013e01bd00608218405ee08ef04e8808f4048e02b1016d806ac08320359064a81ae4010601070040803fc0d4e0367012d832940c7e0d1103568085403d602d1021a811741a420449022082ec40a5a0643844c823520c7f08ef064a81a9c0832090504e8821cc10f608bd024e8125c17ca07e7024180e34197606ae81b3c23bc192a0359020c82184103e090504e881ac408d2031705d8834541a2207db044c8226c0d5a0a0f03508085402e70bad022e4020e01820c230477806ac192a06b9004f80d640832090500de80bdc056202db004180d9c04b60ca5015680a0c04f2027f0353805cc1a2206ad010a807ac05a2043506908047c0d42089b0527406f60ad2046d024b405ce11de0c95035381ae40cda06a9034e80d64083207b7040f82414047602470439821ec117a049d024b82f940fce048301c681abc18fa0c75011481f1c0306008b02a5801640ac206a3065c82f72010708ef064a81ae40cda0647035481a7406b20419043081edc05ee081f048282744047a0245015880b6c0d620469018b82ec4093a0d15068881f6c11620899044d81ab40d42021504be81acc050202a901568097404b2025f01f180f7c09da0a77021a8255402f6017d01698029409a20147015b80ad400fa0083031f8190c037a017305618316402dd097d817b80ac4187a0483012e80f44055901ab806080bdc013e02b10611823bc035604210083803fc0d4a0c8f01a58329c0b2b030d039b406ae018202f7004f80ac4184601ab02ca81cfc14b2026500e980ab40f3a02830633416561846009f0060806ac0f6e02f704778241413a202b1016d8096c054e02ad00e980a0c04f2027f0643832940da2073903a68107c069a097d0194821cc10f60879018280c3c117a049d024b8159c0ad20595010c8084c042a0ca103bc818f6097604b682cac1f9c0e72086103db80b6c11de0d2b02ca8049c08ba0447050780c0c0a52065a82cac1ce4048202db047780b4401b201f3001d816540ac9063b8477818f403d6048f0168812f40c760565022e834be0a520a0e8695c1de403d602d1008f8049c149e070a8643c0a0c04b602f7048280b6c11de0c870688831fc042a01eb0168834ac1a5b041f01a5434ae1a2206a5008f8049c0d42089b01ab8293c08da0d0a8643c0a0c18ee0c7106358322404fe0279012d81edc05ee081f04828090404760247016d823bc10e6087b043c822f4093a049705f281f9c0906038d01c98319418ea0c7d011481f1c01160183002c8152c03fe0207016f8321c0aca001500f98297c18f20d29816c8084c18f503678482823bc08d20a6b024e80e4407260641058980bdc056208ef012d80a9c055a019f00d180a0c1a4e036701a5832921a4f046901238091411de0be50632808a418d207db044e827e418fd01ab817b80ac411de01ab03ca8325c04ba02ad014080a0c18c2078e80d5c241411de0a6b01c9806ac16270a4d035c406ae120a0a6b01c980e4405ee02b10477806ac06ce0b1301a580a0412d206a481b3c21cc061a0c81035980974050202ac80d5c241414d6039301c680e4408d202f7015880d9c10e60313018d83204035609688060c218405ee009f0611823bc120a09d1011f80ac4021e0c0d00608259c03b60baf052c82f9c18ab041904e342f9e11de059302af814f40ac20907039681ce4141e0c4e84b3c23bc0b26055f029e81584120e09bd03c78313c0a9205470507829fc11aa078303a581c84032b044505f34030618460905004f803041a22010f017b80ac4181a0861047782744048a023904b38106406b20195062a81e740f2a077f00ed82ebc055202a7052c81d4c050a0267055880f7c0e22043106608086c0fb2056500f7814fc02f60c2500d48348e067e033306074315606b20419048283444021e02f701588303410c207b7047782744048a0c5d03c78197c0d120759036781ddc042a0c55069181d2c050602ad012e8096404be03df068e811bc028e049d05f282b0c09060d1903c1431561a22077701ac820141132043101a98342c03f2046d0237831521a470905068881ddc042a06cf03ac81a240cbe078f01ac8106410c207b7017b823bc1a45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x54b00ff8081c11aa0565019c829d40a6a04db02978143c0e4e077d02c380854079600cf00618022c0212005905d24020e013e02b1061180bdc0106052302908145c0a3a0921049281acc0d620281052c80aa40d4a042104e342496021e0c0d05d780a9c0f1e074d013281054138e07388490c23c412370ca50358423c6021e0c0d015381a1e0f3a0325812d81e3a010702f7004f8308c11de090504e880ac40106032502c9826f40ac2055f04f8814f40a56068704d78107c0d87034d046080d9a0d0f01db05d782964135a09eb020a8271a064b02f704778241413a202b1016d82e6c064a09af020f80d341182086b048d8249c14660687036182574134a0a2f04f88096c05a201f302b2833041416) (ReplayFast.packedGroup 0 0x1870313045e8283c0fce045d05638060c11ee))))
def a2 : List (Nat × Nat) := [(65,0x5c41fc0f807803241840c1058022010c07f03c81c40d00600280120080029), (96,0x13405a01f40f203c01a80b4052014), (97,0x2e214e09403e01c20da06c035c1aa0d006703101820b805b82d01600a6051028012a092046022811008503f81f40f007503881b80d006403001580a8050027812008c04202000e006c03501800a40440190090028010004), (185,0x2580c105f02e016a0b005602800d804001800b404800c), (202,0x25c0c105f82ec15c07102780dc05e029), (213,0x13406d035c1840c105c02d0160095045021810807d03c80d8052019), (222,0x7283601a00c9054822010a048), (402,0x1ac0d403e81e40ea056), (435,0x8003f41be0da06082e01600a004e0248114040), (714,0x16809904a82140a8034), (797,0x17c07e03981c20d806b034019a0c706103041700b705802a4138092047822810c08003e81d00d806002a8134080029), (798,0xec068033c19a0c7062023c11804c), (799,0x17807c02000f20760340154070035), (801,0x36817409e0490234114085), (823,0x1e80b805a828c128034), (834,0xc905b82a414009904302100ac018), (835,0x1f80d606a01e40ea056), (863,0x1f80f806d035c1840c105c02d412408a043021006c034), (865,0x4001fa0df06d03601820b805802801380990450220080018), (867,0x12c05601f40d803501800b405200c), (989,0x17807c02000f207603a01a00ae055), (1126,0x17807c02000fe07903a01a00ae055), (1144,0xbc03f01f00d606a02000fe0790340160052019), (1165,0x5e01f80f806b035013008003f81e40d0018), (1168,0xbc03f01f00d606a026010007f03c81a00b0029), (1199,0x1f80f807b03841b00d706a83401820b805b82d014609403a01800a8036), (1203,0x4b81fa0e106c03401820b004902280e206002b0150080029), (1214,0x5c41f80f807083601ae0d5066032418e0c406082e016a0b0052027012809204702280fe07d03c81c40d006002a0140080038), (1225,0xf406f83701b00d706a825c128054), (1232,0x7083701b00d7068033c140060), (1417,0xfc06c03541700a004402140f8018), (1518,0x7a03841b80d806b83541a00a004b82500c0054), (1523,0x1fa0e106c03401820b4058024811406002b010006c034), (1578,0x3f41c20c105a82c0152040), (1681,0x8c035c16e09702c00e0032014), (1683,0x5c41c20d806b83541920c1058029011008503f81f40e206002e01540a0048023011006c018), (1684,0x5f01f808003e81e80e807203881a80cc05c02d010807a035011007802400a), (1685,0xbe03f01e00e406b03301600a404602000fa07403601580aa035), (1686,0x6c03041520a004c8250110018), (1687,0xe106e83341820bf05b827012408a)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48303a881e240452057100c1818cc040e07b305fc82cf4167207c7002f82d62015f0c2304828027c010606d704ea806f40f4e02f5034a8092c048a023904778030c04ee041901ac80d1c09ce049d024b802bc0ace079b066b8075408fa01e3007e80084052e0ce300e4834441a16054f03be81f6c1132056500f5833a40a7e0c0f046880d440c32034080f1c2414048a06d704ea806f404ee0359027381274092e0567066b811f40f36038d03d380bd4068e041903db81d7c0d2606d50332808f405b60751052c834441a1601e303be81f6c113601eb010a805ec02fa070f009e812dc15b301d5020c80bd4103e024b011e809c4033203df066c810d4003e00a50676801f4044e0aaf814982d9214b30751066b81e6c0dae09d501ac8106415ae0afb034a81d7c0d2606d503328207c11de09d1011f8091404720873018580c44117a07e70457822b4097a072704b0815840aca022b01d28202c0a52077d041e8117419ce0139009e802cc00fe0059002d8338c16720b2f000d828ce167a09a383d98322a107b03cf022881032015f0c23048280914010606d704ea8027c037a00c3013b80d6409ce049d03d380bd4068e041903e582b640d2a075f034982b5c0daa0665047782744047a024705f2802bc08fe048303c48346404520b39059e815c40c6607b3031c834440efa01eb010a8078c0f4e02f503af81a4c0dae06d5033280b6c107a0caf041fc10d405a10639843980c44117a07e7031c8060a107b0229017a81edc05e202db0135809c404a601bb04b880834056a02d3021a8117407be0135018880ba40c7301ff01038322a0c670afb03da82cbc165a083d041f82cdc0c370923059a415c6052a0be88273c1e9c08c6046f03be8339c03d602150678402be0ea207a7017a80d1c0dae09d501ac81064120a01bd034a8207c11de09d1011e8091c048a02db024e8125c17ca047f01c681e24197a022906888342c03c6077d03ed822c41132089b00f5808541312070f00bd815040aca09090057812de05a2043500d0c0f7c1a3e03e88057c15c416860ae10477815840832023d016d809c40342019900d480f7c07c60b4905aa82d04086a045101e382b7c15b602d300528029c12520add003e8020416960b4705a782d34197e0b5105a282d4c0aee0947005780f0a068f06d704ea80d64083207a7034a823bc120a09d1012280b6c08d20a6b031c80c5c17620cc7024e8159c1a22089903be807ac042a02d1021a8117407be03e902be8139c0c6608fb02b280f24141e054102a18335a04ef0905036b82754037a07a7017a81a5411de09d1011e808fc05b6073d0005809bc04ee061f024e8125c03c6039101c680e4c10e608bd03f3812dc0ace0cd70457822b4097a072702b28236c06420347030d814a4115603a4830dc1e9c0efa021506878186c0c83011f052781c3a074b069501d282352096f09050477808f40f4e073d00f1821cc117a07e7024e809bc001602f503db81a540ebe0693036a81994048e02db05f2812dc0906078903a8808a41a32018700c182dd40a9601ff01038159411b601f30190831e40c3a017106878046c02460a46830fc21f410f6087704cf412de082a07a7039e809bc001602f5034a823bc120a09d1011e8091c05b6049d00f182f940906087303c4822f4045207e700c38060c0a960565046d807cc0642061d025b823440a52030303be8111c1a1e061b022e412de1022053f022e8187c096e01270274c086405a10277836b82754120a023d0123811a414d6049d00f18159c072206410439813a4117a0565025e81e2419ae022906344030e0f4e02f5036b827540d2a08ef048282744048607930234829ac093a056701c880e4c01860d1505d8822641346079b066b809dc08ba0a0f053f81d440e4e00fd0517c0084124b029705f7409de0f4e090503c980c5c1a22077d010a829ac07220bb1044d81c3c0fb6023d02348078c11de0d15034a8207c048a02db021a828ec014a054d001b815940a6a0d0f02c08249404ee0aae84d1c1e9c120a0793018b834440efa0215053580e441762089b038782264116207db0477811a41a2a0393024e80bd40f6e069503af81a4c0daa066504e88091405b60be50241826240f120751068c82b0c124a096d02b2814d41a1e017d008e804a402ce0a4704cdc201c12df080d05fd425b611de04f50660826340aaa045684b5c159409b304d90287425760536058c8492c1e4c062e046903db81d7c0b020d1b04924030e0dae09d5048281e4c14d6039301c68159c08d2049d03d381a5411de09d1011e808fc0e7a01e3043980c34062608bd03f38030c0f360cd70457822b4097a072702b28149c11aa0961045580e960d2a0751050781174025b08f702064030e047a090503d381e4c08d2073d00f180414093a07cb017a823bc17ca0483006181e240452012d068c8008a03c7081f06888342c0efa07db044d808540d8e070e8011c1e4c08d20be503c4808a4120a049d024180bd40f6e075f034981b540cca02470011404b6120a079302348127409060be50477814b40e7a0a6b01c980e34037a069504e881d44025a0d0b0216822640b060a0f04a682b1a025b07890477814b40f4e069504e88091c05b608730189822f4141e07e7022e8060c024e054b02b2814bc1a1e077c8061c1e4c08d20be503c4808a4120a049d024181cf4020a07cb017a81edc0ebe0693036a81994048e02450477809b404e600c3068c82b0c028e09250011c21cc061a031b045e81f9c0306054b00ff8159409b603a505bb808e405e201e300148303c101a080f00118291c025a02b902878249e053602ec8492c1e4c08d2090506888342c09d6077d03ed832a20187073d0139824140f260469024e8120c17ca08ef0296829ac0726038d034a82744048e07510216821cc018608bd03f380e92085b0469024e8342c09da0899027d813f4085900c383a881cf404da07890114823bc0f26052d008281f2c0f6e069503af81a4c0dae06d503328207c13a2023b0123821cc0185) (ReplayFast.packedGroup 2 0x9d301a580c140e7a0873043d821e4061a08bd024e8125c0f2607e704718159c0186079b00f1800940ea101e383d3823bc19ae04bd02b2807cc0976026f034a8078c0efa0cc5029480864141e0aad01684078e11de0cd7025e815940f4e026f034a808541a1e063b009381902018706b7034a81d7c0d2606d7056b81b540cca0247019a825d417ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2d5001980864042a01f3038781df4113604b480c5c079c0187018b00d9402be010607a7017a81b5c13aa0695004f8308c11de090504e880b6c037a00af035b8107c192a) (ReplayFast.packedGroup 0 0xf1c002c0c3e026f00148303c101a080f000f8062c148e011b015c8036405ae))))
def a3 : List (Nat × Nat) := [(17,0x17107f03e01c20d806b83241600a004a822010a07f03e81e00e206002a014009003801b8064010006), (87,0xb883f81f80f807803601920c206082c011008603f81c40d00600280120080029), (97,0x15406a01d00b805b02c015c0aa014), (150,0x5f02f41760b805b829812c036), (197,0x15406a01f40e805b02c015c0aa014), (208,0x7e03e01c80d405e02e016e0b505202500e8034), (241,0x5f02e215409a04601f80f807803501a00c905a02c013008804282000fe07d03c01c40b005702a814008403801a80a40440190090028010004), (466,0x1f00da06082e01600a6050027813809604501e0080036), (534,0xf406d03601ae0d506803241820b805b82a414c094049022811008502a012006c029), (620,0xf607a83781ba0d806b835412c056), (627,0xa603f01f00f0072032418a0c105a82c014808503c01c40aa050), (628,0x17c07e03b410007d03a01c40b803c), (696,0x17107301fc0dc068033811806e029), (781,0xe8471707983980d4066), (783,0x5c41f80f8078032418a0b0044021410007803881540a0035), (793,0x76a38183981c8066), (796,0x377164c29c0d0067030816a0b0051028012a08804281fc0dc0500278118084022), (1054,0x2020c105e82e016e0b5053025812a036), (1055,0x2f80fc06082f416a08003e81d00d805c), (1170,0x13605b01fc0ae03801b80bc052016), (1171,0x17e07f03dc10007f03d01b807c037), (1198,0x7f03e01ee0f207302d80fe037), (1205,0x7b03d41c20de06c035c1aa0d005002580c0056), (1206,0x3841be0d806b835418e0c406082e016a0b004902280a8040), (1207,0x5c413c07f02780dc03e019), (1229,0x2e207f02780dc03e019), (1233,0x7022c9830814409c02d010804401e), (1303,0x13605b01fc0ae03801b80bc052019), (1305,0x1c08ad20c2051027012405a021008803c012), (1367,0x17107301fc0dc068033815c08c026), (1388,0x17107e03981ac0c105a82b01520a404a01fc0fa07503881b00d006402e015c0aa04b023011408403401680a40440190090030014004)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f7028b80ac411de06e3037b80974130a02ad014181b9403c60c5d05e581a7a03c70905028b8292c0dde0469024e8337c17a20be502418211403c509858085803ec12ef069f04b4c2f2c0dc901e38376808a40dde06f7012e81af40ce20649037381edc05ee051704828091c05b60279013f82f2403c60873045e81f9c030e0183041a8152c040e02e502b2831240a6a0c7b016a4078e0dde0469037b8296c09d60a57044d814d40dd606df010d80b62039708ef02968218413a20247016d821cc062608bd0507806760fce045d00c18049c1309008184c080b5200bf0c2304778241413a2024b011f8090c05620239004081a3c0eba0a05033181b4c0f4207b700f18164c11da07990140825240a460521028e81ad40f22010f0155809940e7609c702198104c08b6074f009a8008401da0c0f00308017c033a0a2b00e68072c0402078704b2c11f402c5094983d081e640502059303488281411de090504e8826f4015e056102af81e44040a053d02958074c06ce0cab008980aac04ce0265039d83374086603e1022d823ec150908ed82c981a44120a08ef028b8313c0ac2055f04768151c0a82053d046a81e1c14fe0a0f022281c940e9e092181198205e102e081b802b828a203c707a1050280ac411de07a3017980e6c03c607990140819040e76042b03e3c043c181906418083825a203c70a0503d180ac40f4202f301cd8078c0f6e069103698198c0eba068f04778241413a2024502168106406b2042b008780f740f220469018b82ec40a5a049d05f2834440fb608b1044c8226c0906096d03c381dec1312070d02b281d3c0442053501418346402f602ad056180964028d042d848281e840f4602f301cd806f40d2208ef04e881cec020e025d015680a0c050a074f020a8066c07ba07910535814b40722038d031d8296c085a089902c18283c129a040a831dc274410e60313045e8283c08ba040b05d4810120737052302908145c0a3a092080f1c1e8405e602b104778078c0e76042b00878303407ba039b03cc410ae192a06b481eec043c18b903d783d08096c05e6069104778241413a20245015880c5c1762052d052b81f6c11620899044d81dec04ee070d00f5808840e9e017b01418068c055d039b8482833740f6e07a1034881b4c0cc6075d0347823bc13a2023b012281e4408d2031705d88334c0a5a0bd1052b813ac0fb608b1044c8226c108a077b029a81c340442081b00bd8051c1586027703a7803fc1925027782098262203c707a1017982414047602b1008380974055a0281014180a140f32074f05258066c0f960c5d055381e44013e046905358068612560bd080cdc2f2c0d69009f8477824140f32052d0348827440e1a089b01d78299414b60437046a8020e0a92033904bb40206184608ef048282744103e009f004181b5c0d2a09d503db80204015e052302908145c0a3a079b03c98066c18aa073c80cdc1adc0f960593034a81d7c0d2606d50332808f4047208ef00828002c096e0029060781fcc101e0021000f81d44082a0ccf05e782f840e1e043d021d8111c141e003303938202c19f600aa8057c164c11de090504e8815840abe053d029580d9c07260497024c821dc117a08eb025e823541022009782158116a01030083036b82754013e0c23048280914015e052302908145c0a3a079b03c98078c06b2008102368139a010306d704ea80d640a4206b703e5814740f26051703cd8148c0f4e02f503db81d7c0d2606d503328207c04960245011c80b6c012e00fd00108338c181e002b017e8295c000a07f304068226c0efa070f00f58085402f6013d00408066c05a202d9066c80474056e0a4300ad8291a012f06d704ea80d640832051d03c98145c0f360521035b8148c0f4e02f503db81d7c0d2606d503328207c120a0245016d81d4404ee049b02b3815a4071a0097017e8295c0fb6089b03be81c3c03d6021500bd8020405a20435008f806820103041903e5808f4047202db0137809c4035203df025b810d419f200a50169802040572002906658303a066b001f05234025e0ea206d704ea80d64083206b703e581e4c0f3607a703db81d7c0d2606d503328207c11de09d1011f8092404720873018c822f40fce04b7019a8041407ba026f0671800a408ba018b000f8203c0c6a0447052381c9c012e022b005a40cd6047206b703cd81f2c0dae09d5018c812dc0fce0311043981d4406b2041903c981e9c0f6e069501238092411de039b00c580554115e08ad04b080e9407ae033503be81866093e03478294812e2066b0727011581d440832079303d380bd40ebe0693036b81b540cca081f011f8092405b601eb010a806bc05b20335009e80acc068d03d781eb8161412920cd480aac1a540ebe0693036b82b5c0daa066503c4808a40402018300aa8054c167206330519412de101a001b001640e6e0fce06d704ea80c440632075101ac810640f26079b035b81edc0d2a075f034981b540cca081f011f823bc04d60271012980524115e08ad039382584074a022b02a180d1c085e083d03878158c042e0529019a81df2068f045d01f38112c078e00b304948016400b6084904b840cd60e4e0751020c808f4047e042f021a80f3c0e1e040d03ec8112c014a007d0059405260f2601bb0129809ac05ea075f034981b540cca0247012480bc40f1202290100806140306015500a982b0c12e202b500b480bbc029201c300da409de0ea206d704ea80d6408320521035b81f2c0a3a0793028b81e6c0f4e07b7034a81d7c0d2606d503328207c120a023f011d8091411de049301cd801e406ea036d066b81c9c08fa022b013b80bf414ae07db044d81df40e1e01eb010a805f402f6013d019a80d06020a0964819ac0dd4083202f5016d82b6405a2043505678117204ef08ef04e8821cc117a07e70456812f4097600b304b08112c08ba045901e7828ec0ab6040906648253c03cf0951050c4078e0d6e07cb03c981e9c05ea07b703af81a4c0daa0665012080924047202db039e8041403c5) (ReplayFast.packedGroup 3 0xa65839f806f410c202f7012380ac405b6072d020a828cc14ca0a8501428296407320bf70514818ec06ae07e702c181bf4030604cd010b80b7c09e20535016c429660e6a0229011f8091c06da0377052c42a16055a003101574299611de072d05198145c0e6e046905f281cd404520905024e8120c14d6056703db808fc048e025901268097c1452036d01bb820d414b30bbd038a428ce144606a48514c105408d20be5024e8274407320bf7043c8301c0fce0303027680ce4089204fb0202420d60e6a0229033c81cbc0ca206c1011f8091c06da0377038a82d94103207e50544802dc030e01830097804dc10b6083502a58290412e20565040781f140a5e0b5b03eb81cca03c7))
def a4 : List (Nat × Nat) := [(47,0x17107f03e01e00c9061030416008804301fc0d00600280120080029), (64,0x2f80fc07083781b00d5068028010007d03d01d00c003c), (65,0x7b03841b00d706a834016e0a004f82540c0056), (75,0x8003f41820be05d82c0140040), (79,0xf607803b01c20d806a83241820b7058029011008503801800ac02c), (87,0x3f41c20d806483041600a9049022010c0850300120080029), (164,0x2e20fe07c035019c0c403f81f40f007503881600ae050024005001c004), (170,0x14e07c03981c80ce061027011408603f81e00e205a02b814003c00e), (205,0x7803601ae0c105b82200e0018), (206,0x2f814e07e03841b00d706a834019c0c105f02e01600a004782000fa07a03a01b80c00500278118080035), (208,0xf807803b41d20d806b83401920c405402200d0048), (229,0x2e20fc07083601ae0d506803381820b805b82c012a08804282000fa07a03a01b80c00500278118080035), (241,0x2e20fe07e03e01e00e106b83241820b405802a011008503f81e40e20680300140090028), (243,0x3e81ee0f306f03701b60ca), (315,0x7083681ae0c105b82d416009c0490238114040), (410,0x2d015c08403a011007803801900b8048014004), (416,0x12803400d406002d0148098032008), (419,0x70836c1a00cd065031011804c), (461,0x5e01f80f8070836419208003f81e40d0029), (491,0x2e20f807803841b00d706a83241820b5058029011008503f81f40e006803001540a0040), (494,0x17807c02000fa0790340154052019), (533,0xf006c030416a0a004402140e0018), (534,0xbc03f01f00f0070835c1920c105a02c015208804281fc0e00680300120080029), (603,0x8c02600b005700f8064028008), (780,0x70836c1a00cf066831011804c), (797,0x7b03681aa0d006082e016e0b0053028012a0920440214080036), (800,0x17807c02000fa07903b01a006a029), (995,0x17807c02000fe079034015c052019), (1035,0x9702b80dc04f01f00dc05e029), (1037,0x12e05701b809e03e01b80c005e029), (1050,0x17107303841b00d706a834019c0b705a02a414e0a003f81d80e407103401900c005002300d0032004), (1142,0x25c0fd07803841ae0c906082c011407f0380180080029), (1168,0x9702b80fe04f01f00dc05e029), (1188,0xbc03f81fa0f807803841b00d6064830416008804301fc0e00680300120080029), (1202,0x14606783240cc04e024011c084006), (1204,0xd806b830415009904400d8050018), (1211,0x6c035c1820a804400d8050018), (1218,0xd806b830415008803c80e406a028), (1300,0x3d01b00d706a83401920c105b82c01520a6050022010c08502a012006c028), (1305,0x6b832416e0b40548280068018), (1324,0xb8833816e0b4054829c0fe077038814008c034), (1330,0xb883f01f00e106d03601ae0d506803381920c706203041680b0054828011008604281fc0f207103701a00c0054028013c09004602000d8068028), (1346,0xbc03e010007903b01d00d0019)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20702b2814bc0efe0169057681ecc16560b33049182cda15db0667043082cfc0ec206d90431808e4161a0c8b057a82cf415e20b39058b81f14003a0bff0576800bc0e520aeb0407829d4168307af0570c2c6c00df0b23058f401b60a2e0795023482f940f160905024e8120c14d605670477814b40ec20667036c806f40f6e086304e8808f4048a006f0276813ac099a0533029a814bc1252077f042482b8407120a5b03ed8226c0e22021b00bd8051c15860b8b03e281f7c003a006d05b342b8610c2039905fb80d8406ae08110388811740397081d0090c086c02420a8e8037c1e2c0ec20667036c81edc048e0873043c822f4073207e700c38060c0a960565029781dfc02d2012504b8801bc16c9012583e28007400da0b588001c308c00be01e3006580bdc024a000300e58288e082a041f03534072e18c2051704778072c149a06a680e5c145c18c2046905f28319404520905024e8120c11de0c9b011f8091c05b60a2300e582b841162089b05fb81a8406da0377010b8047c0d4602d70597c1f94151202e300c14072e0452023f0123823bc10e6087900e5822f4073207e701b680ddc030606a3017182a2200070c23002f8078c0196012504308218c05ee051704778241413a2023f012380ac402160a85060680a140006079503a9811a4082a0c0b024e81e2c09060229051e82b8411620bf701b680ddc177a07288570c24140a2e0469024e8120c082a08ef0296829ac037a086104e8822f40fce018302a5815940a660811052d80e2414520ac70556c25340b050a3d820a823bc0a5a0861031d80db401050003815880bdc1846005f00f18032c024a0a85013f80a1404f2010b06068171c0a2e0905016d823bc0bee0003068481054147a0be5023c8151c10fa046302b28142c07320777068780fec15590a3d828b8241413a20a3d043e821dc07320395045e80db4092207e7018181524159303390285428f60f060229028b82414048e02db024e8120c15c20a3d04588226c113a0bf7038481ddc06da0217056481c82147b0783011481edc048e02db045e828f40fce07090596c060c042e011f0587c0b7c05ad0ae183c1808a4047e02470439821e4117a039903f38269c06da01830390827fe05ca0a888001c21840a2e08ef048282744048e04690535814b4093a0be502b38120c0006041501c581d0c0cfa0653036281d24045205a100c181f9c0fca08bd038b8226414fe03bf02fdc2f8c078505a1811480b6c0a9601ff010380b9405be05650624814d41a5202d48001c24140a2e0469024e8120c0baa0a6b02b382f941542060300de8170c0c1a07b7030880b6c0c1605d703078000c0b060923026682534184e05ff019981d240452019d0278816840a5e0a3d05704168611360a37056e81bfa033b02470477821cc033a08bd016f8165e0fce01828199c23bc120a05170296811a410c209d10199821e4071204f10205814cc141d033382df8178c0bbe046902e9823bc120a05170296818240bd205c502f2821840bda05af04e8817d40c0205d102d480e6406da037702dd8020c0b5605a1052d8295c09e20899044d8176c094e05350507816e413fe05d902f78173c08ba04590204817ec024e0555019980cfc0b9605f302d38168c0b2d0003828b811a417ca0905024e829ac05b608ef0001821e406ae03890275828a40a5e0ae1837f81d1c15bb011f06874000e090607b704828091c11de0399056c81d0c0cfa0653036281d2404520add015b80ae405be018303f481fb40fce07df03f1822f4148e0899051b8000c02460adf80fb826ca15bb074902348145c120a02db00ce8296c09d60a37029a8310a033b08ef02968218413a20247016d821cc062608bd04088067215b308ef04828145c0a5a046904308274406da0083052d813b41132089b027e8283c0812045d047b80dd6024e043e8041c274410e608bd03f38020c06050125843081edc10c6051704778241413a2023f01238097404d202630128830cc186a06d9033381d840f2a0c9b020a8302c1452046903c580dd406da0377024e808a40e520a890241820640fca044b0097804dc016e018700c18117410b6054b00ff80b940aca0b650299814d40a5e0971052081dfc0f8a080f00018049414cb07d705ae4032e05ee05170158823bc0e6e0a6501418032c150a02ad035281084149900cb828b81cdc08d20be50477824140a5a0a6b039f808f404be0ad90065832040d4a087306964032e047a0905028b81cfc0e6e04690535823bc0a5a0be5012f82b64049a0259014180bdc020200ca856cc1cdc10c208ef04e8821d4071e087901b080d5c117a04eb037e814cc0a5e081d010b820440e66045d03ec80324014900cb828b81cdc08d20be5039a808a4120a049d0241829ac0ace073f033c81cbc0ca206c100de81edc10c6024500658107c15b20a5b02758295c09da07db029a81ccc099a02150494805ec10920adb80a382b0c171607c503ef8007400d60b66856cc1cd4045208ef02968194410c209d1033c82cfc0e5e06c103db8218c048e0239043980c4c063608bd03f38061c0306054b00ff8081c0aca0b0b029782bdc0e660af300b482c6415de0b0f03d782c8c15b20a75058f81eb416360b3d040782ce40f8a0178856cc19e40e5e06510360808fc0e2a0bff0548820d600ca09708065c24140a2e073702348127417ca0a6b02b38120c01960735011481cfc0e5e06c100de81edc10c6024501cc8103c06e20b65041a8296c09d60a57027681f6c0a6a07330266808541252017b042482b3e17160146841ac1cd4045208ef029681cfc0cf2072f032881b0410c207b704e88091c048602db043980c4c117a081103f381174030e018300648152c0aca0535029781ccc042a0169016980b8c09f700ed000e825c2081f0a8b038a4032e11de07370296821840f6e086304e881054106a0399043c813ac09da0533027d813f4099a0a0f022e8103c019603cb847b80f2a14cb0517039b811a417ca0735011482414093a04830477814b414c9) (ReplayFast.packedGroup 3 0x65c343c07f600c9022e401b60e7e05170482808fc05b6073500368127410fa046301cc81ccc06da037700f5808540e2a02d9017082a2200db0735011481cfc0a2e0905012380b6c09060a5901cc82fdc06ae07e7037e8060c042e0c728001c308c00be01e3017b8145c056208ef00658000c050600fb01568097404d202630128830cc0f2a006d035c82b6e083e0a4c8036c145c0f2a046905f281e2c04520905024e8120c14d6056703b08199c0db201bd03db8218c048a006d020f80e3c15da04ed02758296c14ae04cd029a81f6c1136077f049481c441092021b056d805ea15db078b0477814b415fa0afb04e88091c10e60313018d822f40fce018700c18152c03fe))
def a5 : List (Nat × Nat) := [(1,0x5c41fc0fc07c03c01ae0c906103041680b0044021810a07f03c81c40d006002a0140090040), (54,0x17107e03841ae0ce06482e016e0b405802a414008804282000fe07703a01c40c00550280120068028), (55,0xbcc5a7051027804401e), (65,0xf607083601ae0d5068033816e0b0057028012a08804302140c0056), (101,0x2f80fc06e83041700b705a02c014e0a004b82000fa0740388134080034), (144,0x12c05e82b00e204d01a80c005a024), (146,0xb8829c10c04601b806401c007), (206,0x5c41f80e106c035c1aa0d006703041700b004a822010c08504001fc0fa07703a01b80c00500278118080035), (229,0x9602f415807102680d405a024), (409,0x2000ff07f03f41f80fa07b83d01c80e306e03680f607803a81d20e4070835c1aa0d206703241840c105c02dc1640b0054822010c08503e81800ac05402000d806a028), (442,0x7e02f41740b405602700fa035), (485,0x3c817a0b40598288124032), (519,0xe605b02d015c0a7051021806e034), (637,0x13605b01d80e406a033019008403e01c00dc04c02200c8048014004), (715,0xa7033811e06e02f014009e046), (720,0x17107f03f01c20d806b83541a00a004001fc0fa07703a01c80e2066030017c09e04201a808802400a), (765,0x7f03c01de0e606702f81600af05302380dc02e), (1050,0x3901a80c804201b80bc04e022009002800c004), (1279,0x12e05701fc0ee07102f813c05e026), (1297,0xc105c82a406c018), (1310,0x3d81c20d806b83541a00ce06082dc1600a904a822010c0850300158080036), (1330,0x2700b805002680f006002000e805001c008), (1366,0x3f01f00f507202d0166074), (1380,0x7b03781b00d706302dc13e056), (1383,0x3100e406a03301900a80480228108044004), (1388,0x3f01ec0f4070835c1aa0ce064831c1820b805b82d01600a9053829011008604281f40c005602a010006c035), (1389,0xd806a83041520a004c822010a018), (1390,0x2f80fc06e82000fa074038813406a02d), (1391,0x17104e01f409a03c010007402800c), (1392,0x2f315f414409e04e008803c01c), (1415,0x2f80fc04001fc0fa07703a01b00be03c), (1430,0x17c0a703f019c08003f81f40ee07403881b80a004f02300d405a00e), (1431,0x14e097033815c07f03d81c40dc050027811805e026), (1440,0x2fd15f414409e04e008803c01c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7290544820640fca044b0097804dc03060187005b811740a9601ff01728216c085e0431021a8159416ca071105208203c000a01f50171c1f54136500d581ac81064120a051700de8218405ee08ef04e880914056202db012d8035408d20463043d811bc092201a3064a81ab403d602150168805ec086a07d905764068e04b608ef05428032c0502028501e8810c4198205650289807cc1212053e806ac096c06b2041904828145c037a02f7047782744056202db024e82f94090600d500d18325405c606af0141808a4055a00fb0382822f41136089d043981a840d5a094d81e88085c03d6083e8382c1abc048e02db047781f9c033e0183022e8152c085e043502b281a8403e60cd08171c10640a2e0905011f8091c11de0c650353808a406da0377035182a240fca018302a580b9405c6056500f9832320347025b043080bdc11de09d1015880b6c150a00cb00d1822f41136089d043980f44086a0cc102b2807cc0b430d0f016881616042e070481e8c0f7c07d201fb84a68161203470247016d823bc0fce019f022e810bc086a0cc102b2807cc05aa02d1016e80b7c042e018303834067e0fce08e901dd80c0a01ab025b043081edc05ee051704778241413a202450158814b4062e0bb1052b81f6c11620899013b8035405060a85015783254033e01a304fd403560fb6025b017b8091c048a02b1016d81d0c0cfa0653036281d24146e022900f58085402f602d900d1804f4056602af013f82f2200cf0359043080bdc0a2e08ef048282744056200d5003381e540a5a0bb104588226404ee0753014182a1401af0c95035c4019e06b2041901cc821840a2e08ef048282744047e0245006b811a408c6046f043b81ddc117a021503f38347408ba03bb0390820640456013900598019c134d00d781ac81064072a0399049e80bdc0a2e09050158823bc093a0be502418035c03f60a85064a81ac203f707830114808fc048e028303a58269c06da0bbd03904035e09060861043180bdc0a2e08ef048282744056202db029680c5c1762096d052b822c411320565013b80f44150a0c95035381ab41a1e0435022e830a4151606a2806ac0d64047a01fb012e8035c01aa0795018b82ec414ae07db044d81dfc0e22081d04f6407ee172a0359020c821840a2e08ef04828274403f607950234814b4062e0bb104be8127203f70b9501ac8106410c2051704778241413a20245012c8093403f604690231821ec08de077701ef808541a3901fb81ac8106410c2051704778241413a2049d05f2807ec0b420c950358814b4138b031705d8825f612da07b1827680f7c11620d12827ec13f41a1a0a3a82d0c24140a2e049d024182f9406b2041901cc821840f6e02f7047782744047a02450080816840eb206cf03d88295c07be02fd055881ddc086a07db038480854103a0d1d04bac02940faf014700a78014a0f6306cf043181d64160a0af3058c82bbc0f620ae7059281e0c04520689032f8106410c207b7047782744048e08730188822f40fce018300928152c03fe0207059c82b0c0aca0b3d00a381eb416420ae50574814ec0fae0219010b82b540e11053b80fc814ec0eed07d7812280b6c11de09750468814a41422077703eb805ea12eb0759040882c2c08ba0b070213810d415e202d3058b80ae414d9082185d081dda0b430861028b823bc120a09d1018b82ec414ae08b1044c825f203f7048301ac81064072a0399049e80bdc0a2e08ef048282744047e0247016d801b40cbe068903ac81b3c0e96078304d380db404520721040c81f94151200b700c38060c0896012f009b80b8c10b6054b00ff811740aca042f021a81c24042e02e5016982d9403f60a408036c21840a2e0905018b82ec414ae03df0458832b2002b07b7017b8145c120a02b1016d823bc149606f7000a8096c095a01db054283174175e006d03728042c03c504ad864a81a7a00db06f7012d80bdc04f2027f00364078e082606f7012d811a408da0463043d81bac1a42016780f5832da00db06f7035e819c40c9206e7028b82414048e02db047781274092e0bd105f28120c108a092b0376831bc045207df05e48061c0306054b00ff8159403e60c79016c80b54171e0217010a810d402e206df0375812b4075d0015837b81af40ce206490373824140a2e0a4b03db808f4048e0245016d81bbc08d20cd3018b82ec4093a0bd105f2813ac14ae07db044d8120c108a06ed029a81bac0dbe0229010a82074138a017d00a38059c029e0ac303ef8060c040e0015053e8014a002b00a900528208402520b828001c0bdc00be02b106118078c0006006d013280054033b0283007d80ab2002b02b1017b8078c00da00cb051180ac405ee01e300368032c18ce026504828145c037a0247016d823bc1686049d05f28296409060c650157808a404f2027f00ce8005406960975043a80d5c117a06a103f382cb2033b0c650114831dc18e20c6b028b8322418ce0905012380b6c11de019d02d080d2c0306097503f38304a16870245016d821f408c6087b0237831fc069601eb010a80b4402f60127008f82bb6179a06a0852cc319404520c67028b82414048e02db04778127409060a59000a80d2c12ea087501ab822f40d4207e7010b8047c03060c85016842ace03e6056484bac1edc14ae02fd063f8226c03d60215023c81a82002b0861047782744048e02db0439821e4002a08bd01cc81f9c0306054b02b2807cc11b6032101a6825d40656030301db80eec08ba0127016880864042e0c40852cc319c0a2e02db04778067c03460d27043c80d5c069606a10519c085c08f3011f01684032e04ca01db0559401b605ee051704778241413a202b1016d81cfc04b6006d039680a0c150a02ad035281084069a034b0195821cc10f60879045e8127417ca039903f380c0c09fe03b701dd8159408ba01f3006480b440432021701d881bf200db073f012d80bdc0a2e0905015880b6c11de0415051982a1405020285003682f9408f20547043e8118c0aca050b01cc8032c0e65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x811053f80d9c117a0877024e8120c0a02006702108107c002a0a11020c827b2142302a701568076c01a909ed80dc809940552028305f3407d604b60d09015680356050606a6800ac1e0c002a07208033c1bb40dc20015811482a4a00070861017b8308c0a2e005f04778241413a2024501588000c002a01bd020c80d6407320395049e8019c01aa00d700ed8032c175e075300fa811a408c6087b023781dfc1a42042f066081c440aca097d810d81c160fb201ef80f7805ea03eb01db015880bdc175e075301b681ca406ee05170482808fc048e049d05f28120c0f16022900fa82ef4055d01f58127809840372078b011481a5c0ec20667036c8106405ee023f012380ac411de0baf03a980db406ee) (ReplayFast.packedGroup 0 0xa0309bd02b08157c0a96054702a0814f4141e))))
def a6 : List (Nat × Nat) := [(1,0x17107f03f01f00f006b83241840c1058022010c08503f81e40e20680300140090040), (10,0x29c0d406702b80fe07102f01500a0046), (51,0x29c0ce05702a00fe07102f014008c028), (54,0xbe03f01e80e106b83541920c706203041700b5052022811008504001f40f2071030015006c034), (101,0xbc03e0100079034015406a019), (106,0x16c09803f81e40ee018), (107,0xfc06c030416a0a004402140f8018), (179,0x5f01f80c105e82d410007d03a01c40aa04d), (206,0x17807c02000fe07903a01a006e035), (207,0x19c0bf053823c114086), (209,0x2f00fc07c03901c20d806b83501a00cc06303041700b5052025012408a04001fc0fa07903401800aa019), (241,0x17c07e03e01920c506082dc16a0a805202141000790388154068028), (247,0x14c06e83300d8055028013408800c), (250,0x17807c035016c0b404c02000fe07d03c81a00aa038), (253,0x3f01f00f50720350166074), (369,0xb882700b803c016808003a014), (488,0x3f01f00e406a02f01700b505202500e8034), (572,0x17c07e02000fa074036017006a02d), (598,0xd806082d41500a00440214050018), (638,0x10106f03681ae0d3063830417a0b5050024811c08a), (640,0x1780a704001fa0f807083601ae0d0064830417e0b00500248114088043021410007f03c81c40d00600280120080028), (669,0x1c20dd06a01f40ba054), (706,0x1980ac03e81c40da04c), (720,0x5f01f80dd06602b010007d03a01c40b803c), (898,0x14c06e83300d8055028013408802d), (984,0x1e80e106f03681b00d706a834018e0c406082e016a0a4050025012408d04501800a8034), (1003,0x6202900c805402401140840340140094044004), (1040,0x14c06a03300d805c02a014008802d), (1190,0x2f80fc07c03901a80c105c02d414809404001f40e807102a813406802d), (1210,0x2580c405602900d806402a012008a04201e00d006002d0140088018004), (1214,0x14c06e83300e2055028013408802d), (1250,0x7a03841b40d806b83541a00c906383101820b805a82c01480a004902281100850300150080034), (1288,0x5e01f00b604c02000fe07903a01a00aa038), (1305,0x17c07e02000fa074038817006a02d), (1369,0xe106f03601a00a003e81800ba055)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2db044d8227410e604e704bac13c405020a8501a581a8415ba06ac84a5c23bc056202f7020782184120a09d1016d822f414b604bd018680c4c0aca052f0293817bc05020a85015681ab401f60d0f035381ec6024e0d1682f7c1de409e202150687810e40b3b011f05274020611de02b1017b8103c05b6048f02f78020410f203570273814bc0b390081804080e620bdf02b1017b8103c05b6089b044e821cc09ce059d827880a0402ae0a8501a581aba09e3070b056e81de209cf04eb02788252c0b050081847780ac405ee040f048282744047e02db045e8296c0fce019f01868117419320127055a82a1403ae028303c281d3406da0377039180c0c151208eb017080202081f0265012e803740f2a079d060682c4a00d30905024b8159c093a02f70158823bc0e7202810256801a4150a0ca7035282934192d006984828127408fa0739014081cfc0cf2072f032881b04092e056703db808f4048a08ef012d80964049a025f039b8103c10ea087901b080d5c117a04eb037e822bc0a6a052f040e8085c0e2a0733011581f6402f6017d00548051c10b60ac305c5801a416c9040f8477824140e7e025b012f81cdc196a060502f28096415420739039781b040b92049702b3812740ba607b7017b818340b5e09d1011e80914056205d702e880e64081e05cf022e803240b9604e703ed8226c113a0873037e81ccc103a0217053b825d402f504e782d4811f40baa073901408181c0b8605ed0430818440bd608ef0482827440c1605f502fb822f414b60c81025e812fc097604c10457822b4061a0313018d830340be6056502ff817640bba05bb046a825840b4e059f0080814d40a5e04db0214823e411ee05a502e281cb40bde05db02f1816e40b6a05bf01bb816ac0b39040f84308218c09ce0899053f8283c081e0c348273c1cfc04b6073704308296c1902031306068283c02020c348256c1ce4091e0157039a40fa605ee09050158823bc0de206f70140812b407d2025b012e8096404be06ef0371811a419ba04e68256c0a040dbe06e3025681074181906df812e80434055904e7835e81b9c0f6e023d012280ac411de03e9012d809740dde06e3018b82ec407be04eb052a81f6c11360435029a81bac0dbe047f810a805ec103a097481f4c2a14055e069f00e980d2c071f030d03774008e0de20a1303764000e00be0c2304828091c048a0517000181b5c0dea09d500de811fc071e035901b882f940045037182348139c0f250023837a8091c08fe038f020c80d64072a056704828145c037a049d024180dc415aa002281b8c120c0f120229037a8106406b2039502b380e640f4e02f5034a8145c11de090504e880dc40f6203e9021a833041692056481f4c1a5411de09d1022e8067c117a0899043980f4407d2052d01f7829f614fe06c283d8c120c0f1207a7034a8145c11de090504e88091c05b607930296813d4176205330297822c40efa0277068781b0c086a0677853f8117206e3048303c4808a40dea041901ac80e540ace039903d380bd40f6e075f036a82414047a02db047781ec404d602710129806ec169a042f021a81c3c103a0217016980ad40cee0751036180dc414fa07db00528014c168e0b86853ec1e240452035903db8091c117a02fd03f380c2c030606b7016f829f2169b09d1022e80f7c033e0b2e83d8c1a540a2e08ef0482827440f26096d029680c5c1762058103d84256607be08b1027e813b208ff0695028b823bc120a09d102c98313c0ac2055f02a58151c0a82053d03c4829fc102202290393822f40fca087704ac8060a071f073d037a81a540a2e0905012380b6c11de07a7017a8008c0c3e049d024b82f9408fe048303c4808a415aa041f01c781adc00160b4b045e831a4133e07e701908060c11b60c4685a5c1e9c04de089b044e81c3c0efa0217008f82eca15ab0789011481e9c04de02f5012380b6c11de0ad505a4815940a96018303f3822f41136089d038781df4042e0bb285a4c1e9c05ea06f5016d807cc05aa0d0f016881df404320217044e81c3c117a035701d880e64076e0677036142b560dea09d100938047c08ba070f044d80d5c117a019f01cc4008e0f4e02f503db824140a2e06f500de81d7c0d2606d503328091c048a0239016d823bc0f26046905358127417ca0567024181e24045204f5029a814bc165a077d012a8037c04da0ad5010a810540842041f01c780b4c0ea206b7015a801ac028e017b03ed81fc40fe60a5b001180c6c02f1006b856182e2c00d60b47814a82d92168b0245040e81f6402f6010900a381f141585083585ff820d209eb056502a5813d4030604f105a1c1f9c165f0873045e42cb60f4e052f03be808541a1e0127008f81c3c164b089b0583c0d5c149d0ad583c982bbc0f4e0273012a8037c04da0ad5057642bbe149a06b68576c159415cf04f5027942b560f12022903d380bd40f6e06f503af81a4c0daa0665011e8091c05b60535029781df4042a02d3015a82a4c07320677053e81d44052a0bc88549c0d8406ae070f0545c2074151d0a7d83c4808a40ebe0693036a819940cee0751036180dc414b30b6504b8827b60fbe01248361c1d440dae0a8b0393419de0f120229011f8091c06da0377059781c9a00070c23028b8017c11de090504e880ac405ee000304d8819dc1736059304de815840abe09f102a0814f40a020c5504f54140604ca00cb028081b0c135d067784d880bdc0a2e08ef048282744047a023f0158827b413d604190510821ac117e08c504608230c06a209af033b82a1404b60b95051b419de118608c1046280a040ced0a3784f8827ac083203e3055880f9409da035d04ec810d408be081d010b80294144707d904f7427b6136202f7011f80ac411de025d02808288410d608bf0462823041186035104d782a1402160c0d033bc0a0c050a050f04d68101c156e03770204819dc0896054704c3c2a2414050501820a81084130e09ac8001c0bdc18460517002f823bc120a09d1012380ac410c2000302c981404189d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6d103ad80c5c17620ab101ef8295409d607db0385810d40ef20535023f401a607d20905024b8159c093a01bd017b823bc13a202b1016d8180400d2040f00408032c194a034d01a5821cc10f208bd01cc80674119a079d047181f9c11de074d01fd80db408ba03030093812f40976056500f9817bc1a1e0aa901684020611de02b1017b8103c0102079d014082a14055a00fb064d4020611de02b1017b8103c120a09d1016d802040f1e0281054280ab40d6200fb01a680d2c0e960873043c80ca4117a039903f380fec06da045d01818049c097a04bb02b2814ec1a1e02d1055481dda010308ef015880bdc081e0905016d8020415aa08bd04a5812f410f2035702b2814bc12e90ad5815880bdc081e) (ReplayFast.packedGroup 1 0x94b84d380db40e4208190115802cc016e044b022e810bc0e12008f0194817be08fa0b6504b8811fe0f8a001f05ac40ca6091e015703c14020606b207b7011e809140f1e))))
def a7 : List (Nat × Nat) := [(1,0x2e20fe07c03c01ae0c9061030416008804301fc0e20680300140090040), (17,0x73035819c0c706102a010c028), (52,0x7f82e20fc07c03c01c20d806b03241880c206082e01680b0044021810a07f03c81c40d00600280120080028), (53,0xb885141cc07f03901b80d406803201180840370110048014004), (64,0x2e20f407083601ac0c906203041700b5054822010a07d03881900ac0540280120068028), (404,0xe606b035019c0c706102180ae054), (440,0x5301f80f807803901920c506082d41600a404281e00e2050), (455,0x15009904a82140a8028), (500,0x5c41f80f807803841b00d6064830415008804281fc0f20710340140090028), (519,0x5e01f80f806c03581700a0044021410007f03c81d40d0035), (575,0xb882180ae046013006401c007), (598,0x73035819c0c706102d010c034), (627,0x3f01f00e406e03601aa0c405a02500e8054), (632,0xbe03f01ba0d606602b010007d03a01c40ac035), (634,0xa703841b80d806b83541a00ce06383101600a004402140dc06002a014009e046), (640,0x5e02000fd07c037c1b40d806082c01520a004e022811008604202000fe0790340154080035), (718,0xfc07803901980bc05802b414808c03e81b007a035), (759,0x171073033c1920c704301d80e406e03501a00c805702100980440190090038014004), (827,0x3681820bc05c02c015e0a004e0248114040), (865,0x3e01cc0b6057029c10c078), (879,0x17807c02e410007d03c81d80d0035), (984,0xda06082e016e0b0050027012408a03e810007a035), (1050,0xb882180e406a0320118084037017809c0440190090038014004), (1189,0x5c425c0e606b03501920c706103041700b705a82c01520a705002180fe07603901c40d006402b815008404001b00a00440190090038014004), (1196,0x8083d01bc0da06c035c1aa0c706203041700b5052028012809204682280a8034), (1219,0x12e06702b810c08403880f805e026), (1270,0xb8829c10c04f02300dc032007), (1297,0xcc043021005a00d), (1307,0x4b01e80d806903241820b2054825010c08403e81c40a8034), (1324,0xb8839814e08603b01c80dc06a034019009e04602100dc04c02200c8048014004), (1342,0x7c03981b40c105f82d814e09c049022810c078), (1349,0x9602b00e206c02680f005a024), (1353,0x2580f8054829410a07803881b009a03c), (1395,0xf406f83701b00d706a831c188054), (1398,0x7a03841b80d806b83541a00c706202800c0054), (1399,0xf806c03541700a004402140f0018), (1411,0x7e03c01c80cc05e02c015a0a904602140d802c), (1426,0x3f01e00e406602f01600ad05482140d802c), (1430,0xbe03f01f00f007203841ba0d505802a410a08003c01d00e2035), (1431,0x3401600a004a8238110085), (1441,0x3401600a004a822010a00f), (1442,0x2e20cc06201c40d806402e01680a8050026812008403a016808803c0190090038014004), (1445,0x2f80fc07c023410a08003c01c40aa035)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x245016d823bc0bae060102e081cf406b2037101ca80e64093a0567066b811f40baa01ed02f381e4c097e030b0301802440983089b044e821cc0e1e094d03be412fe192a06b68185c09c40c0a01bb0135817540dea073d01ac80e640b8207b703cd81d7c0d2606d50332816bc0496023d011f8091403aa009103ed8226c113a0873038781df407be081d010b810d402f600a500cc8014c19b2001f05b5402460ba6035902d4817240bda02f5030881edc1542079b034a817ac11de09d10305817d40ba208bd017e81f9c097a04bf025d81304115e08ad018580c640be6056502ff817640bba05bb039381b0c0b4e096102cf820640456037702d2802dc0b560a91005981714089605cf022e810bc086a03cf051d816e40e1e05cb02df8102412120529010b80244053205e302ed817e40b6a060702cd407b6120a049d066b81cf40dae09d503db81e9c11de09d1012280b6c062e0bb1052a822640efa01ed01a881ff60a4e065d82a18159206a307a7034a823bc0686045d0507829f203db07b7039e80c5c14aa077d010a82ec40fb60cc702c0813b407c60a7704aa805ec10960cb08034c000c00be0c2304778241413a202b1017b801a413620a0b05cd8038405020a210435822fc118a08c10461807b40a46051d01578087604b609f080f6c08f40562035104d78075c150a0ab5012d8097c146d0069817b8000c00be02b10611801a40a3a01ed024a821f4043a01e5037b4087601c2039480f6c0ac405ee051d029181484123600d7019482ebc0f6e0905011e823bc03da06f7033381d840d2e079d036c81e540ea600e101ac80a04119a039501cc80984049e056702b480db406ee0729040c808ac043a07db044d8227410e6071103bf83484043607fc810ec1bdc0732036d03948206406ee06d9034b81d840cce023d011f823bc117a07e70059802dc0896045d022c810bc086a055b03888023c04ce0053032e808740436083f825a81dfa0cbb0711005281f641756077e80f6c0ac405ee091b006b80ca4175e07b7011e8079401c2035901ca80e640ace056900f680a04150a025b012c80934160a065f03ac81b3c0d12074b04d382bcc06da0b190390820640456065d03ed8226c10e6070906908085c0ffb0435005380294011e06cd81338014a0cbb07210115820640d1206cf03ac8197c10c207b7043182744047a023f011c822f405fa07e7018c80c44016600b70225804bc08ba04270217810d41622070905758085c011e07af05918099c00a600a503f881fcc0faa002d058e8185e003e040f859e82ce204cf0b6b05c3807e602b60b6480f6c0ac405ee032901ac80384047e02db03c781d3404b6036d01bb82a140e46048f040c808ac016607e7045e8227410e6061680f2c1bc4194606ee806bc032c156a07948034c1edc05ee0003002f8308c120a023d011f80914056208ef030780fa4037a00e10034811a410fa0463043d811bc10ee0399045e81f9c081e032900fc8199c0d2e079d036c8035c0f2a077f03138303404ce0261008082ac407be07530388810d406da0377040e81f64043600a703948029402f6022b00598023400a601e500f6804dc16f501f9815880bdc065200e1012280bc405b608ef030b80a040c4e0b95012d82ac40eee0c97038480854181a0821008080b1403f2074b02b280db4040a0abd03904185e0f1e0779012d807ac042a083f01e84103e05ee02b1016d8103c0c4e061703ce4189e050208cd054280d2c0d61061783c781de4042a0d2a8194c1cfc0e720ca3039b40386082a041902108107c010200e1012e81b7c033a015f814081d3201c3079d060681ae201030739060681a9200d303e904828125c0ace049d017b80ac411de006901ac80e640102040f030b80ac405ee08ef02078067406b2086103db8241413a202db007080a04119a0a85064a81ac407ee06a7068a80c5c17620a55044c80fbc0d5900e1847780ac405ee040f01948032c02bd008181ac80e64120a049702b38127405ee02b104778020401c2061783ce8035c05020a848070c1edc05ee0905011f80914056202db047780384194e01db046682a14175e0661034681b440eb60279013f81d3406da03770391820640456048f0059802e40fd207e703ee822f41136089d038581de4042e008f00f5825c40bdf013d00bd4123e089602e1022e810bc086a070b023fc085c05ad00e181ac8218410c602f704778241413a202b1016d8057c05020a85015683254192e0c81068a80c5c1132089d035680fdc0686045d01ef8299c141e0a7f02be823ec079206a7007080e1a068708ef01a140fde1932048e80afc0d6410c207b7017b823bc120a09d1015880b6c0f1e0d15018b82ec414aa089903bc8085406520a8501418057c0e9a078501f7c283c08ba0343821a828ec1a1e054d02b240ca6192a06b280afc0bdc047e02db014181d3406da0377050781c8c08ba0a89021a80b8405ad008181ac80e64120a049702b3812740f6e02f7011e80ac411de0b9500408199c0ec2069703ce81b6401ae028100eb82ebc0ea6036d01bb81ca41032022b00af80984049e032903f481f9c0fba08bd05b58226c113a0873002981c440efe03df010d82eb206530729036c81e740d2e07610333808fc016600b7022581174085e07110047817bc02ad015f8430823bc120a09d103ca83454062e0bb1027580f7c07c608b1051d80fdc07de080701aa8155408b1008185ca80d6407320905024b8159c093a01bd03db80bdc11de09d1011e80ac404b60259012680204129607db04588226c10e603df01f1810d402ba0c97032f81d640d9e0689019481c2403ae0baf023e82074042e074b04d38029406da0053039082dac0fba047e80aec109c10c207b70431823bc1a2a04ed051d82554100e09290268821240ffa082f00ab815340ac2045101aa80fdc0792061701a18189c1929015782478057c02ba015703668197412e1094b814080d64073207b7017b808fc056208bd05d881f9c192e065f03ac81b3c0d120c0d00808252c0e95) (ReplayFast.packedGroup 3 0x1ed845e832ac169604e68038c11a40f4e06f5011e809bc04da0273012a8037c00e2087901ab813ac0e1e052f010b82a4c0ef9007184778241408d20cb5024e811f40dea0a6b02b381edc0f4e02f503af81a4c0daa0665012280b6c073201ed03ed8226c113a0873038781df4042e0a770169805ec056a0147056182e2c044e00710557407b6120a0a6b02b3811a4093a08ef057781edc0f4e02f5034a81d7c0d2606d5033282744047e02db045e8296c0fce04bd0457822b406260565039381b0c11aa0535029782064045603770507820240efa00b3022e80854026e0429016981c3c056e0b448048c24140dea06d704ea806f40f4e02f50306816bc047e))
def a8 : List (Nat × Nat) := [(52,0x5c41fc0fc07c03c01920c206082c011008603f81e40e20680300140090040), (56,0x2e20fc07c03841b00d506783241820b8058022010c08503f81e00ea07103401800ae050024010006a028), (64,0x5e01f00d605a026010007f03c81a0070034), (72,0x1fe0f405c41f80f807803841b00d606483081820b8058022010c07f03c01c40c00500240100068028), (107,0x2f00fc07c0350100079034016006a019), (112,0x5e01f80f806b03041720a904001fc0f2068), (171,0xe606b033818e0c204301c80d406402b8108024004), (174,0x3d01cc0e407083601ac0d5068031c1880c206082f416a0b3053825011c08a044021810a07203201800ae054), (175,0x1ac0b603f81e40ee036), (242,0x5e01f00d606a02a010007f03e81e40d0028), (246,0x5f01fc0fc07c03901be0dc06d03601ac0d506803241880b4058028011c08804282000f00740388178090035), (252,0x17107301d80dc068033815c04c007), (270,0x1a808604201f40f2075), (307,0xb884941cc07603901b80d4068032015c0840260110048014004), (404,0x5e01f80f806b035016808003f81e40d0034), (417,0x2f80fc07083681b00d0067830417a0b5049022810007d03a01c40c004d), (424,0xbe03f01f00e607083681b00d006783041700b5058029c13808a04302000f0074038818009a040), (503,0x5f01f80e106d03601a00cf06082e016e0b5058028013809204502000fa074038818009a040), (507,0x73035819c0c7061026010c018), (519,0x164812408a0430048014006), (575,0x17c07e02000fa07a03a01c407802d), (583,0x2f80fc06b03041700b705a82c014008003f81f40ee074038815808003f), (608,0x2f80fc07c03901a80c105c02d414808d04282000fa07803a01c40aa034), (759,0x14c06601b00ca05c02a814009a00c), (779,0x592049022810c05700c805c02400a), (787,0x2f00f806c03501700a004a022010007f03c81d00d0057), (814,0x7083701b60d8068033c140060), (870,0x5c41cc0a403b01c80dc06a03401900ae04201a00a004c0250110048014004), (1022,0x70836c1b00d5068033c140060), (1055,0x7e03b01b80d006202300f804c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80702b28085c0a6a052f016981d94056e02b903ec805ec08ea0147008481efc1585000381588308c11de0905002f8000c0de607a1000d8105408320421020f81d3c0e7606b5014180a7c0f4605a5028081e420b4b01db02cd40a7e05e606de800dc1e840d2208ef0482827440562001b04e380dc40e76052302908145c0a3a06b5018581e440216029f02cdc09940555001b83d080ac40f4602f3000d81e640502057303c88147406a1057381798328a06a30905037982814037a07a10477811a414d6049d02b380d4404ba0a8501ebc29340d6903518502811a40f3207a10379823bc120a09d1039d810ac06b20317054280e641762025b012c8093404be021f84588057607be015d01f14006e0f4207a3017980ac40a2e001b03c88096c043e073b0065806740336074e810fc1e8c0f42001b03c88096c120a06f305028145c037a02f30348823bc13a202b1021580d64150a039501cc80a0c0e9e036d01bb8087c08c6087b0172c12440345021f83928145c0f460a0504778241413a2023f012380b6c093a0be5024181e1c046607e500c18152c05be02e502b2802cc03e60815016a81c34086a089b022e801a6033e08bc800dc24140de60a05028b806f40f4207a3017981edc0d2206d3033181d740d1e08ef04e88091c056202db0234814b4093a0be5024181e1c0036073b012e806740e9e019b055a8032c150a01d7013c80a1404fe0a3d0273814d40a66052f050781dec08ba0127016880b54043e02dd05e44006e0a2e0a05023482f940f0e0905024e8120c11de052d03d080bcc0f6e06f3034881b4c0cc6075d034782744048a02b1021580d64062e039905d88295407ae07db0458822641136077b04b6809dc0e1a022102b281d3c0a6a028300bd82a141096014704f682b0a0007005f061182414047208ef0001801a406a206f503cd8006c082a0419020f81d440e7a06b7024a81e4c0a03051d04de41256001601d5025f4006e0dae09d5037a81a540b2608ef048282744047e023904e3826dc17c20a1d039e810ec06e205230290814740d6e0793000580c840776001b043a80e64097e07510507812540a5607890260c150c0ac504bf807c812e600420c0e824ac112c088e0377023ec2a240e4d03bb824a8055610fa0394800dc1bd4120a001b02b38126c0277093f01cb4006e0dae09d503db81a5413a20247045e80bf40fce08e901af823541016052b02b18150c040a015504068006c02760b5e81b8c26dc087605930477815840abe090701b340d4611de090504e880ac405ee006b029081474016e09c704db82f84087602710185c0c2c04ca00cb046681aca061706b10085806ea04e302f702c980ac405e208ef033d802040e7206a5008080a040e5a0a0f02258111c0a560715011582ae204ab06f1037781b8c04a702650466401ae0b2608ef04e8826f40ac2055f0483814f400d600b7805b8105408320421020f80204037602650508406ee0f1e0c0d0358402de0de206ef01408233403a602a90132810740dc5006b82c9823bc138e0367033d821840ce605010345401a60006005f011c8308c00d206f503cd801ac0a460521028e81adc0f2600b7020a8106408420751039e800840293000b0607402de0a3a079302908148c0f4e02f5036b827540dea0905016d823bc016e026f030f82d2c117a025301ca80e640ace056900a4806ea04a702db05a581e9c04de023d01ab81c3c042e011f054980b440efa01f3025c812d4128201ed81af815ca037707e703c981adc001602db03d380bd4169606f5034a808fc0732099f01908236408ba03bb039381b0c1032022b009c8066606ee00b2805bc14740f260521029181e9c05ea06d704ea81bd4120a02db039e80d64072a039902b3812540ad200b70260805260dae09d501ac81e4c0d6e07b703d380bd40f360695047782744047e0249016d822f405fa07e7018c80c44031601490457822b40e4e06c304b082064045603770548802cc0896045d022c810bc086a03cf02ad81c3c08120217066480b44124601eb02b98056e096a077c80a4c1f9c048e078900aa8201c101a030305fd8037e06da0750805bc1bd40e7a035903c981adc0f6e07a7017a81e6c0ebe0693036a819940496023d012280b6c04d602710129806ec016e07db044d8227410e6070f03be80f7c103a0217021a80b4c02f600a5015a8066400a60b6b05c38007c02b60cd8805bc1e4c04a6026b037a81cf406b20399035b81edc0f36069503af81a4c0daa0665047782744047a023f045e80bf40fce031900a4822bc115a07270361825841032022b01bb82a44016600b702258117408b2042f021a80f3c1476055b02ab81c3c0812080b010b8023c05320cc904a78099c12a20053029280294093e007183ec81df200d70003003481e6c00be06f5011c8308c11de0071020a810640842041f03a881cf40d6e0021003581e4c0016009180ea8303a00d7079b014b800840e7a0905036b82754037a07a7017a8092c05b604690535812740ace0cd7023e801ac165a056501028150c195601c900ea8139a00d707b703d380bd40ebe0693036a81994048a02db0137809b404e60255006f80244117a07db044d8227410e6070f03be8085c14ee02d300bd80ad4028e0b8b0113801aa012302f503af81a4c0daa0665011f80bc40fce08af0393808ac152201310618820d200e30069036b827540f6e07a7017a8000c0f36005f037a8308c11de090504e880b6c0bee060f004880c2c0f2604690535807b4093a056701ac83454062e0cd701cc82ec414aa0071044c80d440ef9030b83d380bd40dae09d5037a82414047e02db0477809bc0c3e0b4b024e8125c117a056703f38335c097a04bb0457822b40aca072700f9820640456030b00938047c08ba070f009c80d5c076a00b301cc80ddc14a1030b83d38343c05a202190662407b60c1e05f706118017c000600690048824140dea06d704ea806f40f4e02f503cd80b6c11de04690535812740ace0cd7003882cb40aca0205025e8150c03d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x659016d814b40b6a035902d781cc406b208ef029681f2c062e081f03b881edc05ee0757033f81a040cb206c9032b8091405b6025901268097c156203df0381810d414760cc1010b8201c0aca0535029780b4c0eca02b7015c80ad40fb2017b023a8051c02120ac305c581f04108e02270648416e6192a06aa82dac23bc0a5a0731018b8207c0ee207b703b780bdc0d020659011d80ac405b6010f03e580214010e0369000d816be150a028303a28017c05fa047103b28108408ba03df0507813840b57080501a94108611de043506608343c0ac9005f84588226404ed001b8477814b40e62031703b881edc05ee0757033f81a040cb206c9032b8091405b60259012f80f7c085e0435051d833040e06) (ReplayFast.packedGroup 0 0x213))))
def a9 : List (Nat × Nat) := [(1,0xb883f81f00f006483081820b004402180fe0680300140090040), (13,0x17107e03841b00d706a83401900c105c029010a07f03c81d40e206002a0140090034018009c032008), (47,0x7083681ae0c105b82d4160092046822810a040), (52,0x1a00ce05f82c014e0a00460228110086), (53,0x2f00fd07c03841b00d6068030416008804302000fe0790340180080028), (56,0xf806601e005a00d), (72,0x8c02600ae05501c006402c014), (91,0x5e01f00d606a030417208003f81e40d0028), (111,0x1f00af054829c0f0036), (132,0x2f017107e03e01c20d806b83541a00c806082e016a0b0050025012408804282000fe07d03c81c40d006002a014009004001a00a4032004), (157,0x74039c18e0b805802a4110028), (164,0x8c02600b005501c00d4032016), (170,0x7403141700b0054822010a028), (173,0x7c03b01b80d006202300f004c), (174,0x7a03981c80e106c03581aa0d006383101840c105c02d414e0a404a023811408804302140e4064030015c0a8034), (204,0x25c0b705702a414e06e01f00c005e00e), (221,0x5e01f00d606a026010007f03c81a00a8038), (246,0xfc07803b41d40ac054829410a06c), (271,0x7a03981c80e106c03581aa0d006383101840c105c02d414e0a404a023411408804302140e4064030015c0a8034), (297,0x17807c02000fe079034015c0aa035), (298,0x5e01f00d606a02d015008003f81e40d0028), (312,0x2e20fe07e83e01c20d6068030417e0b404e026011407f03c81c40d0034), (335,0x17807c02e40fe07d03c81d80d0035), (370,0xbc03f01f00e907203841b00d706a03401980c906283041700b5052025012408a04001fc0fa07903401800aa019), (389,0x2f00f806b035013008003f81e40d0035), (424,0x2f00f807803841b00d606a83241840c105c02c011008604001f40ec0700340180090028), (440,0x3f41c20d806803041700b004902280c0040), (477,0xd906483141700b0054822010a028), (491,0xf006c03541700a004402140e0018), (528,0x17c07e03841b00d7068030417a0b5049022810007d03a01c40c004d), (574,0x9703e015c078038813c07c026), (586,0x46013005702a80dc06a019), (604,0x8c02600b005701c00dc032014), (607,0x8c02600b005701b80d4032014), (608,0x8003841b80db068033c140060), (640,0x7e83841aa0d00648304140060), (697,0xbc03e00fe07d03c81a00ae055), (717,0x17807c01e40ec06802c0154070035), (722,0x17807c01e40ec06802a80e006a019), (725,0x1b80bc050027412808c), (732,0xd8064030416a0a00440214090018)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e901ac80e640f6e0757033f81b240cae023f016d823bc0a2a0519028d81da40d56025b05d780abc0e8a0279013f80db406ee0109038d80c6c1032022b03b3802cc0172090103f381f74117a0971044d8023c0e0504c583b7801e40ed6028102b980764151a076900878147c0d55007983b7814540a32076901ee81aaa00b3000303b881db40ede02f704d580ac418460059003c81da404b6057303b5813140e62057f80ce8032c0b8207448262c1ba40eda076f017b81a040cb2023f015880b6c11de05b901ac82a14072a03990141824f40e8a09cb01b680ddc122e071b040c808ac0af20109018d802cc0ece07e704808151c11de08bd0262815941216005e8084c1dc4089602e1022e810bc086a047f0381401e60ee2076d03b780bdc135602b10477801e404ba010903b580a04150a0a4d0355404260562076f03b680bdc0ee2025d00ce81d140dd209ab011e808fc05b608ef02e08042c01960a850606804241206090103b281d9c042a035f018d80e6406c20357038182074023e0a8e81afc112c05c20c9f022e404260ede028503a281dc404ba06e904d581edc0eda02f703408196405b608ef0296804240b5e035f01ac8017c072a0399017e824f408e609ca81afc0d7c0afd05af83408196411de0127008f8048c08ba070305078226c0b5d057f83db81d94113a052f0238829a405fa037f849a8139a06bf06e903b881dbc05ee023f016d808541a1e02d702b280b840a8e0767018d80d7c0731031b81b680ddc029f0a89038d4042611de052d03a281dc413560681032c80c4c147a0a0f02a3811740aca012702978343c0ec90079837481dc40f6e075703b681b240ede023d012280b6c0e62031701ac80e540732093d04e58211408e6057f017e82954156203df03ed81d940e060435010a829dc103a00a50168826d400a6025b00a78051a00b3077103b681dbc05ee09ab0158823bc00b2076901ee8096c0ae606ab02dc81dac1796073100ce81d1200b3077103b681dbc05ee09ab011f80ac411de010900838190404ba02810141809e4050a027f03b581d140b8207cb01ee80c6c062e037f0481824040bba05e703b281d9c06b2045d0114818d4088e071b05448016400f1037f818b81d140b8207cb03b881db40d020659011e80b6c11de052d01bf8017c06b205b5023881d940842045d0507820140b5f053301a940c6e0562076f03b881db405ee09ab0084819040502076b014181d140b8203dd03e5809fc04f2025d0083808fc11de05af0481824040eca0767011481774063605e7022b811740aba044b022381c6c15120059003c80d7e06be087d0273401e600fa007903b6808540ece076f012e81edc0eae067f036581a040cb206c9032b808f4048e05b50239811d414ba0b61050082f4a0bcf090103b3808a40ee2090303b280854103e06570340819640cfe0b3f03ab82c04163206cb0364808f4048e02db00938343c05a202d70419807dc057602b9016f8175408520437058882c6c15d60b2103d782b9416460ae9058e829b4167a0b17059c82c0c0fbe0af700c282c2c02d604cb02a0814920bab0aab038140c6e0eda0771048181d94042a08b903db80bdc0eae067f0340819640d9206570477821e4061a031b02f38049c023e0457022e81c0c0aba05d50527824cc075d05e783e580974020e0241011c80b6c05a202d7052f807dc056a003b0521825c40bc7080d000bc005c005d05dd83b6824040ece022903b88240c0eca0215045c8207c0f6e0757033f81a040cb206c9032b808ec048e02db047780214010e0aa7001d800f40e0605cb016b80b64024e0535022e8293c075e093302ea811cc14ed05d5843d80c4c17fa0a0e82e5c0ad4179207c304b8416be0562076f03b881db405ee0641014081dac0506074502e080f740f960285012e8041c135605af01bf41706179606aa82d7c1dbc0562077103b680bdc0c82028103b580a140506025d04d580b6c0b5e05c101af80d5c10fa04e70381817260a6a0a3282e0c23bc0a5a074503b781dc404ba09ab03b681b2c0d020659011e80b6c0b6a04710239821dc0eca08bd02e0814cc0f620d0e82e0c1f9c11de056502a48151c0606036d055b8297409f2056d02778247c0b0505b5840f81edc05fa0a5503ed8226c0eca0703010a81b1a0b5f08ef03b5814b40e8a081f03b8826ac0d020659011f80b6c10e60313051e818ec117a0a0f02a3822bc00f207e7022e8159413ca0127029a80b5605c202d481bfc23bc0a5a074503b68207c0ee207b7034081964047602db00428021c154e003d03818226c00ba063b017e811c408e60765010a8293c024e043702148343c11aa015982a48159200bb005d01bf81c6a0213076f017b80ac411de073102dc8043c181a076b03b780bdc11de073102dc8043c05620c0d03b880f74062e081f03db80424116a08b90481824040eca0767010a808a40b5e0359017e811d40b6a0b95026e82a14050602790142809fc0e8a0159022b8117414ce055901f88143a02b3023d0217810d402b205bf854781c0a0b6b07650398819fc0d960681032c81b240cae023d01218091411de0ab101ef80f8c0e0604270218810d4198207d900bd8029c02fe053500f4807dc10b60a7b027781144099604cd051d826240792080701aa81d140c560615041482dfc05060bef004d416be12020903045c822d40ede08ef0398816e4021e02b1060681dc407ba07cb018b81edc04760085004380da405fa047502d782a14050602790142809fc0e8a0159022b8117414ce03df02ac80fc409ba050e80acc1d9c0ee20757033f81a040cb206c9032b8091c05b6042f0218810d419820703013b80b5c006e04cb015a82f240a26015904b8416be0eca073103ab819fc0d960681032c81b240cae023d012280964049a025f01ef80f8c084e042f0218810d40e0607d900bd8029c02fe053500f4807dc10b604ef0265813341476098901e48201c0e8a0829003082902021302b103b781dc405ee08ef0398816e407ba031703db81a040211) (ReplayFast.packedGroup 3 0x5fb0903048081d940ece021b03ec808a40baa00a5037480d840732005903a280a0c033a0135013280b9c0ed202090133c14c414f50059822580c6a00a7000303b681dbc05ee09ab01588308c0ee200590029802e604ba00b903b580a0403b202ae805cc1dbc0a32051b055a81aaa00a702b103b681dbc05ee0771026281ba40f6e0757033f81b240cae023d039880d64072a0399049e8272c108a092f0496802e40ed6028102b980764055e076901268147c062e06ab017e82954156203df05d781f6c0eca0703021a81d14042a081d005280db406ee00a7002981c6c011e022b0133402e60562076f017b81dc4098a))
def a10 : List (Nat × Nat) := [(11,0x11804c00e004001f00c8050010007), (41,0x17107f03f01f00f006103041700b004402180fe0680300140090040), (44,0x25c0c806082fc16e0a905381c409e048), (46,0x1900b70538120052027), (60,0x5e01f00e106c835c19008003e81a0090029), (92,0xbc03e01c20d906402000fe07d03c81a0090035), (132,0x17c07e03201820b805b82d41600a004001fc0ee074038812008003f), (167,0x97032015c071027812007c026), (172,0x7083701b00d7068028013e060), (307,0x4001fa0e106f03601aa060), (362,0x2f80fc04001fc0fa07703a017007e03c), (382,0x2fc17809704b02000fe07e83e01c20d806883201820bf05c02c015808804282000fe07903881a00c004801e00d406002d), (397,0x12e06402dc1520a7038813c09003e), (431,0xbe03f01820b805b82c014008003f81f40ee074036010007e035), (447,0x7e03e01da0dc06c03541880b405282500e8054), (610,0x5e01f00e106c832010007f03e81a0090029), (703,0x5e01f00d806b832018208804001fc0f20740340154090035), (727,0x3841b40d506403041700b7058025010a07d024010007a035), (730,0x9603201880a404a022010a07d038812006a029), (735,0x12c06402b00d804d02400f0060024), (736,0x6c035c1900c105b8220090018), (740,0x5f01f80e106e835410007d03a01c406a02d), (741,0x29c0ce03f81f40f607703901b80cc064028013c0840270110048014004), (746,0x2580c805601b009a04801e00d4060029), (753,0x8c026007001f00c8050010007), (755,0xb883f01c20d706a83441900c206082f410c08003f81dc0e8071028012006a029)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1f02018115408520339050640f8605ee02b104d88043c181a0a0b011d8207c010e00850178823bc13d6041301f5826b405060a8305d78018c055a0a0700ed82e5413e2052d00a880b7409b608950051822fc118603e0826dc23bc078603c10229804d4045a05610267c152c05cd02dd81b2800e413b101518402814cc062a03528029c224405ee0b9304d780ac4112609b10087830341416023b03e68207c010e00850631822dc1176024104778014c132a0aa70065800ec007a09d904f8827041736025d03208067404f20285013f8317c0356086b00a8810bc143d01ab85cd82764048e02db044a8225c0c8a065501da80ec4024e0219016880b5c0a6a02dd02b28151c0b960a0280a8c26b4173608ef04f8814b40356095f04354014e112202f705c9826bc0562089304d88043c181a0a0b011d81f34103e008700428318c116e08b3045d80bc411de09eb04e382e6c18ba09f102968014c05060c9305418018c00c202ad050382e54109a024d00a882254112e0645032a80f0c07820135011680b9c05da054b015a8158408e60971022882764094f004101da40546112209eb0449826c411660151051282edc081308bf046180f9202a309eb0217810c413b200390051822fc118603e28051c281c10d60a7f04b14014e11de02f70158826c4021e0c0d0505827ac138e0b9b062e827c40a5a023b040f8318c18be09ad035f82254112e0645032a8014c04f2027f00518054408ba044b02238193c0456097906248102408e700370166c00d412e1015185cd8282c1362081f016d823bc085e04350326800dc042e02d1016b814d405be02dd02b28157c0a8e02cc8051c09fc04f2065504f58271c17360a0b011d826c4103e0c63017b8091c05e208ef05ca821340146015102b28157c0a8e054b0501808a4059a045d02258111c05d2064f015a825e40fca0b8d062640b361406065503228225c112a0a0b011d826c418c602470178810bc08a2064d001a8172c05d202cd04bc802c414560c4c8166c2aec140d00a384268225413e209eb04e382e6c047609b1040f8318c048a02f1047780b34086a02cf016381174089604470327808ac12f202e902a5815940a5e09ef00518102613b200cd81b280ed20147065503228225c00720035005180f7c1586017b02718051a00a709ad04f8827ac138e0b9b050580bdc1362081f015880bc411de02ad05ca8213400a6015102b28151c0a960a03011480b9c05de0827022580ad4058602c5022e810bc019a045f027582634079e04f7027c81022019b09f104d88033413dd015184f8827ac138e0b9b0505826c4103e02db0477814d40a5e09ef010a80b4c057202b5006680d94085e03e701ef8115c08ba03f301f88136c0aaa050e8066c19540c8a0897044a808ec18c6023d0122819340fb200350053805ec08d6014700a882b0c12f2009a8029c10d4058e045d02258111c05da022b03274000e05620c23000181dbc0eda02f700298033404d20731008680d840ed602810219c07640551026983b78106c082606ab03a280774175d00b98262802e40dd200d3820c81cc2019b0053000181d5c16020b1903b681dbc05ee09ab01588308c11de00cd02c98034c0e62010d021981dac05020c0d015681aac04ca026903b4826f40a62030d0480829ec09de034f01028243c08e308e702a9410ce0ede02f7015880bc4073e07690132815fa073f0593017b81a040cb208ef04de814c412020a7b03b38152c0a92054101148289c179e045b03a2804d4131500e5820a8333c154e07028069c164c0ede02f7033f826ac0d960681032c81b240cae023f011d80ac405e208ef0219810640826041d02dc8116c0dd2074506068207c0f960283064982a0c175e0b39038d8076c167a076904b3822e412020767011482f7a019b05ed00298000c0eda076f017b818440cae0681032c819fc167e09ab03db81d5c0d9606c9011e808ec048e02b1016d8308c11de060b02fa8175c0bee060f0300817440c1a0771055080394021a029f012e8171c05020283013c80a1404fe060302f481dac0b8a0745030481704082a041302088105c019605b103748170c0b9e05a702f281da4103e07cb055380214010e05b70381800ec007a005d044d816a40b5a04710481824040bce05db03b28177c0ece05cd05e780ed4075e02150114815640aba094302ba817e40bfa05cb02f9817c408e60933016b80b640ba605b502798048c023600cd0069807a4062604cb0267816f40b3e0b0b058d8129c0bc20af705908176416060ae5058b82ba414da039f047f80e740b66040302dd81664067f033f02d1411c613560703044d81dac0ee207b703b6823bc08e205ff82f580864042a0a6903b2417ae0ee20757033f81b240cae0247016d80b5c05a202b5016e814d412e2056503e18151c179207668238c26ac0e06089b0477822f40ed6052d02e081dc40eda0681032c808f4024e012305e780ed4075e05eb0297811c40aca05b502a3823ac062605fe82f5c1dc40eda021904a1826ac113608bd03f381dac0a5a0757033f81a040cb206c9032b808f405b6076502ba8312c08e605b50189817ac0aca05470475817fe152a008282f5c0b6c0a6a04db02aa80b640a1e02e1052180cfc06720475840682d7a01cb077103db81dbc05ee0757033f81b2c0d0206c9032b808ec056202f1047781cc40832041301f5810740b7206e903a281f2c07ba0c0d040f80a0c19260a8300428021c0ed2076b054282dac1586071b01b48018c00c20317012c8093404be005101f0825c4042e0223015a80bbc05da054b009a8039405fa047502b2813bc116a04cd01e1823fc0791047583b88091405b60535029780b4c014609b4817ec1edc08ea01468029c000c0eda076f017b826ac05620c2300298271c0e6202fd01b081dac050201d902eec0abc01ba02a881b0c1dbc0a2a051903b48032c0d5500b9805c81dba05fb09c1038182074136e043d04e381cc411de0be102c981dbc05ee0681032c808f4047e02b1017880bf406e1) (ReplayFast.packedGroup 3 0xf86021e0c0d03b58207c0f6e0681032c823bc06e20771062e81da40a5a03e1001d809740c82019d013c809fc0e8a05af02ff40f8611de076f017b80ac4181a076b032c81a0406e20771062e81da40a5a0731000d80ab405060745013b820140a66043101a94014e00060b9301588308c112208930502826bc136201ab017b8043c00a60c0d019cc145c141501ab836b8275200a708910449826c4103e0b9304d7822dc116607cd045d808ec056208ef017b8043c18c60c0d00428021c1416005301f082654154e00cb001d800f413b209f104de82e6c053e025d0141809e4050a027f062f826b4035604110435823cc11ea))
def a11 : List (Nat × Nat) := [(1,0x5c41fc0f807803081820b004402180fe0680300140090040), (41,0x5c41fc0f807803241840c105802180fe0680300140090040), (81,0x3681840c1058027012408e045021810802e), (92,0xbc03e01c20d9064030417208003f81f40d0048), (102,0x5e02d41600ad0550230058025), (105,0x1900c105c82a4090034), (114,0x4a01fa0e106403041720b705801a009004001c00d4052008), (168,0x3841aa0bc05a828013a08c), (213,0xf80610218108078), (308,0x5e01f00d906403041720b504001fc0d0048), (358,0x3901a80cc06402100b40520250110048014006), (366,0x16a0a50430210052025), (382,0xa2035410a06402a012008a042), (412,0x1c20d90648218108056), (415,0xcb835c16e097), (432,0x2f00f807083641ae0c804001a0090035), (463,0xbf03f81fa0e106c035c1aa0c806082c00fe0790388180090040), (496,0x1780b883e01c20d806803201820b8058029012808e046021410007f03c81c40d006002801200800290138094032008), (516,0x1e80bc05c02d4126034), (537,0x17807c036410007903b01a00ae038), (568,0x3f81be0da06b033812e05e), (569,0x1c80d406602100b40520250110048014006), (570,0xb882780bc03e00f806402c00e), (595,0xbc05802b415408c01600a404a005), (615,0x2fc0fe070837c1ae08003f81d80dc03e), (621,0xbf03f81c20d806b83401820b905802bc1540a604702000fe076038818006e02e), (750,0xbc03e010007903b01a00b0035), (757,0x5c41f80e106c035c1aa0d0064028010007f03b81d00e406c03301900c005002400f004e004)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12700f98343c05a20aa903c04041e054e01cf01564026e0f52066b03b9824140d36037103d5801b404ba02f9036e82edc05b600e900858026a01d306f9033581dcc120a069b01b881eac173208ef035d80d2c069a0873043d821e4061a032b045e8127417ca039903cb81f9c033e04ff0181811740aca03b70093807cc05a20219010b80ec40e25009b83d480ac40cd60773048281a6c06e207ab00368097405f202a701568073c0dba0bb705cc81be4037a02db04778032c0f2e046905358127417ca056702418026c06b2031705d8825b414ae089b02b281e0415ba0712804dc2e640f2e046903d4819ac120a069b01b881eac04ba06f9017c80b6c0176009b005fc226c113a0873038980b040f0100bb83cb81ea40f56025d017c821e406ae04e702e481c4a0137069b033581b74176e09050477822f40fce052d01b881eac04ba06f9017c82e640f6e0763034c82bfc0db606690120808f4047202db01cc8296c033e000d018680c4c08ba0127006d802ec0eaa028900928039c017e00e9031982ce416de038703d982cf414ea03b701de82fe411aa080d0214800bc0e2607f103fb8085c014e02d7042c8026a0177036d02c58020a00db069b03b9819ac0dba0bb7048282e640df201bd03d480dc40f5602f9015880b6c11de074101ac80e540732056700ae8041c0062010103aa80ddc06da006d03cf8087c150a027b014380fbc027a0873005d822f2027b079703a081ea40f5602f9052b8348402ce0780805dc1f9c0f2e079f0395820640cd60773048281a6c06e207ab036e82edc0ec60b99036d808fc049202db0477821ec06320311024e8062c09a204bd04568159403e601af027c824340a520781010a8343c027a02d9021a8208c08ba044b005d813f610b20aa4827cc283c09db0a3b022e40fbe0cd60773048281a6c06e207ab036e82edc173207b70477811a4062e0bb1024e8295411320781026881ff406e208ef01f7413460f3e0a1303c64087e0f3e074103b9824140d36066b036e82edc1732025b05ca80964049a0797023480c5c1762021f024e401b60eaa08ef05cc81d0402ba07a9033581dcc120a069b01b881eac05f202b1016d801b4150a058b0146813b4165e087b05f281f9c09a208d10181413b60e8207a903d580be4120a069b03358295c1a42042103c0413460fce087b018882f94141e03e1818180c3e08ba08e3056640a36120a08ef05d8814b400bd006d83a081eac05f207730482819ac04b60b9503cb811a400da049c80aec32540d75010783a081ea40cd60773048281a6c06e207ab017c81b74176e0b9903db80ac418ba0797023480c5c1762049d052a822c411320781008381e7c03ae02a705ca80964049a015c8083c23bc0e8202b103d4819ac0d36037103d580be418ba0797068a80b6c12da027702b081d54020e0b95015380ab4084201d701468117414ce096b047280c1611f608d48083c13b409fa03de8029c000c0f5207a50611819ac0ee60905034d80dc40f5602f9036e82edc173207b703b181a640db606690120808ec056202db04778207c00a606bb064a80d2c069a07410439821ec10f2030d018780c14020e095b012e81904117a049d024b81e5c039e07e70471824ec0f3e0be5024182f2c09fe078d03aa815940512027d00f980534057a01bd01f0814a40f02021506878049c023e0a4f038940f860e82069b03358204411aa045d02148049c0e2602d3801980362057b056b06498330a029b0247016d80834044a02d900a3c215c030d0053800181ea40f4a0c23033581dcc120a069b01b881eac05f206dd05db82e64056202db047780f74021e079702348014c037a014d04ad8097403ae079f029682f94057a089b044e821cc0e26078100a380b06023e0d0f027340af6173207730482829ac07220469033581a6c06e207ab012080b6c11de0d0b045e82ec40626000d040881174024e00d9001981c4c085208d5047580af40ac9014d834d81dcc0cd606dd05db82e64120a02b101b881eac0f5202f901ee81e5c14d6039102348043c0f9607b703b181a64048a0239047781d041a2a031705d8829540fb60781010a8051c0f3e01d7015380aa4172a0259014580f8c09da0a7703aa80f1c09a2017b03108071405fa014d053c4051e0cd60773048281a6c06e207ab03c0808541732089b0389822640fb608ef03cb811a41a2a049d008781f2c103e02f903db81d8c0d3206db0334808ec048a02db05f28120c12da005f03c6815940eaa0535068c805ec15860147012c800dc0842008b022e8015c14fe072a8029c1dcc120a02b103d581ea40f4a02f901ee81e5c14d60469024e824ec021e07cb040f808ec05b608ef066f815ac196a0845048c8245c1262092b002982a9c12b6025d03898075c113603af03cf8049c15da02bd8687807760a5e07808029c1dcc0f2e046903d581edc0ec6023d012280b6c0e82031705d880f8c14aa04eb01ef81f6c113608f703c0814d4086a071302c88085402f602d301688029c02fa02fd042e821641056083b016080af2000702b106118000c117607cd0459822dc1726005303b7819640d0206cb03b6826ac0d5602f70529821b410e2086f03748043c181a076b01f08077400f2036105d781dc40e6207450201c104c138d03e183b780bdc056206e90087830340ed6023b040f8021c010a07b703ab819fc0d02065903648195c047e02db047780f8408060aa70065800ec0e06076904b3814b40ee2029f012e80a0c04f2027f03a28104c09e603b501d780864128605eb00918046c0132071b01ce813e409d609330273413e60a6a0533016c82b1411a90099840f808ec05b6022b04bc825c4189202b5063c8026416d2013704188291a09e708ef022a810a4086e097302b04100e0ede02f7015881ba4021e0c0d040f81d5c0cfe0681032c81b240cae023f011d809140e62041303a280a0c19260baf015682dac158601db05ca8213400a2014703b48259c09d60771029a814bc042e076503ec826d207c3076f017b80ac407c1) (ReplayFast.packedGroup 2 0x79703c68317403b6024f03d580aa412e205930145808940ac2009b8622801b60a9601828029c308c00060773048281a6c0cd606dd05db82e640f4a07a9015880b6c11de037103d580be400a606f90036809740136079f00838042c01f606bb03aa80d2c069a0873043d821e4061a08bd024e8125c07320797049d8134407f604bd025d811740aca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x16783c081dcc120a076303d480914056208ef04de81eac07ba0a770628403ee0ec607b7036d819a40d320a2b0477805740ee6090503d48091c056208bd05d881f9c115e) (ReplayFast.packedGroup 0 0x1af80b381e5c18ba024f03d5830ec12e1))))
def a12 : List (Nat × Nat) := [(1,0x2e20fe07c03c01840c105802180fe0680300140090040), (41,0x5c41fc0f807803601840c105c02c010c0680300140090040), (54,0x29c0e106f835c19c06e028013c08c00e), (76,0x17107f03f01d40e106c035c1aa0d005582a014008003f81f40e807203881b00d0066032018008403a01c00bc05202200e0048014004), (77,0xa705181c20df06b833819206e03301580a004f024010801c006), (93,0xbe03f81f80f807203841b00c405a02a414a08503f01c40a8035), (95,0x2f80fe07e03e01c80d806a831016808d04282000fc07d03a01c40a8035), (116,0xbe03f81c20d806b83041700b0044021810007e03a01c40c004802000d4050018), (125,0x5c41fc0f807083601ae0c105a82c015e0a4046022010a08003f01d40e206803301900c005002400e006e006), (131,0xbc03e010007903a01a00ae038), (158,0x2f80fe07e03e01c80d406483041700b7052025011008503f01d00e2034), (163,0x14e06701ec0dc06b028013c08c00e), (166,0x17107e033810007d03a01c40d605c028013c08c00e), (174,0xfe06c030416a0a004402140fc018), (179,0xb885101fc0f807a03841b00d5066031018209404001f80d806803201800a00480148064018004), (215,0x1780b885302880fe07c03d01c20d806803301880c104a02000fc07903a81b00d006603201800a004f02681200840380148088032012006002800c004), (238,0x1fc0e106e83540fc04c), (326,0x7083601ae0d5064830416e0b5058029012408a04402140c0040), (350,0x4a01f00f0074839815007203501a00cc04201c00dc0600290110048014004), (361,0x13405a01d007803801a80b4052014), (386,0x36817e0b304f027012408a), (391,0xf606082f81700b705a82c014009f04a823c080036), (496,0xf6067030417c0b805b82d41600ae050025411e08a043010006c00e), (513,0x3f41c20c105b82d4160040), (616,0x7f03981ac0ce063830810c07e), (630,0x3681820be05c02d41600a004f0248114040), (633,0x7083681b00d7068030417a0b90568248114060), (636,0x6d03041700b705a82c014009e04e0248114040), (638,0x3e80fc07b03901980c805a02100e8056022)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b902408300410ce086500ca82e5418ad019582408241411de072d00ca80cec0423056500e2c135c0a2101b38477824140a5a07b902408300410ca086701b88138c0aca01a90396806540363097f0006406a610ce0865051d80c5408ba03050533406560a960547023581ee40e7e072d0360819440e5e0679039981cd41812000d010a808a40e2a058b009ec0bbc05ce02b7015c80b14026e003985d2805ea003f081f06118241400060481024e81264125e0865043380dc410be07b90434808ec048e02b10178823bc0ad60c6300428021c108e091f048e80e141272093706008007c05060a830156800e40f2a073703908097c114e03c1045e80efc11fa00c5051d829fc114208d7044f811dc07be062901d3403160a820a3102b2400e6109a028303dc812041802086504338241406e208690477814b4027a019505ca828ec08ba013500d280f7c07ca004101b2800e411f603c9033a81c040c9606fb06168088c018a097080d2c23bc0a5a04e3018a8159414fe054702a5827a40e3d01958477824140a5a048103dc8219c10ca073f038a8097c114e0a73045e80efc14fe0c2900a5c235c17b9013d83dc81204180208670432823bc06760c1705398142c1162071506608054409f1001f8240824140f72086704778007c0eb2068903a580cec182e0a7304f9830940a1a050b020281f9c0e42078302698152c0896022b000a80b9c030a02e904cc809e41076005180cb8064a003f07b9024083004120a049d04338219411de052d05dd800340e5a074703a1819f40ca60a3b022e8003c14ce08fb046a820140a66031505248159407be06ff02a382e54006a003703a480ab40452027905e94003e06ca0039037f4003611de090502968120410ce0865019d8305c0a1a040504588135c09be0a0f02af8201408a203528001c08ec0562023906118000c0f5207a5033582e640dba069b03b982edc001a052302908145c0a3a06bb03cf81e5c003e0115007580be40f56000f024a81d54082a0ccf037c8011c0e25000f83d481aec022a07b703b181a640db60669011d809140562023903a081064082606f903aa8207c0f960c93014580084010a008705b580aac181e002b01b48213400c2024f0007806a4034a07f304b88014414ae0211007dc05ec0f0100eb83d480454019602a903a080a2c08260754800fc14740f2e051703cf814840d760523034d819ac0dba0bb705cc81ea4048202b10124808e411de001f017c80bec0f56045704e382704087a043b03a081c4c021605a500058099401b2032106078012414ae01c503c0806cc029601b0800fc14740f2e051703cf814840d760523048281a6c0cd606dd05db81d8c0d320aff05cc81b6c0cd207a901588092405b608ef006581d04138e07ab01ee8096c18ba06f90542804040776035904e680a1c0eaa039501cc8159c0ad2037701b6818cc027a07b3043980c64062208bd03f38014c115a04f90469802fc167a0b3903e28007c16b201c300d9807cc03d60cf303c0402fe15f20af7057982c6417f2080103ff802ee162200af85f582c7200a707e700cf80f82001b0c23000181dcc120a069b033581b74176e0b9903d281ea4047602b104778014c01f6010d00b3800340f3e0107017c81eac137a079700e980aac05160755020a8333c082e06f9038981aec008f07cb0553400360f520b99007d804340ee60905034d819ac0f4a023f0158808e411de00af037c81054083e0755035d80034137202f9017d81eac0ac209bd0627814f40a56054702a481e5c14fe078d046a8076c0b4a000b039581114181e001d807582a22001b041f035d810540eaa041903b982414173201bd03d48059c021a07a5015880b6c11de02ad006580a2404fa07970234826f4093a0be5005d81eac017e078d02418241411de079704de81eac1732046903b181a640db6066903d280904117a0a5b03f3800340626014d008f8011c01b607c5000e8039c16b1014d83f3823bc137a07ab029681a6c0cd607a50389813cc076a03af010c8293c0a5e056502a482354073a03028023c1edc04820247016d8047c042e00d901688011c0a6a09710112813d2015f0773048281a6c0cd607a503d4808fc11de00af04dc80be405f607ab02b08313c0a7a052b02a38152408220a7f046a81e340eaa01950395402be0ee60905034d82e640f5202b100a6802bc083e039303d581aec14d601a181ee81e5a029b02b103d481dcc120a0b99007d8059c021a0107015381e94103e07b703b181a640db60669011e808ec11de01a1035d8105c0eaa0c9305bb80784029a07db044d8227410e60877038981e04069e049d00198086c09fe00a502b08047c0b2607aa80a6c0ac40f52077304828059c054e069b05cc819ac11de08bd03f380af4029a07aa815ec241411de0593062782e8c0ac2053d02958151c1021014d83b98292c0f6e07a5012280b6c029a046d0231811bc0f02021500f580b4402f60127008f82f340e25014d83b981d8c0db60669034c808ec0f4a081f0649828ac0f5202b1015680a24020e0c45013e81274092e0be505e8824ec0f1a092b015e8053403e601eb00ebc12d40f0101a183b982414149607a9008681a6c0cd6023b0158823bc0f9600cb055381e5c0e2604690535814b4113604f300d080eba02cf08ef0132809740f2e09bd03d5403ee0ee6090503d281ea4047602b1047781d040832041301f58107402ba06f903aa81f2c1506072b010f803ec0f3e01d704fe403ee047606f9047781d0402ba07cb054181cac0f4a081f0043801840ec607b7036d819a40d320c930561802140ee60905066e81ea4056200fb01538076c0f2e0469018b82ec419a60bd1052b81f6c1136084503c08059c04f7021b0389403ee0ec607b7036d819a40d320b6b03a08213401f60050810fc1a6c0cd608ef04dc80be405f607ab00e7c116c035f053d0295829fa01f707a905ca81d8c0f6e06db033481a64158608ef00ae81dcc120a02450158803ec0fb6089d0439821dc0f020be5010d806bc0f19) (ReplayFast.packedGroup 2 0x2b90162804cc007101b38235823bc120a052d03dc812041802081f04328219c06e2086900d980864055a02790142809fc001a072d03a981d1c0e86067d032981b1414760215022e8299c07be0c4b047d813740afa08d50289824a407920151044f8151c1092062f03ed81bfc0e92017b0239808a404fb00a50112c0b2c05d102198477824140a5a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa3b0144c06a407bd021983dc81cfc0e660215010c80a1e0aca04d7029a8144402f60881050d408660e660215033c81cbc0ca206c102a38152c0e6a0229017780b9c056e) (ReplayFast.packedGroup 0 0xd9c1274125e0865043380dc411de052d05dd811ac03660283015680864172a))))
def a13 : List (Nat × Nat) := [(1,0x17107f03e01e00c206082c010c0680300140090040), (6,0x7b03841b00d706a832418a0c105c02dc14c08804381800ac036), (7,0x16c0b505280d8052025), (14,0x12e05701dc0e204f01f00dc05e017), (15,0xb883f81f00f006c035c1920c206082e01600a804402000fe07903881a00c005602a014009004001c00d0052008), (28,0x53019806c02e01680a004d022010807402200f0048014006), (35,0x9402a00d003801a80b4052019), (40,0xa381c80b405602a014c084012), (41,0x7b03381820b805b82d41600ae053828012a08f0450218080036), (87,0xc44593051027004401c), (93,0x326164c1740a204e00e804401c), (95,0x6ee2c983081740a204f0270084022), (98,0x1ec0e106d83601ae0d006302800c0056), (117,0xbc03f81f00c105c82000fc06802c015c0aa019), (125,0x14c07f03300fc06c02e014008800c), (158,0x17e0a603f819808003f81f40ec07503701b00bc050026811008402f0110048014006), (165,0xf407083701b00d706a834014009d04b82340c0054), (166,0x7f03c01c80e106c035c1aa0d006703041720b0052027011e08c04301f80c002c), (179,0x1fc0e106c034018207e03c81d40c0035), (202,0x5f82980fe07e03841b00d706a83301920c506082e01680a9053022010e08003f81d40e206002b014006c034), (208,0x5e01fc0f806a02000fc07d03c81a0052019), (210,0x17e07f03841b00d706a834018a0c105f82d412a09204502000fe076038818007c02e), (212,0xda06a83041700b5058029014009e04a821c080034), (215,0x7e83841ba0c105f82bc12408a), (216,0x2f00f807083601ae0d506483141820b805b829811008704001e40e80680300158070036), (217,0x5f82f81780a604b01fc0f807483981c20d806b83541a00c906303081820b805802a414c0a404f022010e08003f81e40e206803001580a004802000e0068029), (226,0xde06e83601ae0d5063031412c056), (231,0x8003f41c20dd06082f01600af0500248114040), (235,0x7f03b01b80d006202300fc04c), (264,0x7083781b00d706a834018c0c505002580c0056), (268,0xbf05301fc0fc07083601ae0d5068033018c0c505a02c014008804382000fe07603a81c40c0056028011006e034), (271,0xfe07083601a00c105e02c015e08103f01e40e2040), (274,0x2fc0fe04001fc0fa06e02f017407c03d), (317,0x1fc0ac03f01c40da04d), (318,0xbf04b01fc0ac04001fc0fa06e03601780ba03e01800b404800c), (323,0xa603841bc0d806b83541a00cc06303141600a0044021c0d806002b014009a044), (324,0x1e80da06a83041780b805a82c01480a004f021c080034)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e7022580fbe08ba03e781e68103207c3033b02408241410ce0865047780b0406ca0a3b018c80f8206570b9504328219c120a037103dc8096c049a0259036781c840f060709040c8085c06560201000a82af402a602c7061580f8e0fa200a48195c0cec0902090504338219411de02c101b2828ec065603e184028115c08ba035301f28155407e6050a81e9c1bbc04b606f681e4c12040f72073f039681b040e5e0737037180cec0ae6025b01b98302413e602ff054281c540e6a07e70142809fc0456050b02028152c0896018301dec2a24061b0161017dc059400e9013d86118000c10ca0867048280dc40762001f00808043c0902049d024c824bc10be07b9011f80914056202f1047782eec08d6013d018b81b940ea60747010a80bec11060b9701b7822f40e2e07db018640bee0e8e021503628194c0cfa07430372808f4048a02b1047780e64176a035d037f820740fb2017b00bf802a4014a053500f4807dc10b6011d016781594150a0b61017d40ede101a07e305ad404f609020bbb04828127410ce0865043481cb40dc60373060581cd4027a028100cac0a140019013d8396830240e2a022b039f81ccc042a0373033c81cbc0ca206c1023581ee4150a01950100804f2007302c5001c40ec605ee02f303d14007e18460905000181204093a049904978219410ce037103dc80914056202f104778007c183606b9035281ad40762028301568096c172a06b100d282eec08d608830443824f40d5a08bd02b5808540fb60a3500bd81a8c058a0bb881d8c23bc1836066d032381aa40d3a06b504328219c120a0371035c81204093a0499049781ee4047e0247015880bc40d4e033b018b831840ae6025b0156809e4050a027f02858151c0a960cc10632811740452044b022380ba40d4602b5054481f940706018300b08059414560b8d003a80514072b003f01c6c084c16c103178482823bc0a5a02f8800fc308c120a00030240812740932092f04328219c06e2085f015880bc411de001f039d81e8c18ba0791029682eec05f2074f014180ab4172a03870441824f4117a056b03ed80e24062d038783a7823bc120a0791029681cec090207b904338219418020a3b022e804d406ee07250227823ec07ca04e302b28151c0a96078701c2c08cc05cd03778477824140a5a048103dc8219c10ca0a7301b4c29fc1852031505ee40be605f2032381b9801de0702056a800fc0ac4181a0c2300018219410ce090501b8812040f72023f012380bc411de001f00ed83174175e02a7015481d840db2073f03a980984049e0285013f80cec0a16054702a5833040f16045d01148112c088e02e90394820640fca00b500c18216400a30b8d00b04007e05620c0d06118241400060481024e81264125e0865043380dc4047a02430178823bc003e0051037781e540e6e09f7019180a0c055a0b950126801dc06de088301b98221c0e4208bd0160808ac026202ed01ac80b140aca0357046f814fa00ef06ef04fb81cdc09020905042f81ee410ca08ef060082ed40e12007701b480ddc11960541016080d5c11020777045e81f6406010377839b8219c10ca08ef051d8117407ca0135047d80d6411aa044f02b28229c06db08df045e40da611de036502188117407ea03e4803bc1cdc0dde039901ae82ed40f7204810600827dc10ca0867048280dc40f2a085f047780f6c07a6045d009a80d640aca08db01b280d5c00ed036582408241410ce0865047780cec058204f881acc151c0a9609e903c140d5e0aca04b1045e82204069f05110285803ce12a2058c803bc1c24042e081d034481b3c0eb2065f03bb811dc028207d9061f82dc4014a011d01638031c05da00f301158089c00ed032b84828219c10ca0c0904e780aaa06470737037781204120a07b904338219411de074b01b98302406760c1701cc830040e4202c10458828ec09f2022b022b81174100a031901a9815540a16058b01f980ab406430b9501f240c6607a602ab00d8c0a14080d0051815883034120a0481024c8127410ca086701b88217c048a02f1047782eec08d60051014180ab404320b9500d88069411060389045e81f6c062f01a90189c0f7c15620311821880c02035308ef02968138c02b201a880d2c23bc120a052d024081ee410ce0865060080be41476045d009a80692036308ef0482814b4125e048103dc8219c10ca056b049e8300405f20a3b022e82784034b01a501f2823ec11aa044f029982f7414e501a584778138c034a056501158133a00a3046b015883034125e086504338241406e2023f0122823bc00a201b101b78220c06f60373038b822f40e5a075303a381f6c042a030d80bd814d40aca030382a3833040e92045d009c82a220363046b0477824140a5a02b106068219410ce037103dc808f4048a02f101cc806c406ba0bb5017c81d4c0e8e0743033e8194c0d8a06ff010a820740fb200a900bf8029402f6085b008e804a4059e053500f480ab416c20565017dc09e404fe05470520825c40e92080d03f18300a05f30865043381ee409020c01051d823bc182e01b3827c822c402a101b1839680654036100518497815ac0dca0939049e80032003f02b106068308c120a00030240812740932092f04328219c06e207b9011e808fc048e0245017880b6c11de081f03e58007c0ace039101c68300403660795039b80144050602ad012f80be407c603df051d8031407f2095302c640be610be0867047780be411960541016081594065e052901918184c08ed02f98433821941476045d01f3804d411f603f5046a8113c11ae02d18453822f200a3073704328219c120a037103ca81a240eb207b9024083004093a04990497823bc0e960c09019d8305c0e4209f303f3808ac05820a3b027c81174089600b3069080aac11b60851013c80a140aca050d02038152c12aa001501748134c02c202b7002840b060a820565015ec24240a2102ab8477828ec09f2045d046d8112c051704cf02b2406ce0f720481048281264071a0c0101c88159c0365) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x285013f803141476045d01e38151c0a960749011480fd4110208bd03ed802a407f60717053f82284083b0477009f81d1a07f707e500478060c02c20a2b05c680fe60f92000900a282d8a07eb0749036281d0c0f720a73017f81c5c0fce0139005980c34030503c7842f821940aca050b0440822f40fb608df01dec12c40601032b83dc812041802086504338241406e203c9047780cec182e0a7304f9822c4065602810142809fc05820365028581014080e050d051d820140a96044b01e38115c09a60555041780d4c15a206bd037081bb4077a00668195c305c116207b9019d827cc09020a7306008219410ce090501b8823bc150a0b9501e980e64176a035d019581ca40f16022b01f080fce0402) (ReplayFast.packedGroup 1 0x78f074b03a981d0c0cfa0653036280e64176a0573012d80d740dfe0a85040e8085c04f2))))
def a14 : List (Nat × Nat) := [(15,0x2e20fe07c03c01b00d706483081820b8058022010007f03c81a00c00500240100070034), (28,0x14c06601f40f607503601680a004d022010807402200f0048014006), (40,0x3180e406a03301900ac0480238108044006), (59,0xf807803a41c80b7054029c10e068), (121,0x3f81f00f7073034c16c076), (158,0x5c41fc0f807803601ae0d506483081820b805802200fe07903881a00c00500240100068019), (202,0x1c20d806b83541920c506082e016e0a6044021c0fe07903b81800ac036), (210,0x17e07f03d01c20d806b83541920c506082e016a0b0053022010e08003f81d80e206002a010006e034), (212,0x7083601ae0d506803141820b805a82c01480950438180080034), (216,0xb805b82c814c09603f81e40ee036), (217,0x3841b40d506082f01700b705a82c014009e049023c114040), (325,0x2fc0fe07083701b00d7068028010007f03b01b80c003e), (341,0x2fc0fe07083681b00d706803041700b705a82c013c095049022810007f03b01b80c0040), (350,0x6f03741b60d806b831812c056), (352,0x1c20db06c035c1a00c605002580c0056), (360,0x3401600af0500230110087), (380,0x1f00f007483901c20da06b83541920c105c02dc16a0b0044021c0d0040), (381,0xa382980cc036014009c044006), (385,0x4b81c20df06b83041700b605a82c015c0a004902280fe07102000d805e026), (390,0x6302980cc056024011c084036014009c044006), (392,0xcc06082f416a0ac046822810800c), (393,0xf406603041700b5054829012808d045021006800c), (395,0x3e01e00e907203841b00d706a83241820b805b82d416008804381a00c0040), (396,0x2fc0fe07083681b00d706803041700b705a82c014c0a504f025812a09204502000fe0790370180080036), (400,0x5e02e016a0b204a01e40ea034), (401,0x7c03c01d20e405b829c10e068), (405,0x17e0bc053825c12c07f03e01c20d806b83501920c206082e016e0b0053022010e08003f81e40e2068030014009004001b00d0050019), (423,0x3f81f00e606f03601ae0c605b02580ec056), (427,0x3f81f00e607083781b00d7068033418c0c505b02c014008804381d80c0056), (428,0xbf03f81c20df06b835010007f03b01c40a803e), (434,0x3841b00d706483041700b705a82c013c09c04381800ac040), (436,0xf407083681b00d706a83401820bf05a82bc14009704902280c0054), (438,0x3741a00b0050027411c088), (443,0x1e80e106c035c1aa0c906082fc16a0af053021c0c0054), (450,0x17e07f02000fe07602f013c07c02f), (451,0xbf03f81e80f007083601ae0c906283041700b6058029811008704001fc0ec0700300150080034), (454,0x17107201f40e80710340194088024), (458,0x2e20e403e81d00e20680328110052005), (472,0xfc07802040fe079), (475,0xb8814009e03000f8064018008), (478,0x6e831415809c046822810800c), (483,0x5e029c12e09603f01f00e407083601ae0d4068032418c0c506103041700b605a82c01520a6050027812408a044021c10808003f81e40e2068030014009004001b00a0032006), (484,0x2f014e09703f01f00e106c035c1a80c906082e016808804382000fe07903881a00a004801b00d0050019), (489,0x1f80d405401e40ea028), (496,0x2fc0fe07a03841b00d706483041700b705a82c014c0a504f023010e08003f81e40dc06002b010006c034), (497,0x9602b00d803c01800b4048005), (499,0xbe05e82e016e0b5053029412c036), (503,0x6082f81700b705a82c014c0a50500258080036), (505,0x5f81fc0c105c02dc16a0b0053029414009604001fc0ec06e02b813c080036), (508,0x72031410807403601a00ca0550120064018005), (526,0xe406a033018a0c205b02100aa036)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45d01df80f0c0fb6042f02188251c06020bbb0242811ec184d035583e581e64103e074d03ad81b440d1a066104328219c120a037103ce8091405e208ef01158016c01de08bd03ed80594093a0bbb023581de4042a028b80bd814d4058a05650177806ce0a9e020903c240596120a086704328091c05e208ef0243811ec111209e303f282d6c0306080d040780824148605650176814cc0a4e044b01aa813e201df090503dc8219c10ca08ef045882204110a08a5018182724093a04f904978149c0ad60565049c815141595001f80018308c11de001f007781aac027b032f01a6403be003e0c2303988271c0ee2075703b681b24000607b9011f8091c056200ef0087804040dd2074501b980cec072e039905da824c40e060a0104e58207405fe0847049c822d40fce08a7045481014027a071b03b38112c0ed2022b0059815cc00ea050b00b28152c02d7099900c1403be003e0c2303988271c0ee2076d017b8000c10be023d011f808ec048e0243012280ac405e20c5d0606805ac050602ad05ca8093404b201b30145824040ece00ef01fd81ba4172e03ce81fdc207c0f960063004380f3e06de071b01bcc1f94152100ef847780bc40e6209c703b8824040ece0229019e8240c0eca0215011e803bc0dd2039905da80d7415160702819ec10d4058e0bd9022e403be12020767011481cc4138e0771048181d94042a08b503b481d5c0cfe06c9032b81ee410ce0865011e808fc048608ef040f80cf407f603fd060080bfc14de00ef022e80de4026a00610076403be0ed2073103ab819fc0d9206570217810d41476070302938132c0fb200a5001a813bc00fa0b7101e7803bc01da00c784128031a07fb090103b38240c0eca08b503b48271c0ee20757033f81b240cae07b9043382194047a048d04448122c0ae203790217810d4198203c903818149c0fb200a70052811cc14f6008f004a81144078503fb83e5824040ece090303b2822d40ed209c703b881d5c0cfe06c9032b808f4047602f1054180214010e006101bc810bc086a070303ec8029c08e602b5004a80bb407eb013501e140de6117203030178823bc08ae045d02ae804d414fe02e701768202c09960207015c80b14058e04ef05d28290c063a080f04d940a2e0ed2076d047780a2c110608bd01bc81ba4103e07cb01eac018c010d037984458221c0f720379051a81c6c0456013101738152c0a1605110266816320517076904e381dc40eda08ef014581c6c1032022b009880b9c05da054b016180b1c0aca052f03b280da4067a039905da80d740b7d033d838d804c40f72005705f782a441512033d03f38279c0ecd0369838d81db4183e06e88145c23bc0ed2052d03dc8219c10ca08a701458300405fe0a3b01b481172051708ef02968219c10ca0489044481d9c045203c9022e804d41852028a81e4c229c10ce08650477810c419820a3b053f8320a0367076904e381dc40eda07b904338219410d2023d0123823bc067603c9045a822e41206090100d980c0c0eca0767013b808540452052702a08132c0a22050f0277812341116048b020081174085e043501ed81c0c103a07d900538029407aa0a5d01f0c24bc0ad903d583ab819fc0d920657011d81ba40f9605710541811cc0e36009501e140f2610ce08650477814b4027a088301fe822f4131208dd022e405ae05ee0c0d04e381dc418ba074500b580f1e06e6038303748207c065707cb0043405ae0e8a033b03b48271c0ee202f703ab819fc0d92065703dc8219c10ca08ef009e822d411720903048081d940ece0215011480c0c04ee080b02938150409960a7b02878162c055a0b950277820f408ba044b017380bb4040e02bb015c80b14174a052500b5805f2060708ef021880542036708b504338219403660431013b8149c145901b3845c8219c10ca08ef022b8117402a2055d05168283a027b033b03dc8219c10ca08ef0296804f4180202ff051d806ca027b08ef02968219c10ca04890246822140ece08bd04c4808a40a6608dd02b2811740a96044700c1801ee0fca071a800fc000c10ce0865015880bc4184608ef04828120406e2049d024c824bc0762001f003d804f4183606b4809ec219410ce090501b881e8c0e7603b1024081ee4021e0101037981d3c0676031701b983024182e09f303c88300407320725045881e1c0ae6025b011982a1407c202850071c0f54080d007b86118000c10ca0867048280dc40762001f0240812740932092f042f808f4047e0245015880bc411de013d060d81ae40d4a03030358815cc00f60283007f81a7c13ee0145019580d5c06e600e28195c23bc0a8e054b066081abc08ba0319811482672028b06b104cb81ab201c700e306048305c0d4607e70548401ee00060c230477804f4183609050240812740932092f035380c8c184608ef04828000c090202b104328219c06e2013d060d81ae405e20245011e80ec4003e06a5018181ac40ae606a7019d80b0404b6066d032381aa40d3a049d024c824bc10be07b9011f83004182e0a7304f9828ec06ca07e7045881a8c18ca045d0402820640456044b005a82a2400f60119034f82dcc07320145018c811dc0a720352803dc24bc048e007f003d8016c0ad6091f049c8142c0a1a054b0269806140306018f042d8058414560b8d00a280e320607086504338241406e208ef060d81ae407620481024e81264125e0bbb023580c5c0d5a06a7010a80a0c01fe069f01818220c06de08bd035181f6c0456013100bd8260c05cd0303834f8219410ce0371035c81ab4042a08ef029681ee41802039905da828ec06ba06a1022e820740fb2013500bd802940a6a02cb02b28152c05d5013d86118000c10ca0867048280dc40762001f0240812740932092f042f81ee4047a023f012380ac405e208ef008780404027a03c901958220c110e093d05cb822f40ad60a3501b981c5c0e96075302b98096c150a028501818142a0657086504338241406e203c90240812740932092f042f81ee411de0c01019580f1c0dc9) (ReplayFast.packedGroup 3 0x10060f96074d03c781ce40eb606d103468198410ca0867048280dc40f3a07b9015180964008202ff053780cb400560c0f040780c74150103fd84828219c10ca08ef0243811ec111209e3020281f940306020902b2814cc075f05270507401060e9a075b036881a340cc2086504338241406e2079d03cc81ee411de08b1044082214114a08a9018182724080a049d05dd813e40f0a092f03bc8149c0ad6021505e98157c123a0041001a811440aea03af038540d560476086504338241406e203b10158830340f32081f03e58021c11de079d062e81e3c0e9a03cf01568096406a903cf83cc8217c10ca072304538111c117a))
def a15 : List (Nat × Nat) := [(15,0x5c41fc0f807803601ae0c206082e016008803f81e40d00600280120080034), (32,0xa703e01ec0f007083601ac0d506483041700b505802a014c08f044021c0e406e03401980c806002b014009004001b00a404e025), (61,0xc8057013c09000f), (99,0x9902c80e403f01a00cc044012), (113,0xf607a82e016e0b5053029412c036), (119,0x5f81fc0f807803841b00d506483041700b705a82c01500a6047822010e08003f81d80dc0680300120080036), (158,0x6c035c1700a004c822010e018), (162,0x7203501980c50610260108018), (178,0x2e20fe07083601aa0c906383041700b705a82c011c08704001fc0fa07603701980c806002b014008404001800bc0440190090030014008), (181,0x29c14606703180dc05e02b014009e048021009c01c006), (217,0x1c20df06b01fc0be056), (325,0x5f82980fe07083601ac0d5068033014008003f81f40ec07503701b00c0056028013408800c), (385,0x1c20d506082d413a08c), (396,0x2fc0fe05f82000fe076038817809e037), (405,0x9402a00d003801800a404c019), (414,0xbf03f81820b805a82c014008003f81f40ec075037010007a037), (426,0xb883f81f00f007083601ac0c906082e016a0b0054029811008703f81e40ec068030014009004001c00d8052019), (436,0x4a01e00c805702a010007f0340120070037), (444,0x9702b80fe07102780dc05e026), (471,0xe106e83541820bf05b827012408a), (483,0x2500c805b829c10e0710340120070019), (484,0xe106d035c1820bd05a82bc12c087), (487,0xfe07803601ac0d506803241820b805b82d41600a6050022010e07f02b012008002e), (490,0x128054029c0d003801b80c0052008), (496,0x3e01e00e9073032018a068), (506,0xb005782a814c08e03f80fc06e02e), (509,0x25c128064029c10e07f03881a009e04801c00dc052019), (510,0x5381ec0e106c03541920c706082e016e0a604381fc0dc06002b014006c02f), (512,0x14e08c03e01ec0f007083601ac0c906303041700b0054029811008703c81dc0ea07203701a00cc06002b01500a004802000e006c034014809c04a019)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7db002081bb40e92039905da80d740e0e0217014540fe604b2024d01408219410ce090501b8823bc0652072d037180e640302071504538111c117a045d01e18032411ba03ad01e7c23e4087d0181833c81cbc0ca206c1048281ee404560055024e82eec08d60733010a80d540302017b03ed81fa40fa608bd045481cd40402016900c180e4602a6097081aac14d4058a034382b280a96040a0abc802ac121c08f607350020c1f94077100198000804040062010f06118000c10ca0867048280dc40762001f011e808fc048e02b1011c80bc405b608ef0584819840d1a06d103ad81ce40de2074d057b8275c07320bb50579815a406ba070b058c8006404f20285013f80a94091e004103c780cf4088e0723011580154015300a9024e40cf608ba011d81e68102a0153081d03dc802a40fb607e903e8822f416da08a7003a802ca01530217040e8217c0f7208670432821a4014a00a9021a80474011e045d022481104088e0b11057581ebc1646020b003a82824016607ed03f381f8405fe0b1f053780cb40f5a002d0189c2cf400120b3a8105c217c0f720b6d01fc82e2200ab070b010b820740e9a06f1036881a340cc207b90243811ec1112088504f182adc117a072303ed82a240fca00a5003a8060c023a012900ff8081c16f9004183858085c103a074d03ad81b440d1a06610482808f4048e02450178823bc079e022b01fe812741776046b03bc82d840fb2017b0052802a40a6a01e900fb804740596008f0105815920033070b010b820740e9a086504338241406e203b1047782a14172a025b03c780f3c045603128000c308c0006086504338241406e203b1000f80914056202f10477830340f32079d062e81e3c0082028301568093404b2000104418222c117a049d024c82eec0fb604670235824f40ef2056b010a805ec06de02c505dc81c8a0003073906118000c10ca0867048280dc40f3a0799011e8091405e208ef002a800040de2039905da80d740e16081d010b80064093a0bbb023581de4063b07d90167c05ec007302cf005240066042e081d04428278c117a022903ed80cf40149000186118000c10ca0867048280dc40f3a079901218091405e208ef01a180004093a0bbb023581de4042a00190115808a4045a072303c28229c178a04c302638304414de08e702a1812940c3a0344800cc1de40eb606d1034681984120a07b90433800640e4608a705e2822f414de07db00bd814d4058a05650177815440c460344800cc04c417de02ed000c80adc057200388000c1d6c0da2068d03308219410ce090501b881e740f3207b90178823bc090a048704428278c117a022903ed80cf40ae20001009880c740e45034383e581e64103e075b036881a340cc2086504338241406e2079d011d8091405e208ef05418021c0e4600610453822f40fb6031d024e8126417760467023581de40ad6021500bd824dc0a6a02c501df81594026a02ed0175808a40801031d8453824140f7202f104778121408f609e3011480cf400020209809a8022e077e03c304a38309a000302f1017380bb404120207015a80b140aca0a4304b8814cc101e000104d9401560e72086504338241406e2079d03cc808f405e208ef01e78206404560131019e80bb4058602c5002a81bc407320bb501ae81c2c014a07db03ec822f40ef2005b844282eea00ab073903ad81b440d1a066104328219c120a037103ce81ee40476024503e58016c00ae008b0541812741776005502358314c0ef1004184328219c120a037101d880ac4181a079d062e81e3c0e9a0041044580dcc0702049d04ef812620083086504338241406e203b10158830340e9a079d062e81e3c0e72075b036881a340cc20799011e8091c048a02f1016d823bc079e022b0020820640de2039701cc82ed40ad2035d03858085c063a02790142809fc07fa049d05dd811ac0ef207d900bf805ec014a00a9042d814d403d201f7008e80b3c05960565024782d84041702e9010582902063b070b03a68219410ce037103ce823bc055a0b950189c0d54054708bd03ed80a2e014a007d821a80b1c08ba044b01764010610ca0867048280dc4076202b1060681e6411de073903ce831740f1e074d01e7808ac0eb606d103468198410be07b901238091405b6081f002080a2c04f20285013f80ff4093a049905dd8119c08d6039103bc80854054602a70247801f4117a02ff03ed805fc02f6053500f4807dc0aca031303c28150c0686045d01f88299a062707cb03f28111402d20b5b05b0825c4004f002705ab401f60f96075b036881a340cc2085f03dc808fc048e07e70453822a401660785003e82d8417a607d305ab8009c16b502a383bc81f2c0e9a078f039c8219410ce037103ce8217c0f720239047782e54054602590231822f405fe07db053780cb4181e031d01894118e0e9a078f03ad81b440d1a0661042f81ee410ce0865011f8091c11de07e7045882204114a08a7045480c0c080a0785027c8112c0a4e00b302b2801f417a6090f03e982d5c08b7031d027740a2e103e022b0158830340e9a086504338241406e2079d062e81e3c0eb606d1034681984048a02f1047780ab4172a0259002d812741776046b03bc8085406aa08bd03ed80a2a0803054f03c240d560e9a078f04338219411de08b10440822941152030303c2813e40a4e056502af8082402cb090f0173813bc0896083d022e4016e0f960905047781214090e0885045e81f6c183a01648020c1f2c10ca0867048280dc4076202b1060681e64103e08ef039c81e7418ba078f03a680f3c0456075b036881a340cc207b9011d8091c048a0239016d80214010e005b01aa809e4050a03fd024e8126417760467023581de40ad60215049b81004091e0041045e80bfc0fb6033700bf805ec0a6a01e900fb81594088a078502a18131c09f2016d044f811cc0e15044583e580bc40fca020905ad80ba4101a02b905218010e007e0a468020c1e6410ca0867048280dc40f3a0779010a822c400820043001b833840e15) (ReplayFast.packedGroup 3 0x220c10bc08620947018082eec090a047b02bd4100610ca0867048280dc4076203f9012c8093404be0573014081ee411de0819011581004088201e5032f81d640d9e068903a580e64176a035d03848085c00fa00a5051f81f6c0fd207d10047822f412e208a903c18122e0402048980a98060a08830905024e808ac11de035505dd811ac08820bb5023681f6c117a01650241c1d1c08df07d9037f411b608c6046984fc81d1a08c7085f03dc8219411de0165045e80bfc06020315046e80f94089303f1022e4059610ce08650477822c4110208a50181813e40a4e056502af8081402c904418482823bc0dca00ef0375822f4042a0c2e8200c08ac10320487023d82214117a))
def a16 : List (Nat × Nat) := [(0,0x17107f03e01e00d806483081820b805802200fe07903401800a004802000e0068019), (12,0xb883f81f00f006c03241840c105c02c014c08803f81f40f207103401800ac0500240100068019), (19,0x2e208402c811004802100c8030010005), (28,0x2580ac03e81d40d805d01800b404800c), (32,0x14e06701fc0dc057028013c08c02f), (33,0x32816808403a014809404401e00e0048014006), (42,0x5381920c705a021c0fe06e02b814006802f), (45,0x6c035419a0c9047822010e048), (62,0xbf03f81820b805b82d41600a004001fc0fa07603a81b808003d), (69,0x7f03c01cc0ce05f02c015e0a604701fc0e202e), (84,0x193025c12c08c03c01c80d8068032418c0c105c02dc16a0b0056029814008804382000fa07403901c40dc06803301600aa048021010007c03601780b4050024011006402400a), (142,0xf605f02f41700b705a829814a036), (178,0xbf03f81e80e106c03541a00c105c02dc16a0b0053023c10e08003f81d80dc06002b8150080036), (192,0x5f829c14c07f03841b00d506482d01600a0044021c10007f03e81d80ea07203881900c0057028012006802f), (260,0xfe078039819c0b0057829811c07f03880fc06e02e), (261,0x24e0e4062821c0e807203601a80d006602a810804802200c804801800a), (325,0x2fc12c07f03041700b705a82c01580a004001fc0fa07603a81b80d804001800b404800c), (337,0xbf04b01fc0d006082e016e0b505802b014008e04402000fe07d03b01d40dc06c02000c005a024), (338,0x17e07f037c10007f03d01d80ae02f), (359,0x29812c06602b00fa075036014009a04401800b404800c), (393,0x592049022810805500c805402400a), (398,0x14c096033015807d03a81b00a004d02200c005a024), (414,0x7b030417c0b805b82d41600a60528280080036), (417,0x2fc0fe07083701b00d005002000fe07a03b01800ae02f), (426,0xbf03f81c20d806a834014008003f81f40ec07503001740ae02f), (456,0x3901a80c8057027811c084022009002800c004), (487,0x3f017a0b405602ac13803c), (508,0xbf05e029c14c07f03e01c20d806b03241820b805a02c014c08804382000fe07d03c81d40e2068030015c0a004802000d8068028), (512,0x17e0bc053829812c07f03e01e00e106c03581920c105c02c014c08804381fc0fa07903a81c40d006002b814009004001b00d005e028), (544,0x1fc0f007783601aa0c906082f416a0ab046822811008704201b809000c), (546,0xb883f81be08003f81f40dc06602d014009e04201f00c005e02901280880380190090030014006), (548,0xc105e02e016e0b3058028012e040), (557,0x7a03701b00d506902d40a8015), (561,0x17e07f03d01c20d806a83401980c606082e016e0b505802b014c08804382000fe07603701800ae05402000d806800c), (564,0x2980cc05b01f40e205c028011006c00c), (566,0x2fc14c07f03d01c20d806a83401980c606082e016a0b0056029811008704001fc0fa07603881b80c005c02b81500a004402000d806800c), (567,0xb6056013406c00d), (577,0xcc05b02b006c00d), (580,0x14e06701b80ce05e02b814009e00e), (581,0x14e06701fc0dc06702b814009e00e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13500e480b9c045202270111800fe171a01628018c0004003e02b10611823bc0062073b03cc81ad40ae609a503c8400c600020c2300018219410ce090501b880ec4003e023d012280ac405e208ef0018815cc007e022b0114808b413860327017581ac40e42078301a580d3408f604c302a180c1c02f902eb8482823bc138608bd03ed80a0410ce086504d281a8c0d5e047b02618153c0a86049d05dd815341476046b035681174042a04470226829fc02f606a701758227c058a02cb03508041c103a00a5007f81a7c06de03f381ae80e62064f09c304828219c10ca08ef019481a940e2a073501a580d3408f604c302a180c2402fb088700a0c29fc077d003f861180bc405620003000f8219410ce090501b880ec40002003101408091411de003f04418221c111608bd01a681274093207db048d811ac08be0467049e81ab40ad6021501b980dbc02f606a70351814d402620440801fc0ac4184602f100018007c10ca0867048280dc4076200010018815cc0502085f03dc8091411de003f01f98118c0d62072101a580d34064e0bd7045380c1c1112074b045e81274093207db0497805bc0aca04b1018080504020e00ff05da8079202df08ef010280b9c026a045d01df80f0c1476093704a38150c0af5014183ed81a240d9e0759032f811dc0eee030100a080854085e0b75022e8113414fe02ed01738202c056a02c50100805f402de04a303c14118e120a08670432823bc134a06a30453822f408620c2902268110612f605648218c1f6c114e085f04328110207e7028104328219c120a0371042f823bc065206a5010d81c540696034d045380c24111208bd024e82eec0fb604e3018081594040a02e7009a808de08ba007f81d580f0a007f02b101788219410ce090501b880ec40062057301408217c048e02450477800fc026202ed017380adc057202010101808140aca007f011b8041c01fe00ef03588189c0f0601e50183822a408f604c905da822f4093a04ab01f8c1f6c060100ef8477826940a6a052f007780d0e042a06ac811bc0ae4056e0905047780b0c058a00ef035881e0c069608a9023d81324060e08bd024e812ac0233090b029f403be120a07b90477826940a5e069d03548191c0cda0235035681274174a0a14803fc0ca40d4a005504c780d2a007f0819015880bc410ca0867048280dc40762003102b980a040f72023d01238091411de021b01e6808dc020e0bd7048d81a740d5206470336808d4007e049d05dd804640d3e046b035682dcc176a0399010a81f4c0d42046301ae805ec014a04e1016580d0a007f08ef01e682064120a085f0432808fc048e02450178826940d3a06a90323819b4046a049d024c82eec08d60467035680854007e0567003f803bc117a07db00bd814d40aca020501738112c08ba0311821780c4201df07e704408229c02ca00b302be8112c0b1e0404801fc24140f7202450178823bc01de056b045e8211c0fb6017b029a807a403ee0565010280b9c05de012f009b8290c148e003f05b0408de11de03cd01408097c046d03cd83a5826940d4d02378477808dc17ae06b0811bc241411de09a500b280d54117a07db011a812741776046b04fd408d6090e047b002081aba0437072d05eb81a9200630905042f8219411de06b3039c80d2c134a034d018381e3c110e0889044080cb404b6049d045e81d340fb602830156803fc0de20bb501cc80c0407b604b10255811740aca013500d980b9c0452022d000cc131c0f09000186118000c10ca0867048280dc40762001f042f8092c048e0245015880bc411de00010087800c40202001903d181cfc0ea606f703ce80dcc13ae09f702b480a04176a039905428086c0e5208a7022380efc078608bd022e808b4128e07db021880f340af603010206811ec066e049d051d812c40cb9021b84328219c120a0371039f82e540f3a028103a981b640ec2085f03dc823bc04560221024e8086c0f2a02610127808bc117a02ff053780cdc027e04b104508159409f2020504898202c0a8602ef0173807240f16082700a981f94030a0233842b808c6154602be809fc1e5408ee013f03bf408be0ea60881045480fcc0f15021b84828127410ca086701b881c440ea6073f05dd811ac0efe046300d3c086c0fb201a700bd40886090e047b002081e2a003300010080800c4021e0c2300018219410ce090501b880ec4003e024b011e80ac405e20019039d81e640de6074f0140815cc13ae09f702b480dcc150a079105da80e6404be024d012c80d7404420725024880fc4114e0bbb05fa808d408c50221838681e440e9e0799036981d74120a07b9047782054044202a30119808dc045e023103c382e341152047b04f98130c02c60a6f0200c0814039102a384778059405450221816180884157a077b010280fe60a5e0564800cc000402020c2300018219410ce090501b880ec4003e0245015880bc411de001904418222c117a049d024c81f6c127a092f02b580dcc06de074d038b80a040ae60a8503a580d541776046b0234400660002010100878308c0006086504338241406e203b1000f808f4048e0245015880bc40032028102b982a1404be03f90200811b40452022d024b8275c13ee039905da815a4138603f103a582fd40e4103f18482823bc138608bd03ed8217c0f720865043481244177602ff01808231c11960533018a823740aca03e5027781174040a095501f88154c12520c11038b4125e0dca06e1045382f5208db025f02b980a0410ca0867048280dc4076208ef0236807940e96072101cc82ed400fa08a701ae81c24117a081d010b82b4a08db0905024b8275c07320bb501ae81244093a0bbb02358118c0e8e06ff010a81f64103a003902364118e11de0165050d8118a09230905042f8219c10ca08ef044482214092208bd068a81f6c094a03010297813ac096a03db033b81c5a096b086704328283c07dd04a5829980c5409d5049784828217c10ca08ef0372803bc0dc208bd022381f6c0883045d01df811040785) (ReplayFast.packedGroup 3 0xfc0ec4021e03dd060681da40ed6052d0181809dc0e8a0369053f80f2408b900018001808f4056202f10611823bc003e0001039881dac138e077102b981da401fe09a50355403fe138e077102b981da40502076d017b823bc181a0a8500878040404be06e903a280dcc176a039901cb81c0c06b6035d040e8085c13960939019e8111c0896071b011580b9c054602010018c24040ecd0001800f8000c10be07b9043382194049602b101788308c11de090501b880ec40002003103d181d840db206b9039f81e74069609a501a682f5c0502079501988221c1112088103a98233403a60261012781274093208bd064e824bc01fe013f01e980e64096203db02b281174040a))
def a17 : List (Nat × Nat) := [(0,0x2e20fe07c03c01b00c206082e016008803f81e40d00600280120080034), (12,0x7703581a00ca06302380ac04e), (15,0x2f012807e03e01e00e106c03401900c105c02d41600a8050025812408e046022810e07f03e81e40d00600240100052019), (24,0xe1068832009c048), (31,0x3180e406a033019009c0480238108044006), (63,0xbe05e82c015e0ad053023811a02e), (119,0x5382980e106e83601aa0c906082d411008703f81f40e206e02d015c0a004801d00bc03c018), (140,0x3f01ba0d4066032c13805c), (159,0x7e03901a80cc062830810807c), (160,0x3b81b40c105802bc14c09c049023811402e), (183,0xbf03f81e00e9070837c1820b805a82c015e0a604f024811c08a04001fc0ec06e02b810006e02e), (190,0x7703681820b0057827012e092047022810e02e), (211,0x2980d506601d40e2055028013408802d), (269,0xd805c02d014008804380d8068018), (272,0x5381f80c9063821c0fe07c037015c0a002f), (279,0xbf03f81f80c105c02d41600a6052828011e08704001fc0f8076037015c080036), (280,0x3e80f807b03901a80cc06402d0108074022), (281,0x3e80f807b03901980c805a0258108074022), (282,0x5381920c704c021c0fe06e02b814005e018), (283,0x6082f81700b005782b414c0a0047023408002e), (392,0x66030417a0b5046822810800c), (417,0x19809803e81c40da018), (486,0xd806082d816a0a0044015006c018), (504,0x1980ac04e0234114084), (505,0x5c02d41600a90530220050025), (508,0x7083781b00d50680334140060), (512,0x15606f83580fe07602c015c08c016), (536,0x7f03c01b00d5064830417c0b805a82c015e0a60500234110087037012008002e), (544,0x2fc0fe07083701b00d005002000fe07603701800ae03e), (584,0xf407483841b00d5064831c1820b805a82c01580a6052822010e06002a010006c02e), (594,0x7a03841b00d506202d413a054), (602,0x1b40c105c02dc16a0b0053029414009c04b021c080036)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13381df8150c14fd004d809a804c408ba007f039440046005e0c2300018219410ce090501b880ec4111e00010158823bc04ba019d0099800440ae606b105eb81d2a002302b106118000c10ca0867048280dc407620001012e80674005e088f047780be4026602b106118000c10ca0867048280dc407620001012e80674005e088f042f81ee410d202470178823bc09020c610644831ac18e20c77060d81274093206b50353824bc0676032300a280b0405fe09f30539830040fce08b1063281a8c045203090402814e40aca055f02a58060c009a084f014280584080a04070515811440022035301ec80c7a009b054b040280974033a06a70477819040d3e0399055e80b9c056e02b90225804dc148e045d002683304086e036a8184c219c10ca0a0f046a81174038308f70563404ce05620c2300018219410ce090501b880ec40002025d00ce800bc111e085f01238091405e208ef009980a04020e064101578070408d2074f035381b940696034d01848221c1112088101cc81274177608bd027181f6c0602056501d680ea4040a045d027b80b9c0456022d01e081c5a09ef044d04ed81c5a08d3088f0482823bc17ae06b5034f8275c0ace037301cc811a404560229011681a8c09d709c305fa411a611de088f05eb81ad4120a085f0432811a4093a0bbb023581ab4042a04eb045e81f6c02f6053502b28081405ce044b022e813c611ba03ad0180413ae110208a903578080405ce044b020281034094709530664411a60d6a047b0442808d40d46046782238022a0383088f04338219410d208ef060d82614038206b5035383024181606a306328102e045600408099c223c11de0133017cc1d3417ae06b28099c219410ce090501b88223c0f7208ef02408322418d60c71063b8306c0a5a049d024c82eec0d6a06a70356811ac08ce000d019d80be40646021502c58161c13e60c0105398160c18ca06a30114808440a9604f7017380bbc0896012f009b80adc08ba0459056382e940aaa08f700bd8235403d608d90277400be1846000304328219c120a037101d88223c000202b104778042c01960c0d001781e8c0f3a079502408127409320bbb02358119c0efe040b01418067404c602510234804cc04560229011681e2c06f709c300b1404ce0f3a07a303dc808fc05e2013304418221c127a08bd02b5828d406f607290548804c40fca02e703c58152c17e5013383ce81e8c05e201330251812f40a8e054b0173804d4026207290266c022c0997093701df412f60aca04bb826b8144a0947079d04408229c0a1604978394811de0a960a988099c1ee40f3a0c0103bf814b415fa0afb036c81a5c0ec2066703d18217c10ce08650434808fc048e02450178824e40b1a056b04918253c06be0b3b05bc82cf408da0841059981ecc08ee02ff0281815940a6608d505fc820241006013304d4411de0fce08a70394801941521046d83b081a5c0db2066703dc828ac0efe079d04b880584041e046d045e80bfc0fb6050304c0805ea08db06d903dc8229c11520c5b0394411a6090206d9034b81d840cce07a304478217c0f72023f017880cec064602ff053981f9c0e520a8705488206404560131037b8019405da00b501af8118e10b209708205c0ac4076200cb03ca8119c08d6010b060681e74090206d9034b82bf40ec2066703d18223c120a085f03dc8219c10ca0869012380bc411de0753000680cec0646058b02c48161c05fe0a7304f982a140ad607e7039481e2c04c60251011582cdc165607b301af82cec167a040b02a5807fc040e056502998322a081702e7055e80614025e0137041d80ff6191603db84028291a06bf07c9000381f4c16ae0bf1007fc01340731002f86118000c10ca0867048280dc4076202b100008042c181a00cb012e80674150a02790142809fc01fe078f03cc82c240eb6074d057b82bcc1632002f0115808a4045a072304e18065e088e019381be80efa005f06610433821940d1a0b3f03a681d6c0da20799048280dc4111e07b904348091c048a02f1016d823bc0326049d024c82eec08d6046703bc80c8c042a035f00cb81594036602e9015b80ae4056a03c900b0800bc11a608cb04688150c1622078505758060c0f5e07e903f182c8c02f60327858f807dc1635002f83bc808540e9a075b036881a340cc207b9011e80914047202eb019380bfc0fea07f703fc81fbc14de03370196805ec005e0b5f00fb8001c148d03c9851582e340663004b05b040c9e0ef2021503a681ee410ce08650175822f405fe07db019b805ec0596030705078227c0e1600a5011180124073206f08183c219c10ca045d020582374162902eb8452822a40aa5019783bc823bc09e2053302938343c141e0439022e4064e0e9a0889044580ff4080a04470391403fe111e090503dc8219c048e02f1047781204018a049d024c824bc01fe079103ac81d2c0676050b02868151c0a960783011480c8c14e60193000a8065c02c1019383a581a240eb2040502038112c12aa02e9026980adc032500ff84478241409020499024e823bc018a000d03a781204120a00ff0115808a4045a09c30151c1d2402c705470261403fe11de02db04828223c09020bbb03a3808541896049d023581264125e07b9043382194047a023b012280bc4003e00ff038b822f40fb6017b029a815940a8e0163049e80dbc0ad5016383ed81c5c02c605670045829fc089a089f017481bfc05960223040e80e64044f004900524088e103e099080b1c1b140dca081f03e58021c132a0c37003940036125e088f019180032003f085f03dc8091c048a02db03a1819f40ca606c503a380854189600ff045e81f6c02fe017b029a815940a8e074903f28060c02d20161051582e340f920007000f403fe0d8a0653033e81d0c10be07b9012381f9c1152074900c18061402d20161051582e340f92000703e98007e00960b568000c000c10ce08650434808ec05620c23047780004117608b3045b8223c17260a53043f80dc40e6206ab03748007c0ee1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x33b01e381014088e071b011580134116a0903048081d940ece021503f28046c11760123824680bfa02370247016d8060c030e02df0103807fc02d202d7016c8048c02360c7b00bb8291c108a03308026c23bc0ed6052d03b881d5c0cfe06c9032b81ee410ce0865012380bc4088e044b050781c6c189208050299820640aca054702a581d9c05d207e500c180adc0572048d00b0828ac171a0b8503e4821140426080d01e4800be0f7a0b5a8008c00040006085f043382194056202f10611823bc120a088f01b880ec4005e001103d181ae40696034d060d82f5c110e0889044081e740ea6049d045e80a04033a07db046b809940f2a04e305dd8159406020205002680b9c04560229011681ca40f16) (ReplayFast.packedGroup 0 0x13604fe))))
def a18 : List (Nat × Nat) := [(0,0x17107f03e01e00d806103041700b003f81e40d00600280120080034), (6,0x1f00f607803a41c20d806b83541920c506082e016e08703401800ac036), (8,0x17107f03e01e00d806483081820b805801fc0f20680300140090040), (15,0xb883f01c20d806b83541a00cc06302d81600a0044021c10007f03e81dc0e807203881b80cc06002b014009004401b00d405e019), (23,0xb8814008a0300100038010005), (38,0xb884a01fc0fc07b03841b00d706a83201820b805b821c10007f03e81e40ee07403901c40d006002b014009004201c00d806a02200c8048014006), (127,0xb805802a414c08801a80a004a005), (141,0xb883f019c08003f81f40ee07403901b80d8068033014009e04d023010806a0220090038014006), (145,0x6b829812c08e044021c08e006), (153,0xee070837c19e0c105802bc14c09c049023811402e), (177,0x7703841ae0d0067831811c04e), (201,0x7702f816e0b0057823810e02e), (203,0x77030416e0b0057823810e02e), (224,0x6b82f817a0bb05c02dc14c036), (273,0x12c05601c40d803c01a80b405200c), (275,0x12c05602940d803c01a80c005a00c), (337,0xee070835c1a00c605b023809c036), (373,0x3f81be0da06b023c10e05e), (387,0x1ec0da06082f81700b7058029814009e046821c080036), (388,0xda06b83041700b7058029814009e04e021c080036), (403,0x2de15f413c09c03e817409a01e), (408,0x17107201d00d8068032811006a005), (431,0xb882e01600a9053022010804d02200d4032005), (445,0xee070835c1a00cf063021c09c02e), (484,0xb8851c1c807403901b00d406803301100840350110048014006), (493,0x13a05a02100e804401e009002800c004), (510,0x6ee2c9830814405a02100e804401e009002800c004), (517,0x14e06701fc0e2057028013c08c02f), (561,0x1ec0e40660320108056022009002800c004), (563,0xfe078039819c0c105b82c015e0a604701fc0e202e), (566,0x5382980fc07b83841b00d5068033018c0b0053028011008703e01c80e206e03301900c00560280120088004), (571,0x5f81fc0e106f835c10007f03b01b806e02f), (587,0x17e07f03f01c20df06b82b810007f03e01d80dc037), (593,0x7f03e01ee0e606b02cc0fe057), (605,0xf606f03741b00d706a831818a056), (606,0x7b03841bc0d806b83541a00c606282800c0056), (613,0x74839c17c0b0057829811c02e), (614,0x7f03c01d20ce05f02c015e0a604701fc0e202e), (629,0xee06082dc1600af054821c09c02e), (632,0x33017a0a5046822810800c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x205017881e8405ea02e9015c80adc0526028f03be808540ea2032303af81a4c0daa0665042f81ee410ca024503c48063c117a02ff03ed829bc066e017b02a9807dc058a08cb018080694088e045d021780eac0e7a03c301e281f94126e047502b580d7c148d01a5817880bd405d202b5015c80adc0ebe0693036a81994047e0727040c81f94034a0a8880c7c1e24040a02f1017a80ba4056a02b9015b80a4c051e077d010a81d7c0d2606d5033281ee4047e0247012281f9c114a08a7053881c9c10320a8900c7805ec03ee02c500d2c11d414820b7d05b08111400e9018f83f982d7c1749012f810281df40ea2075f034981b540cca085f03dc8219c10ca02450178823bc05de02e7015b80ae4056a02b3022581174023e0881019b822f40fb608dd0180805ec0852042f01d5807dc058a08d5039e8150c0f12012f00b8c0f0c0e4d012f812380104026e0153016c4047e080a040d049c8128a01f3077d0432823bc0a6a05330293805ec0fb608bd044082294074900db83d081214090e047b04428222c0f12022900208119c0e4d00458008800040f420c2300018219410ce076f048280dc40f4e02f504478217c048e02f1047781204093a049900d2824bc008a0297006d8013401ea08bd0258815940a96050701738039c02620726807ac0a5c114e08a9039381e2402620a9a806dc0a5c0ede0905024080694111e049d04328219c06e207a7017a8091411de052d05dd811ac0efa0215006d822f40fb6017b029a815940a8e054b02a480a240f1100db814b8229411520789010080a22008b092f03d082414090201a504328219c06e207a7017a8223c10be07b9047781d440676032304f98039c18020789039380804008201c701738112c08ba040502828159411c203090293814a400990011800081e841846000304328219c0ede090501b881e9c05ea088f042f81ee40482023d011f80bc405b608ef03cd81204093a049904978069400220793002681194025e0171039e803e404de000b00ba8151c0a96054902a08011401ea0295014880ba4056a00db0453822f413ba00e703ed81c3c110e011f010b8088c01b206f50093c0124073100e783dc829cc178a0bda806dc1e240e7a079b03b781d7c0d2606d5033280904047e0247039381f941512018300738311401b602c901e4401160e7a02f5044781d7c0d2606d5033281ee410ce0865017780b9c057202b5009a804c408ba072700938229c01b208bd04ee81f6c1142070f046a82074042e00a7002282e9a02eb07a103cd80694125e07a7017a8219c10ca086902b2812c40a52053900f9812bc095208bd063c81f9c110208a50453822a40a22050b046a81c9c12a2029b049c82064026202ed02bb824a4016a02bb01d1815ba02e3076f04828223c0f360481024e81194034a049904978219410ce037103d380bd40f72023f012380bc411de018f02a38152c0a820cc1022e804d405ce02e9014a80a44056e02b500b8822f411020883014e405c60f12075f033282284095604b3053f81c9c0fca0a8900c1806141332017500b840a760f12076f03cd81204111e075f036a81ee4047e0247053980bfc0e4e07e705448060c00ae0999037a80e64171a035d013580e32031f048104478241411de05650258814e4117a088104528142c06ca029b049c80d5a025f0003042f800041846076f04828223c0f360481024e81264125e004d03c981e84034a0865043380dc40f4e075f03dc808f4047e02470178823bc0ea2033b019180b0413e60c170600829cc0f1207e7018481c9c0a72056502a58060c0556073d00978162c109e050d02038311412aa04d301508063c0539012f840c8201405ea075f034981b540cca02e701778112c025e0137015b81174148e0127021b81c3c05f30217016fc1f44153902ab8477814e40aca054b017a828ec08ba0a63022580aac151202e902c582144133202b3015080a72009b079304cb81df2002307a103b7824140f36048100d28223c0932049d04978219410ce037103d380bd40ebe0693036a819940f720247012280bc411de052d05dd811ac0efa0215000880134050e054702a5815240f120289007a80a54052202e9015b80ae4056a014500bd807dc058a03c900b08060c0fc602d9852080cc4148d028983be81d7c0d2606d503328217c0f720867043280bc405de02e7015b80ae4026a013100a2811740e4e08a7045e8099611ba0a1680d2c08ac0452022d01bd81e22009b088f03cd824bc0e7a031703be800440f42086504338241406e207a7010a811ac11de052d024080bd40ebe0693036a819940f72023d011f8091405e202db002680a6c01ea02950148812f40a8e054b02a4833040f1202e9022b81174056e02b9015a81554028a017b00fb80b2c034a0887049e814340ad604df026e8081e071203de80d2c1cf40f36088f03af81a4c0daa0665042f81ee410ce086500c382204117a01a5053f80c541492070f040e8029408e601ff81f981bd2034b0727022782a2411920057018082ed40de90187824081ee414e6050d02278137c09ba0177847d80f92028b07f305fd82e92009b02f504328219c120a03710477805140b0204e1021080132028b08ef0482814b4125e0481043382194028a0887049e808440ad60549066080e24051101458477824140a5a0481044781ee410ce0865060080694147604e50026c11740aca013502674004608d608ef048281e6c0a5a092f024081e8410ca086701b881e9c05ea088f03af81a4c0daa0665042f81ee405e20751019d80c8c001a03170539808441802058b02c481cf40e4e054b0184815ac045602ef040280d7c05ce02b7015c804dc148d000180018219c10ca02b101788308c11de0001000881db405ee004d035582234069a0bd7019781d140ed6028300ce8099404ba076903b88164c06e2053105f08240414f6013503b38081413d1004d817b81d5c0cfe06c9032b81ee4047602b101788042c01960c0d03b481dac073e0771012e80674150a0745013c80a140099) (ReplayFast.packedGroup 2 0x543048780c0403d60789021c810bc02d202d7039e809b404e6097102778001c14c1018f83d080bd40ea2032303be80854025e0293014780a64040a075f034981b540cca07b9043382194047a02450178823bc05d202b500c7822a40a86054d045e80c1c0fb60a0f0223805ec113e0727016581c3c103200a5023981bd40732004901ae81cf2031f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x693036a8199410be07b9012280b6c11de077d00268085408d600f902b2804bc0532028f01498063c05c2044b022e8047c110203370196822f40fb60307046e805ec02fe) (ReplayFast.packedGroup 0 0xf))))
def a19 : List (Nat × Nat) := [(0,0xb883f81f00f006c03081820b805801fc0f20680300140090040), (3,0x5c41fc0fc07c03c01d20e407083601ac0d0066032418c0c506103041700b7058029812408a044021c10007f03e81e00e206e03401800ae050021010006c019), (8,0x17107f03e01e00d806103041700b003f81a00c00560280120080019), (34,0x17107f03e01e00d806b83081820b805801fc0d00600280120080019), (38,0x7c03901a80cc0628308108078), (109,0x29c0fe07c03c01920c706082dc16008703f81e00ae050), (115,0x1f00f007483901920c6057825810e068), (122,0x5f81fc0f8047821c10007f03c01b80ae037), (143,0x7f03e01d20d605f02e016e0a604b01fc0ae036), (147,0xb805802a414c08801a80b4050025), (162,0x5c413c07f02d013c09a04201d00dc0440190090034014006), (184,0x7c02f81600aa05302380f002e), (186,0x5f82f812e07f03f01f00f007483841bc0d8068033418c0c506102c014008804381fc0f007403001580aa037), (187,0x7a02fc1780bb05c02d4128034), (195,0x3f81ec0d806b83541920c505f82f01700b605a829813c096043815807c034), (210,0x17107f03e01c80df057029813c07f03e81e00e807203881b80d806803301780a004f02200f806c01c00c8058018006), (255,0xf805c02d41600a604401e0050025), (259,0xf407482f01700b5054829c128034), (306,0x1b40cc06082f413c092046822810800c), (364,0x5c41c807403901b00d4068033016808804201d00d404401e00e0048014006), (367,0x9602b00d803c01a80c005a005), (380,0x12c05601f40e203c01a80c005a005)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37301c180e04064608bd008781c9c0dea091703ed8117408b2081903e5815e40aae0087008281cf4085e043503878085c184201c305f0833e419fa01c983f282d6a038704c303c4401f60f4202f5012381e6c0ea200db035b8223c10be07b904338219410d202390178801f4117a02ff053780cdc021e045d008481cf400160c0f008281bd40ad2039901d68012606d6004903874042608ba07db011e80424085e0435037a81c3c0732081d010b82b02021f044b022380b9c0402020503c48132409860945049b815e2021306b703e58207c0fb60ad7057d81d7c0d2606d50332808f408ba08dd051d810bc086a0427040581c3c042e00a50053800d4006e0b3b059e802fc0f6607b5005581c9c078603bf004a80e84126e0b33059882cd4123200dd842182cda0157023d0053808e4011a0cfd05ad800b40fc200050523401f60ea2079b0440822a4023e010903c44011610ce08650434808f4056202f1047780114050201d900558195c0d92076d033f81d5c05ee02af0154803740e6209c703b8813140ae60259037481da414a6051f035582ebc0e8a037301cc80e5c176a035b01ae81c0c0ada081d010b8211c1272033d02258111c0e36022b003e80b9c05da00a50101804060faa0a428055c0764050208650158824140a420517028e8070c020200ab00e6807c405ee022b0114808b406160a8501548270c0392010f03a980f4c17ea072880e6c0a0405e60573054681e440e96010f0115808a4045a01e5027581c820203010105d782a3405ee01f080e1c0ac40d6a06b1017b83294061601c88055c14740a2e052104478241403b20281043280ac4015601c300f880bdc06160a85015480724021e075300b780f4a038702810179815cc151a074b00878079402df037301cb402ae0a3a051702908223c120a01d9014081ee410ca024b011e80ac405e208ef0249805bc03e202f700ea80c2c150a02a900878070c0392075301b980bfc14de00aa80e4c23bc03d500ab828b8147405ee01c3044780e640f7202ff04fb8241411de08bd03ed81484061601d901408217c10ce086503b081b640ea60795019480cdc04c2024f05da80d740e22081d00f98072405de02e700e68209c1072044b00c68117408b2033d046e828ec086a055b02ab83324129e03010052802ac14320855024f80afc182a078a80f9c1f6c10be0867043280804040a078b026181324128a057902238117411ba0c19051d407c60f46079104e381cec0217010b02d24075611060281043280ac405e208ef017b80c2c0552010f00e180e6403aa01eb84e3826dc17c2043b01384075611060281011780ca20387025500dbc271c0ded016f814080bcc156a0573054682a140e6e079103a58043c00fa01e501b980e64176a035d038482074042e00a503ed822f4110208a9008f81e0c0213044b054d401160f7208670432821a4056202db0477801140cae06c903b6819fc0eae076b017b814640a2a051b01b081aac0ed2073105d78271c0e8a0771019d8131404b606e905428294c06e6039701cc809e4050a027f008482ed406b6035d055b81c0c1402071b040e8085c05fe022b03f38001a008b07b9011e80ac405b608ef04828223c0a460521028b814740f320661034681b440eb606b303c780bdc175e00cb03a681ce4138e039b03ce8079404b6037301cb827dc07320569054282ed40926035d013c80a1404fe048f038580cf4103a0217022381c8c0456000703f481f9c0fca00a503c2800460256045702ab82fca000f023f005a802cc011e007505b682e2402860b608000c000c10be086704328091405e20c230477800040f42076f04828223c06e207a7000381adc13a6034b060d82f5c110e0889044081e6c0ea2049d024c822f4125e016f046b804bc045602290116815940e4e013303c44001e00020c2300018219410ce076f048280dc40f4e088f03d08217c10d20245047780044008a00070010806dc04560229011681c9c0f1209c3023d8130c0a86054d045e81274093204c703ed824bc095600e703be80134110e0215023580efc07820c1100bf829fc088e0443044f80d140c4a03a680dbc001c0022000103d08308c00060865043381dbc120a037103d380bd4111e0247012280bc401f2049d024c805be111e0905047781e8410ca086701b881e9c05ea00f5045e80a5c10be092f009781594040a02e7009a804c408ba0727046e8039c110e08e701e1805bc11f203ab01ba81cf2025f07db025881df4009a021505e1403e601ea029703d081214090e047b044581e24040200410173808240e4d00078022800440006000103b78223c1846090503d08091c0ea200db024e81264125e03230003808ac0452022d03938270c17a9000783a8824bc06460247006d81e8410ca0867048280dc40f4e02f5044781ee40496023d017880b6c11de0007022f811940f2601d5007c81594040a012f014c807ac117a02ff04ee82284095604b3053780cdc0e1e021700e18150c036e02e1022581174025600bc80e1c219c10ca0a0f0183406de05e207a1017a80ba4056a02b9015b81e4c0ebe0693036a819940f1201b703938111c099901b7814980a3c03aa02470124801040fca01c3023a80614036e01b480f5c0a4c051e0299010281e4c03aa075103af81a4c0daa066503dc8091c049202f103f382204114a08a7045480bac080a072703c48202c1222044b0020829c4030a02e900e1811d4057202b500da807ac036f01f104ab406d6036e01b501358071e001209708097c08140ea2032303d081e9c05ea088f048281ee410ce0865047780bbc05ce02b501598112c08ba011f053782204066e01c9045e827740fb608dd038782074042e012b0052804bc0a860307051d824e40e7a018f82b58088c024d012f83d381c3c0256075f034981b540cca078902a98054c11a6047300ff810fa01f3088f04828219c10ca08ef0258814a40a7208bd050782204023d000783a8824bc06460247006d81e8410ca0867048280dc40f4e02f5044781d7c000d) (ReplayFast.packedGroup 2 0x857041d80aec057202b30225804dc08ba0459020281034164e055b02ab823dc12a60ae502c782cdc15d20915048e82cc414da004d03da82c5c0f660af1057a82c340942010f850c8063409a9007d83d080bd4048e051703cd81d4401b6051d03c9814840d6e05230447824140ebe0693036a819940f72023d011d80bc405b608ef003e8220c06fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x70f04058085c177e00aa80c6c1d440f26079b03328219c10ca0693059f82b8c0ebe0ad7036a8217c10d208ef03f382204114a08a7045481c9c0f12020100c280bbc05ce) (ReplayFast.packedGroup 0 0x157075f034981b540cca023d0217810d41476))))
def a20 : List (Nat × Nat) := [(0,0x5c41fc0f807803601840c105c02c00fe0680300140090040), (3,0xb8839015c0a603a01c80dc06c03401980aa04201f00d806002f01680a00480220090038014006), (8,0x7f03c01cc0e106c834019e0c606082e01600ae05002380fa06e027010007a02d), (34,0xb883f81f00f007083641840c105c02c010e07f03c81a0090040), (36,0xf807202d01580a505102100f0035), (62,0x2e20fe07c03c01d20e106c83241840c105c02c010e07f03e81e00ec06e0340140080036), (85,0x5c41f00c105e82d413c09804902280fa07803881600aa05001800bc05201900b0030010006), (110,0x3b51d041e4067), (124,0xbf05381fc0f8078032418e0b004382000fe078037015c0a0037), (128,0x3f81f40f6066032010805a02200f004801a00a), (132,0x17107c03a41840c105f02e016a0b0053028814009e04c024811c08d045022010807d03c01c40b0055028010002c006), (133,0xbc03e00f2076034015406a019), (135,0x7d03c81bc0dc06d83581a80ca06102480ae055), (151,0x14c07c03901ba0c9062830811a08403e81e00e2050), (183,0x7402e016e0b0054822010e028), (198,0x17e0a703f81f00e106c83581a80c506103041700b0053023c10e08003f81f40f00760370140080036), (199,0x4b01f00f007483981c80b805802b014c08803881b00d003c01a80b404a00c), (218,0x15406a01f40e406a03301700b0055029011008402200c8048014006), (219,0xe106082e016a0b005401f0080028), (225,0x7c03b81bc0d006302380f004e), (227,0x3901a80cc06402a810804401900a8048014006), (228,0xb8814009e0300178080018008), (248,0x5e01f00f007083501820b805801f00f207603801a0080019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc630541815ac1776006103918270c0e32071d049c8142c0a9600288015c0bdc0562002b0053c0a04053e008f0052c02340059008f808a830320057088f0482822140932049d0497822a4110207e703dc8219c10ca002b00478024c0d4e041f03724024e082a0417034f4023e011a002d012e80bdc0476024701588207c022603930631815ac108e093904ad81904132a0279004781d0c0cfa065303a681d241456050b00b0801b2011f08ef02088105c0d520647033681acc0d5e0b7705158313c03c20161063a40236083604130353400b60d4a04170396400ae115208a704428220c110208b103f38223c120a02f703dc8219c10ca023f011d8091c056208ef008a831740056003504de801f4005a0089807081bc200fb0419020981b92006b074b020a81bba005b088f0482822140932049d0497822a4114e088103f380bdc0f7202b1047780844137a0bbb02358152c005a04150396830d40e2e06df013c809fc003d002d817b8091c056206e70324819c40d7a06e303768019c0ad606eb012e81b7c030a0847010a805a404f203c90622400ae05ee0115062e824140932049d04978207c12ce07cb01c98318c010a056b0423824e40056041301f581d0c0cfa065303a681d2c0e92000f028582eec0a96074700c180854188a0a2b001a8293c0dfd002b848281264093a092f01c9815ac12720847008a8207c0f96008700428318c05ee0c5d0477800ac04f2002d033081a340eb6078f03c281ce417760995001d82f4c0ef1002d840f824140932039306318142c0a1a054b00168197c0eb20689039b80054009f0995001ec28ac1889002d840f824140932039300428318c093a092f047782eec09ae055f022a800b4154e0995001d800f4006e0775038380116042a0a4e801bc060c030a082d062281f3c14560b8d00b481a0a005b06510397819e40e6a073300c180614042a01690622811cc14560b8d037e8013c149d002b808a83174120a049d014f82a140e720737039781cd4049a0259025e82eec0a9607330014c060c030a01690002c2e341889000180018219c10ca0c23047780004008a07a103b782414111e00050115808a4045a078904e1811ec098608bd02ab8150c0043054d050e8115c001308dd046a40016184600030000801140ede051d03c98145c0f360521035b8148c111e090503d08217c047a023f0123808e405e208ef001480a5c092a073d04e381e9c05ea00f5007c822f40fb60005037a827dc00120b9701b781c9c026201f28004c1bd40f3606b7001081ee410ce02ff01cc82ed406ba070f040e8085c014a012b022e80ffc11ca03448002c1e6c0d6e0021014b808ec0486081f03e5803f4000a0063004380dcc06de0bef0393400160d6e023903e581e6c004200fd001582034181e0005000481dbc111e08bd03d380bd4092a073d014b81d7c0d2606d5033281ee410ce086504348090c05b602ff001680d1417de08cf047281c9c0786045d01df80eac128e03a7021a81c3c012602170019c33e4148d002d83b78223c0f7202ff045e8217c10ce0865043480ffc066e00368014c308c00060001002281dbc0a3a0793028b81e6c0a4206b702918223c120a075f034981b540cca07a1042f8219c10ca0869011f8091c11de0751001681e9c0b2609c704db8270417c2073d021e810ec0e1e044b02238283c103a07270405814ac0ac6054303c4801040fca0a8900a9802d40706008d00478002c0dea009501cc815a41471000b800580904047207cb0082800cc096e0029006c8203c04ea0075812b82902005b0247002281dbc0a2e079b03a88036c0a3a0793029081adc0a46088f048281e840f72023d011f808ec11de007d014780a4c005a088301be80dcc07060381045e81c9c0dea07db040c81f2c01120087008281cf400960457022e8155c08960a8900f54012e1032075f034981b540cca042f021a81c3c042e04730024c023c014d002d814980a3c053201d103d080bd4048e076f03a88036c0d6e088f03af81a4c0daa0665042f81ee410ce08650434808f4047202f10104822f405fe07db053780cdc021206f5004a815a40732004902258111c05d20727015b80ae4056a0819001681cf4176a035d03878085c014a02c700948001c0fd607ed03f0800ac170201168016c2064047e023900058012c00ea00b3050481fb40059004b800582db4171207c900258050c16ad004983a88217c10d2045d019e80eb40092073c8084c22f40d6e076f011c807340e7a022f001bc00dc0212049a8117c0bd40d6e075f034981b540cca02f102258111c05d20727015b80ae4056a01ff0109c203419dd0209814980a3c053201d1017a81d440d6e088f03af81a4c0daa066503dc808fc048e02f103f382204114a08a70454810140e4e078902258206414e20185005980ba408ea0857041d80ae403fe06f5003a80e6416da0b8900278050c04d6021305b0815a4012901ff811c81f2c0156018d840780014005900ab852382904108a0143013580e5200fb004503d080bd4048e076f028b81e6c0ea200db028e81e4c0a4206b704478241410be07b90432808fc05e208ef003e8126c0156088301be80dcc07060381045e81c9c031a044b00f9c0b9c1512020500f5c1e2403b30c0500e1406360dea023b040c81f2c010e0105039e8271c0fb602f503af81a4c0daa0665011e80b6c11de045d022c82374085e043502ab81c3c060202170610812ac19f20cfd05ad81f94099207888055c1e8405ea0247028b81e6c0ea200db028e81e4c0a4206b702918223c120a085f03dc8219c10ca08690178823bc031a08bd017f829bc066e0095001b8112c088e02e70100808140f1201c30264812ac128a004d048a815e2006f0037022e40256072e06f4801bc23740fb606b7056b82bec0ebe0693036a81994047a0239040f807340e7a042f021a8109c0156070f018081c9c07860217023080efc128e00a50053800dc006a0095059982cec0f6601d5805f82cf2039b000b00828303a015706b703e58207c0155) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7301068228c0fca011b03bc400a6111e0905017b808fc04760247012280ac405e208ef0453822a400560283008180a7c151a02ad00dc800a4011e00b5009880b9c05da02010101807f4040a02b903c181cd401de05648014c0a0c05ee0103015680964049a0a8d00dc80a7c120a088f044281274114e088103f3823bc005201e1005a804c4152202ed04098015c00ca02b5003082e44083e06a8805ac1a8c083607148014c0a0c05ee0103015680964049a0a8d00dc80a7c120a088f044281274114e08810477800a400c20415020c834240e7209bd0059c2eec08d602188030c1bc40dc206ef023b808420053088f0482822140932049d0497822a4114e088103f381ee4103e07cb01c98336c010e) (ReplayFast.packedGroup 0 0x57))))
def a21 : List (Nat × Nat) := [(0,0x2e20fe07c03c01840c105c02c00fe0680300140090040), (2,0x6b83240e406a03301900ac0480238108044006), (4,0x36817a0ba04f024811a08a), (5,0x5c416809803501980b405802b815408403c01d00d405a029011006402400a), (16,0x100070837c1b40cf06082e01600a00490234114040), (20,0x2e20fe07c03c01c20d806483041720b0047821c0fe07d03c81c40dc0680300140090040), (21,0x5c424c0fc06b033815a0a604682000fe07d03b81d00e407103701ac0d006602b014009e04602100d806a0270110048014006), (22,0x1820b905a00d8068018), (25,0x17c07e02000fe07d036015408403c01d008803c01c009002800c004), (26,0x1a80c105c815006c028), (27,0x29c0d7067033019207203701980c805e02b014009e048011003800c004), (30,0x6b83240cc056024011c084022009002800c004), (34,0xfc07803901980bc05802b414808c03e81c409a02c), (36,0x12c05601b00d603c01800bc05a00c), (37,0x4b01f00c105e82d40fa07803901c40cc02f0148094018006), (39,0x2500d706482a00d006602b012008e04201c00d40600290110048014006), (58,0xea06a03301900b405502100e806a02200f007002400a), (62,0xc105c82d406c028), (68,0xbc03f01f00d606082e410007f03c81a00ac028), (70,0xc105c82d406c018), (71,0x17807c02e410007f03c81a00ae019), (73,0xc105c82dc050018), (74,0x7c03a01700b005302200f0028), (82,0xc105c80d8068018), (83,0x5e01f00c105c82000fe07d03c81a00ae036), (85,0x2e207d03901c40d406803301680aa04201d00a404401e00e0048014006), (89,0xbf05301fc0fc07083601ae0d5068032418c0c505a02c014008804382000fe07603a81c40c0056028012006e034), (90,0x1820b905700d005c018), (198,0x8c02600b005500e806402c008), (230,0x8c02600b005501a80a4032016), (234,0x1bb8ad20c205d028813c09c0490108044012), (236,0xfe07c03c01cc0de068033c18c0ae04701e00dc04e), (255,0x17104c01f40e407103501a00cc05a02c015408403a014808803c01900b0048014006), (265,0xb882780bc03e017807c032016), (279,0x2e20fe07c030417e0b704f02600fe07d03c01c80e206e03401980bc05802a80a402c006)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x885023d81214120a0795011081ca4019e008a8089c223c120a0867043281204037e032f024e8126405ce092f009a804c401ce00d1862781ca20077001f00018223c1846090500008217c056202f10477800ec01a2028300598319c0902059304de812740932055f0630824bc0a6e0997063f4034605ee00d1007680294021b01030078c0aa4037202ac8076c04340c7d00d184478241402120481024e81264125e0065020b80cbc030200e7009b4019611de06b104de81ae20077001f00018223c18460905017b8000410be023f011d8091c056202f10477804540076006501418021401960029020981d4c0e9a059304de812040abe049d024c814dc125e041c8032c0bc405620247011d808fc00760115048280bdc10ce0865047782a14055201b900428042400ca059304de8313c0ac2013501ac40196111e0905015880bdc022a02a90542806e402120481024c81274125e08ef045e81f6c10be07b9043382194047602f103ca814b41776046b008b8078404c60251009c8105407160567060080bfc14de006503948136c019e008b02a38159411be0a9501804033e10ce086504778044a00cb085f01238090c048a02f1009880b9c01da00f102a58019401a200cf025e811b40f920b56809cc1204111e07b902b5824f405fe0c1701a481092022f0795008a81064172a056b037b824f4126e07cb054181ca406ee03be8084c23bc0309008584478241410ce086500c081054020a081f03e58259c010e079d01c18305a00770115048280bdc0f720867043281f9c110208850453822a403760283013c80a1404fe003b00ed8032c054e002901308104c00fa075303a181b140e9a0c39038b8207c0a160c4f06228152c02720b8d052280ba20077088f048281ee410ce08650477804240052018504828060408220415008b8313c0e5206f7040c81f2c0076008480ddc2414111e0885024e8229c11020115017b823bc150a02a900dc806ec026e018580c281e3a026f08ef00f481c840f2a013102c9804da03d308ef04de8125c042101e1847781cfc137a073680ddc22a4110a088103f38223c120a02f703dc8219c10ca08ef0084800a404c6025100c081054082e011700dd80616137a079c80c0c23bc0ea609bd03a54045e120a0499024e824bc11de056b0423824e40a16054b008b826fc0069011784828207c12ce0c6304ca81e540f160bbb001b404260826007d04b381d4a00530867043282f9c0e7d001f86118241405ee000100018091c04860245015880bc40052001f0140815cc011e029f00528040c020e0a8d012f8093404b2011700848050e0286088f048281264093a092f00528217c0f72086702b5824f4126e02ff05ce80fb40302041b034f80d1417de08e501df802d20303088f04828219c10ca08ef039b80604016a011301df40426090a047b0445806140212041b011a81abc016a020100e8c2a5c0115010984458222408f6048504478241411de06a5039b80154137600b5027180422030b088b023d81214120a08670432823bc03a2041b0358808d41a2a04a500c2802d203a3088b0444811ec090a088f0482823bc117a0867043281a940e6e005504dd832d4016a08d700c2c29fc0115011780528223c090201bf024e8126405ce092f009a804c4016a00e7044380cbc077e06a5049b810640ad5001f86118000c00020029048280bdc0562001f00b080a0c0206029f054680ab40372017b008b8050e0832041f03524045e111e0905024081264093a092f00b0823bc117a07db042f81ee40486024501788045c0ad60939049e824dc182e02ff00a18060e173a0bee80bdc1acc0836073880b0c223c01660481024e81264125e0153049e80e2c0ad5015382408223c0f720c17017f80cbc0d4d00b383598018e082e074c800fc000c111e0c230482823bc00020029045e81f6c05ee0245015880bc4022a0c5d000f80a0c053e0a8500318045c08320737039c826f4090200b3024e4045e111e0905037881bbc09020bbb024e81bac08d6021500bd80a1c058a00ef82a580bba00c702b1017b80a0c150a0115062e800a4111e0905043382194047e0967007781f2c103e088f048281ee410ce023b05418021c00c60117024e8126405fe092f053780d2407da056b049c824dc0286072301a282394077d0143848280bc411de012b039080efc08a6044d009bc0d640ac1012b848281274117a07db012280bc41776046b025e8152c05ce02ef009a80b14058603bf0094c05ec0e39011784828219c10ca08ef02408121408f6078f03918022c022704530015c30a40abd001f815880004022a02f7062e8000c111e0c230482823bc005208bd03ed809140056007d001a826f4020a0415007081cb4186a0481036f8127409320bbb013c80a1404fe046b025e80e2c0ace0747000f8151c042a017b038b814d40213008b02298157a020b088f037281bc409020c17007ec12740932092f0191400ae05620001008a80bdc18ba0c230001800a4111e0905043382194047e09670015803be072600e10039c12040931002b83e58207c05620115017b83174111e09050477822f40fb607b904338219410d2023b012280bc418c600850015812740932092f02b58211c123a0939049e824dc05fe03490039809e401b2041301f581d0c0cfa065303a681d2c001e0b3f0062812f418020bbb02358151c0e8e0749010a805ec03d201f702ba805fc16160169057b811cc15e606ff01d982c64113e0b29046a82c6c15d6039d03d781c5c16460445009b82c7a01b3088f03dc80bfc093a081f06318109400ae033b04ca800ec0cc2068d03ad81e3c12e20bbb0235808340ef2017f00b4805b40031007384828223c093a0115017b8317411de029f05428015c0826074d03a5812f41776046b02a581d1c05de02150030c0b1402f50057844781ce4182e072c8015c08ec103e008700428318c05ee07b9015881204090e047b04458278c0cc2068d03ad81d3408260739012e81904132a0aa7001d809e404fe0b6d04b8800ac0e15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xed01548040c01490013815880bdc011e0281044782414047e023b012280bc411de0065020f8105c0836042300c080784020e02a901288098c02260013024e81264125e056b0423824f4126e011502c9826f40ac2055f01028241c05d602e7009a804c4077e0720808ac223c093a07b9033381d840d2e06d903ca81bdc1776046b040f81dfc132a0971010780454117a07db00bf805a402da04c703c5404560fce08a705434004e120a02b1017b8023c00ca041b00f08108c020e026301288105c0302028104478217c0f7202470178823bc090a0487023d82224110a0c6d04dd822f411ae011502c9826f40ac200b703ac81b3c0d1209f503c1808140ae2001300c480bbc022f085704b8404561116) (ReplayFast.packedGroup 0 0x1f83ed8227c17d90013817b80004000602b106118007c0076028100478004c03a6))))
def a22 : List (Nat × Nat) := [(9,0x2e20fe07c03c01b00c9061030416007f03c81c40dc0680300140090040), (15,0x16f8b26171056827811a050018006401c008), (20,0xe106c03401820b4058021c0f806002b010006c034), (21,0x8003841b00d5068030417e0af0500248114060), (43,0x6482d014c08e043815806c034), (48,0x2980cc03e81ec0ea06c028013408800c), (49,0x1ac0c105c82640ac036), (50,0xe106c034018209803e01800a8018), (57,0x7403601ae0d0064822010e048), (66,0x4b82500f807803841b00c906082e416008e04381f00e206803001580a804802000e006c019), (89,0x1ac0c105c815806c018), (103,0x1c20d806a83401820bf05c82bc10e060), (104,0x1c20d806b83401820be05802b812408a03e018008002e), (108,0x14c09403e01dc0d8068032418c0b905a02a014c098047021c0fa07203881a00cc05602a014009003801b00a404a00c), (118,0x17807c02e410007903b01a00aa035), (119,0x2fc0fe070837c1ae08003f81e80ec06e), (120,0xbc03e010007903b01a00aa038), (126,0x7c03c01b00d0064831816e0a7044021c0d0048), (130,0xf807803601a00c9054023810e06802b012006c028), (132,0xe106c03581a00c103e01800ac054), (134,0x17807c02e410007903b01a00aa037), (138,0x29812e09403f01dc0d8068032418c0b0054028010e07f03e01c80e206803301900a805002400e006e035), (139,0x1ec0e4066032012c084022009002800c004), (148,0x14c06602b80d805c028011005c00c), (149,0x5c41fc0f607703841b00d706a832418c0b0053028011c08804001fc0fa07603a81b80c0056028012006e02e), (156,0x1f00f007483901ae0c905c82d015008e04381a0070019), (161,0x2fc14e0a604d81fc0f807803841b00d606483181820b9058023810e08003f81f40ec07503901c40d0064030015c0a805002400e0068018), (169,0x35c1920a6047021c06c018), (176,0x1f00f006c03401920c105c823810e06802b012006c018), (189,0x1ac0c105c8158068018), (192,0xe106c03401820b603e01800a8036), (193,0x4d816c09704201fc0ec03801b80bc052018), (232,0x17e07f03c01cc0ce06082c015e0a604702000fe07603881b80bc02e), (240,0xe106c03401820b403e01800a8034)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x3f02db063c814d4041a0849011d8207c0f960087004c831240aca03b5005881524003d
def a23 : List (Nat × Nat) := [(15,0x5be2c985c41fc0fc07083601ae0d506802f01600ad054029014008003f81f40e807203881b80d606803301900c005002100e807002f01600a404401c00c8048014004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1688 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1688 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1688 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1688 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1688 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1688 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1688 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1688 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1688 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1688 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1688 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1688 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1688 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1688 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1688 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1688 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1688 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1688 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1688 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1688 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1688 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1688 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1688 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1688 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1688 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1688 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1688 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1688 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1688 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1688 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1688 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1688 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1688 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1688 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1688 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1688 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1688 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1688 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1688 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1688 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1688 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1688 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1688 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1688 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1688 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1688 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1688 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1688 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1688 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1688 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1688 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1688 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1688 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1688 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1688 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1688 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1688 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1688 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1688 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1688 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1688 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1688 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1688 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1688 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1688 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1688 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1688 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1688 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1688 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1688 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1688 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1688 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1688 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1688 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1688 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1688 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1688 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1688 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1688 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1688 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1688 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1688 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1688 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1688 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1688 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1688 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1688 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1688 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1688 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1688 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1688 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1688 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1688 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1688 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1688 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1688 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1688 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1688 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1688 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1688 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1688 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1688 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1688 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1688 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1688 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1688 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1688 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1688 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1688 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1688 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1688 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1688 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1688 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1688 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1688 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1688 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1688 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1688 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1688 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1688 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1688 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1688 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1688 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1688 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1688 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1688 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1688 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1688 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1688 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1688 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1688 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1688 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1688 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1688 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1688 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1688 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1688 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1688 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1688 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1688 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1688 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1688 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1688 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1688 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1688 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1688 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1688 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1688 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1688 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1688 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1688 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1688 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1688 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1688 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1688 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1688 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 18, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1688 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10002) : outRef i%2≠0 → outRef i/2<1688 ∧ newAt (outRef i/2)=i := by
  by_cases he0_78 : i<4992
  · by_cases he0_39 : i<2496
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
  · by_cases he78_117 : i<7488
    · by_cases he78_97 : i<6208
      · by_cases he78_87 : i<5568
        · by_cases he78_82 : i<5248
          · by_cases he78_80 : i<5120
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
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
          · by_cases he82_84 : i<5376
            · by_cases he82_83 : i<5312
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · by_cases he85_86 : i<5504
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
        · by_cases he87_92 : i<5888
          · by_cases he87_89 : i<5696
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · by_cases he90_91 : i<5824
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
                · have h := routePg91 ⟨i-5824,by omega⟩
                  rw [show 5824+(i-5824)=i by omega] at h
                  exact h
          · by_cases he92_94 : i<6016
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
            · by_cases he94_95 : i<6080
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
      · by_cases he97_107 : i<6848
        · by_cases he97_102 : i<6528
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
        · by_cases he107_112 : i<7168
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
              · by_cases he115_116 : i<7424
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
    · by_cases he117_137 : i<8768
      · by_cases he117_127 : i<8128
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
          · by_cases he122_124 : i<7936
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
      · by_cases he137_147 : i<9408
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
          · by_cases he142_144 : i<9216
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · by_cases he145_146 : i<9344
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
        · by_cases he147_152 : i<9728
          · by_cases he147_149 : i<9536
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · by_cases he150_151 : i<9664
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
          · by_cases he152_154 : i<9856
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10002 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10002 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10002 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10002 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10002 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10002 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10002 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10002 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10002 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10002 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10002 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10002 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10002 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10002 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10002 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10002 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10002 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10002 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10002 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10002 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10002 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10002 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10002 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10002 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10002 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10002 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 24, newAt (1664+i.val)<10002 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1688) : newAt i<10002 → wantedMask (newAt i)=get4 s24 i := by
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
  · by_cases he13_20 : i<1280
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
    · by_cases he20_23 : i<1472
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
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
