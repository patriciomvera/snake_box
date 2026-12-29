import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x944c3030bcbf306e1217249c6081894624485453d14f11e221e521347843090c0d1e00a8c93e093493c24e8939477c1d422a01b122881ae228488347782e70bcc205081c622090c24247701ca14641a715441a4070025f07182c20794324067423a0c7c31d06682370b1422b07b018a else 0x49cd26b497924e490d23948ad21a47ed1e83380a842a28a862a14a6c29a0a6a3300a6b3308cbd32fc9bb26d4c6026d0c5e317527023609202478def49a925d496124248a9219479c7d51f6c7d61ef47ba32c07bb32c4caf1a0cc5a3164c5817f04563130c4b49051e60c48bf030e0c37) else (if page < 3 then 0x3d94f6218610103d0500d4030f3f17885e717945e43bd0fe43f8cef13f54418107c41b10683163df8f7d3d6cf2c3ca0f123c3cee349f927b49d9261497124648751eb2f1cbc649f127a49d526049151ea3538bb02ebcbae2d80b9c2e78ba12e74ba23524e0c47a4b402ce8b3b37d8ae3 else 0x424d13436a4dab36a918640dd0354585036458915d3548d4f40ad02a40a4d3d4005131400d17d3ea0fa73de0cc93360cc73348cd13358cd744fcc004458b902e4cb923fb8ad92948a3628fca3928dc9a526889a13d28f48426890b242889a41f10731e547961e6d0241ad86bd1ae86b9)) else (if page < 6 then (if page < 5 then 0x3528d3a319cbd42ef4a9c29d89c425148af1fa47c51b9062d17f4562146045e0cc02d6096020206f0ecf3b34ecc3b28ec93b20eba3ae51c03a9d0fc46510fb43fd19344091963a80e9d3a70e9b43cce853a190ea46d90e13974e51394ce21431916743151683854e1242e51ba4251137 else 0x196c63b16345ce15e856d3a38e7439b850e38d8e313650d802dd4b672c2cafe2874a1828309f927689d126549902614978257494c23b88e412946bb12645cd17205bc100036a10344070fec3ea0f303ba0ebc39f3b58ed13b0ceab3a2ce8239f8e6638a0e193834e0137dcdbc35b8d5d) else (if page < 7 then 0x4ac52ad3abce733a48e6c38d0e4138c0e3e38bce393630d9e3664d863614b8e2e28b792dacb022b04a252844a21283c9fd277899d2664993262497c258494925408f123a08c539e0e7539bce321e2c7871de47821de07761da47491d107321c747131ab86a91a8869e1a3868119e0668 else (if page < 8 then 0x44c91194461133418d0624184fca3f08fc13f00f303cb8f273f10f473cf0ef93bc0eea2aa8e7239ace6a251094222ac8ae2fec8ac2fe4df1382cdf537c862c18a850813c8d480b542d4316cc510b48c3430cc17d04a8c5c3150c14134448b11f047b09101b406ac1a9064018d4ad52b4 else 0x4158f164411046434c32e40e0a341f607dc00981c24340260397c1a100f8bc232f899e2ea11ad41bc4dc419117143691c8471d1c645150a246ed08a41e51aa46a106041b906d46f906c46d51b241ad1a9469d1a5406d1424069191463d18d45f8fbe3f40fcf4654fce45fcc253c90f23)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x2eb04670c102333e050ce455d0724558fa64100edb148c2be4494ed927e030b1d4430c36045e00c1c04e11284512f00f8e0c20fdd3dd004a2efcd1c32d510e3eec04301443bf4178fbc11081960c387a6292c7a237d0ec41088fcc1ed07a41d5505f457cf8f33350f542990d4290832f else 0x2014e973a4ced03b052b84adcdc84ad8d1a3484cf3346cd224abd2b02cb52ab2cbcb974aa8a554aa49ca295cadb4aa09104a9c8bb24489a94a992a44a8d2a20094ed34a8529f4a6d28e4a1527f3a34eb03a84db536d8cf03284c112e64adc26acdc733c92ac009c0324554ca41d58d19) else (if page < 12 then 0x3798ad7119800d20107fa003047411c446e006001324c492b085c614184c612184460b18342b30ae02ba0adc2bb0abc2b133a8ce92f60c292e98bcf2a94a932a44d6921d87df0c6c6c11b0c5eb17b40230cc847a0020e2b38b0e68399ce693980e6136f4de73704e043700dec1bd8806 else 0x40cd1c51f389b226b044e26c49bf26bc5f32464918113491a245091736e0ea23b08b9a36e4e63114044c10c8443114903d43d104a43bd0d51ecc2a11f48a403934a531f28f791f4ca2b096825e00cc7da0c086b83718a440cb04603930e453910de91c7c6f80bb507045e8dbe3314a6e)) else (if page < 15 then (if page < 14 then 0x429cf9c42f90bd2cc87b72f487e72a5cbb743590ad40950ae3fdd049412ce6436dce6240c503041310d74414b9b2cd4ea31ee0dba41490d8442111346811a1470d1a24710ae026c0b3117d85f017c8a5c297c7b52965021408cf94407d0bf40c90203e590fe43950c147311cd43e11a3 else 0xa88dc200bc6e701049ae1cb02340c14d5f1c942dc35847cb09647912f4c7ac0b601c83eacfaa3b54a2e0b6c45c1e8c7a53f247c82ee8ec63b387c70c351463e48f9a1f0d0411e6079a0bc8ffd3ff8bbc2d4508c3ff109243710e23ffd1cb3e64f9b2a58a9b3e7908f42ac7e41f987e8) else (if page < 16 then 0x2b58cbc3710a4833791472940a2844d8087290d0c71fb9169345d01e0aacdea3af0e5a15c40593d5ce580ab10bb4590d184570e5909c91291d510cd3dfd12a0a502f022d47902a043850f4d08b234110a414c808415026e0c3c0580be906831582f10974a7c098425c38402733afc2aa else (if page < 17 then 0x9d46cc28c105c41742f433bc6f43dd842029ecd9d370cf751ec438141540572591057015042d252c08800e0262013060909ac7b02998e5644c03743f0c04d390c27642dc7a80a58cc32eac0372ef8bc43a7c2931e30cb701b4e4901b91980a5c2ad2828a4640f0a4c01c87f229147ec else 0x4ae42f6000043533106381fc09b310b845332ec31110c47d00be42f8107444911202e60b84ccc0b94a9a111444429e0271111c04029e87b228c42920f6c035383867c)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x285cd804bf07d60670dfb3f54c891ea52fc0c147c63f3c2793b492fc09887b100acf6309dc31e41ac3802064ba13f382831c0906f1db50bf390c93f4bf00690c012fc1fb04594bf046433d4e7f0fbc7ed0c192fc09e0269067426c1c58ce0321c7ee012445711892fc4bf0000206c461 else 0x4bf04584bf12fc4bf0eee4bf12fc4bf12fc2720d7e4bf12fc11592fc4bf0f034bf12fc1db89971cdd2fc4bf12fc4bf12fc4bf07f841a87ff4bf07134bf039801592fc3a752fc4bf12fc4bf02b840112fc4bf03ba1170701117c2844bf12fc07352fc09cc3072e892fc4bf005e1fe50ac) else (if page < 3 then 0x4bf12fc4bf12fc372d2fc4bf12fc4bf12fc4bf12fc4bf081c37e92fc4bf12fc4bf12fc39dd2fc4bf12fc3bbd2fc1c512fc4bf03814bf12fc4bf12fc11a12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf03204bf0ef14bf12fc11d12fc4bf12fc4bf12fc4bf12fc4bf12fc29bd2fc4bf12fc else 0x11752fc4bf12fc4bf12fc4bf12fc4bf12fc4bf031d4bf12fc4bf12fc4bf12fc4bf12fc01082f30cdd2fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc0168d494bf0a984bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc)) else (if page < 6 then (if page < 5 then 0x4bf12fc4bf12fc4bf12fc4bf0fcd4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf04654bf12fc11992fc4bf12fc4bf12fc4bf12fc4bf00584bf12fc4bf12fc4bf12fc3b452fc08352fc4bf0e734bf12fc4bf12fc116cee94bf12fc else 0x4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf0a714bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc) else (if page < 7 then 0x4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc else (if page < 8 then 0x4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc else 0x4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc else 0x4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc) else (if page < 12 then 0x4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc else 0x4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc)) else (if page < 15 then (if page < 14 then 0x4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc else 0x4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc) else (if page < 16 then 0x4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc else (if page < 17 then 0x4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc else 0x4bf0bc94bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc4bf12fc)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4f026812c017ac09e04d025db02781340979e0c7027811f3813c08e007a0847e740ba03d00f807803b01900aa740ba03d00f807803b019006bd80ec05601bf407602b00dcdc23f3605b01d807c03801b80c802d3605b01d807c03801b809802d35088cd016807401e00e006a0320124bc23f2f088cb815c06e01f00c005e02a0074b815c06e01f00c005e0260074b42232c05601b007803001680a8019ac07602f015f602f015802f580ec05a02bd602f01680afb01780b405729088ca015006801c00c00520260046701b80bc04fb80bc04e007ce02f014809ef014809c00fb80bc052027d405a029012c7c2231e04f00f804001f00d005801d1e04f017807c02000f806801d1a04d00e803c01c00d80480151a04d016807401c00d80480156c07601f00ddb00f806c017d807c03600b8c84463009801c008003201600a00223009802c00e004001900b0053700f805c00fb807c032017f806402e0078802400a002000880380180088802400a0030010004401c00c8802400a0030010004401c008c402200f006c401e00d004cf017807c01f3c03e00f003cf00f803c0173c05e011007cf00f804401f3c02200f003cf008803c0173405a011006cd008803401748064022009c8044012007,0xe630e350e070dd90daa0d7c0d660d020c9e0c700c430c2d0bc90b650b4f0aeb0ad50abf0a5b09f709e1097d094f092208f408c608990883081f07f107c407960769073c070f06f90695063105cd0569053b050d04e004ca0466040203d503a8037c031802b40250022301f701c9019b016d013f011100e300b500870059002c0000) else (0x1710b0dc429f710a0dc426b71097dc425b71094dc423f7108cdc42237007802000e206e03601a00a17007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061fc0de04f017ef033813c05fbc0d604f017ff03781ac09fc40de04f017ff03881bc09fc40de067027f103781ac09ff40da04d016f1036813405bf40e206d026ed035813405bf40da06b026f103681ac09b690aeda01d007803481980c80480147903881a4053c40d2067014f903881a40cf610a7d842836109dd8425f61094d8423f61088d801c006102f01700b00500105801c008003081780b80500105801c008003081700b00500107f02f813c03f7c0b604f00fff02f816c09f840be04f00fff030817c09f840be05b027d701b807c03001740b405400e7d030817409bf40ba05b026e102e816c09be40c205900cd10278134023c40a204f026e1028813c09b4f097d3c2234e03701780a004f025011801d9e05f027811f3c0de04f025e7817c09e04b,0xbf50bdf0bc90bb30b9d0b870b710b5b0b450b2f0b190ab50a5109ed0989092508f708c9089b086d083f081107e307b507870759072b06fd06cf06a1068b062705f905cb059d05870571055b0545052f05190503049f043b03d703a9037b034d031f02f102c3025f0231020301d501a70179014b011d010700f1008d005e002f0000)) else (if page < 3 then (0xdd05e827411bba09d04d82376817409e04d824811401adb05d8274137b609d04d822f6c13e09d04ddd827c13a09b9f04e826c117b00a004c825812808800c6c02e014009904b0250031b00b8050026412c08800c6c02e014009904a02200316e09f04b821f5c13e09904bdb827c1320979f04c825c10f6a09d04c8257401400910470230110010d0058028012208e0460043401600a00488238110010d0058028012208c0440042b813c090047822810c00ecf057824411f9e09f048823eb413a091046d6827411a08b9d0488234117920a9048822724132091044e48244112087bf85f6fe171bf8586fe141bf84eefe12fbf847efe111bf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe85e6fa171be8586fa141be84befa111be03f010007d03d01d00d805cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cbd03e80f807b03901a80b403af606b02d80eff81ec0b603bfe07b03580efe81ec0b603bfe07d03d80eff81f40f605bfe07d03d81aef2111bc03e010007903b01d00b0038fe07703380dff81e40ee037fe07903b819fe81e40ea035,0xd6c0d3d0d0e0cb80c890c5a0c2b0bfc0bcd0b770b210acb0a750a460a1709e809b9098a093408de0888083207dc07ad077e074f072006f106c206930664064e06380622060c05f605e005ca05b4055004ec04d604c004aa0494047e0468040403a0033c02d802740246021801ea01bc018e01600132011c00b8008a005c002e0000) else (0x3a41ce0c9054f883a41ce0c9e106f03701b00d00500182000e106f03601a00a00304001c20dc06c03401400608083841ba0d9ff06f833c13fbe0db067827ffc1be0db067f0837c19e09fff070837c19fc20df06b833ff01c00dd06d035019805ce006e83681a80cc04e0173f41c20dd04efe83741b609de106e836c13bf40de06e036c19409a02d708364192099f90708364193c20d906b8267e41c20d906bf8834419e091e1068833c123dc0de068033c1940c604777833c11e04fef06f833c09f9e0c7047813fbc19e0c7027ef833c18e04fef067832c09fbe0d1067813fac1b60cf065e7832418e047e7067832418f7c0bc05d82c815409a01d7d02f81780bb0590268075f40be05e02ec15409a01d5c82dc14e097f405e02e016a0b205200d3b817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eee05f02c015e0a604700bbb817c0af055029811c02eec05e02c015a0aa05200b3b01780b005682a811802cec05e02c015a0a404600b3ac15a0ab045d782b415608bbb05782b4157d00b805802a414c0880147402e01600a90520220051cc0b6054029c1440860137382bc1520a7b505682a414b7c0a004f826812c08e00f6f028013e09a04b023803dbc0be050027c13408e00f7e837417a09dbc05002741340940460073701780a004e826812801cdc05e028013a09a0460073701780a004e825011801c,0x102e0fff0fd00f7a0f230ecc0e9c0e6d0e3e0e0f0de00db10d820d2c0cd60ca70c780c490bf30bc40b950b660b370b080ad90a830a540a2509f609c709980969093a090b08dc08ad0857080107ab077c072606d0067a062405ce0578052204cc04760447041803e90393033d02e702b80289023301dd01870158010200ac00560000))) else (if page < 6 then (if page < 5 then (0x36c0b7b2059cd026df80fef407b62031af017d680b6ac0574e027a1010cf807e7403b3601b9900ccb805e4c027220118f007c680362c0171200987003c001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fa000fd07d03d01b80bc03e4001fa0fa076037017807cfd07d83d41dbfc0fb07903a81b40ba03d7f83ec1b60bbff07d83ac1b7fa0fb06d82eff41f60eb05dfe83ec1d60dbff07e83ec177fe0fd07d836e000f907b03d01d00d803c4001f20f607a03601700788003e41ec0e806c02e00f10007c83d01d00d805c01e3e41ee0f505cfc03dc1e40e606b02d80edfc0f707903981ac0b603b7f83dc1ce0b7ff07c83dc1cffa0f907a82d6000f107703b01d00d00387883b81d80e806802c00e10007883b81d80d005801c3f81e00ef075039815c06eff077833c15ffe0ef075833fc41de0cf057ff83c41de0cffc07803b41d40e406601b3f01da0ea072033015806cfd07683ac15bfa0f107683afc41d20c9054fc83c41d20c9,0xcaa0c950c800c6b0c560c410c2c0c170c020bed0bd80bc30bae0b990b840b6f0b5a0b450b300b1b0b060af10adc0ac70a700a1909c2096b091408be0867081007e1078b075c072d06fe06cf06a00671064205eb0594053d04e604b70461040b03dc03ad037e032702d1027a022401f501c601970168011200bc008d005e002f0000) else (0x1ca0ac04e00b0039ca09e04e0078039e60a804c00a0031460980398063cc13c09800f00639413809800e0063f01f009303e01e3f012607c039fc024c0f0073f807981e0027f00f004981e00e1e009303981c3f01c009303e0183c01c00930380183c017409303800eb8017409303000ebc016c09303800db8016c09303000dbf015c09303e00bbe015c09303c00bbc015c09303800bb8015c09303000bae815c09301d00bad815c09301b00bbf015809303e00b3e015809303c00b3c015809303800b38015809303000b2e815809301d00b2b815809301700b3c015009303800a38015009303000a3e013c07800f004f9413809300e7282700380139804981cc031e009804981c0031c00980498180031f809003e01cc021ca09c0480070021f809304801f0021f009304801e0021e009304801c0021c009304801800217409304800e80215c09304800b80215809304800b00215009304800a002101040ff81fff40fbf607bf703bfa81d7cc0e7e2071ef037f681b7ac0d7d2069e7033f081877c0bfba05d,0xc290bed0bb10b750b460b0a0ace0a920a630a340a0509c9099a095e092208e608aa086e083207f607ba077e0742070606ca068e0652061605da059e0562052604ea04ae047f0450042103e503a9036d033102f502b9027d0241020501c9018d0151013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 7 then (0x3581a772f192ff81f80f303f01f3f81f807e03e01cff01f00f303e01e3f01f007c03c01cff01f00f003e01e00e1fc0f307801f80e1fc0f003f01cc0e1f80f307801f00e1f80f003e01cc0e1f00f307801e00e1f80f807001f00f0060fe07983800fc060fc07983800f8060fc07001f00e6060f307803800e0060fe07982e80fc03afc07982e80f803af307802e80e003af307002e80c003af307002d80c0036fe05a01f80e6034fe07982b80fc02efe05701f80e602efc07982b80f802ef307802b80e002ef307002b80c002ef305d02b807402efe07982b00fc02cfc07982b00f802cf807982b00f002cf307802b00e002cf307002b00c002cf305d02b007402cfc05702b00f802e0167982b815802e0167983c01500700147983801500600147982b815002e0147f028c0fc073fc05181f00e7f00a303c01cfc01460730387f03cc13c07e00f7e03cc13c07c00f7e02780f807300f7c03cc13c07800f7c02780f007300f7983c013c07000f79838013c06000f7982e813c03a00f7982d813c03600f7982b813c02e00f7982b013c02c00f7982a013c02800f7f039413807e00e7e039413807c00e7c039413807800e7282700e601ce507002700c001ce5067027009c01ce505d027007401ce5057027005c01c,0xe9e0e860e6e0e320df60dba0d7e0d350cf90cbd0c810c450c090bc00b840b480b0c0ad00a940a580a1c09e009a40968092c08f008b40878083c080007c40788074c071006d40698064f061305d7059b055f0530050104d204a30467042b03ef03b30377033b02ff02c30287024b020f01d30197015b011f00f000b40078003c0000) else (if page < 8 then (0xe906c8327a41920c7d9064831f94193560a3a7051d2828ecc1273609397049ca824f2c11a08bab046822e3c11a08ba3049d1822e4c1174608793043c5821f980cfd81cfb81cfa81cfd81ac057b40d602bce047013f7033809fb819c08fa40ce027d2067023f7034819f981af9819f5819fd816c037740b601be6013b6013e605bda04d006dd02680376817409b740a204d9a04b006ed026812ee81340974606301980ac048023801a6801728136a8136681273009ec0277009d40275806c0171c04e0078e017003ce017003ce009003dc012007e2c703e046ef,0x6cc06aa068806660651063c0627061205fd05e805d305be059c057a05580543052e0519050404ef04da04c604b2049e048a046904480427040603e503c403a30382036e035a03460325030402f002dc02c802a70286026502440223020201e1018a01760162014e013a01270115010300f100d100b0008f006f004f003000180000) else (0x3c81de0e406782bc145b60b604c025c1130007e83e81e80ec05e4001c20de06c03401410007883b01d00d00585f027803f7c1ae09fbe05802bc14608e01758010006102f01600a0020b002000c205e02e014004155001400600244012004f018008002200c0047883b81ca0d00584400a0030010004401c00cf007281c23009802c00e004001f00c804400f2e05701c80dc06401f00ec06e030017808802400e0025f81fc08003f81e80ec04f01f71c0ce04fe505e02c015a08b0165f01f808003e81e80e205b02680f3a01c5c1d40e6afc0a39b01d807c03801b804fb01780b0056828ff01f00f507903901a9e60b3fb079fb83cfd41e7f60eb065f683ac157f60ed075fb839c14fca0a5f5072f68397c81d40e6072028bcc147d60a3f3075f3828fcc1cfd60e7e5051f98397ac1cbce0e5fb06d826fec1b60cbdf06d826fec1be0dbfb06e836f7c1ba0dbf706c835fc81b40d606a024bcc127b6093f306deb824f6c1afd40da066032c11404ae9064822764192089,0xbae0b650b290adf0a950a4b0a2a0a0809bf0968091108df087b083f07e807c6075506a3063f061c05d305620530051804ce049204490434041f040a03f503d303b1038f036d03580343032e02f202dd02c802b3029e02890274025f024a0235022001fe01dc01ba019801760154013200f600e100cc00b700a2008d004400220000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x2f80fc03e81cc0d805c01e7f03e81ec0cc06402b01500440129701b807c030017809801d2e03f813c07c03001780b401c00bcf057828812408f8003c41dc0e8072035019e0b0f107203501a20cfac0540297901c20d4068833f901a80d10678246000e407083781b80d406782828813e09d04d821b5016809804a8248029980ac048023411400ce406a033019144092045021b8019e09f049023c0c002efe04001fc0f405e02780f807603001780b401d0007903841b80cf05002480e0060027807a5c07f02780f807603001780b401d00070837019e0a004f81c00c1700a004c824c1100189701fc09e03e01800bc05400eaa804f00f803c0096007002000c205e02e013c040011b802000fe071034013c060011bf02000fe07302780fb4419e08ff005702000e206e036014007c03001780a801dbc0be050027c134096de05f028013e096047554027804401e004d8a17e04982000fe07a037013c07dbb8d8a05a02b6f02f813e000ff07d03b81bc0bef2070837c1a80cf04955409702b80dc03e01800bc05a0290070012aa013c05e00f0025a0240068010f207883bc1c80cf0517f83c81be0d4067824a20050027813406002d010007c023100480140060029010004401c0079702b80ce04701f00c005e00ecf05f028012601ed880ae04980ba7812601efe06f033ff024c0fd00070834019e0c9058028012208c0087883bc1c80cf049f1825c06e03580bc05a01fcf05f028013e09300f68833c14009f049813c03dfe0f2077839019e0a2e3835c19fbe0cf047c001fe0f306782f809ffc0fb075035c175e00ed07503901980ac8003c41dc0e806802c2000f1075834017c0b0057823805dbc09e00f,0x135e13071298124111d01194113010f410d21096105a0ff60fba0f710f280ef90eca0e740ddd0d520ce10c7d0c340bd00b910b200abc0a720a5009b90970092708e808750843082207d8078f070206c30694064b06020591052004bc0480044e042c040b03e9036b032f02d8028f023901f001cd01ab0161012500dc009200210000) else (0xba05a7051008bb483f81f007e03c76907e03e00f8078ed60fe03f76b07e01f3b51d0fb41d07a01c0c1c8064e7c717d8a0da06b01680adbb8d8a0d602b6ee35883500a9bb81b40d602d015b7603580ada70cbfa68ce7928c420b601b64a311e4805b00db25188417403ac90621c445f905700bb1117ef1102d015c03401762005700bb1117e4168034c405f9bf45d105400a2fd174efd02b015002c0145f805400a2fd174415802cbf05d1ba05a9b50581b4c57fafc08a043002800c0049ae1000404d6257cae243c86225f4437bd3064b7d0b4ff81f80f803f01f00f1da41fc0fc03f01f3b583e00f1c08dda0e00306ef07001835883581a805602a6b034d833809d97c190048c900ba01d62005a00d2fc02b0059c58dda0e40326c434d83500a99c8c9355010c0060025540450028009c606771809d0007903841be0cf050013c03db141fc0f203f01900b4056,0xa6c0a3a09fb09bc09970972095a0942091008f808b908870855081607f107d907c1078f077707520720070806d606be067f065a0628061005de05c60587056205300518050004e804d00484045f0447042f0417040003e903d20389034a032502f302ce028f025d0238021301ee01c901970165014d011b00e900d300bd00590000)) else (if page < 12 then (0xe8471705181a80cdb101680a301a7203501980c805a02b0150044012e406a033019004401200500180097b03901a80cc06401151c0e406a0330190045c80b405602a008802400a0030012ba07202d01580a8012a381c80b405602a004a3607202d01580a8012a3808802400a003001236022009002800c004bf83a80f406e03601ac09402a9783a80f406e03601ac09402ada04501e80bc05c02d812805401a00700300177f06d01e80bc05c02d81280357d06d01e80bc05c02d81280357106d01e80bc05c02d81280356106d01e80bc05c02d81280351106d01e80bc05c02d81280351f06d01e80bc05c02d81280352d06601b00b805002681280197106601b00b805002681280197d06601b00b805002681280196106601b00b805002681280197f06601b00b805002681280191106601b00b805002681280191f06601b00b8050026812801912881a0d002844820583400a10307c20ca063012808d0287c20ca0257c03a105f02f007c03cf807460be01f74037705900cb7a1a882c0061bb0d3416003090c44906f017b5019282981480260126482fb0500082d2047003ad415fc13801cb4c09c00e5a82bf8260031698130018b00092045021802400a0030012c015541240900090042bf1554124012b00090045021802000a0030013b51cfc1e40f003901c3a083c81e007203876a3a083c80e5da0e7e0f203974307901cbb51d041e0070e860f003870307503981c806a0330193a11c5c1d40e6035019ba11c0c1d40e40350193a01c5c1d406ae8470307303900cc064e80717073019ae9169c14409e011007ae916a4144022,0x127c123d120b119c112d10e31099102a0fe00f960f4c0f020eb80e540df00d590cf50c910c2d0bc90b650b010a9d0a3909d50971090d08a90845081307e107950763071806e706b606850654062205d705a605820550052b04f904d4046e042203f0038a033e02ff02cd029b02760244021f01c6017a012e00fc00b0007e00320000) else (0x1fe0bf04fc041fe0f1a0020007c03c01c00c0041f407a02dc405e02dc405a011f407602db803c010007d03881b80a002de2031016f202900cf2037014f2035014e2029008f901c80a7101680a7880c405302079030c081f40f30207f03efd01e80ee040fa0618103e81c71017804708084023080640230807c023c40620118002f81780b80580282020b9b9050df82e6e41638404201fac03601700a004d02500f006002d0150032c007d03081700b60500278083b81760af056823805de20ee076038419e0b003878833c17c0af055029805de007103601840bc05c028013c05e020cf051024812208fb002000c205c02d814009e020ee05f02bc15a08e04580ba20050014808002200e0064400a002f010004401c00caa806e02f014005e02000f804401c00c0025800e206102f01700a00209700ec05e02d013003b7013a09a04a0230039d08e060ea07303900c98801dc0cf05f02c01540a204900ba7812c01f748aaa0a204f008803c0128003c41dc0ec072035019e0b00384001fa0f207883901a80cf05802880e10007e83c81e20e406a034019e0b005101c3a01c5c0d4066c945f9077033c17c0b00510278074036017007ae8027804401e8f017807c02000f805801dd00e2e0a3ddc6c506d035ba11c0c1c806a0330193a01c5c0e206f027f4038b81bc09e02f,0xf550f330f100eb90e980e780e580e380dd40db30d930d730d530d330d120cf20cd10caf0c8d0c6b0c4a0c280c060be60bc50ba50b850b640b1a0b040aef0ada0ac50aa40a1a09b6096d091708c10844080807a4074e06f706a0061305bc0572052904dd046a044903f0037f03010276024401aa0178012100fc00ca007e003f0000))) else (if page < 15 then (if page < 14 then (0x2c415e0adb10578246fc16e0aff105882bff01d80dff01d807e0407ff8087f018fe03dbd058de82ec15bfa0bd04efe82f415b4209d04cd88286f41430207f038c081c40c302079038df82dc13f7e0af04fdf8286fc1637e0bdfe03f01dff01f80de040fe079fe03f00fc081fc0c301050c041630105ec0417f010788386020f9070c041f20f18083f41c30107e83c7e80f406be80d405be4072037f203900cc201f00ce10108067f01d80bff80fc05ff80bc03fc406202fbd0568276f417609da104e82468413e09dbf05d82befc17609fe10508277841420918003fc1fa0e505dff82fc16ffe0bf057c041fe0f98083fc1fbfe0bf05dc041fe0e1,0x7d607b407920770074e072e070e06f906e606d306c006ab0689066706450623060e05f905d705b505930571054f053a0525051004ef04ce04ac048b04690453043d0427041103ee03cb03a80385036203410321030002df02bf029e027e025d023d021c01fa01d801b6019401720150012e010c00cf00ad008b0068004500230000) else (0x1fc0e2050027813407803001680a8019bb42000fc07903501a00cf05802040fe07203801929c12e03901b80c805e028013c09403e01800bc05a0220090038014004c400db067828814009a017008803d55025c11e037017806002f010007c01c004b801fc0e206e028013406002df106f033c15e0a004f823805c01e9701fc09e03001780b401c00b9701fc0dc030017809801d7e07f01fc0e606e02f70033c14009303000b803d1e03f813c03e01a008803afc0fe03f81e80ec06e02f7f02000fe079037017807c03c01b80c00410003e01e00c005202000c804401c00cf207083741b20d406782f814009f049023803d9201740b601fef033c15e0a004f826803d1002800a4040019008803a2005002780a403e0110044001c20de06e033c1230007083781b00cf048f6b07f03e0103e40ee07202f815e0a9051024811c02e8f02780fe04f00f806802200eb803c010007f03881b009e011cf057828013e09300f6782e413e09300f58824e8007f03880f80780380148082fc0fe03f81d80dc05e01eff83e81dc0e706f02dc0fdfe0fa07b03b81bc07eae04001b807c03c01b80c005e02a01480825c0ae03701ac07c02f016803a020ff06e83681a80ccad04e824c123dc0cf05f02bc154091bf01fc0ec06e030817803ffe0e407083701a80cf05070833c13e09a04b023803dc20cf05f027c12c08e00f40017807c03c01c00c004001f00d003ae416a099b905b82660407b02039b105682a6e4152099f905c82a7e41720b5f905c82dfe41720998083f41f3620a9048d882b4123e80c604063e20b1048f882c4153e20b1056e2021f404302021,0x12a9122d118610a0102d0fa00f3c0ecc0e680e110dc70d710d1a0cc30c390bbc0b250af30a9d0a4609ef09a5095b092908ac084807e4079b075f074a06e6068f063905f00566050204b80489044003e90393033d02e7026a02480226021101fc01da01b80196017401520130010d00eb00c900b600a1007f005d003b002800150000)) else (if page < 16 then (0x31004041e80b204a00d3a11c0c38e0e4064819009fc0c1e40e405181931003ac19e0be056824805d7e0b803f81e008003f81c40dc06c03381780a10007e83cc1e00e406e0332020ee057828c05d0007f83b81d40de06d82bc14c0a2047022805dc70738326aa071c19204f0024001fe0f207583781ac0d406782bc11c02e8003c41dc0e806802beaa83f814407e03981680ac04d0114001fe0f307083781b00d0d8a0e607203580e406603201680adf80dd06d035019809c8003881b80d605c027813406000ce2e10007e83c81d60e406a033c160072038019a000ff07e83b01d60de06e033c0f90007e03c41d40e7072035019e0cc0384001c20da06b03501a00cf06482800b405602a008803c018afc0e1068033c1920ad0510248020004bc05802b41540a40464001fe0f207883a81ce0e406b035019e0cc0387f03f00fe07d03d01b80d805c027813409403e01e0032000fd07d03d01e20ad8003fc1f40f6078838419f0007903a81c80da06b035019e0c903901c00c805a02b7f83e81f00f207883981bc0d6067c001fe0f107503a01c80db06a033c19807088013c09a02f01000440190007f83c41d60de06d83581a80cf064c001e40e1067824c12204f00f4001f20f107703901a80cf06482c33c14409f049023f8e0cf064e781c40dc06c030817009e04d01780800193c06702f014009e04a01800bc04001f00d003afd03c41d60d4067832414202c01479035019e0be050027c134092047007ae00f003c81c40dc06702800c3a81cc0e406b02400b40560268088021e40ea07303901ac09002b0134021e40f107583901a80cf06482c015a0a9c900b901b00a2000ff075836c19e0be8003c81e20e406a033c1920b0054828b4e169c1ca022f207883901a80cf06482fc1520a2e820eb072036c0ce05002780bc04c020008803381992025c100079839017c0b8033819009e030017803abf0240020004e065d008f03cc1cc0e405c02dc14c06402780d80440200076d03581a80a3d502b01363c09e02f00bc04001f00d003ba01c5c0c205c02d813c09a02f010004401c00ce847030b803c01c808003881b00c805002780c2400d806102e016c0a004f026808002200e0066c02e014009a04a017808002200e0067883b81d40e807203401980b005601b22005002780bc0400110067e83e81e80ec06e01f3c010007103701b00b8050026812806000c,0x1b3e1af21a991a5a1a011969191218d5183d181a17db175017061693163c15c91580151014761405138712c8124811ff116710b6106c10150f630ef30e680e110d930d2f0cbe0c820c5f0bd50b3e0acb0a4e09ea096d08fd0880084e08040786075406e4064a0596056404a30474045203ee035402ba022301a7012a00d3008a0000) else (if page < 17 then (0x33c12008003881b00a004f02580c00400110064e015809a02200ef9039019e0be05802bc15a0a2049023805d0007f83d81e40e406f033c17c0a28003fc1f40f2072038419e0be0514f01e80c205c02d814009e04a010007c03400ed620d402d01580a97401e40d406782f814009a049023804401ef207883901bc0d4067832818c0a204772035019e0b0051028012409104600438185c01fc0f007202000e206c032014009e030e820fe07903800fc060e060f207803900e00648003fc1e40ee07203781b60d0067832417c0a20477801c40d806102e014009e02f010007f1117e4b000f207803bc1c80cf051024812006c02d01580a004d010007c0210007903c41c80d4067832415a0a2bf00e406a033c1920a205002480580220080012000e406b033c14409303801680ac04d0164001e40f107403901a80cf058028afd03901a80cf064828814009e04900b004401e0080013901a80cf06482b41440a00490244021888ba20ee05d823805c02caa81c706b813c009550220071028013c04001100600122009003881400400110070032c0024812004f00f804801e004fe04001fc0f406e02f01700b604a01f006bf81c40a004f010007c0340110066b833c1760a2050027c03d7e07f02000fe07a02f013c05f0007883b81d80e7072035019e0c903871c1ae0c980033c12606002780e803c010ff070827c1275f8114086027807c01e0048003c41d80e406a033c1260708803fc19e093038814009e0200088032000ff07e83b01d60dc056ff833c14009300f6ed08003c41c80d4051024c0c205c02d814009e04d01000338b83f81d40e603881bc09f7c07e01f40f4071036017007955022005002780c004001100600138185f81fc0ea0730390100079032016c09e03ebf03f810007f03c819c0bc03eed610007983c41c20c903c6202bf03f81c20d0067832415c0a204902000fe07a037017809e04d01600800190007083581a00cf064828813e09a049021803d0007e83cc1e20e407083701a80cf06481c00c004fe847172aa05f829c0fe07982000fe05e02d814009e04a0178012000f1076034019e0af0385540bf05381fc08003f819c0bc050027812805e004fd07983b01b9d0c2000ff07983901a80cf03801840b805b027813404000cfe03f81e80e206e03601780b805002681280190007e03c81e20e406a033c1980be057828811c07001779039c1c80de068033c18c0be05802bc1440920177f03c81e00e407083781a00cf066028c1419e0af051828405d7e0afc0e1068033c1920a204901c4062004aaa0e006b03500e606002b0150045dc0e706782f815e0ad051024805d9201e40f1072033c17c0b003f80fc05c022,0x1e9a1e031dc71d3d1ccc1c5b1bc41b851af81a7b19fe1964191818cc182717aa16b5164415aa151f14ae13fa137d132412e51272120e11a8111e10af10590ff50f770f540ef00ec10e680e040d860d2f0cf30c320bd90b750b020a680a0409ab08a90811076c069e064705a0057104b00419036702c3023901fd017000fd008d0000) else (0x8003fc1ca0d7067827012206e030816c09e04d0110080039fe0e505f82700e206e02f016c09a022010007c03800e80039419e09103872835c1a80cf04e016c09a02200e0047a11c5c1d40e603881bc09f0007283841ae0cf04e01f803c01ce406782700ac04d0115c00fe071027813405b0007903c41c80d406783241440a00490244021888ba20f2072033c17c0b00510248062011e8470307201c40de064027f4238185c029c0e404001c40bc0500278134094030007554088013c09a03001000640236003881840b604f0268082e20fe04001fc0dc05e02d808003e00eb083f810007f03701780b602000f803b4019e0b004f8244110010dde16007002000b604f02680800235500fe07103701b00bc05c0278134094020008d840fe07102781340400110076601b00b804f026812805a020008803a000ff079833c13e04fe8470307201c40c205b02781340400110076222e883c81c80cf05f02c014409204701c4063b141fc0f207201c40b4056027813404401f008dc40fe07102d015809e04d011007c023b142c20fe07903c01c808003881900bc05a02b014009e03e0184001c40d804f02680bc0400110066781c40d806102e013c09a02d0100046bf058413c092037017806002f010007c01c004d8a17007f03c81e00e403601900b4056028013c0616003881840b8050027808003f888bf20f2072033c17c0b0056828812408e0176781c40d806102e013c09a030010007c019e20e1068033c1920a2049024409e010afc11e06782480a004f02580bc03e0110060013c41c80de06d835019e0cc06302c01580a204701b39014609c02d015809a01c,0x12d412151164112710aa10510fe00f970f4d0eb50e280dcf0d1b0cb50c5e0be00b620b0c0a9909ff099b091e08d4084707ad0713069505c7055704da044003990335029b0211019400fa00560000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1126 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4793 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x180000020008080000000000010020000000040020800a0000000000510000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4794 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4794 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4794 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4794 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4794 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4794 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4794 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4794 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4794 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4794 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4794 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4794 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4794 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4794 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4794 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4794 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4794 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 38, refAt (1088+i.val)<4794 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1126) : refAt i<4794 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4794, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1126) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4794, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1126
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d181ce8074604f601d18215807460fa201d182088074610ce01d181c080746097a01d18287807460ac201d18286807460aae01d182a5807460a7e01d183068074602ea01d183dd807460cfe087080d2c10d4034b061f00d2c102c034b038102b3406860f2601a1813d8068609c601a181cd80686073a01a1821780686082201a183e0806860f4a01a18433806860cfe01a181c0806860c1a01a1825e806860a7e01a18287806860a9601a182b0806860a1a055680b2c1e4c02cb039900b2c0e7c02cb027b00b2c21f402cb016500d0c141c034301a100d2c1024034b083f00d2c138c034b051900d2c109c034b030500d2c0aec034b037d00d2c2144034b055d00d2c1684034b055300d2c16b4034b054702c04068602ca01a182838068610fa01a182d5806860f2601a181cd80686073a01a181cf8068604f601a1828e8068606fe01a182b1806860f4201a181be8068609c601a182ae806860aa601a182a380686034201a581d880696076601a5813f806960f2a01a582bf806960b0201a5829f806960b5a01a582a5806960aae01a58286806960ac201a58287806960a3601a58303806960fda01a581c0806960b4201a583fe80696081e059480d0c0e6c0343079300d0c14740343037f00d0c158c0343037d00d0c15740343055300d0c151c0343016500d0c141c0343027b00d0c21f4034305ab00d0c1e84034304e300d0c1fbc0343039d00d0c0e7c0343088100d0c15fc0343058100d0c14fc034305ad00d0c152c0343055700d0c14340343056100d0c143c0343051b00d0c15b4034307ed00d0c116c0343040d00d0c1f8c034303b502d04059610fa016582d5805960f26016581cd80596117e016582108059608460165821280596084e0165815e805960612016583d0805960b2a016581bf805960ad20165828e8059610e6016581c080596091e016581c1805960a0a0165803d80596118a01658158805960c62016580d08059604d601658380805960e0a016580d2805960d7a016583608059602ca01d181838074603a201d3835d8074e0d6a01d380ad8074e08c601d381868074e04b201d380478074e118601d3804b8074e019a078080b2c09ac02cb063f00b2c1a9c02cb02fd00b2c0bd402cb047300b2c0594098501a5813580696057a01a58213806960c6201a58247806960a0a01a5820380696061201a58212806960b2a01a5821180696084201a5813d80696118e01a5846180696034a01d381838074e03d201d383ab8074e0eaa01d383f08074e03ae01d3817a8074e0d5201d384608074e053a048880d2c1c04034b06f100d2c09ac034b048f00d2c1414034b007b00d2c109c034b009500d2c0274034b063f00d2c1a9c034b02fd00d2c0bd4034b047300d2c2114034b016500d2c0c0c034b04c300d2c0634034b067f00d2c0994034b030f00d2c045c109101a1815e80686084e01a1846280686056201a1831880686091e01a182828068600f601a181cd806860b5601a183d08068606fe01a182b480686070201a181c180686080e01a182bf806860a7e01a1821180686084201a180ea806860d8201a1836180686034201a581838069603a201a5835d806960d0201a5835a8069602b601a5823180696061e01a5841680696061a01a5812c80696011e01a5805180696012e01a5806680696021e081080d0c1afc034306c100d0c0a7c0343007b00d0c0e64034303f900d0c14640343037d00d0c15740343030900d0c10940343059500d0c10ec0343043900d0c10dc0343042300d0c10840343027b00d0c0a140343009500d0c02740343008d00d0c18bc034301e500d0c04fc034300ff00d0c074c0343046300d0c230c034301a100d2c0c34034b068500d2c1e0c034b030f00d2c0a64034b023f00d2c22f4034b084300d2c0bfc034b055500d2c066c034901a182318068601fe01a1835f806860d8201a1814f80686087601a1821b8068604f601a18066806860ce201a182e78068605fe01a1812c8068203a706c100e9c0a7c03a701d30126c19f4049b06b30126c119c049b030f0126c0c34049b020f0126c043c049b0843018040756057a01d5821380756118a01d58158807560c6201d5815d80756073201d581fc807560a3201d581be807560aba01d582a9807560a8e01d582c0807560b5a01d582d080756091e01d582828075600f601d581cd807560b5601d583d08075606fe01d582b480756070201d581c180756080e01d5818480756084a01d582ca80756087601d5821c80756086e01d5821180756084201d581cf8075604f601d5846380756118601d5825980756060e01d580f48075603a201d58347807560eae01d583aa80756050201d583f080756082601d580ea809360616024d836c80936049a04598187811660146045982448116609a20459845781166117a0459817f811660e22045983728116602b60459822c8178e034a05e3823d8178e04b205e382848178e04de05e3814c8178e005e05e28244c0af4091304390244c10dc091304270244c1094091304230244c0bf4091308450244c1d84091304890346c1b3c08f5024d80f480936057a024d815d80936084e024d81cc8093607f2024d828c8093606fa024d82ae809360aa6024d82a3809360b02024d82d6809360b42024d8247809360a0a024d803d80936080e024d81cf80936053a024d8346809361182024d81818093604d2024d80528093609a2024d837a809360062024d846480936006e024d812681ba6053205d68259c231c096702bd0259c0aec096704270259c0e64096703f90259c14640967037d0259c1574096705530259c151c096705810259c16b4096705a10259c123c096705050259c10ec096704370259c0e7c0967009d0259c1b6c096708b10259c02d40967013f0259c03fc096708cb0259c0c3c096708bd0259c0bfc096707110259c2334096703030259c1ba4096701a50259c09bc0967019b0259c0c040967069f0259c12cc119f06a30269423360d9a08cd808b804ca1197048f0465c232c0a09) (ReplayFast.packedGroup 3 0x6783138019e000a006782358019e004a006780228019e0c16006780358019a03ab026900eac0e5403ab045100eac01ac006d01d1832980746001a01d181cf80746074e01d1800e807460076088480d0c1e4c0343027b00d0c138c034307b900d0c14140343039b00d0c20c4034301a100e8c074403ab043500eac102c03ab08a100eac15b403ab060d00eac143c03ab053f00eac158403ab054b00eac14340aad01a183c980686085e01a182568068203a7029d00e9c1e4c03a7027b00e9c138c03a707b900e9c141403a7039d00e9c0a0c03a700a100e9c20c403a701a100e9c074403a7043500e9c069403a7044700e9c112403a7059100e9c083404a101d184188074602ca01d183c9807460736))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6781cd8019e073a006781cf8019e0822006782568019e0f82006783d28019e0476006784338019e04f2006783448019e0d160067839f8019e07020067814b8019e097a006782878019e0ac2006782868019e0aae006782ad8019e0a96006782a78019e0a7e006783298019e0afe0067829c8019e1122006780558019e0e46006780ea8019e0b42) (ReplayFast.packedGroup 1 0x6781088019e085e006783c98019e04f6006782718019e0f72006782828019e0342006780068019e04d2006780e98019e053a006780468019e050a))))
def a0 : List (Nat × Nat) := [(51,0x4001fe0eb072035819e0a205002480e006e03081700b40560268088040011), (178,0x4e015809a022), (208,0x10007f83901ac0cf05102800e005a02b013404401e), (210,0x74207503981c80d605101900b4056), (232,0x2bf033c124090028013c09a04b017808003e011), (233,0x2000ff072035819e0a205001c00c205f02d015809a022), (234,0x7602f00f8070037010007c02600e), (1126,0xbf03f810007f03701780b603b)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b0014c012c0053005f0014c0124005300290020c0174008300410034c0e4400d3005302d24019e050a006780b28019e04ce006783c98019e073a0067813d8019e047e006780e98019e034200678033801a603ca00698034807a607de01e98206807a607be01e981f5807a60e8e01e9842d807a60ace01e98138807a6000e01e981c0807a609ca01e98433807a60c4201e9830a807a6050201e68034c079400d307930034c09ec00d304e30034c1ee400d305050034c023400d3006900f4c0a0403d303ad00f4c026403d101e583c98079604f601e58271807960f7201e5828280796073601e581ce80796081601e5821580796085e01e58245807960ada01e582b3807960d1201e5828780796070201e582b0807960a1a01e582ab807960a9e01e5806f8079601ba058e8034c1e4c00d3027b0034c138c00d307b90034c141400d3000d0034c023400d302850034c159400d3039d0034c144400d3039b0034c0e7c00d304110034c12b400d3023b0034c10d400d307d10034c219c00d303810034c12f400d3050f0034c158400d3050d0034c155c00d3054b0034c14fc00d3057f0034c14e400d301e50034c09e400d306830034c1a2400d3068b0034c145c00d3054f0034c156c00d301d70034c180400d3003b0034c01ac00d300b10034c166c00d307850034c02ac00d303b50034c0f4c00d303d70034c001400d307230034c168400d3046b0034c009400d1023b83c9808ee095a023b8208808ee051e023b813d808ee09c6023b83dc808ee0a0a023b8006808ee053a023b8046808ee050a023b82b2808ee073a023b8288808ee0736023b81cf808ee0f4a023b83e0808ee0476024d813c809360d06024d8344809360d16024d8433809360e7e024d81c080936052e024d825e809360a1e024d82b0809360a1a024d82ab809360a2e024d82ad809360a96024d82a7809360a7e024d8300809360afe024d82cd809360a72024d81da8093607ae024d82d08093603ae024d801d8093600d6024d8058809360f0a024d805580936000a024d83918093608d6024d8012801a2047f0285011fc1e4c047f027b011fc138c047f07b9011fc1414047f0165011fc099c047f039d011fc1b84047f06d3011fc122c047f023f0126c0fbc049b040d0126c0f7c049b03eb0126c216c049b05670126c09c4049b00070126c0e04049b04e50126c219c049b06210126c1854049b028100f3408fe0f26023f813d808fe09c6023f83dc808fe0a0a023f8369808fe0916023f8248808fe02ca023f834b808fe053a023f8046808fe0aca023f81ce808fe0a22023f82b7808fe0736023f81cf808fe0822023f8256808fe0f4a023f8125808fe086a023f8118808fe0fa2023f8433808fe0422023f81c0808fe0132023f825e808fe0a1e023f82b0808fe0a1a023f82ab808fe0a96023f829f808fe0afe023f8306808fe0a72023f8006808fe014201e48033c1e4c00cf027b0033c138c00cf07b90033c141400cf008d0033c059400cf02670033c074c00cf01a10033c019c047f0281011fc0eb4047f0099011fc07a4047f03ef011fc0f7c047f03eb011fc216c047f0621011fc09c409c901e983c9807a604f601e98271807a60f7201e98282807a6073a01e980f4808fe047e024d822480936088a024d8215809360916024d80d2809360d9e024d82ba80936048a0576811fc1e4c047f027b011fc138c047f07b9011fc1414047f000d011fc0a74047f0565011fc0e74047f0511011fc15bc047f039b011fc0e7c047f0491011fc10d4047f0411011fc12b4047f07d1011fc219c047f0381011fc12f4047f050f011fc1584047f050d011fc155c047f054b011fc14fc047f057f011fc14e4047f0211011fc08c4047f04b9011fc1d04047f0279011fc1a0c047f0689011fc156c047f0517011fc153c047f01d7011fc00ec0f85021181b5808460aee059c80f4c1e4c03d3027b00f4c138c03d307b900f4c141403d3000d00f4c09a403d3039b00f4c0e7403d3042f00f4c104403d304ad00f4c1f0403d307a500f4c06fc03d3023b00f4c219c03d3027900f4c1a2403d301dd00f4c0e0403d3026500f4c12f403d3003700f4c143c03d3003b00f4c158403d3078500f4c143403d3055702a74019e0f260067813d8019e09c6006783dc8019e0a0a006780d08019e001a006780e98019e073a00678033807a6042201e9821a807a603d2023f83e8808fe081a023f817481f22042307930108c09ec042304e30108c1ee4042305050108c02340423039b0108c0e740423040b0108c10ac0423048b0108c15b4042301a50108c09e4042306d10108c1a240423068b0108c143c042305750108c1644042305610108c0834042304f50108c1ef40423050d0108c080c042305230108c155c0423055b0108c197c0423054b0108c153c0423046d0108c150c042306530108c02d40423003f002d407a600ce01e983c9807a604f601e98271807a60f7201e98282807a6034201e98006807a603a601e98046807a6073601e981ce807a6073e01e9821a807a6082201e98256807a60fa201e98433807a6070201e9825e807a60a1e01e982b0807a60a1a01e982ab807a60a9601e9829f807a60afe01e9829c807a603ca01e9813c807a60da201e98321807a60d0601e98344807a60d1601e9828b807a60a9e01e982ad807a603ae01e98329807a6007601e98030807a6003601e9802d807a604aa01e98136807a6007e01e982a1807a603fe019880f2c124403cb029d00f2c0a1403cb087900f2c092c03cb021f00f2c088403cb023100f2c08f403cb075f00f2c156c03cb051700f2c075c03cb00b100f2c02ac03cb065700f2c197c06e501d781348075e0c1601d7801b8075e072601d780128075e005a01d782d0811aa00cf02850033c059400cf02670033c1e4c00cf039d0033c09ec00cf042f0033c019c03af03ef00ebc103403af03df00ebc0fac03af074700ebc216c03af056700ebc09c403af000700ebc0e0403af04e500ebc219c03af062100ebc185403cd) (ReplayFast.packedGroup 4 0x4ad0001c0e04000704bd0001c143c000705610001c1434000705570001c00a4000704f30001c0834000707c50001c0ff4000702010001c1f1c0007041d0001c08f4000701cf0001c145c0007025b0001c0104000701550001c1a5c000706090001c00a40007020d0001c0a74000703e30001c10cc000704ad0001c19fc000702490001c09ec000704e30001c10c4000707950001c1f14000702010001c10b4000702970001c0894000702690001c0fd4000703f70001c01040007054f0001c13cc000703fd0001c1f1c0007041d0001c073c0007025b0001c08c40007041f0001c0a640007054b0001c080c000705430001c0f84000704530001c0f74000707b90001c14140007008d0001c1314000700030025c037c009700dd0025c17fc009705750025c1654009701630025c15dc009703d10025c0be4009700990025c195c009706590025c1d6c0097012500904010604e600418344818d2000704f30001c12b40007020d0001c09ec000704e30001c1f14000703fd0001c0804000707c70001c1074000701cf0001c096c0007041f0001c152c0007053f0001c0a740007060d0001c19fc000704c50001c1d74000702490001c000c0a9d00298219800a60652059a8001c1a94000702970001c194c000702610001c14fc0007053d0001c14ec0007027b0001c138c0007039f0001c1f14000702890001c0804000702030001c0894000705430001c058c000705a90001c1d6c000700030014c19b40053))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x27b0001c138c000701650001c0e6c000700670001c0f74000703f50001c0f84000703e30001c10b4000704310001c10cc000703f70001c1fec000707950001c18240007) (ReplayFast.packedGroup 0 0x705650001c0e74000705110001c1e4c0007))))
def a1 : List (Nat × Nat) := [(1,0x2000ff072035819e09003801840b40560268088040011), (20,0x3a083c0146070), (32,0x1fe0f106782bc1540a6), (235,0x15f823c09202f00f8076037010007c01c004), (242,0x2000ff07983901ac0cf03781680ac04d), (264,0xe7e0fc07903c00f8070)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d3804f8074e0d8a01d382ab8074e0a9601d3829f8074e037e01d382148074e011a01d383068074e02ea01d383ae8074e00d201d3836b8074e0ef201d3813c8074e0ab601d383298074e001e01d380708074e03a6020582368081605020205804c8081603ba0205811a8084203a7056f00e9c055c03a700b500e9c04fc03a7005b00e9c1db403a7004700e9c166c0b09015781b78055e0af2059c80a5c1e4c0297041100a5c06fc0297042900a5c000c0297027b00a5c138c029707b900a5c14140297056500a5c0e740297051100a5c0e6c0297051d00a5c0dfc0297056300a5c0df40297055d00a5c12bc029704f300a5c217c029701d300a5c09e4029706d100a5c1e7c029704f500a5c085c029707bd00a5c184c029703fd00a5c0a34029701cf00a5c096c029707bb00a5c13dc029701e900a5c15fc0297060d00a5c14e40297015700a5c020c0297014b0102c155c040b050d0102c1584040b050f0102c15ac040b05010102c0e04040b00e10102c058c040b05550102c15dc040b05130102c02641145014b83dc8052e0a0a014b80a5808160a9e0205804c8068202af079300abc09ec02af04e300abc1ee402af050500abc028402af041100abc06fc02af042900abc023402af028500abc0e6c02af039d00abc055c040b05570102c1434040b05610102c143c040b056b0102c1404040b03810102c1b14040b01630102c15dc040b05230102c0264040b00ab0102c04fc040b076d0102c20940fc50157812e8055e0a96015782a78055e0a26015780e88055e000e015680f4c023403d3039b00f4c1e4c03d3051d00f4c0dfc03d3056300f4c0df403d3055d00f4c154c03d3039d00f4c14fc03d3054100f4c152403d3054b00f4c155403d3000700f4c19d403d3062b00f4c155c03d3005f00f4c04d403d3050d00f4c158403d3050f00f4c140403d3009f00f4c038403d3076d00f4c1dbc03d3004303f14074e0f2601d3813d8074e09c601d3842f8074e09e601d382578074e082201d380df8074e085201d380018074e0f7201d382828074e011a01d382b28074e073a01d382888074e02ca01d381cd8074e024a01d380508074e028a01d381408074e075a01d381d18074e013201d380908074e0aee01d380b18074e070201d3825e8074e0a1e01d382b08074e0a1a01d382ab8074e02ae01d380d08074e0a9e01d3827b8074e0df2048280d0c1804034300e100d0c14940ae5016382ba8058e0ae2016382c38058e077a059880abc003402af026900abc0e7c02af054b00abc14fc02af051300abc15fc02af067500abc14e402af04ab00abc00ec02af008900abc021c02af007900abc073c02af04f700abc153c02af062700abc1e4402af039502d0405160f260145813d8051609c6014583dc805160a0a014580508051610be0145827980516095e0145821480516000601458046805160aca014581ce805160a22014581cd80516028a015780a58055e0aae015782868055e0ac2015782878055e0a02015783628055e0d8e0157824f8055e08da015783f18055e027e04ca80a5c1ee40297050500a5c020c029700a100a5c00340297008d00a5c0a140297027b00a5c152c0297051300a5c19d4029708a300a5c12ac0297028d00a5c02bc0297081900a5c086c029700ab00a5c153c0297020100a5c197c029706c500a5c18040297057d02b9405160f260145813d8051609c6014583dc805160a0a0145805080516001a0145842f8051609e60145825780516085201458046805160736014581ce80516028a014b82ab8052e0a1a014b82b08052e0a1e014b82b58052e0a02014b81c08052e0d8a014b83638052e0ae2014b82368052e015e014b809f8052e0176014b83998052e0eda014b82cc8052e0fc6014b81e38052e104a014b80438052e0a46014b81d38052e0f7a014b813a81192028b028500a2c0e7c028b054b00a2c14fc028b051300a2c15fc028b000700a2c19d4028b053900a2c1194028b003b00a2c02bc028b00ab00a2c1bcc028b060b00a2c0e4c028b05a100a2c189c028b054f00a2c13dc028b06f90241404960f260125813d8049609c60125842f8049609e601258208804960f720125828280496011a012581428049607360125828e8049606fe012582b18049606fa012582ae804960aa6012580b280496073a01258034804960c1a0125829f804960a82012582a580496000e0125833a804960aae01258286804960ac201258287804960ad6012582808049607020125836280496013e012582b88049601ba0125823280496015e012580558049605020125804c80496024201258191804960aee05988090c1b9c024302050090c08d4048500dd812d80376001e00dd82aa803760df204828034c05d400d307bb03d84000e0aca000381ce8000e0a22000383c98000e04f6000382718000e02ca00038001801a604ba0069834c801a609da006980348037607c600dd821680376086200dd8219803760f2a00dd830480376095a00dd8014803760e1600dd81068037609ea00dd810b803760f7a00dd820180376051a00dd83e38037602ae00dd811880376029e02088034c1e4c00d304ed0034c1a6400d3025d0034c09ec00d304e30034c0e7400d300670034c103400d3040f0034c1d1c00d307370034c159c00d304910034c0e0400d308670034c20dc00d304f50034c1ef400d306130034c0a3400d301fd0034c100c00d302090034c056400d3043f0034c12340f8d006782768019e0f72006782828019e0c62006780258019e0da2006782458019e0922006782088019e095a08648025c18c4009704ed0025c1a640097025d0025c21b4009701590025c052c0097014502704000e0f26000381cd8000e073e000380018012e0f32004b829c8012e0096006782878019e0ac2006782868019e0aae006782a58019e0a7e006782bf8019e085a0067821881eb2009707930025c09ec009704e30025c0e740097056d0025c15ac0097040b0025c07bc009703810025c219c009707c10025c1f440f55) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x50d00e9c155c03a7054b00e9c055c03a706c500e9c027c03a701d30102c1b1c040b000d0102c086c040b00ab0102c04fc040b0205011dc132c0477049f011dc166c0b09021b80068086e011a021b81408086e0132021b81088086e0dce021b811a8086e0486021b81038086e03ba021b82898086e04ca021b833a8086e0ed2021b801d812aa040b02690102c055c040b06c70102c027c040b06c50102c0234040b01650102c099c040b039b0102c0e74040b00b10102c04fc040b00bb0102c182c040b00370102c1ccc040b076d0102c04cc040b03930102c0994040b02990102c17b4040b05fb0102c0774040b03c70102c0784040b00870102c0844040b007f0102c0444006501d382b78074e02ae) (ReplayFast.packedGroup 2 0x297079300a5c1044029701bf00a5c0a2c0297042900a5c000c0297027b00a5c138c029707b900a5c14140297008d00a5c0a140297056500a5c0e740297051100a5c15bc0297016500a5c0e6c0297014b00e9c219c03a7038100e9c12f403a7050f00e9c158403a7))))
def a2 : List (Nat × Nat) := [(1,0x8003fc1c80d606781c00c205a02b0134044020), (37,0xe406a033c1920b00510274124091), (51,0x4001fe0e406b035019e0c90510274124091), (52,0x3c81b60d406782f81440a004f827412401e), (110,0xc445f908003c41d60d005f013c02200f), (144,0x8003f41e20eb06e036c13a07c), (146,0x8003f81e40f107583901ac0cf05f028814009203081680ac04d011008003c011), (162,0x8003c81e20eb072035819e0be05102480e006102e01680ac04d011008003e011), (165,0x2000f207583901bc0d6067828814009203801840b40560268088040011), (171,0xe7e0fe07903c00fc070), (177,0xed470307903981c8064), (208,0x1c5c1fc0fc03e01bc09e02f), (244,0x5d107f03c81cc0e406b02b81580a803081680ac04f026808002200e), (269,0x39f97e02000f207803ac1bc0db06502740fe07003081740b404f026808003e011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46d00ccc0eb4033303a300ccc0aec0333001d00ccc1e140333062b00ccc007c033302b100ccc09d40333054f00ccc150c0333025500ccc190c033301ff00ccc064c033102bb836380aee026a02bb812b80aee099602bb806d80aee0b3605888158c152c056307850158c18ac0563054f0158c150c0563047f0158c13dc0ea1025783638095e001a025781cd8095e07320257801d8095e01120257809a8095e0ed2025783058095e010e025782658095e072a025781c58095e0bde03a08126c1b1c049b000d0126c027c049b06c50126c0234049b039b0126c0e64049b00b10126c04fc049b00bb0126c01fc049b07690126c182c049b04cb0126c01f4049b00db0126c0e54049b05ef0126c021c049b038b01d0408ee0aae023b82a5808ee0a7e023b804f808ee0d8a023b812e808ee011a023b80b2808ee0f26023b81cc808ee073a023b8306808ee0296023b80ba808ee0d26023b836b808ee04f2023b83bc808ee0a2e023b82ad808ee0ca6023b8007808ee01c2023b811d8093608da024d81d6809360746024d800e8093600be024d804480936026a024d83b78093609a6024d8043809360996024d80228093600aa024d82fa80e82047700e1011dc003c04770653011dc097404770399011dc0e74047700af011dc02d40477013f011dc02ec04770465011dc006c0477076f011dc134c047704cb011dc0e9c04770387011dc0154047705f5011dc0e84010d011b83c98046e04f6011b82718046e086a011b80dd8046e050e011b812e8046e0f72011b82828046e011a011b80b28046e0736011b81cc8046e073a011b82578046e09e6011b842f8046e03fa011b83ec8046e1082011b827a8046e0fd2011b814d8046e03c2011b83738046e051a011b813a8046e0da2011b808d808ee0afe023b829c808ee0296023b8006808ee0142023b811d80936075a024d81d180936003a024d801d8093600be024d804480936026a024d811f809360a1a024d82b0809360a1e024d8280809360d8a024d8363809360ed2024d8265809360c16024d81ca809360bf6024d82f78093601b6024d804380936071603a0811fc09a4047f0267011fc0e7c047f027b011fc155c047f054b011fc153c047f0513011fc1a84047f0791011fc182c047f0265011fc0e54047f0183011fc1684047f04e5011fc0fa4047f03e7011fc095c047f03e5011fc11ac047f086f011fc0e24047f0419011fc188c047f01b5028b408ee0142023b8006808ee011a023b8142808ee04ce023b83c9808ee0736023b81ce808ee0382023b82ab808ee0a1a023b82b0808ee0a1e023b8280808ee0d8a023b8055808ee0162023b8057808ee0ed2023b8232808ee04ca023b812c8060a0383000d00e0c09740383027b00e0c152c0383054f00e0c144c038301d104514052e00d2060c808dc023402370553008dc1e4c0237039b008dc0e740237053f008dc15040237054b008dc155402370007008dc155c0237000f008dc1e140237050d008dc017c02370135008dc15840237050f008dc1404023706c5008dc027c023700e1008dc1a8c023704d9008dc132c02370843008dc1cec023705f7008dc0a640235012583c98049608220125812e8049600060125813d8049609c6012583dc804960a0a0125804680496050a012582b280496073a01258288804960ade012580b28049604ce012581cd80496073e01258145804960296012581418049603e20125820d8049608320125820a80496024a01c184338070602ae01c181c0807060d8a01c1825e807060a1e01c182b0807060a1a01c182ab807060a9601c1829f807060c1a01c18006807060d8e01c1803f80706015601c181d680706074601c1804c80706042201c1837380706048601c1810380706030601c182898070609ca01c1833a8070604ae01c1825580706007601c1804480706026a01c183b4807060c1601c1826580706072a01c182fd807060be601c1824f8070607160086803fc1b1c00ff000d003fc1b1400ff025d003fc023400ff039b003fc0e7400ff039f003fc02c400ff00af003fc04fc00ff00bb003fc1da400ff060b003fc132c00ff0395003fc17ec00ff049f003fc1ccc00ff03c7003fc021c00ff03a7003fc01fc0383001f00e0c0e140be5012580a580496091a012583c98049604f601258271804960f72012582828049603960125820880496082a0125820d8049603820125814180496011a012581cd804960a3a012581bf804960ac6012581be804960aba012582a98049602ca0125842f80496024a023b8006808ee03a6023b811d808fe028a023f81d6808fe0132023f83e1808fe08ca023f8090808fe101e023f833a80ce204770267011dc1b3c0477079f011dc060c04770259011dc18ac04770465011dc19d40a8901d383c98074e04f601d382718074e0f7201d382828074e001a01d381458074e082201d380018074e011a01d382b28074e073a01d382888074e0ade01d380b28074e073601d3801d8074e011201d380578074e026a01d380e9808ee0746023b804c808ee0242023b8102808ee0d8a023b8363808ee0ed2023b8265808ee072a023b82fd808ee093e023b8043808ee078e07328102c0de4040b052502cb4074e000601d383c98074e04f601d382718074e0f7201d382828074e011a01d381428074e028a01d380558074e0da201d3832b8074e0cbe01d383628074e0f7a01d383098149a024b07930092c09ec024b04e30092c217c024b07b90092c1414024b014b0092c072c024b04110092c07c4024b01c10092c0a0c024b04290092c000c024b008d0092c0a14024b039b0092c1474024b037f0092c158c024b037d0092c1574024b05530092c0e74024b012500e9c183403a7027900e9c1b4403a7079f00e9c14fc03a7054100e9c152403a707bd00e9c184c03a7054b00e9c19d403a7055700e9c143403a7056100e9c143c03a7056b00e9c140403a7038100e9c1b1403a7016300e9c148c03a7057700e9c199403a7009900e9c19e403a700ab00e9c02e40cf5) (ReplayFast.packedGroup 3 0xdd82ae80376073a00dd829f803760a9600dd82ab803760a1a00dd82b0803760a1e00dd82b580376070200dd843380376095e00dd82798037610be00dd827a80376042e00dd8309803760f4600dd80fe80376051a00dd81048037601ba012580f48049604e60125827b8120a02370793008dc10440237025d008dc000c0237027b008dc138c023707b9008dc14140237008d008dc15940237039d008dc14440237056f008dc0e6c0237051d008dc0dfc02370563008dc0df40237055d008dc049402370435008dc0a1c023701bb008dc046c0333086700ccc055c0333038100ccc1b140333009f00ccc12f40333050f00ccc15840333050d00ccc155c0333054b00ccc08ec0333000d00ccc09340333))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d0092c0e6c024b051d0092c0dfc024b05630092c0df4024b055d0092c154c024b04af0092c13cc024b085f0092c085c024b06130092c0a34024b02090092c0514024b02810092c0eb4024b01d30092c0074024b062b0092c19d40f6500dd83c98037604f600dd8271803760f7200dd828280376073600dd828e8037606fe00dd82b18037606fa) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7930092c09ec024b04e30092c1ee4024b05050092c0594024b011b0092c1a5c024b00030092c1b84024b06d30092c0374024b060d0092c0284024b000d0092c0974024b) (ReplayFast.packedGroup 0 0x24b))))))
def a3 : List (Nat × Nat) := [(63,0x16103f81a80c205e02d015809e04d011008003e011), (110,0xba210007f03c81c80d606782f81600a204901c00c205a02b0134040011), (141,0x8003c81c80d6067828814009203801840b40560268088040011), (146,0x8003c81e20e406b033c14409203801840b40560268088040011), (165,0x2e803c81b60d406782f81440a004e824804401e), (224,0xc4057e06782b815809203601700a004f026808003e011), (258,0xe7e0fe07e03c80fc07c), (287,0x1920afc12e08f03c81e20e406e036c1a80cf06302f81780ae056028814009d04902400bc04d010007c01c00c), (294,0x16106301fc0cc06102d015809e04d011008003e011), (299,0x88831810007f03701980bc05a02b014009e04d025008003e011), (344,0xc40110079039019e0be05102480a004f010004401c00c), (349,0x38b84441e40f0075031810007f03801980bc05a02b014009e04d025008003e011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f842e8013e04ea004f83688013e0dd6004f83898013e0dfa004f80a58013e0a86004f82a78013e04d2004f83638013e002a004f80708013e1122004f82368013e0502004f81d18013e0756004f804c8013e0422004f80458013e024a004f82cd8013e0c22004f81458013e009e0145839d80516090e014582f280516053202428092c0384024b03b50092c132c024b05a10092c04e40969008b80708022e002a008b81348022e0086008b83da8022e0ede008b81ca8022e01160125809c804960b420816806ec1e4c01bb027b006ec138c01bb0165006ec0374024b042b0092c10bc024b07ad0092c1c2c009500dd83c98037609e600dd81cd803760a3a00dd81bf803760ac600dd81be803760aba00dd82a9803760a8e00dd82c0803760a7600dd813d8037609c600dd83dc803760a0a00dd80468037602ca00dd81ce80376073e00dd820880376095e00dd842f80376016600dd805080376023600dd83cc803760a7200dd82bf803760a7e00dd82a0803760a9600dd82ab803760a1a00dd82b0803760a1e00dd82b5803760a0200dd81c0803760d8a00dd806e804960d8e012581408049607460125804c80496024a014583d580516050e014580dd8051603fa0145827a805160fd20145813a805160e12014582aa805160a920145800a8051601c2014580a280666076a01998265806660b460199809c812d2028b001500a2c0e6c028b039900a2c0e74028b059500a2c162c028b073b00a2c0184028b008b00a2c182c028b008700a2c0e4c028b038b00a2c17bc074101258214804960242012582bb8058a01bb039d006ec1e4c01bb039b006ec152c01bb0557006ec143401bb0561006ec143c01bb0501006ec1b1401bb027b006ec138c01bb07b9006ec141401bb00a1006ec13cc01bb008d006ec0a1401bb051d006ec0dfc01bb0563006ec0df401bb055d006ec0374024b02870092c07f4024b07e90092c1554024b06a10092c0054024b00e10092c02ac024b00b10092c02d4024b013f0092c182c024b04970092c132c024b039302fd4046e0d3208ba806ec1e4c01bb027b006ec138c01bb07b9006ec141401bb00a1006ec13cc01bb008d006ec0a1401bb039b006ec147401bb037f006ec158c01bb037d006ec157401bb039d006ec152c01bb0557006ec143401bb0561006ec143c01bb056b006ec140401bb0381006ec1b1401bb06c7006ec058c01bb00ab006ec02d401bb013f006ec132c01bb07e3006ec127c01bb0825006ec1ccc01bb0523006ec0f2401bb0201006ec1ef401bb07e9006ec09d401bb0555006ec005400b500b383c9802ce082200b3813d802ce09c600b381cd802ce0a3a00b381bf802ce0ac600b381be802ce0aba00b382a9802ce0a8e00b380b2802ce073e00b3805b802ce117600b383cc802ce0a7200b382c1802ce0f7600b38034802ce016600dd836880376037e00dd842c8037603fa07aa805bc1a64016f0697005bc1e64016f0583029c402ce095e00b38279802ce117600b383cc802ce0a7200b382c1802ce03e200b38034802ce039e00b38368802ce07fa0858800bc0a14002f0165000bc099c002f0793000bc0e74002f027b000bc0974002f00170059c0fbc0167040d0059c0f7c016703eb0059c103c016707470059c216c016705670059c09c4016700070059c0e04016704e50059c219c016706210059c18540167028100f34005e0006001783c98005e04f6001782718005e0f72001782828005e011a001781428005e02ca001781cd8005e073a0017806e8005e0892001782058005e088a001782158005e085e001781498005e0ada001780d28005e0a1e001782ba8005e0b22001782b08005e0af2001782868005e0d8a0017804f8005e0aae001782a58005e0a7e001780388005e01560017805d8005e002e00b38306802ce001a00b3803f802ce077600b3803e802ce01b600b38126802ce037a0086800bc0594002f0071000bc1eec002d00718140801c60132007182bb801c60dce0244800bc0594002f0697000bc155c002f054b000bc1e4c002f027b000bc138c002f07b9000bc1414002f009f000bc1b14002f04f3000bc0234002f0285000bc099c002f039b000bc0e7c002f00ab000bc02bc002f00b7000bc005c00e300190038c096400e300070038c001400e305130038c1a7400e307cd0038c079c00e305770038c060c00e302650038c13a400e301730038c094c00e305170038c17cc00e306cd0038c044400e306590038c0e5c00e1001982a5800660f7200198282800660f0a00198315800660a9e001982a180066041e0019810181fa2002f00b3000bc152c002f04f3000bc09ec002f04e3000bc1ee4002f0505000bc003c002f061b000bc153c002f06f9000bc083c002f0819000bc1b54002f01a9000bc13d4002f07bd000bc0a34002f026d000bc0a24002f0203000bc148c002f05cf000bc150c002f0665000bc0064002f0017002440376000600dd83c98037604f600dd8271803760f7200dd828280376011a00dd82b280376073a00dd8288803760ade00dd80b280376073600dd820880376023600dd836f803760dc200dd8369803760d2e00dd806e804960afe01258306804960a7201258006804960142012580928051610ce014580ab8051607020145836280516097a01458287805160ac201458286805160aae014580a280666086a01998143806660376019981268066608da019981d68066607460199815d80ac2028b079300a2c0e6c028b039d00a2c219c028b038100a2c12f4028b050f00a2c1584028b050d00a2c155c028b054b00a2c15bc028b015700a2c1b1c028b06c500a2c09ec028b04e300a2c1ee4028b050500a2c0284028b000d00a2c0234028b016500a2c0e7c028b028b00a2c06fc028b007f00a2c11b4028b028100a2c0eb4028b03a300a2c0264028b021b00a2c0ac4028b021100a2c1064028b01cb00a2c00ec028b008900a2c04d4028b024300a2c1da4028b04cb00a2c1104028b039500a2c1f74028b061d00a2c1684102d) (ReplayFast.packedGroup 3 0xdd83de80376051a00dd80fe80376041200dd82a580376089a00dd80b180376087e00dd82a1803760aee00dd8038803760a4600dd8331803760cf200dd8055803760cca00dd805c803760cf600dd813c8013e0d460800800bc005c009f00030027c0e74009f00dd0027c1644009f004f0092c10ac024b042f00d24013e0006004f800b8013e01ba004f83c98013e04f6004f82718013e0f72004f82828013e011a004f82b28013e073a004f82888013e0ade004f80b28013e0736004f81cf8013e0822004f84338013e02ae004f81c08013e0d8a004f804f8013e097a004f82878013e0ac2004f82868013e0aae004f82a58013e0a7e004f82bf8013e0a72004f83cc8013e0d32004f842a8013e0096))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1783c98005e04f6001782718005e0f72001782828005e011a001781428005e02ca001781cd8005e073a0017800b80376081a00dd8207803760e8e00dd842d80376093a00dd82b6803760ace00dd8138803760d8a00dd804f803760a1e00dd81c0803760ac200dd8433803760a1a00dd824c80376106e00dd842c803760c2a00dd83d1803760aae) (ReplayFast.packedGroup 0 0x5e0006))))
def a4 : List (Nat × Nat) := [(11,0x8003901ac0cf05101c00c205a02b0134044020), (12,0x31004402000f1068033c192050010004401c00c), (39,0xc900f2078839019e0be05801fc07e022), (56,0x3b584001f40f404e81840ba04d), (69,0x2bf03f812408003f819c0bc050027812806002f014808003e004), (89,0x10007903c41c80d60678288124056026808803c010), (91,0x2e9028814209d0110078020004), (141,0x8003c81e20e406a033c1920a204e8248122010)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55d003ac059400eb0267003ac124400eb0017003ac14fc00eb054b003ac155c00eb050d003ac158400eb050f003ac15b400eb040d003ac07bc00eb007500ffc155403ff04f700ffc1a2403ff07eb00ffc092403ff024b00ffc10d403ff043d00ffc069c03ff041700ffc107c03ff07f100ffc06a403ff03e700ffc1b8403ff06eb00c1401d60f26007581cd801d602ca0075800b801d60a7e007582a5801d60aae00758286801d60ac200758287801d60ad6007581c0801d60ada00758206801d6000600758325801d60db60075813d801d609c6007583dc801d60a0a00758046801d60a3a007581bf801d60ac6007581be801d60aba007582a9801d60a8e007581ce801d6001e0075806c801d6048200758016801d60a820075834e801d603fe0075813c801d60da60075833f801d60d0600758345801d60b060075803a8085e0ab2021782af8085e0a720217802a8085e0b16021782ba8085e0b2a0217811d8085e076a05a080ffc1b6c03ff024100ffc07bc03ff049100ffc0a7403ff064b00ffc092c03ff07a500ffc085c03ff069700ff40906075a024181d5822520477064b011dc07fc04770045011dc0a34047700cd011dc15dc047701e101214085e086a0217806c8085e001e021780f78085e09220217814e8085e0c960217836d8085e011a021782ae8085e0aa6021782a38085e073a021781248085e0496021781108085e04620217811e8085e0abe021782ac8085e0dee0217802a8085e0b16021782ba8085e0b2a021782bb8085e076a021780668085e01320217830c8011200eb0793003ac0e6c00eb0165003ac005c00eb053f003ac152c00eb0557003ac143400eb0561003ac143c00eb056b003ac0e0400eb056d003ac000c00eb06db003ac09ec00eb04e3003ac1ee400eb0505003ac023400eb051d003ac0dfc00eb0563003ac0df400eb055d003ac154c00eb0547003ac0e7400eb0429003ac1e9400eb0163003ac09e400eb068b003ac157c00eb0075010bc0ed4042f0619010bc085c04770895011dc0eb40089021780f78085e051a021780668085e0aee021780f081f6a008b00d90022c003c008b02730022c192c008b06db0022c0a44008b008d0022c0e7c008b07b70022c039c008b00050022c03dc008b046b0022c011400b5005581398015605220055802a8085e018e04c680ffc036403ff06db00ffc099c03ff039d00ffc105c03ff041f00ffc08c403ff018300ffc096403ff07b700ffc1f7c03ff00cd00ffc162c03ff057702ba401d608520075806c801d6001e007581ce801d60ad6007581c0801d60ae2007582b6801d60c9600758148801d60b2a007583f1801d6008e007583ce801d609f6007581d7801d601ee078c8016c033c1125001783068005e0d2e0017833f8005e1062001780a581042000707930001c09ec000704e30001c1ee4000705050001c0234000705650001c0e74000705110001c05940007039b0001c000c002f00170016c0fd4005b04530016c10b4005b04310016c10cc005b03f70016c0fcc005b07fb0016c1e54005b06090016c0e04005b00290016c12f4005b04f30016c143c005b05610016c1434005b05570016c152c005b053f0016c14f4005b00dd0016c1b14005b009f0016c14d4005b05330016c14c4005b002d003ac1eac00eb0699003ac1c2c00eb0145003ac09a400eb06c7003ac074c00eb014f003ac144c00eb01ff003ac038400eb0677003ac07a400eb046d003ac11bc00eb0281003ac0e8c00eb03ab003ac09f400eb0075010bc072c042f01c3010bc0734042f05b5010bc0564042f05af010bc1714042f0147010bc100c042f0149010bc14a4042f05c1010bc16a4042f0477010bc150c042f05b1010bc024c042f0209010bc086c042f06e7010bc085c04770643011dc08ac04770229011dc0a5c04770241011dc1ccc047701dd011dc04dc04770265001b4085e0cee021781f98085e07ea021783248085e0b7a0217838d8085e0e32021782968085e0bfa021782ad8085e0b720217801e8085e007e05b2803ac09f400eb07b9003ac141400eb03f5003ac0fdc00eb0557003ac074c00eb00dd003ac1b1c00eb009f003ac1b1400eb054b003ac14fc00eb053d003ac114c00eb04f5003ac1ef400eb0403003ac080c00eb0543003ac086c00eb0665003ac024c00eb0217003ac16a400eb016b003ac05a400eb0261003ac057c00eb060b003ac17f400eb0075011dc1abc0cf5021b82198086e0656021b829181662042f06c5010bc155c042f054b010bc14fc042f053d010bc114c042f0093010bc16a4042f0727010bc1ca4042f055b010bc17f4042f06af03b2407fe0e1601ff82a7807fe02a601ff8107806b203d3067700924053e0d3a014f80a781f4a03a7025b00e9c005403a7054f00e9c083c03590145834c805160c1a014580ba8051603e2014580a8805161156014580c580516031a014580a3805160dae047c8016c1ee4005b05050016c1824005b00dd0016c027c005b06c50016c155c005b054b0016c14fc005b03f70016c0fd4005b008d0016c0e6c005b039f0016c0514005b054f0016c1be4005b020f0016c18d4005b07e90016c06b4005b02790016c1b54005b06fb0016c1a54005b03fd0016c096c005b060d0016c156c005b05170016c0664005b046d0016c0eb4005b00190016c00ec005b01350016c1d3c005b060b0016c132c005b03950016c00b403a7002502f940666013e0199803f806660776024c80a2c1ee4028b050500a2c1824028b00dd00a2c027c028b06c500a2c10cc028b008d00a2c194c028b000f00a2c1a8c028b00e100a2c0494028b046d00a2c0eb4028b03a300a2c0064028b005f00a2c0224028b013500a2c134c028b008700a2c132c028b084300a2c04c4028b03c700a2c1654028b03cf02ff404960c120125806e8049601c2012583518049608660125805a80496027e012583b78049609a60125826580496108601258098804960b2a012581e780496079205fe806ec10cc01bb0579006ec0cbc0b31) (ReplayFast.packedGroup 3 0x20780c28081e04fa020782ba8081e0b2a020781448081e0c8a020783718081e0aee0207815c8081e0126020781778081e04560207810f8081e086a02078103820ca03ff03eb00ffc0f7c03ff03db00ffc0fbc03ff053900ffc003403ff064b00ffc097403ff008d00ffc099c03ff039f00ffc00b403ff088d00ffc144c03ff00af00ffc1a7403ff084d00ffc006c03ff025900ffc001403ff018700ffc14dc03ff06e300ffc00040b4d007583c9801d604f600758271801d60f7200758282801d607360075803a807fe081601ff8450807fe0ada01ff8306807fe0a1e01ff829f807fe0ac201ff82a5807fe0a1a0556803ac0a7400eb039b003ac1e4c00eb051d003ac0dfc00eb0563003ac0df400eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x20783dc8081e0a0a020780508081e001a020783258081e04ba0207836d8081e0522020780468081e04ce020782b38081e0822020781c08081e07de020781ef8081e07d6020780ff8081e0502020781d68081e0746020781d58081e0132020783108081e106a020782728081e0112020780578081e01da0207834e8081e08de0207845a8081e01c6) (ReplayFast.packedGroup 0 0x81e0f260207813d8081e09c6))))
def a5 : List (Nat × Nat) := [(1,0x4001c80d606781c00c205a02b0134044020), (11,0xba00ff07903581a80cf051027404401e), (22,0xcf03881840b804f02680b4040011), (34,0x55406781c40d806102e013c09a03e01b80bc040011), (42,0x2000e206e035814009a03e01d80c005e00e), (58,0x2000ff072035819e0a203081680ac04d011008003c011), (110,0x3a083f814607e), (146,0xe2e16107f028c10005e02780c005e00e), (162,0x17401b60d0067832416009d048808803c010), (167,0x1600ad055029013a091), (204,0xb083180fe06102d015809e04d011008003e011), (233,0x620078833c1600aa053013c03e00f), (244,0xe2e16107f028c10005e02780bc05a00e), (255,0x5f82d3033c13a09303881840b804f026808003e011), (259,0x17e0b4c10007f83c81c80da06b033c14409d03881840b4056026808003e011), (269,0x3a083e0146078), (288,0x4001c40ba04f02680bc040011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x750029c000c00a7064b0029c097400a706db0029c0a4400a707930029c09ec00a704e30029c1ee400a705050029c023400a705650029c0e7400a705110029c0e6c00a7051d0029c0dfc00a705630029c0df400a7055d0029c059400a7039f0029c069c00a700530130c093404c302810130c0eb404c303ab0130c026404c302610174c14fc05d3054b0174c155405d305570174c143405d305610174c143c05d3056b0174c140405d3088f0174c0e0405d300d70174c027c05d300ed0174c050405d300f50174c03e405d3084d0174c1db405d300090174c002c05d305950174c17cc05d303970174c0af405d302790174c1bec05d306950174c04cc05d301310174c157c05d305590174c041c05d30115030240af6073a02bd82b880af60eda02bd82cc80af60aee02bd837380af60b2a02bd820680af60aba02bd829f80af60aaa02bd827b80af608fe02bd82a580af60aa602bd83a880af60a9202bd815c80af60a8202bd814a80af60dda02bd836680af600ae02bd82ac80af604de02bd80bc80af6047201b4814ac15dc052b0133014ac0a64052b0245014ac0a54048502b982aa80ae609ee02b9837f8222a052b0295015cc14fc05730553015cc0e740573027b015cc150405730487015cc10a405730587015cc209405730523015cc08740573054d015cc19a4057306af015cc00f400c502618206809860db602618148809860f260261813d8098609c6026183dc809860a0a026180468098607360261828e8098606fe026182b18098606fa026180b280986073a02618306809860d2e026180ba809860296026183bc8098604f202618349809860dae026182ab809860ab2026182af809860a1a026182b0809860a1e026182b5809860a02026184478098607020261806b80986013e026180a080986099602618099809860262026182ca80986022a0261808381812049b040d0126c192c049b06db0126c0a44049b07930126c09ec049b04e30126c1ee4049b05050126c0234049b05530126c0e6c049b039d0126c00b4049b024d0130c14fc04c305410130c152c04c305550130c155c04c304f70130c1bfc04c3050d0130c222c04c305610130c09e404c3050f0130c140404c3009f0130c225c0c49024d8206809360db6024d8148809360f26024d813d8093609c6024d83dc809360a0a024d80468093602ca024d81cd80936073a024d8306809360d2e024d80ba809360296024d83bc8093604f2024d82ab809360a1a024d82b0809360a1e024d828080936013e024d844b8189200a7040d0029c1b6c00a701650029c1e4c00a7039b0029c0e7400a702410029c00b400a7023b0029c140400a7050f0029c158400a7050d0029c155c00a7054b0029c14fc00a705130029c183400a706970029c05d400a7014b0029c09e400a706930029c1b5c00a5023b836d808ee0482023b8007808ee011a023b804f808ee114a06248029c059400a7069d0029c036400a7000f0029c09cc00a7064b0029c097400a706db0029c023400a7056f0029c099c00a707930029c0e6c00a7039d0029c0e7c00a705010029c15e400a7050f0029c158400a7050d0029c145c00a7055b0029c015400a7024d0029c0ebc00a700cd0029c08ec00a7084d0029c081400a705890029c017c00a701e10029c166400a7005d0029c060c00a707e70029c014c04c3014d0284409360af2024d836d809360482024d806c80936001e024d8139809360c96024d814880936011a024d807380936008a024d807b809360fce024d802d809360b32024d8023818420477028d011dc033404770205011dc07840477023501214069e0db601a780468069e0f2601a782b68069e082201a7824e8069e094201a7804f8069e0d2e01a783a58069e094601a780078069e048201a784528189200eb0003003ac1e4c00eb027b003ac138c00eb07b9003ac141400eb039b003ac01d4034f020700d3c069c0477040b011dc122c0477056d011dc1a240477050f011dc153c04770561011dc14340aad01a783c98069e04f601a782718069e0f7201a782828069e000601a7803a8069e040e01a780508069e001a01a783258069e04ba01a7836d8069e011a01a781cd8069e0a3a01a781bf8069e0ac601a781be8069e0aba01a780b28069e073e01a782488069e034e023b82ab808ee0a1a023b82b0808ee0a1e023b82b6808ee0ad6023b8206808ee03de023b81c0808ee0476024d81d6809360746024d804c80936109a024d801d809360112024d807680936116a024d82ba809360aee024d8118809360972024d813c809360d06024d8344809360d16024d82ac809360aaa024d82af809360a7e024d80eb809360afe0538811dc07bc0477040d011dc124404770207011dc02840477000d011dc0a740477064b011dc0974047706db011dc0a440477008d011dc0e740477002d011dc2234047700b1011dc02bc047700ff011dc04ac0477084d011dc0ebc04770005011dc1e3404770575011dc1654047703d5011dc0ed4047703d1011dc085c04770555011dc1a240477024b011dc08c40477012302bb4085e001a0217812e8085e0036021781cf8085e0a7e021782898085e0afe0217834e8085e0a72021782d08085e1166021782358085e0b4e021782548085e070a021783718085e0a86021783058085e0e420217838f8085e04f206488103c0284040f000d0103c0974040f06db0103c0a44040f008d0103c0904040f06330103c2234040f03af0103c02bc109901a782488069e00ea01a7814e8069e000601a783c98069e04f601a782718069e0f7201a782828069e02ca01a781338069e0a9601a7829f8069e0afe01a7829c8069e040e01a782068069e03de01a7810b8069e0a9e01a7827b8069e0d1201a783f58069e049201a781258069e086a01a7820b8069e083e01a7821e8069e0fe201a780d48069e034e023b81f3808ee0dc2023b83758060a042f00a1010bc0034042f0269010bc192c042f06db010bc0234042f039f010bc0364042f0241010bc22441119) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7930130c0e6c04c3027b0130c138c04c307b90130c141404c3089b0130c143c04c305610130c143404c305570130c152c04c3064b0130c1b6c04c302910130c023404c301650130c0e7404c305670130c104404c303810130c127404c301ff0130c226404c303ab04354069e0c9601a7836d8069e052201a783c98069e04f601a782718069e0f7201a782828069e011a01a781cd8069e073a01a782248069e081601a782228069e085601a782178069e0ada01a782b38069e034a01a782878069e070201a782ba8069e0ac201a782bc8069e00e201a782868069e013e01a780168069e0aae01a783128069e0a9601a7807f8069e0a2601a784358069e0d3a01a781468069e019a01a7823d815da00a7) (ReplayFast.packedGroup 2 0x7b03d7001ec0f44007b0353001ec19a4007b06af001ec00f400c502e9810380ba60aae02e982a780ba609ee02e9823f80ba60a9602e9805080ba6001a02e9804680ba6073e02e9801680ba6111a02e9828980ba6016202e9837f80ba60c7202e9843d80ba60a2e02e9813c80ba60df602e980eb8156a04c3))))
def a6 : List (Nat × Nat) := [(30,0x4d01fc0b403f01cc05a029), (41,0x2000f2072035819e0a203081680ac04d011008003c011), (58,0x10007f83901ac0cf05101840b40560268088040011), (211,0x4001fc0f3072035819e0a204e81c40c205a02b0134040011), (259,0x38818409e04d017808003e011), (267,0x17e023c110080028813a09202f014009e04d01800b004402000f804802200a), (285,0x3f81c40c204f02680bc040011), (294,0xc440fe07903901b60cf05101c40c205c02d015809a02e011008003c011), (304,0x2d303f81e40e406d035819e07103081680ac04d011008003e011), (330,0x1dace8470331117442fc13408003f81e00e406e02f015808003f81f00dc05e02680f8064029), (348,0xc445f9079039019e0be056828812402e), (350,0x3819928ba217e09a04b02000fe07903c01c80dc06d833c17c0a204e82000fe07c03701b00bc04d01900c005c00c), (372,0x1920afc0f2072033c14409203881840b804f026808003e011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dd82ab807760a1a01dd82b0807760a1e01dd82b580776070201dd82b8807760f7201dd8282807760a0201dd806b80776081a01dd8148807760d3e01dd844780776028201dd807e8077601f201dd83b680776108601dd82ca807760b3201dd814c8077604e201dd80ba8077603e201dd80348077603ba0295834980a56037e029582ac80a56022a058a8138c059404e305770138c1b9c04e307930138c09ec04e304e30138c1ee404e305050138c210c04e302990138c090c04e3076d0138c1a8c04e3039b0138c14fc04e3054b0138c155c04e3050d0138c158404e3050f0138c15ac04e303810138c0e7c04e3051d0138c0dfc04e305630138c0df404e3055d0138c154c04e305470138c02dc04e3039d0138c160c04e308570138c14e404e30271014ac1e64052b0487014ac012c052b0429014ac1c4c052b07e3014ac1524052b0817014ac0a5405eb0397030c40bbe0db602ef814880bbe0f2602ef813d80bbe09c602ef83dc80bbe0a0a02ef804680bbe0aca02ef81ce80bbe0a2202ef81cd80bbe0a3a02ef81bf80bbe0ac602ef81be80bbe0aba02ef80b280bbe073e02ef812480bbe081a02ef817780bd6014202f5844680bd6027e02f5807f80bd605ea02f982a580be60aae02f9828680be60ac202f9828780be60ad602f9828080be6070202f9806b80be60d8e02f983b680be60e6602f9845e80be6112e02f9809980be60b2a02f9813a80be60d3e02f9802580be60aaa02f983cc80be608fe02f9827b80be60a7202f982bf80be610a602f9844e80be60ab202f9837d80be6022a02f982af80be6020e0604817ac09ec05eb04e3017ac1ee405eb0505017ac023405eb088d017ac03fc05eb06db017ac0a4405eb039f017ac14fc05eb057f017ac14e405eb0799017ac1a6405eb004b017ac217405eb0275017ac1bf405eb00cf017ac22f405eb0863017ac039c05eb0579017ac0d3c05eb0599030140bbe081a02ef836d80bbe052202ef83c980bbe04f602ef827180bbe0f7202ef828280bbe011a02ef82a980bbe0a8e02ef80b280bbe073602ef81ce80bbe073e02ef805b80bbe04c202ef829f80bbe0a9602ef82ab80bbe0a1a02ef82b080bbe0a1e02ef828080bbe013e02ef831280bbe01fe02ef845e80bbe10ae02ef80ba80bbe03e202ef803480bbe0eba02ef813c80bbe0aaa02ef834f8225a04c3040d0130c15fc04c3014b0130c14e404c306d10130c012c0f31024980468092602ca024983c9809260736024981cf809260ada02498208809260a1e0249824e809260ac20249804f809260a1a02498312809260aae0249807f809260a960249845e809260a7e02498289809260afe0249839b809260a7207988032c014c00cb07930032c09ec00cb04e30032c059400cb00650124c103c0493042b0124c10bc0493006703d640196053a00658029801960736006583c9801960a3a006581bf801960ac6006581be801960aba006582a9801960a8e006582c0801960a7600658001801960db60065813d8019609c6006583dc801960a0a006580468019602ca006581ce80196073e006582488019600ca024981408092607560249804c809260172024982068092603de02498033809260f320249829c809260afe0249803a809260a7e02498050809260a96024982ab809260a1a024982b0809260a1e024982b5809260702024982b8809260452024982aa809260d1202498125809260462024982bb80926056605988114c0a44045300d90114c1a7c045300e70114c03c4045300f700d3402e602ca00b98133802e60f2600b981cd802e6073a00b981cf802e60ada00b982b3802e6082200b98287802e6070200b981f7802e607d600b982b0802e60ae200b98286802e60aae00b982a5802e60a7e00b982bf802e60a7200b983cc802e60d3200b980c2802e60dce00b982bb802e605e205988032c124400cb029d0032c014c00cb039b0032c1e4c00cb051d0032c0dfc00cb05630032c0df400cb055d0032c154c00cb05470032c160400cb053b0032c000c00cb06db0032c09ec00cb04e30032c1ee400cb05050032c023400cb01650032c0e7c00cb0065005cc1034017301ef005cc019c01730799005cc14e40173057f005cc14fc0173054b005cc01d4017300a1005cc2234017300b1005cc02e4045300b50114c069c045305550114c1a24045304f70114c1e94045307510114c0ae4045302490114c092c045304350114c1524045305410114c08f4045302210114c1984045305590114c157c045306f50114c19cc0453066b033d4069e04d201a7806c8069e0d3e01a7800a8069e0f2201a783bb8069e072a05a2803ac103400eb00b7003ac160c00eb067f003ac05d400eb07bb03d8401960522006583c98019604f600658271801960f720065828280196011a006580b2801960736006581cf801960ada00658208801960a1e006583a3801960ac200658286801960aae006582a5801960a7e006582bf80196002e0065829c801960142006583cc801960d3200658276801960e6e0065828980196019e00658337801961112006583198019604b2006582518019602a6015a8029c000c00a706db0029c0a4400a707930029c09ec00a704e30029c1ee400a705050029c023400a705650029c0e7400a705110029c15bc00a701650029c0e6c00a7039f0029c097400a7064b0029c01d400a701a70029c014c00cb000d0032c028400cb089b0032c081c00cb050f0032c158400cb050d0032c155c00cb054b0032c153c00cb053f0032c15fc00cb05390032c098400cb040d0032c0ba400cb03ad0032c0eac00cb00990032c213400cb003b0032c0194045300af0114c03b40453046f0114c1d34045300e70114c038c0453027d0114c15e4045302050114c180c045305730114c1664045302290177c09e405df06fb0177c1a5405df055b0177c075c0a2d02298144808a609ee0229823f808a60ea2022982a1808a60182022982be808a600c60229801e808a60a260229837f821ea00c7071b0031c08740451) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x21d81cf808760a7e021d82bf808760a72021d83cc808760d32021d842a808760096021d81388087610ba021d813a808760dd6021d8389808760a9e021d82a1808760aae021d8286808760ac2021d8287808760ad6021d828080876111e021d81c08087601ae021d83638087601f6021d80a0808760ae2021d83b6808760266021d82cc808760532021d82bb8087600e2021d812180876090e021d8214808760fc6021d8412808760a46021d810e80a560aa20295833480a560d5e0744803cc09a400f30291003cc0e6400f3039f003cc09cc00f300d9003cc1a7c00f306a1003cc005400f300e7003cc131c00f300f1003cc03dc00f300fd003cc1e4400f3060b003cc016c00f30087003cc0e5400f3038f003cc0e2400f30079014ac0f2c052b05eb01d040776017201dd8206807760db601dd83c98077604f601dd8271807760f7201dd828280776011a01dd81cd807760a3a01dd81bf807760ac601dd81be807760aba01dd82a9807760a8e01dd80b280776073a01dd81cf80776016e01dd8130807760a7e01dd82a5807760aae01dd8286807760ac201dd8287807760a0201dd804f8077603ba029582aa80a5604e2029583cc80a560a72029582c180a5602ea029580f881d7204e306fd002540776073a01dd83c980776073601dd81cf8077602ca01dd813d8077609c601dd805c807760a3a01dd81bf807760ac601dd81be807760aba01dd82a9807760a8e01dd805b8077604c201dd829f807760a96) (ReplayFast.packedGroup 2 0x8760f26021d813d8087609c6021d83dc808760a0a021d8046808760006021d836d8087600a6021d80328087605de021d81d1808760756021d8140808760132021d80ee808760142021d803c808760172021d8206808760522021d81cd808760a3a021d81bf808760ac6021d81be808760aba021d80b280876073a))))
def a7 : List (Nat × Nat) := [(41,0x8003901ac0cf05101840b40560268088040011), (49,0x4001fa0f9074036016a078), (50,0x8003fc1c80d606782880c205a02b0134044020), (58,0x5d22d383fc1e40db06a033c14409d0110078020004), (60,0x19e08003881b00bc056028013c09a04a017808804001f), (92,0x7903901b80da06b02880f805a02b0134044010), (211,0x5800970478124090038817809e02f010007c020004), (238,0x4001fc0f207203701ac0cf05101f00e206c03081680ac04d025008803c010), (270,0x5f808003c81c80d606782880c205a02b0134044020), (276,0xb0009204802000e206c02f014009e02f010007c020004), (292,0x3f81e40da06b02880e206102e01680ac04f0268088040010), (304,0xba00f2072036c1a80cf064828814009d0110078020004), (312,0xe406a033c1920af0510274124091), (375,0x3f81e40e406b033c14407103081700b40560268088040010)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6582b380196034a0065828f801960f9605908012c1e4c004b027b0012c138c004b05650012c0e74004b00250032c07bc00cb00530032c148400cb08670032c1f0400cb07d1021a4014e0d22005380ef81cc2004b05670012c1044004b03810012c147c004b07470012c219c004b06910012c13bc004b01eb0012c2164004b03ff023c4000e0f260003813d8000e09c6000383dc8000e0a0a000382b28000e073a000382888000e02ca000381cd8000e011a000380018009605220025836d80096004a005382168014e0862005382198014e0ff6005383ca8014e0c12005381c08014e097a005382878014e0ac2005382868014e0aae005382a58014e00a6006584168019601ba0065804f8019600ca00eb83d5803ae00e600eb8243803ae0a2600eb845e803ae028200eb807f803ae0eda00eb8312803ae0b3200eb8140803ae013200eb82bb803ae0dce00eb8121803ae053200eb811c803ae026600eb83668145a00cb054b0032c14fc00cb06db0032c0a4400cb01650032c08ec00cb054f0032c202400cb00650075c0eac01d7074d0075c226401d7060d0075c05d401d701f103ae40196013e0065836d8019605220065804680196005a00658312801960a260065807f801960d3a0065837f801960e9a006581468113a00a7054b0029c14fc00a705650029c0e7400a705110029c182400a707930029c1e5400a703f70029c10cc00a704310029c10b400a703e30029c1b6c00a7027b0029c138c00a707b90029c141400a7008d0029c059400a704ad0029c019400a707ab0029c13b400a700730029c144c00a700cf0029c014c01d703a30075c02f401d700a10075c01e401d7054f0075c084c01d70689039a402f60d3200bd8306802f60cfe00bd80ba802f602a2018a8029c152c00a700730029c144c00a7066f0029c033c00a703f70029c1b6c00a702910029c1ee400a705050029c023400a70053005ec1894017b00ff005ec18cc017b00e7005ec153c017b028f005ec1a240e69007381f9801ce07ee007383888053a00a707b90029c141400a700650029c152c00a7053f0029c028400a700530039c1bac02890065814e8019607ee006581f08019607ea0065836d8019604ce0065813d8019604ba00658032801ce0502007381d6801ce0482007382a7801ce101200738109801ce0d12007380d7801ce049600738375801ce0dfe0073820f801ce09ca01828032c152c00cb03f70032c0fd400cb002d0032c144c00cb069d0032c014c00cb00650039c081c00e7054f0039c084c00e706890039c1bfc035d00658046801960c4a006580578019604ba006582a5801960a7e00658148801960c1a0065834b801960cfe006580ba801960316006583ae8019604b6006582a780196109a006581d7818ca00a7029d0029c152c00a7053f0029c10cc00a702670029c12ec00a700a10029c183400a706970029c19fc00a701750029c062c00a7075d0029c073400a7054f0029c092c00a704170029c08c400a701830029c096400a707b70029c033400a705770029c0cb40b3100258001800960db600258148800960f260025813d8009609c6002583dc800960a0a00258046800960aca002581ce800960a22002580b2800960736002581cf8009600a60025803280096004a00738224801ce081600738207801ce088a00738215801ce085e007382b6801ce034a00738416801ce0f5a00738287801ce0aea0073834c801ce10aa00738025801ce0ac2007382bc801ce00e200738243801ce0dd600738286801ce013e0073823d801ce0aae00738312801ce0aee007382a5801ce01fe0073833882172004b00650012c014c004b039b0012c1e4c004b051d0012c0dfc004b05630012c0df4004b055d0012c154c004b05470012c1604004b053b0012c000c004b06db0012c0a44004b027b0012c138c004b07b90012c1414004b008d0012c0594004b039d0012c0e7c004b02ef0012c0a04004b03ad0012c0e8c004b03ab0012c0264004b00b90012c1034004b01dd0012c0284004b00790012c0874004b054b0012c1554004b05570012c11fc004b04f70012c09c4004b050d0012c1e64004b05610012c14e4004b050f0012c15fc004b056b0012c1404004b03810012c035c004b06c70012c03d4004b02750012c1c3c004b066f0012c1984004b089d0012c214c004b05490012c190c004b06fb0012c1564004b055f0012c009400e705950039c02f400e701410039c1ccc00e701330039c041c00e701150302400960d8e002581348009607aa002581da8009607ae00258265800961096002582d180096026e0025809d800960c160025801b8009600e600258012803ae071e046a805ec0a44017b06db005ec03ac017b0571005ec1654017b0599005ec03e4017b013f005ec11bc017b027d005ec02f401fb0587007ec181401fb0429007ec064c01fb0115007ec179c01fb026f00d6402f6051200bd8143802f6078200bd805e803f6044600fd81158148a01f30291007cc1fdc01f30133007cc04540c0900f581ce803d60f2600f581cd803d60a9600f582ab803d60a1a00f582b0803d60a1e00f58280803d60d8e00f582b5803d6070200f5828e803d606fe00f582b1803d606fa00f582ae803d60aaa00f5813d803d609c600f583dc803d60a0a00f58050803d6011a00f58447803d6028200f583b6803d60e6600f58099803d60b2a00f5807a803e60df600f9834a803e60abe00f982ac803e6020e00f9808a8181201eb039d007ac1e4c01eb039b007ac152c01eb0557007ac143401eb0561007ac143c01eb0501007ac1b1c01eb027b007ac138c01eb07b9007ac141401eb088f007ac050401eb0133007ac0a6401eb056b007ac0e0401eb0571007ac1db401eb0599007ac15dc01eb06e7007ac090c01eb00f9007ac03d401fb00fd014ac1034052b051d014ac0dfc052b0563014ac0df4052b055d014ac1554052b0271014ac0e7c052b02b9014ac0af4052b0487014ac0e5c052b0429014ac212c052b07e3014ac0f1c010d) (ReplayFast.packedGroup 3 0x2810075c0fac01d703ef0075c03e401d700fd0075c128c01d706890075c21dc01d708790075c0a6401d702970075c04ec01d700eb0097c22dc025f05750097c1654025f05230097c0f44025f06ab0097c048c025f012f0084404ee0c96013b812e804ee019a013b832a804ee011e013b81d3821fa01fb008f007ec01e401fb03a7044a403e6097600f98040803aa01eb02f1007ac15dc0b3100eb8325803ae011e00eb8148803ae04ce00eb813d803ae114600eb83c0803ae0a2600eb812c803ae0d3a01868032c07ac00cb04910032c0a7400cb04050032c110c00cb04290032c21dc00cb02510032c1a2c00cb0297011240096073a0025801280196088e006582248019608160065821580196085e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7930075c1cc401d701e30075c03d401d700cd0075c195401d7039f0075c20ec01d704a10075c0f6c01d703df0075c09ec01d704e30075c1ee401d705050075c0e6c01d7050f0075c158401d7050d0075c155c01d7054b0075c14fc01d7057f0075c14e401d708390075c07ac01d704ef0075c11e401d701db0075c169c01d701d90075c09f401d7) (ReplayFast.packedGroup 0 0x1d7039d0075c15c401d701650075c1a4401d7))))
def a8 : List (Nat × Nat) := [(1,0x2000e406b033c0c205a02b0134044020), (18,0x8003fc1c80d6067828813a07003001680ac04d), (41,0x3fc1c80e106d835019e09d), (50,0x2000ff07c03c81c80e106d035819e0cc065828811404a), (57,0x56828c13a091), (94,0x5d007f83781b60cf04e824404401e), (117,0x3819b102000ff07903901c20cf051024c0e20560268088040011), (122,0x74107e03c812607c), (126,0xcf04001c40d805e02b013c09a02f011008003e011), (157,0x6781f40e204f026812c040011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5824f817ea0187040d0061c1a44018704b70061c077c09d5008383c98020e04f6008382718020e02ca008381cd8020e073a008381cf8020e0a420083828f8020e0ae2008384338020e097a008382878020e0ac2008382868020e0aae008382a58020e0a7e008382bf8020e0a72008380418030e023607988041c09ec010704e30041c217c010705570041c152c010705130041c21a4010706c70041c1ee4010705050041c029c010704f30041c02440107000d0041c001c010701c10041c228c010700190041c09cc010706f90041c13dc010700830061c04d4018706150061c203c018701330061c05dc018706950061c04440a2d006b8206801ae0f26006b813d801ae09c6006b83dc801ae0a0a006b82b2801ae02ca006b81cd801ae00d600c383068030e0a7e00c382a58030e0aae00c382868030e0ac200c382878030e0ad600c3828f8030e0d2200c380ef8136a00d7040d0035c09ec00d704e30035c1ee400d705050035c0e7400d706970035c1eec00d701f10035c01a400d706d10035c00fc00d708670035c148400d701df026d400fe09c6003f842f800fe10b2003f81fe8220a00730025001cc000c00730793001cc09ec007304e3001cc1ee400730505001cc05940073039b001cc0e740073056d001cc159c00730411001cc143c00730381001cc147c0073025f001cc1d1c0073085b001cc127400730561001cc15c400730867001cc1a44007304ef001cc216400730615001cc1e8c0073050d001cc20dc007301fd001cc0ffc00730201001cc03d400730557001cc0a3400730435001cc058c00730479001cc07dc00730523001cc1d4c00730679001cc152c0073028b001cc0a0c00730503001cc0a0400730543001cc1b1c00730663001cc19940073067b001cc04a40073013d001cc13fc0073082502fd400960006002582b28009602ca002583c980096073a00258012800e60866003983fd800e60f2a0039802981482004b00030012c1e4c004b027b0012c138c004b07b90012c1414004b01650012c0e6c004b039d0012c009400730291001cc023c00730039001fc102c007f040f001fc10ac007f042f001fc122c007f01e5001fc15b4007f0567001fc019c007f01a5001fc1eb4007f0279001fc1b4c007f0683001fc1a2c007f050f001fc147c007f0575001fc192c007f0561001fc13bc007f0731001fc07ac007f07e5001fc1434007f01e3001fc0764007f0517001fc156c007f0577001fc148c007f0659001fc1954007f00cd001fc1ab4007f00e7001fc03ec0cf5003983c9800e604f600398271800e60f7200398282800e602ca00398001800e6004a00398047800e60522003982b2800e604ce003981cd800e60732003981ce800e6073e00398075800e6081a00398029800e600ce00398290800e60a3e003982b8800e6097a00398287800e60ac200398286800e60aae003982a5800e60a7e003982bf800e6002e0039829c800e60f3200398325800e6001a003980bf800e60072003f8140800fe075a003f8426800fe00be003f8076800fe025e003f8379800fe0db2003f832a800fe00d6003f804d800fe0d12003f8345800fe018a003f82a7800fe0ab6003f806c800fe09f6003f8074800fe078a003f801f8030e051200c28097c192c025f054b0097c07bc025f040d0097c1244025f008f0097c0a44025f039d0097c0904025f00e30097c1e34025f054f0097c15d4025f06890097c13dc025f07a50097c21e4025f07510097c10d4025f05430097c087c025f00c10291400e602ca003983c9800e600a6003982ab800e60a96003980bf800e604f600398271800e60f7200398282800e6073e0039829f800e60afe0039829c800e60f3200398006800e603de00398206800e6092200398047800e604ce00398097800e60db20039832a800e600d600398369800e60d12003982a7800e602ee00398367800e603a2003983c4800e603c20039812c800e6000a0039801c8060a02ef057700bbc0d840b31006b80f7801ae0922006b814e801ae0f4a006b843c801ae0496006b821a801ae0462006b810f80d9a00730723001cc1bcc00730269001cc10340073029d001cc09940073041f001cc05dc007304b9001cc094400730509001cc1a2c00730297001cc16840073055b001cc0e4c00730451001cc01ac0071017f8146805fe019e017f8066805fe0a26017f834e805fe029e017f82bb805fe06c2059880a7c0784029f02310121404be0f26012f813d804be09c6012f83dc804be0a0a012f81cf804be0aae012f82a5804be0a7e012f82bf804be0a72012f83cc804be001a012f8325804be03de012f8206804be0922012f8047804be053a012f807c804be01fa012f82a7804be0d12012f83d2804be10f2012f8125804be086a012f811e804be0442012f8401804be0a2e012f83af804be0ab6012f8289804be03ae012f801d812aa01f3039f007cc1e6401f3000d007cc192c01f3054b007cc023c01f30291007cc09ec01f304bb007cc020401f300e7007cc228c01f30781007cc03c401f300ed007cc03dc01f30513007cc001401f3001b007cc016c01f3054f007cc1a2401f304f7007cc1bfc10f5005b81348016e04e6005b83508016e00b600f981c3803e608d600f982d0803e6072a00f981c9800e201d707930075c09ec01d704e30075c1ee401d705050075c059401d700030075c009401d7008f0075c0a4401d7039b0075c0e7401d7039f0075c15b401d705670075c104401d7050f0075c0e0401d7051f0075c0fbc01d703db0075c0f7c01d703f10075c1d1c01d7083b0075c158401d705710075c1a4401d704ef0075c1cc401d701eb0075c128401d7050d0075c11e401d701e30075c155c01d704010075c152c01d7053f0075c15fc01d705390075c20e401d700f50075c195401d700cd0075c03ac01f30799007cc126c01f30737007cc056401f3017f007cc144c01f30153007cc19bc01f304a3007cc036401f306a1007cc131c01f3026f007cc013401f30517007cc1a0c0371) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3981cf800e600720051820680146018600518290801460a3e005182b88014610ce0051825e8014610d20051842f801460a1e005182b0801460a1a005182ab801460a960051829f801460a26005182bf801460a720051802c8014604ba0051804880146000e0051833a801460106005180358014600a2009b80538026e001a009b82558026e0cb6009b801d8026e00be009b80bb8026e03c2009b83738026e0c2a009b80908026e0da2009b83708026e0df2009b821a8026e0376023e8041c12bc010700c30041c09ec010704e30041c0a34010700d10041c2104010701770041c10d4010701e1009040146073e005183c98014602ca0051813d8014609c60051801c80146081a005181ce801460006005182b2801460186005182908014610ce005181cd801460a3e0051825e801460a1e005182b0801460a1a005182ab801460a960051829f801460afe0051829c8014600b20051842f8014609e600518012801460ae2005184348014600d6005180288020a00b3011b03cc401460d8e005183dc801460a0a00518053801460746005181d480146075a005181408014604d2005182a5801460a26005180b28014604ce005181cd80146073a005181cf80146001a0051833a8014600320051801d8014600b20051804480146026a0051830580146006e0051826580146072600518132801460be2005182f68014601360051833c8014600ae005181c7801460be6005180198014607160051802880316010e) (ReplayFast.packedGroup 1 0xe6004a00398001800e60f260039813d800e609c6003983dc800e60a0a003982b2800e602ca003981cd800e6073a))))
def a9 : List (Nat × Nat) := [(18,0x2000ff072035819e05a02b0134044020), (28,0x8003c81c80d606782880e005a02b0134044020), (31,0x10007903c41c80de06d835019e0cc058028811c06c), (44,0x57e08003c81e20e406a033c1920a204e8248020004), (45,0x57e097047812406e01800bc04001f0070028012004), (53,0x2000f2072036c1ac0cf05101c00d806002b013404401e), (65,0x1d042000f207883901b60d4067828813a070036818009a02d), (97,0x8003c81c80e106d835019e09d), (124,0xc4057e07f83c81c80cf051024812008003881b00be05c027813404001f), (167,0x8003fc1fa0ec06d82f013a07c), (187,0xe820fc07903800f8060)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x539001cc0e740073042b001cc10bc007301a5001cc164400730085001cc009400730575001cc15e400730823001cc1b2400730165001cc1a4400730381001cc0a4c007307b9001cc141400730081001cc1b1c007300390037c0a0400df01e30037c15dc00df00e90037c1c1c00df011b0037c11e400df01c50037c072c00df048d0037c121400df02030037c150c00df06670037c199400df006f0075c153c01d706390075c145c01d706590075c044401d7067b0075c04a4023d006f8333801be0f26006f813d801be09c6006f83dc801be0a0a006f8006801be014e006f8048801be04ba006f8364801be0736006f81ce801be073e006f80e8801be01c2006f8037803ae01d6012f8045804be000a012f81ca804be04ae012f8254817ca02370793008dc09ec023704e3008dc1ee402370505008dc02440237025d008dc1b2402370539008dc0e6c0237039d008dc0e7c0237027d008dc0ffc023701db008dc13d4023705a7008dc0a3c0237020f008dc1aac0237054f008dc194c023701d1008dc01bc02370005008dc03ac02370395008dc1684023705f3008dc22cc0237002b0230403ae0ca600eb8006803ae0d8e00eb8053803ae04d200eb83b4803ae0f6a00eb809b803ae0b1e00eb8086804ca01d300910074c09ec01d301c10074c082410310039813d800e609c600398411800e60d9200398277800e6085e003983dc800e60a0a00398275800e603ee0039840e800e60396003981ff800e603b6003982bb800e6090a003982d3800e60e0e00388040c0e7c010307930040c09ec010304e30040c00cc0103040f0040c000c0103040b0040c159c0103051f0040c13bc0103039b0040c15b40103050f0040c15840103050d0040c155c0103054b0040c14fc0103057f0040c14e40103039d0040c10ac0103042f0040c0694010305910040c0214010305750040c208c010300250040c15e4010301650040c1a44010303810040c0a4c0103044b0040c1834010307d70040c1eec010301ed0040c135c010304790040c0a04010301e30040c0ffc010303fb0040c02040aed008583dc802160a0a0085844381e62010306ab0040c155c0103054b0040c14fc0103060d0040c1b24010305350040c14cc010305310040c14bc010307930040c09ec010304e30040c1ee4010305050040c0594010300910040c171c010300390040c1a74010307070040c13d4010301c30040c083c0103054f0040c194c0103000f0040c1a8c010305af0040c14a4010305b10040c14ac010305b70040c01bc010303a70040c0014010300c50040c0204010b05c10042c170c010b05c50042c02140b6900c58364803160d2600c5836b803160a2e00c582ad803160cb200c5808880316020a00c5833d80316027a045c8040c155c0103054b0040c14fc0103060d0040c05940103039b0040c0e7c0103018b0040c13a4010301730040c094c010305170040c17cc010306590040c0e5c010305bf02dd401be0d46006f8007801be0122006f8364801be073a006f83c4801be0c52006f803e801be0102006f809a801be104a058e801cc152c0073027b001cc144c00730209001cc001c00730679001cc19d400730819001cc11dc0073054f001cc1c240073000f001cc1a8c0073076302a1400ce004a00338001800ce0f260033813d800ce09c6003383dc800ce0a0a003382b2800ce02ca003381cd800ce073a003381cf800ce007200338047800ce0066006f8206801be0186006f8290801be0a3e006f82b8801be097a006f8434801be0a1e006f836e801be0ac2006f8286801be0aae006f82a5801be0a7e006f82bf801be0a72006f803780316051a00c581d780316019e00c5806680316018e00c582898031602ee00c5834e8031603c200c5812180316046a00c5811c803160b1600c5828b803160b2a00c5836680316100a00c5826580316026a00c58427803160f3200c5834c8217200df05570037c152c00df053f0037c15fc00df05390037c1e4c00df027b0037c138c00df07b90037c141400df00d70037c103400df01650037c0e7c00df00510037c029c00df06c70037c026c00df07990037c1a6400df004b0037c09c400df085d0037c09d400df07130037c153c00df08bd0037c150c00df00150037c03c400df00f70037c12d400df060b0037c0e4c0b41005182ab801460a960051829f8014604f600518271801460f72005182828014601ae0051836e80146081a00518047801460522005181ce80146073e00518306801460d2e005180ba8014600d2005183bc8014604c20051813c801460d260051836b801460ca600518007801460e9a0051828b801460ab60051807b8014602820051802a8014609f60051826580146008e005182ca81812006700390019c0094006700030019c1e4c0067027b0019c138c006701650019c099c0067039b0019c0e740067056d0019c159c006704110019c143c006703810019c147c006703ef0019c0fac006705610019c15c4006706910019c13bc0067050d0019c155c0067054b0019c14fc0067057f0019c14e4006700330028c033c00a300cd0028c144c00a300f50028c1a7400a301e300c2400ce0f26003381cd800ce0a1e003382b0800ce0a1a003382ab800ce0a96003383dc800ce0a0a0033824e800ce01ae0033836e800ce02ca00338348800ce0e8e0033812f800ce07e2003381ef800ce07b6003381f7800ce04ce003381cf800ce00a200338134800ce014e00338363800ce10720033804d800ce0f320033824d800ce0e6e0033812c800ce0a2600338337800ce117a00338078800ce01ee003380a0800ce006e00338265800ce0266003382f6800ce053200338037800ce0a2e00338019803160d3600c580db8031609f200c5834a8128a00df066f0037c023c00df06730037c01bc0efd009b836e8026e0522009b844c81d3200a306910028c0fac00a303ef0028c099c00a3039f0028c128400a307bf0028c129400a3074b0028c1e6400a306cf0028c128c00a301870028c09641129) (ReplayFast.packedGroup 3 0x39829c800e6004a003981ce800e6085600398217800e6034a003982ba800e60af200398001800e60ace0039828f800e609de003981c0800e6081e0039813d800e609c6003983dc800e60a0a003981cf800e60b2200398042800e601220039801c8011e051a004781d78011e1032004782a78011e0ca6004780078011e0d46004780708011e0c520047801d8011e00be0047802e8011e09f6004781e68011e04da004782c78011e008e006f8021801be0ab6006f83d381e5a0073039f001cc1e4c0073027b001cc138c00730033001cc103c00730003001cc102c00730567001cc147c007304ef001cc0e6c0073056d001cc143c00730561001cc143400730557001cc152c0073053f001cc15fc0073))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53f0023c0594008f06910023c103c008f07b90023c1414008f009b0023c1834008f07d70023c07b4008f02630023c22cc008f04790023c1684008f027d0023c0764008f03910023c0e4c008f02ed0023c1aac004d003983c9800e6073600398019800e60816003982b6800e60a1e003982b0800e60a1a003982ab800e60a960039829f800e60afe) (ReplayFast.packedGroup 1 0x23c1e4c008f039b0023c102c008f056d0023c143c008f05610023c1434008f05570023c152c008f))))
def a10 : List (Nat × Nat) := [(25,0x4001e40e406b033c14405a02b0134044020), (28,0x4001c80d606782880e005a02b0134044020), (35,0x2bf046022010007983841ac0d006783240fe07103601680ac04d0180088040011), (40,0x1c0cc900f2072036c1a80cf05102740fe071036013404401e), (66,0xafc0f1070834019e0c90510248020004), (77,0xfe07103601680ac04f026808803e011), (98,0x32403f817e09f03f81f40f204f01f00e0060020)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f10023c09ac008f027b0023c138c008f07b90023c1414008f039d0023c0e7c008f008d0023c1944008f06a70023c01c4008f085d0023c1e64008f05a70023c13b4008f00670023c18c4008f004b0023c09c4008f01470023c15e4008f070b0023c153c008f015d0023c027c008f05910023c0364008f02590023c033c008f08bd0023c1f7c008f07810023c03dc008f01410023c163c008f061b0023c13ec008f03c90098400ce000600338135800ce0f260033813d800ce09c6003383dc800ce0a0a003380b2800ce0736003381cf800ce0066004782778011e0186004782b68011e0822004782878011e07d6004781f68011e0ac2004782868011e0aae004782a58011e0a7e004782bf8011e0a72004780218011e0f32004783df8011e0d52004782d38011e028e004780ed805ba0087026b0021c19340087064f03eb400e604d6003983dc800e60a0a003981ff800e608060039823c800e60a0600398246800e60c9a003980ac81e62006700030019c1c14006707010019c1bc40067026b0019c1e4c0067027b0019c138c006707b90019c1414006705650019c05940067039b0019c0e740067039f0019c00cc00730291001cc023c007300390021c14840087051f0021c15c4008704bd0021c159c0087050f0021c1034008705610021c1434008705570021c152c0087053f0021c15fc008705390021c011c0087085d0021c0984008707990021c033c008700670021c012c008702710021c21ac008708690021c1c4c0087054f0021c03dc008701410021c035c008705430021c0054008704970021c13ec008704cb0021c010c00a3059503024011e0aae004782a58011e0a7e004782bf8011e081a004781ce8011e0ae2004781358011e04ce004783268011e0c9e0047800b8011e0c1a004780a58011e0b4e004784348011e02ea004783dd8011e03e2004783678011e00a2004780c68011e019e004780668011e02c2004782898011e02ee004782708011e03c2004780a68060a00730003001cc09ac00730793001cc09ec007304e3001cc0e6c0073039f001cc19440073063f001cc1a9c007300390023c1034008f04a10023c15b4008f07490023c143c008f05610023c1434008f05570023c152c008f053f0023c15fc008f05390023c169c008f07990023c051c09a900398001800e60d4e0039831f800e60ca2003983c9800e604f600398271800e60f7200398282800e6011e00398148800e607360039828e800e606fe003982b1800e606fa003982ae800e60aa6003982a3800e60b0200398382800e604d6003980b2800e604ce003981ce800e6073e00398208800e604c20039829f800e60a96003982ab800e60a1a003982b0800e60a1e003982b5800e607020039801c8011e0a02004780238016602820059844780166117a0059814680166019a00598063801660a820059842b801660d3a0059842a8016602ea005983dd8016603e200598034801660f32005980c6801660da2005982d48016602c20059827080166029a005980c1801660346005980f080166033e00598159801660b2a058a8023c09ec008f04e30023c1ee4008f05050023c035c008f009f0023c0e7c008f063f0023c1944008f026b0023c0984008f053f0023c152c008f07010023c1bc4008f055d0023c154c008f05470023c0e74008f04cb0023c04cc008f01310023c1654008f02990023c011c00b30799002cc14e400b30583002cc01a400b30693002cc1b5c00b30559002cc157c00b30115002cc041c0c09004781cf8011e04f6004782718011e0c7e004783288011e04d6004781308011e0a7e004782a58011e0d4e004783dc8011e0a0a004780478011e0e0a004783818011e0aba004782a98011e0a8e004782768011e0c620047842a8011e0096004781388011e0a82004783688011e0dd6004782aa8011e00d2004782c18011e0b4e004780a38011e02ba0047812c8011e0efe004781378011e009a004782ac8011e02f201b4801cc104400730067001cc01d40073053903cc400ce0006003383c9800ce04f600338271800ce0aca003380b2800ce0736003381ce800ce073e00338019800e60a420039828f800e60ae200398433800e6097a003982b3800e610be00398287800e6081a003982b0800e60a1a003982ab800e60a960039829f800e60a26003982bf800e601060039829c800e600d60039832680162006700030019c09ac006701650019c099c006707930019c0e740067027b0019c18fc00670033001cc0fbc0073040d001cc0fac00730747001cc129400730567001cc1b3c00730381001cc061400730867001cc0a040073061500f3400ce00060033831f800ce0ca200338135800ce0f260033813d800ce09c6003380b2800ce0736003381ce800ce073e00338208800ce016600338130800ce10ce0033829f800ce0702003382a5800ce097a003382ab800ce0a1e003382b081432000705650001c0594000707930001c0e74000700030019c00cc00730433001cc1fec00730795001cc030c0a4100338001800ce02ca003381ce800ce04f600338019800e6081600398215800e6085e003982b3800e6034a0039828f800e60aea0039801c8011e052200478023801be019a006f82bb801be03c607f48023c0e7c008f07930023c09ec008f04e30023c000c008f00330023c102c008f05670023c147c008f039b0023c15b4008f050f0023c1584008f050d0023c155c008f054b0023c14fc008f057f0023c14e4008f040f0023c13bc008f00390023c201c008f00250023c0e74008f042b0023c10bc008f01a50023c15d4008f05790023c1b74008f07b90023c1414008f008f0023c0a44008f01650023c1a44008f03810023c112c008f04450023c1124008f086b0023c03ec008f00ed0023c03bc008f00470037c1e6400df07d50037c217400df004b0037c09c400df04870037c190400df06eb0037c1c4c00df054f0037c11ec00df05430037c13c400df06a30037c15dc00df06790037c19ec00df06690037c06c40a29) (ReplayFast.packedGroup 3 0x5110019c05940067039b0019c0e7c006700330021c11240087040b0021c103c008704450021c10ac0087042f0021c15b4008705670021c06940087050f0021c0e04008705750021c15840087050d0021c155c0087054b0021c14fc0087057f0021c14e4008700470021c147c008704ef0021c010c00b30085002cc217400b30799002cc164400b30067002cc18c400b3004b002cc09c400b3008f002cc20b400b30579002cc190400b306d1002cc153c00b30775002cc03dc00b30051002cc005400b30497002cc1e6c0b1d00518277801460c1a005180f68014609d6005183aa801460316005182008014602fa015c8023c152c008f053f0023c15fc008f05390023c15d4008f07050023c1c04008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4383fd8010e0f2a004381c08010e01860043825e8010e0a42004382878010e0ca20043831f8010e0ac2004383d58010e0a1a004382768010e0aae004382a58010e0a7e004383068010e028a004380ba8010e02a200438368821c2006700030019c1c140067026b0019c1e4c0067027b0019c138c006707b90019c1414006705650019c0e740067) (ReplayFast.packedGroup 1 0x383c98000e04f6000382718000e0aca000380b28000e0736000381ce8000e000600338135800ce0066004381f18010e085a004382188010e0866))))
def a11 : List (Nat × Nat) := [(1,0x8003901ac0cf02d015809a022), (28,0x15f82000f207483841a00cf06482c0042004), (40,0x17402000e4070835019e0c905f028013a091047008803c010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb383c9802ce04f600b38271802ce0f7200b38282802ce0166012380e380662022b0793008ac0e6c022b0081008ac0e04022b04bd008ac143c022b0561008ac1434022b0557008ac046c022b027b008ac138c022b07b9008ac1414022b0165008ac1b04022b004b008ac152c022b053f008ac15fc022b0539008ac03ac022b06bd008ac0a7c022b06b3008ac1adc022b04af008a4046e0a96011b83608046e0d7a011b833a8046e0ca6011b82898046e020e054e808ac1e4c022b027b008ac138c022b07b9008ac1414022b000d008ac0244022b056f008ac0454023703bd008dc0efc02370611008dc15cc0237011b0091c0eb4024700990091c0074024702050091c04d4024706c702654046e077e011b83c98046e04f6011b82718046e0f72011b82828046e0142011b80068046e0122011b82368046e015e011b80958046e00fe011b81588046e0a4a011b81d7803a2022b0793008ac09ec022b04e3008ac1ee4022b0505008ac0284022b000d008ac0244022b056f008ac165c022b00b3008ac02ac022b03ad008ac0e8c022b0099008ac0074022b0205008ac15dc022b057b008ac04d4022b06c7008ac2094022b0599008ac1844022b0585008ac036c022b01bb012b402ce0a9600b3829f802ce0afe00b3829c802ce0f2600b3813d802ce09c600b383dc802ce0a0a00b38050802ce001a00b38048802ce073e00b38058802ce015e00b3805a802ce056200b38255802ce003600b38002802ce0a2600b38059804560b32011582bc8045603320115803f80456037601158145810d201d705570075c152c01d7000d0075c024401d706bd0075c0a7c01d7067d0075c1a1401d706870075c124401d700eb008ac192c022b0207008ac0ba4022b054f008ac0eb4022b03ab008ac0264022b04f7008ac1d44022b084d008ac15dc022b0543008ac03b4022b00e7008ac038c022b0603008ac0304022b037502cc403ae092200eb8342803ae0cfa00eb82a5803ae014200eb8006803ae012200eb8360803ae0d7a00eb814f803ae0ade00eb81cf803ae042200eb804c803ae08da00eb8058803ae015e00eb805a803ae025600eb8158803ae075e00eb8003803ae000a00eb8289803ae01d200eb82cd803ae01d601158329804560a9e0107827b821ea01d7000d0075c02cc003500e981ea803a607a201228059c02cc01d300df0074c200c0a9d00df83008016a016704350059c1614016707f90059c037c00b5008183c98020604f600818271802060f7200818282802060142008180068020601220081814f80206073a0081803a80206010200b38433802ce0c9600b38041802ce0d0a00b382bc802ce013600b38452802ce0756088c8041c0e74010708670041c01d4010705770041c0334010700990041c1894010700ff0041c04ac0107078d0041c1654010703d50041c0f440245008181ce8020600ea008183c98020604f600818271802060f72008182828020601420081804880206053e0081833e802060d660081835b802060a46008182bb802060af20081804c802060d8e0081823680206027e008180cc80206099600818412802060376008182ca8161a00eb0571003ac15d400eb0163003ac166400eb0429003ac0efc0b15006b83c9801ae04f6006b8271801ae0f72006b8282801ae0122006b80b2801ae0006006b8360801ae0066006b8206801ae0096006b8361801ae0d7a006b81cd801ae0a3a006b81bf801ae0ac6006b81be801ae0aba006b82a9801ae0a8e006b81ce801ae073e006b80a5801ae00d2006b829f801ae1172006b82c1801ae0a96006b82ab801ae0a1a006b82b0801ae0a1e006b82b5801ae0702006b828f801ae0ae2006b8035801d600ea0081828080206013e0081811d8020601ae008182aa802060572008181268020608fe0081827b802060356008182a080206075a0081804c8020604de0081845e8020600de008183bf8020601da008180a0802060e2a00818339802060e8600818427802060c1e0081830c80206020a02be803ac0a4400eb06c1003ac1af400eb08b9003ac14fc00eb0091003ac0a7c00eb0553003ac1a1400eb0687003ac01bc00eb00cd003ac026400eb002d003ac150400eb02b9003ac003c00eb00d9003ac039c00eb00ed003ac03fc00eb012d003ac006c00eb00a9003ac095400eb00750040c0c7c0103052302cc401d604fa00758323801d60d860075814f801d60126007582d3801d602d2007580af801d60a9a00758358801d60202011c8037c0c8c00df057702cc401ae0a3e006b81c0801ae0f26006b81cd801ae0a96006b82ab801ae0a1a006b82b0801ae0a1e006b8360801ae053e006b813d801ae09c6006b83dc801ae0a0a006b82ae801ae073a006b8433801ae09e6006b833e801ae0d66006b835b801ae095e006b8280801ae013e006b8021801ae00b2006b8146801ae0756006b810c801ae0156006b80fe801ae027e006b8023801ae09960594802cc1acc00b3051f002cc0a7c00b307b9002cc141400b300590035c15d400d705950035c15dc00d703d50035c0f4400d704cb0035c026400d701430091401660f7200598282801660a3e0059804f80166095e0059835b801660d660059833e80166073a005981c0801660ae200598360801660d7a0059814f8016604f600598023801660852005980fe801660b16005983c380166077e0059815c801660b32005982bb801660132005980868016601560059809f8210a008f051f0023c0e04008f039d0023c058c008f05870023c148c008f05770023c2094008f00990023c04fc0155004383608010e0d7a004383668010e0d96004383518183a006700030019c1afc006706c30019c1af40067029f0019c1e4c0067027b0019c138c006707b90019c1414006701650019c099c0067039d0019c159c006704110019c0e040067051f0019c0fbc006703eb0019c12940067008d0019c0614006700a10019c0a04006707390019c079c006700ab0019c1274006706b30019c219c006702490019c00341149) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8183dc802060a0a00818006802060122008180b2802060d8200818025802060d7a0081814f802060ade008181cd80206010200b381c0802ce097a00b38287802ce0ac200b38286802ce0aae00b382a5802ce0a7e00b382bf802ce0a7200b38075802ce023600b3808a802ce0166012381038048e05d2012382a78048e075a012381d58048e01320123823f8048e09ee012383a88048e109a0123804d8048e0a86012380768048e040a012380738048e01c60123838a8048e0c06012380608048e0afa05728059c0454016707930059c0e6c016700810059c0e04016704bd0059c143c016705610059c1434016705570059c046c0167027b0059c138c016707b90059c1414016701650059c1b040167004b0059c152c0167053f0059c15fc016705390059c03ac016700a10059c0244016706bd0059c0a7c0167056f0059c055c0167012d0059c02cc024701230097c02ac025f07150097c02640421012d8363804b60f26012d813d804b609c6012d83dc804b60a0a012d8050804b6001a012d8048804b6077e012d8265804b600fe012d809a804b60156012d81d680ac20247056f0091c055c024706c70091c1e4c0247027b0091c138c024707b90091c1414024700a10091c0034024700910091c0e6c0247039d0091c16740247059b0091c148c024700b30091c02ac024703ad0091c0e8c0247001d0091c00ec024701350091c182c024708250091c0e4c024705fb0091c16140247028b0091c06ec0575) (ReplayFast.packedGroup 0 0x2060f260081813d8020609c6))))
def a12 : List (Nat × Nat) := [(25,0x7903901c00da06b033c14405a02b0134044020), (33,0xc945f908083b819e0a204f01fc07e01e), (35,0x3a11bbc1fc0fc07c03c81cc0e407002000fe05e028013407c020), (44,0x1bbcc445f908083c81e20e4070034019e0c905102480fe06c028013407c020), (53,0xf207203801ac0cf05101680ac04d011008003c011), (55,0xe820fc07902780f801e), (58,0x76a38183c81c8064), (64,0x38b84041e40e4070033c14409203081680ac04d011008003e011), (65,0x70307e03c81e00e404001840bc0500278134060020), (111,0x1d00e2e57e097047812404f01800bc04001f0070028012004), (116,0x5f01f808003e81cc0d805c), (131,0x1e40e406782f81600af056828812402e), (141,0x62008083c81c80cf0510248062011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49829f801260afe0049829c801260b4e00498024801660d8e005980538016600b2006b801d801ae00be006b809a801ae0e9e006b8305801ae0996006b8132801ae072a006b8010801ae0306006b82d0801ae0a16006b82f9801ae04b2006b81ec801ae071e006b8272801ae09a6006b80838153a00b3054b002cc09ec00b304e3002cc1ee400b30505002cc003400b30091002cc1afc00b30647002cc1b0c00b306c1002cc1af400b30267002cc0ac400b304ab002cc22cc00b3075b002cc096400b30513002cc168400b30543002cc060400b30391002cc065c00b301910273401260a960049829f801260afe0049829c801260f26004980b28012604f600498271801260d820049802580126053e004983dc801260a0a004982b7801260af2004980ab80126040a00498066801260092005982b9801660b32005982be8016607a2005981e9801660fce0059835580166021200598085822ca0093054b0024c0034009300910024c1b04009306bd0024c0a7c0093039f0024c180c009300e70024c03c4009300ed0024c03dc009302b10024c12ac0093001b0024c0014009305130024c037c0093010702a74009e0006002780238009e0d720027835a8009e0d020027835d8009e0f26002782778009e050a002783618009e0d820027835e8009e053e0027813d8009e09c6002783dc8009e0a0a002781cd8009e0a3a002781bf8009e0ac6002781be8009e0aba002782a98009e0a8e002780b28009e073a002781cf8009e094a002782088009e00960027825b8009e03be002780a58009e00d2002780408009e03f60027829f8009e0a720027813e8009e03b6002782a58009e0f32002782d38009e0aae002780488009e1172002782868009e0ac2002782878009e0ad6002782808009e0702002782b88009e00ea002784338009e00de002782918009e01ae002780668009e0d56002780738009e01da002780778009e11660027830c8009e0722002781c98009a008f039b0023c1e4c008f051d0023c0dfc008f05630023c0df4008f055d0023c154c008f05470023c1604008f053b0023c000c008f06470023c1b0c008f06c10023c1af4008f029f0023c09ec008f04e30023c1ee4008f05050023c0594008f039d0023c0e7c008f00330023c1034008f004b0023c01ac008f07990023c14e4008f057f0023c14fc008f054b0023c155c008f050d0023c1584008f050f0023c15ac008f03810023c147c008f00750023c0234008f00810023c0284008f008b0023c15e4008f06c70023c011c009308670024c0bbc009303ad0024c0e8c009303ab0024c0264009300790024c2184009305770024c1554009302b90024c1c54009304f70024c06ac009307510024c06a4009305410024c148c0093089d0024c09bc009305490024c09b4009308bd0024c225c0093077f0024c1994009300c10024c03cc0093046f0024c1abc00930049002cc09f400b30093002cc12c400b30255002cc16a400b3015f00b44011e073a004781c08011e00ea004782bc8011e04f6004782718011e0f72004782828011e0a3e004780468011e0d820047814f8011e0522004782798011e0d660047835b8011e095e0047802c8011e051a004781d58011e0432004782368011e03fa0047809f8011e008e00b38265816520117008d0045c14fc011706c10045c1af40117029f0045c154c0117039d0045c19f4011706850045c219c011700830045c19bc0117069f0045c15040117010702aa40206081a00818361802060d7a008180348160a00d707930035c059400d7027b0035c138c00d700030035c1b0400d700330035c103400d7004b0035c0a7c00d707b90035c141400d705650035c0e7400d705110035c0e6c00d700910035c01ac0103000d0040c0204011705210045c147c011705710045c12f40117050f0045c15840117050d0045c155c0117011b0045c02cc011708690045c029c011700eb0045c16540117008b007cc219c01f3009b007cc226401f303af007cc0e9401f308b5007cc02241099008b81ce8022e0ae2008b80598022e10d2008b83598022e011601768075c1e4c01d7027b0075c138c01d707b90075c141401d7039d0075c159401d705210075c15c401d700b30075c21a401d700a70075c1b1c01d7011b0075c003401d700910075c059401d706c10075c012c01d706bd0075c0a7c01d7039b0075c0e7c01d708050075c132c01d701370075c04d401d7060b0075c0ac401d7001b0075c0e1401d7000502354022e073a008b803a8022e0d6e008b82918022e0a96008b829f8022e0afe008b829c8022e0236008b83c98022e04f6008b82718022e0f72008b82828022e001a008b80488022e02ca008b83608022e0096008b835e8022e053e008b80718022e0562008b82558022e0036008b81d38022e000a008b82898022e011600eb80838153a0117027b0045c138c011707b90045c1414011700a70045c0a7c0117039f0045c03840117008b0075c043401d708430075c04dc01d70139002d4022e04f6008b82718022e0f72008b82828022e014e008b83608022e053e008b81ce8022e073e008b82c58022e0c0a008b83d48022e011605428071c029c01c706c70071c003401c702690071c0e6c01c7039d0071c00ec01c701350071c1d3c01c708250071c0e5401c706050071c13f401c700db0099402ce023600b382a5802ce073a00b3803a802ce0ae200b383c9802ce04f600b38271802ce0f7200b38282802ce001a00b38048802ce02ca00b38360802ce009600b3835e802ce053e00b3833e802ce0d0a00b38343802ce092200b38433802ce02ee00b38291802ce019a00b3809d802ce016600e381d68038e048200e384268038e0a9e00e380768038e09ee00e383a88038e01c600eb80608150a0167054b0059c14fc0167057f0059c14e4016707930059c09ec016704e30059c1ee4016705050059c0034016701650059c1b040167004b0059c1af40167029f0059c03e4016708a30059c03f4016705130059c041c0a9d) (ReplayFast.packedGroup 3 0x229002cc218400b30555002cc13dc00b3080d002cc073c00b301bf021a401260f260049813d8012609c60049802380126096e004982778012600060049836180126050a004980b2801260822004980ef8012603f6004980ed8012607fe004982008012604fa00498013801260d720049835a801260d020049835d801260f7200498282801260aca004981ce801260a22004981cd8012600b200498287801260ac200498286801260aae0049808d8012200b3039d002cc15ac00b3089b002cc219c0701004983c98012604f600498271801260f720049828280126001a004980b2801260d82004980258012604d20049835f801260d860049835e80126053e00498133801260736004981cf801260a96))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x27b0024c138c009307b90024c1414009301650024c0e740093039f0024c10440093004b0024c12dc009301df0024c07ec009303fb0024c012400b30799002cc14e400b3057f002cc14fc00b3054b002cc155c00b3050d002cc158400b3050f002cc15ac00b30501002cc0e0400b300a7002cc01d400b30867002cc15dc00b3008f002cc033400b3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4ef0024c0a140093039b0024c14740093037f0024c158c0093037d0024c1574009305530024c151c009305810024c14ec009306c30024c1b04009306bd0024c0a7c0093) (ReplayFast.packedGroup 0 0x24c009c009300030024c011c009306b50024c1a04009306bb0024c1e4c0093))))))
def a13 : List (Nat × Nat) := [(19,0x3c81c80d606782880b4056026808804001e), (35,0x3c81c80e006b033c14405a02b0134044020), (36,0x3c81c80d6067828812405a02b0134044020), (64,0x1748b4e101079036c1a80cf051027404401e), (113,0x1d08e0611107f039010007f03e81e40ac04f026808803e011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d8014801f608da007d8359801f60132007d82bb801f6065a05988035c10c400d706bf0035c1b0400d7029f0035c09ec00d7067d0035c1a1400d700290035c090400d7002d0035c144c00d7044f0035c0a340415002780018009e0d86002783608009e0d7a002783c98009e04f6002782718009e02ca002781cd8009e004e006b8035801f60816007d8207801f60856007d8217801f60ada007d82b3801f60096007d83d6801f60a1e007d8328801f60c9a007d8327801f60ac2007d828f801f60a1a007d82ab801f60a96007d829f801f60afe007d8306801f60b4e007d83dd801f603da007d8396801f60316007d80b0813a200d700270035c000c00d706bf0035c191c00d706c30035c059400d702670035c1e4c00d7039b0035c011c00d7064d0035c18fc00d706a90035c01ac00fb03ef003ec103400fb03eb003ec0fb400fb056d003ec159c00fb0185003ec143c00fb051f003ec07d400fb0561003ec05b400fb050d003ec169c00fb0557003ec15fc00fb054b029f401ae0736006b83c9801ae0a3a006b81bf801ae0ac6006b81be801ae0aba006b82a9801ae0a8e006b82c0801ae0d86006b8360801ae04f6006b8271801ae02ca006b81cf801ae0822006b8025801ae0f32006b829c801ae0b52006b82bf801ae0a7e006b82a5801ae0aae006b8286801ae0ac2006b8287801ae0ad6006b828f801ae09de006b825b801ae03be006b80ed807ea008f06c30023c1b04008f06bd0023c1e4c008f027b0023c138c008f039b0023c1474008f037f0023c158c008f037d0023c1574008f05530023c151c008f01650023c0e7c008f04a50023c1044008f004b0023c052c008f00810023c14fc008f05390023c152c008f07990023c155c008f06510023c193c008f050d0023c169c008f05610023c143c008f056b0023c147c008f04ef0023c12dc008f01df0023c076c03f5002780018009e0d82002783c98009e04f6002782718009e0f72002782828009e02ca002781cd8009e073a002780138011e0816004782078011e0856004782178011e0ada004782b38011e0096004780d28011e0f5a004782878011e0aea004782b08011e0a1a004782ab8011e008e006b8035801f60a3e007d835d801f60d02007d835a801f60b22007d82bc801f60aee007d80668026a00d707b90035c141400d700910035c15d400d7029f0035c059400d707930035c028400d7006b003ec15e400fb007d003fc11b400ff03ab003fc026400ff009b003fc15dc00ff06b302c8401f60f72007d8282801f60142007d8006801f60122007d805d801f600fe007d80cc801f600fa008b806d8022e037a00868035c09a400d7054b0035c15d400d706bf0035c1b0c00d706bd0035c099c00d7027b0035c19f400d707390035c1a1400d705910035c15dc00d702070035c192c00d700cd0035c026400d7054f0035c00b400d708890035c084c00d704f70035c144c00d702590035c18e400d7062d0035c060c00b3026500bd4011e0aae004782a58011e0a7e004782bf8011e0aea004782078011e0d860047835e8011e053e0047813d8011e09c6004783dc8011e0a0a004783068011e0f7600478023801660d7600598340801660d6a0059835c8016603da00598396801660b22005982bc801660aee005982918016603160059832580166019a005982748016602e6005983a68016602c2005980b3801660a2e005983af8016601f6005982d3801660cb200598355819ea008f040f0023c1eec008f027b0023c138c008f07b90023c1414008f00910023c15d4008f03810023c1b04008f004b0023c10bc008f042b0023c102c008f04490023c111c008f029f0023c147c008f0047002cc15e400b3009f002cc016400d705910035c01ac011705770045c0334011700990045c1d34011700ff0267401ae0c96006b806b801ae013e006b8048801ae085e006b8215801ae053e006b81ce801ae0e2a006b8291801ae00d6008b83a68022e0f5e008b80638163a00d7064b0035c024400d7042f0035c103c00d706bf0035c191c00d706c30035c0a7c00d702670035c09ec00d700ed0035c03fc00d706250035c11bc00d702810035c0eb400d7027d0035c024c00d708150035c11a400d705a70035c121c00d702550035c05ac00d701610035c138400d704e90035c053403050059813d8016609c6005983dc801660a0a005982bc80166013e0059814f80166073a00598359801660d6e005982bb801660a460059804c8016603ce0059826780166015e0059809f801660256005980358016600b2008b83878022e0dde008b808f8022e104a008b80868163a00d705570035c152c00d706c10035c1af400d7029f0035c0e7400d703af0035c034400d700c90035c1f0c00d705130035c163c00d7054f0035c209400d7020f0035c06ac00d7019b0035c1b340a2d00598095801660d7e0059836180166053e005981338016600920059812c801660306005980b9801660a2e0059832c801660222011e8024c02bc009300910024c09ec009305cf0024c186c08c9004782ba8011e0d860047835e8011e053e0047814e8011e0cfa004783428011e0d0e004780f98011e048e004782c88011e0aee004782918011e0316004782618011e051e004783258011e019a0047804c8011e09d2004780738011e02c20047807f8011e0b4e00478049802a2004f00030013c1afc004f06c30013c0a7c004f07930013c09ec004f04e30013c1ee4004f05050013c0594004f02670013c0e6c004f039d0013c011c004f06bb0013c1a04004f06b50013c1ae4004f044d0013c009c00930049002cc0fbc00b3040d002cc0fac00b303f1002cc127400b3056d002cc159c00b30185002cc061c00b306c7002cc029c00b3050f002cc0e0400b30281002cc096400b30561002cc15c400b30075002cc219c00b3050d002cc03d400b30523002cc023c00b30557002cc033400b307ff002cc1ac400b30101002cc047400b30143002cc174400b304cb002cc209400b3007d002cc16540c09) (ReplayFast.packedGroup 3 0x3e30040c1b0c010304ef0040c1aec010306810040c12dc1015007f8360801fe0d7a007f82a7801fe08e2007f80e681fca00fb0793003ec0e6c00fb039d003ec009c00fb0433003ec1fec00fb0381003ec12f400fb050f003ec158400fb050d003ec155c00fb054b003ec14fc00fb0795003ec10c400fb042d003ec0f8c00fb0003003ec1b0c00fb06bd003ec09ec00fb04e3003ec1ee400fb0505003ec159400fb0511003ec059400fb060d003ec05d400fb01f1003ec1ec400fb075d003ec096c00fb0151003ec132400fb054f003ec1eb400fb006b003ec148400fb06bb003ec1a041015006b8048801ae0ca6006b8304801ae0866006b814f801ae00d6007d806e801f6013e007d811d801f6024a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f000ac152c002b0511000ac1824002b0431000ac10b4002b029f000ac0594002b007d000ac005400d700a10035c01ac011707ab0045c01cc011705130045c19dc0117008b0049c19f4012706b30049c04940127046d0049c0264012705770049c0cb40b31008b80508022e011a008b80148022e019e008b83198022e074600788040c10cc0103) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x39d000ac009c002b0433000ac1fec002b0565000ac000c002b0081000ac1484002b008d000ac0e6c002b0381000ac12f4002b050f000ac1584002b050d000ac155c002b) (ReplayFast.packedGroup 0 0xac1e4c002b027b000ac138c002b07b9000ac1414002b))))))
def a14 : List (Nat × Nat) := [(10,0x72035819e05a02b0134044020), (19,0x72035819e0a202d015809a022), (35,0x4041e40e406b033c144056026808804201e), (36,0x161036017009e04d018008002200c), (44,0x1b40ba04f026c12408a), (63,0xc40101067828c09e02e), (64,0x4041c80e106a033c1980a3)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x778048801de04ba00778052801de04d20077803d801de073e0077813d801de109a0077801d801de011200778076801de0b9600778043801de116a00778063801de0de600778302801de006e0077803b8022e005e05368026c1d1c009b027b0026c138c009b07b90026c1414009b007b0026c0a44009b085f0026c20dc009b06150026c0b24009b028d0026c0b9c009b009704514008e04f6002382718008e0f72002382828008e001a002380488008e014a0023813f8008e0822002383ca8008e0762002381ce8008e0a220023804a8008e009a002380118022e093a008b83628022e0c5e008b84568022e114a008b806d8022e093e008b82cd818420047027b0011c138c004707b90011c14140047000d0011c02440047025d0011c09fc004704110011c0ec4004705950011c1e54004703b30011c0e6c0047039d0011c0e7c004700230045c1b8c0117008b004cc1b6c013308b1004cc192c0133089f004cc02bc013300ff004cc0e0401330835004cc006c01330607004cc0ebc01330005004cc143c013300e7004cc1584013300d5004cc034c0133050d004cc17e401330557004cc00040133054b004cc169c0133053f02bf4022e012a008b80068022e0122008b812e8022e014a008b813f8022e0822008b81ef8022e07b6008b83ca8022e0736008b81ce8022e073e008b84338022e056e008b81c08022e0c0e008b82878022e0ac2008b82868022e0aae008b82a58022e0a7e008b82bf8022e0a72008b804580266000a0099829b8026600020099801080266012600998317802660e1a009983798026600360099801d8182a0127025d0049c02c4012700af0049c182c012706ef000d4022e001a008b812e8022e014a008b81348022e07be008b81ed8022e0116009383178024e0e1a009383798024e003a0093801d8024e0c160093801b8024e004200938017814da0117025d0045c09a4011703df0045c0f6c011700b10045c02bc011704650045c007c011706ef0045c0004011700370045c00bc0a6d0023804a8008e001a002380488008e04ba0023813f8008e0822002381ef8008e04f60023803e8008e04b2002382728008e0d3a002380458008e0046009384588024e015e084c8011c02540047000d0011c02440047025d0011c02940047027f0011c1044004707470011c0e6c0047039d0011c219c004702d70011c0e04004706890011c181c004706490011c143c004705610011c1434004700930011c18bc0047070d0011c1bcc0047065f0011c0074004702eb0011c00ec004707170011c1c640047060b0011c0adc00470023016f4024e0162009380578024e08ca009383158024e0dde009381618024e0f4e009383058024e0e3e0093801180ada011700950045c0034011703b10045c081c0117059b03c7401f607d6007d81f7801f604ce007d8310801f6030e007d80c48079a009b00950026c1d1c009b03eb0026c0fbc009b027f0026c09ec009b04e30026c1ee4009b05050026c099c009b02910026c20bc009b06150026c0964009b01e70310400560f26001580018005604fe001582088005607d6001581ef8005607de001583ca8005604f600158271800560f72001582828005600f6001581cd800560a3a001581bf800560ac6001581be800560aca001580b28005604ce00158250800560d2e0015824a800560e96001584188005604f20015836780056093a001580c380056030a0015812c8005605020015800a80136009a007d8142801f60f7e007d80f1801f6107a007d8157801f6054a007d8272801f6022e007d832c801f601c2007d842f801f60f9e007d806680aaa009b02670026c1284009b06970026c0fac009b03ef0026c1254009b06cf0026c0614009b02810026c061c009b02590026c20c4009b049d0026c1b5c009b06930026c09e4009b027b0026c138c009b07b90026c1414009b04930026c1d2c009b07470026c01ac009b076b0026c0b84009b02dd0026c0aa4009b00e10026c1cdc009b08ab0026c0b24009b04030026c0524009b06770026c19cc009b004d003ec216400fb02c1003ec0b9400fb06dd039e401ae093a006b8051801ae011a006b8362801ae105e006b8055801ae027e006b807f801ae004e006b839b801ae00d6007d82ac801f6022e007d8466801f61086007d806b80b5a00d7049d0035c028c00d7054b0035c153c00d705130035c038400d708bd0035c233405c50027824e8009e0146002781528009e054e0027808b8210a002b0165000ac099c002b04a1000ac1a5c002b03eb000ac0fbc002b0495000ac1b3c002b0185000ac0a04002b0187000ac0964002b0793000ac09ec002b04e3000ac1ee4002b0505000ac20c4002b049d000ac028c002b06d7000ac1a4c002b0279000ac124c002b074b000ac0fb4002b03df000ac0ec4002b0595000ac01ec002b025d000ac1394002b085f000ac0054004f02850013c07b4004f072f0013c078c004f01f90013c096c004f01c90013c0764004f00270035c0b5c00d702db0035c0b4400d702d30035c0b6400d706dd0035c035c00d7064b0035c19640ec9002780488009e0732002781ce8009e01c2002783298009e0f86002783c48009e00be002780448009e00ba0027827d8009e010e002781e68009e071a002782538009e0bea03a0800ac0244002b0831000ac1274002b00a3000ac1284002b0495000ac1a4c002b0279000ac1d2c002b039d000ac0054004f05210013c1dac004f02e50013c0b84004f08b70013c1f0c004f06dd0013c04d4119900158051800560d8a0015826780056015e0015809f800560f0a0015816b800560946001581698005601ae0015808b812fa000707930001c09ec000704e30001c1594000701650001c0e6c0007039d0001c000c002b06c1000ac009c002b042d000ac10c4002b0433000ac1fec002b0795000ac0e04002b04bd000ac143c002b0561000ac1434002b0557000ac152c002b053f000ac0204002b0521000ac005400d706510035c18fc00d707ab0035c13b40289) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd0026c0244009b025d0026c09fc009b04110026c1d1c009b03df0026c0f6c009b03b10026c1654009b07950026c01ec009b039b0026c1474009b037f0026c158c009b037d0026c1574009b05530026c0e74009b039f0026c0a44009b04af0026c217c009b08370026c2164009b07a30026c1ef4009b06150026c0a34009b03ff0026c07dc009b01f90026c0a04009b01eb0026c228c009b049d0026c144c009b02cf0026c0b34009b05410026c1514009b077d0026c152c009b057f0026c199c009b05570026c14e4009b050d0026c1584009b050f0026c181c009b03810026c038c009b062b0026c12a4009b0005029b4008e04f6002382718008e0f72002382828008e001a002380488008e04ba002380528008e04d20023813f8008e0822002381d88008e0b2a002383ca8008e00f6002381cd8008e0046004d828f801360a42004d8303801360a1e004d82b0801360a1a004d82ab801360a96004d829f801360afe004d829c80136009a00778172801de0c960077803b8022e075a008b81db8022e109a008b801d8022e0112008b80768022e006e008b8379822d200ef064b003bc003400ef0091003bc097400ef00a5003bc0f7c00ef03db003bc01ec00ef027f003bc0e7c00ef027b003bc01dc011702590045c00140117007d0045c14dc011706e30045c0ad4011700010045c00840117001b0045c00ec011700890045c03b40117060b0045c1bcc1169007781ce801de116e00778325801de001a) (ReplayFast.packedGroup 1 0x26c1e4c009b01650026c1594009b00030026c0054009b00230026c13bc009b06910026c0a14009b027b0026c138c009b07b90026c1414009b))))
def a15 : List (Nat × Nat) := [(1,0x3901ac0cf02d015809a022), (10,0x2000f2072035819e056026808804001e), (17,0x1bb42000f207203801ac0d406782740b604d011008003e011), (19,0x2fc0fe05d02b8126090040016c09e010), (38,0x4001e40f1072035819e0560268088040011), (53,0x37699282000fe07203801a80ba057028813a09303081700b604f026808002000c), (62,0xe006d03501980a004e824c11805c), (73,0x16102f014004001f00b004401c008)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa781f88029e07de00a7803d8029e073a00a7813d8029e014e00a98290802a6055200a9845b802a60e6e00a98164802a6019e00a98337802a60ba600a982e4802a60f0200a983ba802a600d600a98392802a6093a00a98170802a60c7a00a9834d802a60d0600a98137806e2014f008f0053c0294014f007b0053c09ec014f088d0053c1b6c014f00b10053c173c014f006b0053c033c014f00cd0053c0284014f049d0053c035c115900a181f88028607de00a1804f802860e6e00a1816380286059e00a1834d802860d0600a18119806da013f03f1004fc0fbc013f02a7004fc0abc013f069b004fc1a0c013f023300db402660e8e009981ef8026607b6009982a3802660f2a009982c0802660a760099813d8026609c6009983dc802660a0a009981cd80266073e0099812d80266002200998009802661072009982cf802660a720099834c8026609da0099839b8026602b6009982bf8026604b20099829f802660a82009982a580266019e00998337802660aae00998444802660a1a0099828f802660ac2009983038143a00ef027b003bc138c00ef07b9003bc141400ef00a5003bc09a400ef027f003bc104400ef0747003bc0f7c00ef03db003bc1e5400ef007b003bc0ec400ef056f003bc0e6c00ef039d003bc0e7c00ef02e5003bc219c00ef02ab003bc166c00ef0095003bc023400ef0381003bc1a6400ef0737003bc181c00ef007d003bc0b2c00ef050f003bc096400ef0561003bc143400ef0557003bc152c00ef053f003bc15fc00ef0539003bc20e400ef0077004cc1c3401330657004cc197c013306c5004cc0844013302eb004cc1274013306e7004cc12440133008b004cc00c40133006b004cc21d4013305c9004cc0a6401330119004cc0a340133047b004cc1844013307b5004cc128c01330689004cc19240133022701274022e05c6008b81198013200ef008d003bc025400ef03b1003bc166c00ef00a5003bc01ec00ef056f003bc09ec00ef062f003bc02c400ef05cf003bc034400ef00cb003bc084400ef0589003bc1b9c00ef006b003bc0b8c00ef0237003bc013400ef049d003bc00ac1159006b8134801ae0062006b837a800da009b03f10026c0fbc009b02e30026c1a0c036d0023813f8008e0822002383a38008e0f2a002381488008e0c2a0023801180136012e004d804a80b9a004702910011c09fc004704110011c20dc0047028d0011c09ec004707950011c1d1c004706150011c138c0047085f0011c08240047043f0011c2164004704030011c07f4004704af0011c1ef4004704f30011c1ee4004705050011c0294004703eb0011c0f7c004703ef0011c0ec4004702670011c0e74004701e70011c1884004702590011c1394004706990011c0564004701850011c096c004701530011c12340047069b0011c1f1c0047006b0011c1274004702c90011c0b9c004702d50011c0b84004706c70011c1df40047010f0011c19dc09b90001800a800060f26000180018000604fe000182088000604f600018271800060f7200018282800060aca000181ce800060a22000180b280006012200018011800060d22000180268000600020077803b8022e0502008b81d68022e076e008b83988022e108e049c803bc1a4400ef027b003bc138c00ef07b9003bc141400ef000d003bc029400ef027f003bc104400ef03eb003bc0fbc00ef03b1003bc165400ef007b003bc099c00ef00770045c0964011703af0045c001c011706210045c061c011701e30045c09dc0117069b0045c1a74011702cf0045c0b1c011706550045c00c4011701130045c177c023d00778325801de09de00778348801de04f600778271801de0f7200778282801de01220077812e801de082200778426801de011200778076801de0b9600778067801de018e00778066801de00ee008b836e8022e0db2008b824e8022e0e62008b80f58022e03c6008b823c8022e03b202f2803bc1a4400ef0411003bc0fac00ef03ef003bc099c00ef039b003bc22d400ef0381003bc181c00ef050f003bc158400ef050d003bc155c00ef054b003bc144c00ef069d003bc061400ef01e3003bc03d400ef0603003bc184400ef00e5003bc0f0c010d00018011800060d220001812e8000604fe000182088000607d6000181ef8000607de000183ca8000604ce000181cd80006073a0001813d8000610ce000181c0800060c0e00018287800060ac200018286800060aae000182a5800060a7e000182bf800060a720001804580006000200778140801de0c42007780c2801de0d3a04e48000c09fc000304110000c1a440003008b0000c0ec40003039d0000c14440003056f0000c1674000304ef0000c0a14000307470000c1e540003027b0000c138c00030001003bc01dc0133049d004cc1d4c0133077d004cc0764013301e300fb4022e07d6008b81f78022e04ce008b812c8022e000e008b80c38022e0d3a02ca803bc0ec400ef059b003bc1a4400ef07b9003bc141400ef000d003bc024400ef00a5003bc09a400ef007b003bc15bc00ef039f003bc000400ef049d003bc1b1c00ef002b003bc01dc0117003b0045c04d4011700370045c0ee402650077824e801de0d8e00778348801de04ba007781f5801de07be007781ed801de07de00778133801de08ca0077800f801de0cea00778165801de0d3a007780c2801de03c600778108801de021e00778099801de10920077809b801de005e00778305801de070a05368015c036c0057049f0308400060f720001828280006001a000180488000604ba000180528000604d2000181ef8000607b60001803d8000604fe000181cf8000604f6000182488000603d60001823c8000604fa000181fd8000603b6000180ec80006056e000181758000600ca0001835580006039e000180aa800060d120001843b800060532000180158000608ca0001800f800060dde00018000801de0a6e00778017801de0bae00368015c0f7c005703db0015c09fc0057002b003bc176400ef0461003bc00bc0a6d) (ReplayFast.packedGroup 3 0x49d003bc0abc00ef02a3003bc0a8400ef02ad003bc1b1c00ef077d003bc043c00ef0679003bc198c00ef0665003bc047c00ef0129033d4008e04fe002382088008e07d6002381f78008e073a002382888008e0aba002382a98008e04ce00238011801de00ee009f804c8027e0502009f804b8027e012a009f81738027e0552009f83738027e0d320184804cc09ec013304e3004cc1ee401330505004cc023c013300a5004cc09fc01330411004cc0fac013303ef004cc0ec401330595004cc099c01330099004fc029c013f0259004fc1884013f007d004fc079c013f0699004fc0a6c013f02a9004fc2234013f06db004fc02c4013f006b004fc027c0153049d0054c035c115900a780478029e014a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9f80a98027e0d56009f832e8027e05ae009f83508027e0cee009f833d8027e0e56009f80948027e0772011e803bc13bc00ef0285003bc1d1c00ef03b1003bc0a4400ef04af003bc217c00ef0837003bc216400ef07a3003bc1ef400ef0615003bc0a3400ef03ff003bc100c00ef01f7003bc07e400ef0281003bc123400ef01eb003bc056400ef) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9f82828027e014a009f83a38027e0e62009f80f58027e03c6009f823c8027e0422009f82008027e03b6009f80ec8027e01a2009f833c8027e02b2009f815b8027e05d6) (ReplayFast.packedGroup 0 0x9f81558027e0e6e009f81658027e09de009f83488027e04f6009f82718027e0f72))))))
def a16 : List (Nat × Nat) := [(0,0x2000f2072035819e0560268088040011), (17,0x37699282000f207203801ac0d406782740b604d011008003e010), (21,0x74038b81fc0de04f), (38,0x3fc1f40f005e024c0e003a), (53,0x4780bc05b01d808003e00e), (59,0x6ed08003c81e20e4070835019e0c9051028012606402d808003e010), (69,0x3fc1fa0f005e024c0e003a), (76,0xdda5fa07903c01c80e006b035019e09d03881700b604d011008003e010), (79,0x1cfc2000ff07903c01c80e106a033c13a09303801700b604d010007c02000e), (80,0x3fc13a09303e00e8058010)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ab003bc15d400ef07bd003bc09bc00ef0523003bc015c00ef06ed04134005601460015804e80d92002704f30009c09ec002704e30009c1ee4002705050009c02440027025d0009c0ecc0027039f0009c122c002708a10009c0834002706d10009c1a24002706190009c0c6c002704850009c185c002707bd0009c0c54002704c10009c080c0027028d0009c0c84002706530009c0c440027078b0009c197c002700050009c18bc0027046b0009c02bc0951001183c98004604f600118271800460f72001182828004600060011803d8004604fe001181d8800460aca001181ce800460a22001182b78004607360011828e8004606fe001182b18004606fa001182ae800460aa6001180b28004604ce001182088004607de001181f580046002a0011835e800460d860011835f80046094a001180c380046030a001180528004604b200118140800460e720011824e800460d8e0011804f8004600220013835d8004e0d6a001380478004e0556001382cd8004e04220013839b8004e0056001380878004e05960013833c8004e01a207ce8008c0e74002305110008c09ec002304e30008c1ee4002305050008c09fc002304110008c1af4002306c30008c1294002303eb0008c0fbc002302670008c1afc002301870008c06140023009f0008c1ce40023049d0008c1b1c002302810008c0964002300a50008c0a7c0023007b0008c0ecc002303b10008c0e7c002301e70008c1acc002307150008c0264002302eb0008c0aac002302e50008c1cdc0023008d0008c18bc002302cb0008c01dc0023013f0008c173c002300110009c004c015708250055c032c0bf1009f813f8027e04f6009f839c8027e093a009f83638027e0502009f812c8027e014a009f835f8027e0d7a009f814f8027e07e2009f81ef8027e07de009f803d8027e0762009f82b78027e04ba009f80488027e001a009f82728027e00ca009f803b8027e0d76009f835a8027e0b36009f81088027e0056009f80878027e1092009f80998027e0062009f809a8027e05c6009f83e18027e0372009f80cd80b5a00ef027f003bc1ce400ef0281003bc0a7c00ef01e7003bc1acc0045006580068019604ba0065836380196014a0065806b80196108e006584268019607720065809a804ca0047049d0011c0294004703b10011c0b940047059b0011c18bc0047002b0456400560f26001580018005604fe00158208800560e8e0015813d8005609c6001581cd800560a3a001581bf800560ac6001581be800560aca001580b280056002a002380008008e004600658142801960d220065827780196014e00658032801de05020077804b801de09d6007780fb801de055e00778246801de080201588032c1e4c00cb01650032c159400cb039d0032c144400cb00030032c005400cb00010032c0e6c00cb051d0032c0dfc00cb05630032c0df400cb00230032c09ec00cb04e30032c09fc00cb07950032c104400cb06910032c01dc00cb009f0032c029c00cb04ef0032c1ee400cb05050032c029400cb07470032c0fac00cb03ef0032c01ec00cb02670032c01940157049d0055c1b1c015706dd0055c035c0157008f0055c09640157049b0055c061c015702af0055c1a6c0157010f0055c0a9c0157003104244023e093a008f806b8023e011e00ab803d802ae04f600ab8054802ae055e00ab839b802ae059e00ab8067802ae0ba608bc8054c03340153010f0408401960f26006580b2801960aca006581cd801960a3a006581bf801960ac6006581be8019600060065800a801960002006580118019609de006583488019604f600658271801960f720065828280196014a0065813f801960822006583a38019607d6006581ef8019607de006583ca8019600f600658133801960922006580f58019608f2006581fd8019603b200658032802a6039e00a9812d802a6015200ab812c802ae093600ab80c3802ae0d9e00ab834d802ae10ee00ab8153802ae053200ab8018802ae0bae006a8054c1e4c015300030054c09fc015304110054c0594015305650054c0e6c0153051d0054c0dfc015305630054c0df4015300150054c0004015300230054c029c0153039d0054c14440153027b0054c138c015307950054c1a44015300770054c027c015304ef0054c07ac015304790054c0764015300b30054c0fec015304910054c0f7c015307b90054c14140153007b0054c0194015301cf0054c023c015300a50054c1574015305530054c02a4015707370055c054c015500b3836c802ce0caa02f28055c1e4c0157027b0055c138c015707b90055c1414015701650055c15940157039d0055c1444015700030055c0054015700010055c0e6c0157051d0055c0dfc015705630055c0df4015700230055c09fc015707950055c1044015706910055c01dc0157009f0055c023c015700a70055c0294015703b10055c16540157007b0055c02ac016700cd0059c174c016700790059c128c016702c50059c181c0167066f0059c1e34070100ab8047802ae059e00ab816d802ae019e00788054c096c015300a70054c09a4015303f10054c0f7c015303db0054c0fbc0153039f0054c09ec015307990054c0abc015301550054c14e4015300cd0054c1954015306890054c15fc015305d10054c1724015308770054c01ac015302990054c0a9c015304570054c1a6c015301b90054c19e40153019b02a04027e04fe009f82088027e014e009f82778027e0d22009f83a38027e07be009f81ed8027e0f2a009f813d8027e09c6009f83dc8027e0a0a009f803d8027e0762009f82b78027e0736009f81ce8027e073e009f84338027e0556009f82cd8027e0702009f839b8027e0936009f83038027e0596009f812c8027e0a1e009f82b08027e0a1a009f82ab8027e0a96009f829f8027e0afe009f829c8027e1072009f81088027e012e009f80688027e0cf2009f804f802a6093a00a98363802a6005600a9808781f3a014f06910053c0fac014f03ef0053c099c014f01e30053c1b9c0309) (ReplayFast.packedGroup 3 0x28d003bc158400ef05cf003bc143c00ef08a903034015e04f6005782718015e0f72005782828015e01220057812e8015e088a005782078015e08920057803d8015e0766005782a98015e0a8e005781ce8015e073e005783738015e0f9a0057823d8015e051a005782e58015e0baa005782e68015e0b9e005783e18015e00ee005783868015e0e4a0057800e8015e10520057812d8015e0c32005782d08015e0a72005782bf8015e0a7e005782a08015e0aaa0057802b802360df2008d8107802360daa008d8137806aa00ef042f003bc10ac00ef040f003bc1ee400ef0505003bc18bc00ef0521003bc0d2400ef031b003bc0cf400ef04df003bc187c00ef06f9003bc083c00ef06d5003bc19d400ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d80488023604ba008d803d8023604f6008d82e5802360f16008d83c4802360c56008d81a4802360666008d810780236040607e8803bc024400ef027f003bc1e5400ef007b003bc0ecc00ef039b003bc0e7c00ef027b003bc003c00ef04c1003bc168400ef0539003bc15fc00ef053f003bc152c00ef0555003bc155c00ef0819003bc143400ef) (ReplayFast.packedGroup 0 0x8d83dc802360a0a))))
def a17 : List (Nat × Nat) := [(8,0x7903901ac0cf02b0134044020), (9,0xba410007f83cc1e20e4070035019e0a203801700b604d011008003c011), (10,0x1fc0f3070017c0b604f), (17,0x1c5c1fc0f2078038012608003801700b6050027808003e00e), (43,0x6ed31104001fc0fd07983c41c80e006a033c14409d02e016c09a022010007802200c), (50,0x3f810007f038816c0a004f010007c02200c), (59,0x31104001e20e006b03501a00cf04902000e005c02d813c09a022010004401e00c), (70,0x4001e60f1070034019e0c903601700b604d010004401c00c), (71,0x7f03f013a09303881780b805b027813402000c), (79,0x71708083c81ba0d404982340b604f026808003e011), (83,0x7e838413a093), (84,0x7f01fc0fa07103701780b805b028013409400c), (89,0xfc07c024c102071)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54b004ac1554012b069d004ac1564012b069500db40116088a00458224801160dce047a801dc09ec007704e3001dc1ee400770505001dc0034007700a5001dc004c00770091001dc111400770449001dc01ec0077027f001dc122c00770279001dc1b4c00770643001dc1b3c00770683001dc00ec008b02590022c001c008b0045004ac02c4012b0095004bc0d7c012f0357004bc0cf4012f0031004bc1f34012f05d7004bc044c06c50095822280256089200958223802560c5e00958056802560c760095832f8025604fa009581168025606d2009581a0802560f9a057a8022c09a4008b04450022c1124008b027f0022c099c008b006b0022c00dc008b03590022c0cec008b02650022c1f34008b01e700c1400ee04f6003b8271800ee0f72003b8282800ee0916003b8344800ee0d06003b8048800ee085e003b8215800ee04fe003b81cd800ee073a003b801d801160a1a004582b0801160a1e004583038011607020045828f801161026061e801dc0034007700a5001dc155c00770517001dc153c0077006b001dc00ec0f09001382228004e0892001381408004e012e0013804a8004e06c600138373809120017027b0005c138c001707b90005c1414001700910005c10bc0017042b0005c09fc001707950005c0ecc0017039d0005c1444001705530005c151c001700130005c192c0017000b0022c0ebc008b00070022c0114016b082d004ec0274016b06db005ac1b7406c9009d800a802760522009d8225802760892009d8073802760282009d807f802761162009d818d8027606ca009d819e80276119a009d834e8027606ae009d80b9802760d2601b68022c122c008b08a10022c09e4008b06890022c1a2c008b06190022c0c6c008b03150022c0114062d000b82178002e0856000b82a98002e0a8e000b802b8002e1142000b84168002e0016009d836d802760dba03648005c192c001702910005c0244001704450005c11240017007b0005c0ecc001703b10005c1f7c001707810005c0a34001700cf0005c03340017000b004ec22c4013b0363004ec1b9c08f5000b834b8002e0c96000b81488002e0122000b812e8002e088a000b82078002e0892000b82a98002e073a000b81cf8002e015e000b807f8002e109a000b84278002e0f86000b80728002e0012000b8005802760b42009d82fc802760a72009d83d780276017e009d82bf802760a92009d829f802760a82009d8390802760aaa009d834e802760daa009d83248027608f6009d838e80dda00af0091002bc0ecc00af039f002bc186400af031b002bc213c00af00af04584004e04f6001382718004e0f72001382828004e0122001382158004e073a001382888004e085e0013822a8004e081e0013813f8004e0f2a0013803d8004e0766001381cd8004e073e001380098015e063a005781af8015e0b22005782c98015e0d2e005784508015e0f760057804e8015e0c3e005782bc8015e0702005783628015e0c0e005783178015e0a1e0057809f8015e0176005782b08015e0a1a005782ab8015e0a960057829f8015e0afe0057829c8015e0b420057840d8015e06960057836a8015e00ae00b58003802d6000a00b5819f802d60a1200b580b8802d60c5a00b580e58062a00af039f002bc130400af0091002bc1b1400af062f002bc04fc00af00af002bc097400af0445002bc112400af078b002bc20a400af062b002bc0a3400af0275002bc1bbc00af0675002bc0cd400af033f002bc1a7400af047b002bc192400af036d002bc1c7400af07a7002bc043c00af0369002bc041408b9001382158004e073a001382888004e085e0013822a8004e0ae6001382228004e08920013813f8004e0f2a0013813d8004e09c6001382a98004e0a8e001382798004e00260057802b802d604b200b581d7802d6000e00b58002802d6016a00ef8075803be0f9a00ef8065803be0d8a00ef832b8149201d703450075c1b14067900b583dc802d60a0a00b5800a802d6012200b5803d802d604fe00b582a9802d60a8e00b58133802d6073e00b5813d802d6016a00eb80f3803ae01c600eb8317803ae063600eb81b2803ae06c600eb819e803ae0d2e00eb8087803ae0d3a00eb80c1803ae04ca00eb80b9803ae0bbe00eb81ab803ae0cb2011e8071c01ec01c703b30071c099c01c700af0071c04ac01c700d30071c035c01c700df0071c060c01c706970071c1b8c01c706190071c0c9401c702f70071c043c01c708b30071c1c3c023d00df813b8037e0d3600df834e8037e067600df81a18037e0226011e806bc09fc01af0265006bc176c01af0117006bc043c01af0325006bc05cc06b500d581a180356066e00d580878210a01a7027f0069c099c01a703270069c149401a703450069c1a5c01a7069d0069c060c01a702650069c05cc01a705db0069c044c06b900b58215802d6088a00b58207802d6089200b581d9802d60f7200b58282802d60aa600b58373802d60f9a00b582a0802d6068a00b58289802d6067a00b58189802d60afe00b58317802d60d2e00b583dd802d60a7200b58057802d6016a00d382d08034e098200d382848034e08d600d381ec8034e02e200d3800d8034e0aaa00d3837c8034e041e00d3836a8034e0fd200d380d48034e0c9200d380c78034e040600d381368034e03660194800dc0974003700e1000dc194c0037076f000dc0e1c0035005782a98015e0a8e0057813f8015e0f2a005780098015e09e6005782158015e073a005782888015e085e0057822a8015e0ae60057813d8015e09c60057802b8034e00ee00d380658034e0d8a00d3832b81492019703650065c196c06c500c18362803060c760524803bc1ee400ef0505003bc005400ef0091003bc103c00ef00770060c02340183028d0060c2064018300990060c02ac018300af0060c04d40183062f0060c0d24018303630060c043c108500ab8048802ae0f8600ab8315802ae08ca00ab8198802ae04ea00ab8101811da01330365004cc0d440133062f004cc02bc0f09) (ReplayFast.packedGroup 3 0x77819d801de115a007783a7801de01c200778132801de066e0077834a806da005f003b0017c09ec005f04e30017c1ee4005f05050017c0034005f00130017c112c005f040f0017c1124005f027f0017c1e54005f055d0017c007c005f002f003bc0d7c00ef04f3003bc023400ef028d003bc011400ef00cb003b400be0122002f812e800be0f16002f8146800be008a002f8060818ba003f000d000fc0294003f0269000fc0244003f025d000fc0ecc003f055d000fc154c003f039f000fc02c4003f00af000fc01ac003f07c3000fc0074003f001f0017c1bbc005f06750017c182c005f00370017c0e14005f02650017c00bc012b046b004ac1684012b0539004ac15fc012b053f004ac1504012b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x607004bc143c012f0561004bc1434012f0557004bc152c012f0217004bc1c3c012f06ef004bc047c012f03b9001b40256088a00958224802560dce009583e6801da011b00a50046c10bc011b042b0046c1644011b03710046c22b4011b00db0046c127c0b1900778052801de001a00778058801de00d600778134801de089600778224801de068a) (ReplayFast.packedGroup 1 0x12f000d004bc0294012f0269004bc0244012f027f004bc1e54012f03b3004bc0e6c012f039d004bc15e4012f0525004bc15d4012f061f004bc0e04012f))))
def a18 : List (Nat × Nat) := [(5,0x6ed31104001e60e407003581a80cf04e81700b604d011008003c011), (9,0x4001e60e004e81740b604d), (13,0x25c11003f814009e02f010004401c007), (15,0x19282c20fa059028813a09202d813c09a022010007c02200c), (23,0xed264a08003cc1c80e006b035019e09d038016c09a022010007c02200c), (29,0x3b484001fe0f307203801ac0d406782740e005b026808003e011), (34,0x10007e83cc1d809d), (43,0xba40f3070028813c07102d813c09a022010007802200c), (59,0xb083f81e60bc05602000b604f016008003e011), (70,0x38b85841fc0f307802000e005b027808003e00e), (74,0x2c210007f03f41e60f104e82000b604f016008003e011), (75,0x1da42f811e08804001fc0fc07503981c80d606a027412408003f01b00b805b0278134058022010007c02200a), (76,0xfe079838015c08003f01700b6050027808002200c), (78,0x3f81e60e004e81c40dc06c02d814009e04d01800b004001e), (85,0x22010007983c41d80d006482b809e04d010004401c00c), (96,0x1da42c00fe07e02040c205c02d814009e020), (105,0x1da42c20fe07e03cc1b809d04601f80bc05c02d812805801e), (106,0xbf03f81f80f305702b010007f02f016c09e02c), (107,0x5841f80f304e826c0fe05e02e016c09401e), (111,0x2f80fc07982f413a08003601700b602c), (113,0xed25d20b083f81f80f306e028813a08c04001b00bc05c02d813c09a02c011008003c011), (117,0x1fc0f307002b010202c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6fb004ac09b4032900778421801de0272001a8030c13bc00c3042f0030c10ac00c3040f0030c1e5400c3027b0030c138c00c3039b0030c0e7400c3039f0030c0c9400c305770030c15d400c3061f0030c0e0400c306070030c143c00c305610030c143400c305570030c152c00c3053f0030c15fc00c305390030c168400c305090030c0f6400c30171040f400ee09de003b8217800ee0856003b8207800ee0f2a003b813d800ee09c6003b81cd800ee073a003b81cf800ee0af2003b8193800ee0aea003b830f800ee0702003b8303800ee0a1e003b82b0800ee0a1a003b82ab800ee0a96003b829f800ee0afe003b829c800ee0b42003b8284800ee07b2003b80b88207a005f04ef0017c1a44005f02850017c09ec005f04e30017c1ee4005f05050017c0244005f042b0017c10bc005f04550017c15cc005f040f0017c09fc005f07950017c01ec005f039b0017c0e74005f002f001dc0c7400770591001dc0dc4007704d7001dc07b40077061f001dc028c007701e3001dc11e400770381001dc0db4007701d9001dc181c0077010f001dc196c00770369001dc143c00770561001dc143400770557001dc152c0077053f001dc15fc00770539001dc0074007700d1001dc03240077058d001dc127c00770103001dc208400770767001dc1d740077026502f04007604ba001d813d800760b96001d82e880076023e001d838780072005f06910017c1114005f04470017c09ec005f04e30017c1ee4005f05050017c01ec005f027f0017c0084005f002f001dc00ec00c3005f0030c196c00c306c90030c0ddc00c301d90030c0804045d005f82778017e050a005f813d8017e09c6005f83dc8017e0a0a005f803d8017e0766005f81d88017e00c2005f81468017e1032005f80558017e00be00778044801de026a0077803b8025601aa009583838025608ee0095831b8025607fe009580e5807e200ef0091003bc0e7400ef039f003bc19d400ef00d1003bc0d3400ef00e1003bc1a8c00ef077103bd4018609de0061813d8018609c6006183dc801860a0a006180488018604ba006182178018608560061803d8018604fe006181cd80186073a006182e5801860b9a0061800e80186003200618377801860aae00618286801860ac200618287801860c0e006181c0801860c3e006184138018610460574801dc13bc0077027b001dc138c007707b9001dc141400770091001dc10bc0077042b001dc0e6c0077039d001dc15e400770327001dc149400770575001dc07b40077061f001dc11e400770381001dc0ffc00770607001dc143c00770561001dc143400770557001dc0064007705cb001dc0a34007700d1001dc11dc0077070701a2400be09de002f813d800be09c6002f83dc800be0a0a002f8048800be085e002f8215800be00f6002f813f800be0736002f81ce800be0506002f8051800be08f2002f82bc800be0a4a002f81ff800be0aea002f830f800be0702002f8303800be0a1e002f82b0800be0a1a002f82ab800be0032002f82e5800be051a002f8068800be08ee002f838380d12004302850010c1ee4004305050010c078c1039000f83488003e050a000f82078003e0766000f83dc8003e0a0a000f82a98003e0a8e000f812d8003e08ea000f82408003e001e00218260800860c32002182d08008609ae002180f6800860a72002180f18008608f2002182bf8008603b20021829f800860aaa002183ae800860ee6002181328008602e6002182c98008606e2002181b68008606b2002183a980086021e0021836682122001b06910006c1124001b04470006c0ecc001b03b10006c09ec001b04e30006c1ee4001b05050006c0e74001b039f0006c0a74001b07310006c07ac001b048b0006c2284001b07cb0006c078c001b02510006c09e4001b06830006c1a24001b068b0006c1864001b031d0006c0c94001b028f0006c0c64001b03150006c0c5c001b04c10006c192c001b00cd0006c044c001b06590006c117c001b012704154002e04f6000b82718002e0f72000b82828002e0122000b82258002e085e000b82158002e081e000b82248002e04fe000b83ca8002e073a000b82888002e0aba000b80098002e0016000d805280036001a00218010800be0522002f8017800ee105a003b8018800ee06ca003b836e800ee115e003b8032800ee075e074c8018c192c006302910018c02440063088d0018c1b6c006300ff0018c007c006303af0073400be0c96002f8006800be014a002f81d9800be0762002f81ce800be073e002f8245800be04f2002f8341800be0d12002f8345800be005e003181ab800c60692003181aa800c600d60031806c800c600c2045e8017c0034005f00a50017c0244005f088d0017c081c005f00b10017c01ac068d0021813d8008609c6002183dc800860a0a0021800680086014a00218009800860856002182178008608aa002182b9800860896002182228008608920021803d8008604fe00218133800860076002180178008604b2002181d780086000e00218002800860042003181af800c606ca0031819e800c60d8e0031834e800c60f9a003180f3800c606c600318087800c6006e00318132800c60062007780c1801de06ae00778369806da006f0269001bc09fc006f05d7001b400860856002182178008608aa002182b98008600760021822280086089200218010801de0d8a0077832b801de01d6007781b8801de0f9a037a8010c10ac0043042f0010c1154004305730010c00ec0043027b0010c138c004307b90010c14140043000d0010c0294004302690010c004c004300910010c103c0043027f0010c0ecc004303b10010c099c0043039d0010c0e7c0043062f0010c02c4004300af0010c04ac0043008d0010c13cc004300950010c079c004300df0010c01dc004307070010c025c004306c70010c22b40043074f0010c182c0043028f0010c036c0043049f0010c0994004304850010c17e4004301830010c080c004300210056c0e14015b06e30056c1d6405f5) (ReplayFast.packedGroup 4 0x782a98001e0a8e0007813f8001e0f2a000780068001e09de000782158001e085e0007822a8001e081e0007813d8001e09c6000783dc8001e0a0a0007803d8001e0766000781cd8001e073a000781cf8001e001e000780178001e075e0007800380086000a00218010800d6063a003582c8800d600ba0035830f800d60a12003581c0800d60b4200358303800d60a7200358287800d60afe003582b0800d60a7e00358286800d60aae054a8010c0ecc0043027f0010c154c004305470010c1e540043000d0010c00ec004304ef0010c09ec004304e30010c0084006b0061001ac196c006b010f001ac1ee4006b0505001ac028c006b0691001ac0244006b042f001ac103c006b007b001ac09fc006b03b3001ac154c006b0547001ac099c006b039f001ac09ec006b0095001ac1eec006b01ed001ac11e4006b03fb001ac0174006b0405001ac1424006b01cf001ac1684006b028f001ac083c006b0539001ac15fc006b053f001ac1554006b0843001ac04d40069005d81ec8017602e2081e801ac043c006b00a3001ac0ecc006b0653001ac1a8c006b0843001ac01dc006b0849001ac04e4006b0143001ac17a4006b0265001ac0174006b011f001ac01b40069009583dc802560a0a0095830c802560626009582848025608d60095804a8025e10860097809a801da012b03d9004ac1c1c012b042b004ac103c012b0315004ac13dc012b020f004ac0674012b0485004ac18b4012b01ad004ac080c012b))
def a19 : List (Nat × Nat) := [(3,0xe2e62208003cc1c80e106b035019e09d03801700b604d011008003c011), (5,0x1bb4c9410007983901c00d606a033c13a05b0268088040011), (6,0x2e904001fe0f307203841a80cf05102740b805b026808803c011), (7,0x3a098882000fe07983841a00cf064828813a07002e016c09402200f004401e004), (14,0xfc04001f40f406c02e014009a04a010004401c00c), (24,0x64a07d02c814409d04901c40dc06102e016c09e04d011008003e011), (27,0xf405e02e016c09403e010007c03400e), (29,0x8003f81e60e407083681ac0d406782740fc04d011007802400a), (46,0x8003841ac0d0067832414409f04e824811601e), (47,0x4001fc0fc07983c41c80e106b035019e0a004001fc0e005e02e016c09a022010004401c00c), (48,0x8003f01e60e407083681ac0d406782740f804d011007802400a), (59,0x11007f02000fe07a02f014009e02f010004401c007)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4eb0010c11e4004304050010c078c004303fb0010c073c004300610010c08540043010f0010c1d740043026502ee4002604fe000983ca80026001a0009813d8002609c6000983dc800260a0a0009821780026085600098416800260c96000980488002604ba0009803d8002600120021842680086011200218076800860b960021814680086018e0021806680086008a002181bd800860aee00218051800860dba00218266800860aea00218043800860786058c8004c09fc001307950004c0034001306910004c09ec001304e30004c1ee4001305050004c02440013007b0004c0ecc0013039f0004c11d4001300090010c13040043003b0010c1864004300a90010c07b4004300610010c078c09d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd0002c001c000b02910002c20b4000b00090002c0ebc000b00050010c00ec004300a30010c1b740043074d0010c229c004306190010c1eec004301ed0010c01740043) (ReplayFast.packedGroup 0 0x2c0ecc000b05530002c151c000b))))
def a20 : List (Nat × Nat) := [(2,0x38b98882000f307503981c80e106d03581a80d006783301920a2050027412405c02d813c09a04a011008003c011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1128 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1128 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1128 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1128 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1128 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1128 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1128 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1128 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1128 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1128 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1128 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1128 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1128 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1128 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1128 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1128 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1128 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1128 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1128 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1128 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1128 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1128 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1128 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1128 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1128 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1128 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1128 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1128 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1128 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1128 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1128 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1128 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1128 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1128 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1128 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1128 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1128 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1128 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1128 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1128 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1128 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1128 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1128 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1128 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1128 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1128 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1128 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1128 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1128 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1128 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1128 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1128 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1128 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1128 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1128 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1128 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1128 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1128 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1128 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1128 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1128 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1128 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1128 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1128 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1128 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1128 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1128 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1128 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1128 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1128 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1128 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1128 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1128 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1128 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1128 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 60, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1128 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4860) : outRef i%2≠0 → outRef i/2<1128 ∧ newAt (outRef i/2)=i := by
  by_cases he0_38 : i<2432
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
    · by_cases he19_28 : i<1792
      · by_cases he19_23 : i<1472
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
            · have h := routePg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
        · by_cases he23_25 : i<1600
          · by_cases he23_24 : i<1536
            · have h := routePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := routePg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
          · by_cases he25_26 : i<1664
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
      · by_cases he28_33 : i<2112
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
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
        · by_cases he33_35 : i<2240
          · by_cases he33_34 : i<2176
            · have h := routePg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := routePg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
          · by_cases he35_36 : i<2304
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · by_cases he36_37 : i<2368
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
  · by_cases he38_57 : i<3648
    · by_cases he38_47 : i<3008
      · by_cases he38_42 : i<2688
        · by_cases he38_40 : i<2560
          · by_cases he38_39 : i<2496
            · have h := routePg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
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
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
      · by_cases he47_52 : i<3328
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
    · by_cases he57_66 : i<4224
      · by_cases he57_61 : i<3904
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
            · have h := routePg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
        · by_cases he61_63 : i<4032
          · by_cases he61_62 : i<3968
            · have h := routePg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
            · have h := routePg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
          · by_cases he63_64 : i<4096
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
      · by_cases he66_71 : i<4544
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
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4860 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4860 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4860 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4860 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4860 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4860 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4860 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4860 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4860 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4860 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4860 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4860 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4860 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4860 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4860 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4860 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4860 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 40, newAt (1088+i.val)<4860 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1128) : newAt i<4860 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
