import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 5 then (if page < 2 then (if page < 1 then 0xd4c8ac44d5121440d0b51de021708582151d981e60720825071c82105841471e201461e087811db83500d2c5ed0d350ee434d0b2084420f077441d078453806f053314c81b8107015f0578182113813d04f013a112044704e442a076015a056413406cc22c07c01ef060417705d4174 else 0x41d035c0d5cb110d64b4c086caf62e981e741c8b2a44201652ba4ae52b91148441d0b91b4c6e628b8aa128b0ab01b949612a809461b08a1a1b0c9422a346c42510a1917c48b317b8a8b17c08b226e451b20409b81464a17146880f456d105435c43c1d9c96a0d5880c0d448af202893f) else (if page < 3 then 0x475117d4444a252890a20287c9bd474d1ae465d17c454514144410c2257095725689592eccbb222e08b622f0b5b22e8b5933308122058b1e2054b1d2050b1c32d11ac469117a453913e44350dd42fc6df1b6c6da2ea8bad2ea4bac17d05f717ccb5617d4b53148851e2c645202c5d19b else (if page < 4 then 0x2298f343cb4f2c201c77c3c54f0b3c28f013954ea33948ecb394cea13b60e543a88ec917845e7178c50a142c5101430ddb0d183450d10e4238e0e3707a01e907a8e22387016605a0dd22af8abf2b0cac02b10ac62b14ac72b211ed47a917f45510c52ab0aaa2aa51e94310a9b2a511e8 else 0x38ccbc82f04bbc2f18b492d14fcb2c38b072c14ee62b3cad42b2cad72b30ad12b64acd2b48ad52b68ace2b4cad62b60eda3b70f503b74f513dc4ecf3d18ecc3d0cf833b38f442a10a872a14ea93a98f703aa0f233da4a0e26b49b13968f203958f403960f1e3d3cf1f3cf493d24e0934))) else (if page < 8 then (if page < 6 then 0x17e05230d7c244082018d3e78f9f3e88fa03e8cfa535d0d7135c0d633e30f8b3e350583524d4834c0f783de504b3dbcd0c3428d093fc4ff43d24f4d3f90f483d30fe33d2cfe2414ccc232fcf273c98f2a3f20f293ca0fc64114c883208c814060ee03fbcc3630ccfdf3068eb03ab0001 else (if page < 7 then 0x24948971fe475c1aa46a31a706951a306b81a0c67a19b8662196064c1900624185c60717605a5157855114104770cec28f04051ee3f94ba23f24b273ea0ae23e70ab935ecd7835a0d5634d8d2e343ccdd3320c8b3128c3e3084ab62a94a3528889be259495322f882d1e407771ba06d1 else 0x4d90b0f4d7535c4d6d3594d613574d553544d4d3514d4134f48c934d48c534c4d2c93e4d2522e4d213474d152274d11343487521c486c6ea48512134cf533c1af12104ce533817a920a4cd5334144d3324cc11f706651f3047d1f20060d5834fcd2233f0d6b32a0c762ff0a7d28149a4)) else (if page < 9 then 0x2d44b31065c18c062cb1a2c4caea2b98b2006fc1a004f841a35dd391359d39035352a3344129f4e2d38a34392934e1d2924e18cca4a3928d4e0d38232c528b32312884df537c322527b4de527a309127549d137449ccc0849c52702f6536d4db12664da92654da4b4a49793664975365 else (if page < 10 then 0x7642102ed10412ead1ef3678cbb2ea09bc2d392b14ac12ac4a9000540090004030eb247c53624d8135f3cecfd63ce50543c70f1a4118ef5411ce7639c4e7039bce2e3f80de53790fc43eb0adf3618fbb39b4e6b39a8e6939b0dfb36c8d8f20a8aff1e34afe1500c2a3024365081c206 else 0x4e481382ee06c11afc23439e021222b88ab18e88bd25386b9199c1c01b2ce6e2860ff325202201dbca062810e74280cac235a8e7228089a536209403bd0bb93940e513604219395cf953d8093a3a18ef2361cd8236009353ba8f5f0904c7c01c8d7e1ad49371b706b31b7903539cc158))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 5 then (if page < 2 then (if page < 1 then 0x4e3538d4e3538d4e3538d4e3538d4e3538d399d38d4e3538d4e3538d33e938d4e345ec33eccb33fc45fa17dc81e2f405f917e077f077c63d17eccb02a8c68d198c65c198478c1a38e652e9caba39b8d930d106bf38a06da083c6c14e34ba84e34d6108e05e34e340000778d62081c662 else 0x4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d) else (if page < 3 then 0x4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d else (if page < 4 then 0x4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d else 0x4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d))) else (if page < 8 then (if page < 6 then 0x4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d else (if page < 7 then 0x4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d else 0x4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d)) else (if page < 9 then 0x4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d else (if page < 10 then 0x4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d else 0x4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d4e3538d))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 5 then (if page < 2 then (if page < 1 then (0x820310178046080c405e02d9784b65e12997847e5e1119702b80dc03e01800bc0540269702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9702b80dc03e01780a804c00e9602b00d803c01800b40540249602b00d803c01800b405400cd602f015802f580ec05e02bec05e02b005f602f01680ae500a801c00c00520260120023380bc04e007ce037017809f7017809c00f9c05e029013ee02f014809f501680a404b84082021008c101080640238408202100ec101080740231f08ec7c2331f088c7813c05e01f008003e01a00747813c05e01f008003e01600747013803c010007403401400647013805c01e008003a01a00a47013805c01e008003a01a0065b01d807c0376c03e01b005db00f8074037d807c03a01bf807403600b8c02600b0038010006402c0148c02600b0038010006402c0088c02600b00380100064028008b203900c8026b80dc03e017ae01f00b801f700f805c00fb806402e007ae01f00c805f700f806402ff00c805c00fa80740320158802400a0030010004401c00c8802400a0030010004401c0088802400a003001000440180089e02f007801e780bc01e00b9e02f008803e6807402200db403a011006c9014806401324052011004c900c804401348064022009,0xe940e660e380e220e0c0df60de00d7c0d180cb40c500bec0b880b5a0b2c0aff0ad20a6e0a400a1209e509b7098a095d092f090108d308a5088f0879086307ff079b073706d3066f0641061305e505b8058c052804c404600432040403d603a9037c034e032102f502c802640200019c016e0140011200e400b70089005b002d0000) else (0x54c207840a204f008d10278124023840a204f024d10278134023840a204f026d380dc05e028013c09404600767817c09e047cf037814409f4c06601b00b805002681280194b081eb02781340974908fd2019006802c014009204600463819c092047c7027812408f9c09e049023d0425f4108fd0422340040010407c03c01c00c00418208102080870410204101ce0820408203dc102080f40738208102080ff0408203f010e0810407e031c102080fc07bfc08203f017c101f80bc03ffc08203f01bc101f80dc03f0407e037017ff02080fc0770407e03b00fc101f80ec05f0407e03b01bfd02080f403bf408203d016c101e80b403bf408203d01dc101e80ec03b0407a03b016c101e80ec06be408203900cf902080e4053e408203901ac101c80d4033e408203901bc101c80dc03304072037014cdc26b3708fcdc2333605b01d807c03801b809802d3405a01d007803801a80c8049d80dc06a033e20410188047881040620298203101480478810406202d8203101680a78810406202f,0xbf70be10bb30b850b570b290afb0a970a680a3909d509bf0991097b091708e808b9088b0875085f084907e507b607870758072906fa06cb069c066d063f061105e305b505870559052b04fd04cf04a104730445041703e903bb038d035f0331030302d502a70279024b0235021f020901a50141011400e600b8008a005c002e0000)) else (if page < 3 then (0x2f2161bc8506f211fbc03e010007903b01a00b0038bc03e010007903a01a00b0038fe07703380dfc81dc0ce037fa07903a80d6e2161b8853ee2149b88506e212fb884b6e211fb88446e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c3f81bc0ce04fe206f033813fe81b409a02de206d02680b7e81c40da02dfa0710368137881b40d602de206d0358137e81c40da06be206902480a7c81c40d2029f20710348127c81a40ce029f20690338127881a40ce029e20690338127c81c40d2067b0853ec214db08506c212fb084b6c211fb08466c2111b0038010006102f01700b0020b0038010006102f01600a0020b0038010006102e01600a0020fe05f02b813ff817c0b604fc205f02b813f0817c0b604ffa05d0268077e81840ba01dc205d0268077e81840ba04dc205d02d8077081740b604df206102c806708164092019f206102c8127081640ae019c205902b8126a614b,0xb860b700b5a0b440ae00a7c0a4e0a2009f209dc09c609b0099a0984096e0958094208de087a081607b207840756072806fa06cc069e06700642061405e605b8058a055c052e050004d204a4048e04780462044c04360420040a03f40390032c02c8029a026c023e021001e201b401860158012a00fc00ce00a00072004400160000) else (if page < 4 then (0x1d80bc05802b415408c0167582ec15e0abeb05782b4157760af05682afa01700b00548298148028e605702a014e0a2043009b9c16e0af053f382bc1520a7b705782a414f6a0ad0548297841820a1048f08304142099c10508264123c20c105082770414209d048e0828413a099e1060828413f820a104f82470414209f04ce0828413e09dbc05002741340940460073701780a004e826812801cdc05e02741340940460072e014009904b0250110018d8050026412c0940440063601700a004c8258128018d805c026412c094044006364172099044e802c01400910470230021a00b0050024411c0880086802c014009104602200219e0af04f823f3c15e091047e7827c12208fac04e024011a08a042003330138090046822810800ccc056024011a08a04200333415a09d046e682b412208da804c02401120860420023201500900448218108008c90548244113020710308106040f2061020c081e40e20418103e81840830207d0388106040fa079020c081fc0e20418103f81e40830207f03e8106fe17dbf85c6fe141bf84befe111bf03f810007f03d01d80dc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe85c6fa111be03f010007d03d01b00b803cfe07b03580eef2171,0xe890e330e040dd50da60d500cfa0ccb0c9c0c6d0c3e0c0f0be00bb10b820b530b240af50ac60a970a680a1209bc0966091008ba0864080e07df0789073306dd06ae067f065005fa05a4054e051f04f0049a0444041503e603b703880359032a02fb02cc029d026e02580242022c02160200019c013800d400be00a8004400160000) else (0x1dc0de068033c1940c604777837c19e04fdf067831c09fa20cf047813f7c1a20cf027f603701a00cd0650230099d60cf065812fac19e0cd065f403601a00c90630220091ce0c9063811f3c1920c7023c001820be05e02e01600a0808304142041808304162041c105882840830106082e4083820b90508107041720b1020c041820bd020e082f4142041c105e82c4083820bd05c8106020c105f81070417e0a1020e082fc162041c105f82e4083820bf05e81070417e0af04fe082fc16e09fc105f82dc15f820bf05d827f0417e0bb057e082fc1760b7fd06082f413bfa0c105e82b70417a0ad04ee082f416a0adfd06082f4177820bd05d82770417a0bb056df02f01760b20550268075f40be05e02ec16409a01d7d02f01760b20550268075f20c105c8267041720a904cfc83041720b7c105c82dc133820b905b82a7041720b705adf02e016e0b2053025806d780b805a82c814809401a7a02f01700b50590250069e20c10588247c41820b1054e082c4152091f106082c415b820b10568247041620ad054f883041620afc105882bc153820b105782b7b817c0b005782a814c02eee05f02c015e0aa04700bbb817c0b0057829811c02e,0xdc10d6b0d3c0d0d0cde0caf0c590c2a0bfb0ba50b760b470af00ac00a900a610a310a0209d309a309740945091608e608b708880859082a07fb07cc079d076e073f071006e106b206830654062505f605c70571051b04c5049604670438040903da03ab035502ff02a9027a024b021c01ed01be018f01600131010200ac00560000)))) else (if page < 8 then (if page < 6 then (0x13a01d9900cc880463c01f1a00d89004c041e20e1060c041f20e1060c041f20f1060c041fa0e1060c041fa0f1060c041fa0f9060c001fe0fa07b03b817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fa000fd07d03b01b80bc03e7f83ec1d60bbfd07d83ac177fe0fd07d82effc1fa0fb075c001f20f607403601700788003e41e80e806c02e00f1fc0f707903981ac0b603b7f83dc1ce0b7ff07c83dc16ffe0f907b839ff41f20f505ac001e20ee07603a01a00708003c41dc0ec06802c00e10007883b81d00d005801c3c41de0e7067f883bc1d60cff1076833415bfa0f107682b7f41e20ed066f683ac19a0adfd07683ac15bfa0ed0758337c41da0eb056f883b41d60cdfd07883b41d7f00f007483981c80c80347c03a41cc0e406402a00d1f20e906482a7c41d20c9054fc83c41d20a9f907883a4193f20e907382a7c41d20e7054f883a41ce0c9f907883a41cf0007083781b80d80680182000e106f03601a00a00304001c20dc06c03401400608083841ba0d9e106f833c13ffe0e106f833ff01c00dd06d035019805cfc06e83681a80cc04e0173f41c20dd066fc03801b20d606a03200b1f20e106c8267841b20c904cfc83841b20c9,0xdf50de00dcb0db60da10d8c0d770d470d170ce70cb70c870c570c000ba90b520afb0acc0a9d0a6e0a3f09e80991093b090c08dd08ae087f082807d1077a074b071c06ed06be068f06600631060205d305a40575051f04c9049a046b043c040d03de03af0380035102fa02a3024c021c01ed01be0168011200e3008d005e002f0000) else (if page < 7 then (0xfe057024c0fc02efe056024c0fc02cfe054024c0fc028fe04981f8047fc09e04981f803df809e04981f003df009e04981e003d3c093039807bc013c093038007b9413c09300f4f024c0ca01ee004f024c0c001e9e049815403d9c09e049813803d7409e04980e803d6c09e04980d803d6809e04980d003d5809e04980b003d5009e04980a003d3c093011807bf813809303f00727012605500e4e024c04601c9e04e024c03c01cfe04c024c0fc0189e04c024c03c018fe04982400fc0109e049824003c010fe04981f800bc60e073c19dcf02772c195cb02571c18dc7023704181c1020404103fe07ffd03efd81efdc0efea075f1038f681b7a40d3c2061df02fee8177640b37e03fbd01edc80e6dc06f6a035b1018d780beb405b5602ba7013d28096840433e01f,0x940090408c8088c085d082107e507a9077a073e070f06e006a40675063905fd05c105850549050d04de04a204730444040803cc03900354031802e902d302bd02a70291027b0265024f02390223020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x1a10ce3240320091978c97970c93968c8f928c6f920c6b918c678d8c478d0c438c8c3f888c1f880c1b878c17838bf222fc1c5fbc185f7117e0c2fce0a2fbc5c0ae0175fa2f3df82f188b6fc1796fb178ef3174ef2173c453790ba3788b9f748b7a223ba05bb111dce2dc888e22051008ade169c43f6e8b4a21fb745a7b705a587813c01eb4c59110eda62c9da42c8c3809c00e5922be8866c915fec815f61804c0062bf15aeb5155eab1504417050228015500a5620781810c006a54205810108004fe07e024c0fc07cfe07c024c0fc078fe04981f80e7fc0f004981f80e1fc0e504981fbf812607e032ff038012607e0307f024c0fc055fe05d024c0fc03afe05b024c0fc036fe05a024c0fc034,0x86d085508310819080107e907d107b907a107890771075907410729071106ec06d406af0697067f065b0643061e060605ee05d605b105990581055c0537051204ee04c904a4048c04740450042b041303fb03d703b2039a0382035e0346032e030902e502c0029c02840260022401e801b9017d014e011f00e300b40078003c0000))) else (if page < 9 then (0x6d0288137681340974a06501a80b404c025802b4812401364092009d2059024d902881274812408f44092047c9024cb00d802fc01a00b9c02e00793009cfc0fe03f7923bfcf80fc03e77e3b5cf00f803c76a3aa89ce7207901cbab1d044e3d58e87d50e833803c00e1d08e5a26be8472fe8072b135f40396cd40ea03572e38c899f961c5c4cfcb0e33ca8e2f3303980cdc60e062659901c8064e086ef130f04378f02377cc00e00306f036d896f781b77771b644b72d03680b5b70d8e257db46c512beda363ed8361895e5606b015b631ac44abb10d5e2559501a8054d6069dd5c69bd38687126e9c344e9a34289374d1a1e4c06601334419cc493a20ceba18ce2249d0c673,0x82b080a07e9079207710750072f070e06ed06cc06b70696067806580643061f060705e305cb05a70582055e05390521050904e504c004a80483046b0447042203fd03e503cd03a903840360033b0323030b02e702c202aa02850261023c021701ff01da01b60191016c01480130011800f300db00b6009e007a0055003d00180000) else (if page < 10 then (0x11002800c00400110070032000bc04101f00f0070030010007c03400ee3819c09fc641e40ea07371c0ae04fe50702be14ac10d2b071c19e067930490071028813ef80fc04001f40f4079036010406b7007802000fa07103701a009e04df2627fefe27ded6279eae27381008802400a00300136119c41a9f80f807a83c81c80d4fe07c03dc1e40e606b7d02f81760b2055026b9c1c6ce865fce465dce065bfb07582afec1d60cbed07582afec1da0ebf7073829fa41ce0a7f7074839fc81d40e6072028bac1cfe6093db049eb824f54127da0cd046f6837419bd20c9044ec8324113d20d9064ec832418fcc0d6064031c10c046e406a0330190084cd064d9824e6c1272e09395049d1824e4c1172608793042ed03580af7819c08fa40ce027d2067023db025806fd817c0b77c0b2057a901c80b405602a004b6813401b7409a00d,0xa0109aa092008fd08cb08a80892086d083c07fe078d071c070406ec06d406bc0672064d060405bb0572055c0544052c051404f204d004ae048c046a0448042603ea03d503c003ab03960381035f033d031b02f902d702b5026c0230021b020601f101dc01c701b2019d0188017301520131011000ef00ce00ad008c004200210000) else (0x49011807f03e41c20d904981f80d205801c008002d7009b03f81780b805b02bc12607e03881b007603000b001e6a13301c40de04ffe05f024c0fc07103600f805a01ffe04981f804201faac52b049813c03e00fddc6c5049ff039817c09303f01c40d803a016807c01dfc09303f01c40d802f016cb81fc0bf04f824c0fc06701f00c005e02dfe04981f807e02f00f4001fc0e706802c012607e03680b66a13301bc09e02fcf05f028013e09300f68833c14009f049813c03dfc0c105f82f012607e01d80b403e00bddc6c3049817c09e01fddc671133095438e0cf049ff032412607e02080e406fc7073833e000fe07382e016009303f01c00d8041017c982480a704001fc0e7058024c0fc06e036817809e0460077f02f017009303f00b4052025fe07382f817009303f00db820fe07382c412607e01b71633889941c8093fe07b02f814c09303f00dbf81ce0b004982040fc070020ff033812607efe07d83c41da0e9072024ff817c0b8053024c0fc036fe07e83e41780b804981f8069e20e406a034419e0848b04500e406a024411a089042010406202fff07903bc1c80cf0514d426603f81bc09fbe0cf047e082b414009d0498247901a80d005802b414009904882381092e05701b80d604101f00bc05a00eee067830417c0af0550246000ff07e83ac1bc0cf05f4001e20ee07403401610007883ac1a00be05802bc11c02ef605f02e016e0b204b7903bc1c80cf057828b901c20d4068833c109c80d4068833c1220848003901c20de068033c14008d04482122e07702f81600a604700ba000e106f03601a00a08003c41d80e806802c2f813c01f0007203841bc0dc06a033c1400840306d035813c01e002f5833c1960c80510218109c20cf06082f813e096047007bb81ce0c105f02bc15208e01758010006102f01600a0020e1067830413e09a04b023803d6004001840bc05c02800838283936d89581c809388024009e0300100044018008,0x164f15a914ea14ac143c140013b4138f130512af122411db116a112c10e3108d10100fc40f6b0f150ef20e670da70d440cee0c970c580c020b9f0b700b1a0ac40a610a18098c0943090508e3089a081d07ac075606ff06b5064405fb05b20569052004a2044a040003b60395031702db0285022201bf0168010500ae009600640000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<704 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5010 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000000000000010000004200000202000000000000000008000040000200010000000100000100400000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5011 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5011 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5011 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5011 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5011 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5011 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5011 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5011 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5011 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5011 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5011 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<704) : refAt i<5011 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_5 : i<320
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<5011, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<704) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5011, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<704
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5381108014e043e005381028014e06f6005381c08014e061200538029801aa007304bd001cc126c00730547001cc0e340073037f001cc14940073030b001cc12dc00730387001cc105c0073038b001cc10dc00730391001cc115c00730463001cc13a400730461001cc117400730459001cc114400730447001cc10fc00730439001cc10c400730379001cc0f0400730497001cc125400730347001cc0e5c00730399001cc13cc007303a9001cc0ec4007303b9001cc0f0c007303c9001cc0f44007303db001cc0f94007303eb001cc0fc4007303f7001cc13440073054d001cc11040073055d001cc0d1400730337001cc0cd400730377001cc0924007301c1001cc159400730263001cc0764007301dd001cc080c00730357001cc0d2c00730309001cc02bc0073000900344008e011e002380468008e02c6002382b78008e06fe0023824d8008e06f2002381e08008e096e002381c38008e082e002381c68008e07160023821b8008e097a002381c88008e08ae002382318008e09d2002382308008e08ba0023822c8008e08a2002382238008e087e0023821c8008e0862002382b98008e0832002382098008e0816002382008008e09a6002381fc8008e07e6002381f68008e07ce002381ee8008e07a6002381e58008e078a002381dd8008e0766002381d58008e074a002381d18008e0a8e0023824b8008e092a002381a38008e072e002381cc8008e09e6002381d48008e0762002381dc8008e0786002381e48008e07a2002381ed8008e07ca002381f58008e07e2002381fb8008e09a2002382a68008e0882002382ae8008e09ae002381a08008e068a0023819b8008e09be002382328008e0602002382af8008e0aea002382bb8008e0af2002380218008e0082002381228008e0482002381c18008e070a00238011800e6004e003982b0800e60072009382708024e01fe04848046c15bc011b037f0046c12f4011b03910046c115c011b04630046c13a4011b04610046c1174011b04590046c1144011b04470046c0e34011b038b0046c10dc011b049b0046c0de4011b03c10046c125c011b04950046c0d1c011b03970046c0e64011b04f30046c0ea4011b03b10046c0ee4011b03c30046c0f24011b03d10046c0f6c011b03e50046c0fac011b03f10046c0fdc011b04d10046c1534011b04410046c10f4011b04490046c151c011b04b70046c0e1c011b04170046c10fc011b04390046c10c4011b055d0046c135c011b03410046c15ec011b03ff0046c15cc011b04190046c104c011b040d0046c102c011b04030046c13bc011b03450046c0cd4011b00850046c0c9c011b04010046c134c011b03f90046c0fcc011b03ed0046c0f9c011b03dd0046c0f4c011b03cb0046c0f14011b03bb0046c0ecc011b03ab0046c0e94011b03a30046c0cdc011b04990046c056c011b00cd0046c023c011b00930046c0924011b02450046c0904011b03770046c0e0c011b03850046c0934011b05610046c0e7c011b03a10046c0e74011b039b0046c008c0119009382a38024e096e009381c38024e082e009381c68024e07160093821b8024e097a009381c88024e08ae009382318024e09d2009382308024e08ba0093822c8024e08a2009382238024e087e0093821c8024e08620093824d8024e06f2009381e08024e092e0093824a8024e068e009381cb8024e0732009382798024e0752009381d88024e0772009381e18024e0792009381e88024e07b6009381f28024e07d6009381f88024e07ee009382688024e0a9a009382208024e0aba009381a28024e066a009380d58024e07120093819b8024e019a009382b78024e06fe0093824f8024e0af2009381bb8024e0382050e8047c151c011f04b70047c0e1c011f04170047c0e34011f038b0047c10dc011f04bd0047c0e44011f04570047c118c011f04e90047c1184011f045d0047c1164011f04510047c111c011f043f0047c10e4011f04310047c126c011f03790047c0f04011f04970047c1254011f03470047c0e5c011f03990047c13cc011f03a90047c0ec4011f03b90047c0f0c011f03c90047c0f44011f03db0047c0f94011f03eb0047c0fc4011f03f70047c1344011f054d0047c1104011f055d0047c0d14011f03370047c0cd4011f024b0047c0964011f05790047c159406ed008d81c1802360a8e008d825b80236070e008d820b80236071a008d81c580236086e008d825e802360722008d822b8023608c6008d82748023608c2008d822e8023608b2008d822880236088e008d821f802360872008d8218802360936008d81bc802360782008d824b80236092a008d81a380236072e008d81cc8023609e6008d81d4802360762008d81dc802360786008d81e48023607a2008d81ed8023607ca008d81f58023607e2008d81fb8023609a2008d82a6802360882008d82ae80236068a008d819a8023609ae008d81a08023607fe008d82b9802360832008d820980236081a008d8205802360806008d827780236087a008d8224802360af6008d804280236064e008d80ad802360356008d81c480236034e008d81c9802360346008d81ca80236066e008d80698023601a2008d806a802360666008d80ae802360646008d82b78023606fe008d825c802360a82008d818880236011a008f82be8023e0126008f804b8023e0afe008f816b8023e05aa008f81958023e0652008f81698023e011e01f78263807de060a01f782a9807de06f601f78104807da0aff049b02bfc0de40aff03c102bfc125c0aff049502bfc0d1c0aff039702bfc0e640aff04f302bfc0ea40aff03b102bfc0ee40aff03c302bfc0f240aff03d102bfc0f6c0aff03e502bfc0fac0aff03f102bfc0fdc0aff04d102bfc12dc0aff038702bfc105c0aff038d02bfc0e2c0aff043702bfc12f40aff039102bfc115c0aff046302bfc13a40aff046102bfc11740aff045902bfc11440aff044702bfc10fc0aff043902bfc10c40aff057302bfc10640aff041302bfc102c0aff040302bfc0c6c0afd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x451001cc111c0073043f001cc10e400730431001cc126c00730379001cc0f0400730497001cc125400730347001cc0e5c00730399001cc13cc007303a9001cc0ec4007303b9001cc0f0c007303c9001cc0f44007303db001cc0f94007303eb001cc0fc4007303f7001cc13440073054d001cc11040073055d001cc0d1400730337001cc0cd4007304a3001cc1284007300c3001cc02e40073037f001cc0e14007302dd001cc07f40073023501154008e0a8e0023825b8008e070e0023820b8008e071a002381c58008e086e0023825e8008e07220023822b8008e08c6002382748008e08c20023822e8008e08b2002382288008e088e0023821f8008e0872002382188008e0936002381bc8008e07820023824b8008e092a002381a38008e072e002381cc8008e09e6002381d48008e0762002381dc8008e0786002381e48008e07a2002381ed8008e07ca002381f58008e07e2002381fb8008e09a2002382a68008e0882002382ae8008e068a0023819a8008e010a002381858008e0ae60023820c8008e0826002382058008e0802002382698008e07f2002381f98008e07da002381f38008e07ba002381e98008e0796002381e28008e0776002381d98008e0756002381d28008e07460023826b8008e06820023819b8008e0ade002381bf8008e0a4a002380468008e02ca0023801c8008e0aea002380118014e0632005380638014e01720053805f8014e0ae2005381c18014e0a9e005382a88014e03e6) (ReplayFast.packedGroup 1 0x1cc151c007304b7001cc0e1c00730417001cc0e340073038b001cc10dc007304bd001cc0e4400730457001cc118c007304e9001cc11840073045d001cc11640073))))
def a0 : List (Nat × Nat) := [(17,0x1fc09303f01c40d802d), (28,0x3f81fa0eb04981f807e01f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x781ed8001e07ca000781f58001e07e2000781fb8001e09a20007825b8001e070e0007820b8001e071a000781c58001e086e0007825e8001e07220007822b8001e08c6000782748001e08c20007822e8001e08b2000782288001e088e0007821f8001e0872000782188001e0ae60007820c8001e0826000782058001e0806000781fe8001e094e000782a38001e0a7e000782a68001e0882000782ae8001e068a0007819b8001e05ea000780038008e0006002381bd8008e0696002381098008e054a002380e18008e096a0518800fc126c003f0379000fc0f04003f04b7000fc0e1c003f0417000fc0e34003f038b000fc10dc003f04bd000fc0e44003f0457000fc118c003f04e9000fc1184003f045d000fc1164003f0451000fc111c003f043f000fc10e4003f0431000fc15cc003f0419000fc104c003f040b000fc1004003f04d3000fc0fe4003f03f3000fc0fb4003f03e7000fc0f74003f03d3000fc0f2c003f03c5000fc0eec003f03b3000fc0eac003f03a5000fc0e8c003f0497000fc1254003f0347000fc0e5c003f0399000fc13cc003f03a9000fc0ec4003f03b9000fc0f0c003f03c9000fc0f44003f03db000fc0f94003f03eb000fc0fc4003f03f7000fc1344003f0403000fc0ffc003f040d000fc151c003f054d000fc1104003f055d000fc135c003f0341000fc0d14003f0337000fc0cd4003f043d000fc1124003f04df000fc1194003f0327000fc0214003f04ef000fc15ec003f0023000fc0c94003f014b000fc0544003f014f000fc1114003f0409000fc0e54003f04bf000fc09c4003f04a5000fc10ec003f03fd000fc037c003f0139000fc014c003f008f000fc157c003f0575000fc15dc003f0025000fc0564003f0333000fc069c003f01ab000fc0e4c003f0389000fc148c003f0289000fc09d4003f02f7000fc024c003f001b000fc0114003f00e7000fc13fc003f034b000fc07ac003f0295000fc1454003f031b000fc14dc003f00e5000fc0bd4003f0007000fc0714003f021301bd4006e0602001b825d8006e0972001b824c8006e092e001b80218006e0082001b800d8007e003e003781cd800de083a003781ce800de083e003781d0800de0852003781cf800de006e04268049c151c012704b70049c0e1c012704170049c0e340127038b0049c10dc012704bd0049c0e44012704570049c118c012704e90049c11840127045d0049c1164012704510049c111c0127043f0049c10e4012704310049c126c012703790049c0f04012704970049c1254012703470049c0e5c012703990049c13cc012703a90049c0ec4012703b90049c0f0c012703c90049c0f44012703db0049c0f94012703eb0049c0fc4012703f70049c13440127054d0049c11040127055d0049c0d14012703370049c127c0127049d0049c0d3c012702290049c07a40127028500e6400960602002580b18009602da00258021800960082002580798009608d6002582458009608f6002580758009602020025827080096004a04848047c014c011f04bd0047c0e44011f04570047c118c011f04e90047c1184011f045d0047c1164011f04510047c111c011f038d0047c0e2c011f04370047c126c011f03790047c0f04011f04970047c1254011f03470047c0e5c011f03990047c13cc011f03a90047c0ec4011f03b90047c0f0c011f03c90047c0f44011f03db0047c0f94011f03eb0047c0fc4011f03f70047c1344011f054d0047c1104011f043d0047c1124011f00230047c052c011f04450047c12fc011f043b0047c12dc011f03870047c105c011f043f0047c10e4011f04310047c15cc011f04190047c104c011f040b0047c100c011f03ff0047c1034011f01510047c1024011f04a50047c0ff4011f01390047c151c011f055d0047c135c011f03410047c037c011f014f0047c0e54011f057b0047c13bc011f03450047c0cd4011f00850047c0c9c011f03370047c0ddc011f008d0047c1594011f02530047c0924011f037f0047c15b4011f01670047c0564011f01ab0047c0e24011f02910047c0a240a29008d824d8023606f2008d81e080236092e008d824a80236068e008d81cb802360732008d8279802360752008d81d8802360772008d81e1802360792008d81e88023607b6008d81f28023607d6008d81f88023607ee008d826880236096e008d81c380236082e008d81c6802360716008d821b80236097a008d81c88023608ae008d82318023609d2008d82308023608ba008d822c8023608a2008d822380236087e008d821c802360862008d82b9802360832008d8209802360816008d82018023607fa008d82a6802360882008d821e802360892008d82a3802360aba008d826b802360682008d82bd8023607fe008d82068023609de008d819380236068a008d819b80236066a008d80ee8023603be008d80ed802360696008d81c480236069e008d80d5802360212008d80018023602b2008d80b58039200a704bd0029c0e4400a704570029c118c00a704e90029c118400a7045d0029c116400a704510029c111c00a7038d0029c0e2c00a704370029c126c00a703790029c0f0400a704970029c125400a703470029c0e5c00a703990029c13cc00a703a90029c0ec400a703b90029c0f0c00a703c90029c0f4400a703db0029c0f9400a703eb0029c0fc400a703f70029c134400a7054d0029c110400a7043d0029c112400a700230029c052c00a704450029c12fc00a7043b0029c12dc00a703870029c105c00a7043f0029c10e400a704310029c15cc00a704190029c104c00a7040b0029c100c00a703ff0029c103400a701510029c102400a704a50029c0ff400a701390029c053c00a703950029c151c00a7055d0029c135c00a703410029c15ec00a704ef0029c0d1400a703350029c021400a703270029c0cdc00a703190029c032c00a700cd0029c056400a701610029c00e400a703770029c159400a701d90029c077400a701db0029c0d5c00a7034b0029c0d3c00a700090029c000c0a01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3a9001bc0ec4006f03b9001bc0f0c006f03c9001bc0f44006f03db001bc0f94006f03eb001bc0fc4006f03f7001bc1344006f04b7001bc0e1c006f0417001bc0e34006f038b001bc10dc006f04bd001bc0e44006f0457001bc118c006f04e9001bc1184006f045d001bc1164006f0451001bc111c006f043f001bc10e4006f0431001bc15cc006f0419001bc104c006f040b001bc100c006f03fd001bc129c006f0547001bc0e3c006f053f001bc1534006f0441001bc1574006f04d7001bc0d04006f0345001bc0cdc006f04c1001bc10ec006f02c1001bc0ac4006f00df001bc0b24006f02c7001bc0c8c006f0217001bc0394006f00fb01a540096060e01f48011c0e34004705470011c12dc004704950011c0e3c0047053f0011c0e1c004704170011c0e2c004704370011c12f4004703910011c115c004704630011c13a4004704610011c1174004704590011c1144004704470011c10fc004704390011c10c40047049b0011c0de4004703c10011c125c004703470011c0e5c004703990011c13cc004703a90011c0ec4004703b90011c0f0c004703c90011c0f44004703db0011c0f94004703eb0011c0fc4004703f70011c13440047054d0011c11040047055d0011c0d14004703350011c1524004704c10011c0b04004702b101634001e0936000781bc8001e07820007824b8001e092a000781a38001e072e000781cc8001e09e6000781d48001e0762000781dc8001e0786000781e48001e07a2) (ReplayFast.packedGroup 1 0x1bc126c006f0379001bc0f04006f0497001bc1254006f0347001bc0e5c006f0399001bc13cc006f))))
def a1 : List (Nat × Nat) := [(3,0x2000fe07c83c41900a004981f8032009), (13,0x3771b0caac52b08f024c0bc03e010007c03200e), (15,0xfe04981f80e202d), (17,0x8003f819a0b004982040fc070), (18,0x1cc0ae054029c144086), (27,0x29010007f039819009303f01c00b0008), (70,0x1fc0c8050827c12607e03881a008c030), (73,0x1fc0f9070824c0fc018)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b7001bc0e1c006f0417001bc0e34006f038b001bc10dc006f04bd001bc0e44006f0457001bc118c006f04e9001bc1184006f045d001bc1164006f0451001bc111c006f043f001bc10e4006f0431001bc126c006f0379001bc0f04006f0497001bc1254006f0347001bc0e5c006f0399001bc13cc006f03a9001bc0ec4006f03b9001bc0f0c006f03c9001bc0f44006f03db001bc0f94006f03eb001bc0fc4006f03f7001bc1344006f054d001bc1104006f055d001bc0d14006f0335001bc0294006f0577001bc135c006f0341001bc15cc006f0419001bc104c006f040b001bc1004006f04d3001bc0fe4006f03f3001bc0fb4006f03e7001bc0f74006f03d3001bc0f2c006f03c5001bc0eec006f03b3001bc0eac006f03a5001bc0e8c006f0575001bc137c006f055f001bc14fc006f02c7001bc14ac006f04c9001bc0ac4006f04cb001bc0abc006f04a7001bc0e54006f02a7001bc02c4006f01a1001bc0dec006f0083001bc00dc00a7001b0029c036c01ad003782a3800de096e003781c3800de082e003781c6800de07160037821b800de097a003781c8800de08ae00378231800de09d200378230800de08ba0037822c800de08a200378223800de087e0037821c800de08620037824d800de06f2003781e0800de092e0037824a800de068e003781cb800de073200378279800de0752003781d8800de0772003781e1800de0792003781e8800de07b6003781f2800de07d6003781f8800de07ee00378268800de0a9a00378220800de0aba003781a2800de066a00378251800de09420037818c800de01720037826c80e12000f05470003c12dc000f03870003c105c000f038d0003c0e2c000f04370003c12f4000f03910003c115c000f04630003c13a4000f04610003c1174000f04590003c1144000f04470003c10fc000f04390003c10c4000f049b0003c0de4000f03c10003c125c000f04950003c0d1c000f03970003c0e64000f04f30003c0ea4000f03b10003c0ee4000f03c30003c0f24000f03d10003c0f6c000f03e50003c0fac000f03f10003c0fdc000f04d10003c1534000f04410003c1574000f03450003c0cdc000f001f0003c0e3c000f02f30003c14fc000f03350003c128c000f04a10003c001c006f0319001bc030c006f00b9001bc02fc006f037f001bc0e14006f0383001bc1494006f020b001bc0894006f02c7001bc14ac006f0551001bc1514006f04c1001bc07f409b1000782a38001e096e000781c38001e082e000781c68001e07160007821b8001e097a000781c88001e08ae000782318001e09d2000782308001e08ba0007822c8001e08a2000782238001e087e0007821c8001e08620007824d8001e06f2000781e08001e092e0007824a8001e068e000781cb8001e0732000782798001e0752000781d88001e0772000781e18001e0792000781e88001e07b6000781f28001e07d6000781f88001e07ee000782688001e0a9a000782208001e0aba000781a28001e066e0007800f8001e071e000781798001e0aee0007826b8001e0682000782b98001e0832000782098001e0816000782008001e09a6000781fc8001e07e6000781f68001e07ce000781ee8001e07a6000781e58001e078a000781dd8001e0766000781d58001e074a000781d18001e0aea0007826f8001e0abe0007829f8001e066a0007800d8001e008a0007803b8001e01ce000780298001e0982000781608001e000e00378131800de058e00378295800de0562003781518129a000f038f0003c151c000f038d0003c126c000f04bd0003c1304000f02c10003c0bf4000f04b70003c0e1c000f04170003c0e2c000f04370003c0e44000f04570003c118c000f04e90003c1184000f045d0003c1164000f04510003c111c000f043f0003c10e4000f04310003c0de4000f03c10003c125c000f04950003c0d1c000f03970003c0e64000f04f30003c0ea4000f03b10003c0ee4000f03c30003c0f24000f03d10003c0f6c000f03e50003c0fac000f03f10003c0fdc000f04d10003c1534000f04410003c1574000f03450003c0cdc000f02f30003c14fc000f04d70003c0d04000f0007001bc11b4006f0281001bc0a8c006f051b001bc0b14006f027b001bc0854006f0217001bc09bc006f02f500d84001e071e000782a38001e071a0007824d8001e097a000782608001e0582000782bb8001e092a000781a38001e072e000781cc8001e096e000781c38001e082e000781c58001e086e000781c88001e08ae000782318001e09d2000782308001e08ba0007822c8001e08a2000782238001e087e0007821c8001e0862000781bc8001e07820007824b8001e09e6000781d48001e0762000781dc8001e0786000781e48001e07a2000781ed8001e07ca000781f58001e07e2000781fb8001e09a2000782a68001e0882000782ae8001e09ae000781a08001e0ae60007820c8001e0826000782058001e0802000782698001e07f2000781f98001e07da000781f38001e07ba000781e98001e0796000781e28001e0776000781d98001e0756000781d28001e0746000782ba8001e0a7e000782018001e068a0007819b8001e094e000781fe8001e000e00378158800de006e008f81638023e08e6008f81878023e042e008f800a80d2a00a7038d0029c151c00a704b70029c125400a7001f0029c0e3c00a7053f0029c0e1c00a704170029c0e2c00a704370029c12f400a703910029c115c00a704630029c13a400a704610029c117400a704590029c114400a704470029c10fc00a704390029c10c400a7049b0029c0de400a703c10029c125c00a703470029c0e5c00a703990029c13cc00a703a90029c0ec400a703b90029c0f0c00a703c90029c0f4400a703db0029c0f9400a703eb0029c0fc400a703f70029c134400a7054d0029c110400a7055d0029c135c00a703410029c0d1400a703370029c0cd400a7043d0029c112400a704bf0029c0b0c00a7029b0029c111400a702c50029c082c00a7037f0029c159c0a61) (ReplayFast.packedGroup 3 0x3781f8800de07ee00378268800de0a9a00378220800de0aba003781a2800de066a003781c9800de014a003782bb800de09ae003781a0800de0ae60037820c800de082600378205800de080200378269800de07f2003781f9800de07da003781f3800de07ba003781e9800de0796003781e2800de0776003781d9800de0756003781d2800de0746003782ba800de09be003782af800de003e003781c7800de066e0037825c800de09460037824f800de09820037821d800de09b60037801b8014e049e0053812e8014e04160053810a8014e0a4e005381bf8014e06f6005381c18014e01860053802b8014e003a005380b98014e00360053804a80242006f001f001bc0e3c006f0547001bc0b04006f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x37821b800de097a003781c8800de08ae00378231800de09d200378230800de08ba0037822c800de08a200378223800de087e0037821c800de08620037824d800de06f2003781e0800de092e0037824a800de068e003781cb800de073200378279800de0752003781d8800de0772003781e1800de0792003781e8800de07b6003781f2800de07d6) (ReplayFast.packedGroup 0 0x3782a3800de096e003781c3800de082e003781c6800de0716))))
def a2 : List (Nat × Nat) := [(3,0x7f03e41c209303f00b403e019), (27,0x10007f03e01cc09303f00b403e019)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x782318001e09d2000782308001e08ba0007822c8001e08a2000782238001e087e0007821c8001e08620007824d8001e06f2000781e08001e092e000782798001e0752000781d88001e0772000781e18001e0792000781e88001e07b6000781f28001e07d6000781f88001e07ee000782688001e0a9a000782208001e0aba0007826b8001e0682000782b98001e0832000782098001e0816000782008001e09a6000781fc8001e07e6000781f68001e07ce000781ee8001e07a6000781e58001e078a000781dd8001e0766000781d58001e074a000781d18001e0aea0007800f8001e071e000782018001e068a0007819b8001e066a0007821e8001e08920007824f8001e093a000780038025e069e009780498025e03d2009781c98025e012e00cb806580346097e00d182228034601a200d381878034e04ae00d3812e8034e041600d3810a8034e0a9e00d380e88034e06fe00d380298034e06f600d3804e8034e00aa00d3817a8034e00f200d382a98017a01a304bd0068c0e4401a304570068c118c01a304e90068c118401a3045d0068c116401a304510068c0e3401a3038b0068c10dc01a3049b0068c0de401a303c10068c125c01a304950068c0d1c01a303970068c0e6401a304f30068c0ea401a303b10068c0ee401a303c30068c0f2401a303d10068c0f6c01a303e50068c0fac01a303f10068c0fdc01a304d10068c153401a3043d0068c112401a305470068c111c01a304410068c12dc01a303870068c105c01a3043f0068c10e401a304310068c157401a303450068c0cd401a303370068c15cc01a304190068c104c01a3040b0068c100c01a3001f0068c0e3c01a300070068c0d3c01a300930068c0e4c01a300cb0068c12fc01a304450068c0b0c01a300970068c07a401a302f30068c0c8401a305770068c135c01a303410068c100401a304d30068c0fe401a303f30068c0fb401a303e70068c0f7401a303d30068c0f2c01a303c50068c0eec01a303b30068c0eac01a303a50068c0e8c01a305750068c14fc01a304a30068c127401a305490068c0b1c01a3052b0068c0c8c01a3029f0068c131401a3029d0068c0dec01a304a70068c020c01a300a30068c0aec01a304b30068c0e5401a304dd0068c0a5401a305150068c02c401a3031b0068c14dc01a300d70068c037401a3017d0068c014c01a301770068c0c3401a302010068c05c401a3024b0068c093401a3021901c04032e03d200cb81798032e096e00cb824a8032e0a7e00cb825e8032e093e00cb824e8032e093600cb82608032e087600cb81608032e015e00cb81418032e039e00cb80e68032e096200cb812e80b12015f049b0057c12f4015f04c10057c12dc015f04950057c129c015f03fd0057c0ac4015f013d0057c0b1c015f02c90057c08540555009782a38025e096e009781c38025e082e009781c68025e07160097821b8025e097a009781c88025e08ae009782318025e09d2009782308025e08ba0097822c8025e08a2009782238025e087e0097821c8025e08620097824d8025e06f2009781e08025e092e0097824a8025e068e009781cb8025e0732009782798025e0752009781d88025e0772009781e18025e0792009781e88025e07b6009781f28025e07d6009781f88025e07ee009782688025e0a9a009782208025e0aba009781a28025e066e0097819a8025e0972009782518025e093e0097818c8025e017e009781c18025e0446009782a88025e09b605268003c151c000f04b70003c0e1c000f04170003c0e34000f038b0003c10dc000f04bd0003c0e44000f04570003c118c000f04e90003c1184000f045d0003c1164000f04510003c111c000f043f0003c10e4000f04310003c126c000f03790003c0f04000f04970003c1254000f03470003c0e5c000f03990003c13cc000f03a90003c0ec4000f03b90003c0f0c000f03c90003c0f44000f03db0003c0f94000f03eb0003c0fc4000f03f70003c1344000f054d0003c1104000f055d0003c0d14000f03370003c007c000f038f0003c0bcc000f053f0003c0cd4000f0007004bc0e4c012f00a5004bc00dc012f02c3004bc023c012f0319004bc030c012f00bf004bc0dfc012f0383004bc153c012f01f3004bc14ac012f04c302a54023e097a008f81c88023e08ae008f82318023e09d2008f82308023e08ba008f822c8023e08a2008f81c68023e0716008f821b8023e0936008f81bc8023e0782008f824b8023e092a008f81a38023e072e008f81cc8023e09e6008f81d48023e0762008f81dc8023e0786008f81e48023e07a2008f81ed8023e07ca008f81f58023e07e2008f81fb8023e09a2008f82a68023e087a008f82248023e097e008f82228023e003e008f81c78023e0a8e008f81618023e0aee008f825b8023e070e008f820b8023e088e008f821f8023e0872008f82188023e0882008f82ae8023e09ae008f81a08023e0ae6008f820c8023e0826008f82058023e0802008f82698023e07f2008f81f98023e07da008f81f38023e07ba008f81e98023e0796008f81e28023e0776008f81d98023e0756008f81d28023e0746008f82ba8023e09be008f82af8023e0a7e008f81a28023e066e008f819a8023e0036008f803b8023e01b6008f80298023e0416008f82a48023e058e008f82958023e053e008f814e8023e06f6008f82538023e0106008f815d8023e01ae008f805880e5200a705470029c12dc00a703870029c105c00a7038d0029c0e2c00a704370029c12f400a703910029c115c00a704630029c13a400a704610029c117400a704590029c114400a704470029c10fc00a704390029c10c400a7049b0029c0de400a703c10029c125c00a704950029c0d1c00a703970029c0e6400a704f30029c0ea400a703b10029c0ee400a703c30029c0f2400a703d10029c0f6c00a703e50029c0fac00a703f10029c0fdc00a704d10029c153400a704410029c157400a704d70029c0d0400a703450029c0cd400a7043d0029c112400a7037f0029c159c0a61) (ReplayFast.packedGroup 3 0x439004bc10c4012f0441004bc1574012f04d7004bc0d04012f0573004bc1064012f0413004bc102c012f0401004bc134c012f03f9004bc0fcc012f03ed004bc0f9c012f03dd004bc0f4c012f03cb004bc0f14012f03bb004bc0ecc012f03ab004bc0e94012f03a3004bc15d4012f001f004bc0e3c012f0345004bc0cdc012f0335004bc127c012f049d004bc0c3c012f0263004bc0994012f025d004bc082c012f054f004bc085c012f00bf004bc0274012f034b004bc014c012f008f004bc03f4012f0075004bc0d3c012f01d1004bc0bd400290007824a8001e068e000781cb8001e0732000782a38001e096e000781c38001e082e000781c68001e07160007821b8001e097a000781c88001e08ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x497004bc1254012f0347004bc0e5c012f0399004bc13cc012f03a9004bc0ec4012f03b9004bc0f0c012f03c9004bc0f44012f03db004bc0f94012f03eb004bc0fc4012f03f7004bc1344012f054d004bc10f4012f0449004bc12fc012f0445004bc001c012f0389004bc15dc012f0547004bc12dc012f0387004bc105c012f0447004bc10fc012f) (ReplayFast.packedGroup 1 0x4bc12f4012f0391004bc115c012f0463004bc13a4012f0461004bc1174012f0459004bc1144012f038d004bc0e2c012f0437004bc126c012f0379004bc0f04012f))))
def a3 : List (Nat × Nat) := [(3,0x1fc0e104981f805a01f), (41,0x12e07f02b812607e03580f805a00e), (71,0x2000fe073824c0fc03e01c00b403e019), (75,0x7f039c16209303f01e405a01f), (87,0x49010007c03c41dc0e607203401900c104981e40e0067)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57819b8015e066a0057821e8015e08920057824f8015e093a005781878015e04c6005781058015e042a0057810b8015e06fe005781bd8015e0696005782b38015e01860057802b8017e01fa005f80378017e00ea005f803b8017e002a005f800d8017e05ea005f80e880d3a00a704950029c0d1c00a703970029c0e6400a705470029c12dc00a703870029c105c00a7038d0029c0e2c00a704370029c12f400a703910029c115c00a704630029c13a400a704610029c117400a704590029c114400a704470029c10fc00a704390029c10c400a7049b0029c0de400a703c10029c125c00a704f30029c0ea400a703b10029c0ee400a703c30029c0f2400a703d10029c0f6c00a703e50029c0fac00a703f10029c0fdc00a704d10029c153400a704410029c157400a704d70029c0d0400a705730029c106400a704130029c102c00a704010029c134c00a703f90029c0fcc00a703ed0029c0f9c00a703dd0029c0f4c00a703cb0029c0f1400a703bb0029c0ecc00a703ab0029c0e9400a703a30029c15d400a7001f0029c0e3c00a7053f0029c0d1400a703370029c0cd400a7043d0029c112400a7049f0029c127400a704bf0029c0b0c00a704450029c025c00a702ef0029c0a6c00a702c50029c0c3c00a702630029c095c00a7025d0029c082c00a702150029c153c00a700d30029c0dfc00a70053002fc0dec00bf0099002fc023c00bf0055002fc01e400bf0553002fc0d3c00bf01d1002fc0bd400bd0097800f8025e071e009782a38025e0586009780038025e0712009782bb8025e071a009781c58025e086e0097825e8025e07220097822b8025e08c6009782748025e08c20097822e8025e08b2009782288025e088e0097821f8025e0872009782188025e096e0097824d8025e06f2009781e08025e092e0097824a8025e068e009781cb8025e0732009782798025e0752009781d88025e0772009781e18025e0792009781e88025e07b6009781f28025e07d6009781f88025e07ee009782688025e09be009781c38025e082e009782a68025e0882009782ae8025e09ae009781a08025e0abe0097829f8025e0ae60097820c8025e0826009782058025e0806009781a28025e066e0097819a8025e0726009780d48025e012e00d1806880356062a00d581268035604c200d58163803560a5600d5814f80356098a00d5826180356053a00d581bd803560a9600d582538035607fa00d5804180356017e00d5815d8035601f200d5808380356072a00d5809180356016200d580988035a01a303930068c025c01a305470068c12dc01a303870068c105c01a3038d0068c0e2c01a304370068c12f401a303910068c115c01a304630068c13a401a304610068c117401a304590068c114401a304470068c10fc01a304390068c10c401a3049b0068c0de401a303c10068c125c01a304950068c0d1c01a303970068c0e6401a304f30068c0ea401a303b10068c0ee401a303c30068c0f2401a303d10068c0f6c01a303e50068c0fac01a303f10068c0fdc01a304d10068c153401a304410068c157401a303450068c0cd401a300070068c0e2401a301a90068c007c01a3038f0068c0b0c01a305770068c137c01a304d70068c0d0401a3055f0068c14fc01a3030b0068c15cc01a304190068c104c01a3040b0068c100c01a303370068c034401ab0267006ac094401ab0259006ac0b1c01ab052b006ac15a401ab029f006ac131401ab029d006ac155c01ab037b006ac129c01ab03fd006ac0dfc01ab0083006ac154c01ab02bb006ac03e401ab0107006ac081401ab0395006ac048c01ab0309006ac02c401ab012d00354034601a600d182a380346096e00d181c380346082e00d181c680346071600d1821b80346097a00d181c88034608ae00d182318034609d200d182308034608ba00d1822c8034608a200d1822380346087e00d1821c80346086200d1824d8034606f200d181e080346092e00d1824a80346068e00d181cb80346073200d1827980346075200d181d880346077200d181e180346079200d181e88034607b600d181f28034607d600d181f88034607ee00d18268803460a9a00d18220803460aba00d181a280346066a00d1800380346071200d181c980346035200d1806580346014a00d180858034201a705470069c12dc01a703870069c105c01a7038d0069c0e2c01a704370069c12f401a703910069c115c01a704630069c13a401a704610069c117401a704590069c114401a704470069c10fc01a704390069c10c401a7049b0069c0de401a703c10069c125c01a704950069c0d1c01a703970069c0e6401a704f30069c0ea401a703b10069c0ee401a703c30069c0f2401a703d10069c0f6c01a703e50069c0fac01a703f10069c0fdc01a704d10069c153401a704410069c157401a703450069c0cd401a703190069c02fc0aa100d1800380346071200d182bb80346092a00d181a380346072e00d181cc803460a8e00d1825b80346070e00d1820b80346071a00d181c580346086e00d1825e80346072200d1822b8034608c600d182748034608c200d1822e8034608b200d1822880346088e00d1821f80346087200d1821880346093600d181bc80346078200d1824b8034609e600d181d480346076200d181dc80346078600d181e48034607a200d181ed8034607ca00d181f58034607e200d181fb8034609a200d182a680346088200d182ae8034609ae00d181a0803460ae600d1820c80346082600d1820580346080200d182698034607f200d181f98034607da00d181f38034607ba00d181e980346079600d181e280346077600d181d980346075600d181d280346074600d182ba8034609be00d182af80346003e00d181c780346068a00d1819b80346066a00d1825080346093a00d1800d80346011e00d180958034605d600d1812d80346024a00d181ca80346063a00d1808a8034603aa03568065c12e4019704b70065c127c0197049d0065c0d3c019701d10065c07340197031b0065c12bc050d) (ReplayFast.packedGroup 4 0x7981bc801e607820079824b801e6092a007981a3801e6072e007981cc801e609e6007981d4801e60762007981dc801e60786007981e4801e607a2007981ed801e607ca007981f5801e607e2007981fb801e609a2007982a6801e60882007982ae801e6068a0079819b801e6003e007981c7801e60a7e00798029801e6098200798160801e6000e007981c4801e608760079802b801e600be007981c9801e60ae60079820c801e6082600798205801e608060079824f801e6093a00798295801e6006e00798057801e6095a007981a7801e6096201ca802fc12dc00bf0495002fc0bbc00bf02c7002fc14ac00bf02b1002fc0a8c094d005782bb8015e092a005781a38015e072e005781cc8015e0a8e0057825b8015e070e0057820b8015e071a005781c58015e086e0057825e8015e07220057822b8015e08c6005782748015e08c20057822e8015e08b2005782288015e088e0057821f8015e0872005782188015e0936005781bc8015e07820057824b8015e09e6005781d48015e0762005781dc8015e0786005781e48015e07a2005781ed8015e07ca005781f58015e07e2005781fb8015e09a2005782a68015e0882005782ae8015e09ae005781a08015e0ae60057820c8015e0826005782058015e0802005782698015e07f2005781f98015e07da005781f38015e07ba005781e98015e0796005781e28015e0776005781d98015e0756005781d28015e0746005782ba8015e09be005782af8015e068a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7981c5801e6086e0079825e801e607220079822b801e608c600798274801e608c20079822e801e608b200798228801e6088e0079821f801e6087200798218801e60936) (ReplayFast.packedGroup 0 0x1e6071a007982a3801e6096e007981c3801e6082e))))
def a4 : List (Nat × Nat) := [(41,0x1fc0e704981f805a01f), (43,0xfe07882e016209303f019c0c201f), (47,0x1f20f107703ac1c80d006082c0126070), (60,0x4001fc0b804981f805a01f), (101,0x7f03e01c00b8050024c0fc018), (105,0x3f81ce0b804981f807e01f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f82ae8007e068a001f819b8007e066a001f81318007e04ce001f80038007e06fa001f81c78007e0a7e001f81608007e056602c68003c126c000f03790003c0f04000f04970003c1254000f03470003c0e5c000f03990003c13cc000f03a90003c0ec4000f03b90003c0f0c000f03c90003c0f44000f03db0003c0f94000f03eb0003c0fc4000f03f70003c1344000f03ff0003c12dc000f03870003c105c000f038d0003c0e2c000f04370003c12f4000f03910003c115c000f04630003c13a4000f04610003c1174000f04590003c1144000f04470003c10fc000f04390003c10c4000f05730003c1064000f04130003c1034000f05470003c1534000f04410003c1574000f04d70003c0d04000f03450003c0cdc000f03350003c12e4000f04a30003c127c000f001f0003c0e3c000f053f0003c001c00a703770029c00dc00a70053002bc159400af0303002bc099c00af0263002bc077400af01df002bc076c00af034b002bc0e2400af034f002bc03f400af00570030c130400c3043b0030c0b0400c3005f0030c0b1c00c3052b0030c0e4c00c304db0030c0ac400c302af0030c0c8c00c301a90030c029400c3010b0030c149c00c304090030c0e5400c303830030c044400c301730030c048400c3017f00bc4015e0a8e0057825b8015e070e0057820b8015e071a005781c58015e086e0057825e8015e07220057822b8015e08c6005782748015e08c20057822e8015e08b2005782288015e088e0057821f8015e0872005782188015e0936005781bc8015e07820057824b8015e092a005781a38015e072e005781cc8015e09e6005781d48015e0762005781dc8015e0786005781e48015e07a2005781ed8015e07ca005781f58015e07e2005781fb8015e09a2005782a68015e0882005782ae8015e068a0057819b8015e066a005780038015e06ee005780298015e0aca005781318015e04ce0057801b8015e003e005781c78015e0a7e005782b98015e0832005782098015e0816005782008015e09a6005781fc8015e07e6005781f68015e07ce005781ef8015e0586005782b48015e0a56005782ab8015e098a005781bf8015e0382051c8029c151c00a704b70029c0e1c00a704170029c0e3400a7038b0029c10dc00a704bd0029c0e4400a704570029c118c00a704e90029c118400a7045d0029c116400a704510029c111c00a7043f0029c10e400a704310029c126c00a703790029c0f0400a704970029c125400a703470029c0e5c00a703990029c13cc00a703a90029c0ec400a703b90029c0f0c00a703c90029c0f4400a703db0029c0f9400a703eb0029c0fc400a703f70029c134400a7054d0029c110400a7055d0029c0d1400a703350029c0cdc00a700070029c0ddc00a700370029c007c00a7038f0029c14fc00a7024f0029c094c00a702490029c0dfc00a70053002bc15a40aad005380038014e06ee005382a38014e096e005381c38014e082e005381c68014e07160053821b8014e097a005381c88014e08ae005382318014e09d2005382308014e08ba0053822c8014e08a2005382238014e087e0053821c8014e08620053824d8014e06f2005381e08014e092e0053824a8014e068e005381cb8014e0732005382798014e0752005381d88014e0772005381e18014e0792005381e88014e07b6005381f28014e07d6005381f88014e07ee005382688014e0a9a005382208014e0aba005381a28014e066e005381248014e06fe005381218014e070a005380308014e066a005380548014e00fa005381298014e049e005381258014e06320053801b8014e003e005381c78014e0a7e005381858014e0ae60053820c8014e0826005382058014e0806005382608014e0876005381608014e0ada0053802f8014e058e005382958014e00f6005381c98014e064a005380358014e015e005382a98014e054e037a801bc0934006f025f02b24001e071a000782a38001e096e0007824a8001e003e000781c78001e0a7e0007824d8001e06f2000781e08001e092e000781a38001e072e000781cc8001e09e6000781d48001e0762000781dc8001e0786000781e48001e07a2000781ed8001e07ca000781f58001e07e2000781fb8001e09a2000781c38001e082e000781c58001e086e0007825e8001e07220007822b8001e08c6000782748001e08c20007822e8001e08b2000782288001e088e0007821f8001e0872000782188001e0ae60007820c8001e0826000782058001e0806000782a68001e0882000782ae8001e068a0007819b8001e066a0007824f8001e093a000780298001e09820007821d8001e058200078003800de04ba0037812f800de04c20037802f800de0a560037801b8015e0726005781a78015e015e005782588015e095a01ce8003c007c000f038f0003c151c000f038d0003c126c000f04bd0003c014c000f04c10003c0b04000f03910003c115c000f04630003c13a4000f04610003c1174000f04590003c1144000f04470003c0e2c000f04370003c0de4000f03c10003c125c000f04950003c0d1c000f03970003c0e64000f04f30003c0ea4000f03b10003c0ee4000f03c30003c0f24000f03d10003c0f6c000f03e50003c0fac000f03f10003c0fdc000f04d10003c1534000f04410003c10ec000f0007002bc0e2400af0577002bc12dc00af0387002bc105c00af043f002bc10e400af0431002bc157400af04d7002bc0d0400af0573002bc106400af0413002bc102c00af0401002bc134c00af03f9002bc0fcc00af03ed002bc0f9c00af03dd002bc0f4c00af03cb002bc0f1400af03bb002bc0ecc00af03ab002bc0e9400af03a3002bc15d400af04df002bc157c00af053f002bc0d1400af0337002bc0cd400af04b9002bc128c00af049f002bc015c00f3005f003cc0e4c00f304db003cc06a400f300790047c099c011f02530047c032c011f05270047c0294011f010b0047c0e0c011f00bf0047c05cc011f001d0047c006c011f00950047c05ec011f00910047c123c02f1) (ReplayFast.packedGroup 3 0x4570029c118c00a704e90029c118400a7045d0029c116400a704510029c111c00a7043f0029c10e400a704310029c15cc00a704190029c104c00a7040d0029c0e4c00a702ad0029c042c00a704a50029c048400a7011302044007e0a8e001f825b8007e070e001f820b8007e071a001f81c58007e086e001f825e8007e0722001f822b8007e08c6001f82748007e08c2001f822e8007e08b2001f82288007e088e001f821f8007e0872001f82188007e0936001f81bc8007e0782001f824b8007e092a001f81a38007e072e001f81cc8007e09e6001f81d48007e0762001f81dc8007e0786001f81e48007e07a2001f81ed8007e07ca001f81f58007e07e2001f81fb8007e09a2001f82a68007e0882))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3230029c0e2400a7049b0029c0de400a703c10029c125c00a704950029c0d1c00a703970029c0e6400a704f30029c0ea400a703b10029c0ee400a703c30029c0f2400a703d10029c0f6c00a703e50029c0fac00a703f10029c0fdc00a704d10029c0ffc00a704b70029c0e1c00a704170029c0e3400a7038b0029c10dc00a704bd0029c0e4400a7) (ReplayFast.packedGroup 0 0xa7))))
def a5 : List (Nat × Nat) := [(3,0x7f024c0fc02d), (15,0x1fc0eb050824c0fc070), (27,0x33c1820b904f824c08201e), (41,0x2c00fe07c03c01d20e6070024c10007e028008003a019)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c3000fc0f24003f03d1000fc0f6c003f03e5000fc0fac003f03f1000fc0fdc003f04d1000fc1534003f043d000fc1124003f04bf000fc1114003f0389000fc151c003f04b7000fc0e1c003f0417000fc111c003f043f000fc10e4003f0431000fc1104003f055d000fc135c003f0341000fc03f4003f03ff000fc15cc003f0419000fc104c003f040d000fc137c003f0409000fc03a4003f0113000fc002c003f000d000fc04cc003f00ed000fc0c94003f0149000fc0e3c003f053f000fc0b0c058d000d825d800360972000d8283800360242000d8243800360232000d820e80036084e000d82148107a000305470000c12dc000303870000c105c0003038d0000c0e2c000304370000c12f4000303910000c115c000304630000c13a4000304610000c1174000304590000c1144000304470000c10fc000304390000c10c40003049b0000c0de4000303c10000c125c000304950000c0d1c000303970000c0e64000304f30000c0ea4000303b10000c0ee4000303c30000c0f24000303d10000c0f6c000303e50000c0fac000303f10000c0fdc000304d10000c1534000304410000c1574000303450000c0cdc000303010000c1594000301df0000c0e24000304d70000c0d04000301dd0000c0d2c000300fd0000c0764000303570000c0c0c000300070000c0df4000303ff0000c15cc000304190000c104c0003040d0000c0cd40003043d0000c1124000304c10000c007c000303270000c022c0003057b0000c06ac000300010006c0c94001b02b90006c056c001b04090006c0584001b016f0006c044c001b000b0006c13fc001b05170283400060a8e0001825b80006070e0001820b80006071a000181c580006086e0001825e8000607220001822b8000608c6000182748000608c20001822e8000608b20001822880006088e0001821f80006087200018218800060936000181bc8000607820001824b80006092a000181a380006072e000181cc8000609e6000181d4800060762000181dc800060786000181e48000607a2000181ed8000607ca000181f58000607e2000181fb8000609a2000182a6800060882000182ae80006068a0001819a80006066e00018180800060aca000180ef8000607120001826080006003e000180d58000603ba000181a58000601160001821d8000609ae000181a08000601fa000180ec8000606ae000181318000604b20001818180006000e000181be800060ae60001820c80006082600018205800060806000181ff80006081a0001824c800060002000d802b800360272000d81fe80036094a000d8204800360226000d8005800360242000d80dc80036024e000d80ff8003609fe000d80fd80036001a037e8000c0c04000305470000c1594000300010029c12dc00a703870029c105c00a7038d0029c0e2c00a704370029c12f400a703910029c115c00a704630029c13a400a704610029c117400a704590029c114400a704470029c10fc00a704390029c10c400a7049b0029c0de400a703c10029c125c00a704950029c0d1c00a703970029c0e6400a704f30029c0ea400a703b10029c0ee400a703c30029c0f2400a703d10029c0f6c00a703e50029c0fac00a703f10029c0fdc00a704d10029c153400a704410029c157400a703450029c0cd400a703370029c077c00a703890029c130400a7001f0029c06ac00a7043d0029c112400a704d70029c0d0400a7057b0029c077400a7034b0029c022c00a700fd0029c076c00a7034f0029c076400a703570029c098c00a702590029c099c00a703030029c001c00a7037d0029c15cc00a704190029c104c00a7040b0029c100c00a703ff0029c103400a704df0029c12ec00a704b90029c126400a7031b0029c042400a7010b0029c041400a703fd0029c0e4c00a7041d0029c129400a702d70029c107c00a704090029c0cac00a704290029c044c00a7000b0029c0b4c00a704270029c06e400a703130029c046400a701ff0029c150c00a705070029c0c2400a701fb0029c0c1c00a7012f0029c0dfc00a7056b0039400060a8e0001825b80006070e0001820b80006071a000181c580006086e0001825e8000607220001822b8000608c6000182748000608c20001822e8000608b20001822880006088e0001821f80006087200018218800060936000181bc8000607820001824b80006092a000181a380006072e000181cc8000609e6000181d4800060762000181dc800060786000181e48000607a2000181ed8000607ca000181f58000607e2000181fb8000609a2000182a6800060882000182ae80006068a0001819a80006066e000180ef8000607120001826080006003e000180d580006087a000182248000609ae000181a0800060af6000180ee8000606960001804580006064e0001807e8000603b6000181a78000603b2000181ab800060606000182b980006083200018209800060816000182018000607fe00018206800060646000180ac8000602c2000180b78000600a60001802b800060212000181fe80006094a00018154800060812000181bd800060016000180008004a00af04bd002bc0e4400af0457002bc118c00af04e9002bc118400af045d002bc116400af0451002bc111c00af038d002bc0e2c00af0437002bc126c00af0379002bc0f0400af0497002bc125400af0347002bc0e5c00af0399002bc13cc00af03a9002bc0ec400af03b9002bc0f0c00af03c9002bc0f4400af03db002bc0f9400af03eb002bc0fc400af03f7002bc134400af054d002bc110400af043d002bc112400af0547002bc12dc00af0387002bc105c00af043f002bc10e400af0431002bc157400af04d7002bc0d0400af057b002bc0c9c00af0345002bc0cdc00af01df002bc0e2400af01dd002bc0d2c00af00fd002bc0cd400af008b002bc06ac00af0159002bc05bc00af01d9002bc0d5c00af0303002bc0ffc00af0573002bc106400af0413002bc103400af0123002bc048400af00f1002bc044c00af008d002bc12940811) (ReplayFast.packedGroup 3 0x2182b980086083200218209800860816002182008008609a6002181fc8008607e6002181f68008607ce002181ee8008607a6002181e580086078a002181dd800860766002181d580086074a002181d18008609460021824e800860932002180938008602520021801580086005a0021800c800860042005381c08014e07360053810d8014e03da005381ce8014e06f6005381d08014e010e005381cf8014e00260053823480052003f04bd000fc0e44003f0457000fc118c003f04e9000fc1184003f045d000fc1164003f0451000fc0e34003f038b000fc10dc003f049b000fc0de4003f03c1000fc125c003f0495000fc0d1c003f0397000fc0e64003f04f3000fc0ea4003f03b1000fc0ee4003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21821c8008608620021824d8008606f2002181e080086092e0021824a80086068e002181cb80086073200218279800860752002181d8800860772002181e1800860792002181e88008607b6002181f28008607d6002181f88008607ee00218268800860a9a00218220800860aba002181a280086066a0021804d800860696002180038008606fa) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2181c380086082e002181c68008607160021821b80086097a002181c88008608ae002182318008609d2002182308008608ba0021822c8008608a20021822380086087e) (ReplayFast.packedGroup 0 0x86069e002182a380086096e))))))
def a6 : List (Nat × Nat) := [(0,0x3f81cc0be05c027c12607e), (6,0x1bb8d86160070024c10006102e014009e020), (15,0x8003f81ce0e006602c012608003f008003a011), (16,0x2c20fe05e02e013009304801f80b005001b808003a008)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d30039c0fe400e703f30039c0fb400e703e70039c0f7400e703d30039c0f2c00e703c50039c0eec00e703b30039c0eac00e703a50039c0e8c00e705470039c153400e704410039c157400e704d70039c0d0400e700010039c0ddc00e705750039c157c00e705770039c015c00e7001b0039c010c00e700070039c0df400e703450039c0cdc00e702070039c01ac00e700330039c0e1400e701f90030401ae069e006b8003801ae06fa006b82a3801ae096e006b81c3801ae082e006b81c6801ae0716006b821b801ae097a006b81c8801ae08ae006b8231801ae09d2006b8230801ae08ba006b822c801ae08a2006b8223801ae087e006b821c801ae0862006b824d801ae06f2006b81e0801ae092e006b824a801ae068e006b81cb801ae0732006b8279801ae0752006b81d8801ae0772006b81e1801ae0792006b81e8801ae07b6006b81f2801ae07d6006b81f8801ae07ee006b8268801ae0a9a006b8220801ae0aba006b81a2801ae066e006b825d801ae0942006b824e801ae06ae006b80f0801ae03ae006b80ea801ae0196006b8134801ae036a006b818e801ae05d2028c8030c128c00c304a10030c08bc0709005780008015e06ee005780038015e06fa005782a38015e096e005781c38015e082e005781c68015e07160057821b8015e097a005781c88015e08ae005782318015e09d2005782308015e08ba0057822c8015e08a2005782238015e087e0057821c8015e08620057824d8015e06f2005781e08015e092e0057824a8015e068e005781cb8015e0732005782798015e0752005781d88015e0772005781e18015e0792005781e88015e07b6005781f28015e07d6005781f88015e07ee005782688015e0a9a005782208015e0aba005781a28015e066e0057819a8015e0946005782508015e01860057805c8015e01a6005781bf8015e070a005782608015e03f600578118808ba00a7049f0029c127400a701cd01a7400b6003e002d8190800b60aee002d81c6800b60716002d821b800b6097a002d81c8800b608ae002d8231800b609d2002d8230800b608ba002d822c800b608a2002d8223800b6087e002d821c800b60862002d825b800b60936002d81bc800b60782002d824b800b6092a002d81a3800b6072e002d81cc800b609e6002d81d4800b60762002d81dc800b60786002d81e4800b607a2002d81ed800b607ca002d81f5800b607e2002d81fb800b609a2002d826f800b60a8e002d81c3800b6082e002d82a6800b60882002d82ae800b609ae002d81a0800b60abe002d82b9800b60832002d8209800b60816002d8201800b607fe002d8206800b6068a002d819b800b60976002d825c800b6093e002d824e800b60246002d8006800b60636002d8010800b60812002d8252800b607fa002d8084800b60206002d81a7800b6083a002d80e6800b6083e002d80f0800b60852002d81ab800b6021e04268010c0c74004305470010c12dc004303870010c105c0043038d0010c0e2c004304370010c12f4004303910010c115c004304630010c13a4004304610010c1174004304590010c1144004304470010c10fc004304390010c10c40043049b0010c0de4004303c10010c125c004304950010c0d1c004303970010c0e64004304f30010c0ea4004303b10010c0ee4004303c30010c0f24004303d10010c0f6c004303e50010c0fac004303f10010c0fdc004304d10010c1534004304410010c1574004303450010c0cdc004304df0010c12ec004304b90010c12840043049d0010c044c0043010d0010c0444004303570010c109c004303950010c08f4004304290010c07540043041f0010c07840043041d0010c0414069d001f80038007e06fa001f82a38007e096e001f81c38007e082e001f81c68007e0716001f821b8007e097a001f81c88007e08ae001f82318007e09d2001f82308007e08ba001f822c8007e08a2001f82238007e087e001f821c8007e0862001f824d8007e06f2001f81e08007e092e001f824a8007e068e001f81cb8007e0732001f82798007e0752001f81d88007e0772001f81e18007e0792001f81e88007e07b6001f81f28007e07d6001f81f88007e07ee001f82688007e0a9a001f82208007e0aba001f81a28007e066e001f819a8007e0666001f80d28007e0356001f80d48007e072a001f81c78007e0726001f815e8007e0a7e001f81088007e0a32001f80118007e054604a68000c126c000303790000c0f04000304970000c1254000303470000c0e5c000303990000c13cc000303a90000c0ec4000303b90000c0f0c000303c90000c0f44000303db0000c0f94000303eb0000c0fc4000303f70000c1344000304b70000c0e1c000304170000c0e340003038b0000c10dc000304bd0000c0e44000304570000c118c000304e90000c11840003045d0000c1164000304510000c111c0003043f0000c10e4000304310000c15cc000304190000c104c0003040b0000c100c000305470000c1534000304410000c1574000304d70000c0d04000303450000c0cdc000303350000c137c000303010000c1594000303030000c099c000302590000c098c000301d90000c0774000301df0000c076c000303570000c0d2c000303890000c0d3c000300fd0000c0004003f0551000fc00ac003f002d000fc007c004304a50010c0ff4004300030010c0424004300210091400b60a8e002d825b800b6070e002d820b800b6071a002d81c5800b6086e002d825e800b60722002d822b800b608c6002d8274800b608c2002d822e800b608b2002d8228800b6088e002d821f800b60872002d8218800b60936002d81bc800b60782002d824b800b6092a002d81a3800b6072e002d81cc800b609e6002d81d4800b60762002d81dc800b60786002d81e4800b607a2002d81ed800b607ca002d81f5800b607e2002d81fb800b609a2002d82a6800b60882002d82ae800b6068a002d819a800b6035605488015c12ec005704b90015c046c005701190015c1074005704270015c10a4083d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3181c5800c6086e0031824d800c606f2003181e0800c6092e0031824a800c6068e003181cb800c6073200318279800c60752003181d8800c60772003181e1800c60792003181e8800c607b6003181f2800c607d6003181f8800c607ee00318268800c60a9a00318220800c6087a00318224800c60a8e0031825b800c6070e0031820b800c6087e0031821c800c60862003182ae800c609ae003181a0800c6025600318039800c606fe003182b3800c60002003181bb800c60aee0031826f800c60abe003182b9800c6083200318209800c6081600318200800c609a6003181fc800c607e6003181f6800c607ce003181ee800c607a6003181e5800c6078a003181dd800c60766003181d5800c6074a003181d1800c60aea0031802b800c600820031800d800c6008600318097800c6093200318036800c600e200318233800c6061e003181cd800c600d6003181ce800c60062007981d080e7a00e704950039c0d1c00e703970039c0e6400e7038d0039c0e2c00e704370039c12f400e703910039c115c00e704630039c13a400e704610039c117400e704590039c114400e704470039c10fc00e704390039c10c400e704b70039c126c00e703790039c0f0400e704970039c13cc00e703a90039c0ec400e703b90039c0f0c00e703c90039c0f4400e703db0039c0f9400e703eb0039c0fc400e703f70039c134400e704df0039c0e1c00e704170039c15cc00e704190039c104c00e7040b0039c100400e7) (ReplayFast.packedGroup 1 0xc6097a003181c8800c608ae00318231800c609d200318230800c608ba0031822c800c608a200318223800c6071a))))
def a7 : List (Nat × Nat) := [(0,0x1fc0be05c027c12607e), (15,0xfe04982040fc061), (16,0x3f812607e03081740b204d), (21,0xddc6c304981840be04f), (22,0xb003f817009303f01840a001f), (24,0x16107f038017c0bc05c024c0fc02a), (41,0x3f81b00b8050024c0fc018), (43,0x1fc0be05c024c0fc03f), (48,0x3f817c0bc055024c0fc03a), (53,0x1fc0e005f02f01700b004981f8038018)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f826f800fe0abe003f8003800fe06fa003f8201800fe068a003f819b800fe066a003f818b800fe0462003f811d800fe046e003f811c800fe070a003f81ca800fe0702003f81ab800fe0066003f80d1800fe0086003f8024800fe02f6003f801f801e6069e00798049801e600a6007981c9801e60636007980b8801e60142007980bb801e60506007980a080ff2007f0357001fc15dc007f0495001fc0d1c007f0397001fc0e64007f0547001fc12dc007f0387001fc105c007f038d001fc0e2c007f0437001fc12f4007f0391001fc115c007f0463001fc13a4007f0461001fc1174007f0459001fc1144007f0447001fc10fc007f0439001fc10c4007f049b001fc0de4007f03c1001fc125c007f04f3001fc0ea4007f03b1001fc0ee4007f03c3001fc0f24007f03d1001fc0f6c007f03e5001fc0fac007f03f1001fc0fdc007f04d1001fc1534007f0441001fc1574007f04d7001fc0d04007f0573001fc1064007f0413001fc102c007f0401001fc134c007f03f9001fc0fcc007f03ed001fc0f9c007f03dd001fc0f4c007f03cb001fc0f14007f03bb001fc0ecc007f03ab001fc0e94007f03a3001fc15d4007f04df001fc157c007f0345001fc0cd4007f009f001fc0064007f04fd001fc00fc00f30081003cc022c00f302f7003cc0dfc00f3034b003cc06fc038d007382a3801ce096e007381c3801ce082e007381c6801ce07160073821b801ce097a007381c8801ce08ae00738231801ce09d200738230801ce08ba0073822c801ce08a200738223801ce087e0073821c801ce08620073824d801ce06f2007381e0801ce092e0073824a801ce068e007381cb801ce073200738279801ce0752007381d8801ce0772007381e1801ce0792007381e8801ce07b6007381f2801ce07d6007381f8801ce07ee00738268801ce0a9a00738220801ce0aba0073826b801ce0682007381ff801ce0ae60073820c801ce082600738206801ce081600738201801ce00da00738277801ce0aee00738200801ce09a6007381fc801ce07e6007381f6801ce07ce007381ee801ce07a6007381e5801ce078a007381dd801ce0766007381d5801ce074a007381d1801ce0aea0073826f801ce0abe007381a2801ce066e0073819a801ce03d6007380f2801ce03d2007381a5801ce06ae007381a7801ce01160073800d801ce008a0073827f801ce002a00738005801ce000600738204801ce094a03fc8036c125400db04b70036c151c00db038d0036c148c00db00070036c0df400db03870036c105c00db038b0036c10dc00db04bd0036c0e4400db04570036c118c00db04e90036c118400db045d0036c116400db04510036c111c00db043f0036c10e400db04310036c126c00db03790036c0f0400db04970036c0d1c00db03970036c0e6400db04f30036c0ea400db03b10036c0ee400db03c30036c0f2400db03d10036c0f6c00db03e50036c0fac00db03f10036c0fdc00db04d10036c153400db04410036c157400db03450036c0cdc00db038f0036c084400db02f30036c01ac00db02c70036c0b1400db02b30036c0afc00db04c10036c0a74094d006b825e801ae0936006b8161801ae058204c08018c126c006303790018c0f04006304970018c1254006303470018c0e5c006303990018c13cc006303a90018c0ec4006303b90018c0f0c006303c90018c0f44006303db0018c0f94006303eb0018c0fc4006303f70018c1344006304b70018c0e1c006304170018c0e340063038b0018c10dc006304bd0018c0e44006304570018c118c006304e90018c11840063045d0018c1164006304510018c111c0063043f0018c10e4006304310018c15cc006304190018c104c0063040b0018c100c006303ff0018c1034006305470018c1534006304410018c1574006304d70018c0d04006300310035c03e400d700f50035c0ff400d704a50204400c606420031802b800c60002003181bb800c60aee0031824a800c6068e003181cb800c60732003182a3800c6096e003181c3800c6082e003181c6800c607160031821b800c6097a003181c8800c608ae00318231800c609d200318230800c608ba0031822c800c608a200318223800c6087e0031821c800c608620031824d800c606f2003181e0800c6092e00318279800c60752003181d8800c60772003181e1800c60792003181e8800c607b6003181f2800c607d6003181f8800c607ee00318268800c60a9a00318220800c60aba0031826b800c60682003182b9800c6083200318209800c6081600318200800c609a6003181fc800c607e6003181f6800c607ce003181ee800c607a6003181e5800c6078a003181dd800c60766003181d5800c6074a003181d1800c60aea0031826f800c60abe00318003800c606fa003181a2800c6066e00318016800c6025600318021800c60062006b8118801ae0472006b81c2801ae006603568018c1254006303470018c0e5c006303990018c0e340063038b0018c10dc006304bd0018c0e44006304570018c118c006304e90018c11840063045d0018c1164006304510018c111c0063043f0018c10e4006304310018c12dc0063049b0018c0de4006303c10018c125c006304f30018c0ea4006303b10018c0ee4006303c30018c0f24006303d10018c0f6c006303e50018c0fac006303f10018c0fdc006304d10018c137c006303870018c105c006305730018c1064006304130018c102c006304010018c134c006303f90018c0fcc006303ed0018c0f9c006303dd0018c0f4c006303cb0018c0f14006303bb0018c0ecc006303ab0018c0e94006303a30018c151c0063054d0018c11040063055d0018c135c006303410018c0004006303770018c15d40063055f0018c04ac006305770018c015c0063001b0018c0d3c006300430018c049c006300070018c0df4006303450018c0cdc006304a10018c1274006300310035c0c2400d700610035c00cc00d703570035c01ac00db01e10036c075c00db05350036c0c3c00db02f70036c005c0695) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x38b003cc10dc00f304bd003cc0e4400f30457003cc118c00f304e9003cc118400f3045d003cc116400f30451003cc111c00f3043f003cc10e400f30431003cc126c00f30379003cc0f0400f30497003cc125400f30347003cc0e5c00f30399003cc13cc00f303a9003cc0ec400f303b9003cc0f0c00f303c9003cc0f4400f303db003cc0f9400f303eb003cc0fc400f303f7003cc134400f3054d003cc110400f3055d003cc0d1400f30337003cc0cd400f30081003cc022c00f30089003cc0dfc00f3034b003cc0dec00f30525003cc14bc00f301bf003cc07ec00f3050d0260400fe0002003f81bb800fe00ae003f8018800fe0712003f8039800fe00da003f824a800fe096e003f82a3800fe071a003f8291800fe0aee003f81a3800fe072e003f81cc800fe070e003f820b800fe0716003f821b800fe097a003f81c8800fe08ae003f8231800fe09d2003f8230800fe08ba003f822c800fe08a2003f8223800fe087e003f821c800fe0862003f824d800fe06f2003f81e0800fe092e003f8279800fe0752003f81d8800fe0772003f81e1800fe0792003f81e8800fe07b6003f81f2800fe07d6003f81f8800fe07ee003f8268800fe0a9a003f8220800fe0aba003f826b800fe0682003f82b9800fe0832003f8209800fe0816003f8200800fe09a6003f81fc800fe07e6003f81f6800fe07ce003f81ee800fe07a6003f81e5800fe078a003f81dd800fe0766003f81d5800fe074a003f81d1800fe0aea) (ReplayFast.packedGroup 0 0x3cc001c00f3037d003cc151c00f304b7003cc0e1c00f30417003cc0e3400f3))))
def a8 : List (Nat × Nat) := [(24,0x1fc0be05c024c0fc061), (31,0x3f817c0bd05c02c012607e), (53,0xf1077839019e093), (54,0xfe070824c0fc070), (57,0x3f81c20a104981f807c01f), (60,0x1fc0be04981f80e2031)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x337002ac094400ab024b002ac001c00ab037d002ac128400ab049d002ac0d5c00ab01b500eb400fe06fe003f818c800fe0936003f81bc800fe0782003f825b800fe070e003f820b800fe071a003f81c5800fe086e003f825e800fe0722003f822b800fe08c6003f8274800fe08c2003f822e800fe08b2003f8228800fe088e003f821f800fe0872003f8218800fe0ae6003f820c800fe0826003f8205800fe0802003f8269800fe07f2003f81f9800fe07da003f81f3800fe07ba003f81e9800fe0796003f81e2800fe0776003f81d9800fe0756003f81d2800fe0746003f82a3800fe092e003f824a800fe068e003f81cb800fe0732003f8279800fe0752003f81d8800fe0772003f81e1800fe0792003f81e8800fe07b6003f81f2800fe07d6003f81f8800fe07ee003f8268800fe0a9a003f8220800fe0aba003f81a2800fe066e003f821e800fe0892003f824c800fe00de003f8038800fe0062003f81c2800fe047e003f81c1800fe00b6003f802c800fe0876003f81cd800fe097e003f81ce800fe088a003f81d0800fe00ce039e8018c1264006304970018c0194006300630018c11140063039f0018c12fc006303a10018c10ec0063039d0018c01740735000180038000606fa0001824d8000606f2000181e080006096e000181c380006082e000181c68000607160001821b80006097a000181c88000608ae000182318000609d2000182308000608ba0001822c8000608a20001822380006087e0001821c800060862000182b980006083200018209800060816000182008000609a6000181fc8000607e6000181f68000607ce000181ee8000607a6000181e580006078a000181dd800060766000181d580006074a000181d1800060a8e0001824b80006092a000181a380006072e000181cc8000609e6000181d4800060762000181dc800060786000181e48000607a2000181ed8000607ca000181f58000607e2000181fb8000609a2000182a6800060882000182ae8000609ae000181a080006068a0001819b80006087a00018224800060002003181bb800c60aea0031802b800c60062003f81c4800fe00da003f82bd800fe00f2003f801f80156041a005581038015606f6005581bf8015600e60055803780156060e0055802a8150a00e700070039c0df400e705470039c12dc00e703870039c105c00e7038d0039c0e2c00e704370039c12f400e703910039c115c00e704630039c13a400e704610039c117400e704590039c114400e704470039c10fc00e704390039c10c400e7049b0039c0de400e703c10039c125c00e704950039c0d1c00e703970039c0e6400e704f30039c0ea400e703b10039c0ee400e703c30039c0f2400e703d10039c0f6c00e703e50039c0fac00e703f10039c0fdc00e704d10039c153400e704410039c157400e703450039c0cdc00e7003f0039c083c00e7034b0039c00c400e703890039c01b400e700790039c000400e703770039c015c00e70073003dc135c00f70341003dc0ffc00f70573003dc106400f70413003dc103400f7040b003dc100c00f704ef003dc15dc00f70401003dc134c00f703f9003dc0fcc00f703ed003dc0f9c00f703dd003dc0f4c00f703cb003dc0f1400f703bb003dc0ecc00f703ab003dc0e9400f703a3003dc15d400f704df003dc157c00f7049f003dc127400f70075003dc01dc00f70015003dc006c00f702f5003dc0744069d003f8018800fe0712003f8036800fe00f2003f8000800fe06ee003f802b800fe00e6003f82a3800fe096e003f81c3800fe082e003f81c6800fe0716003f821b800fe097a003f81c8800fe08ae003f8231800fe09d2003f8230800fe08ba003f822c800fe08a2003f8223800fe087e003f821c800fe0862003f824d800fe06f2003f81e0800fe092e003f824a800fe068e003f81cb800fe0732003f8279800fe0752003f81d8800fe0772003f81e1800fe0792003f81e8800fe07b6003f81f2800fe07d6003f81f8800fe07ee003f8268800fe0a9a003f8220800fe0aba003f826b800fe0682003f81ff800fe0ae6003f820c800fe0826003f8206800fe0816003f8201800fe09de003f821e800fe0892003f82bd800fe064e003f82bb800fe0802003f8269800fe07f2003f81f9800fe07da003f81f3800fe07ba003f81e9800fe0796003f81e2800fe0776003f81d9800fe0756003f81d2800fe0746003f82ba800fe09be003f82af800fe068a003f819b800fe066a003f8250800fe093a003f801f801ee04d2007b8199801ee05da007b8178801ee072a007b81c9801ee00f6007d825f801f60aa2007d8222801f6013a007d80a3801f602b6007d80b1801f602d2007d800d801f601ae007d8029801f60166007d8149801f603aa0356803dc151c00f704b7003dc0e1c00f70417003dc0e3400f7038b003dc10dc00f704bd003dc0e4400f70457003dc118c00f704e9003dc118400f7045d003dc116400f70451003dc111c00f7043f003dc10e400f70431003dc126c00f70379003dc0f0400f70497003dc125400f70347003dc0e5c00f70399003dc13cc00f703a9003dc0ec400f703b9003dc0f0c00f703c9003dc0f4400f703db003dc0f9400f703eb003dc0fc400f703f7003dc134400f7054d003dc110400f7055d003dc0d1400f70337003dc00c400f70389003dc0bc400f70393003dc0ccc00f7006d003dc01e400f70001003dc0ddc00f70057003dc01cc00f704d7003dc0d0400f703ff003dc15cc00f70419003dc104c00f7040d003dc102c00f70403003dc13bc00f7043d003dc112400f7057b003dc0c9c00f70577003dc100400f704d3003dc0fe400f703f3003dc0fb400f703e7003dc0f7400f703d3003dc0f2c00f703c5003dc0eec00f703b3003dc0eac00f703a5003dc0e8c00f70575003dc137c00f7055f003dc0cd400f704b9003dc128c00f7049f003dc10ec00f704db003dc04dc00f70527003dc056400f70383003dc058c00f70181003dc05cc00f7009d003dc006c00f70179003dc0c6c00a5) (ReplayFast.packedGroup 4 0x2782308009e08ba0027822c8009e08a2002782238009e087e0027821c8009e08620027824d8009e06f2002781e08009e092e002782798009e0752002781d88009e0772002781e18009e0792002781e88009e07b6002781f28009e07d6002781f88009e07ee002782688009e0a9a002782208009e0aba0027826b8009e0682002782b98009e0832002782098009e0816002782008009e09a6002781fc8009e07e6002781f68009e07ce002781ee8009e07a6002781e58009e078a002781dd8009e0766002781d58009e074a002781d18009e0aea0027826f8009e0abe002781808009e068a0027819a8009e066e002780008009e04a20027818c8009e09760027825c8009e093e0027824e8009e00860027800d8009e0082002781a78009e00a6002780e88009e095e002782538009e00aa002780198009e006a002781c28009e084e0027811f8009e0852002781c18009e083e002780138107200ab0547002ac12dc00ab0387002ac105c00ab038d002ac0e2c00ab0437002ac12f400ab0391002ac115c00ab0463002ac13a400ab0461002ac117400ab0459002ac114400ab0447002ac10fc00ab0439002ac10c400ab049b002ac0de400ab03c1002ac125c00ab0495002ac0d1c00ab0397002ac0e6400ab04f3002ac0ea400ab03b1002ac0ee400ab03c3002ac0f2400ab03d1002ac0f6c00ab03e5002ac0fac00ab03f1002ac0fdc00ab04d1002ac153400ab0441002ac157400ab0345002ac0cd400ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x27824a8009e068e002781cb8009e0732002782a38009e096e002781c38009e082e002781c68009e07160027821b8009e097a002781c88009e08ae002782318009e09d2) (ReplayFast.packedGroup 0 0x9e0aee))))
def a9 : List (Nat × Nat) := [(0,0xfe05f02e012607e), (19,0x23c0fe05c024c0fc01f), (24,0x55629589a84cc09301d80bc056027), (31,0x12e07f02fc15c09303f01b806000e), (42,0x1fc0cd05f824c0fc01c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23814b8008e034e0023814080e4a003b0547000ec12dc003b0387000ec105c003b038d000ec0e2c003b0437000ec12f4003b0391000ec115c003b0463000ec13a4003b0461000ec1174003b0459000ec1144003b0447000ec10fc003b0439000ec10c4003b049b000ec0de4003b03c1000ec125c003b0495000ec0d1c003b0397000ec0e64003b04f3000ec0ea4003b03b1000ec0ee4003b03c3000ec0f24003b03d1000ec0f6c003b03e5000ec0fac003b03f1000ec0fdc003b04d1000ec1534003b0441000ec1574003b0345000ec0cd4003b0337000ec0944003b024b000ec001c003b037d000ec0ffc003b0573000ec1064003b0413000ec1034003b04d7000ec0d04003b04a1000ec1274003b0357000ec0154003b01d7000ec14d4003b0409000ec0bdc003b034b000ec03dc09fd001982a380066096e001981c380066082e001981c68006607160019821b80066097a001981c88006608ae001982318006609d2001982308006608ba0019822c8006608a20019822380066087e0019821c8006608620019824d8006606f2001981e080066092e0019824a80066068e001981cb80066073200198279800660752001981d8800660772001981e1800660792001981e88006607b6001981f28006607d6001981f88006607ee00198268800660a9a00198220800660aba001981a280066066a0019819b80066000200198128800660496001980038006606fa001982b980066083200198209800660816001982008006609a6001981fc8006607e6001981f68006607ce001981ee8006607a6001981e580066078a001981dd800660766001981d580066074a001981d18006607fe001982068006609ae001981a08006609420019824e800660aea001982bb80066004e001980228006600ee0019801f800660032001d81ab8007600aa001d80eb800760a6a001d82048007605ee001d81a58007601ee04fe800cc000400330547000cc12dc00330387000cc105c0033038d000cc0e2c00330437000cc12f400330391000cc115c00330463000cc13a400330461000cc117400330459000cc114400330447000cc10fc00330439000cc10c40033049b000cc0de4003303c1000cc125c00330495000cc0d1c00330397000cc0e64003304f3000cc0ea4003303b1000cc0ee4003303c3000cc0f24003303d1000cc0f6c003303e5000cc0fac003303f1000cc0fdc003304d1000cc153400330441000cc157400330345000cc0cdc00330241000cc0e1400330245000cc0e0c00330027000cc036c00330049000cc15dc00330335000cc094c00330251000cc092c00330319000cc0bfc00330033000cc02ac0033001d000cc156c003300d7000cc007c00330389000cc148c0033006d000cc068c003301a7000cc0e5400330393000cc150400330093000cc0a04003300190011c0a540047031d001e400760002001d82a380076096e001d81c380076082e001d81c6800760716001d821b80076097a001d81c88007608ae001d82318007609d2001d82308007608ba001d822c8007608a2001d822380076087e001d821c800760862001d824d8007606f2001d81e080076092e001d824a80076068e001d81cb800760732001d8279800760752001d81d8800760772001d81e1800760792001d81e88007607b6001d81f28007607d6001d81f88007607ee001d8268800760a9a001d8220800760aba001d81a280076066e001d812080076070a001d819a800760156001d8122800760706001d80138007601b6001d802380076008a001d82bb8007609ae001d81a0800760ae6001d820c800760826001d8205800760802001d82698007607f2001d81f98007607da001d81f38007607ba001d81e9800760796001d81e2800760776001d81d9800760756001d81d2800760746001d82ba8007604a6001d81278007604a2001d8125800760632001d820180076094e001d81fe800760086001d817e800760136001d800e8008e01ae0023800f8008e0046002f80d1800be034e002f81c4800be072a002f81c9800be0a46002f8144800be0a82002f814a800be0032002f818d800ba008705470021c12dc008703870021c105c0087038d0021c0e2c008704370021c12f4008703910021c115c008704630021c13a4008704610021c1174008704590021c1144008704470021c10fc008704390021c10c40087049b0021c0de4008703c10021c125c008704950021c0d1c008703970021c0e64008704f30021c0ea4008703b10021c0ee4008703c30021c0f24008703d10021c0f6c008703e50021c0fac008703f10021c0fdc008704d10021c1534008704410021c1574008703450021c0cdc008703350021c00040087024f0021c0944008700070021c0df40087049f0021c12740087034f0021c0744008702f50021c0104008705210021c06fc0a65004182a380106096e004181c380106082e004181c68010607160041821b80106097a004181c88010608ae004182318010609d2004182308010608ba0041822c8010608a20041822380106087e0041821c8010608620041824d8010606f2004181e080106092e0041824a80106068e004181cb80106073200418279801060752004181d8801060772004181e1801060792004181e88010607b6004181f28010607d6004181f88010607ee00418268801060a9a00418220801060aba0041826b801060682004181a58010601f60014801ac001c006b037d001ac151c006b04b7001ac0e1c006b0417001ac0e34006b038b001ac10dc006b04bd001ac0e44006b0457001ac118c006b04e9001ac1184006b045d001ac1164006b0451001ac111c006b043f001ac10e4006b0431001ac126c006b0379001ac0f04006b0497001ac1254006b0347001ac0e5c006b0399001ac13cc006b03a9001ac0ec4006b03b9001ac0f0c006b03c9001ac0f44006b03db001ac0f94006b03eb001ac0fc4006b03f7001ac1344006b054d001ac1104006b055d001ac135c006b0341001ac0bdc006b01b3001ac14040695) (ReplayFast.packedGroup 3 0x30017c0744069d002382a38008e096e002381c38008e082e002381c68008e07160023821b8008e097a002381c88008e08ae002382318008e09d2002382308008e08ba0023822c8008e08a2002382238008e087e0023821c8008e08620023824d8008e06f2002381e08008e092e0023824a8008e068e002381cb8008e0732002382798008e0752002381d88008e0772002381e18008e0792002381e88008e07b6002381f28008e07d6002381f88008e07ee002382688008e0a9a002382208008e0aba002381a28008e066e002381bb8008e048e002381c18008e066a002381288008e09ae002381a08008e0ac6002381298008e0632002382ad8008e01ae0023800f8008e0712002381488008e00da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3c10017c125c005f04950017c0d1c005f03970017c0e64005f04f30017c0ea4005f03b10017c0ee4005f03c30017c0f24005f03d10017c0f6c005f03e50017c0fac005f03f10017c0fdc005f04d10017c1534005f04410017c1574005f03450017c0cd4005f03370017c0004005f02510017c127c005f049d0017c0d2c005f00410017c0bd4005f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4370017c12f4005f03910017c115c005f04630017c13a4005f04610017c1174005f04590017c1144005f04470017c10fc005f04390017c10c4005f049b0017c0de4005f) (ReplayFast.packedGroup 0 0x5f05470017c12dc005f03870017c105c005f038d0017c0e2c005f))))))
def a10 : List (Nat × Nat) := [(12,0x3f817009303f01b806001f), (14,0x11007f02fc12607e018008003800e), (17,0x2800fe06482fc12607e01e00c004001e), (23,0x2200fe05c024c12007e02480c004000e), (26,0x11007f033412608d03f00c0040008), (32,0x2200fe04982400fc049018008001c008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25d000cc001c0033037d000cc0e3c0033053f000cc01ac003302c7000cc0b14003302b3000cc0afc003304c1000cc0a74094d0011824d8004606f2001181e080046092e0011824a80046068e001181cb80046073200118279800460752001181d8800460772001181e180046096e001181c380046082e001181c68004607160011821b80046097a001181c88004608ae001182318004609d2001182308004608ba0011822c8004608a20011822380046087e0011821c800460862001182b980046083200118209800460816001182008004609a6001181fc8004607e6001181f68004607ce001181ee8004607a6001181e6800460792001181ea800460a8e001181e88004607b6001181f28004607d6001181f88004607ee00118268800460a9a00118220800460aba0011826b800460682001181a280046066e0011819a8004600020011812880046049e0011800c800460022001d8011800760712001d800e8009e06ee002781248009e0ac6002781bf8009e00fe002781a58009e037a002780e38009e0a7a01c48011c0064004700110011c151c004704b70011c0e1c004704170011c0e340047038b0011c10dc004704bd0011c0e44004704570011c118c004704e90011c11840047045d0011c1164004704510011c111c0047043f0011c10e4004704310011c126c004703790011c0f04004704970011c1254004703470011c0e5c004703990011c13cc004703a90011c0ec4004703b90011c0f0c004703c90011c0f44004703db0011c0f94004703eb0011c0fc4004703f70011c13440047054d0011c11040047055d0011c0d14004703370011c0cd4004700010011c093c004702510011c001c0047037d0011c148c0047006d0011c02040047008b0011c02240047037f0011c0d2c0047037b0011c06fc004701c70011c0714004701b30011c06b4094d001d8013800760256001d824d8007606f2001d81e080076092e001d824a80076068e001d81cb800760732001d8279800760752001d81d8800760772001d81e1800760792001d81e88007607b6001d81f28007607d6001d81f88007607ee001d826880076096e001d81c380076082e001d81c6800760716001d821b80076097a001d81c88007608ae001d82318007609d2001d82308007608ba001d822c8007608a2001d822380076087e001d821c800760862001d82b9800760832001d8209800760816001d82018007607fe001d8206800760a8e001d82a6800760882001d82ae8007609ae001d81a080076005a001d807c8007601ea001d81fe80076094a0408800cc000400330547000cc12dc00330387000cc105c0033038d000cc0e2c00330437000cc12f400330391000cc115c00330463000cc13a400330461000cc117400330459000cc114400330447000cc10fc00330439000cc10c40033049b000cc0de4003303c1000cc125c00330495000cc0d1c00330397000cc0e64003304f3000cc0ea4003303b1000cc0ee4003303c3000cc0f24003303d1000cc0f6c003303e5000cc0fac003303f1000cc0fdc003304d1000cc153400330441000cc1574003304d7000cc0d0400330345000cc0cdc0033043d000cc1124003300ef000cc159c0033057b000cc0dfc0033006d000cc092400330389000cc0ddc00330027000cc04ac0059001182a380046096e001181c380046082e001181c68004607160011821b80046097a001181c88004608ae001182318004609d2001182308004608ba0011822c8004608a20011822380046087e0011821c8004608620011824d8004606f2001181e080046092e0011824a80046068e001181cb80046073200118279800460752001181d8800460772001181e1800460792001181e88004607b6001181f28004607d6001181f88004607ee00118268800460a9a00118220800460aba001181a280046066a0011819b8004600020011812880046000e001181be800460ae60011820c80046082600118205800460802001182698004607f2001181f98004607da001181f38004607ba001181e9800460796001181e2800460776001181d9800460756001181d28004607460011826b8004606820011800c8004606ee001181248004606fe0011800780046003a001180088008e06ae0023802a8008e0a6a002382538008e0696002380278008e00a2002381a78008e00a60023814180e22002303770008c151c002304b70008c0e1c002304170008c0e340023038b0008c10dc002304bd0008c0e44002304570008c118c002304e90008c11840023045d0008c1164002304510008c111c0023043f0008c10e4002304310008c126c002303790008c0f04002304970008c1254002303470008c0e5c002303990008c13cc002303a90008c0ec4002303b90008c0f0c002303c90008c0f44002303db0008c0f94002303eb0008c0fc4002303f70008c13440023054d0008c11040023055d0008c0d14002303370008c0cd4002304a10008c127c0023004d0008c012c002303890008c0d2c002301bd02844003e0932000f824b8003e001e001180088008e073e002381cd8008e0742039c800ec0004003b0547000ec12dc003b0387000ec105c003b038d000ec0e2c003b0437000ec12f4003b0391000ec115c003b0463000ec13a4003b0461000ec1174003b0459000ec1144003b0447000ec10fc003b0439000ec10c4003b049b000ec0de4003b03c1000ec125c003b0495000ec0d1c003b0397000ec0e64003b04f3000ec0ea4003b03b1000ec0ee4003b03c3000ec0f24003b03d1000ec0f6c003b03e5000ec0fac003b03f1000ec0fdc003b04d1000ec1534003b0441000ec1574003b0345000ec0cdc003b0019000ec0ddc003b0243000ec0e14003b0335000ec0944003b04d7000ec0d04003b0563000ec0924003b024f000ec001c003b037d000ec15cc003b0419000ec104c003b040b000ec100c003b003f000ec01d4003b00dd000ec0074004700ab0011c008c005f04a70017c0ff4005f002f001ec0bec007b01bd001ec06cc038d) (ReplayFast.packedGroup 3 0xd826b800360682000d80158003607fe000d82b9800360832000d820980036081a000d8205800360806000d800c8003609de000d8091800360042000c800cc151c003304b7000cc0e1c00330417000cc0e340033038b000cc10dc003304bd000cc0e4400330457000cc118c003304e9000cc11840033045d000cc116400330451000cc111c0033043f000cc10e400330431000cc126c00330379000cc0f0400330497000cc125400330347000cc0e5c00330399000cc13cc003303a9000cc0ec4003303b9000cc0f0c003303c9000cc0f44003303db000cc0f94003303eb000cc0fc4003303f7000cc13440033054d000cc11040033055d000cc0d1400330337000cc0cd400330011000cc09840033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd821f800360872000d821880036096e000d824d8003606f2000d81e080036092e000d824a80036068e000d81cb800360732000d8279800360752000d81d8800360772000d81e1800360792000d81e88003607b6000d81f28003607d6000d81f88003607ee000d82688003609be000d82a380036070e000d820b800360a9a000d8220800360aba) (ReplayFast.packedGroup 1 0x360712000d800f80036071a000d81c580036086e000d825e800360722000d822b8003608c6000d82748003608c2000d822e8003608b2000d822880036088e))))
def a11 : List (Nat × Nat) := [(6,0x5801fc0e004981f809a020), (7,0xaac52b049813c05e00f), (8,0x7f02e012607e), (12,0x7f024c0fc070)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c30011c14dc004704af014b40086003a002182bb80086092a002181a380086072e002181cc800860a8e0021825b80086070e0021820b80086071a002181c580086086e0021825e8008607220021822b8008608c6002182748008608c20021822e8008608b20021822880086088e0021821f80086087200218218800860936002181bc8008607820021824b8008609e6002181d4800860762002181dc800860786002181e48008607a2002181ed8008607ca002181f58008607e2002181fb8008609a2002182a6800860882002182ae8008609ae002181a0800860ae60021820c80086082600218205800860802002182698008607f2002181f98008607da002181f38008607ba002181e9800860796002181e2800860776002181d9800860756002181d2800860746002182ba80086068a0021819b80086066a0021800880086049a0021800c8008600f2002181ff80086081a002182018008609de0021812f8008604aa0021825080086093a0021827f8008605ee002180058008603ae0356800fc0c74003f0495000fc12dc003f0547000fc0e34003f000d000fc148c003f038b000fc10dc003f04bd000fc0e44003f0457000fc118c003f04e9000fc1184003f045d000fc1164003f0451000fc111c003f043f000fc10e4003f0431000fc126c003f0379000fc0f04003f0497000fc0d1c003f0397000fc0e64003f04f3000fc0ea4003f03b1000fc0ee4003f03c3000fc0f24003f03d1000fc0f6c003f03e5000fc0fac003f03f1000fc0fdc003f04d1000fc137c003f0387000fc105c003f054d000fc1104003f055d000fc135c003f0341000fc0074003f055f000fc15dc003f0573000fc1064003f0413000fc102c003f0401000fc134c003f03f9000fc0fcc003f03ed000fc0f9c003f03dd000fc0f4c003f03cb000fc0f14003f03bb000fc0ecc003f03ab000fc0e94003f03a3000fc15d4003f0345000fc0cd4003f0337000fc0044003f025f000fc0934003f025d000fc001c003f037d000fc0f7c003f04bb000fc14d4003f0533000fc0a2c003f034f000fc006c003f00c3000fc02fc003f0039000fc0dfc003f051d000fc0e0c003f01f3026040036003a000d82bb800360a8e000d825b80036070e000d820b80036071a000d81c580036086e000d825e800360722000d822b8003608c6000d82748003608c2000d822e8003608b2000d822880036088e000d821f800360872000d8218800360936000d81bc800360782000d824b80036092a000d81a380036072e000d81cc8003609e6000d81d4800360762000d81dc800360786000d81e48003607a2000d81ed8003607ca000d81f58003607e2000d81fb8003609a2000d82a6800360882000d82ae8003609ae000d81a08003607fe000d82b9800360832000d820980036081a000d8205800360806000d800c8003609de000d800880036068a000d819b8003609be000d81c4800360056000d800f80036001a0021820480086094a002181fe800860042002380b78008e0246002380848008e020e002381a78008e045203928010c126c004303790010c0f04004304970010c1254004303470010c0e5c004303990010c13cc004303a90010c0ec4004303b90010c0f0c004303c90010c0f44004303db0010c0f94004303eb0010c0fc4004303f70010c1344004304b70010c0e1c004304170010c0e340043038b0010c10dc004304bd0010c0e44004304570010c118c004304e90010c11840043045d0010c1164004304510010c111c0043043f0010c10e4004304310010c15cc004304190010c104c0043040b0010c100c004303ff0010c10340043000d0010c1024004304a50010c0ff4004303890010c007c004304df0010c151c0043054d0010c11040043055d0010c135c004303410010c00ac0043001d0010c15dc004304010010c134c004303f90010c0fcc004303ed0010c0f9c004303dd0010c0f4c004303cb0010c0f14004303bb0010c0ecc004303ab0010c0e94004303a30010c15d4004303450010c0cdc004303350010c00440043024d0010c0064004300790010c13bc0043043d0010c11240043057b0010c0c9c004302610010c0974004301590010c056c004301390010c11d4004304710010c10ec0043050b0010c04d40aa9000d81c480036003e000d81c6800360716000d821b80036097a000d81c88003608ae000d82318003609d2000d82308003608ba000d822c8003608a2000d822380036087e000d821c800360862000d825b800360936000d81bc800360782000d824b80036092a000d81a380036072e000d81cc8003609e6000d81d4800360762000d81dc800360786000d81e48003607a2000d81ed8003607ca000d81f58003607e2000d81fb8003609a2000d826f800360a8e000d81c380036082e000d82a6800360882000d82ae8003609ae000d81a0800360056000d800e800360aee000d82b9800360832000d8209800360816000d82008003609a6000d81fc8003607e6000d81f68003607ce000d81ee8003607a6000d81e580036078a000d81dd800360766000d81d580036074a000d81d1800360aea000d81a280036066e000d819a800360022000d8126800360032000d803c8003607fe000d8206800360806000d827780036087a000d8224800360af6000d819380036001a0021809a8008602de002180ac8008602b6002180a48008608fa002182228008601e60021825f80086091a043a800ec0044003b0547000ec12dc003b0387000ec105c003b038d000ec0e2c003b0437000ec12f4003b0391000ec115c003b0463000ec13a4003b0461000ec1174003b0459000ec1144003b0447000ec10fc003b0439000ec10c4003b049b000ec0de4003b03c1000ec125c003b0495000ec0d1c003b0397000ec0e64003b04f3000ec0ea4003b03b1000ec0ee4003b03c3000ec0f24003b03d1000ec0f6c003b03e5000ec0fac003b03f1000ec0fdc003b04d1000ec1534003b0441000ec1574003b0345000ec0cdc003b0335000ec00dc06ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x27824b8009e068e002781cb8009e0732002782798009e0752002781d88009e0772002781e18009e0792002781e88009e07b6002781f28009e07d6002781f88009e07ee002782688009e09be002781c38009e082e002782a68009e0882002782ae8009e09ae002781a08009e003a002782af8009e0aee002782b98009e0832002782098009e0816002782008009e09a6002781fc8009e07e6002781f68009e07ce002781ee8009e07a6002781e58009e078a002781dd8009e0766002781d58009e074a002781d18009e0aea002781a28009e066e0027819a8009e0022002781308009e04be002780df8009e0a6e002781bf8009e052e002780618009e05060027800d80d3a004703210011c071c0047) (ReplayFast.packedGroup 2 0x9e092a0027825b8009e0a8e002781c68009e001a002782918009e0642002781c58009e086e0027825e8009e07220027822b8009e08c6002782748009e08c20027822e8009e08b2002782288009e088e0027821f8009e0872002782188009e0936002781bc8009e0782))))
def a12 : List (Nat × Nat) := [(6,0x7f038012607e), (14,0x7f024c0fc01e), (15,0x11e07f03b81ba0cc049824411c07e), (16,0x2200fe04981f809a011), (17,0x2000e1068033c1920b00500244118010), (19,0x4781fc0c9049824411e07e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3910016c115c005b04630016c13a4005b04610016c1174005b04590016c1144005b04470016c10fc005b04390016c10c4005b05730016c1064005b04130016c102c005b04030016c1294005b03fd0016c137c005b04010016c134c005b03f90016c0fcc005b03ed0016c0f9c005b03dd0016c0f4c005b03cb0016c0f14005b03bb0016c0ecc005b03ab0016c0e94005b03a30016c151c005b054d0016c1104005b055d0016c135c005b03410016c0074005b05750016c157c005b00050016c15dc005b001f0016c006c005b00450016c0034005b05230016c0d14005b03370016c0cd4005b00110016c0934005b00190016c01e4005b025f0016c0974005b00410016c00d4005b02fb0016c06fc038d002782a38009e096e002781c38009e082e002781c68009e07160027821b8009e097a002781c88009e08ae002782318009e09d2002782308009e08ba0027822c8009e08a2002782238009e087e0027821c8009e08620027824d8009e06f2002781e08009e092e0027824a8009e068e002781cb8009e0732002782798009e0752002781d88009e0772002781e18009e0792002781e88009e07b6002781f28009e07d6002781f88009e07ee002782688009e0a9a002782208009e0aba002781a28009e066a0027819b8009e00220027812a8009e049a002780038009e06fa002781c28009e03f20060800fc0074003f0547000fc12dc003f0387000fc105c003f038d000fc0e2c003f0437000fc12f4003f0391000fc115c003f0463000fc13a4003f0461000fc1174003f0459000fc1144003f0447000fc10fc003f0439000fc10c4003f049b000fc0de4003f03c1000fc125c003f0495000fc0d1c003f0397000fc0e64003f04f3000fc0ea4003f03b1000fc0ee4003f03c3000fc0f24003f03d1000fc0f6c003f03e5000fc0fac003f03f1000fc0fdc003f04d1000fc1534003f0441000fc1574003f0345000fc0cd4003f0337000fc0044003f0255000fc0934003f0007000fc0df4003f00c3000fc02e4003f037f000fc0e14003f01f9003040016000a001f80068007e0a8e001f825b8007e070e001f820b8007e071a001f81c58007e086e001f825e8007e0722001f822b8007e08c6001f82748007e08c2001f822e8007e08b2001f82288007e088e001f821f8007e0872001f82188007e0936001f81bc8007e0782001f824b8007e092a001f81a38007e072e001f81cc8007e09e6001f81d48007e0762001f81dc8007e0786001f81e48007e07a2001f81ed8007e07ca001f81f58007e07e2001f81fb8007e09a2001f82a68007e0882001f82ae8007e068a001f819b8007e066a001f80088007e049a001f800c8007e00f2001f826b8007e0682001f81ff8007e0ae6001f820c8007e0826001f82068007e0816001f82018007e09de001f821e8007e0892001f82bd8007e064e001f81a78007e0126001f81138007e0726001f81bd8007e034e001f80a180562000b001d0002c15dc000b04950002c0d1c000b03970002c0e64000b05470002c12dc000b03870002c105c000b038d0002c0e2c000b04370002c12f4000b03910002c115c000b04630002c13a4000b04610002c1174000b04590002c1144000b04470002c10fc000b04390002c10c4000b049b0002c0de4000b03c10002c125c000b04f30002c0ea4000b03b10002c0ee4000b03c30002c0f24000b03d10002c0f6c000b03e50002c0fac000b03f10002c0fdc000b04d10002c1534000b04410002c1574000b04d70002c0d04000b05730002c1064000b04130002c102c000b04010002c134c000b03f90002c0fcc000b03ed0002c0f9c000b03dd0002c0f4c000b03cb0002c0f14000b03bb0002c0ecc000b03ab0002c0e94000b03a30002c15d4000b03450002c0cdc000b03350002c0044000b024d0002c0064000b00790002c0ffc000b040d0002c100c000b04ef0002c0584000b001f0002c1294000b03fd0002c009c000b02fb0002c0054000b00030002c0014005b034f0016c089c06f50027800f8009e02c60027824a8009e096e002782a38009e071a002780068009e0a46002781908009e07160027821b8009e097a002781c88009e08ae002782318009e09d2002782308009e08ba0027822c8009e08a2002782238009e087e0027821c8009e08620027824d8009e06f2002781e08009e092e002781a38009e072e002781cc8009e09e6002781d48009e0762002781dc8009e0786002781e48009e07a2002781ed8009e07ca002781f58009e07e2002781fb8009e09a20027826f8009e070e0027820b8009e0a9a002782208009e0aba0027826b8009e06820027800e8009e0abe002782bb8009e0ae60027820c8009e0826002782058009e0802002782698009e07f2002781f98009e07da002781f38009e07ba002781e98009e0796002781e28009e0776002781d98009e0756002781d28009e0746002782ba8009e068a0027819b8009e066a002780088009e04c20027812f8009e04ba002780038009e06fa002781a58009e0366002780e38009e0386002780df8009e0a6e002781bf8009e052e002780618009e03920027800d80d3a003f0163000fc0584003f0495000fc12dc003f0547000fc0e34003f000d000fc148c003f0321000fc0e1c003f0417000fc0e2c003f0437000fc12f4003f0391000fc115c003f0463000fc13a4003f0461000fc1174003f0459000fc1144003f0447000fc10fc003f0439000fc10c4003f049b000fc0de4003f03c1000fc125c003f0347000fc0e5c003f0399000fc13cc003f03a9000fc0ec4003f03b9000fc0f0c003f03c9000fc0f44003f03db000fc0f94003f03eb000fc0fc4003f03f7000fc1344003f054d000fc1104003f055d000fc0d14003f0337000fc0cd4003f0011000fc0984003f025f000fc0974003f03ff000fc15cc003f0419000fc104c003f040d000fc135c003f0341000fc129c003f0409000fc0084003f034b000fc008c003f0027000fc0714003f051f000fc12bc003f027d000fc007c0529) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d8231800b609d2002d8230800b608ba002d822c800b608a2002d8223800b6087e002d821c800b60862002d82b9800b60832002d8209800b60816002d8201800b6094a002d81fe800b6000a002d82a3800b6001a002d8291800b60a9a002d8220800b60aba002d81a2800b6066a002d819b800b60022002d812f800b604ba002d8016800be05ea002f8001800be0696002f80df80712005b049b0016c0de4005b03c10016c125c005b04950016c0d1c005b03970016c0e64005b04f30016c0ea4005b03b10016c0ee4005b03c30016c0f24005b03d10016c0f6c005b03e50016c0fac005b03f10016c0fdc005b04d10016c12dc005b03870016c105c005b038d0016c0e2c005b04370016c12f4005b) (ReplayFast.packedGroup 2 0x2d824d800b606f2002d81e0800b6092e002d824a800b6068e002d81cb800b60732002d8279800b60752002d81d8800b60772002d81e1800b60792002d81e8800b607b6002d81f2800b607d6002d81f8800b607ee002d8268800b6096e002d81c3800b6082e002d81c6800b60716002d821b800b6097a002d81c8800b608ae))))
def a13 : List (Nat × Nat) := [(2,0x7f024c0fc018), (15,0x7f024c0fc03f), (19,0xfe057824c0fc03a), (22,0xfe06682bc12607e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b7001ac125c006b0495001ac12ec006b04b9001ac144c006b0397001ac0e64006b04f3001ac0ea4006b03b1001ac0ef4006b03c5001ac0f2c006b03d3001ac0f74006b03e7001ac0fb4006b03f3001ac0fe4006b04d3001ac1004006b040b001ac104c006b0419001ac15cc006b0431001ac10e4006b043f001ac111c006b0455001ac114c006b044b001ac110c006b0505001ac10cc006b0035001fc13e4007f043b001fc00e4007f003d001fc00ec007f019b001fc067c007f0375001fc113c007f02af001fc14fc007f006b0163400f60922003d80ab800f60672003d81a08135a00770331001dc12ec007704b9001dc062c0077018f001dc122400770427001dc10b400770423001dc1074007704f1001dc047c00770341026b400e609460039824f800e60656003980ba800e60a4e0360801ac0cc4006b0021001ac12f4006b0371001ac115c006b04e3001ac114c006b036d001ac0dac006b0437001ac12dc006b0367001ac105c006b049b001ac0d64006b03c1001ac0edc006b0497001ac1254006b04bb001ac12e4006b0513001ac0e5c006b0399001ac13cc006b03a9001ac0ec4006b03bd001ac0f14006b03cb001ac0f4c006b03dd001ac0f9c006b03ed001ac0fcc006b03f9001ac134c006b0401001ac102c006b0413001ac1064006b0573001ac10c4006b0439001ac10fc006b044d001ac112c006b0443001ac1414006b0433001ac12fc006b0559001ac1114006b0345001ac135c006b0337001ac0d04006b0267001ac0944006b0259001ac098c006b0539001ac00bc006b0033001ac0634006b011f001ac0474006b041d001ac109c006b042d0211400ce00420033825e800ce06e20033822b800ce09c6003381b6800ce06d60033821b800ce096e003381b3800ce082e0033824d800ce06b2003381e0800ce076e0033824b800ce092a0033825d800ce097200338289800ce072e003381cc800ce09e6003381d4800ce0762003381de800ce078a003381e5800ce07a6003381ee800ce07ce003381f6800ce07e6003381fc800ce09a600338200800ce081600338209800ce0832003382b9800ce08620033821c800ce087e00338223800ce08aa003380cf800ce033a00338227800ce06e60033829f800ce00d60033814d814aa005f04a30017c1284005f032d0017c060c005f022d01b1400b6096e002d824a800b60a7e002d814e814aa004f05050013c10cc004f042b0013c1084004f0425028140086097a002181b88008608ae002182718008608a6002182258008606da002181b580086086e0021825b8008606ce0021820b800860936002181ac800860782002181db80086092e0021824a8008609760021825c800860a26002181cb80086073200218279800860752002181d880086077a002181e2800860796002181e98008607ba002181f38008607da002181f98008607f200218269800860802002182058008608260021820c800860ae60021821880086087200218221800860a0a00218219800860856002181a18008606ca0021826b8008609ee0021827d8008606720021819d80086083a0021821d8008601c2002182128008604da0021820d8008607fa0021820a80086081e0406800fc12f4003f049b000fc1494003f04b7000fc1254003f053f000fc14ac003f030d000fc0804003f0529000fc13140981001d80cf80076011200d6800cc09240ac9000d825b800360936000d81d78003606a6000d81aa80036076a000d81e080036082e000d81dd800360832000d81e2800360826000d81e5800360816000d81e9800360802000d81ee8003609a6000d81f38003607f2000d81f980fb2000f00330003c02ac00750005825e80016096e0005824d80016092e0005824a8001608c6000581c3800160722000581c580016068e000581bc80016071a000582a38001609d20005820b8001608ae0005821b80016072e000581e08001608c2000581cc8001608ba000582798001608b2000581d48001608a2000581d880016088e000581dc80016087e000581e1800160872000581e4800160862000581e88001607b6000581f28001607d6000581f88001607ee000582688001607fe0005826f800160a9a00058220800160aba000581a28001609ae0005819a80016066e000581a0800160ae60005820c8001608260005820580016081a000582008001609a6000581fc8001607e6000581f68001607ce000581ee8001607a6000581e580016078a000581dd800160766000581d580016074a000581d180016000e000581be8001600220005812e8001604be0005813080016003a000582ba800160aee00058006800160abe00058190800160a460005800280066003e0019800d80066008a001980248006600320021801380086005a0021825380086081200218010800be0696002f829a800be0046002f80df800be06ae002f817b800be038a002f8019800be0156002f8257800be0076002f818e80a5200330495000cc0d1c00330397000cc0e640033038d000cc0e2c00330437000cc12f400330391000cc115c00330463000cc13a400330461000cc117400330459000cc114400330447000cc10fc00330439000cc10c4003304b7000cc126c00330379000cc0f0400330497000cc13cc003303a9000cc0ec4003303b9000cc0f0c003303c9000cc0f44003303db000cc0f94003303eb000cc0fc4003303f7000cc1344003304df000cc0e1c00330417000cc15cc00330419000cc104c0033040b000cc1004003304d3000cc0fe4003303f3000cc0fb4003303e7000cc0f74003303d3000cc0f2c003303c5000cc0eec003303b3000cc0eac003303a5000cc0e8c00330547000cc153400330441000cc1574003304d7000cc0d040033001d000cc15d40033055f000cc001400330577000cc007c0033001b000cc01dc00330345000cc0cdc00330335000cc00440033024d000cc0064005f00790017c10f4005f04490017c15ec005f02550017c0dfc005f006f0017c01c4005f03090017c00c400c1) (ReplayFast.packedGroup 4 0x4f3001fc0ea4007f03b1001fc0ef4007f03c5001fc0f2c007f03d3001fc0f74007f03e7001fc0fb4007f03f3001fc0fe4007f04d3001fc1004007f040b001fc104c007f0419001fc15cc007f0431001fc10e4007f04bd001fc13e4007f0021001fc0dc4007f0457001fc10fc007f0447001fc1144007f0459001fc1174007f04e7001fc138c007f0455001fc128c007f049f001fc113c007f053f001fc01ac007f02c7001fc14ac007f005f001fc0acc007f02b1001fc0abc007f04db001fc0d74007f04a7001fc117c007f0527001fc0a9c007f00b1001fc0d84007f035b001fc0264007f0083006b400ce00420033825e800ce06e20033822b800ce09c6003381b6800ce06d60033821b800ce096e003381b3800ce082e0033824d800ce06b2003381e0800ce076e0033824b800ce092a0033825d800ce097200338289800ce072e003381cc800ce09e6003381d4800ce0762003381de800ce078a003381e5800ce07a6003381ee800ce07ce003381f6800ce07e6003381fc800ce09a600338200800ce081600338209800ce0832003382b9800ce08620033821c800ce087e00338223800ce08aa003380cd800ce033e00338019800fe06ea003f8227800fe09f2003f8157800fe0a7e003f803580b1a006b0263001ac097c006b0251001ac099c006b0021001ac12f4006b0371001ac115c006b04e3001ac0db4006b036b001ac10dc006b04b7001ac0d9c006b0417001ac126c006b0359001ac0f04006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x36b001fc10dc007f04b7001fc0d9c007f0417001fc126c007f0359001fc0f04007f03b7001fc125c007f0495001fc12ec007f04b9001fc144c007f0397001fc0e64007f) (ReplayFast.packedGroup 0 0x1fc0db4007f))))
def a14 : List (Nat × Nat) := [(2,0x3f812607e), (3,0x11c04e017008203b010007c03a00c), (6,0x6c42c8827012601c), (12,0x33c1820af050027c12601e), (14,0x14003f81c408203e01e00e0052020), (15,0x100078839019e0be05802bc12608e), (16,0x67027812601e), (19,0x1b1c1c8093), (22,0x10007883b81ce0e40678324160093), (23,0x5f02f013c09303f81ec0d601e), (25,0x8002c013c09304081fc08201e), (26,0x17e060828413c09303f810407c01e), (28,0x5f02e013c09303f81dc0ce01e), (29,0x1bc0d8a17e067824c10007f03b01b80ce03e), (30,0x1fc0de067), (31,0xa004001fc0e606082f81700b004f024c10007002080f804001e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28f02964015e096e0057824a8015e089e0057829f8015e056202c6802ac0ce400ab033b002ac09ac00ab00e301fe4014e068a0053827a8014e0ab20053819e8014e067e00538139813e2006b0303001ac0084006b04bd001ac0dc4006b0457001ac0db4006b036b001ac10dc006b04b7001ac0d9c006b0417001ac126c006b0359001ac0f04006b03b7001ac125c006b0495001ac12ec006b04b9001ac144c006b0397001ac0e64006b04f3001ac0ea4006b03b1001ac0ef4006b03c5001ac0f2c006b03d3001ac0f74006b03e7001ac0fb4006b03f3001ac0fe4006b04d3001ac1004006b040b001ac104c006b0419001ac15cc006b0431001ac10e4006b043f001ac111c006b0451001ac1164006b045d001ac139c006b04e5001ac138c006b0455001ac114c006b044d001ac112c006b0443001ac128c006b049d001ac099c006b0251001ac0964006b025f001ac098c006b00350029c064400a701930029c065400a701970029c066400a700330029c00fc00a704bf0029c156400a704450029c135c00a7002f0029c0d0400a705390029c014400a7044f0029c14fc00a7006b0029c0b1c00a7052b0029c00b400a703250029c0a6c00a704a70029c116c00a702bb0029c117c00a704dd0029c13b400a7021901af401460936005181ac801460782005181db80146092e0051824a8014609760051825c801460a26005181cb80146073200518279801460752005181d880146077a005181e2801460796005181e980146096e005181b380146082e005181b680146004e0051820d80146082a0051820780146080a0051826a8014607f6005181fa8014607de005181f48014607c60051801080146097a0051802780146011200518045801460102005181ad801460692005181ec80146037e005182928014603e202008027c0084009f049b0027c0d64009f03c10027c0edc009f04970027c1254009f04bb0027c12e4009f05130027c0e5c009f03990027c13cc009f03a90027c0ec4009f03bd0027c0f14009f03cb0027c0f4c009f03dd0027c0f9c009f03ed0027c0fcc009f03f90027c134c009f04010027c12dc009f03670027c105c009f036d0027c009c009f041b0027c1054009f04110027c103c009f04070027c012c009f03270027c1564009f04d70027c0d04009f04bd0027c0dc4009f04570027c138c009f04530027c0dac009f04370027c102c009f04130027c1064009f05730027c10c4009f04390027c10fc009f044d0027c12fc009f04450027c1014009f04d50027c0fec009f03f50027c0fbc009f03e90027c0f84009f03d70027c0f3c009f03c70027c0efc009f03b30027c0eac009f03a50027c0e8c009f03e30027c0564009f015b0027c0524009f04930027c1024009f04a50027c0ff4009f04790027c0514009f035b0027c0134009f030d0027c1494009f050d0027c0be4009f01bf0027c00540691004d81ec80136001e0070801fc00cc007f0331001fc0edc007f049b001fc0d64007f03c1001fc12dc007f0367001fc105c007f036d001fc009c007f041b001fc1054007f040f001fc1014007f04d5001fc0fec007f03f5001fc0fbc007f03e9001fc0f84007f03d7001fc0f3c007f03c7001fc0efc007f03b3001fc0eac007f03a5001fc0e8c007f0497001fc1254007f04bb001fc12e4007f0513001fc0e5c007f0399001fc13cc007f03a9001fc0ec4007f03bd001fc0f14007f03cb001fc0f4c007f03e3001fc0f74007f03e7001fc0fb4007f03f3001fc0fe4007f04d3001fc101c007f0401001fc1044007f0021001fc12f4007f0371001fc115c007f04e3001fc114c007f044b001fc0dac007f0437001fc102c007f0413001fc1064007f0573001fc10c4007f0439001fc110c007f04f9001fc10ec007f003d001fc00fc009b03270026c0124009b05250026c0f64009b00810026c012c009b01590026c123c009b048d0026c0114009b03390026c0d0409ad004b82778012e0682004b826b8012e0672004b819d8012e08de004b813580ff2009303270024c126c009303590024c0f04009303b70024c125c009304950024c12ec009304b90024c144c009303970024c0e64009304f30024c0ea4009303b10024c0ef4009303c50024c0f2c009303d30024c0f74009303e70024c0fb4009303f30024c0fe4009304d30024c12dc009303670024c105c0093036d0024c009c0093041b0024c10540093040f0024c101c009304010024c1044009300410024c011c0093015f0024c0564009304ef0024c11fc009303410024c1024009304d70024c1294009303390024c11bc07f9004781938011e076e0047824d8011e06b2004781e08011e096e004781b38011e082e004781b68011e004e0047820d8011e082a004782078011e080a0047826a8011e07f6004781fa8011e07de004781f48011e07c2004781eb8011e079e004781e38011e077e004781d98011e0756004781d28011e07460047824b8011e092a0047825d8011e0972004782898011e072e004781cc8011e09e6004781d48011e0762004781de8011e078a004781e58011e07a6004781f18011e07ba004781f38011e07da004781f98011e07f2004782698011e080e004782008011e08220047809c8011e091e004782468011e07fa0047819c8011e094a0047826b8011e0812004781a08011e09de004780ad8011e02a2004782418011e06ba004780228011e03f600428022c0f64008b000f00374010e0042004381868010e0406004382978010e05f20043800b80d220083049b0020c0d64008303c10020c0edc008304970020c1254008304bb0020c12e4008305130020c0e5c008303990020c13cc008303a90020c0ec4008303bd0020c0f14008303cb0020c0f4c008304b70020c0d9c008304170020c0db4008300270020c106c008304150020c103c008304050020c1354008303fb0020c0fd4008303ef0020c0fa4008303e30020c00840083008b0020c0214008300810020c0d240083035d0020c0f64008301bf0020c07ec0405) (ReplayFast.packedGroup 4 0xbb0303002ec12f400bb036d002ec0dac00bb0437002ec12dc00bb0367002ec105c00bb049b002ec0d6400bb03c1002ec0edc00bb0497002ec125400bb04bb002ec12e400bb0513002ec0e5c00bb0399002ec13cc00bb03a9002ec0ec400bb03bd002ec0f1400bb03cb002ec0f4c00bb03dd002ec0f9c00bb03ed002ec0fcc00bb03f9002ec134c00bb0401002ec102c00bb0413002ec106400bb0573002ec10c400bb0439002ec008400bb0053002ec0cdc00bb0027002ec106c00bb0415002ec103c00bb0405002ec135400bb03fb002ec0fd400bb03ef002ec0fa400bb03e1002ec0f5c00bb03cf002ec0f1c00bb03bf002ec0ed400bb0369002ec048c00bb0507002ec045400bb0109002ec0ebc00bb01e101a64016e0042005b81978016e0a5a005b815a8016e05b2005b81478016e05c2005b81b48016e063a0506802cc12f400b3036d002cc0dac00b30437002cc12dc00b30367002cc105c00b3049b002cc0d6400b303c1002cc0edc00b30497002cc125400b304bb002cc12e400b30513002cc0e5c00b30399002cc13cc00b303a9002cc0ec400b303bd002cc0f1400b303cb002cc0f4c00b303dd002cc0f9c00b303ed002cc0fcc00b303f9002cc134c00b30401002cc102c00b30413002cc106400b30573002cc10c400b30439002cc008400b30053002cc0cdc00b30251002cc099c00b30505002cc10d400b301ab002cc068c00b3042f002cc0dd400b3))
def a15 : List (Nat × Nat) := [(26,0x60828413c09303f810407c01e), (31,0x1700a004b8220100073030417c0b8058027812607f02080f804001e), (32,0x1dc0eb05f02c013c093038810406201e), (33,0x2200ee06082f81600af0550278126050018008003c00c), (34,0x1558a5622e09702b812606e02780f8060026), (35,0x5c025c11007703ac1820be058027812608003881b80d206701f00c004001e), (36,0x2e012e08803b81d60c105f02c013c09304001c40dc06702080f804001e), (37,0x24c124033c0e2051), (38,0x1558a5622e09702b812606e02780f806002a), (39,0x5c025c110073830417c09e04982000e206e01f00c004001e), (40,0xb804b82200e706082f816009e04982000e206e02080f804001e), (41,0x38c87001e40cf), (42,0x124071c19e067), (43,0x4e010007703ac1c80cf06682c0126070), (44,0xff075828413c09304081c408201e), (45,0x5802000ff07e83ac19a0be05e027812608002f014004001e), (46,0x5801c00a104f024c10007d02f014009201e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41002dc053400b704ff002dc061c0309005981b68016606d60059821b80166096e005981b380166082e0059824d8016606b2005981e080166076e0059824b80166092a0059825d8016609720059828980166072e005981cc8016609e6005981d4801660762005981de80166078a005981e58016607a6005981ee8016607ce005981f68016607e6005981fc8016609a60059820080166081600598209801660832005982b98016608620059821c80166097a0059827c8016600420059802980166066e0059812880166006a0059812f8016600020059829d8016604c6005981b88016608ae0059827180166087e005982238016608aa0059802c8016e0356005b80d48016e089e005b81b98016e0a7e005e802cc0db400b30505002cc10cc00b304b7002cc0d9c00b30417002cc126c00b30359002cc0f0400b303b7002cc125c00b30495002cc12ec00b304b9002cc144c00b30397002cc0e6400b304f3002cc0ea400b303b1002cc0ef400b303c5002cc0f2c00b303d3002cc0f7400b303e7002cc0fb400b303f3002cc0fe400b304d3002cc100400b3040b002cc104c00b30419002cc008400b30027002cc106c00b30415002cc103c00b30407002cc12f400b30371002cc115c00b304e3002cc114c00b3044b002cc0dac00b30437002cc15cc00b30431002cc10e400b30443002cc10ec00b30055002cc135c00b30341002cc005400b30411002cc014c00b30337002cc094400b30035002cc097c00b30001002cc000c00b304a5002cc102400b300f5002cc13e400b3053b002cc098c00b30267002cc0c0c00b3043f002cc111c00b30451002cc116400b304e5002cc115400b30059002dc044400b70507002dc04c400b7005b0030c113c00c3053f0030c0b1c00c3052b0030c017c00c302b30030c0a9c00c3045b0030c0d7400c3035b0030c02c400c300830030c028c01ad005981b6801660a0a0059821980166096e005981b380166082e0059824d8016606b2005981e080166076e0059824b80166092a0059825d8016609720059828980166072e005981cc8016609e6005981d4801660762005981de80166078a005981e58016607a6005981ee8016607ce005981f68016607e6005981fc8016609a600598200801660816005982098016608320059801080166004e0059820d80166082a0059820780166080e0059825e8016606e20059822b8016609c600598229801660896005981b580166086e005982b98016608620059821c8016608860059821d8016600aa0059826b8016606820059800a8016608220059802980166066e0059812880166006a0059812f8016600020059800180166094a005982048016601ea0059827c801660a76005981318016604b200598133801660606005982028016609aa005981fd8016607ea005981f78016607d2005981f08016607ae005981e780166078e005981df80166076a0059821f80166088e0059822a8016606ea005982968016605b20059813b8016600b2006182838018600b60061822780186055e02c6802dc05bc00b7012f002dc049c00b70021002dc126c00b70359002dc0f0400b703b7002dc125c00b70495002dc12ec00b704b9002dc144c00b70397002dc0e6400b704f3002dc0ea400b703b1002dc0ef400b703c5002dc0f2c00b703d3002dc0f7400b703e7002dc0fb400b703f3002dc0fe400b704d3002dc12dc00b70367002dc105c00b7036d002dc009c00b7041b002dc105400b7040f002dc101c00b704bd002dc0dc400b70457002dc138c00b70453002dc112c00b7036b002dc10dc00b70401002dc102c00b70413002dc106400b70573002dc10c400b70439002dc110c00b7043b002dc015400b704d7002dc0d0400b704f9002dc014c00b70337002dc094400b70035002dc097c00b70001002dc14ec00b70263002dc0c0c00b7015500244016609420059824e8016609320059824a80166063a005982408016602260059817080166075e0059815b8016603c6005980db8074a000700210001c126c000703590001c0f04000703b70001c125c000704950001c12ec000704b90001c144c000703970001c0e64000704f30001c0ea4000703b10001c0ef4000703c50001c0f2c000703d30001c0f74000703e70001c0fb4000703f30001c0fe4000704d30001c12dc000703670001c105c0007036d0001c009c0007041b0001c10540007040f0001c101c000704bd0001c0dc4000704570001c138c000704530001c112c0007036b0001c10dc000704010001c102c000704130001c1064000705730001c10c4000704390001c110c0007043b0001c0154000704d70001c0d04000704f90001c14ec000700530001c0cdc000702630001c0964000702510001c099c000703030001c10440007043f0001c111c000704510001c11640007045d0001c139c000704550001c1414000704330001c129c000705110001c0ff4000700df0001c12a4000700570001c0c9c000700410001c04e4000700590001c05540007004b0001c0564000701610001c05bc00070003002dc0da400b70015002dc016c00c3005d022f4005609760015825c8005602360015808c80056083a0015821380056085a04228001c0084000704bd0001c126c0007036d0001c14ec000703030001c0dac000704370001c12dc000703670001c105c000703590001c0f04000703b70001c125c000704950001c12ec000704b90001c144c000703970001c0e64000704f30001c0ea4000703b10001c0ef4000703c50001c0f2c000703d30001c0f74000703e70001c0fb4000703f30001c0fe4000704d30001c10040007040b0001c104c000704190001c15cc000704310001c10e4000700530001c0cdc000700270001c106c000704150001c103c000704050001c1354000703fb0001c0fd4000703ef0001c0fa4000703e10001c0f5c000703cf0001c0f1c000703bf0001c0ecc000703ad0001c148c000701eb0001c07a40007028f0001c0d24000703a70001c09fc00070003000ac0be40029) (ReplayFast.packedGroup 3 0x350005c097c001700010005c14ec001702630005c099c001703030005c009c0017041b0005c10540017040f0005c101c001704110005c0dc4001704570005c10fc001704470005c1144001704590005c1174001704e70005c1394001704e30005c114c0017044b0005c110c001705050005c10d4001704f90005c10ec001700550005c135c001703410005c000c001704a50005c1024001700590005c10bc001705230005c07ac001701e50005c0a3c001703490005c0d440017052d0005c0b94001700f70005c002c00b7045f002dc0cb400b704cd002dc045c00b700b3002dc0a2c00b70299002dc0a0400b704ad002dc12ac00b7045b002dc14ac00b7027f002dc068400b7036f002dc0be400b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3c10005c0edc001704970005c1254001704bb0005c12e4001705130005c0e5c001703990005c13cc001703a90005c0ec4001703bd0005c0f14001703cb0005c0f4c001703dd0005c0f9c001703ed0005c0fcc001703f90005c134c001704010005c102c001704130005c1064001705730005c10c4001704390005c014c001703370005c09440017) (ReplayFast.packedGroup 1 0x1700210005c12f40017049b0005c0db40017036b0005c10dc001704b70005c0d9c001704170005c0d640017))))
def a16 : List (Nat × Nat) := [(1,0x7f83981900a104f024c08201e), (5,0x39814209e049810407c01e), (10,0xde06c504981840be04f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65820b801960936006581ac801960782006581db80196092e0065824a8019609760065825c801960a26006581cb80196073200658279801960752006581d880196077a006581e2801960796006581e98019607ba006581f38019607da006581f98019607f200658269801960802006582058019608260065820c801960ae600658218801960872006580108019600a60065819b80196004e0065820d80196082a0065820780196080e0065824f80196093a006581fe801960212006580838019608ee006581a68019606e6006580f38019603960065816680196035e0065815080b5a00bb0021002ec126c00bb0359002ec0f0400bb03b7002ec125c00bb0495002ec12ec00bb04b9002ec144c00bb0397002ec0e6400bb04f3002ec0ea400bb03b1002ec0ef400bb03c5002ec0f2c00bb03d3002ec0f7400bb03e7002ec0fb400bb03f3002ec0fe400bb04d3002ec100400bb04b7002ec0d9c00bb0417002ec0db400bb0027002ec106c00bb0415002ec104400bb040f002ec101c00bb004b002ec0c9c00bb0369002ec0c0c00bb0147002ec056c00bb016f002ec141c00bb005d0032c044400cb03fd0032c12940811006380108018e0936006381ac8018e0782006381db8018e092e0063824a8018e09760063825c8018e0a26006381cb8018e0732006382798018e0752006381d88018e077a006381e28018e0796006381e98018e07ba006381f38018e07da006381f98018e07f2006382698018e08020063825b8018e06ce0063820b8018e06da006380138018e08360063820a8018e0822006382078018e080e006380258018e097a006381b88018e08ae006382718018e08a6006382258018e06d60063821b8018e0816006382098018e0832006382b98018e08620063821c8018e08860063821f8018e089a006380058018e0ab20063826b8018e0682006382bd8018e064e006382828018e0866006380308018e06d20063800a8018e097e006382228018e00a60063819b8018e04a20063801a8018e04be006380008018e04b2006382028018e09aa006381fd8018e07ea006381f78018e07d2006381f08018e07ae006381e78018e078e006381df8018e0766006381d58018e074a006381d18018e07c6006382238018e08a20063822c8018e08ba006382738018e0946006382508018e00c60065822f80196028e0065805880196015a006580ad8019606ba006581b180196045e006580b3801960612006580fc8013200c704bd0031c0db400c7036b0031c10dc00c704b70031c0d9c00c704170031c126c00c703590031c0f0400c703b70031c125c00c704950031c12ec00c704b90031c144c00c703970031c0e6400c704f30031c0ea400c703b10031c0ef400c703c50031c0f2c00c703d30031c0f7400c703e70031c0fb400c703f30031c0fe400c704d30031c100400c7040b0031c104c00c704190031c15cc00c704310031c10e400c700210031c014c00c703370031c096400c702510031c128c00c704a10031c018c00cb03630032c0b6c04590063825e8018e06da006381b58018e086e0063825b8018e06ce0063820b8018e0936006381ac8018e0782006381db8018e092e0063824a8018e09760063825c8018e0a26006381cb8018e0732006382798018e0752006381d88018e077a006381e28018e0796006381e98018e07ba006381f38018e07da006381f98018e07f2006382698018e0802006382058018e08260063820c8018e0ae6006382188018e0872006380108018e00a60063819b8018e019e006380138018e08360063820a8018e0822006382078018e080e006380258018e06d20063812f8018e04b2006381818018e080a0063826a8018e07f6006381fa8018e07de006381f48018e07c2006381eb8018e079e006381e38018e077e006381d98018e075a006381da8018e06e20063822b8018e087e006382238018e08a20063822c8018e09ca006382518018e093a006380558018e0152006380538018e075e006381ae8018e06be006380f08018e04360063810c8018e0596006381d38018e03da006381948018e08b6006381ad8018e0216006380a18018e0246006380bf805da00c3000b0030c008400c304bd0030c126c00c3036d0030c0dac00c304370030c12dc00c303670030c105c00c303590030c0f0400c303b70030c125c00c304950030c12ec00c304b90030c144c00c303970030c0e6400c304f30030c0ea400c303b10030c0ef400c303c50030c0f2c00c303d30030c0f7400c303e70030c0fb400c303f30030c0fe400c304d30030c100400c3040b0030c104c00c304190030c15cc00c304310030c10e400c300530030c0cdc00c302510030c00d400c3025f0030c000400c3053b0030c098c00c302670030c0c0c00c300270030c106c00c304150030c103c00c304050030c135400c303fb0030c0fd400c303ef0030c0fa400c303e10030c0f5c00c303cf0030c0f1c00c303bf0030c0ecc00c303ad0030c148c00c301eb0030c079400c301e90030c0a3c00c303490030c0d4400c303a70030c0b9400c302e30030c0b4400c304c30030c0d8400c3052b0030c026c00c3036f0030c022c00c3005b0030c035c00c300b30030c02ac00c303750030c0b6c06c5005b825e8016e06e2005b822b8016e09c6005b82298016e0896005b81b68016e06d6005b821b8016e096e005b81b38016e082e005b824d8016e06b2005b81e08016e076e005b824b8016e092a005b825d8016e0972005b82898016e072e005b81cc8016e09e6005b81d48016e0762005b81de8016e078a005b81e58016e07a6005b81ee8016e07ce005b81f68016e07e6005b81fc8016e09a6005b82008016e0816005b82098016e0832005b82b98016e0862005b821c8016e0886005b821f8016e089a005b80108016e0016005b82ac8016e09ae005b81a08016e0af6005b80298016e066e005b81318016e04a2005b81818016e01b2005b806e8016e02d20050802cc0cbc00b30147002cc02cc00b30185002cc062402b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3ed0009c0fcc002703f90009c134c002704010009c102c002704130009c1064002700210009c1564002704d70009c0d04002703690009c0054002703030009c12f40027036b0009c10dc002705730009c10c4002704390009c014c002703370009c009c0027041b0009c10540027040f0009c1014002704d50009c0fec002703f50009c0fbc002703e90009c0f84002703d70009c0f3c002703c70009c0efc002703b30009c0eb4002703b50009c1044002701610009c05bc002701230009c141c002700650009c1294002704090009c1204002701130009c0ebc002701e10009c078c002703a70009c0d240027002900094019606360065825e8019606da006581b580196086e0065825b8019606ce) (ReplayFast.packedGroup 2 0x27036d0009c1414002704330009c12dc002703670009c105c0027049b0009c0d64002703c10009c0edc002704970009c1254002704bb0009c12e4002705130009c0e5c002703990009c13cc002703a90009c0ec4002703bd0009c0f14002703cb0009c0f4c002703dd0009c0f9c0027))))
def a17 : List (Nat × Nat) := [(9,0x2e210007f839c1c00b8050827812608002800e406001e), (44,0x7802000fa07a03881b80d605c028010406001d), (45,0x1410508278126080038810407c01e), (46,0x70028413c09304001f40e206e035817806001e), (48,0x70828413c093040010407c01e), (49,0x14209e04982000e204101f00f406001e), (50,0x4001fe0e706402e014209e04981840b201e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1382518004e093e001380608004e018a001381b08004e07b2001380f980872001700210005c126c001703590005c0f04001703b70005c125c001704950005c12ec001704b90005c144c001703970005c0e64001704f30005c0ea4001703b10005c0ef4001703c50005c0f2c001703d30005c0f74001703e70005c0fb4001703f30005c0fe4001704d30005c1004001704b70005c0d9c001704170005c0db4001700270005c106c001704150005c10440017040f0005c101c0017004b0005c12f4001703710005c115c001704e30005c114c0017044b0005c0dac001704370005c102c001704130005c1064001705730005c10c4001704390005c110c0017043f0005c1134001705590005c135c001703410005c15ec001703270005c12fc001704450005c014c001703370005c0004001700cd0005c0324001702630005c097c001702590005c0944001704050005c1354001703fb0005c0fd4001703ef0005c0fa4001703e30005c111c001704510005c11640017045d0005c139c001704e50005c128c001704a10005c12740017000b0009c0b44002704c70009c0b34002703610009c116c002700bd0009c02d4002703d90009c0814002703630009c07e40027022d0009c0d740027032d0009c0b6c0027014b0009c117c002704dd0009c056c002701890009c13b40027021901af4002e0662000b825e8002e06da000b81b58002e086e000b825b8002e06ce000b820b8002e0936000b81ac8002e0782000b81db8002e092e000b824a8002e0976000b825c8002e0a26000b81cb8002e0732000b82798002e0752000b81d88002e077a000b81e28002e0796000b81e98002e07ba000b81f38002e07da000b81f98002e07f2000b82698002e0802000b82058002e0826000b820c8002e0ae6000b82188002e0872000b80108002e00a6000b819b8002e0002000b80668002e0192000b812f8002e04a2000b81338002e0946000b824f8002e05c6000b81738002e0a4e000b818f8002e051e000b81b08002e00ba000b805a8002e06ea000b816d80d8a000304bd0000c0db40003036b0000c10dc000304b70000c0d9c000304170000c126c000303590000c0f04000303b70000c125c000304950000c12ec000304b90000c144c000303970000c0e64000304f30000c0ea4000303b10000c0ef4000303c50000c0f2c000303d30000c0f74000303e70000c0fb4000303f30000c0fe4000304d30000c10040003040b0000c104c000304190000c15cc000304310000c10e4000300210000c014c000303370000c098c0003025f0000c0944000302670000c0dc4000304570000c10fc000304470000c1144000304590000c1174000304e70000c1394000304e30000c1154000305050000c10d4000300350000c00040017053b0005c002c002700130027c00a4009f01ab0027c069c009f042f0027c0dcc009f028f0027c0b3405c50029825b800a6092a00298227800a60a7e00298163800a60a5600298016800a6053600298253800a608b60029815d800a60342045e8009c00840027000b0009c1564002704d70009c0d04002704bd0009c126c0027036d0009c0dac002704370009c12dc002703670009c105c002703590009c0f04002703b70009c125c002704950009c12ec002704b90009c144c002703970009c0e64002704f30009c0ea4002703b10009c0ef4002703c50009c0f2c002703d30009c0f74002703e70009c0fb4002703f30009c0fe4002704d30009c10040027040b0009c104c002704190009c15cc002704310009c10e4002700530009c0cdc002702510009c00d40027025f0009c00040027053b0009c098c002702670009c0c0c002700270009c106c002704150009c103c002704070009c0dc4002704570009c10fc002704470009c1144002704590009c1174002704e70009c1394002704e30009c1154002705050009c10cc002700610009c0da4002700150009c004c0053044f0014c14fc005302c70014c14ac0053002d0014c0a7c0053029b0014c129c005303fd0014c01940053035b0014c116c005302bb0014c0afc005300f90014c048c005300a30014c117c0053035d0014c04c4005300b10014c020c01ad001380058004e00420013825e8004e0936001381b68004e06d60013821b8004e096e001381b38004e082e001381ac8004e0782001381db8004e092e0013824a8004e09760013825c8004e0a26001381cb8004e0732001382798004e0752001381d88004e077a001381e28004e0796001381e98004e07ba001381f38004e07da001381f98004e07f2001382698004e0802001382058004e08260013820c8004e0ae6001382188004e0872001380298004e066e001381288004e006a0013812f8004e00020013829d8004e004e0013820d8004e082a001382078004e080a0013826a8004e07f6001381fa8004e07de001381f48004e07c600138009800a6011200298045800a60102002981ad800a60692002981ec800a6037e050c8009c016c002700210009c126c002703590009c0f04002703b70009c125c002704950009c12ec002704b90009c144c002703970009c0e64002704f30009c0ea4002703b10009c0ef4002703c50009c0f2c002703d30009c0f74002703e70009c0fb4002703f30009c0fe4002704d30009c1004002704b70009c0d9c002704170009c0db4002700270009c106c002704150009c10440027040f0009c101c0027004b0009c12f4002703710009c115c002704e30009c114c0027044b0009c0dac002704370009c102c002704130009c1064002705730009c10c4002704390009c110c0027043f0009c11340027000b0009c1564002704d70009c0d040027057b0009c0c9c002705050009c10cc002700610009c0da4002700150009c12fc002704450009c014c002703370009c0944002700350009c097c002700010009c099c002703030009c018c002700d70009c004c0053015b0014c0524005304090014c1294005300650014c048c005301270014c04bc009d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3b70005c125c001704950005c12ec001704b90005c144c001703970005c0e64001704f30005c0ea4001703b10005c0ef4001703c50005c0f2c001703d30005c0f74001703e70005c0fb4001703f30005c0fe4001704d30005c10040017040b0005c104c001704190005c15cc001704310005c10e4001700210005c014c001703370005c098c0017025f0005c0944001702670005c009c0017041b0005c10540017040f0005c1014001704d50005c0fec001703f50005c0fbc001703e90005c0f8c001703710005c115c0017043f0005c111c001704510005c11640017045d0005c1184001704e90005c138c001704550005c128c0017049f0005c004c001704630005c14ec0017000b001ac113c006b053f001ac14ac006b04c5001ac130c006b02e3001ac149c006b0537001ac0d84006b00bd028e4004e00020013825e8004e06da001381b58004e086e0013825b8004e06ce0013820b8004e0936001381ac8004e0782001381db8004e092e0013824a8004e09760013825c8004e0a26001381cb8004e0732001382798004e0752001381d88004e077a001381e28004e0796001381e98004e07ba001381f38004e07da001381f98004e07f2001382698004e0802001382058004e08260013820c8004e0ae6001382188004e0872001380108004e00a60013819b8004e04be001381288004e004e0013820d8004e082a001382078004e080a0013826a8004e07f6001381fa8004e07de001381f48004e07c6) (ReplayFast.packedGroup 1 0x5c0004001704bd0005c0db40017036b0005c10dc001704b70005c0d9c001704170005c126c001703590005c0f040017))))
def a18 : List (Nat × Nat) := [(0,0x14209e049810407c01e), (5,0x1ce0a104f024c08201e), (20,0x27c13c09c02000ee073839019e0b004982040e0041)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x3e70027c0fb4009f03f30027c0fe4009f04d30027c12dc009f03670027c105c009f00270027c106c009f04150027c103c009f04070027c0154009f04d70027c0d04009f04050027c1354009f03fb0027c0fd4009f03ef0027c0fa4009f03e30027c0dc4009f04570027c138c009f036b0027c10dc009f04010027c102c009f04130027c1064009f05730027c10c4009f04390027c10fc009f04470027c1154009f03d90027c07bc009f035b0027c04fc009f004f002dc14b400b702e5002dc0cb400b704cf002dc132400b70203002dc09e400b7005b002ec0b1c089d005b80108016e0936005b81ac8016e0782005b81db8016e092e005b824a8016e0976005b825c8016e0a26005b81cb8016e0732005b82798016e0752005b81d88016e077a005b81e28016e0796005b81e98016e07ba005b81f38016e07da005b81f98016e07f2005b82698016e096e005b81b38016e082e005b81b68016e004e005b820d8016e082a005b82078016e080e005b802a8016e09ae005b81a08016e097a005b81b58016e086e005b82008016e0816005b82098016e0832005b82b98016e0862005b821c8016e00a6005b819b8016e0a5e005b81a48016e01ee005b81b88016e08ae005b821f8016e088e005b82288016e08b2005b822e8016e09ce005b822f8016e064e005b80aa8016e029a005b82758016e02c2005b80c48016e0086005b824080612009f049b0027c0d64009f03c10027c0edc009f04970027c1254009f04bb0027c12e4009f05130027c0e5c009f03990027c13cc009f03a90027c0ec4009f03bd0027c0f14009f03cb0027c0f4c009f04b70027c0d9c009f04170027c0db4009f00270027c106c009f04150027c103c009f04050027c1354009f03fb0027c0fd4009f03ef0027c0fa4009f03e30027c0f64009f00210027c12f4009f053b0027c0f74009f03e70027c0fb4009f03f30027c0fe4009f04d30027c101c009f00550027c135c009f03410027c0c7c009f05370027c0a3c009f001f0027c080c009f03690027c0dbc009f03090027c07ec009f00f50027c0554009f035d0027c0564009f01510027c0594009f016f0027c01a4009f04810283400d6094600358250800d606c60035816f808b20027036d0009c0dac002704370009c12dc002703670009c105c0027049b0009c0d64002703c10009c0edc002704970009c1254002704bb0009c12e4002705130009c0e5c002703990009c13cc002703a90009c0ec4002703bd0009c0f14002703cb0009c0f4c002703dd0009c0f9c002703ed0009c0fcc002703f90009c134c002704010009c102c002704130009c1064002705730009c10c4002704390009c12f40027000b0009c13e4002700010009c0084002700530009c0cdc002702590009c0944002700270009c106c002704150009c103c002704050009c1354002703fb0009c0fd4002703ef0009c0fa4002703e30009c128c002704a10009c02f4002700b50009c0f64002703630009c07f4045d) (ReplayFast.packedGroup 4 0x182028000609aa000181fd8000607ea000181f78000607d2000181f1800060946000182508000604a20001812c800060002000380058000e09f2000380018004e000a0013805d8004e018a001381b18004e045e001380fe80f62000704a30001c12f40007036d0001c0dac000704370001c12dc000703670001c105c0007049b0001c0d64000703c10001c0edc000704970001c1254000704bb0001c12e4000705130001c0e5c000703990001c13cc000703a90001c0ec4000703bd0001c0f14000703cb0001c0f4c000703dd0001c0f9c000703ed0001c0fcc000703f90001c134c000704010001c102c000704130001c1064000705730001c10c4000704390001c0084000700530001c0cdc0007025f0001c09440007049f0001c004c000703610001c0874000705270001c0dc4000704570001c138c000704530001c112c000704430001c002c0007043b0001c13e4000700010001c0334000700c90001c031c000702630001c0964000702670001c0c0c000700270001c106c000704150001c10440007043f0001c111c000704510001c1164000704e50001c000c00b704a5002dc102400b702cf002dc116c00b70035002dc02dc009f00210027c12f4009f049b0027c0db4009f053b0027c0cc4009f03590027c0f04009f03b70027c125c009f04950027c12ec009f04b90027c144c009f03970027c0e64009f04f30027c0ea4009f03b10027c0ef4009f03c50027c0f2c009f03d30027c0f74009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb80dd8002e06b6000b80018002e0812000b813a8002e00ae000b818e8002e064e000b809d8002e029e000b80af8002e031201848001c0024000700f70001c054c000701170001c005c0007018700c240006097a000181b68000606d60001821b80006096e000181b380006082e0001824d8000606b2000181e080006076e0001824b80006092a0001825d8000609720001828980006072e000181cc8000609e6000181d4800060762000181de80006078a000181e58000607a6000181ee8000607ce000181f68000607e6000181fc8000609a60001820080006081600018209800060832000182b98000608620001821c8000600420001802980006066e000180138000608360001820a80006081e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x982648002604b6000981188002604660009812a8002604ae000981a48002608be000981ae8002606a20009810e800260406000980048002e03de000b817c8002e04f2) (ReplayFast.packedGroup 0 0x26099a))))))
def a19 : List (Nat × Nat) := [(0,0xa104f024c08201e), (1,0x1f809004001f40f404f02680f006002d010007402200e), (4,0x9f04e024c07e03ec1dc0eb072033c1820be05e82ec16e0b205782a813c096049824011408404001e80dc067027810407803601800b804001e), (26,0x7f83ac17c0bc04f024c07401e), (39,0x2000ff07582f816e0b0053827812608003c819c09a03c01800b804001e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s20 := by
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
  exact h20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<704 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<704 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<704 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<704 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<704 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<704 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<704 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<704 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<704 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<704 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<704 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<704 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<704 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<704 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<704 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<704 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<704 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<704 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<704 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<704 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<704 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<704 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<704 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<704 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<704 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<704 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<704 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<704 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<704 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<704 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<704 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<704 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<704 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<704 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<704 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<704 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<704 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<704 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<704 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<704 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<704 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<704 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<704 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<704 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<704 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<704 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<704 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<704 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<704 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<704 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<704 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<704 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<704 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<704 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<704 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<704 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<704 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<704 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<704 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<704 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<704 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<704 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<704 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<704 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<704 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<704 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<704 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<704 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<704 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<704 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<704 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<704 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<704 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<704 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<704 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<704 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<704 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<704 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 13, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<704 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<5005) : outRef i%2≠0 → outRef i/2<704 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he39_59 : i<3776
    · by_cases he39_49 : i<3136
      · by_cases he39_44 : i<2816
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
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
      · by_cases he49_54 : i<3456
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
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
        · by_cases he54_56 : i<3584
          · by_cases he54_55 : i<3520
            · have h := routePg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
          · by_cases he56_57 : i<3648
            · have h := routePg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · by_cases he57_58 : i<3712
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
    · by_cases he59_69 : i<4416
      · by_cases he59_64 : i<4096
        · by_cases he59_61 : i<3904
          · by_cases he59_60 : i<3840
            · have h := routePg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
            · have h := routePg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
          · by_cases he61_62 : i<3968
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
        · by_cases he64_66 : i<4224
          · by_cases he64_65 : i<4160
            · have h := routePg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
            · have h := routePg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
          · by_cases he66_67 : i<4288
            · have h := routePg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
      · by_cases he69_74 : i<4736
        · by_cases he69_71 : i<4544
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<5005 → wantedMask (newAt (0+i.val))=get4 s20 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<5005 → wantedMask (newAt (64+i.val))=get4 s20 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<5005 → wantedMask (newAt (128+i.val))=get4 s20 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<5005 → wantedMask (newAt (192+i.val))=get4 s20 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<5005 → wantedMask (newAt (256+i.val))=get4 s20 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<5005 → wantedMask (newAt (320+i.val))=get4 s20 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<5005 → wantedMask (newAt (384+i.val))=get4 s20 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<5005 → wantedMask (newAt (448+i.val))=get4 s20 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<5005 → wantedMask (newAt (512+i.val))=get4 s20 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<5005 → wantedMask (newAt (576+i.val))=get4 s20 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<5005 → wantedMask (newAt (640+i.val))=get4 s20 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<704) : newAt i<5005 → wantedMask (newAt i)=get4 s20 i := by
  by_cases he0_5 : i<320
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
