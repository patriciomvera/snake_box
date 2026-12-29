import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xf1058f0f4465e43490aa0a902a513242ab0a9c2a60b3d0bd42a425109484aa095825309501f016f822b08a85bc16ec22906c81e212ec1dc064418e12e83d306a41aa06ac24606b41d30b3015e057c1600b4418908982230b2c2c90b2018408842200a2c2820a04218001c1d605dc175 else 0x222c594165488a44110e4435d0af133081b440d0ae12b07e927743dc0f589270f5c8850f689a70f64886249092344090e243550ad26b49a80abc7fd0ac02b70ac82b122c02d643850d442b025f099426307d423608d48ad08cc8aa42ac1ba078c1e5059419c066c198432c0540f5065f) else (if page < 3 then 0x900b9e2e7023d2e6023c2e5823b2e54b9308e8b922e450a42d4c1a506901a306881a02d18b4444190d942c47491d2875c273c7582a109cc2bc875a2734b0b1d6c9ce2a0caf12c2873726b073429b49a91cd89ab19946601988663448510f44150d842c05a11688897169c5a5168c5a4 else 0x23d092f24b8bc324b4bc224c0bc134e4b8144f912e44a5123444910843a10db42ccc2f1d307501d3874d44e91001b646d81cf4c0b1ce8c0e1d0c73b303c7413248c0d19a066b199c669152854b16703e40f8d10743690b20af4b332d40b9f2e74c032d38b4d2d210fe43350a54264ba2)) else (if page < 6 then (if page < 5 then 0x445910c43b10df42dcafc2c08aff2bf8b0d453914944c512c442d0eb43790c942d8ae62bacaea2ba4ae72ba0cab2a60ad92b6cadd325cd4544290b529eca772a18a87321ca3031ecd30368d14744a911344250e943710b430cc9bf27089c1270113c2f889b126b89af26c09b73069146 else 0x396cf843968e5921e087d38c0f6c3848f5b3a80efd3a74f203a78f2c3a7cefb3c7871c1c887203c7c652194c65416e05b6394ce51394058538a84de3824ee40ecc3b50ee03b7380ce01392ce493a28dff3918e6a38f8e3b38e81fc3880e212c50b152c58b1b2c5cb1c2c78b1f4529141) else (if page < 7 then 0x2d8cb622d84f382c9cb2c2c8cb2f2c90b292cc4b252ca8b2d2cc8b262cc0f303e80f2d3ef0f2e3e78fcd3cbcf9f3eecf243e4cf213e44fcc3c8cf922b2cad12b34f013de0a5e2994a613bcca0f3ec0ea53dd4ea13e3cea33dccea43e3899c2664f94246491f2470e783978e5d3e18e5c else (if page < 8 then 0x3f5508d3704dbf3f090833ee4d8235f8d8035fd03b3e8903e40fd03a3e9d03d352cd493e6d02c3e68f9940a908834f108534ccf7f4044f7d41f4cfb33cccf833d106f32ccf333cc8c3430d8eb03abd0312ff4c2d3fecc2930b0ff93fe0e652eb4e642eb0bab2ea8ba92d7cb662d78b5d else 0x376cdcb370cdad3620d5e353cd4634ecd313480cfe32f4cae3260c8831f0c643100bc42e10b0e2bdcade29d49d226e093322dc8201ff07df1d7474419b05cc13d84a70f9c2df0a5424207b0fe53fa4fe73fa8fec3fa0feb3fb4fee3790de33784de03764dd73750dd5371cdc63f50fd3)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x1e7c96f1e6491e1e346f51ba47101c1c6c51ab469f1be072f1a1863f18745e415c451b1430d9d330c4a41280495122047e11cc469118844e11087de123c47c10d4424104c3b00eb03a00e2c37a0dbc34f0ef43360c982f2050411f050011d02e80c62c411533fbcb3f3f8cb0f37acde8 else 0x62817d05ec178033009301c8438063417e032c09201cd18d463118a46251853300dcd36c8d9b3660d9235c4d67339ccdc3358bf02f84bef2f38be02f34ab72a84a3229309fd258097f245090724048f123848d421a0d0e3310dd31f60d781f38cf91f10bee2f7c7bb2f30ad01ec0a3e) else (if page < 12 then 0x3448d09341c7d01f24d441f20d2f00047c73444d0834185cb1720ba31728c932e845c913d44f22d60b5631ccb55125c482325848131e8c741200c570a502912e64b972e501fb07ac1ea059c1300484c510450bc02eec1132e00b751e747841de445e1058407101822e088819e0654193 else (if page < 13 then 0x42250874204f7041f8f4c3d5908c3d5508241fcf5441d907441c8ffc3b7504b41210463afcece419d0564148ecc41290474114b874125029409100e4024f513d3cf4e3d34e55391ce423900e3d38e4e0b37d8e583938e0e37f09e03650d8d36308b4350481c2d70b5b2074b5a34b07fb else 0x2ea00282ff815a2ddc72734b82583b4503c0924f4b40d4e9b3a04e823a881593cf40773f70f8d3ebc99e0b7413a3d20f803cf8f4133dc13613802dc1628991196412226747fe1d442de00a8b5706b0b4c3b3c2472be90793058c0c319507841e846c417cf50399ca123c28f8c3e2d08b))) else (if page < 16 then (if page < 15 then 0x2648e8d3ead02f37bc1ca072027d09ec27f1fad00237b000209403d50ae46df333424a0a7025c3ae03c22c303d20f6caf93a68afb0a782690f0c25d0ad825e09550960910b21013018c09340592be0d2141307e10a74c6b3048fde0f74ebc010804b3d282ae0af02103678a6c271079c else 0x460ca682b491822690a1546049a6285118045fc883248117e45f517c45ed17a3740dc233f0cfd3238c422f14c003004bb42dc8ad428589223410c44461002b00cd02d3008b8f40482982db4b130a88b6b0034c682b9403409e43f031046d52ebc3cf09a825b01441ed07dc1f30f382b3) else (if page < 17 then 0x6c019006001320205b216c05a916a84d309bc27509dc27409d827309c426c09e027009ac26d06f865b197458d163058e009c2e00b844050ef8d5f3580d8a3624d8b361ccff3490d0234f4d0134a07761dd4de73769190341518e31a4c6f310cc4531a8c70462cb692dccb6a2dd1188 else (if page < 18 then 0x1a9c9a20744d7d0f2c05200c43cd00d42a8016cf594134dc9093026201d02483400c2e07c42990b2804e24943cc099c9b3010c0403018b6c1ad021e0ad0b1201d42b8348c3ef015c0101dc47701db476c1da8767014c00f100c3fc0fe43f70fd83f40fc806f00980250088020007801c else 0x11910118045002c04f0b682641aa43e835f03e9075003a35dcd262ec066d307067a096829b19c8664)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3f4c74d09709640f6cd212ca017a09100331e08409259832f1a5c3de0fbc3430d1024d0f8c795311432d0994342094c77b1a381e100b40400ce02d71dc02c336dc26706a8e140cb84aa30d8c620b8c674386c2df00d425709880550bd82a727f86850e943e227646831a18bce0fa83eb else 0x47291ca31e8d3c472803747291ca1de90543af49f6472831d407c687472896809491ca27a91ca47291ca07bcd7707b09ed258c77513b469427ac264472824b1e0d1ca0bc4250093c24705ecb503b78965472900b46302691dd09ec177826a27bc9df00a8ec300009f5272833019cc709) else (if page < 3 then 0x4728a011e111ca0bc005134887811dc51ca47291ca472840847291ca47281ed472825e472867047291ca07b91ca47282bf47291ca19c867747291ca47291ca47291ca1e011ca19c51ca47291ca34f51ca47291ca47291ca47291ca47282be47291ca47282a447291ca47291ca47291ca else 0x47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca472869e4728ca147282b247291ca09ad1ca)) else (if page < 6 then (if page < 5 then 0x47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca else 0x47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca) else (if page < 7 then 0x47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca else (if page < 8 then 0x47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca else 0x47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca else 0x47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca) else (if page < 12 then 0x47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca else (if page < 13 then 0x47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca else 0x47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca))) else (if page < 16 then (if page < 15 then 0x47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca else 0x47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca) else (if page < 17 then 0x47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca else (if page < 18 then 0x47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca else 0x11ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca47291ca)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4101080740230404201d00cc1010807c0230404201f00ec7c23b1f088c7813c03e010007c03401600747813c05e010007c03401600747813c05e01f008003e01a00b47813c05e01f008003e01a00747813c05e01f008003e01600747813c05e01f007c0340160075f00f806c01f1d08cc742231c04e00f004001d00d00500191c04e017004001d00d00500191c04e017007802000e80680291c04e017007802000e80680191c04e017007801d00d00500191c04e017007802000e80500191a04d016807401c00d80480156c07601d00ddb00e806c017d807403600bb601f00e806fb00f8074037f00e806c0171804c00e004001900b005001164072019004d901c806402b64032015004ee01f00b801fe01900b801f500e806402b04062021008c40120030010004401c00c004440120050010004401c00c004440120050018004401c00c004440120050018008002200e006440120050018008002200c00451008803c0134409e011007c3811c04e00f004001e00a00343811c04e017004001e00a00343811c04e017007801e00a0034f017807c01f3c05e00f003cf017803c0177807c01e00b9e02f008803e7807c02200fbc03e011007cf008803c00f3c02200f005de011007802e680b403a00d9a01d0088036d00e804401b3403a00d005c20110048014006001200600252019008802648044012007c8044012007,0xfeb0fbd0f8f0f610f330f1d0f070ea30e3f0ddb0d770d130caf0c810c6b0c550bf10b8d0b290ac50a6109fd0999096b093d091008e208b50889082507f707c9079b076e0742071506e70683061f05bb055704f304c50497043303cf036b033d030f02e102b402860258022b01fd01cf01a201740146011900eb0087005a002c0000) else (0x7902080e40530407203500cc101c80dc03304072037014cdc25b3708fcdc23b37088cd816c07601f00dc06402600b7701c80dc04f35096cd42233405a00f007003501900900293405a01d007803801a80c8049d80dc06a033e20410188046080c4052011e204101880b6080c405a0118203101680a7880c405e011e204101880be080c405e0118203101780a7880c405e02d8203101780b65e12d97847e5e11d978447f81bc07e02fe206f01880be5c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5c0ae03700f805e02a013003b780fc05e02bfc05e02b007cb423f2d08ecb42232c05600f006002d01500900192c05601b007803001680a80192c05601b007803001680900192a05501a807402c0158088015d80bc05600bd602d015802f580ec05a02bbc05a02b005f602f01680ae521119402a00d00300148098048008e4052025004f202901380264c0a603300d8050027011001b380bc04e007dc05e027003de029013801e4a11b9202900c80340140094044004c204101080470810404201d,0xd6f0d410d130ce50cb70ca10c8b0c750c5f0bfb0bcd0bb70ba10b3d0ad90aac0a7e0a500a2209f409c60998096a093c090e08e008b2089c08860870085a082c07fe079a073606d2066e060a05a60578054b0535051f050904a5044103dd0379034c031e02f002c302960280021c01ef01c2015e0130010300d600c0005c002e0000)) else (if page < 3 then (0x32c09e04b005e581ac09e04bcb02d813c0979604d025802f2c0d604d025eb026812c0179605b026812ed813409600bd605b026812f2c09e04d025cf026812c017ac09e04d025db027813409747087e7831c09e047c7033811c00f8e057023801f1c09e047003e7027811c00f8e049023801f1c0ce049023e3815c092047a084b68211da084468008002080f80780380180082800c0040010407c03c018008304102041010e08204082031c102080c40438208102080e704082039018e0820408203dc102080f40438204101e80c70410204101fe0810407e021c102080fc0638204101f80e70408203f01ec081fc08203ffe04101f807ff810407e02f8203f017807ff810407e0378203f01b80be080fc07601f8203f01d80bfe810407a01d8203d0168076080f406a01d8203d01d8076761379d84be7612d9d8476761119d01e807c03c01d80c805401a9d02e807c03c01d80c805401a9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401a9d02e80f403e01e00ec05401a9d02e80f403c01d80c805401a9d02e80f403e01d80c805401a,0xcaa0c7b0c4c0c1d0bee0bbf0b910b620b340b060ad70aa90a7b0a4d0a370a0809d909aa097b094d091e08ef08c008aa0894087e081a07b607870758072906fa06cb069c066d063e060f05e005b105820553052404f604c8049a046c043e041003e203b403860358032a031402fe02e802d202bc025801f40190012c00c800640000) else (0x5b01d807c03801b40d40640167d036813405bc40da04d016fd03881b409bb40d604d016fd03681ac09bc40da06b016f103681ac09b0207903881a7881a40ce049b0853ec2141b084eec2137b084bec212db0847ec211db08446c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280082be14baf84aebc0de03f01800be056027007abc0de03f017c0b4056027007bf817c09e01ffe05f02b813ef816c09e01ffe05f02d813ff81840be01fc205f027807ff81840be04fc205f02d807ff81840be05bc205f02d813fe817409a01dfa06102e80770817409a01dc205d02d8076b00d803001640ac0540240062b00d803c01640ac0540240063c81840b2019e205102780470814409e011a784b69e11da784469c06e02f014009e04a023003a9c0ce03701780a004f025011b3c0be04f023e781bc09e04bcf02f813c0979e05f028813f3c0a204f023df028813c08f4409e04b023d2c2574b08dd2c21f4b084e581ac0b604b,0xc5f0bfb0bcd0b9f0b710b430b150ae70ab90a8a0a5c0a460a300a1a0a0409ee09d809c209ac0996093208ce086a080607a2078c0776071206ae06800652062405f605c8059a056c053e051004e204b404860458042a03c603620334030602d802c202ac0296023201ce019f01700141011200e300b500870071005b0045002f0000))) else (if page < 6 then (if page < 5 then (0x17f097dfc25b7f08fdfc23b7f088df810007f03d01d80dc05e01f5f81fc08003f81e80ec06e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f7f03d81dc07f7d0b8df42c37d0a0df42777d096df423f7d08edf42337d088df010007d03d01d00d805c01e5f01f808003e81e80e806c01e5f01f808003e81e80e805c01e5f01f808003e81e80d805c01e5f01f807d03d01d00d805c01e5f01f808003e81d00d805c01e7d03d81b40bb7a07d01f00f60720350168075f40f605b01dfd03d81ac077fc0fa07b01dff03e81ec0b7fc0fa07b035de425b79088de01f008003c81d80e806801c5e01f008003c81d00d005801c790348164073e40ea05901cf903b81d40b37607b01e00ee072033015806dfc0f207702bff03c81dc0cf0207d03c81d6e2161b884eee212fb884b6e211fb88476e2111b803c010007103701b00d0050b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030b7852edc0ee03f01c00de06a033013bf81bc09e02fde06702780bf781ac09e02fe206f02780bff81c40de02ffe071037813eda15f,0xd610d4b0d350d1f0d090cf30c8f0c2b0bc70b630b350b1f0b090af30add0ac70ab10a9b0a850a6f0a0b09a7094308df087b081707e907850757072906fb06cd069f06890673060f05ab057d054f052104bd048f04610432041c040603f003da03c403ae0398033402d0026c020801a4018e012a00fc00ce00a00072004400160000) else (0x1d60ad055822fac1760ad055dd82b415608baf05682ac117700b005482981480880147402e01600a90530220051d20a905282279c16e0af053db82bc14e087b505682a414bc20c10508247841820a104ce08284132091e1060828413b820a104e8247841820a104fe0828413e091c1050827c133820a104f8276f814009f04d025811c01ede05f028013e09a047007b7817c0a004f825811c01ec105e828413bb80a004e826812808c00e6e02f013a09a04a0230039b80bc050027412808c00e6d02e813c09c04d8248035b40ba04e026c12408a00d5d827c13608bbb04e826c1173e09d04d822f601700a004c8250110018b904c825c113ac0b604c025c12408600b5b827c12e087b704f826412f600a004882381180880086802c012208e0460220021a00b0050024411c08c0086802c014009104702200219e0af047821f3c13e08f043e782bc11e08bcf04f823c1179e09f048823f3c12208f043e7824411e08bad04e824411b5a09d046822eb412208d045ce824411a08bca055026811c08c045802a84132091044d48264122089810388184083020790308106040fa061020c081f40e20418103f81840830207f0388106040fe079020c081fc0fa041bf8586fe14f,0xe250df60dc70d980d690d130cbd0c8e0c5f0c300c010bd20ba30b740b450b160ae70ab80a890a5a0a0409ae0958092908d3087d082707d1077b074c071d06ee06980669061305e405b5055f050904b3045d042e03ff03d003a103720343031402e502b602870258020201d301a401750146011700e800b9008a005b002c00160000)) else (if page < 7 then (0x1ce0c9063811f5c1920c7023e7832418e04780030417c0bc05c02c01410106082840830106082c4083820b10508106020c105c8107041720a1020e082e416204180830417a041c105e8284083820bd05881070417a0b9020c041820bf020e082fc142041c105f82f4083fe0c105f827ffc1820bf057e082fc15e09fff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec13f820bf05d82bf0417e0bb05bfe830417a09dfd06082f415b820bd05682770417a0b5056fe830417a0bbc105e82ec13b820bd05d82b6f81780bb05902a813403afa05f02f01760b205500ebe817c0bc05d82a813403ac105c82dc133820b905b82a6f81700b7059029812c036f605f02e016e0b205300dbd817c0b805b829812c036f705c82dc12fe80bc05c02d414809401a5d82dc16a0b3f106082c4123e20c105882a7041620a9048f883041620adc105882b4123820b105682a7041620af048e082c415e0adee05f02c015e0aa04700bbb817c0b0057829811c02efd07682f415b780b005682a814808c0167602f01600ad0550290059d80bc05802b415408c0167682b414a08deb05d82ac117d60af055822fac1760af055dd82bc15608b,0xdc10d920d630d340cdd0cad0c7d0c4e0c1e0bef0bc00b900b610b320b030ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f08700841081207e307b407850756070006aa0654062505f605a0054a04f404c5046f0440041103e203b303840355032602f702c80272021c01ed0197014100eb00bc008d005e002f0000) else (if page < 8 then (0xff07e83ec177fe0fd07d83ae000f907b03d01d00d803c4001f20f607a0360170078ff07b839c16ffe0f907b839ff41f20f505ac001e20ee07603a0160070f107703b01d00d005801c2000f107703b01a00b00384001e20ee0740340160070ff077839c19fde0eb06782bffc1de0eb067ff83c41de0cff1077839c19fe20ef07582bfc41de0eb067fe03c01da0ea07203300d9f80f007683901980ac0367e83c41da0adfd07883b419bfa0ed07582b7c41da0eb056f883b41d60cdfd07883b41d7f40ee07603ac1940aa0354041f20f1074fc03a41cc0e406402a00d1f20f107482a7e41e20e9064f883a41ce0a9f907883a41cf0007083781b80d80680183841bc0dc06c03401400608003841bc0dc06c02800c10007083701b00d00500182020ff070837ff81c00df06d035813c05eff06f833c13fc20df067827f801a20ce0660320120050f007003441980c80480143c41a20cf048f0834419e091f1070834419fdc0de068033c19408e02777837c19e04fef06f833c18fbe0cf065813fbc1a20cf027f7834419e0c7df068833c18fd60db065822fac19e0cb025f5833c19608bdb067832c097d60cd065812f6c19a0cb025e7833419604bd7063821c08fce0d7063811f3c18e087023e4831c10e047,0xe880e590e2a0dd30d7c0d4d0d1e0cef0c980c420beb0b940b650b360b070ad80aa90a7a0a4b09f5099f09700941091208e308b40885082f07ff07a9077a074b071c06ed0696064005e905920562050c04dd04ae0458040203d303a40375031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xfd03efd81efe40f3ee077f1038f781bfb40dbd606be9034f3819f940cbc2061df02fee81776c0b7b2059d702bea8157440a39a04dc9024df80fef407b7603bb701bd880c6bc05f5a02dab015d3809e9404b46023a1010cf807e7403b3601b9700bc9804e440231e00f8d006c5802e240130107883841830107c83c41830107e83841830107e83c41830107e83e41830107f83841830107f83c41830107f83e41830107f83f41830007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fd0007e83e81e80ec06e01f2000fd07d03d01b80bc03e7e83e81e80ec06e02f00f90007e83d01d80dc05e01f3f81f80fb079036817407afe07d83c81d40da05d01ebfc1f60eb05dfe83ec1d60bb,0x8f808e308ce08b908a4088f087a08650850083b0826081107fc07e707d207bd07a80793077e07690754073f072a0715070006eb06d606c106ac06970682066d06580643062e0619060405ef05da05c505b0059b058605710541051104e104b104810451042103f103c1036a031302bc0265020e01b70161010a00b4005e002f0000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x1aa0b401a008eb81460650176a82b805c023d5056028c059aa0ac016008fc013c070032807b8013c065030007bf01aa09e03e007b5413c07300f5b02780ca03600f5702780ca02e00f6a82b013c02c00f5182780ca01ed5051827803daa09e011807b5413807300e6a833813804e00e6a827004601cd504c01cc031aa09801180627813006500f006394126073e004981940c1fc0d503f004ff01aa07c009f803540e0013e006a8180027ca0ce027004f5417403a009ea82d806c013d505a00d0027aa0ac016004f54150028009f2824c04746065009e7028c09c013d504f0078027aa09c00e004f54130018009ff035412007e0087e035412007c0086a82400e6010e006a82400c0010d5067024009c010d505d0240074010d50560240058010d50518240021aa09001180435413c09000f0043541200130087281cc00bca0ce02700168c0e6005ce051813800b5c09e017007800b4609e00f00172c18e0c1025811c083c60e071c18dc7023704181c1020404103fe07f,0xbb90b8a0b5b0b2c0afd0ace0a920a560a1a09eb09af09730937090808d908aa087b083f081007e107b207760754072506f606c706980669063a060b05dc05ad057e054f052d050b04dc04ad047e044f041303d703a8036c033002f402b80289025a021e01ef01cd019e017c014d011100e200990083006d00570041002b00150000) else (0x47007801e3802400f3802400f7004801e5002d400b20058c0273003d801e3002cc00b6005e2c703e046efd886b1d6069dcbc64bf007001c00ca060fe07e03540fc07cfc07c03540f8078fe06a81f80e7f80d503e01cfe01aa078039fe03c01aa07c0387803540e6070fe07003540fc060f807003540f0060e006a81cc0c1ca0ce039813bcc19c0650276a83380e604ef3067015409daa0ce032813b9419c0550276a82e80e603ae006a82e80c003ae005b01940c0036d505b01cc06daa0b403980d38015c06503000bb5415c0730177f035415807e0166a82b00e602cf006a82b00e002ce006a82b00c002cd506702b009c02cd505d02b007402cd505401cc051e00a30380197801460650307e035414607cfc06a81f0047e00d505181c3c01aa070011f00354146060e006a81800479c0a3039813b3814606502772833809c023ce051815409daa0ba05180eb5417403a011db028c0ca036,0xac30aa20a810a610a420a2f0a1d0a0c09f909e709d609c309b109a00988097009580940092808ec08b008740845081607e707ab077c0740070406d506a606770648061905ea05bb058c0550051404e504b6047a044b040f03e003a40368032c02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 12 then (0x1d40cbb40cba40cbcc047ac047cc0d79c047cc0cfac0cf94047cc0cbac0cb9c0cbec0b601bb604b00dfb02d812ef816c037ec0be05bbe05b025dd02d806fb815c02f5c08e017ee057023df02b811fb81640af640ae047e6013b6013e605bae013e6057b6057aa013e6055da04d006cd0258037681340977409a04ba204d025d2819406a02d013809600ad2049004d902480268c06602b013809004700365002d5002e502acd002e5026d5026c9002e5024cd024e6023ac0473808f3009ec0277009d40275806c017b007802e3809c00f1c02e0079c02e007,0x6bd06a906950681066d065906450631061d060905f505e105cd05b90598057705560535051404f304d204b10490046f044e042d040c03f803e403d003bc03a803940380036c034b032a030902e802c70270024f022e01d701c301af019b01870173015f014b01370123011000fd00ea00d700c500b300a100810062004100200000) else (if page < 13 then (0x7d83b41d7de0ed075fb83bc1cfd20e7053fb83a41cfe40ea0730390145d60a3f3075f3828fcc1cfd60e7e5051f98397ac1cbce0e5d906b831f5412bea0d5dd06aec8357c81b40d606a024b6c127e60dbf306bed835f54127e60d5db06aeb8357a81b40cc0658228095ca0d5e5066ea833794193aa0c9b3051d5828e9c1474a0a3ab04d822e6c11e08bcb046822eac11a08b9b046822e3c11a08ba704b821e5c112087a3045c9822e8c10f16087e6033f6073ee073ea073da06b015fb03681af3811c04fdc0ce047de067023e9033809f4819c08fdc0d2067ca025,0x6d306b1068f066d064b062905ed05d805c305ae05990584056f055a05450530050e04f904e404cf04ba047e04690454043f042a0415040003eb03d6038d03780363034e03390324030f02fa02e502d002ae028c026a02480226020401e201c001ab01960181016c015801440130011c00fb00da00b9009800770056003500140000) else (0xe3839019e0cb049812e4c0d406602a802800c004e0033812604ed880d4002f1c09e0499e049807bf81bc0cf1c04e017008203b010007c03a00cddc6c5049f1c1ce0cfc104f027010205e02e010404001f00e806801c00cff07903bc1c80cf05171c1ae0cfdf067823f401820ad050027412208eee06082f815e0a6048823bb819e0c105f02bc154091e0036819e005e106f03541a00a0f002c001fe0fd075837819e0bef007683a81c80cc0564001e20ee07403401610007883ac1a00be05802bc11c02ede04f007f4107903c00e0005f2077839019e0af0517e83b81d60ca05d82b41550007083541a00a08003841bc0d50504001c20de06a82800c1de0cf05782880e0005d604f026012e08600b5f027803f541700a004c8258031d60cf05f02c015e08e04580bb541780a004e8268039c80d406602d015800bce0c705f02c015e08e0174d80ec03e01c00dc064026b002000c205e02e0140041c0027803eaa002800c004ce057023c4012004f018008002200c00472833c1960c7049012c08fa743800e5049c400a0030010004401c00cbf03f810007f03d01d809e03ed880e5e3819c09fc702b813f4e03940aba70ce60e5e80717075039a6c07601f00e006e013fe07e03ec1e40ea06d7602f01600ad051f602c015a0aa0520233541820a301a7d02f81760b2055026bec1d60abef07582afec1de0eb,0xfc40f7a0f240ef40ecf0eac0e8a0e690df80dd30db00d0c0cc30ca00c7e0c280bd20b7c0b4c0b100aff0aa80a5f0a1509a40983094408fb08a50868082b07e10798074f072e06e50682063905f1059b054404ed04ca04980477041303bd038b033402d002b802950272024d022801f601ac0163012700de00af0066004400220000)))) else (if page < 16 then (if page < 15 then (0x3c81dc0e406082f815e0a9051024811c02ecf057828812408f8003c41dc0e8072035019e0b0f107203501a20cfeb067832c1900a20436402a01300890430023201300900448218011980ac04e023411400ccc04e024011a08a0066602b01380900468033901680a80528288049c80d406603228812408a0437f01fc0dc0610278104076030016807402200a00480180091c01e008003a0130065f82e00fe04001fc0e206402f01680b2054027813008203e01800b4044011fe04001fc0f405e02780f807603001780b401d0007903841b80cf05002480e0060027807a000e106e033c14009f0380182780bc05c02080f807602000f807401c00cfe07d038813c082030016807402200e9600f006002d0118033c816c0b405982881251c04e017007802d0100074034011c900ba05b010407f6007002000c205e02e013c040011b802000fe071034013c060011bf02000fe07302780fb4419e08fbf02000fe07a03b015c07d10028010405a01d008803a5806501e00c005a00cb002000fa06102f013c04001d008cb00d8030016808c019e00ae04001c40dc06c02800f806002f015003a5806c01e00b404600cac04e01b00b803c01800b405402000e8068019bb8d8a0f3cc035817009e04d025010405a0200088038019dac1fc0f80408106aa04400a004f02080c005a01d00880122005002080c005a01d008801e3805c02080f003a01400880335883500d4066032015009804801100136285f812608003f81e80dc04f01f69a032e9a06ad54011c400a004101800b403a0110076ee36281680adbc0be04f8003fc1f40ee06f02fae00f004001fc0e206c0278104023e40e106f835019e092aa812e05701b807c03001780b405200e00255402780bc01e004f207883bc1c80cf0514b815c03e01800bc04600e9702b80ce04701f00c005e00e8e016c09a04101e007402200c005ec504981cefc0fe04001fc0dc05702780f806f7004001c40dc0650184b815c06e01f00c005e023,0x16aa162015e41580154414fb14b21469142013d7138e1345131612e7122911df10ec10550fca0f660edc0e600e160dcd0d5c0d1d0cac0c480bfe0bdc0b850b2e0ae40a730a290992094808b1088c07f507b6073606d2066e05ee057b0563054b053304cf049d047c043203c1037802eb02ac0263020c01a80137011200a100570000) else (0x1928c4792016c036c9462105d00eb2418871117e415c02ebf60b401a6222fde2005700bb1117e4168034c405f9bf45d3bf00a80145fa2e882b00597e0ba3748b57740b536a0b03698affda41fc0fc03f01f3b583e00f1c08dda0e00306ef07001837603680b5ac41ac0d402b015362035019c0540276b034d833809da7419c04ed340cc02665f06401232402e8075880168034bf00ac01671637683900c9b10d360d402a672324d54043001800955011400a00271819dc6027700095c00654780fe04f020807c03401100769a0260122fc0fe06081fc0f407603701780832e08d01fc0b404f01f00c005e02d00f006c02400ed380e502601232015009804801100480140060026c507f03c80fc06402d015af80fc03e81cc0d805c01e47019c07f03901900a8050027810406002d00e8044016004e383c81e20e407083501a00ac05102701240900450130019fc0fa07b03301900ac054011004b800ca06002d01580a992817409e01d007ab807c03001740b40540264700f605b02080b403a0119601ec0d603c01800b4019f808003e81e80a004d02500f005a01d0065e02e812408a02000ec07503901900a804901c009404401500900123811a03e810407402d00f00740280110054a80d403a01700ac04400a8d016807401e00d80480151c02a810405a01d008cb80dc03e01800bc04c00e,0xf990f810f5c0f2a0f120ee00ebb0ea30e7e0e4c0e340e1c0df70dc50dad0d950d7d0d650d4d0d0e0ce90cb70c920c6d0c2e0bef0bbd0b980b730b4e0b290b040adf0aad0a7b0a630a3109ff09e909d309bd09a70943091e08ad080807d60767070e06b705f8053904ca0481044203eb0394033d02b301da014f00f800a100570000)) else (if page < 17 then (0x28e022009002800c00495808802400a00300124e022009002800c00487808802400a0030012fa0e603b01b80d0067023009afa0da03d01780b805b025006ac20da03d01780b805b025006a3a0da03d01780b805b025006a3e0da03d01780b805b025006a5a0d603b01780b0057023005a5a0cc03601700a004d0250032e20cc03601700a004d0250032fa0cc03601700a004d0250032c20cc03601700a004d0250032f20cc03601700a004d02500329e0cc03601700a004d02500326e0cc03601700a004d02500323a0cc03601700a004d0250032fe0cc03601700a004d02500325e0cc03601700a004d0250032220cc03601700a004d02500323e0cc03601700a004d0250032220c803401600a00490230022d415fc13801cb4c09c00e5aa2c082600316a0afe09800c5a604c0062c00248114086009002800c004b005550490240024010afc09204800480215f8aaa09200957e2aa8240021da8e7e0f207801c80e1d041e40f003901c3b51d041e4072ed073f07901cba183c80e5d0c1e0070e060ea07303900d406603274238b83a81cc06a03374238183a81c806a03274038b83a80d5d08e060e607201980c9d00e2e0e60335d22d48288045740b4e0a201176b07f01fbb583f00f9da8e87d00e060e403273e38bec506d03580b4056ddc6c506b015b5883681a805a02a6ee35883500a9bb81b40d602d015b7603580adbb0d8b9cc1980c802601234e19cc190048d380cc0640130091a68190048d34673,0x10fe10b4106a10200fd60f720f0e0eaa0e460de20d7e0d1a0cb60c520bee0b8a0b260ac20a5e09fa0996093208ce086a0838081307e107af078a072406d806990667063505e905aa05780546052104fc04a30457040b03d9038d035b032902f702d202ad02950263024b020c01da019b0169012a010500ed00ae007c003d00180000) else (if page < 18 then (0x1c5c1e40cf06082f81600a305081c80e0060017007bc419e0be05802bc1540a60175f828011e07f02000fe06e02f015808203c018008804001f00e804801c0098003941a00b00384001fc0f2050013c0820300168074023c0039019009e02200900129c12e03901b80c805e028013c09404101f00c005e02d011004801c00a0026102f01540a004101680740232e09601f00e407003201680ac054027813007c03c01800bc05a02200900380180048f017807c02000f805801d55025c06e027810407603001780b4009d00e2e0a3ddc6c506d035a000fe07e83c81d80ea06a81eafc17009603f810007f03e01c80d406402f01680a804f026012007803a01800b404401100780325806b01e00c005a0240064b023807f02d010407e030016808003c01d00600169c12c06701fc0e406402f01680a80500278130078030016804801c00ce8470307201a80cc064e0033c09f7e0b683f818207f03901b80bc05a02c815008202b00f006c02400afe03f81f00c204f02080c005a01f00e804401dbb8d360d4032015009e04c024008802200f8883f81e007f03901c40cc06402b013c0820300168074022004b801fc0e20500278134082030016c700f807203201800b4056026012008202d00e80465806b02680f006002f0168033a01c5c0de04f017d5409701b80ce03e01800bc05a00e00255409704780dc05e02080c005e02000f8038009bc0a204fd386730260123b81bc0be05802bc14009f04700b803d2e03f813c08203001780b401c00b9701fc0dc04101800bc04c00ebf03f818207f03981b80bc0419604700f807003201800a803c01800b404001d00600165c07f037010406002f015003ba11c5c14606a0337203501980c805a02b0150044012e406a03301900a804c0240088009c80d4066032008802400a0030012de07203501980c8022b681c80d4066032008aba07203501980c8022ac81c80d4066032008a9607203501980c80229581c80d4066032008b901900b405602a01300900120027202d01580a8022009002800c004ba81c80b405602a004a9607202d01580a80129581c80b405602a004a4a07202d01580a80128d81c80b405602a004a2a07202d01580a80128481c80b405602a004af606402a0130090004bd808802400a0030012ee022009002800c004b6808802400a0030012be022009002800c004ac808802400a003001296022009002800c004,0x1b751ace1a6b1978193b18bd186617731711160415ad152d150814d61472133e12e71242115c111010ed10140f7d0ef00e240db30d0e0caa0c6b0beb0b510b300afe0a810a1009ac09480896083207f30784071506a6065c061205c8057e053404ea047b040c03c20378032e02e4029a0250020601bc0172012800de0094004a0000) else (0x74238185382000f207203801a80b004801f00e407003701ac0c805e028013c095fc0f2072030414207f03901c00c806102f013c08203001680740240110078012c008003901900c205e02a013c09802201000740240110078013f80fe07203701900c205e028013c09004101800b805a02200e804802200a0030012000fe079035018207f03901900c005e027810406002d00e80440093c09600ffe071028013c09a04101e00c005a02a0066082f81600a305082380c002e00f5d22aa828813c02200f004a000f107703b01c80d406782c00e1740aaa09e00f004aaa83c81c80d4067830417c0a2050827811c06002a00b804401e00900440130007f03c81a80c103f81c80c805e027810406002d00e804401c0048003f41e40f1072035019e0b005101c3a01c5c0d4066b601f00e006d03501900999201e40ee072033c17c0b001d00d805c02200f4001ca0cf05801c009f74013c02200f4700b604b01e008003a00cdda10007f03f01e40d4067830410207f03901c00c80600278130082030016807402200ee046ed06a03041440a10300150098048011007ba085f02000fc079034019e0b005102000f4072038016c07801d,0xd9b0c990b9a0ace09c208e908c8083f07cf0776070506c605d104f8047a044803f10357030d02db0284016800ce0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1175 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4497 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x400000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000010004001100100000000100000001000010054810400184000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4498 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4498 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4498 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4498 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4498 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4498 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4498 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4498 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4498 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4498 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4498 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4498 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4498 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4498 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4498 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4498 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4498 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4498 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 23, refAt (1152+i.val)<4498 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1175) : refAt i<4498 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he9_14 : i<896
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
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
    · by_cases he14_16 : i<1024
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4498, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1175) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4498, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1175
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7550001c224c00070003004fc067c013f0575004fc15dc013f059d004fc168c013f06f9004fc1cac013f0061004fc02a4013f00a5004fc2384013f08cd004fc1c74013f024d004fc1e9c013f0447004fc22c4013f0757004fc0a14013f07d5004fc1a6c013f014b004fc1c9c013f02e1004fc1ed4013f0373004fc0d84013f0493004fc1244013f06c1004fc1df40629000380058000e023a0003800a8000e0d7a0003803f8000e0866000380158000e0062000380558000e0eaa0003810e8000e00c6000380dd8000e0382000380e28000e013e000380018069608ee01a58144806960eae01a583a580696119e01a584688069603da08cc804fc002c013f007f004fc0474013f0763004fc1e0c013f07b5004fc1e74013f048b004fc1224013f015d044e4000e11ee0003800a8000e038e000380e28000e0382000380dd8000e0d7a000380058000e00fe000382198000e0056000380188000e00c6000383c18000e023a000380558000e0eaa000383b18000e11ea000382438000e0322000382b28000e06c2000381b98000e031a0003844d8000e112a000384498000e1122000380628000e032e000380c98000e12160003840d8000e10760003804f8000e113a000380d28000e113e00038001806be025e01af8142806be120a01af8477806be11fe091280d2c206c034b083b00d2c20e4034b056500d2c02ac034b083500d2c0274034b067300d2c23fc034b08cb04164027608b2009d8387802761226009d848d80276103e009d823980276036608568001c206c0007083b0001c20e40007000b0001c0474000700ab0001c1d540007007f0001c018c000707630001c1e0c0007025b0001c08f4000708350001c1124000704570001c000c013b0769004ec00dc013b082d004ec17bc013b078f004ec2384013b0829004ec19bc013b03e1004ec244c013b091b004ec1dec013b081f004ec11cc013b046f004ec0efc013b00a7004ec095c013b0853004ec1f64013b009d00d2c08d4034b023300d2c1e2c0f11009f808e8027e0eaa009f83b18027e11ea009f82438027e0322009f81b98027e1216009f840d8027e1076009f841c8027e0aca009f81b08027e106a009f82248027e0876009f845e8027e11fe009f83878027e1226009f848d8027e103e009f82398027e014e009f804f806960b1201a584168069600b601a5801b80696036601a583b48069608ae089e80c8c06340323056300c8c1f5c0323071d00c8c0b84032307bd00c8c24240323080100c8c1f94032307bb00c8c1fe40fd9018d8406806360c9e07d2801bc0f74006f03cf048d400ae031a002b80c8800ae091207b4800ac0474002b000b000ac1124002b007f000ac10ec002b0433000ac00ac002b0487000ac0054006f0567001bc15cc006f0575001bc15ac006f0569001bc15dc006f05a3001bc169c006f06d9001bc00dc034b006300d2c02ac034b01db00d2c0874034b027700d2c1cac034b006100d2c02a4034b00a500d2c2384034b05d900d2c067c034b01a500d7c11a4035f01a300d7c0a2c035f01b100d7c074c035f08d500d7c1d84035f090f00d7c22a4035f06f3046b4069600fe01a5800580696005601a5824380696002a01a5836c80696086601a582b980696006e01a5803180696015601a582ba80696023a01a5839580696087601a58030806960bb201a580cf806960aee01a584708069604ee01a5810e80696033a01a582d3806960b4601a582b4806960ad601a5847b8069606e601a580d2806be11ba01af80d7807ce051201f38101807ce0eae01f383a5807ce04de01f383c9807ce0c0608a680d7c15d4035f043b00d7c0474035f006100d7c1764035f019f00d7c15dc035f044900d7c0294035f047300d7c2384035f06f900d7c202c035f05a700d7c22dc035f090b00d7c0a14035f024d00d7c1efc035f027100d7c11d4035f06f300d7c246c035f06cd04884069600fe01a58005806960db201a58219806960ae601a5801b8069600c601a58055806960aea01a5808e806960e5601a5821d8069600c201a582ec80696033e01a582bb80696089201a580528069604ee01a582d380696034a01af8461806be116e01af8142806be049a027080cfc04b411bd002b808e800ae0016002b803f800ae0866002b8246800ae0f5e002b83d8800ae0d5a002b846c800ae0912002b80b6800ae02f6002b80c5800ae0062002b8031800ae0156002b80ce800ae0f06002b83b182372002b011d000ac002c002b007f000ac10cc002b0915000ac00ac002b06cf000ac004c002b001500cfc2494033f046900cfc0a2c033f08f100cfc067c035f047700d7c06bc03e705c900f9c15c403e7076300f9c018c03e7027900f9c02b403e701dd00f9c087c03e706a700f9c1cfc03e701d300f9c233c03e7071700f9c1d9403e705ad00f9c07cc11c501af8015806be11e201af8145806be08d201af800a806be002601af8367806be023a01af8005806be00fe01af8219806be035e03ad82ca80eb60bee03ad83aa80eb6124203ad805580eb604fa03ad80f080eb60d4e03ad80ea80eb60e7e03ad80e980eb60eca03ad80d680eb60b5a03ad844f80eb6111a03ad82e780eb60f5203ad823e8092a035f002b00d7c23c4035f028b00d7c006c035f001500d7c004c035f06cf00d7c002c035f007f00d7c10cc035f092700d7c1664035f092900d7c076c035f022900d7c1a9c035f05af03a54067e124a019f82348067e122a019f80158067e11ee019f81b98067e0866019f80cf806be0c7a01af8320806be11f201af848580eb2033f091500cfc00ac033f092500cfc23c4033f028b00cfc11a4033f092300cfc0054033f001300cfc1b3c033f08f700cfc0dcc033f083500cfc0474033f000b00cfc01fc033f043300cfc24ac033f05c900cfc15c4033f076300cfc018c033f027900cfc02b4033f019f00d7c0774035f021f00d7c1a9c035f01d500d7c1cfc035f01d300d7c1d94035f01af0469c16b411a707ab0469c234c125b08e30496c24b40ac5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14d007cc1c1401f300f9007dc03ec025b088f0003402a60b4a00a982d0802a60b3600a982f6802a608d600a98486802a60f7600a98460802a60abe00a98408802a6102600a983ea802a60caa00a98170802a60ece00a98275802a609da00a98157802a605de0312804fc1dec013f026f004fc1c14013f022f004fc2434013f07d9004fc1eec013f03c3004fc0efc013f0809004fc00dc105d001580968005611da0015847d800560bae026e8001c23dc0007011d0001c002c000704490001c01fc0007043b0001c10cc000700150001c1c6c000701c70001c1af4000701c50001c0704000701bb0001c00ac000700310001c053c000700630001c02ac000700c50001c09dc000707830001c1d8c0007) (ReplayFast.packedGroup 2 0x2a60b4a00a98392802a60f7a00a98405802a60bfe00a982fe802a60bd200a982f3802a60b4200a982cd802a60bda00a98235802a6120600a982b2802a6122200a9841c802a6107600a98387802a6122600a98054803ee103e00fb81228095a01f3042b007cc049c01f3))))
def a0 : List (Nat × Nat) := [(1,0x10007f03c81a807f039019009e04101800b403a011), (10,0x2fc14008f03f810007f037017808203c018008804001f00e804801c009), (21,0x17c0a204f), (27,0x10007883ac1c80d40678334160070), (78,0x3b584442000f207883901a80cf05802880e0050026812803a00c), (79,0xed674238b85f82000fe07903c41dc0e406a033c17c0b004001fc0e006e03501980bc057027813009003e01d00b804401e), (84,0x2f8100079035019e0c105f02c01440a104502000fe07203801940c005a01e00d805c01e), (124,0xbf05001fc08003f81c80dc05a02a013c09004101e00dc060020009002400c004), (198,0x1bb00b4056), (200,0xe040d406082840c005a02b015004401e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9848e802a609ae00a9832b802a60fd600a9801d802a60cc200a983fa802a607e603f8804fc1ea4013f0479004fc09c4013f0127004fc04cc013f0231004fc11ec04710041823080106008201aa8030c047400c3000b0030c01fc00c3043b0030c1cac00c305d900304024611160091803f8024608d200918145802460eca0091839f8024603a6009180ea80246035a0091844e802460b9e009183d48024608fa024a8016c1694005b05ed0016c11ac005b091f0016c245c005b02e10016c156c005b052f0016c1de4005b070f0016c1b44005b03130016c1dec005b0679033a4000611ee000181b08000606e6000181b48000606de000180058000600fe0001808e800060006000183a080006015a000183b180006086600018055800060d4e000182d2800060e4a000183de800061016000180758000604fa00018057800060c02000182ff800060bd2000182f3800060b42000182cd800060b52000182f68000608d60001841a8000608920001821d8000608b60001801680006034600018461800060002009183da80246091600918244802460d32009180ae80246011e009180488027e08c6009f83c88027e0f52009f823c8027e0152009f81388027e050e009f80a18027e050a009f80768027e1206009f804f8038e0aca00e382168038e0c3e00e384888038e0d5600e384448038e0cae00e3841c8038e107600e384208038e046200e381be8038e070a00e383308038e0e6200e3840f8038e0fba00e382278038e0ed200e383e38038e105e00e381fc8038e104600e381ea8038e0aba00e381f98038e0fca00e381f68038e0ffe00e383f78038e01ca00e383a98038e0fda00e383408038e0d0600e38071803e6067207fa8076c139c01db02e1028d4027e0912009f82458027e0b4a009f83928027e0f7a009f84058027e0bd2009f82f38027e0b42009f82cd8027e0bda009f84818027e0aca009f84888027e1076009f804f803b60faa00ed8269803b6102a00ed81c381d9a015304890054c122c015303610054c0dcc0153036f0054c1694015307250054c1ef40153080b0054c17a4015305e70054c16840153059b0054c16a4015305ed0054c11ac015308350054c04ac015301270054c03b4015309030054c02a401f30565007cc10b401f3061f007cc244401f306ab007cc195c01f3083b007cc210401f3037d007cc0e1401f307dd007cc1da401f307c7007cc20bc01f30823007cc157401f303cf007cc1f9401f307ff007cc0fb401f303df03fb403b60c6a00ed831c803b6065e05008054c1694015307250054c1ef40153080b0054c17a4015305e70054c16840153059b0054c17b4015309030054c1594015309110054c20ec0153009f0054c14bc015304d30054c13cc015305350054c1d9c015302ef0054c0aec0659009f82d08027e08d6009f81708027e0dea079a8048c1694012305a10048c16a4012305ed0048c11ac012307970048c2274012302e10048c10b4012306f50048c13d4012304e703cd4023e0f5a008f800a8023e0092089c8000c068c0003000b0000c01fc000304330000c0474000300030000c1d04000300ab0000c1a9c0003002d0000c23dc000303730000c098c000300ad0000c02bc000305ff0000c17f4000300010047c1e44011f00150047c023c0123047f0048c0a1404ad0015802681eb2000301a30000c23dc000303730000c002c0003007f0000c0474000300030000c1d04000300ad0000c1d8c000304330000c02ac000306a70000c09f4000300af0000c17a4000305a50000c16a4000305ed0000c0004002b012f000ac0a14002b00150047c023c012304e70048c0b840a35008f82d28023e0e4a008f83de8023e1016008f82f48023e0bce008f82d08023e0b36008f82f68023e08d6008f84818023e0aca008f84888023e1072008f841d8023e1226081e800ac230c002b002d000ac01fc002b07ad000ac23b4002b004b000ac0124002b0579000ac2274002b088b000ac175c002b07a9000ac11f4049500018461800060346000180058000600fe0001821980006023a00018001800060e8200018055800060d4e000180168000611ee000181b08000606e600018056800060ec6000181318000604fa000180658000602a600018057800060bce000182d4800060bda0001800a8000601f6000180478000600020091831a802460c6e0091828e8024611fa04fc8000c17b4000305a90000c179c000301530000c032c0003027d0000c00b4000308c30000c023c0003018f0000c068c0003045b0000c0dcc000305a50000c1c94000307bd0000c202c000302630000c17fc000305fd0000c17a4000305a10000c166c0003046b0000c240c000305650000c2444000308390000c20ec0003070f0000c244c0003081f0000c095c0003024f0000c0914000304650000c024400030001004fc15e4013f009f0054c1e5c015302e10054c0ba409ad009f82f38027e0bd2009f84888027e1076009f841c8027e06c2009f81b98027e04c6009f813e8027e0b4a009f82d08027e0b36009f82f68027e08d6009f841a8027e08be009f804f802a6024e00a98136802a6015200ed8486803b610da00ed830f803b60f7600ed8230803b6118200ed82af803b6102200ed83ea803b60e2a03bc8048c179c012305e90048c16840123059b0048c068c012305ed0048c1694012307250048c1ef40123080b0048c240c012305650048c2444012308390048c0dcc0123046b0048c20ec012309130048c207c012305ff0048c17f4012302570048c09140123070f0048c230c012303610048c16a4012306ab0048c03e4012300a90048c2434012307bb0048c23040123055f0048c2044012307d50048c0b84012304eb0048c0aac122d008f80958023e1176008f81378023e029a008f82228023e0af6008f80488023e01da008f843d8023a01f70361007dc0dcc01f705a5007dc166c01f705a9007dc15b401f7042d007dc22f401f700f90054c02a401f70635007dc18dc01f7051d007dc23f409f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1e10000c08fc000301a10000c09f4000305ff0000c17ec000305e90000c179c000305a10000c166c000305a90000c17b4000308350000c0004002700310009c1cb40027072f0009c10c4002706cf0009c0064002700130016c006c005b09230016c220c005b08890016c0244005b091f0016c00b4008309030020c1ed4008301990020c15940083048b0020c1a64008309110020c2274008308390020c20ec008304630020c1e44008307a90020c11e4008300610020c0104013f009f0054c0a1c015302850054c1cc40153081f0054c02a401c707d50071c14bc01c704d30071c239c01c706b30071c0e1c01c7082f0071c1d9c01c703050071c0f7c062900a982f6802a605c200a98174802a60dea) (ReplayFast.packedGroup 2 0x33048d000cc1ec4003306ad000cc12240033018b03504004e05120013810181c0a000308f70000c0d84000303730000c0dbc0003000b0000c01fc0003011d0000c000c000307410000c02b4000307630000c10cc000300ab0000c1a9c000305a50000c1c94000307bd0000c202c0003))))
def a1 : List (Nat × Nat) := [(0,0x4001fc0f206a03040fe072038017809e04101800b403a011), (9,0x5c00fe071032813c082030), (10,0x11e03f816c09e04100f807402200e), (12,0x70022004f018008002200c), (48,0x4700b60410168074028011), (71,0x4780fe07202b015009e041011007c03a012008803800c004)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12383f28048e0fc2012383ef8048e0c42012382d08048e0b46012383268048e0c86012382448048e0916012384068048e101e012383df8048e0b8e012382e48048e02e2012380b78048e106a012384238048e02c208b2807cc049c01f30835007cc17c401f305f50418403b601c600ed8054803b6091200ed8245803b6070600ed8376803b60c7600ed831f803b60c9200ed8321803b6091e00ed8076803e60cea00f983108191201db067303bb4038e090e009e8054c1214013f048d004fc1ebc013f07b1004fc122c013f0489004fc03b4013f009f0054c1a6c015306990054c1bdc0153016d0054c05ec0153017d0054c05fc0153015d00714027e01da009f82468027e0912009f82458027e0f62009f83d78027e01f2009f804f802a60cc600a98332802a60d3a00a98096802a60dce00a98352802a6071e00a9836e802a6086a00a9826a802a6097a00a98351802a60dde00a9841a802a60d2e00a982b1802a60aca00a98091802a60f4a00a980ab802a602aa00a98417802a603020816804fc03e4013f00ed004fc1234013f0489004fc122c013f07b1004fc1ebc013f009f0054c1bec015300a90097c19bc025f06730097c1104025f050b0097c1434025f05070097c1254025f04b90097c20d4025f07cf0097c049c025f080b0097c158c025f07bf0097c2044025f01230097c1f34025f07ab0097c055c025f01550097c22cc025f0181038e403e601da00f983d8803e60f5e00f98246803e60c8600f98323803e60c9200f9831f803e60c7600f9822e803e6025e00f98376803e6072600f9836e803e60cea00f98099803e6029600f9841a803e60b8e00f982e1803e60bd600f982f8803e60bea00f98407803e6106205628076c1ec401db07af0076c123401db06670076c194401db06530076c192c01db066d0076c19c401db00ed007cc1a6c01f30699007cc1bdc01f3016d007cc05ec01f3017d007cc203c01f307ab007cc205c01f30563007cc1ef401f305a50418403b601da00f98338803e60cda00f98325803e60ca600f98328803e60cce00f98246803e6091200f98245803e60f6200f983d7803e60a7e00f982a1803e601f2014f83e78053e01f6014f839a8053e0f9a014f82b18053e0f56014f80ab8053e02aa014f84188053e030208168071c038c029f064700a7c1924029f063f00a7c18ec029f081700a7c2014029f056102af4052e0296014f82cd8053e0bce014f82f48053e100a014f84598053e0abe014f82b28053e0ac2014f82b18239a0297048d00a5c12240297048b00a5c1ec4029707af00a5c049c0297056300a5c239c0297056100a5c157c0297080500a5c055c0297015500a5c20340297080f00a5c1efc029701810459404ce0f62013383d7804ce0b42013380bb804ce02e6013380998052e0b86014b82f88052e101e014b84188158a026705a10099c1ec4026707af0099c05cc026707d30099c1efc026706750099c1104026708350099c048c026701270099c1714026705630407404be0e46012f831d804be0c7e012f8324804be0c8e012f8321804be091a012f8244804be0916012f83d8804be0f5e012f83e5804be0a82012f829e804be0f9a012f841a804be0ac2012f8473804be0ac6012f8097804ce100a013380ab804ce02aa0133846d804ce030208168097c1924025f06470097c239c025f05630097c190c025f048d0097c1224025f07b10097c1ebc025f01770097c05cc025f08db0097c1aa4102d012d8334804b60cca012d8331804b60c82012d831e804b6091a012d8244804b60916012d837d804b60f96012d829d804b60932012d8264804b60a8a012d8284804b60d2a012d841a804b60f76012d83fc804b60fda012d83f2804b61046012d83ee804b61082012d8096804be0f4a012f83e4804be02b2012f80aa804be0f9a012f83dc804be070e07d08096c1664025b01230096c200c025b05650096c1f34025b056304084049e105a012782f7820a20247048d0091c12240247048b0091c1ec4024707af0091c05e4024701770091c05cc0247082f0091c0584024706a9044e403ee0c9600fb8329803ee0ca200fb83e8803ee0b820812807cc194c01f30651007cc03b401f3064b007cc14fc01f307cf007cc239c01f30563007cc150c01f30671007cc19b401f30667007cc123401f30489007cc1ec401f307af007cc05dc01f30173007cc20c401f306a9040b403b60c9600ed8333803b6091a00ed8244803b6091600ed83d8803b60f5e00ed81c4803b606f607688075c0b8c0dc500e5832f803960cb600e58254803960a4600e5826f80396054200e5817180396068a02cc8071c038c01cb06630072c199401cb046b0072c1a7401cb07a50072c1c7401cb055f0072c158c01cb05650072c20bc01cb08350072c17e401cb05bd0072c126c0e5100e38071803960bda00e582d4803960bd600e582d280396113a00e5821a80396097600a88071c1eac01c700e30072c17e401cb05bd0072c172c01cb07bd0072c1e8c01cb07070072c125c015100e380c68038e0f7e00e3841a8038e0d6a00e3846d8038e116600e382b18038e015200e3838e8038e0dfa07bc8054c1234015304890054c122c015307b10054c1ebc015300a90071c1da401c7038d0071c0e2c01c706750071c0e140cad00a98246802a6091200a98245802a60f5e00a981be802a6070200a981bf802a60cae00a983b3802a6072a0674804fc1ec4013f07af004fc1234013f06e7004fc0e3c013f06ff032b4024611fa07f08020c1fe40083043d0020c23b4008300710020c048c008301290020c0124008307c50020c1fc4008307b70020c0c04008302ab0020c1b2c0629002d82e4800b60b7e002d82e2800b60f4207bc800cc206c00330563000cc1ef4003308af000cc202c00330815000cc11c4003307bf000cc0e140d25000b83f88002e0efa03148000c04740003000b0000c01fc000300030000c1d04000300ab0000c088c000300130000c0064000304870000c0004005b06bd0016c00ac0d41) (ReplayFast.packedGroup 3 0x2ed0097c011c025f00fd0261404b60152012d821d804b60b1e012d82c5804b6074e012d81d4804b60faa012d8266804b60102012d8149804b600be012d810f8086a024704890091c122c024703830091c1bb4024705990091c1684024705a30091c19340247063b0091c1924024706470091c190c024706750091c1884024700f90091c158c024708e70091c15840247055f0091c201c024707bb0091c1fe4024707ed0091c1f94024707e10091c1f7c024701230096c1704025b05c30096c1714025b06a90096c057c025b07d30096c20d4025b08470096c1efc025b017504594048e0c76012382cc8048e0c92012383238048e11ce012382b08048e0abe012384038048e0f76012383fc8048e0fda))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x65832f801960cb6006582608019605fe0065814e8019600ca012f825a804be05c6012f81a280b3200cb00e30032c02a400cb049d0032c130400cb031d0032c163400cb058f0032c162c00cb063b0032c10ec00cb012d0032c0ad400cb02b30032c10ac00cb043f0032c0a5c00cb03690032c017c00cb04b30032c1dd400cb030f0032c0194025f) (ReplayFast.packedGroup 0 0x658071801960c9a00658339801960ece0065824e801960546))))
def a2 : List (Nat × Nat) := [(0,0x8003f81e40d403f81c809e04101800b403a011), (5,0x620077033c17c0b0055028812402e), (12,0x1d00d360e406a031c0e406603201580a804c024011c044004), (22,0x1a6c1fc0f206a01f80c8013), (32,0x6482aa04781e40e406782f81600a202f010404001f00e805801c004), (50,0xdde0eb06a833c10c06e03601a00b8050016004c02000c), (72,0x31003c419e0be05802a814c02e), (79,0x1c0), (84,0x40), (113,0xc0), (114,0x35419c0c102700b0038010), (117,0x1a00c1056827412208e), (118,0x1c7079035419e0cb), (124,0xe060f207503981c8064), (125,0x1ac41e6054), (145,0x71c1e40ea06a833c09a04b), (147,0xe8470307503981c8064), (150,0x6ef06a834419e09103701b00d005c028007402600c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65f00aac196c02ab062700aac18bc0281015380548054e01c60153823b8054e01b60153825a8054e0286015383398054e0c9a015380a98055606c2015581728055605b601558005805560faa0155825b8055602660155800b8055603b606a080a9c038c02a700a900a9c11dc02a704b500a9c050c02a7059100a9c163c02a7067300a9c193402a7012f00a9c052c02a7045300a9c0d7c02a7033f00a9c04cc02a7000b00a9c131c02a701e700a9c048402a7009900854053e096a014f80a18053e0e8e014f81cb802c20287065f00a1c196c0287063100a1c18ac028300e300a0c0b44028302d30167402c601c600b18054802c6096a00b18326802c60162014181b08050605b60141800580506096e0141800b8050602520141835080506018a07808058c038c016300a90058c12d4016305710058c19340163012f0058c0d7c0163033f0058c002c016300b100a0c131c028306a100a0c0484028300c503c0404be0cbe012f832d804be0d6e012f831480b32016307ed0058c1f940163000b0058c005c016309090058c0b0c05ad000780548001e0b72000782d98001e0b6e000782da8001e0f66000780918001e0c8e000783248001e101e000783218001e0b42000782b18001e10360007831d8001e0b320007840b8001e0ac2000782af8001e100e000783dd8001e0ff20007822e8001e0912000782458001e0706000783268001e0ce6000783b38001e085a000782388001e01da000782d88001e1132000783768001e106a000784148001e0c0a000783048001e019e000783058001e0c1a000782c78001e0b16000780e78001e030a000780c18001e08760007803f8001e00be0007810f8001e000e00b18260802c60162012f8266804be01c202188058c02a4016300e30058c1ecc016304890058c122c016303830058c1934016306730058c1d9c016302ff0058c162c0163043b0058c163c0163007f0058c017c016301dd0058c03cc016302790058c018c016304330058c20e4016304710058c03b4016306430058c11dc0163031f0058c1c3c016303d10058c0f2c0163047d0058c04bc016300310058c10c4016300b100a0c053c0283037701f6402c6086200b182b7802c60c8e00b18324802c6101e00b18339802c60c9a00b183d9802c6091600b181cb802c6074a00b183ea802c6025a00b1805881aba025f00a90097c038c025f064d0097c0504025f00d30097c04d4025f06910097c1fc4025f000b0097c0d4c098900b18071802c60f6600b18244802c6091600b181c1802c60ece00b18216802c6012600b183f8802c6001600b18012802c606b600b180df82082012700a90049c005c012701c90049c12040127012b01394001e0152000780718001e0b160007821d8001e0b6a000782dc8001e0b1e000782d98001e0b6e000783d98001e0246000783218001e0b42000782b18001e1036000783fc8001e0912000783768001e106a000784148001e0c0a000783048001e019e0007803f8001e00be0007810f8001e00c6000782198001e0ae2000783f68001e0fca000782458001e0706000783268001e0ce6000783b38001e085a000780768001e0c7e000782248001e01b6000783a18001e023a0007806e8001e0eda0007839b8001e08620007841d8001e088e000783878001e0532000780038024e06e6009381b08024e00160093800b8024e0132009384848024e058e07c48003c02a4000f00e30003c16cc000f05b90003c16dc000f05b50003c1ecc000f01230003c190c000f05a10003c158c000f081b0003c1224000f06ed0003c20d4000f08290003c1814000f06090003c033c000f007f0003c162c000f043b0003c163c000f005f0003c018c000f04330003c036c000f002f0003c10ac000f021f0003c0374000f083b0003c197c000f06590003c001c0127036d0049c0c8c012704bf0049c0014012702c102594001e0152000783d98001e0246000783398001e0c86000782d08001e0ac60007840d8001e0b66000782db8001e0912000783768001e106a000784148001e0c0a000783048001e0b160007821d8001e0b6a000782dc8001e0b1e000780678001e00fe0007802f8001e043e0007806e8001e1076000783878001e08920007808e8001e01b60007839b8001e088e000780318001e0e86000782188001e015a000780528001e0866000780178001e03ba000780798001e02a2000783058001e0c1a000782b78001e1072000783268001e0916000780a78001e072e000781d28001e0faa000780968001e03a2000780038024e029a0093822a8024e0162000a8003c10ac000f05990003c168c000f00930003c0114000d012d8054804b601c6012d82c8804b60906012d8145804b60272012d80a1804b6051e012d8410804b60d62012d840f804b6098a012d81ab81b5a019f00a90067c038c019f07b30067c1224019f048b0067c0e0c019f064d0067c19cc019f07670067c197c019f065b0067c1274019f02a30067c0194019f04490067c04b4019f04b50067c0b8c019f029b0067c0b34019f02d10067c114c019f035f0067c0d9c019f033f0067c18c4019f02b30067c131c019f03990067c0ea4019f000b0067c1334019f00cf0097c0264025f00dd0097c088c014d012d8054804b601c6012d83d9804b60912012d8245804b60706012d8032804b60c9a012d8339804b60ece012d824e804b60546012d82c7804b60b16012d841c804b601da012d8321804b60876012d8096804be023a012f802c804be03ba012f810f804be025e0153806e8054e1076015380a78054e0e1e0153821f8054e05d6015381d18054e0faa01538233804ca01bb00a9006ec11dc01bb00dd010c4053e0152014f841c8053e0ce6014f83d98053e01da014f83218053e1076014f83878053e0746014f82338053e0296014f8040804ca029700e300a5c19640297065b00a5c132c0297042901db404ce015201338357804ce090601338147804ce07da013381e68207a025f00e30097c1134025f03250097c08640999) (ReplayFast.packedGroup 3 0x14f81618053e0f8a014f81a780b5a016300a90058c038c016300db0058c12d4016300830058c050c0163064d0058c02c4029f012f00a7c0d84029f02db00a7c002c029f0017025b402c6015200b18071802c6089200b18326802c608a600b181af802c6067e00b18053802c6001600b1804c8131a00f704b5003dc020c00f707ed003dc1f9400f70673003dc190c00f70477003dc1c3c00f7007b00584020e01c6008380548020e06e6008381b3804ba00f700a9003dc038c00f704b5003dc15c400f7065b003dc10fc00f70083003dc01ec029f012f00a7c132c029f090900a7c0dac0eb500b18054802c601b600b1825a802c602aa00b180a1802c60ce600b180a7802c60162015382338054a02ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x22300a7c053c02a706a100a9c10fc02a7013700a9c04bc02a7078100a9c0d7c02a706b903f84053e0152014f80718053e01b6014f825a8053e02aa014f82b88053e0ff2014f83f68053e0fca014f83398053e0c86014f80588053e0dd2014f81f38053e073e014f84108053e0fe2014f80958053e002e014f805e8053e1212014f804c8053e05b6) (ReplayFast.packedGroup 1 0xf700e3003dc02a400f704b5003dc020c00f70155003dc1fe400f700db003dc01ec029f04cd00a7c0374029f021d00a7c0894029f))))
def a3 : List (Nat × Nat) := [(3,0x1e40d506781c80b4056027013409601d), (61,0x3b59bbcc900f2075835419e0c704581b80d806802e014005a02600e004c02200c), (65,0xd5058827411601c), (73,0x2fc15e06f02000f4076037017c0b405602700bc02200f), (88,0xc4012c077035419e0a204581b005a01c009804401e00c), (103,0x74137798801e40eb06a833c0e406e03601a00b8050027004c02000c), (110,0x5c00e206e03601a00a002d), (150,0x1dac26c0eb06f035419e08103b018404c013), (151,0x1aa0bc050027411601c), (153,0x76b0b003c41dc0eb06802c00e006102f01700a0020), (160,0x1b809d04d025011801c), (161,0xd5055827411601c), (165,0x1e20d506802800c0013), (170,0xd504e823c11601c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe18410803860a9a00e1829680386025600e1806a80386051200e183c08038604fe0272803dc02a400f700e3003dc1ecc00f70489003dc122c00f70383003dc193400f70673003dc1d9c00f704ad003dc0a8c00f7081d003dc10b400f700d7003dc01ec01c305290070c0bfc01c3031d0070c0a7401c302990070c10e401c300e100a4c03540293083300a4c0ea4029303d100a4c0acc0293037701f64038601c600e1825680386054600e1801c80386019200e181128038600aa00e181d180386056600e1823380386087e00e1816f8038600e204ee806bc038c01af0673006bc14b401af0305006bc0c6401af00e3006bc02a401af052d006bc10ec01af064d006bc035c01c3000b0070c0d3401c300f30070c0d6401c305390070c13bc01c300790378401ee01c6007b8054801ee023a007b8224801ee0546007b830a801ee0b96007b830b801ee085a007b8066801ee0072007b8064801ee018e007b8065801ee044a007b813f801ee014e007b804c801ee00aa007b81d1801ee08ce007b803d80386026e00e180a48038600f200e1813a8038609de00e181d88208200f7043b003dc057400f7005b003dc23b40f090055805480156074e005581d4801560faa005582a68015605260216801cc02a4007300e3001cc0a8c00730781001cc22ec00730455001cc048400730129001cc208400730539001cc13bc007302c7001cc0b7c007303b1016b400d601c600358054800d6103a003583d9800d6091200358245800d6070600358326800d60ce6003583b3800d60cbe0035832d800d608660035803d800d609c2003580a1800d601060035801a800e60066003980a9800e600ea00398055800e6018a00398078800e608ea0039806b800e600720055829480156068a0055814f80156025e005580a080156087e0055816d801560872005582778015602520072801cc038c0073044b001cc138400730055001cc02fc007300390070c026401c3043f0070c14e401c3033f0097401560152005580718015608920055809880156016600a6801cc038c0073044b001cc1384007305cb001cc10b4007300bf001cc026400730539001cc0cfc007302c5001cc04bc00730055001cc0b6c007300730277400d6015200358219800d60c860035801c800d601c200358069800d6006a015984198056601e2015983878035a02a704e100a9c020c02a7014300a9c10cc02a7067300a9c190c02a7003300a9c031402a700f100a9c054c02b3052d00acc1b2c01ad015380548054e01c6015382708054e0286015383c08054e11760153822a8054e0242015384108054e0a720153819f8054e058a0153820180cda00f700a9003dc038c00f70433003dc1ecc00f70489003dc122c00f70383003dc193400f70673003dc1d9c00f700ed003dc01fc00f70035003dc01d400f70063003dc02ac00f700c5003dc03c400f7010f003dc01ec02a7047500a9c054c02b3052900acc0bfc02b3015900b7c14b402df0317006b405660152015983d98056609120159824580566070601598326805660ce6015983b3805660a520159817f8056608ea0159803f80566087601598219805660be2015982e5805660bf20159830b80566085a015982388056601da015982258056601a6015980ab805660a9a01598102805661042015980ae80566017e015980ac805be0146016f8154805be0de204ee80aec038c02bb00a900aec10ec02bb013100aec048402bb012900aec1e1400b5015980548056601c6015982258056608760159830c805660bf20159830b805660c760159831f80566017e015980518056608a20159808c80566020e01598378805660872015982778056606ba015981d88056605ae015981d18056605c203aa80abc02a402af00e300abc112c02af047500abc11c402af065d00abc192402af065b00abc11dc02af03d100abc083c02af03cb00abc120402af012b00abc02fc02af00a300abc114402af040700abc11fc02af042300abc0d1c0811015380548054e01c60153823a8054e00fe0153821d8054e0866015382f88054e0f66015382448054e0916015381c18054e0c9a015383398054e0ece015382168054e08e20153831f8054e08920153806d8054e023a015383b68054e014e0153802d8054e088e0153821c8054e0532015383728054e0e8e015383be8054e0552015382968054e09de015380598054e0132015380358054e0a72015380a98055e0a9a015781028055e1042015781a88055e08060157819b8055e06d6041280a9c038c02a7047500a9c196402a7065b00a9c11dc02a7020f00a9c06fc02a707d500a9c10a40779007b8071801ee0bf2007b8216801ee08e2007b8339801ee0c86007b803d8054e0a520153817f8054e029e015382968054e0d960153818b8035a029f00a900a7c034c019d00d780718035e0c3200d7830a8035e0c9a00d782968035e001600d781a98035e08aa00d78077814ca019f00a90067c112c019f07810067c02ec019f01210051401ee0152007b803f801ee0876007b8219801ee085a007b8326801ee0c7e007b8224801ee01b6007b808e801ee0eda007b8053801ee00b6007b8223801ee0872007b814c801ee0efa007b8154801ee0a5a007b805b801ee025204ee8003c038c000f00a90003c18ec000f05990003c191c000f06490003c205c000f05610003c157c000f08070003c1eec000f07f90003c190c000f05a10003c203c000f05630003c206c000f07b30003c1224000f048b0003c0e0c000f064d0003c048c000f06730003c1d9c000f042d0003c11c4000f00ed0003c16c4000f05b50003c16dc000f05b30003c16e4000f06ed0003c1174000f08350003c2264000f08390003c20a4000f06050003c1824000f060d0003c033c000f0007003dc12d400f70143003dc020c00f7007b006bc130401af0345006bc0a7c01af012f006bc0c2c01af0361006bc0b6c01af067d006bc0f4401af000b006bc12dc01af04cd006bc035c029f001700a7c04a4029f021900a7c08940f01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6430070c14e401c300e100a4c15340293020500a4c20840293040300a4c0f2c029303d900a4c11fc0293041900a4c0d04081900e180718038608ea00e183d980386091200e1824580386070600e18326803860ce600e183b380386054600e182f880386085a00e18238803860c9200e1832c803860cb600e183238038608ee00e181d480386041e00e181d180386090200e182338038601c20149821e805260766014982348052608520149817580eda01c304670070c11dc01c3043b0070c172c01c304ef0070c1e1401c303af0070c016c01c307d50070c07740265007b8054801ee103a007b830a801ee0c2e007b8339801ee0f66007b8076801ee0c86007b803d803860dd200e183878038607ce) (ReplayFast.packedGroup 2 0xa9c02a402a7065900a9c196c02a7043f00a9c01e402a7008100a9c13bc02a707d500a9c0e9c02a703af01dd405260152014980668052608960149809080526013200be8070c02a401c300e30070c047401c304490070c11d401c304710070c197401c3063f0070c196c01c3))))
def a4 : List (Nat × Nat) := [(3,0xf206a833c0e405a02b013809a04b), (26,0xe866ef31005b825411a07903ac1aa0cf03981b00b805a028013804c0160088038018008), (28,0x3b584b81aa0cf048822c0e606e01800bc04c00e), (42,0x1bbc2e00d5068833c12207303701b00a0030), (61,0x74337798802340f2075835419e07303701b00b805a028013804c01d00b004001c00c), (103,0x9704a815406e03500c005e02c013008801c00a), (107,0xc400ee075835419e09104581cc0b802e013007402c00c), (112,0x3b59bbc2dc11a075835419e0ca05802a812207303781b00b805a028013807402f016808003a00c), (164,0x25c03b01780b404c00e), (167,0x9704a815406e03500bc058026011004401c00a), (169,0x1bbc1aa0cf04881cc04201d), (171,0x16e09704a81e40f107583541940ad05501e80de06602700c005e02c013008801c00a), (174,0x47023405c02d00fc05e02000e804801800a)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1758455805d6104e01758070805d6019e017580ab805d6107601758102805d61042017580b9805d602e2017580ee805d6120e01758098805d6023201758051802fa02e700e300b9c196402e7065b00b9c1f5c02e703a700b9c0bac02e703bb00b9c0ed4076d01718054805c6052606ae80b7c038c02df00a900b7c112c02df05c700b7c01fc02df00d300b7c1a8402df006300b7c031402df090700b7c04c402df011900b7c1c2c02df070d00b7c02fc02df08a10051405960152016582e380596106a016582f1805960b9201658321805960b42016583df805960912016582458059607060165832680596024601658339805960ece016582da805960b6e016582d9805960b7201658376805960b32016582d1805960c7601658324805960cb20165832d805960c8e0165806680596021a016580b2805be1046016f83ee805be1082016f8421805be0f72016f82c1805be02c2016f8414805be104e016f82b1805be1072016f8473805be0ac2016f82af805be100e016f83dd805be02de0171821f805c600f201718040805c61212017183eb805c6074e017181d780eea02df00e300b7c02a402df02a300b7c178c02df016500b7c033402df011d00b7c176c02df007b00b7c241c02df009900b7c01dc02df00c700b7c077402df07c500b7c05bc02e300b300b8c23b402e3090900b8c0b7c02e302c700b8c0d3c02e302d700b8c0ec402e303af00b8c208402e307d700b8c0a2c0d5d016f8054805be01c6016f8151805be118a016f83c0805be1176016f8484805be08aa016f8410805be05be016f8163805be076202d680b2c02a402cb00e300b2c033402cb011d00b2c112c02cb059500b2c1ce402cb007b00b2c032c02cb0137005f404360152010d808e804360876010d803f804360e3e010d803181d42020300e30080c02a4020307ed0080c1f940203043b0080c001c020305c70080c20d4020305e10080c178c020305c90080c190c020305a10080c191c0203080d0080c1efc020307b30080c12240203048b0080c0e0c0203064d0080c048c020306730080c1d9c0203042d0080c16d4020305b70080c16cc020305b90080c03b4020306ed0080c1664020305a30080c18ec020306490080c10c40203057f0080c1ee4020308410080c1f74020308230080c1654020305970080c17cc020308290080c209c020305ab0080c158c020308390080c0594020308e70080c15840203055f0080c201c020307bb0080c00d40203010d0080c1fc4020300270080c0094020306cb0080c0c14020300db0080c13dc020303170080c002c020304550080c0d34020305030080c040402df011103784036e015200db821d8036e089200db808e8036e01b607368086c038c021b00a90086c10b4021b00350086c19cc021b05c90086c1934021b08410086c1f74021b08230086c165c021b05950086c1ecc021b04890086c15fc021b04310086c1f84021b07df0086c10ec021b05e10086c178c021b06490086c01ec021b04f70086c0bfc021b00e10086c043402df084500b7c00a402df031d00b7c0a7402df043d00b7c0a6402df02cb00b7c0cf402df030b00b7c0f4402df03d300b7c144c02df081f00b7c0a3402df011f00b7c094c02df025f0483404360152010d8225804360bc2010d82f1804360b92010d806980436002e010d848c8043601ae010d805e8043608ea010d80b7804360232010d8086805c60222090680b7c038c02df00a900b7c0bfc02df05e100b7c1f1402df033d00b7c1b2402df02c700b7c0d3c02df081f00b7c0cdc02df011f00b7c100c02df090700b7c208402df025f00b7c0a1404a500e180548038601c600e182ed803860cba00e1832d80386018e00e180f180386120e00e1822980386027e00e1808f803860d5e00e1840f803860fae00e181e980386084a0408806bc02a401af00e3006bc0bfc01af0455006bc04ac01af0121006bc208401af07c5006bc100c01af033d006bc0b1c066d007b8054801ee0876007b8224801ee023a007b806681cda006b00a9001ac1ecc006b0489001ac15fc006b0431001ac01fc006b007900144001e0152000780718001e0f66000782448001e0916000781c18001e0c9a000780918001e0ce6000783b38001e085a000782388001e0b6a000782db8001e0b66000782dc8001e01da000783768001e0b32000782d08001e0b460007831d8001e0c92000783238001e0c860007840b8001e101e000782d88001e0ac2000782b18001e030e000780c48001e0422000782af8001e100e000783dd8001e0ff2000783f68001e000e0035830b800d60bf2003582e5800d60be20035830c800d6110200358414800d60afe003582c2800d60b06003582be800d6006a007b8256801ee0546007b803d8035e09c200d781718035e053600d780a18035e010600d780978035e056600d782298035e06be00d7819f8035e068a00d781cc8035e001600d7829c8035e022a07c0803dc02a400f707b3003dc122400f7048b003dc0e0c00f7064d003dc19cc00f70767003dc12b400f702a3003dc207400f7042d003dc03b400f7043b003dc01ec01af0475006bc035c01c301530070c038402df052900b7c0bfc02df029d00b7c0a6402df043900b7c056402df053900b7c1b2402df081f00b7c047c02df079f00b7c097c00b5015980548056608760159830c805660c2e015982288056602320159809080566020e015980888016a01c300a90070c038c01c304750070c186401c306170070c1ecc01c304890070c122c01c303830070c193401c306730070c1d9c01c304710070c197401c3063f0070c196c01c306430070c112401c3011d0070c045401c305390070c038402b3030700acc0d9c02b3037500acc0c9402b3054d00acc081402b3082100acc100c02b303cb00acc0f6402b3047f0206404560152011582288045602420115804c8045602920115808a8042201c301530070c1ecc01c304890070c122c01c303830070c193401c306730070c1d9c01c305390070c0c1c01c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5c90070c16d401c300ed0070c1bb401c306430070c05d401c305f30070c1c8401c304a10070c20a401c302a30070c0a7401c300e100bbc0a6402ef070d00bbc048402ef012900bbc140c02ef02c7048c405d601c601758054805d60f6601758244805d60b42017582dc805d60b6601758091805d608e201758245805d6070601758326805d60ce6017583b3805d6085a01758003805d6020201758323805d6101a017583f6805d60fca017580b2805d60f820175817f805d602de01758225805d60b8e0175841a805d60bc2017582ed805d60b9201758321805d60f7e017582da805d601da01758376805d60b4601758411805d60fba01758420805d61086017583dc805d602c201758414805d61142) (ReplayFast.packedGroup 2 0x70c02a401c307b30070c122401c305a10070c16e401c305b30070c048c01c304710070c122c01c303830070c193401c306730070c1d9c01c3042d0070c001c01c301010070c191c01c3080d0070c1fb401c307e50070c059401c307c10070c0bfc01c3016f0070c112c01c305c70070c20d401c3))))
def a5 : List (Nat × Nat) := [(3,0x79035419e05a02b013809a04b), (26,0x21c04e010807401e00a), (61,0x6c02e00bc05a02a010007403400c), (107,0x3b599201d60ad04f822c07e02f), (109,0x6c02e00b405402000e806802200c), (112,0xed6620079035419e0560270134096030017809804001d), (128,0x18801e40d5067815809c04d025809803a00f), (134,0x2e014006002d00e806802200e), (138,0x3d00f007603201780b404c00e), (172,0x39817007602f010007403400c), (178,0xdda5d00e383c81aa0cf02d813409602f016809803a00e), (183,0x2a80d406402d814009604701780b004c01d008803801800a), (184,0x5800e206102f01700a0020), (185,0x1c08dda0ff06a833c122060)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27900c1c1ea41041016f8219805be0876016f8216805be0c9a016f831f805be0c92016f8224805be01b6016f83b6805be0f0e016f814c805be08a202ca80b2c038c02cb00a900b2c168c02cb07b300b2c122402cb048b00b2c0e0c02cb064d00b2c048c02cb067300b2c1d9c02cb042d00b2c172402cb06ed00b2c168402cb064300b2c171c02cb083500b2c192402cb064700b2c18ec02cb059900b2c1fe402cb07bb00b2c201c02cb055f00b2c158402cb08e700b2c158c02cb082900b2c17cc02cb016100b2c21f402cb087900b2c1ee402cb017500b2c182402cb060500b2c206c02cb05b500b2c16dc02cb05b300b2c16e402cb07c700b2c157402cb07ff00b2c1fcc02cb07eb00b2c112c02cb016500b7c05bc0307013700c1c05140307007900c1c0204030700b700c1c24740307022500be405be0152016f8071805be0c76016f82cc805be0f8e016f82ae805be0ffe016f83f9805be0fd6016f8339805be0be6016f8412805be0fbe016f8304805be0b8e016f8321805be0b42016f8324805be0c8e016f83fc805be0f76016f8403805be0abe016f82b0805be11ce016f82b1805be1036016f841c805be0bb6016f82e4805be085a016f8238805be0b6a016f82db805be0b66016f82dc805be0c9a016f80c1805be0fce016f817f805be0302016f80b780626120e0189842280626018e018980ee80626063a0189806780626028e0189806a806260d5e0189841d806260faa018983878062607a20189821480626075203ec80c1c038c030700a900c1c112c0307060900c1c17cc030705db00c1c1724030705c700c1c0474030700cd00c1c241c030700c700c1c07740307021f00c1c1c2c0307013900c1c04a4030706af00c1c05f412390165807180596015201658225805960ffe016583f9805960fd60165833980596104a016583ef805960b8e0165841c805960876016582f1805960bb6016582e4805960f6601658244805960916016581c1805960c9a016583b380596085a016582388059601da016583248059608620165801a8059602ca018383f38060e05fe018380c08060e120e018380638060e03060189801480626108a0189821e8062602520189818e80626053a0189814c8062605960189822880626067a018980518062606160189805e8062607a20189806a820ea030700a900c1c19cc030700d300c1c005c0307017f048e4060601520181832e806060cb60181822980606023e0181808c80606103e018183fd8060607a6018182008102a02ff067300bfc190c02ff01dd00bfc087c02ff017d00bfc05c402ff017b00bfc1c3c1075017d8071805f60cb2017d832d805f60faa017d81d7805f605c2017d81dd805f60772017d81d2805f60906017d810b820ea02f700a900bdc20e402f7047100bdc05c402f706af00bdc20ec02f7028b00bdc0a3c02f703d100bdc208402f7081f00bdc0ff4079501798071805e601520179817f805e6089601798216805e608e2017983fd805e601460179819e805e6069e01798163805e6017a0179819b805e60256017982018208202cb00a900b2c038c02cb07ff00b2c1fcc02cb07eb00b2c19cc02cb082500b2c1f7c02cb05c700b2c20e402cb043b00b2c178c02cb05db00b2c172402cb064d00b2c18fc02cb064300b2c112402cb011d00b2c01ec02cb090700b2c111c02cb009900b2c077402cb021f00b2c1fec02cb00dd00b2c20ec02cb070f00b2c040402cb084500b2c0c9402cb03a900b2c04cc02cb07d500b2c0bac02cb04290363404060862010182168040608660101800b804060eda0101848e80406058e02988070c02a401c300e30070c001c01c305c70070c20d401c305c90070c191c01c3080d0070c1ecc01c304890070c122c01c303830070c193401c301230070c19cc01c307670070c10b401c304710070c1bb401c305990070c168401c305a30070c18ec01c306490070c190c01c307ed0070c1f9401c301010070c05d401c308290070c158c01c308e70070c158401c3055f0070c201c01c307bb0070c038402cb07f100b2c1b2c02cb030500b2c059402f3043f00bcc01fc02f3007900bcc020402f307d700bcc05dc02f304a100bcc138c02f30359036f4059601c601658054805960fe2016583f6805960fca016582ed805960b6a016582dc805960c9a016580b2805e60f820179818b805e600160179822a805e606b2017981a6805e60f8a017983ac805e609c6090880b2c02a402cb00e300b2c176c02cb05c900b2c171c02cb05b700b2c16cc02cb05b900b2c168402cb05a300b2c047402cb090700b2c01dc02cb006300b2c02b402cb074300b2c1ce402cb082300b2c22b402cb07dd00b2c160c02cb084300b2c1b7c02cb045500b2c0d6402cb08ed048440386015200e18071803860f6600e18376803860b4200e1832180386000e00e182e380386106a00e18326803860b4600e1824480386091600e181c180386024600e18339803860b9200e183f6803860fca00e180ba80386105200e18080803860c8e00e18406803860ece00e182168038608e200e182d9803860b7200e180b2803860f8200e1817f8038602de00e18070805e6087e0179803c805e60102017983eb805e602ee01798250805e605460179818e805e6053a017981d380aca02ef064d00bbc208c02ef090900bbc1f7402ef03af00bbc210c02ef03a7036d40386015200e18071803860fda00e183d9803860c8e00e1840680386000e00e183f280386020200e180b2803860f8200e182e3803860c8600e182d0803860f7e00e18376803860c9a00e182d180386091200e1824580386070600e18091803860ce600e182e48038602ea00e1841380386107200e1841a80386105200e182ed803860b6a00e182d9803860b7200e18070805de089a017780a3805de02760177806a805de120e0177841d805de03ba01778387805de07a201778357805de0fae017781d2805de085203ec80bac122402eb048b00bac17cc02eb016100bac208c02eb07b900bac1f741081) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xe18091803860ce600e183b380386085a00e182da803860b6e00e182d9803860b7200e18076803860dda00e1831d803860b3200e183e3803860aba00e183ff803860fe600e183f5803860b4200e182d1803860c9200e18323803860c8600e18070805960ff2016583dd80596100e016582af805960ac201658473805960ac60165840d8059610520165841c805960be6016583048059602c2016583058059602ea01658412805960f720165843c8059610fa016583f2805960fbe016580b2805be0fee016f8365805be060a016f80b78060e03060189803f8062600f20189842280626123a018981ac81b7a030700e300c1c1f94030707ff00c1c1fdc0307030500c1c19cc0307064d00c1c1df4030705e300c1c176c030705c900c1c1fcc030707eb00c1c060c031307e700c4c0c5c0313018100c4c1ae40313090700c4c11540313035900c4c01dc0313006d048e4060e0152018380718060e104a018383ef8060e0bc6018382ed8060e0b920183808e8060e120e0183803b8060e00c6018383a18060e108a0183836f8060e08aa018381ac8060e00da091c80b7c02a402df00e300b7c1ecc02df048900b7c122c02df038300b7c193402df067300b7c1d9c02df07e500b7c1ffc02df07f700b7c0c1402df077d00b7c178402df05e300b7c176c02df042d00b7c11c402df07f300b7c00d402df002700b7c009402df043d00b7c05bc030707e700c1c0c5c0307018100c1c1ae40307090700c1c0d6c0307) (ReplayFast.packedGroup 1 0x386015200e1807180386000e00e182e380386106a00e182e4803860f6600e1824480386091600e181c1803860c9a))))
def a6 : List (Nat × Nat) := [(112,0xf206a833c0ac04e026812c04c01d), (128,0x2e915541980ca05d82b01540a204e022c05e022009004401e00c), (186,0x2e8071c144092043019c024004), (187,0xba00e106a833c1440a00110078024010), (188,0x3b59928c4212e09503ac15a09f04581b807403001780b004c022), (189,0xe8216007903b81d60ca05682a80e406102f01700a0020), (190,0x74137785c01e40d5067827c0e406e03601800a0030), (191,0x1d04dde11d07903ac1aa0cf06502b415409f03901b80d805e02e0140060020), (192,0x3b59928c420eb06a82b407a01d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48b0077c057c01df042d0077c18fc01df02990077c1db401df04330077c00a401df004b0077c140c01df034b0077c0cdc01df047d00344030e01de07fc8034c02a400d304030034c100400d308210034c145c00d3028503a24001e0f66000782448001e0916000781c18001e0c9a000780918001e0ce6000783b38001e085a000782388001e0b42000782d18001e000e006982e3801a60b92006980348030e0b2600c382c28030e0c1a08ac8034c001c00d305c70034c20d400d305c90034c191c00d3080d0034c1ecc00d304890034c122c00d303830034c193400d301230034c19cc00d307670034c18ec00d305990034c1f1c00d3055d0034c1ffc00d300e10034c01a4018701650061c1c84018704dd0061c21040187015500614059601c6016580548059609120165824580596070601658326805960ce6016583b3805960dda0165831d805960b32016583e3805960aba016583ff805960fe6016583f5805960b42016582d1805960c9201658323805960c860165841280596020601658420805960f72016580b0805961052016582b18059611ce016582b0805960abe01658403805960f76016583fc805960fda016583f8805960fca016583be805961046016584278059601060165835c8059606c2016581af804ba020700c30081c055410a100c380548030e01c600c380618040e09ba0103827d8040e01060103835c8040e06c2010381af804ba018700e30061c02a4018707dd0061c19cc018707f30061c1fac018708250061c208c018708510061c1f94018700830061c1fdc018706b90061c0d840187035f0097401a601c600698054801a60b8e0069841a801a60bc2006982f1801a60bb6006982e4801a60c86006982d0801a60f7e00698244801a60916006981c1801a60c9a00698091801a60ce6006983b3801a608e2006982da801a60b6e006982d9801a60b7200698076801a60dda00698081801a600d200c382f98030e09ba00c384138030e028600c380418030e107200c380618059609ee016581a280596053e016580978059606160165821f8059605c601658172805960cfa01658250805960a1e01658069805960d42016580ed805ea018700a90061c038c018705950061c112c018700cd0061c1cf4018700cb0061c0524018700bf0061c02ec018705030061c1154018700c300b2c0cfc02cb02c500b2c0cdc02cb04030410401a601c600698054801a60b92006982e3801a60c9a006983b3801a60b32006982d0801a60c7600698324801a60c8e00698321801a6091200698245801a600d2016580b2805be0b06016f80b0805be1052016f82b1805be11ce016f82b0805be0abe016f8403805be0f76016f83fc805be0fda016f83f2805be0f82016f8411805be0fba016f8427805be068a016f8097805be087e016f8171805be05b6016f80c4805be1086016f803a805be01a606a080b2c038c02cb00a900b2c18ec02cb059900b2c1f1c02cb055d00b2c1ffc02cb07f300b2c1fac02cb082500b2c1f7c02cb05c900b2c171c02cb064d00b2c1d9c02cb042d00b2c168402cb05a300b2c122402cb07b900b2c22b402cb087d00b2c210402cb060900b2c05d402cb085100b2c1f9c02cb014300b2c0d1402cb012f00b2c10fc02cb02e300b2c211402cb00d300b2c1a8402cb00c500a7401a601c600698054801a60c76006982cc801a60f8e006982ae801a60ffe006983f9801a60fd600698412801a60fbe00698326801a60ece006982d0801a60b4600698324801a60c8e00698321801a6091200698245801a6019a00698034805960fca016583f6805960ff2016583dd80596100e016582af805960ac201658473805960ac6016584148059602c2016583dc805961082016584288059602ca016f8097805be087e016f8171805be05b6016f8422805be123a016f8350805be0252016f803a801b200d300a90034c038c00d3064d0034c1d9c00d3042d0034c166400d305a10034c168c00d3063b0034c192400d306470034c190c00d304890034c05d400d308230034c20a400d308ad0034c1f7400d3084f0034c158c00d305830034c15f400d308e70034c158400d3055f0034c201c00d307bb0034c00cc00d309090034c04a400d3006900b7c032402df016f00c5c05240317043f00c5c1f140317033f0097400ce015200338071800ce02aa003380a1800ce019a00338216800ce0c9a0033816d800ce058600338097800ce05320033819f800ce0536003383e2800ce1086003380198062e018a014880c4c01c41211016f8054805be01c6016f8066805be0c9a016f803a805be0192016f8350805be0292016f8421805be0f8a016f8171805be067e012e8081c038c020708350081c190c020705a10081c1efc0207064d0081c19cc020707670081c18ec020705990081c1f1c0207055d0081c168c020706490081c191c0207057f0081c1ee40207016f0081c1654020705970081c17cc020704dd0081c20a4020708270081c050c020700830081c158c020708e70081c15840207055f0081c201c020707bb0081c1fe4020707ed0081c040c0313011300c4c079c0313018300c4c1f040313034500c4c0a7c0313012f00c4c0c2c031302e500c4c19f4031307d700c4c10fc02f5018380548060e019a073c8081c038c020707f90081c1fb4020707e50081c060c020709190081c0b6c0207012f0081c114c0207033f0081c040c0f89018380548060e01c6018383fc8060e0fda018383f28060e0fc2018383ef8060e0c9a0183800b8060e0252018384228060e05c6018380978060e08a60183819f8060e020e07c480b7c038c02df064d00b7c210402df07dd00b7c1ffc02df07f300b7c1fac02df082500b7c208c02df085100b7c1f9402df07ed00b7c05bc0307012f00c1c0d140307016503f3405be01c6016f8412805be0fbe016f8171805be05b6016f8422805be002e091c80b2c038c02cb00a900b2c033402cb044900b2c114c02cb033f00b2c1fec02cb012100b2c026402cb010500b2c044c014d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x28300b7403be015200ef8071803be0f6600ef8244803be091600ef81c1803be0c9a00ef8339803be0ece00ef8216803be006a00ef8218803be0ff200ef83f6803be0fca00ef83f0803be0fbe00ef82cb803be0b2600ef82ca803be0b9a00ef82e9803be0ba200ef82ea803be0b8a00ef82e0803be089200ef8066803be00f600ef839e803be087200ef813e803be015a00ef807b803be03c200ef80ae803be018600ef80b7803be031600ef800b803be009600ef8422803be0a0600ef8175803be074e00ef8183803be0d8e00ef81b5803ba031700e300c5c24640317035500c5c0b84031703af016b405be03ae050e8077c038c01df04390077c10c401df043b0077c1ecc01df04890077c174c01df) (ReplayFast.packedGroup 2 0x698054801a605fe0069821d801a60ff2006983f6801a60fca006982cb801a60b2a006982e2801a612320069806b801a600d200f78228803de023200f78085803de0222005a8034c038c00d305030034c0b1c00d3034f0034c0cdc00d302d70034c11f400d303af0034c01a401ef))))
def a7 : List (Nat × Nat) := [(3,0x3c81aa0cf02b013809a04b), (25,0x32415f81aa0ca04f827411605001780b404c01c0090038018008), (52,0x3b59920aaa0eb06a833c1780ad050023811607602f01700b005702800bc04602000f007403400c), (97,0x32404d816c07601f00c804c016), (119,0x3b59920aaa11a08703ac1aa0cf06501b00b8057028013805e02d011807401e00c), (129,0x6222d415fc1d60d5067822c05c01c), (178,0xe841c7075835419e04d0170088038012), (183,0x16007003540bc05c02c0140046020), (193,0x25806c01780b404600c), (196,0x5d008f02780bc022010006802c00e), (197,0x5d02aa838419e0b704d023803c012)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58238800160ece0005821680016000e000582e0800160b86000582e2800160baa00058354800160ba2000580af800160b9a000583e9800160b620005841a80016105200058451800160f72000583df80016030a000580c3800160422000582b1800161082000584138001611ce0005841c800160ac2000582af80016100e000583dd800160ff2000583f6800160fca000583f080016000a006f826e801be0206006f8012801be00de00718097801c6087e0071816d801c6004e007180b7801c609c6007180ef801c6025208ec8037c038c00df00a90037c143c00df03450037c0d2400df07c10037c145c00df01830037c0a3c00df01e100ec4009e01c6002781718009e05b6002782508009e002e04e28012c02a4004b00e30012c1964004b065b0012c11a4004b02e50012c04bc004b036b0012c0edc004b039703614001601c600058054800160ff2000583f6800160fca000583f0800160fbe00058324800160b82000583e9800160f6600058244800160b9a000582e9800160916000580af800160ba2000582ea800160b8a000581c1800160c9a00058339800160ece00058076800160c860005803480016000a0025827d800960d96002583be80096060a002580128009e004e006f827b801be062e006f835c801be08aa006f81ac801be069a006f8271801be0eb207c48013c038c004f00a90013c1654004f064d0013c18fc004f011d0013c1ce4004f004b0013c0784004f08450013c05bc004f06df0013c0bac004f03a70013c0d8c0d8d00258071800960152002583d98009609120025824580096070600258326800960ce6002583b38009609f600258182800960efa0025821d800960b2e002582c9800960b2a00258216800960c7e0025801380096004a006f8025801be09ee006f818b801be0d72006f822a801be06a6006f81a6801be0186006f83e2801be01e606f08025c10cc0097043b0025c10b4009704490025c036c0097076d0025c10e40531000580028012a00d300a90034c1f8400d307df0034c193400d306590034c196c00d3043f0034c01fc00d300790034c020400d308450034c246400d307d70034c0e9c00d303af01dd4012e0152004b80718012e0896004b83fc8012e0fda004b83f28012e0b2e004b82c98012e0b2a004b83d98012e0912004b82e68012e0ba6004b82e88012e0d52004b82ea8012e0b8a004b82e08012e0916004b81c18012e0c9a004b83398012e0ece004b82168012e08e2004b80378012e09ee004b817f8012e00d2004b821c8012e00e2004b80948012e009600ad8476802b60a0600ad8064802b601ea00ad813d802b6067a00ad805f802b6016a00ad8061802b6028e00ad806a802b608ea00ad81a5802b6041e00ad819b802b608fa07448038c02a400e304390038c112c00e305930038c165400e3042d0038c1e1400e309190038c048400e302a90038c0a6400e3029d0038c128400e300d30038c02fc00e300c50350401a6015200698071801a608960069821d801a60b26006982ca801a600d20071821e801c6025200718038802b600ee00ad8064802b600b600ad809d802fa00d300e30034c02a400d307f90034c1fb400d307e50034c165c00d305950034c171400d309190034c0aa400d300d70034c02b400d300690077c0b8401df02df0077c05bc01df04a10077c076c01df00d30018402b601c600ad821d802b608a600ad819e802b600b600ad83e2802b60222010a8037c02a400df044b0037c164c00df05950037c033400df073d0037c032c00df00ad0037c0574017d0005807180016015200058225800160876000583fc800160fda000583f2800160b2e000582ca800160f6600058244800160b9a000582e9800160ba2000582ea800160b8a000582e0800160916000581c1800160c9a00058339800160ece000582168001608e20005832f800160cba0005821880016006a000580778001609ee0005817f80016000a006f821c801be0532006f814e801be0942006f8069801be002e006f83c2801be1232006f8228801be0232006f8090801be00de018b802b8062e0316018f81b78063e05c2018f816e8063e02de018f826c8063e03c6018f80f38063e0076018f83808063e0212018f827f8063e08ea018f823e8063e0796018f81848063e06d2032880c5c02a4031700e300c5c04840317045100c5c112c0317059700c5c164c0317059500c5c11c4031700f700c5c05bc031701e300c5c079c031701e500c5c1c040317010900c5c030c0317047500c5c11f40317035500c5c0f2c031702d700c5c0f44031703b100c5c144c031702050410403de01c600f78054803de0cb200f7832d803de08d200f781d7803de077200f781b180b5a00df07f90037c1fb400df07e50037c165c00df05930037c03cc00df01dd0037c030c00df018b00b74001601c600058054800160f6600058244800160916000581c1800160c9a00058339800160ece0005821680016006a0005821d800160b2e000582ca80016000a006f8229801be067a006f802d801be0f8a006f8088801be0242010a8002c02a4000b00e30002c1ecc000b04890002c122c000b03830002c1934000b06730002c1d9c000b042d0002c00d4000b07f90002c1fb4000b07e50002c1f84000b07df0002c1734000b05d30002c057c000b05d10002c1754000b05c50002c03dc000b00050037c10f400df00170037c04a400df006f00c7c2114031f01df00c7c0bac02dd00058071800160152000581b780016006a00058218800160876000583f2800160cbe0005832e8001600520005848c800160866000580698001605c20005816e8001602de0005826c8001603b6000580ee80016005e0005802d80016000a018f808d8063e0fd2018f827f8063e05da0328807bc02a401ef00e3007bc10c401ef07f9007bc1fb401ef07e5007bc1f8401ef07df007bc171401ef064d007bc01a401ef043d007bc005c01ef0129007bc01bc01ef0845007bc077c01ef031d007bc0a7401ef016f007bc0e9c0565) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x65802f8019600ee006580ee80196043e006580c48019600de006582608019605fe006580bf80196089a006580a38019601a60065806a801960d5e0065824e8019600ca0071841d801c60996007181d3801c608de00718387801c6085206d28037c02a400df00e30037c163c00df064b0037c20e400df06730037c190c00df00cd0037c043400df017d0037c127400df01710037c20ec00df070f0037c0c9400df03a900994001601c600058054800160f66000580768001609120005824580016070600058376800160c76000582cc800160f8e000582ae800160ffe000582d0800160b4600058326800160c9200058323800160c86000582dc800160b66000582db800160b6a00058091800160ce6) (ReplayFast.packedGroup 2 0x32c038c00cb00a90032c10ec00cb064b0032c162c00cb058f0032c019400e3013d0038c051400e300790038c020400e300590038c12dc00e3021f00be40196015200658071801960b1a006582c7801960b1600658339801960c9a006583b380196087600658325801960c86))))
def a8 : List (Nat × Nat) := [(2,0x1e40d5067813809a04b), (18,0x3841aa0cf063827411601c), (19,0x1aa0a104e80bc04600f), (37,0xcc06502a811c08b036017005a02a010007402200c), (50,0x3a09bbcba00eb06a833c19408603901b80d805e02e014005e02200e804c01c00c), (52,0x7023769740aaa0d5067808403a012), (55,0x3a09bbc2e0160075835419e09f03901b80d805e02e014005e02d010007402600e), (123,0x70835419e0a004f826811c01e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7005bc112c016f064b005bc05fc016f017d005bc111c016f06af005bc04e4017100ad8054802b601a606a0801ec02a4007b066b001ec18ec007b0599001ec191c007b0649001ec192c007b0007001ec059c007b0817001ec1584007b055f001ec201c007b07bb001ec203c007b0563001ec05ac007b0195001ec064c007b016d001ec248c007b05b5001ec16dc007b05b3001ec16e4007b0643001ec1684007b003d0056c20a4015b08350056c02b4016f007f005bc054c095900ad8054802b60b4600ad83fc802b60fda00ad83f2802b60ce600ad8411802b60fba00ad8326802b60c9600ad841a802b60b9600ad8420802b60f7200ad840e802b60ece00ad821d802b6015a00b78224802de023a00b78066802de00ca00b78043802de016e010b821e8042e0252010b807a8042e00e2010b82568042e0b02010b84768042e00ee010b80578042e0192010b802b8042e010a00a4805bc02a4016f00e3005bc0334016f0673005bc208c016f07dd005bc1934016f064b005bc20d4016f05cb005bc2104016f081d005bc168c016f0459005bc13bc016f02a9005bc03bc016f00ab005bc12b4016f02df005bc05dc016f0547005bc040c016f01e3005bc0a0c016f08eb005bc14e4016f034f005bc0b5c016f03b1005bc22e41041008580548021601c60085822180216019a00858225802160b42008582d180216016e0085838980216088a00858045802160a3e00858299802160666008581908021605ee008580428042e052a010b801d8136a020700e30081c2074020706730081c192c020706430081c05c4020708330081c1c3c020703250081c0ea4026500ab8054802ae023a00ab8224802ae087600ab8219802ae0e5a00ab83b6802ae01560103814c8040e088e00a68056c038c015b00a90056c1ee4015b064b0056c20d4015b06730056c1934015b07670056c10ec015b05290056c0bfc015b00ad0081c10f4020701290081c1d64020705390081c0cf4020700f50081c12b4020702a30081c0a740207031d0081c0a640207030b0081c10e4020703d10081c1bac0207006d0081c1534020702210081c0354042d00f58054803d601a600f58350803d600ea00f5806282312015b06730056c1934015b07670056c0bfc015b064b0056c20d4015b081d0056c13bc015b02a90056c035c015b00ef0056c0a64015b00890056c0a740959008980718022601520089832580226106a008982778022608960089831d80226086600898069802260d42008980628022603b60089805b80226088a0089804580226011200ad82bd802b60a6600ad828f802b606aa00ad818d802b6066600ad8056803d605c200f5816e803d60a8e00f583a6803d60ee600f580b8803d6052200f5817a803d6106600f581e281542015b04ef0056c03dc015900ef821c803be058e00ef80ac814e2015b00a90056c038c015b05470056c1d34015b04830056c0a3c015b03790056c0d1c0aa5006580548019601c6006583ee801960c9a006582e5801961082006583dc801960876006583238019608920065808e80196019a00658032802b6087a00ad8094802b60eb200ad8038802b60a7200ad8222802b6011600ad8044802b60b0200ad8299802b60a3e00ad8476802b6069600ad8199802b600ea00ad803b802b6015e00ad8396802b600ae00ad8052802b6095a00ad8221802b6064200ad817b802b6052a00ad826d802b60d7e00ad801d802b6066200ad8193814c200cb00e30032c02a400cb00cd0032c047400cb05cb0032c10ec00cb04ef0032c032c00cb02a90032c23ac00cb05390032c1e1400cb02c70032c0d3c00cb010d0032c016c00cb04ad0032c077400cb02df0032c03dc00cb02d70032c151c00cb01d50032c0ec400cb028b0410400f60152003d8339800f60c9a003d83b3800f60c76003d82cc800f60c8e003d8324800f60c96003d8003800f602ce003d840b800f60ac2003d82af800f6100e003d83dd800f60ff2003d83f6800f60fca003d8321800f60b42003d8407800f60ac6003d840d800f602d2003d80b5800f6032a003d80c9800f602da003d8491800f60b6a003d82db800f60b66003d82dc800f60b3e003d82d1800f60be2003d8032800f61126003d844b800f6113a003d801e802b6087e00ad803f802b600f200ad8040802b602ee07d4801ec038c007b008d001ec17c4007b07f9001ec1fb4007b07e5001ec19cc007b0823001ec1f74007b064d001ec02b4007b07c1001ec0bfc007b003d0077c10f401df02a90077c00fc01df08430077c0a7401df02df0077c038c01df00a90077c193401df06730077c208c01df07dd0077c210c01df031d0077c192c01df01770077c1f5401df02b30077c0e6c01df03a90077c05ec01df083b0077c08a401df00d50077c0a4c042d003f8054800fe01a6003f80a7800fe018a06a0801ec02a4007b00e3001ec1fe4007b07ed001ec1f04007b044b001ec1f94007b0673001ec208c007b064b001ec2424007b0129001ec1d64007b00a3001ec1f14007b00b5001ec0cf4007b00c9001ec078c007b006d001ec01ac007b0439001ec10dc007b003d001fc00fc01df08490077c1ff401df034b0077c0cd401df03370077c1aec01df06810077c0ba401df017b03ea402b6015200ad8071802b6011a00ad83fc802b60fda00ad83f2802b6104600ad83ee802b60c9a00ad8420802b6019a00ad8038802b6087a00ad8056803be0e5a00ef8421803be05be00ef80bb803be0faa00ef8065803be118e00ef809c803be02ba00ef80ee81aba019700a90065c03340197011d0065c11240197043b0065c031c019700cb0077c016c01df00a70077c02640f0900ad8054802b6019a00ad8031802b6018a00ad80ae8231a00e300a90038c038c00e300cd0038c112c00e307dd0038c1fe400e307ed0038c1f9400e3064d0038c242400e301290038c02dc00e300c90038c031400e3006b0038c1cb400e304370038c00f400e3003f0038c210c00e308490038c1ff400e302e70038c0cd40d75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x81b001ec05ac007b0195001ec064c007b016d001ec248c007b05b5001ec16dc007b05b3001ec16e4007b043b001ec1934007b05a3001ec00f400b3061b002cc1edc00b30841002cc162c00b3058f002cc172c00b3006f002cc04f400b30145002cc01e400b30081002cc0164016f04b7005bc087c02f9006f8054801be01c6006f82c6801be0b96006f82c7801be0b16006f8339801be0876006f8325801be0c86006f802f801be00ee006f8031801be03ba006f810f801be0312006f8037802de098200b78056802de093a00b7818e802de016e010b80a38042e01aa010b83578042e1076010b82658042e0e1e010b81e88042e0752010b821480fb2016f00a9005bc038c016f021f005bc0774016f) (ReplayFast.packedGroup 2 0x7b00e3001ec02a4007b063b001ec1664007b0647001ec1924007b064b001ec001c007b0167001ec205c007b0561001ec157c007b0807001ec1eec007b07f9001ec1fb4007b07e5001ec19cc007b0823001ec1f74007b0643001ec1684007b080f001ec158c007b))))
def a9 : List (Nat × Nat) := [(30,0xeb06a833c0ac04d02580bc04401d), (31,0x2540aa03701a80a002f0160098044020008803801800a), (50,0x76b32416982340d5067822c10c07303701b00bc05c02d014009e02f016808804001d0070030014004), (56,0x32416981aa09e03701780a002f016809804402000e804801c007), (66,0x55409704901aa09103981b809a03e01780b404a02200e805401c007), (68,0x3a1835419e0ad04d023810c06e02f01700a004f01f00bc04001e0088038018007), (85,0x1980ca04d023811606c02800c005a01d0088030014007), (86,0x4400a002f010004401c00c), (101,0x12f08d01b00b805a01780b404001e00e804801800a), (119,0x1aa09f04d822c0e605c017808003a00c), (122,0x15500dc05e02800bc04001f0088038018004), (129,0x1d0c2c00eb06a833c12206102f01700a0020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c1001ec035c007b00bd001ec00f4011306e90044c1c3c011308210044c133401130289010a400f60152003d8071800f60f66003d8244800f60dda003d82d0800f60c86003d8323800f60c92003d82e4800f6101e003d82b1800f60c96003d82e5800f6106a003d8414800f60c12003d8302800f6002e003d825b800f608ce003d8069800f60862003d8076800f60cb2003d832d800f60746003d801e802260faa00898170802260772008981d28022609060089810a81332007b00a9001ec11cc007b064b001ec1ecc007b00ed001ec190c007b06ed001ec1684007b0647001ec1924007b05c9001ec203c007b0563001ec172c007b0835001ec049c007b048b001ec1224007b0383001ec1934007b0673001ec1d9c007b081b001ec00c4007b04c1001ec0bfc007b0471001ec0f2c007b047d001ec119c007b0431001ec0e8c007b0839001ec18ec007b0599001ec205c007b0561001ec157c007b0807001ec1eec007b0017001ec12dc007b00d7001ec20a4007b060b001ec1834007b0609001ec1644007b058f001ec0044007b0433001ec1164007b0469001ec04b4007b03ab001ec024c007b0477001ec0804007b01cd001ec07fc007b00a3001ec047c007b04510083400c601c600318054800c608e6003182c8800c60b96003182c7800c60cba00318325800c60cb6003180fd800c6023a003180fe800c6107600318267800c6084600318204800c6081e003181a0800c608fa00318263800c6024201068003c038c000f00a90003c1934000f064b0003c18ec000f06490003c191c000f06430003c1664000f05a10003c168c000f04590003c16e4000f05b30003c16dc000f05b50003c001c006309230018c05b4006301670018c064c006301950018c05ac006301690018c205c0063080f0018c1584006305630018c157c006308070018c1eec006307f90018c1fb4006307e50018c00c4007b00f9001ec20b4007b066f001ec20d4007b0823001ec185c007b05cb001ec1864007b07dd001ec2104007b07b7001ec1aac007b0065001ec00f4011307f10044c1b2c0113077d0044c01640113077f0044c147c011300870044c1f040113011d0044c0364011300710044c12b4011306df0044c1b84011304470044c0c04011302f10044c029c011305390044c1d3c0113011300844021e01c60087818b8021e05f203148038c043400e3043900554019601520065803f8019602a604ac801ec02a4007b00e3001ec168c007b07f9001ec1fb4007b07e5001ec19bc007b0823001ec1f74007b064d001ec192c007b0835001ec172c007b0841001ec1aac007b07b7001ec2074007b003d0032c12b400cb02a30032c01c400cb00650043c10f4010f00ef0043c0b7c010f01770043c151c010f00850043c078c010f02830043c00e4010f008b0043c14cc010f03550043c0b5c010f03b10043c22e4104100858071802160cde00858325802160c86008580b880216106600858192802160e1e00858054802160c960085841a802160d5e008580b880216090600858148802161066008582a8802160752008581df81b4a00e300a90038c038c00e3064b0038c20d400e304ad0038c0a8c00e3066f0038c190c00e3044d0038c033400e300d50038c034400e305290038c20cc00e3051f0038c0a7400e3070f0038c0ea400e303c10038c0acc00e303770369401960152006580718019609de00658094801960eb20065829c801960b46006583ee801960c9a006582e5801961082006583db80196095a0065815180196087600658032801c60a520071814e801c6063a0071817d801c605320071821c801c600da00718375801c603be00718110801c60d5e0071802a801c60faa0071817580aca00cb00a90032c13bc00cb01290032c168c00cb07dd0032c193400cb05cb0032c210400cb07b70032c186c00cb06ab0032c10ec00cb04490032c047400cb00710032c0194010b05810042c021c010b08ed0042c01dc010b00af0042c0324010b00570042c02140149003d8054800f601c6003d82d1800f60f6e003d830d800f60d56003d8325800f6106a003d822c800f601a6003d807a800f6015a003d8484800f603b6003d8154800f601de003d8055800f60a52003d8044800f60272003d8357800f60faa003d8170803da006300a90018c038c0063063b0018c1664006306470018c19240063064b0018c001c006301670018c205c006305610018c157c006308070018c1eec006307f90018c1fb4006307e50018c203c0063016b0018c064c0063016d0018c248c006305b50018c16dc006305b30018c16e40063064d0018c190c006306730018c00f4006307f10018c1b2c0063077d0018c00c4016f043f005bc01fc016f0079005bc0204016f0909005bc1f54016f0359005bc05dc016f03af005bc1274016f0319045f400c601c600318339800c60c9a003183fc800c60fe2003183be800c60c8600318325800c60d96003183f6800c60fca00318411800c60fba003182d1800c608b20031802c800c6006200b78420802de0f6e00b78182802de0d7200b7836f802de0d5600b78226802de062e00b78421802de0f8200b78086802de087200aa8018c038c006307ed0018c1fc40063064d0018c19cc0063077d0018c190c0063064b0018c1b2c0063077f0018c1fa4006307e50018c10ec006306490018c162c0063058f0018c16340063005f0018c01dc006300630018c06240063043d0018c00c4016f061b005bc01bc016f049d005bc1b7c016f06e1005bc0b7c016f0303005bc1894016f02c9016c401be0152006f806f81a82006307f10018c19cc006307670018c0c14006100598071801660152005983fc801660fda005983f28016608aa005981ac80166069a00598484801660eb207c48018c038c006307f10018c1fb4006307e50018c208c006307dd0018c10ec0063056f0018c162c0063058f0018c1634006307b90018c017c006300770018c018c006301890018c0d640063000b0018c1b7c0063044d0018c00c4107d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x898071802260152008982258022608760089822c8022610b20089842e8022600b6008980988022602320089808e80226017a008982238028a007b00a9001ec005c007b00d3001ec1ecc007b048b001ec1224007b0383001ec1bb4007b044b001ec001c007b043b001ec1934007b064b001ec18ec007b0649001ec191c007b0643001ec1664007b05a1001ec1164007b05c9001ec162c007b058f001ec172c007b04b7001ec205c007b080f001ec017c007b0835001ec1584007b0563001ec031c007b0279001ec0444007b00f3001ec087c007b085d001ec049c007b0829001ec157c007b081b001ec19cc007b0605001ec1824007b060d001ec201c007b0839001ec1d9c007b07bb001ec00c4007b) (ReplayFast.packedGroup 2 0x12700e30049c192c012706430049c1684012705630049c206c012708390049c19cc012704730049c119c012707b30049c03b40127065d0049c196c012701fb0049c07f40127083b0049c207c0127070f0049c108c012703a30049c103c012703a50049c0ff4012707d50049c06dc1041))))
def a10 : List (Nat × Nat) := [(3,0x35419e056026812c04401d), (24,0x74109d03540da04d01780b403a013), (30,0x6a833c0be05c02b014009c04d017808804001d009804401e00c), (44,0xc900bf05781780b8022010007401c00c), (50,0xdde0d506781cc04201d), (55,0x4400a0029010004401c00c), (56,0x33019408e04581b00b805001800b403a0110070030014007), (66,0x1d0c2c00e706a833c12206102f01700a0020), (67,0x3b817c0af056823811602e), (68,0x12a03701b00d405c0280134094030017809804402000e806801800a), (73,0x37783ac1aa0cf04701c80da05f02d813809a02d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80f001ec046c007b05df002d400be0152002f8071800be08b2002f842e800be0f66002f8244800be0afe002f8218800be0876002f82cc800be0b46002f8339800be08e2002f83b3800be085a002f843c800be10fa002f843f800be0052002f82d5800be00ce002f8304800be0c1a002f802d800be02760088800bc02a4002f00e3000bc122c002f0489000bc0e0c002f06ed000bc10ec002f064d000bc192c002f0649000bc191c002f0643000bc1684002f0459000bc1724002f058b000bc163c002f049d000bc203c002f005f000bc158c002f0111000bc2174002f081b000bc03e4002f0031000bc11cc002f0673000bc1304002f0767000bc0bfc002f029d000bc0c74002f030b000bc0da4002f0347000bc0acc002f04cf000bc0ea4002f01f90266400460f6600118244800460afe00118218800460916001181c1800460dda00118003800460c9a00118325800460c7600118324800460c8e00118321800460b3e001182cc800460b42001182d180046002e00118008800be007a002f8052800be10fe002f82d5800be0be2002f844e800be005e00d9807c803660cea00d982b1803660c4200d9847380366108e00d982b0803660fbe00d982af803660fc200d98403803660fca00d983dd803660ff207ec8017c1bb4005f064b0017c03b4005f048b0017c1224005f03830017c00bc01b30473006cc17c401b30017006cc168c01b3057f006cc1ee401b30431006cc10ec01b30599006cc18ec01b307c7006cc157401b307ff006cc1fcc01b307eb006cc193401b30649006cc191c01b30643006cc168401b30673006cc1d9c01b3091d006cc05d401b307e5006cc1fb401b307f9006cc1eec01b30807006cc157c01b30561006cc239c01b30563006cc206c01b30839006cc015c01b307e7006cc0bfc01b30181006cc024c01b300b7006cc078c01b301dd006cc02bc01b30053002d402de0ce600b78325802de0c8600b780bd802de02e200b78387820ea00af00a9002bc038c00af064b002bc190c00af05a1002bc192400af0647002bc18ec00af0599002bc1fe400af07bb002bc201c00af055f002bc158400af08e7002bc158c00af081b002bc20e400af0473002bc10ec00af07c7002bc157400af065d002bc196c00af01fb002bc047400af01fd002bc20ec00af081f002bc108c00af0409002bc103c00af0341002bc11f400af07fb002bc014c00af087103a8400be01c6002f8054800be0912002f8306800be0c12002f82f7800be0b46002f8008800be0afe002f843e800be002e002f8069800be0866002f821d800be0b32002f831d800be0f8e002f82ae800be0ffe002f83f9800be0fd6002f83f1800be0cbe002f8326800be0c96002f832c800be0c86002f822c800be10b2002f842e800be10ae002f8044800be005e0057821c8015e00a6005782158015e015e0057833a8015e0c420057831b8015e0c72005783448015e09ca005782828015e108e0057808d8015e069e0057802b802de067600b7801d802de06ca00b781b4802de0582084c8057c02a4015f04890057c1834015f06090057c17c4015f05a30057c0044015f057f0057c21f4015f00170057c034c015f07b90057c1664015f063b0057c1f1c015f055d0057c1ffc015f07f30057c1fac015f064d0057c192c015f06490057c191c015f06430057c1684015f04590057c19cc015f07670057c2474015f01750057c1f94015f07ed0057c1fe4015f07fb0057c1eec015f03070057c0404015f08070057c1124015f01790057c157c015f08390057c1584015f081b0057c158c11cd00a5824580296091200a581c1802960c9600a58076802960dda00a5821d802960c9a00a58324802960c8e00a58321802960b4200a5822c802960b9200a582c5802960b1e00a582e580296096e00a584078029600be00a5841a802960ac600a580888029601e600a580ee8029610ba00a5841480296103600a5807c80296006200a58239802960c1a00a5830580296107200a5833980296098200a583b38029605fe00a580498029602f600a5835780296073e012c8049c02a4012700e30049c19640127065b0049c1f54012702e10049c0ebc012703b90049c03dc012703750049c0dac012706290185400f60022003d83d9800f60912003d82bf800f60916003d81c1800f60dda003d8326800f60c96003d831d800f60c92003d8323800f60c86003d82cc800f60b42003d82d1800f6007a009380498029601f200a5833a802960ac600a583108029611ce00a58423802960ac200a583ef802960abe00a583f080296100e00a583f2802960f7600a583fc81fb2012700a90049c001c012700d30049c0044012705a30049c1ecc012704890049c15fc0127003d0049c21f4012705990049c21fc012705ab0049c17bc012706090049c18340127059f0049c17c40127089d0049c177c012700890049c11cc012705dd0049c182c0127048b0049c0e0c012707b90049c1934012708410049c1f74012708870049c2214012708830049c119c012700170049c10cc012704310049c192c012700ed0049c10ec0127063b0049c1f1c0127055d0049c1ffc012707f30049c1fac012706490049c191c012706430049c1684012706730049c1d9c0127091d0049c208c012707e50049c1fb4012707f90049c1eec012708070049c157c012705610049c239c012705630049c206c012708390049c024c014b07e70052c0bfc014b01810052c016c014b01510052c018c014b00c70052c09e4014b01dd0052c097c014b002f0052c05e4014b01210052c0294015f01b70057c2084015f03e50057c0e8c015f004501e54029601c600a58233802960cb200a5832d802960faa00a580e58029605c200a581dc80296090200a58241809ca008b00a90022c11cc008b05dd0022c18ec008b06590022c167c008b05990022c1684008b04590022c11a4008b01b70022c0eac008b08210022c11dc008b03fd0022c07fc008b028f0022c0534008b01d10022c0954008b00450052c08d40351) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2f8008800be002e002f8244800be0afe002f8245800be0706002f8376800be0876002f8321800be0b42002f8323800be101a002f83df800be0c9a002f8325800be0c76002f8324800be0b32002f82d1800be08ce002f80178029608e600a5801e802960c4200a583398029611d200a582518029601f200a582b18029611ce00a58407802960ac200a582e3802960bbe00a582af80296100e00a583dd802960ff200a583f6802960fca00a583f0802960fbe00a5842380296003a00a582728029605be00a580338029609f200a5818e802960d1a00a581af80296067a00a5816480b5a00cf00e30033c116400cf04490033c07ec00cf07710033c20ec00cf03250033c0ea40565003d8071800f608ce003d82d1800f60f66003d8245800f60912003d81c1800f60afe003d83dc800f60c9a003d8420800f60fba003d8218800f60b32003d831d800f60f8e003d82ae800f60ffe003d83f9800f60fd6003d8324800f60cb2003d832d800f60c8e003d82cf800f6104a003d83b3800f61046003d83ef800f6085a003d83f2800f6108a003d843c800f610fe003d83f6800f60052003d82d5800f60ff2003d82f8800f60f76003d844e800f6100e003d80dc800f60abe003d82b0800f611ce003d83ea800f605d6003d81d380eea005f00e30017c02a4005f043b0017c1934005f064b0017c1924005f06470017c190c005f05a10017c1164005f085d0017c00bc007b00f9001ec19d4007b0563001ec1a24007b) (ReplayFast.packedGroup 0 0xbe0152002f8071800be000e002f83d9800be0862))))
def a11 : List (Nat × Nat) := [(8,0x1aa0cf02e01580a004e02680bc04402000e804401e00c), (11,0x71c1aa0cf04701700ac050026812805e02000e804c02000c), (23,0x1aa0cf02f81700ac050027013405e022010007401e00c), (30,0x35419e0a202f815809c04d011004802000f), (34,0xed617c0b605802b014007d83ac1aa0d104801b40d406102f81700b6056028013407c03c01800b0040009), (43,0x62106a81c80da05e02e016c09a04a016808003a011), (51,0xe820f2067828013809104702280e406d02680b402000c), (73,0x37783b01aa0cf05682a813e08e045818005801e), (87,0xe384b81d60d5065027010c06702680e805e022009004401e00c), (91,0xe82160075835419e0ca05682a80e406102f01700a0020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55f001fc10e4007f0053001fc0134007f0807001fc1414007f04e5001fc1eec007f034f001fc1fe4007f033b001fc1fb4007f033d001fc0d04007f07c1001fc07f40a31002f8054800be0c96002f82e3800be106a002f822c800be015a002f842b800be08e6002f8062800be00c6002f8069800be0f66002f8244800be0c9a002f831d800be0c92002f8323800be0c86002f82cc800be0b42002f82d1800be0ce6002f8238800be0ece002f8216800be005e003f8414800fe104e003f8456800fe1142003f8455800fe0ac6003f841c800fe0b0a003f8473800fe0ac2003f82af800fe100e003f83dd800fe0ff2003f83f6800fe00ce003f83e0800fe05fe003f801f8025608ea009581e58025608fa009580ab802561076009581028025603f2009584108025607fa081e8033c192c00cf08390033c07f400cf01490033c029400cf081f0033c10040f89002f8071800be0152002f8326800be0ce6002f83b3800be085a002f8238800be0b8e002f8069800be0912002f8245800be0896002f821d800be0b46002f8304800be02c2002f8306800be0e16002f80ba800be0176002f843e800be0262002f8090800be0fca002f8223800be00b6002f8051800be0fda002f82ef8015a003b00a9000ec1164003b0007000ec0044003b00ad000ec215c003b0473000ec096c003b01db000ec03c4003b00e9000ec0314003b0097000ec018c003b00d3000ec10cc003b07b3000ec005c003b048b000ec1224003b0383000ec192c003b00ed000ec1bb4003b064d000ec18ec003b0649000ec191c003b0643000ec167c003b0599000ec1684003b05a3000ec205c003b080f000ec1584003b0563000ec157c003b00f9000ec201c003b0673000ec11c4003b07bb000ec1d9c003b07f9000ec10b4003b07ed000ec1f94003b0823000ec05d4003b07dd000ec20a4003b08b1000ec2104003b081d000ec1aac003b0585000ec160c003b057d000ec0074005f04390017c00bc00cf05290033c0bfc00cf00890033c242400cf02a90033c02a400cf07f90033c1fb400cf07e50033c242400cf07b30033c122c00cf04890033c0e0c00cf064d0033c19cc00cf07670033c14a400cf02ff0033c019c012b0093004ac119c012b03b1004ac1abc012b028b041040226015200898309802260c2e0089823880226087600898094802260de2008983c0802260a720089823a802260d92008981e5802260aa60089820180226023e0089812a80226050a08208033c038c00cf00a90033c1ecc00cf048b0033c122400cf03830033c193400cf06730033c1d9c00cf05290033c0bfc00cf06190033c185400cf07f90033c1fb400cf07e50033c192c00cf00ed0033c18ec00cf09090033c024c00cf00d70033c11a400cf07810033c030c00cf04750033c0d5400cf03a30033c0b5c00cf03ab0033c0ddc00cf03690033c0dcc00cf02dd0033c11dc00cf03f10033c0c3400cf04db0033c11bc00cf04430033c019c011302ed0044c14c40113011b0044c00ec011300fd00734019e012a051e8017c038c005f04730017c1974005f065b0017c07ec005f01fd0017c0524005f08330017c154c005f05390017c108c005f040102074007601c6001d805480076015a001d80628007600c6001d8069800760876001d80ac8007600b6001d8086800760a72001d809880076023e001d829480076060e001d83c0800760aa6001d823a81b22002f048b000bc1224002f0383000bc1bb4002f043b000bc1934002f064b000bc1924002f0647000bc190c002f05a1000bc1724002f058b000bc163c002f080f000bc017c002f0563000bc018c002f00f9000bc02b4002f0673000bc005c003b049d000ec0a8c0ecd001180548004601c6001183d980046091600118244800460706001183258004601da0011837680046000e0011821d800460c86001182d0800460c8e00118406800460f7e00118326800460c7600118324800460b32001182d1800460862001182bf800460022001d800b80076005e001d80448007608e6001d806f8007601f2001d8349800760cea001d82b1800760c42001d8344800760946001d847380076101e001d808d800760ac2001d82e3800760abe001d8403800760f76001d83fc800760fda001d83f2800760fc2001d83ef80076108e001d82c380076003a0067802d8019e09ca006784388019e05be00678033803ce09f200f3818e803ce0d1a00f3819e803ce068e00f383e2803ce04920518806fc02a401bf0473006fc168c01bf07b3006fc122401bf057f006fc1ee401bf064d006fc210401bf07dd006fc10c401bf043b006fc166401bf063b006fc1f1c01bf055d006fc1ffc01bf07f3006fc1fac01bf0649006fc191c01bf0643006fc167c01bf05a1006fc19cc01bf0825006fc1d9c01bf0823006fc1f7c01bf042d006fc1f9401bf0845006fc21e401bf087f006fc1fb401bf0029006fc16ac01bf07f9006fc10f401bf05f1006fc1eec01bf089d006fc201c01bf004d006fc157c01bf0561006fc239c01bf0563006fc206c01bf00d9006fc047401bf00a5006fc016c01bf047d04384036601c600d98216803660fce00d9817f80366053a00d9818e80366053200d9818580366067a02ca8052c038c014b064b0052c20e4014b04730052c1974014b065b0052c07ec014b01fd0052c20ec014b081f0052c108c081d00898071802260152008983d9802260912008982bf8022608620089821d802260c9a00898325802260c9200898323802260c86008982d0802260b460089822c8022610ba008980448029601f200a5833a802960ac600a5834480296101e00a5808d8029600b600a5802880296009a00a5843c800a2011300a90044c038c011304590044c2174011307b30044c12240113057f0044c10c40113043b0044c167c011305990044c168c011306730044c11c4011307670044c10b4011308790044c21f40113087f0044c00a4011305ab0044c17c4011306090044c18340113089d0044c01340113005b0044c04ec0111) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f8054800be01c6002f823a800be0f66002f8245800be0912002f81c1800be0c9a002f8339800be0ece002f8151800be0c26002f830b800be0c96002f8076800be0746002f81d3800be0752002f82a3800be1066002f8149800be040a002f812c800be0aaa002f82a9800be083206d6800ec02a4003b00e3000ec001c003b07b3000ec0044003b0017000ec122c003b0489000ec0e0c003b064b000ec03b4003b06ed000ec10ec003b0643000ec1684003b0647000ec2034003b07bf000ec18ec003b0649000ec1664003b0459000ec02b4003b0063000ec215c003b001d0017c00bc007f00f9001fc19d4007f0563001fc18dc007f0639001fc1a24007f08e7001fc046c007f0561001fc016c007f) (ReplayFast.packedGroup 2 0x1fc02a4007f00e3001fc1864007f0615001fc2074007f07f9001fc1fb4007f07e5001fc1ecc007f048b001fc1224007f0383001fc1934007f0673001fc1d9c007f0449001fc0474007f00cd001fc029c007f0149001fc00e4007f00b3001fc14e4007f00c3001fc0d2c007f002f001fc119c007f08ed001fc040c007f0909001fc0ebc0a8d))))
def a12 : List (Nat × Nat) := [(8,0xd506781700ac050027013405e022010007401e00c), (11,0x38e0d506781700ac050026812805e02000e804c01c00c), (14,0xd506781700ac050027013405e022010007402200c), (23,0x1d0c2f80eb06f035419e0be04881cc0de06c02e013807802f), (31,0xe866480be058026c12e09604781d60d506782440e606c02e014009c02f016809804402000e805801c00c), (68,0x3b585f025c11c07603ac1aa0ca05682a80e605c01800bc04c02000f807401c00c), (82,0x1d041f40d503901b409a02d), (108,0xbf45d107603ac1b40ca04f0270124091047022c05801a)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa181248028603ea00a1808280286105e00a180508037e02c208468063c038c018f04730063c192c018f01fb0063c07f4018f00a50063c1454018f05190063c11f4018f03a90063c0c94018f04230063c2394018f03e301f64025e01c60097831c8025e0c6e009783258025e0c920097821c8025e00a6009780268025e0a0a009782728025e054e009781a78025e05be0097819d8025e0d0e0097816b8025e0682009781d881a3a012b00a9004ac038c012b05c7004ac122c012b0489004ac0e0c012b06ed004ac190c012b05a1004ac1efc012b064d004ac192c012b063b004ac1924012b0647004ac1664012b05a3004ac19cc012b0767004ac0254012f0473004bc02cc012f00970063c158c018f08e70063c1584018f055f0063c201c018f07bb0063c1fe4018f07ed0063c1f94018f07c10063c208c018f01750063c0bfc018f07dd0063c209c018f08430063c20e4018f02a30063c0a74018f031d0063c0c2c018f03690063c0d1c018f02b30063c207c018f03a90063c07e41075009780718025e0152009782458025e0912009781c18025e0c9a009783398025e0ece009782168025e0b320097831d8025e0f8e009782ae8025e0ffe009783f98025e0fd6009784128025e0fbe009782388025e0c960097841a8025e0dda009783218025e0b42009782d18025e1036009784148025e012e00c783048031e02c200c783068031e02ea00c780638037e0f7200df843e8037e0fce00df84228037e05fe00df81518037e053a00df818e8037e019e00df81858037e01aa00df81b48037e107600df81d480aca016700e30059c11cc016705990059c18ec016707c70059c1574016707ff0059c1fcc016707eb0059c19cc016708250059c1f7c0167048b0059c1224016703830059c1bb40167064d0059c192c016706490059c191c016705a30059c07ec016701fd0059c02cc01bf0563006fc239c01bf0561006fc157c01bf0807006fc1eec01bf07f9006fc1fb401bf07e5006fc208c01bf0175006fc1f7401bf0827006fc210c01bf0839006fc029401bf083b006fc0c9401bf03a9006fc207c01bf0681006fc108c07d900b38071802ce03fa00b380fd802ce08e600b38325802ce106a00b38245802ce091200b381c1802ce0dda00b38326802ce0c8600b382d0802ce0b4600b3840d802ce105200b3841c802ce014a00b3841d802ce02c200b3840f802ce0d0200b383dc802ce084600b38422802ce064a00b381d480fb2012b00a9004ac038c012b048b004ac1224012b0383004ac1934012b0673004ac1d9c012b042d004ac1664012b063b004ac1f1c012b055d004ac1ffc012b07f3004ac1fac012b0825004ac1f7c012b0471004ac171c012b064b004ac03b4012b044b004ac10ec012b0649004ac191c012b05a1004ac168c012b0459004ac2164012b085d004ac2194012b086b004ac0254016700970059c158c016708e70059c15840167055f0059c201c016707bb0059c1fe4016707ed0059c1f94016707c10059c208c016701750059c0bfc016707dd0059c22b4016708a10059c210c016705850059c0a8c0167029d0059c0a64016704390059c016c016701310059c04640167013b0059c028c017d009782458025e0912009781c18025e0c9a009783398025e0ece009782168025e0c960097841a8025e01da009783768025e0876009782cc8025e0c76009783e38025e0aba009783ff8025e0fe6009783218025e0b42009782d18025e1036009784148025e1072009780b08025e02ea009783dc8025e0fca009783f38025e108a009783f68025e05fe0097814e8025e0302009781518025e00b60097821c80a62012b00e3004ac02a4012b048b004ac1224012b0383004ac1934012b0767004ac171c012b06ed004ac10ec012b0643004ac1684012b07bf004ac192c012b063b004ac1924012b0647004ac1664012b05a3004ac1124012b011d004ac0334012b00a7004ac016c012b0099004ac10e4012b05df004ac0134012b0095004bc158c012f08e7004bc1584012f055f004bc201c012f07bb004bc1fe4012f07c5004bc1fb4012f07e5004bc208c012f0175004bc2424012f07dd004bc209c012f02a9004bc0d3c012f0843004bc20e4012f02df004bc05dc012f02d7004bc1f5c012f01d5004bc0ec4012f028b041040256015200958071802560b320095831d802560f8e009582ae802560ffe009583f9802560fd600958412802560fbe00958245802560912009581c1802560c9a009583b3802560c960095841a802560dda00958225802560c86009582d0802560b460095840d8025610520095841c802560c12009580b0802560c1a00958385802561176009583dc8025608aa0095841080256108a0095848e8025605460095816f80256076202d6801fc038c007f001d001fc001c007f07b3001fc0044007f0017001fc122c007f0489001fc0e0c007f064b001fc03b4007f06ed001fc10ec007f064d001fc18ec007f0649001fc191c007f0643001fc167c007f0599001fc1684007f05a3001fc205c007f080f001fc1584007f0563001fc157c007f00f9001fc201c007f0673001fc11c4007f07bb001fc1d9c007f07f9001fc10b4007f07ed001fc1f94007f0823001fc05d4007f07dd001fc20a4007f08b1001fc2104007f0843001fc1aac007f02a3001fc1614007f0583001fc00fc012b0473004ac019c012b0529004ac0bfc012b029d004ac0c74012b0299004ac0c2c012b0439004ac03bc012b033d01654019e01c6006782398019e0c96006783218019e03f6006780fe8019e1066006782a98019e0e1e006781928019e07520067821180fb2007f00a9001fc038c007f07b3001fc122c007f0489001fc0e0c007f064d001fc19cc007f0767001fc0a8c007f042d001fc192c007f00ed001fc10ec007f0459001fc2154007f0859001fc217c007f0867001fc2174007f0865001fc21ac007f003f0033c14a400cf02ff0033c0a7400cf02990033c10e400cf00ef0033c016c00cf04ef0033c04c400e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4b7000bc132c002f03af000bc0e9c077500118071800460152001183d9800460916001182448004607060011837680046000e0011821d800460c86001182d0800460c8e00118406800460f7e00118326800460c960011831d800460c92001182cc800460b460011822c8004600220017800b80076003a003f801f802560b8e0095841a80256012a00a1807c802860d2600a1833a802860ac600a18310802860d1200a182518028611ce00a1808d802860ac200a182af80286100e00a183dd802860ff200a183f6802860fca00a183f0802860fbe00a1804b8028600b600a180888028610ba00a1823980286018e00a1827c80286063a00a1834680286067a00a181a3802860a0a00a1828c802860242) (ReplayFast.packedGroup 2 0x760152001d821f8007600fe001d803c800760102001d800b800760916001d8244800760706001d8376800760c9a001d8325800760c92001d8323800760c86001d82cf800760b42001d82d180076101e001d82b18007600ca001d807c80076113a001d833980076085a0766800bc1964002f065b000bc1274002f))))
def a13 : List (Nat × Nat) := [(8,0x6a833c0b8056028013809a02f011008003a00c), (11,0x35419e0a00300078026010), (14,0x38e0d506781680ac04d011008403a006), (51,0x74306a833c14409103981b409a02d), (75,0x75035419e0a3048816c03a01b), (89,0x38b871c1d60d506781c80da04d0168088024010), (99,0xe820ea06a833c14609103901b409a02d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b817f800ee0fca003b8411800ee0fba003b8421800ee0546003b814c800ee0872003b818e800ee08e2003b82d1800ee02ea003b8456800ee0afa003b82c1800ee101a003b83df800ee104e003b841c800ee114a003b832c800ee0b3e003b8484800ee05be003b806b800ee058e003b815b800ee0566003b80bb800ee00ca003b83e2800ee0732003b81d4800ee0232003b841d800ee01aa003b8149800ee0076004381e98010e103e004381248010e04a6004381338010e04be004381348010e04d6004380a68010e00ba004380e88010e0426004380218011e046e01a8801dc038c007700a9001dc1fb4007707c1001dc0c7400770471001dc0c2c0077068b001dc0f2c00770343001dc0d1c00770443001dc11f4007707c3001dc1dac0077081f001dc0a5400770253001dc21240077025d001dc00ec008f00fd0023401fe01c6007f8054801fe0c96007f841a801fe0b32007f831d801fe0f8e007f82ae801fe0ffe007f83f9801fe0fd6007f8412801fe0fbe007f8376801fe0c86007f833a801fe08e2007f8245801fe0912007f81c1801fe0c9a007f83b3801fe01da007f8225801fe0c92007f8323801fe0b42007f82d1801fe1036007f8414801fe1072007f8304801fe02c2007f80ba801fe0f72007f843e801fe0fca007f83f3801fe108a007f83f6801fe05fe007f8151801fe063a007f83fc801fe0532007f83dd801fe0872007f8403801fe0abe007f82b0801fe11ce007f803f80256123a009581658025601b2009580948025608a2009581e88025607a6009580518025610760095840f8025601aa0095814681cea00ff00e3003fc02a400ff02a3003fc182400ff044b003fc0b7c00ff02c7003fc0acc00ff07fb003fc0e9c00ff03a9003fc048400ff07d5003fc20ec00ff0293003fc035400ff0217003fc08940e15002f8071800be0152002f8325800be0f66002f8076800be0916002f8244800be0706002f8008800be085e002f82dd800be001a002f8007800be0012002f82d0800be0dda002f803e800be0c86002f833a800be0052002f8238800be0c9a002f83b3800be0876002f831d800be0c92002f8323800be0b3e002f82cc800be0b46002f840b800be101e002f82b0800be0ac6002f82af800be100e002f83dd800be0ff2002f83f6800be0fca002f83e0800be1046002f80ba800be05fe002f83ee800be1052002f8458800be1082002f8421800be0d56002f8151800be063a002f82c2800be0b06002f814c800be0872002f8017801fe087a007f8094801fe0596007f8039801fe067a007f8130801fe0616007f81e9801fe0aa6007f808f81e7a005f00a90017c038c005f04390017c1934005f07f90017c1fb4005f07e50017c208c005f07dd0017c210c005f031d0017c1ecc005f048b0017c1224005f03830017c1d9c005f02a30017c1864005f06150017c185c005f081d0017c1bb4005f06430017c192c005f06750017c2424005f02df0017c035c005f02c70017c0acc005f01770017c14e4005f03970017c0ea4005f05470017c0464005f01070017c20cc005f02930017c045c005f02270017c0994005f00d50017c085c005f00c30017c0d54005d00298054800a60b320029831d800a60f8e002982ae800a60ffe002983f9800a60fd600298412800a60fbe00298238800a60c9a002983b3800a60f6600298244800a608960029821d800a60c9600298324800a60c8e00298321800a60b3e002982d0800a60b4600298218800a60afe002983dc800a610f20029843e800a610fe00298422800a60052007f82d5801fe087a007f8094801fe0be2007f8302801fe0c12007f8306801fe02ea007f844e801fe0fca007f83f3801fe009a007f83f6801fe05fe007f806c801fe0ff2007f814c801fe07a2007f83dd801fe0596007f8403801fe08a2007f82af801fe0146007f82b0801fe11ce007f82b1801fe1036007f841d801fe01aa007f810c801fe044a00bc803ec038c00fb00a9003ec10ec00fb064d003ec192c00fb0649003ec191c00fb0643003ec172400fb058b003ec163c00fb05cb003ec127400fb04c1003ec203c00fb0835003ec0c7400fb0563003ec03e400fb0829003ec19cc00fb0605003ec182400fb0767003ec0a8c00fb02ff003ec0a6400fb007d003fc0b2c00ff033d003fc0c2c00ff03d1003fc0f4c00ff04cd003fc133c00ff00d5003fc086400ff011f003fc087c00b9007d8071801f60152007d824e801f60546007d82c7801f60b16007d821d801f605be007d8163801f60566007d8263801f60752007d808c801f6099a007d802e801f601aa007d810f80862002300a90008c038c002307b30008c122c002304890008c0e0c002306ed0008c112c002300070008c16640023063b0008c1f1c0023055d0008c1ffc002307f30008c1fac002306430008c1684002306470008c2034002307bf0008c19340023064b0008c168c002304590008c004400fb043f003ec04dc00fb0145003ec01fc00fb007d004ac01e4012b0081004ac005c012b003f004ac19d4012b0825004ac1d9c012b07df004ac10b4012b0035004ac0074012b05c7004ac20d4012b0065004ac20a4012b0161004ac05d4012b070b004ac1ee4012b0859004ac2104012b091d004ac2114012b0473004ac02cc012b084b004ac0aa4012b07e7004ac0bfc012b029d004ac0c74012b02b7004ac0c2c012b068b004ac0a54012b0343004ac110c0ed50065801f80196002e0065831d801960c9200658323801960ac6006583eb8019611ce006580bb801960ac2006583f2801960abe006583f680196100e006583dd81fe2003b00a9000ec1bb4003b0643000ec192c003b043f000ec01fc003b0079000ec0204003b003f000ec19d4003b0471000ec005c003b0489000ec122c003b0649000ec191c003b059f000ec1684003b080f000ec007400cb0065004ac05841161003f832c800fe0cb6003f8251800fe09ca003f8288800fe074e003f81d780eea006b07b3001ac1224006b057f001ac21e40069) (ReplayFast.packedGroup 3 0x7dd001dc209c007708ad001dc228400770843001dc161400770583001dc0a8c0077031d001dc0a6400770439001dc00ec0087043d0021c04a4008702cb0021c01cc008704510021c0cf4008700c90021c028c0087030b0021c02d4008700bf0021c0f44008700c1041d400ee01c6003b8054800ee0f66003b8245800ee0912003b81c1800ee0c9a003b83b3800ee0022003b8217800ee0dda003b8321800ee0c96003b833a800ee001e003b831d800ee0b32003b8324800ee0c8e003b821d800ee0b76003b8006800ee0012003b82d0800ee01da003b803e800ee0052003b8017800ee0b8e003b803f800ee0ac6003b8473800ee0ac2003b82af800ee100e003b83dd800ee0ff2003b83f6800ee0f82))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d0014c112c0053043b0014c190c005306470014c2034005307bf0014c19340053063b0014c1924005305990014c168c005306750014c1d9c005304710014c00a4005f002f001dc171c0077007f001dc158c007708e7001dc15840077055f001dc201c007707bb001dc1fe4007707ed001dc1f94007707c1001dc208c00770175001dc0bfc0077) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa90014c038c005305a10014c1ecc005304890014c1bb40053064b0014c03b40053048b0014c0e0c005300110014c10bc005305bb0014c00340053000f0014c00240053) (ReplayFast.packedGroup 0 0x53))))))
def a14 : List (Nat × Nat) := [(8,0x35419e05c02b014009c04d017808803a00c), (14,0x1c706a833c0b4056026808804201d), (20,0x6a833c14405c02b014009c04d017808804001d), (26,0x27008804201d009003c014004), (31,0x35419e0a3050018003c010), (50,0xe046ed06a833c140060024008803c010), (63,0xe061c706a833c14409c04601c80d805002680bc058022009004001c00a)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x471003cc20a400f3020b003cc01e400fb007d004ac024c012b081f004ac047c012b0709004ac016c012b05df004ac014c012b019b004ac1834012b015b004ac02ec012b087d004ac111c0145009380718024e01520093832e8024e0cb60093823f8024e068e0093803f8024e0816009382418024e08420093820c8024e08fa009383ec8024e1042009381168024e0256069e803ec02a400fb00e3003ec082c00fb000d003ec006c00fb00ad003ec018c00fb001d003ec067400fb00c5003ec034c00fb0599003ec18ec00fb07c7003ec157400fb07ff003ec1fcc00fb064d003ec192400fb0647003ec168c00fb07c1003ec1f9c00fb07ed003ec208c00fb07f9003ec1f7400fb07bb003ec210400fb0807003ec00ec00fb055f003ec066c00fb0561003ec119c00fb01c3003ec070400fb01b5003ec239c00fb04e9003ec208400fb07d5003ec107c00fb02e10362401e6015200798325801e60b8e0079841c801e6003600798006801e601a6007982d0801e60b460079808e801e6021a007980fe801e6014a00798384801e60bbe0079840f801e607fa00798479801e6025608208035c038c00d700a90035c190c00d705a10035c206c00d704730035c003400d7001d0035c006c00d700070035c197400d7064d0035c192c00d7063b0035c192400d7065b0035c191c00d705990035c205c00d7080f0035c158400d7055f0035c201c00d707bb0035c1fe400d707ed0035c1f9400d708230035c1f7400d708410035c01ac00f300f9003cc11b400f30079003ec17d400fb082d003ec207400fb007d0049c1f040127008b0049c11fc012703470049c1024012700890049c10640127012b04104022e0152008b80718022e0c26008b830b8022e08e6008b83258022e0c86008b82a98022e023e008b80fc8022e04aa008b80398022e1066008b82418022e0faa008b818f8022e0e1e008b81d280fb2011300e30044c19740113065b0044c11fc011304090044c120c011304190044c1d24104100818071802060c9a00818325802060cb6008183ea8020605c2075c803fc038c00ff065d003fc196c00ff047f003fc0d1c0811007d8071801f60152007d830c801f60c2e007d8239801f60cba007d8325801f60cb6007d80fd801f6023a007d80fe801f61066007d82a9801f60846007d8472801f6081e007d81ff801f60a72007d8090801f601320108803cc02a400f300e3003cc18ec00f30599003cc191c00f30649003cc205c00f30561003cc157c00f30807003cc1eec00f307f9003cc1fb400f30473003cc197400f3064b003cc196c00f3059f003cc168400f30459003cc22c400f30839003cc07c400f30733003cc07d400f3083b003cc1f0400f3081f003cc108c00f303470204401ae01c6006b8054801ae0c76006b82cc801ae0c8e006b8324801ae102e006b82b0801ae0abe006b8403801ae0f76006b83fc801ae0fda006b83f2801ae101e006b8321801ae0b42006b840d801ae08e6006b800d801ae001a006b8069801ae0866006b821d801ae0b46006b822c801ae0cd6006b801a801ae0be2006b8414801ae103a006b8023801ae00b6006b821c801ae00be006b83e0801ae00d6007982b6801e6085a00798027801e60092007983dc801e60ede0079829c801e612120079819e801e605fa007981a7801e6055a00798185801e6066e007981b9801e608020079807b801e600e605468035c02a400d700e30035c1fe400d707ed0035c1f0400d7043b0035c011c00d7005b0035c10e400d707b70035c1aac00d703910035c0bfc00d700790035c10f400d701290035c1bc400d700890035c14e400d7008b0035c160400d7033d0035c14cc00d7006b003ec0d2c00fb01c7003ec0cdc00fb040302aa401e601c6007983fc801e60fda007983e0801e605fe0079830a801e60c2e007983f2801e60cba0079832d801e6121200798154801e601ae00798049801e600e60079823f801e6068e00798205801e60812007981fe801e609060079834f8208200e700a90039c184c00e706170039c154c00e7028f012a4017e01c6005f80548017e08e6005f832e8017e0c96005f832d8017e03f6005f80fe8017e1066005f82a98017e0846005f82078017e0812005f81fe8017e06d208f6801ac02a4006b00e3001ac11c4006b063b001ac1664006b0647001ac1924006b0817001ac1584006b055f001ac201c006b07bb001ac1fe4006b07ed001ac11cc006b001d001ac112c006b043b001ac192c006b059f001ac1684006b05a3001ac224c006b08b1001ac20e4006b020b001ac00d400bf07c1002fc010c00bf0047002fc016c00bf0439002fc013c00bf0589002fc1f1400bf00b9002fc22d400bf033d002fc0bf400bf0821002fc100c00bf0455019b4011e01520047832e8011e0cb6004782298011e023e0047808c8011e103e004783e28011e0802040a8021c0074008706ab0021c05740087008d03c0400ee0152003b8071800ee0416003b8225800ee0876003b8306800ee02b6003b8385800ee0176003b8355800ee0262003b82c48016a006b00a9001ac192c006b0839001ac168c006b08eb001ac07f4006b00a5001ac1f14006b0401040f400a60916002980b181222003b043b000ec162c003b058f002f400460152001180038004608760011832380046101a001182cc800460b46001183d9800460dda0011800880076085e001d82dd80076001a001d8007800760012001d8017800760052001d821f8007600f2001d804080076003a0035800b800d600ca003582e3800d6006a007e8017c038c005f00a90017c192c005f06490017c191c005f06430017c1684005f04590017c19cc005f06370017c18cc005f06890017c128c005f04f90017c03e4005f011b0017c0c74005f05630017c1a2c005f030f0017c203c005f036b0017c0da4005f033d0017c0c44005f00970017c1414005f05190017c0f6c005f02490017c0ea4005f06c70017c0acc005f05110017c0a9c005f028f0017c1394005f02530017c06e410e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6b8003801ae0022006b800d801ae015a006b842b801ae08e6006b813b801ae04b6006b8087801ae018a006b8031801ae00ea006b8069801ae0896006b832e801ae0c96006b832d801ae0c86006b82d0801ae1036006b8035801e60b8e0079841a801e610720079803c801f6105a007d80f8801f60e66007d80fa801f60412007d8308801f61076007d840f801f60172007d8211801f60242007d803f801f60812007d81a08148200f300a9003cc190c00f305a1003cc206c00f3064b003cc171c00f30839003cc20d400f30459003cc003400f3001b003cc02b400f30857003cc11cc00f30063003cc007400f30277003cc067400f300c5003cc034c00f3044b003cc10ec00f305a3003cc19ac00f3) (ReplayFast.packedGroup 2 0x3ac02a400eb07f9003ac1fb400eb07e5003ac003400eb0433003ac10ec00eb05a3003ac116400eb0449003ac047400eb010d003ac1db400eb0709003ac10e400eb0053003ac013400eb07b7003ac1f1400eb0909003ac0e4400eb02a9003ac0c1c0531006b8054801ae01c6006b822c801ae001a))))
def a15 : List (Nat × Nat) := [(8,0x1aa0cf02e01580a004e02680bc04401d), (14,0x23805c010007402600c), (20,0x71c19e04f), (23,0xe606a833c14608c03601700ac04d02500b003a010), (26,0x3a0955025c11c07583540e406d02e01680ac04f02680c005e022010007401c00c), (29,0xaa812e08e019c0b804f02380c005e02000e8038018004), (33,0x2aa04b823811a037019c0b805a01800bc04001d0070030014004), (35,0x1dacc900ec075835407a01d), (47,0x1d0c1d60d503981b409e04d01800b403a011), (53,0x70306a833c14405c02b014009a02f011008003a011), (57,0x5f01f80d503981840b803c), (58,0x1920aa811c075833c0b805b028013406002d011007402200e), (63,0x10007e83b01aa0ad), (64,0x6ef080035419e09f038018009e01e), (68,0x76b0bf03f41d80d505e01cc09e03e), (69,0x74337785f01f80d506782b4144073036817009a01d), (73,0x76b0bf03f41d80d5056819c09e02f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81b000dc20e40037001b0050c03e40143082d0050c19bc014308250050c208c0143091d0050c1f7c014307e50050c2114014307ed0050c1fe4014307bb0050c201c0143055f0050c1584014308e70050c01d4014300950050c11cc014301f10050c07d4014301f70050c20ec0143081f0050c1f9c01430423003f402560152009580718025608d200958325802561072009582cc802560c76009583e3802560aba009583ff802560fe60095822c8025610ca009584358025603aa009580b8802560906009580a380256051e0095809f8025610760095846580256103e009583f38025607ae007e800dc02a4003700e3000dc171c0037064b000dc190c003705a1000dc206c00370839000dc20d4003705c9000dc008c003705a3000dc1c44003706bd000dc10c40037043b000dc16640037063b000dc1f1c0037055d000dc1ffc003707f3000dc1fac0037064d000dc192400370647000dc11640037066b000dc19cc0037001b004ac20a4012b0825004ac2474012b07e5004ac1f7c012b07ed004ac2114012b07f9004ac0b7c012b07bb004ac201c012b055f004ac1584012b08e7004ac01d4012b006b004ac0a0c012b01dd004ac09a4012b0865004ac11cc012b0079004ac1f9c012b031d004ac024c012b0181004ac207c012b005b004ac07e4012b028f004ac014c012b05e5004ac20ec012b07fb004ac1c3c012b03a9004ac0bf4012b033d004ac2404012b02b1004ac0fbc012b030d004ac0f24012b046f004ac0bcc078d00798071801e608e600798325801e61072007980fd801e603fa00798052801e610760079840f801e60d02007981d4801e6064a0079821180fb200eb00e3003ac0b7c00eb0659003ac196c00eb07d5003ac0ebc00eb03a701dd401ae01c6006b8339801ae0c96006b841c801ae0c86006b80b8801ae1076006b8387801ae0752006b8192804ca00c700e30031c004400c700230031c168c00c707110031c1af400c7000d0031c001c00c7064d0031c192c00c7063b0031c192400c706470031c190c00c705990031c168400c704590031c205c00c7080f0031c158400c705630031c157c00c7081b0031c201c00c707bb0031c1fe400c707ed0031c1f9400c709090031c006c00c700f90031c19bc00c7046d0031c208c00c707dd0031c210400c7083f0031c172c00c7001d0031c0b7c00c708350031c044400c701dd0031c217400c700170031c236c00c700310031c11cc00c704690031c075400c701f50031c130400c704830031c01fc099d001b80718006e0152001b80118006e1212001b83218006e0b42001b840d8006e0b46001b83888006e0d7a001b83268006e0c96001b822c8006e0cd6001b83398006e1046001b83ee8006e1082001b841f8006e0b96001b800e8006e05be001b841a8006e1072001b813c8006e0222001b80ee8006e10ba001b800b8006e1052001b80188006e08e6001b82348006e03aa001b82608006e051e001b80498133a001b00a90006c038c001b00110006c001c001b043b0006c190c001b05a10006c191c001b080d0006c1efc001b064b0006c18ec001b06490006c1664001b04590006c034c001b000d000dc006c00c700ad0031c018c00d708570035c01ac00eb066f003ac19cc00eb0637003ac18e400eb0689003ac03e400eb011b003ac158c00eb005b003ac239c00eb080f003ac10e400eb0053003ac013400eb0561003ac141400eb04e5003ac157c00eb034f003ac201c00eb033b003ac1eec00eb033d003ac01e409f1006b8054801ae01c6006b822c801ae001a006b8003801ae0022006b800d801ae015a006b842b801ae08e6006b8031801ae003a006b80ed801ae018a006b8069801ae0896006b8321801ae0b42006b8323801ae101a006b83df801ae1032006b8326801ae0c96006b831d801ae0c92006b82cc801ae00d6007582b1801d611ce00758407801d60ac2007582e3801d60abe0075841b801d6100e007583dd801d60ff2007583f6801d60fca00758411801d60fba00758420801d600ea0095833a8025608da0095803c802560f820095804a80286014200bb840f802ee107200bb8488802ee119200bb80f8802ee0c2200bb805c802ee116a00bb82a7802ee08aa00bb8092802ee025200bb83ed802ee0e1e00bb83fe802ee121200bb820e802ee076200bb81fb81042014300a90050c18ec014305990050c1924014306470050c158c014308e70050c15840143055f0050c201c014307bb0050c1fe4014307ed0050c1f940143000d0050c10ec014305a30050c047c014307090050c016c014307b70050c10e4014305df0050c0134014309090050c0aa40143007d0050c1f5c0143028f03a64025601c60095803f80256090600958212802560fae009580da81d3200f300a9003cc038c00f305c7003cc11cc00f3000d003cc192c00f30459003cc07ec00f3010d003cc1ccc00f301fd003cc1e4400f30053003cc20ac00f307c5003cc20e400f300a5003cc20ec00f3081f003cc0ffc00f304230472401d601520075831d801d60b3200758324801d60c8e007582b1801d611ce007582b0801d60abe00758403801d60f76007583fc801d60fda007583f2801d60b8e0075822c801d6001a0075800d801d6015a0075842b801d608e60075810e801d603b6007580ce801d6018a00758031801d601a60075821d801d60c86007582d0801d60f7e0075840c801d60c96007582d1801d60cd60075803a801e60f820079803c80256104e0095841c80256008e009583848025600b6009583db802560872009582ef80256009a009581c88025605fe0095848480256016e00958154802560fae007d8071801f605c200f6803cc02a400f300e3003cc1fe400f307ed003cc1f9400f305c7003cc10ec00f3064b003cc196400f3065b003cc082c00f3003b003cc066c00f30467003cc177c00f301c3003cc06d400f3005b003cc242400f307d7003cc04c400f3013f003cc011c00f302e1003cc0eec00f30781003cc0e9400f30607003cc08541079) (ReplayFast.packedGroup 3 0x4cd000fc1c3c003f03a9000fc0fb4003f0377000fc1074003f014b000fc2084003f01bb00354006e001a001b80088006e000e001b83268006e0c76001b83248006e0c8e001b82cc8006e0b46001b83888006e003e001b80108006e00c6001b82e48006e1082001b83ee8006e003600a182b18028611ce00a182b0802860abe00a18403802860f7600a183fc802860fda00a183f2802860fc200a18411802860fbe00a1830e802860c420846800dc038c003705a3000dc1c440037064d000dc172400370841000dc1f740037064b000dc171c00370835000dc008c003706bd000dc16640037063b000dc1f1c0037055d000dc1ffc003707f3000dc1fac00370649000dc191c00370643000dc16840037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f813c8007e0222001f80ee8007e10ba001f80188007e08e6001f82608007e003e006384168018e03e2006380fa8018e099a006382678018e0846007e800fc02a4003f00e3000fc0c74003f0473000fc190c003f05a1000fc206c003f064b000fc172c003f0839000fc20d4003f066b000fc19cc003f0829000fc024c003f04cf000fc07e4003f) (ReplayFast.packedGroup 1 0x1f80718007e0c86001f82d08007e1036001f83258007e08b2001f82e58007e093a001f800e8007e106a))))
def a16 : List (Nat × Nat) := [(6,0x35419e05c02b014009a02f011008003a011), (13,0x6a833c0b8056028013405e022010007401e00c), (15,0xe060d506781700a004f026812805e02000e804c02000c), (53,0x3a085801d60d506782440e406102f01700a0020), (58,0xdde0d5067827c122060), (60,0x741075835419e09103901b409a02d), (62,0x3841aa0cf04f826811c01e), (74,0x1d04ba20d503901b00d606102f01700a004d02500bc04000c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf8071802fe015200bf830a802fe0c2600bf8337802fe0cba00bf8325802fe0cb600bf8321802fe089200bf808e802fe019a00bf8053802fe017600bf804c802fe08fe00bf829c802fe068200bf8044802fe0daa00bf8387802fe075200bf8192802fe084600bf8369802fe081a00bf8237802fe078200bf81df802fe07fe00bf828f802fe0aa200bf8398802fe01fe023a8044c038c011300a90044c11fc0113065d0044c196c011304090044c0224017f0419005fc04ac1041004f80548013e08b2004f80038013e10d6004f84328013e10d2004f84338013e0c96004f83218013e0b42004f83238013e0c92004f84078013e0ac6004f80188013e01f2004f82368013e0022004f80068013e003e004f831d8013e0b32004f840b8013e0ac2004f82af8013e100e004f83dd8013e0ff2004f83f68013e1036004f832e8013e0cb2004f82cf8013e1072004f84588013e0412004f801a8013e0f82004f8027802fe009200bf81eb802fe107600bf806a802fe043200bf810b802fe08de00bf80f7802fe090600bf8144802fe0fb200bf8410802fe07ea03fa8027c038c009f00a90027c0044009f02090027c190c009f05a10027c158c009f081b0027c192c009f08390027c0034009f064d0027c1fe4009f07ed0027c1f94009f066f0027c208c009f07dd0027c210c009f046d0027c167c009f081f0027c047c009f004f005fc120c017f0253005fc1e64017f0821005fc1074017f083b005fc0354042d004f80718013e009e00bf83ea802fe05d600bf81d381b1a009f00a90027c038c009f081f0027c1fe4009f07ed0027c1f94009f04690027c0a3c009f01d50027c094c009f04670027c06f4009f01bb0027c11f4009f02470027c2424009f08210027c1f14009f034f0027c0fa40e31004980718012600fe0049824180126084a0049820c801260faa0049841080126037601d4801ac02a4006b011d001ac0334119500318071800c6000e00318008800c6001a00318323800c60c9200318407800c60ac60031800f800c60c76003182cc800c6102e003182b0800c60abe00318403800c60f76003183fc800c60fda003183f2800c6087600318326800c60c9600318321800c60b42003182d1800c60cd600318339800c61046003183ee800c6108200318421800c6006200358239800d6006a004982f88012610520049840e8012600ce00498023801260a520049818e801260092004f802d8013e009e00bf82a9802fe011600bf80fc802fe04d200bf8419802fe0e1e00bf81d4802fe07da00bf8214802fe083a00bf82a3802fe104200bf80dd8040a009f00e30027c14a4009f031d0027c1974009f065b0027c11fc009f03470027c0284009f040b0027c14e4009f06850027c013c017f030b005fc0a740f6d0049807180126015200498335801260b4200498321801260ac6004982f88012610520049840e8012608e6004983398012604f20049812f801260116004981a3801260142004980448012602420538801ac02a4006b00e3001ac00c4006b0473001ac0034006b064d001ac001c006b0011001ac191c006b0649001ac203c006b0563001ac007c006b063b001ac1664006b0817001ac1584006b055f001ac201c006b07bb001ac1fe4006b07ed001ac1f94006b0673001ac208c006b07dd001ac210c006b0841001ac11c4006b0643001ac1684006b081b001ac006c006b064b001ac167c006b05a3001ac20e4006b08b1001ac01e4006b020b001ac1f04006b031d001ac02fc006b0049001ac078c006b0283001ac00d4018301470060c04d4018300d50060c20ec0183070f0060c0ea4018303ed0060c0fbc018304290060c0f240183041d0060c1f54018307d90060c20840183022d0060c06ec04dd00bf8071802fe063a00bf8321802fe0b4200bf82b1802fe103600bf8325802fe107200bf8239802fe0ce600bf813c802fe03ba00bf8049802fe103e00bf80fc802fe107600bf8387802fe075200bf81f6802fe085200bf820e802fe0faa00bf8410802fe0376006a8018c02a40063066b0018c18ec006305990018c191c006306490018c205c006305610018c157c006308070018c1eec0063080f0018c158c006300110018c001c006306430018c1684006304590018c219c0063085d0018c216c006308690018c21ac00630031005fc17c4017f0829005fc2074017f00bd005fc14a4017f00bf0060c0f44018303d30060c20cc018305530060c0354018302070060c0a34042d00bf8071802fe015200bf8023802fe017600bf81a3802fe014200bf8044802fe02420538805ec038c017b00a9005ec10ec017b065d005ec196c017b0449005ec0474017b00cd005ec029c017b005b005ec111c017b0099005ec10e4017b0539005ec02ec017b047f005ec1004017b0341005ec1034017b0363019b402ee0f3e05528050c038c0143065d0050c196c0143047f0050c1004014303410205400c601520031822c800c6000e00318435800c610ca00318434800c610ba0031842c800c6001a00318326800c6002200318323800c60c9200318407800c60ac60031800f800c60c76003182cc800c6102e003182b0800c60abe00318403800c60f76003183fc800c60fda003183f2800c60ce600318411800c60fba00318421800c6108200318238800c60c86003182d0800c610360031800d800c60c96003182cf800c60b4600318449800c6107200318458800c6041600318018802860f8200a180248028607a200a181e980286107600a1840f8028601aa00a181468085a009300a90024c038c009307f90024c1fb4009307c10024c0c740093064b0024c20e4009307e50024c10ec009300470024c016c009304390024c018c009300490050c1bc4014307b70050c1f140143029d0050c0bfc0143033d01854018e01c6006383258018e1072006384848018e054e0063816f8018e00ea006380358018e08ce006380dd8018e05ae006381ae82082006300a90018c11240063011d0018c0334006300a70018c026c0085) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x423003f4013e0152004f80068013e0c9a004f80038013e0022004f83238013e0c92004f84078013e0ac6004f800f8013e0c76004f82cc8013e102e004f82b08013e0abe004f84038013e0f76004f83fc8013e0fda004f83f28013e0c96004f83218013e0b42004f80188013e01f2004f83378013e1046004f83ee8013e1086004f832e8013e0cb2004f822c8013e10c6004f84338013e10b6004f84348013e10ca004f84358013e009e00bf82fa802fe105a00bf840e802fe017e00c5829480316018200c580248031607ae00c584198031601aa00c5810380316043200c5810b8031608de00c580f780316090600c58144803160aa200c582aa8031607ea03fa8060c02a4018305530060c047c0175) (ReplayFast.packedGroup 2 0x17f00e3005fc11cc017f063b005fc1664017f0647005fc1924017f0817005fc1584017f055f005fc201c017f07bb005fc1fe4017f07ed005fc190c017f05a1005fc203c017f0563005fc206c017f064b005fc167c017f0839005fc22c4017f01f1005fc07d4017f01f7005fc20ec017f081f005fc1f04017f))))
def a17 : List (Nat × Nat) := [(24,0xeb06a833c0b805a02b014009a02f011008003a00c), (26,0x4b00d604d01780b403a00c), (36,0x1dacdde16007e83b01aa0ad02e014009e020), (39,0xd506781b00b805a02b014009a02f011008003a00c), (49,0x3a09bbcba0160075835419e09a04881c80b8050027808804001e), (68,0x76b0bf03f41d80d505e01cc09e02f), (80,0xfd07603ac1aa0bb), (93,0x5f01f80d503981b00b803c), (94,0x17c09604701d60d503981b00b802f016808003a00c), (95,0xd503901b40cc05a02b0134044012), (96,0x5f01f80d503981b00b801d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef8077803c6090600f1809f803c601ce00f1802d803c60a9e00f18026803c6052600848077c038c01df00e90077c039c01df04290077c1f5c01df01b50357403a6015200e982a7803a601aa02168073c192c01cf06430073c11dc01cf070f0073c0ea407d900df80548037e087600df808f8037e00b600df80268037e0bca00df80428037e051e0252806cc02a401b300e3006cc171c01b3043b006cc192c01b30839006cc207c01b3011f006cc016c01b3004d006cc179401b30253006cc120c01b3028d006cc0a3c01b30285006cc20ec01b30821006cc0f8c01b300d3006cc0c7c01b303ed006cc0ea401b303a502554034e01c600d3832c8034e0cb600d382528034e09d200d382928034e075200d381d88034e05be03ba8053c038c014f00a90053c013c014f05c70053c10ec014f06430053c1684014f07bf0053c2064014f064b0053c18ec014f06490053c191c014f05990053c026c014f00a70069c158c01a708e70069c158401a7055f0069c201c01a707bb0069c1fe401a707c50069c1fb401a707c10069c0f5c01a700bf0069c232401a700d3006cc20f401b300d5006cc085c01b3013f006cc0a4c01b3005b006cc0134010900d380718034e015200d380278034e0c7600d383248034e0c8e00d382b18034e11ce00d382b08034e0abe00d384038034e0f7600d383e28034e068200d3823f8034e087600d3832e8034e0cb600d3806980366090600d9809f80366081a00d9802d8036607fe00d9802680366104200d981458021201a700e30069c0d0401a7047f0069c032401a7040d0069c109401a707d70069c06d40d5d00c980548032608fa00c981ff80326104200c980e08032602560270805fc038c017f00a9005fc0d04017f047f005fc1974017f064b005fc196c017f0839005fc20ec017f00d5005fc081c017f0217005fc120c017f0289005fc1034017f03ff04104029e015200a783258029e0b8e00a7841a8029e0cba00a7832c8029e0c8600a782d08029e103600a7841c8029e014e00bf81e9802fe07ae00bf807c802fe105a00bf841d802fe041200bf806a802fe043200bf810b802fe08de00bf80f7802fe090600bf8144802fe0fb200bf8410802fe07ea03fa8053c038c014f00a90053c171c014f064b0053c190c014f05a10053c206c014f08390053c11fc014f08350053c1974014f065b0053c1164014f04f90053c1294014f05210053c0d04014f00a7005fc11c4017f0209005fc03e4017f06d5005fc11dc017f070f005fc108c017f03a9005fc0c94017f040d005fc0fac017f047d005fc0ffc017f03bf005fc14ac017f0731005fc0704017f012b01384029e015200a7823f8029e0cba00a7832d8029e0c8600a784168029e11b600a7833f8029e079a00a781058029e081a00a782938029e090600a7806a8085a013700e3004dc022c0137007f004dc120c01370425004dc0264013707d7004dc06d40d5d009980718026601520099832d8026608fe0099832e80266068e009982058026608fa0099803f80266083200998241802660c96009982e380266106a009983218026610360099841c8026601260099846d8026604120099841080266038200998095809c2011700e30045c11fc0117065d0045c196c011705210045c0d04011704090045c120c011704250045c1494011701b503574013e0152004f821d8013e00a6004f808c8016a006300a90018c038c006304590018c21ac006308650018c21a40063085d0018c2184006308590018c1724006305c70018c10ec006306430018c1684006307bf0018c192c0063063b0018c1924006306470018c1664006305a30018c11240063011d0018c0334006300a70018c00d40063005b0018c111c0063009b0018c0264006304390018c177c0063004d0018c17940063004f0018c00c40117008b005fc158c017f0085005fc239c017f06af005fc1584017f0139005fc0a2c017f055f005fc23cc017f0807005fc2324017f07bb005fc20e4017f07c5005fc2084017f0341005fc0d44017f03ff019b4022e0c96008b841a8022e0c86008b840d8022e105a008b846d8022e079a008b81058022e1076008b80cd8022e0c0a00dc8027c038c009f00a90027c0474009f04590027c21ac009f00cd0027c1124009f00a70027c026c009f00350027c2194009f08610027c2164009f06430027c1684009f07bf0027c192c009f05990027c168c009f004f0045c0214011706af0045c04e40117028f0045c23cc0117081f0045c20e4119100858071802160c7600858324802160c8e008582b18021611ce008582b0802160abe00858403802160f76008583fc802160fda008583f2802161212008580328021605c207d68027c02a4009f00e30027c0334009f011d0027c192c009f08350027c190c009f05a10027c168c009f081b0027c236c009f08390027c082c009f081f0027c23cc009f013903c6400c6015200318071800c60b320031831d800c60f8e003182ae800c60cba00318324800c60cb600318323800c60b420031823f800c60062004f82b18013e11ce004f82b08013e0abe004f84038013e0f76004f83e28013e0682004f82048013e0906004f81bb8013e0d5e00648018c192c006308350018c190c0063081b0018c20b4006300a10018c129c006307950018c01ac006302a70018c01f40a6d001f80718007e001a001f80088007e000e001f83268007e0c96001f831d8007e0c92001f83238007e0c86001f82cc8007e0b42001f840b8007e101e001f82b08007e0ac6001f82af8007e100e001f83dd8007e0ff2001f83f68007e0fca001f800f800c60062004f807c8013e0cde004f82368013e1046004f83ee8013e1086004f80278021608e60085805f802160bea0085841680216103a00858033802160a520085818e80216018a008582a9802160116008580fc8021604d200858419802160e1e008581d48021607da0085821480216083a008582a3802161042008580dd80212018b00e30062c0d1c018b00490062c0a0c0111) (ReplayFast.packedGroup 4 0xc6015200318071800c60b92003182e3800c608960031821d800c60c86003182d0800c60f7e00318326800c60c960031831d800c60c9200318323800c60b32003182d1800c608b20031842c800c610c200318433800c610ba0031842d800c610d200318432800c6006200a78053802e601b200b98069802e60ac600b9806f802e611ce00b9828c802e6095e00b9840f802e60ac200b9841c802e60abe00b98464802e6100e00b983dd802e60ff200b983f6802e60fca00b98411802e60fba00b98420802e601e200b980a3802e6027200b9809f802e6017200f383c0803ce00b600f382c4803ce0bbe00f38355803ce0b0a019a8078c038c01e300e90078c0ea401e300ef0078c1f5c01e302eb0078c10a40d8d00ef80da81aba01a700a90069c171c01a7043b0069c197401a7064b0069c196401a706430069c206c01a708390069c207c01a7011f0069c016c01a7004d0069c179401a702510069c094c01a7022b0069c120c01a7028d0069c0a3c01a702850069c1f6401a7083b0069c208401a700d30077c0f4401df00f90077c0efc01df03f501fd4036601c600d98054803660b9200d9821d803660c8600d982d0803660f7e00d98326803660c7600d98324803660c8e00d982cc8036601b200ef840d803be11d200ef8464803be0ac600ef8473803be0ac200ef82af803be100e00ef83dd803be0ff200ef83f6803be0fca00ef83e0803be104600ef83ee803be108600ef818e803be01be))
def a18 : List (Nat × Nat) := [(15,0x6a833c0b805a02b014009a02f011008003a00c), (24,0x6ed06a833c0d805c02d814009e04d02500bc04402000e804001c00c), (39,0x4700b805b01d808003a00c), (66,0x702376835419e060024008803c010), (69,0xb003f41d80d505601700b605002780e8058020), (76,0xe0617e07e83b01aa0ad032016c09e02f), (77,0x1bb42fc16007e83b01aa06402e016c0a004f01d00bc058020), (95,0x1d042e00fd0780354176072036014009e02f), (98,0x3b59bbc1fa0ec06a82b40e605c028013c05e020), (100,0xed617e07e83ec176080037016c09e02f), (115,0x8003c41d80d506782c0144091), (116,0x2e00fc078035410007c03701b00a002f), (119,0xb002000c205c02d814009e020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e7001dc15840077055f001dc201c007707bb001dc1fe4007707ed001dc1f94007707c1001dc01dc0077004f001dc1f140077033d001dc0134007701b5001dc03bc007701e3001dc0a0c007701eb001dc00ec00a3011f0028c07e400a301f50028c02e400a3005b0028c242400a30051005ac01b4016b0515005ac20ec016b0823005ac2324016b0911005ac1f74016b019b005ac2104016b015b0355401b601c6006d818f801b60d1a006d8411801b60fba006d8420801b61086006d83db801b6054e006d816f801b60752006d814e80aca007700e3001dc02a400770473001dc20640077064d001dc192c00770519001dc12bc0077081f001dc208c00770839001dc1f74007708c9001dc21040077019b001dc00ec00db083d0036c029c00db04270036c107400db05570036c156400db012b0036c09bc00db02710036c08b400db060f0488400ee0152003b82d1800ee01aa003b80f8800ee007609108026c02a4009b00e30026c11cc009b05c70026c192c009b06490026c1964009b065b0026c0214009b07d70026c10f4009b01290026c070c009b004d0036c02e400db006d005ac047c016b086f005ac12bc016b081f005ac11f4016b060f005ac0bac016b03a7005ac20e4016b03bb005ac20ac016b039d005ac0e84016b02fd01e5401de01520077803b802d603ba00b58077802d6010a00b5821e802d6025200b580e1802d6009a006c8051c02a4014700e30051c11cc0147064b0051c171c014708350051c17240147044b0051c10ec014705990051c18ec014707c70051c1574014707ff0051c1fcc014707eb0051c190c014705a10051c168c0147081b0051c20e40147081f0051c047c014701f90051c07d4014700b90051c20ec0147082d0051c236c014706730051c082c014708250051c1f7c014700d90051c013c0147005b0051c177c014700510051c1794014700df0051c10a4014704270051c1074014707d90051c20840147022d0051c04ac014707a90051c09fc014702810051c0a0c0147019b0051c03bc0147060d0051c056c014705250051c14dc014700b50051c21f4014702fd00514037e0b9200df83268037e014e00df80698037e108a00df80778037e0d5600df80f58037e02b6019a806cc02a401b300e3006cc09e401b301dd006cc03bc01b300d3006cc10a401b30427006cc107401b30549006cc152c01b3022d006cc070401b3024303d44034e01c600d3832d8034e014e00d3824f8034e095600d3817081d6a014f00e30053c0c9401cd008b80718022e0152008b80298022e0062008b82398022e0b92008b82cc8022e0c76008b83e38022e0aba008b83ff8022e0fe6008b832e8022e0cb6008b823f8022e011600a782418029e027e00a7803f8029e081200a7805c8029e09f200a783f38029e094a00a781b38029e06d200a780bb8029e01ce00a782928029e052605268045c02a4011700e30045c11fc011704730045c17240117065d0045c19340117063b0045c19240117065b0045c191c011705990045c168c0117008b0053c158c014f08e70053c1584014f055f0053c201c014f07bb0053c1fe4014f07ed0053c1f94014f07c10053c0d1c014f007f0053c102c014f03750053c1094014f047d0053c1a34014f07d70053c208c014f01b50053c03bc014f07dd0053c0774014f08730053c2104014f08430053c013c014f00510053c1edc014f07c50053c0a74014f02fb01854022e01c6008b823f8022e08e6008b83258022e0b8e008b841a8022e0cba008b832d8022e0c86008b82d08022e1036008b841c8022e014e008b80278022e011600d381418034e013200d382908034e014200d381a08034e105a00d382058034e041200c88045c038c011706430045c16840117081b0045c11cc0117064b0045c171c011708350045c03bc0117008b0069c01fc01a704250069c108c01a705370069c20ec01a700a10069c07c4105900a780718029e04f200a780ee8029e013200a780778029e094a00a782928029e05d600a781d38029e084a06c68029c038c00a700a90029c00c400a704730029c171c00a7043b0029c190c00a705a10029c1efc00a7064b0029c116400a704490029c07ec00a7011d0029c07dc00a701fd0029c02e400a700530053c13c4014f054f0053c1464014f04af0053c207c014f02a70053c0b7c014f070f0053c0ea4014f03250053c039c014f08390053c0acc014f04830053c10a4014f041d0053c206c014f08c90053c20ac014f07710053c18b4014f07d70053c1564014f062b0053c0f2c014f01b50053c03bc014f012b0053c11f4014f028301384014e01520053808e8014e0172005380188014e03fa005380fb8014e03f6005382398014e0b8e005383218014e0b42005383df8014e0cba0053831d8014e0c920053832d8014e0c8e005382cc8014e019a005380538014e0906005382078014e08fa005380698014e0ac6005380428014e11ce005380da8014e0ac2005382af8014e100e005383dd8014e0f8a005380298036610e2004e8069c11f401a701f70069c192c01a705c70069c20d401a706490069c190c01a705a10069c206c01a7082d0069c01e401a703fd0069c12c401a704a70069c070401a700530069c21c4009d00a780548029e0c8600a782d08029e0f7e00a782e38029e08e600a780fd8029e03ee00a780fe8029e019a00a7808e8029e017200a7831d8029e0c9200a783238029e0b3200a780538034e0ac600d380428034e11ce00d380778034e0ac200d380ee8034e0abe00d380278034e100e00d383dd81f12019b00e30066c1974019b064b0066c196c019b00a10066c0d04019b082b0066c1024019b0423041d402e6015200b9821d802e6087a00b98094802e6038600b98026802e600b600b9803b801b2014f00a90053c07dc014f00cd0053c11cc014f064b0053c171c014f08350053c190c014f05a10053c206c014f082d0053c0294014f00790053c0284014f047d0053c0ff4014f04b10053c129c014f01c10053c04ac0ebd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x170800dc038c003700a9000dc003400370011000dc001c00370647000dc203400370599000dc006c003f001f0018c171c00630031001dc11cc0077008b001dc00ec009b04830026c04fc009b00b90026c013400a300850028c0a4c00a3028f0028c153c00a305190028c029c095d004d8054801360906004d8239801360c96004d841a801360c86004d82d0801361036004d841c80136103e004d80fc8013603ea004d8147801361076004d8416801360ce600d2801dc038c007700a9001dc022c00770053001dc00c400770473001dc1724007705c7001dc10ec00770643001dc1684007707bf001dc19340077064b001dc18ec00770649001dc191c00770599001dc168c007700a3001dc158c0077) (ReplayFast.packedGroup 2 0x1f80548007e01c6001f832e8007e0c9a001f83258007e0c92001f832d8007e08fe001f81a38007e00fe001f82058007e06ea001f82128007e0832001f82118007e08fa001f83468007e0616001f83ea8007e1046001f83428007e0fba001f82028007e05f6001f83db8007e1082001f82e58007e09a2001f82668007e017e001f80dd8007e0452))))
def a19 : List (Nat × Nat) := [(13,0x35419e05c02b014009a02f011008003a00c), (15,0xe826ef2e803f41d80d505682300d805c028013c05e02c0110080014004), (54,0x5d007883b019e0bc056827c1240220090040014004), (83,0x4001e20ec06a833c144091), (92,0xb805b02780f005e02000f807401c00c), (102,0x71707e83b01aa0bb03e01c80e006a)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x71b002ac06f400ab04ef002ac0b7c00ab02b3002ac0ea400ab00550045c03540a9900778326801de093a0842802ec038c00bb0429002d401360152004d8321801360b42004d8323801360c92004d8407801360ac6004d840d801360b46004d8008801360036004d8217801360b76004d8007801360012004d831d801360b32004d840b801360ac2004d82af80136100e004d83dd801360ff2004d83f6801360fca004d83e080136003e004d801880136023e004d800380136001a004d8017801360c96004d8026801760506005d81148017604d2005d81298017600ba0077841d801de01aa007781038085a00bb00e3002ec02a400bb0643002ec206c00bb064b002ec20e400bb0835002ec016c00bb0427002ec107400bb07d9002ec208400bb012b002ec083400bb01bb002ec090400bb026f002ec08b411b5002f8337800ba00b7064d002dc208c00b700a7002dc1f7400b7049d04214014e01c6005382338014e0376005384108014e06ba00228026c038c009b00a90026c11a4009b06430026c1684009b06470026c1924009b080f0026c158c009b081b0026c168c009b00110026c006c009b042f0026c16ec009b000f0026c0024009b063b0026c1664009b08170026c1584009b055f0026c201c009b07bb0026c1fe4009b07ed0026c1f94009b07c10026c007c009b00310026c047c009b00210026c192c009b08390026c0034009b044b0026c001c009b06af0026c0744009b04670026c1c6c009b01970026c06f4009b01bb0026c2424009b08210026c0d74009b004d0029c20ec00a700d50029c085c00a7026b0029c094c00a7047d0029c014400a703750029c0ddc00a703710029c0dac00a7041b0029c1a3400a7030b0029c1f6400a708230029c111c00a701a70029c1cec00a708490029c049400a706bb0029c0ae40ff900518325801460c860051820a801460e3200518374801460cf6002e8026c038c009b06430026c1684009b06470026c1924009b080f0026c158c009b081b0026c192c009b08390026c2084009b08350026c00c4009b059f0026c168c009b04770026c0c7c009b03e30026c1074009b00230026c0fb4009b03f10026c1044009b047d0026c0ea4009b046f0026c11e4009b06770026c094c009b049d0026c20a4009b089d0026c023410ed003b8071800ee0152003b841c800ee03ba003b810f800ee04be003b8357800ee04a6003b8233800ee0e36003b80de800ee0376003b823e800ee1212003b8410800ee06ba003b8011800ee1076003b806a8085a004700e30011c0f8c0047041d0209400860c76002182cc800860c8e0021832480086102e002182b0800860abe00218403800860f76002183fc800860fda002183f280086101e0021800d800860012002180068008600220021821d800860b3e002182d1800860d7a00218011800860042003b8484800ee113a003b82c5800ee0b1e003b824e800ee00ba003b803a800ee03ba06ae8018c192c006305530018c207c1071) (ReplayFast.packedGroup 4 0x4770045c0a3c011707e50045c0fac011706770045c0efc011703c10045c1f64011707e90045c0344011700ff0045c0154011706af0045c07a4011702690045c0534011702530045c11540117012b0045c11f40117041704104015601c60055823380156037a005580dd801561212005584108015606ba04108026c02a4009b00e30026c190c009b081b0026c192c009b08390026c20d4009b08230026c1f74009b00770026c0c74009b064d0026c191c009b03470026c0f4c009b03d70026c20b4009b083b0026c0824009b00d50026c0a4c009b02170026c08a4009b06af0026c119c009b01bd0026c06ec009b09090026c2084009b02df0026c0a9c009b04190026c0d74009b06e90026c0b54009b02b70026c0de4009b04110026c10dc009b06230026c0afc009b032b015e4003e01c6000f832c8003e0cb6000f83ea8003e05d6000f81d38003e0776000f837280aca001300e30004c02a4001306430004c1684001306470004c19240013080f0004c158c0013081b0004c168c001300110004c006c0013042f0004c16ec0013000f0004c0024009b063b0026c1664009b08170026c1584009b055f0026c201c009b07bb0026c1fe4009b07ed0026c1f94009b07c10026c007c009b00310026c047c009b000d0026c001c009b002f0026c208c009b07dd0026c01dc009b031d0026c1934009b028f0026c013400ab05cb002ac02ec00ab0841002ac09a400ab026b002ac1edc00ab06af002ac0a8c00ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8230045c1f74011700770045c02340117031d0045c192c0117070f0045c0ea4011703d10045c0acc011700f90045c0ddc0115008d815180236054a07668045c02a40117) (ReplayFast.packedGroup 0 0x45c1f940117))))
def a20 : List (Nat × Nat) := [(4,0xec06a833c0c205c02d01580a004d017808804001d), (7,0x377835419e0b004882300c0010), (16,0x35419e08003901700b4056028013407802f011008003a00f), (17,0x3fc1f40f106f033c17c07e), (23,0x6a833c14608c03601700ac04d02500b003a010), (24,0x3a083f01aa07c), (29,0xe825d008e83f01e40cf04001f40e406c03081700a004f01e00bc044020), (38,0x38197401fa0ed06a833c15a0a204601c80d806403081700a004f0178088040010), (40,0x10007f83e81bc0d506782f811807e03601700ac04d02500b003a010), (41,0x3b583e81e20cf04f81840be04f), (42,0x76b2e804001ec0ee030817c09e022), (45,0x5d008003c41d80d50678288044010), (46,0x5d007883b01c20d50678288044010), (59,0x2bf0354120010), (69,0x1dace065f807e03c41da0e406a833c1820ad051024811807d03601900c205c028013c08203c0178088040010), (70,0xcf051024812208f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1175 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1175 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1175 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1175 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1175 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1175 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1175 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1175 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1175 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1175 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1175 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1175 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1175 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1175 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1175 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1175 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1175 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1175 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1175 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1175 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1175 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1175 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1175 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1175 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1175 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1175 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1175 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1175 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1175 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1175 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1175 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1175 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1175 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1175 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1175 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1175 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1175 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1175 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1175 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1175 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1175 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1175 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1175 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1175 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1175 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1175 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1175 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1175 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1175 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1175 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1175 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1175 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1175 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1175 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1175 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1175 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1175 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1175 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1175 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1175 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1175 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1175 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1175 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1175 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1175 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1175 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1175 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1175 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1175 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1175 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1175 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 10, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1175 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4554) : outRef i%2≠0 → outRef i/2<1175 ∧ newAt (outRef i/2)=i := by
  by_cases he0_36 : i<2304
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
      · by_cases he27_31 : i<1984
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
            · have h := routePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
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
  · by_cases he36_54 : i<3456
    · by_cases he36_45 : i<2880
      · by_cases he36_40 : i<2560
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
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
      · by_cases he45_49 : i<3136
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := routePg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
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
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
    · by_cases he54_63 : i<4032
      · by_cases he54_58 : i<3712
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
            · have h := routePg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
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
      · by_cases he63_67 : i<4288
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
            · have h := routePg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
        · by_cases he67_69 : i<4416
          · by_cases he67_68 : i<4352
            · have h := routePg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · have h := routePg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
          · by_cases he69_70 : i<4480
            · have h := routePg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4554 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4554 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4554 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4554 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4554 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4554 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4554 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4554 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4554 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4554 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4554 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4554 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4554 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4554 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4554 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4554 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4554 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4554 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 23, newAt (1152+i.val)<4554 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1175) : newAt i<4554 → wantedMask (newAt i)=get4 s21 i := by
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
  · by_cases he9_14 : i<896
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
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
    · by_cases he14_16 : i<1024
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
