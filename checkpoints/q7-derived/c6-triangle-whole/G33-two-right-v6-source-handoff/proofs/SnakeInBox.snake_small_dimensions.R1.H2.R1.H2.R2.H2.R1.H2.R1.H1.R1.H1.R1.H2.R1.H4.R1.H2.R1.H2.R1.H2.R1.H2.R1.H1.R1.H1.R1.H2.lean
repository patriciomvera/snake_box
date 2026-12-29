import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x48451df0c1830930ccc3230ac24b30a8c2906cc1b247785f9477122b48311da0bfc2f9476429e0a6c2cb091093607381aa227c1a82278880475c2de0b7c2ea0b88201185423d184861007c81a1067825a07001bd0c6019708d03130c4419408c42c80b042c008a822808941e60614184 else 0x48551e32ea4b962e60d412e5cb9c350d2722ce126c4991257493523c48c921347d11e13368a852a04a692994a6732f0a6832f8cb932ec9b926ccc5c26c8c5a316491b37a5263495923b488d21247807d31f647d51f507bd1ee8cac1eeccae1f04cab3158c54314c5ef110cc47311923a) else (if page < 3 then 0x3310cd23344f4a44e0c092fe0bf63be910e4434ffd2e28b8c2c98acc293ca3b268499f2680f433d050923d0090324207961e5c79c1e68798182460a3cecf3a17545d83f88eec3f6cee9103c41010544121044f7f3dd8f753cacf0a3c1cedb49d126f48fd2164790bc12f0127349b9254 else 0x3acceb23ac4eb03a790f443cd18c43e918f46e10e53a50e93437d17b45e917d4360e563938e4a3930e4b3868e1842f50bc4584e0e382d0b037f508b44c112e44b4dad368cda83698da5369102e455d02c456902d456d1563524d373fe112a3fdd1283fe9176449cd1a337cf9e4548f70)) else (if page < 6 then (if page < 5 then 0xe5c38e10243e20ec83710dbc3740dac3660d903590d603570d583550d4c3510d4034f0d6c34d0d1833a4430bda3b38ec93aecea33a10e7b397ce213848e0737ecdb635a0d570004d34318cbce2edcb362a58a7327089421f9c7c51880552112c3240b4825207f01b63b10ec23b04ec0 else 0x18bc628189462318b4587157056115685601564558155c55615785533aa89a212146a41a746921ae04881a1048219b8480199c661197047d193c64211ec55d0ff03ef0fb84070f783dd0f683d10f403c00efc3b90ee03b00eb83b40eb43ac0eac3a30e883a00ea439e0e7439b0e64393) else (if page < 7 then 0x1cc07181c5c71b1c4c7111c147041c6469c1ab06a81a586a11a446901a3c6951aac6a71a8069b1a0c6821a046881a0068719c866d19c466c19ac66a199865a1980659197c657193064b194c64a19486491920647191864519006a91a9469e1a4c68519bc65d194064318b062b18c062a else (if page < 8 then 0x2fccdeb187cd3f1874d3d34ec4f71384d420b442d0315c2cf0b38c2f0490c58313cc0e11e446a06b81a506301874ab92ad4aa92a638b8ea635e4d922e1cb642644982261c99a265899025d097225e096a25a495d2560947253494525309442380998261097625287741d987611da4729 else 0x415d06541911b7418d1ae41891a2468119e404900f404118844e4fec44651183fa91773ed4fc73f1918e3f1517c45e0c1f3c70f1b44ad1254490f194445110443d12c417505a41650583f04fb93ee0fb73cf8f303cb4f283c98f233c7ceee3cfcf343bc4ee83b8894124fce0222ac8a9)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x4154fb310d819010701b72230fc21e9c7a337b8ebc1060fc33b507b441591583e1ccc7440d0ed42743233f5d04d43f103d43291050c8902f28c07da009825b396019b3de90e33de003c3ccccba26711a4469839a41984cb416d16a3d40ffe43451c147011bf42651b441c11a3468519f else 0x4a7929d4a7129b0094ea83a64d6e36bcdb033a8c9d302cb93294c9aa2438dc133b12a500c514e3280757344cd481154fac1e782fa3de50c54541069453cf9d40dc2ba0ae02bd4474ed10c0430235ec5d3012843810fcfff2ee8f862e382fe3db003a0118bb934591063ec80400134f29) else (if page < 12 then 0x3045c181860418002ae0acc2b50ac82aa158c6bf1af86c01780007008c32611a0e243894e613980e623968db73784dbb37f8dba379c6f31bd080320088043b20eb94ac4dc24abcd1433b4d1c4ab12a84aa4ae52c9cb924a90b914a8ca524a88a542b552a122dc90d26a52a026a129f else 0x2450db23a68eba2e50db3397043e10e842710dc44043b104143990e743307b30a707d00168a3c39187e926e07ca1b044173dc4ebf1f44a29095003201647d836fcdc00c800091138e4538f8e3d378cd691bd42e3419d17336e0cc00a80a6b329072b1bb0e5536706ed0834de0115000d)) else (if page < 15 then (if page < 14 then 0x3fbcf8b3e350404108e5d36c4e5b40a1027410d0ce43f4b953a6c7b836d1049433d100442d19946f119b46f49af179c5e81ed85e917845e31794a592968a5d1ed4a56436902936a8ff24094f8e43d90dc42e11c547190f0467102a46f87cd26c49ab10f09b026b85e6245843b245c911 else 0x1f24e093e54eb70a9472a1fa09ac00f89ad0bec6e435643000b5c7ab1f304241e487ad09542d33e84a2c11247a41e98fc01e7c2563b187c73e487c340e02e93fd46d0420d0d34710f913e4ca953e5908642886c31b187e21f907e64278f9442d0b2c1edcbcc1f94a922ec50cd42910a5) else (if page < 16 then 0x36ac6d642e4a492928a4136f8cd84500a4d44bc08142f8c48417101440582a6388d05239500543d3c263458c2a742c915d391c44d455426d1d550c41064f77448c28e29602e70aec791149ca7c1b0804c3315036413d10241288052a0c053417cc4531440440ba025829dc25c3d347cf else (if page < 17 then 0x3e3d0260fd004e1c586e14138ed23e2004f0a1d015108c39c35609481e8842202080361d28047097404817f026731547b140aca63393d01344a50511b4c6d13ee804938f02701e810ae1e842900f48cbf2e940352ee0bbe3a5ccad1e340691b6ce4201a02910bf06c54488c4a35b4a09 else 0x12b21d2c3a50d8035f00bc377414ca271b202ec41502e60bac6da1c546c733a4fa8454cf6e10588ad29d82ef0bb8d9728a0f6a36f4a4201447b2260504c014899e)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4ae52b94ae46c72a6863d29e02711ca92b91f312b900d467c1f404534ae52b901000291bc92b94ae4445111c4444ae52b94ae42750c44ccc298502d4ae52b90d182e54ae52b901780530d7841d01689b33e8004933112b94ae436210b82e40bd92b9000463800006cc10d47ef1fc0431 else 0xdb12b94ae4e0e4ae52b94ae52b94ae42eb32ed2b94ae52b94ae52b94ae52b911192b901492b94ae472e4ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b90be52b90f6d2b94ae52b94ae52b94ae42d73a644484ae52b911242e60a492b90be12b94ae42e14ae52b94ae52b9) else (if page < 3 then 0x4ae52b94ae52b94ae52b94ae52b94ae4a7a4ae52b94ae52b94ae52b94ae52b94ae52b919a87b228c4a304ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b91aa92b94ae52b94ae52b94ae43104ae52b94ae52b94ae52b9 else 0x4ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b900c52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae43f54ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b9)) else (if page < 6 then (if page < 5 then 0x4ae43994ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b9 else 0x4ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b9) else (if page < 7 then 0x4ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b9 else (if page < 8 then 0x4ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b9 else 0x4ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b9)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x4ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b9 else 0x4ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b9) else (if page < 12 then 0x4ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b9 else 0x4ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b9)) else (if page < 15 then (if page < 14 then 0x4ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b9 else 0x4ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b9) else (if page < 16 then 0x4ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b9 else (if page < 17 then 0x4ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b9 else 0x4ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b94ae52b9)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x53c23f4f088d380dc05e028013c09404600753819c06e02f014009e04a0076781bc09e04bcf02f813c0979604f026812e7813409600bd604f026812ed813c09a04bc7027811c00f9c09e047003d042233a05d01e807c03c01d80a803537088cbc25b2f08fcbc2232e05701b807c03001780a801d2e05701b807c030017809801d2d088cb015806c01e00c005a02a0064b015806c01e00c005a0240067a02d0158036f01680ac017d80bc05a02b9402a00d003801800a404c008ce029013801f380bc052027bc052027003ee02f014809f501680a404b1f088c7813c03e010007c03401600747813c05e010007c03401600747813c05e01f008003e01a00747813c05e01f008003e01600746813405a01d00700360120055b01d807c0376c03e01b005db01d80740376c03e01d00dd901c8064013b807c02e007f806402e0078802400a0030010004401c00c8802400a0030010004401c0088802400a003001000440180089e02f00f803e7807c01e0079e01f007802e780bc02200f9e01f008803e7804401e0079e011007802e680b403a00d9a02d00880366807402200d9a02d006802e6807401a00b9a011006802e900c804401348044012007c8044012007,0xdff0de90dd30d6f0d0b0cdc0cad0c7e0c500c220bf40bc50b970b810b1d0b070af10adb0ac50a6109fd09e70983091f08f208c508980834080607d807ab077e0751073b06d70673060f05ab0547051904eb04bd048f04610434040803a4034002dc02ae02800252022401f601c8019a016c013e011000e200b400860059002c0000) else (0x2fa11fbe8446f80fc04001f40f406c02e00f3d81ac0b603bfe07b02d80eff81ec0d605bfa07b02d80eff81f40f603bfe07d03d816ef2171bc03e010007903a01a00b0038b88586e214fb88506e2137b884bee212db8847ee2119b88446e00f004001c40dc06c0340142e00f004001c40dc06c02800c2e00f004001c40dc06802800c3f81bc09e02fde06702780bf781ac09e02ffe06f035813f881bc09e02ffe071037813f881bc0ce04fe206f035813fe81b409a02de206d02680b7e81c40da04dda06b02680b7e81b40d604de206d0358137881a40ce029f2071034819ec214fb08506c212fb084a6c211fb08446c00e003081780b80580280082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280083f817c09e01fbe05b027807ff817c0b604fc205f027807ff81840be04fc205f02d807f0817c0b604ffa06102e8137e81740b604dc205d02d8137c81840b2019a204f02680478814409e04dc205102781369e12f,0xb9e0b880b720b0e0ae00ab20a840a560a2809fa09e40980096a0954093e0928091208fc08e608d008ba085607f2078e07600732070406d606a8067a064c061e05f005c2059405660538050a04dc04ae04980482046c04560440042a03c6036202fe029a026c023e021001e201b401860158012a00fc00ce00a00072004400160000)) else (if page < 3 then (0x77833c11e04fef06f833c09fbe0d1067813f6c19e0cb045f5836c19e0cbe806c03401920c604401235c18e087023e4831c10e047cf064831c10fce0cf064831f5c19e0c9063fd02f81780bb05902a81357c0bc05d82c815409a01d7d02f81780bb0550268075ec0be05c02dc1640a601b7a02e016a0b20520250069dc0be05802bc1540a60177702f81600af055023805dd80bc05802b415408c0167602f015a0aa0520230059d80bc05802b414808c0165d82bc15608bbb05682ac117d60af05682aebc15a0ab045dc02c01520a60520220051d00b805802a414c0880145f028013e09a04b023803dbc0a004f826812c08e00f6f02f814009f04d023803dbc0be050027c12c08e00f6f02f813e09a04b023803db409e04e026c12408a00d6d02e813809b0490228035b609f04d822eec13e09b045ec028013209604a0220031b00b8050026412c08800c6b82dc13e097b704f825c10fae09f04c825e7c132097043e8028012208e0460220021a00b004882381180880086802c01400910470230021a00b0050024411c0880086802c014009104602200219e0af04f823f3c15e091047e7827c12208faf048823c117920a9048822724132091044e48244112087bf85c6fe161bf84befe11fbf8446fc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa171be8586fa13b,0xf7f0f500f210ef20ec30e940e3e0e0f0de00db10d820d530cfd0ca70c510bfb0ba50b4f0af90aa30a4d09f709c80999096a093b08e5088f083907e3078d073706e1068b0635060605d70581052b04fc04cd049e046f041903c3036d031702c1029202630234020501d601a701780162014c01360120010a00a60042002c00160000) else (0x4001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f2000fd07a03b01b80bc03e7e03ec1e40ea06d02e80f5fe0fb06d82eff41f60db05dfe83ec1d60dbff07e83ec177fe0fd07d836ffc1fa0fb075c001f20f607a03a01b00b88003e41ec0e806c02e00f10007c83d01d00d805c01e3fc1ee0d705bff83dc1ce0d7f907b839c1affe0f907b835ff41f20f505ac001e20ee07603a01a00708003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e1fc0f007783a81cc0ae0377f03bc1d40e606702b80ddfe0ef06782bfc41de0cf057ff83c41de0cffc07803b41d40e406601b3f01da0ea072033015806cfd07683ac15bf40ee07603ac1940aa0357883a41920a9f907883a4193f20e90738327c41d20e7064c001c20de06e03601a0060e106f03701b00d00500182000e106f03701b00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500183fc1be0cf04fff837c1ae0cfdf06d833c13ffe0df06d833f841be0cf04fff83841be0cfe106f835c19fc00dd06d035019809c02e7d03781b80db06502680b5c20d90648267e41c20d9064ec835c192099f906c835c193c20d906b8267e41c20d906bf083641ae0c9f606f03601ae0c604b015bc01c00d10670330190050e1068833c123e20e1068833fb81bc0d0067832818c08e,0x103b0fe40f8d0f360edf0e890e5a0e2b0dfc0dcd0d9e0d6f0d180cc10c6a0c3b0c0c0bdd0bae0b7f0b280ad10a7b0a2409cd0977092108f208c30894083e07e807b907630734070506d606a7065005fa05a3054c04f5049e046f0440041103e203b30384035502ff02a9027a024b021c01ed01be018f0160010a00b4008500560000))) else (if page < 6 then (if page < 5 then (0xe50540240050010ac05402400580280087f028c12007e00870028c12006000857028c12002e0087f027812007e00f0043c013c0900380078021ca09e0480078021c009e048018003c010ae04f024005c01e00856027812002c00f0043f813809003f0070021f809c04801f0038010f804e02400f001c00878027012007000e00438013809003000700217409c04800e8038010ae04e024005c01c00856027012002c00e0042a013809001400700214609c04800700213c09c0480078038010fe04c02400fc0180084e026012001c00c00438e0c6e3811a02081ff03ffe81f7ec0f7ee077f503af881c7bc0dfda06deb035f481a7840c3be05fdd02eed816f640b39a04dbf01fde80f6dc06f62031af017d680b6ac057420219f00fcd806e5c02f220118f007c680362c0171200987003c001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1f40f6077037817c07e,0xadc0aa00a570a1b09df09a3095a091108d5088c084307fa07b10768071f06d6068d064405fb05b20569052d04e4049b0452043c0426041003fb03e603d103bc03a70392037d03680353033e0329031402ff02ea02d502c002ab02960281026c02570242022d0218020301ee01d901c401af019a01850170015b010400ad00560000) else (0x1ca09e04e0078039c009e04e018003c01cae04f027005c01e00e56027813802c00f00728c13c09c00f0073941580980160063f813809803f0070031e609c04c0070031e009c04c01c0038018e504e0260038018e004e02600c001c00c5d027013003a00e0062b813809801700700315809c04c00b0038018a304e02600380189e04e026003c01c00c7e039412607ce5056024c059fc09c03f0070027f809c04981f0039f009c04981e0039e009c04981c0039ca09c04980739413801c009f0027012606000e7002700c001c009dd027012603a00e5d027007401c009db027012603600e5a027012603400e57027012602e00e57027005c01c009d6027012602c00e54027012602800e54027005001c009ce026012601c00c7e03e012007c03c0043f81e009003f01c0021f80f004801f00e0010fc07282400f8010fe07002400fc0600087e038012007c0300043c01c00900380180021e60ce0480138021ca0ce0480138021e00ba04801c0074010e005d02400c003a0087802d812007001b00438016c09003000d8021fc0ae04801f805c010f005702400e002e0087282b812002e0087002b81200600170042e815c09001d00b80216c0ae04800d805c010fe05602400fc02c0087e02b012007c0160043c015809003800b0021ca0ac04800b0021c00ac0480180058010ba056024007402c0085b02b01200360160042b815809001700b0021fc0a804801f8050010,0x1079103d0ff40fab0f620f260eea0ea10e650e1c0de00d970d4e0d050cbc0c800c370c080bd90b9d0b610b250ae90aba0a8b0a4f0a1309d7099b095f092308e708ab086f083307f707bb0772072906e006a4065b061205c9058d0551050804bf0476042d03e4039b035f031602cd0284023b01f201a9016d012400db009200490000)) else (if page < 7 then (0x1ca0ae04f00b803dfc0ac04f01f805801ef005602780e002c00f7282b013c02c00f7002b013c060016007ab815809e01700b003d5c0a804f00b805001eac054027805802800f56028c13c02c00f7e03e013807c03c0073f81e609c03f0073f01e609c03e0073f013807c0398073e01e609c03c0073f81e009c03f01c0039f80f004e01f00e001cf807802700f007000e7983c013807000e7f039413807e00e7e039413807c00e7c039413807800e7282700e601cfe07002700fc06000e7e038013807c0300073e01c009c03c0180039e60e004e0180039e00e004e01c00c001ce507002700c001cf305d027007401cf005d02700e003a00e7282e813803a00e7002e813806001d0073cc16c09c01b00739416c09c01b00738016c09c03000d8039fc0ae04e01f805c01cf3057027005c01cf005702700e002e00e7282b813802e00e7002b81380600170073f815809c03f00b0039f80ac04e01f005801cf3056027005801cf005602700e002c00e7282b013802c00e7002b01380600160072e815809c01d00b00395c0ac04e00b805801cf3054027005001ce5054027005001ce005402700c002800e7f028c13807e00e7e028c13807c00e7c028c13807800e78028c13807000e70028c13806000e5d028c13803a00e57028c13802e00e56028c13802c00e54028c13802800e7f027813807e00f0073f013c09c03e0078039e609e04e0078039e009e04e01c003c01c,0x1079103d0ff40fab0f6f0f260edd0e940e4b0e0f0dc60d8a0d4e0d120cd60c8d0c440bfb0bbf0b830b470b0b0adc0a930a4a0a0109c5097c0940090408bb087f083607fa07be0775072c06f006a7066b062205d905900554050b04cf0486043d03f403b8037c033302f702bb027f0243020701cb018f0153011700ce008500490000) else (if page < 8 then (0x1a40ce047ee069033fb02d806fd817c0b7740b601bf605d02ddf02e816f9804ed804f9816f6813401b7409a00dda05d026d102680366812c01bb409a04b9a005ca04daa04d9a049d804ee0138e027003c700b801e3802400f7004801f8b1c0f811bbf581a772f192ff81f00f003f01e00e1fc0fc07281f80f9fc0f007001f80e0060fc07283800f8060fe07282e80fc03ae507002e80c003af807982b00f002cfe07802b00fc0700167983c01580700167f039415807e0167e039415807c0167c03941580780167f038015807e03000b3c01c00ac0380180059ca0e00560180059e60ce0560138059ca0ce0560138059ca0ba05600e8059c00ba056018007402cfe05702b00fc02e0167982b815802e0167802b815807001700b39415c0ac01700b38015c0ac03000b8059fc0e005401f80c0028fe056028c0fc02cf0056028c0e002ce0056028c0c002cae056028c05c02cfe07802780fc07000f7f038013c07e030007bc01c009e038018003dca0e004f018003dfc0ae04f01f805c01e,0xbed0bcc0bab0b8a0b690b480b270b060af20ade0aca0aa90a880a670a460a250a0409f009dc09c809b409a20990096f094e092d090e08f608de08c608ae0865082907e007a40768072c06f006a7066b062f05f305b7056e052504e904ad0471043503ec03a30367031e02e202990250021401d8019c0160011700ce008500490000) else (0x1e40ea0730390145e60a3eb051f983af9c147e60e7e5051f98397ac1cbce0e5fb06d826f6c19609bdd06d826fec1ba0dbdd06d832fdc1ae097f706b831f7c1ae0c7d906b825fdc1b20d7f206d03581a8092f3049ed824fcc1b7ae093f306bed835fa81b40cc0658228095d20c9044ec8324113d20d9064f48344193b20d1064e4831c113d20c9063ec832418fa20c9063f28326cc147560a3a7051d2828ecc1273609397049ca824f2c13608bab047822e6c11e08bcb046822eac11a08b9b046822e3c11a08ba704b821e8c1172608ba3043c9821e2c10fec0d602bda06b015fb03681afb819c04fa40ce027,0x75d0721070c06f706e206cd06b806a3068e067906640642062005fe05dc05ba0598057605540532051004d404bf04aa04950480046b0456040d03eb03c903a7038503630341031f02fd02db02c602b1029c02870272025d02480233021e01fc01da01b80196017401520130010e00f900e400cf00ba00a500840063004200210000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0xf207883bc1c80cf0517f83c81be0d4067824a20050027813406002d010007c023100480140060029010004401c007ce04982400219c093003cd80e603e01c00dc04dca0ce049e782f814009300f4f024c03dfc0de067fe04981fa000e1068033c1920b00500244118010f1077839019e093e605702a014e0a204371825c06e03580bc05a01fff07903bc1c80cf05171c1ae0cfdf067823e000ff079833c17c04f8003fc1fa0eb06f033c17dfc0fb075035c175e00ed07503901980acde04f007fb02f81700b7059025bc81de0e406782bc1450007e83e81e80ec05e4001c20de06c03401410007883b01d00d00587f83cc1dc0de05f5f027803f7c1ae09fbe05802bc14608e01758010006102f01700a0020aa800a003001220050018008002200e0067803940e11804c016007002000f8064022007e506782bc12408f8003e41ca0e106b82e39419e09f049023e5c0ae03901b80c803e01d80dc06002f011004801c004e505802bc15a091045f1c0ce04fe505e02c015a08b01669c3398397a01c5c1d40e6cf05f02c01580a301700b00215f81473603b00f8070037009f602f01600ad051fe03e01ea0f20720353b01600ad0550290119f40be05d82c815409af3059fd83cfdc1e7ea0f3ed07582afec1da0ebe5052fa8397b41cbd20e5,0xef40eab0e620df10d800d510d2f0ce50cc30c870c650c440c220ba40b680b1f0ac80a7f0a5c0a3a09f00999095d091408f308aa0861081707cd078307470726070406bb0664063205db05b90548050c04c2048603d4038b0368031f02fa02c80265024d020301c7017e013500ec00d700c200ad009800760054003f002a00150000) else (0xba45abba05a9b50581b4c57fafc08a043002800c004ed20fe07e01f80f9dac1f0078e2c0e407001900c1c08dda0e00306ef07001835883581a805602a6b034d833809d97c190048c900ba01d5fb05700bafc02b005974c150028e2c6ed0720193621a6c1a8054ce4649aa808a00500138c0cee3013a000f2070837c19e0a0027807b6283f81e407e03201680ad0007e03c81c20da06a033018e0a004e02480b9fc0fa07b03301900ac054011004a000f907903901c20de06e833c140092f206b035019e0be05d828013e08e00f4b80dc03e01800bc04c00ecf057828812408f8003c41dc0e8072035019e0b0f107203501a20cfac0540297901c20d4068833f901a80d10678246000e407083781b80d406782833015809c04682280199809c048023411400ccc056027012008d0067203501980c8a2049022810dfc08003f81e80bc04f01f00ec06002f016803a5c07f02780f807603001780b401d00070837019e0a004f81c00c1700a004c824c110018aa804f00f803c0096007002000c205e02e013c040011b802000fe071034013c060011eb06d82f81780bb055026afc08003f81cc09e03ed1067823fcc17c0bc05d8268075e00ae04001c40dc06c02800f806002f015003b7817c0a004f825811d55022009002800c005a029010004401c004aa804f008803c009b142fc09304001fc0f406e02780fb771b140b40568003fc1f40ee06f02fbc81c20df06a033c12555025c0ae03700f806002f01680a401c004aa804f017803c009e40de06a02f816e0a004f824811c08b,0x11d411bc11a4118c1174112810e910c410851053102e0fef0fbd0f980f730f4e0f290f040ed20ea00e880e560e400e2a0dc60d6d0cd50c660be80b6b0b140ad80a740a380a1609da099e093a08f108a8085f08300801076a06f90695064c060d059c053804e204980476042d0396034d02c00281020e01dc0192014900bc007d0000)) else (if page < 12 then (0x3901680ac054011004801400600246c0e405a02b01500257d06d01e80bc05c02d81280356106d01e80bc05c02d81280351f06d01e80bc05c02d81280352d06601b00b805002681280197106601b00b805002681280197d06601b00b805002681280196106601b00b805002681280191106601b00b805002681280196a013809800e0062d5160413801cb5057f04e0072d30270039698130018b54092048022810c012008002800c004b00092045021802400a0030012c015541240900090042bf1554124012ed473f07903c00e4070e820f207801c80e1da8e820f203976839f83c80e5d0c1e4072e860f003870307503981c806a0330193a11c5c1d40e6035019ba11c0c1d40e40350193a01c5c1d406ae8470307303900cc064e7c0e60335d22d3828813c02200f5a9051027804401eba45a9051008ae8169c144022b560a201176b07f01fbb583f00f9da8e87d00e060e403273e38bec506d03580b4056ddc6b106a01537603580adbb0d8ba70cbfa68ce78841740b601d00db25188416c036c460ba01d64a311e4a31082e8075920c43888bf20ae0176222fde2005700bb1117e4168034c405f9ba20ac05400b00517e8ba20a80145d305600b2fd174efd174415802cbf05d1,0xe3e0dcf0d850d210cbd0c590bf50b910b2d0ac90a650a2609f409c2099d097808f808920846081407c8078907570725070006db0682063605ea05b8056c054704fb04bc048a04580433040e03e903d1039f03870348031602f102d902c102a9026a0238021301fb01c901b1017f01670142011000f800b900870062004a00180000) else (0xe2031014c081e40c30207d03cc081fc0fbf407a03b8103e8186040fa071c405e011c2021008c2019008c201f008f10188046020b9b9050de82e6fc173720b1c202100fd601b00b8050026812807803001680a80196003e81840b805b028013c041740aa811e05f82bc0bc05b027808804001d0027702ec15e0ad04700bbc41dc0ec070833c160070c945a7079039019e0a2049021807402e016008ba084041e4072036813405be007103601840bc05c028013c05e0208f02780bc05b02780bc04001f00ec041e20cf051024812208c008678288124091047ff83e81e20de06782f80fd6004001840b805b028013c041dc0be05782b411c08b0174400a0029010004401c00caa806e02f014005e02000f804401c00c0025d00e3828812408603380480096003881840bc05c02800838183c81d40e60720193a11c0c1d40e607201927812c01fe40e406a031c14407203301900a8048023808802400a0030012e9155414409e01100780250007883b81d80e406a033c1600708003f41e40f1072035019e0b005101c2000fd07903c41c80d4068033c1600a203874038b81a80cdbb41e40e406a034419e07203801900c174013c02200f4780bc03e010007c02c00ee80717051eee36283681add08e060e403501980c9d00e2e071037813e5806b02680f006002f0168033a01c5c0de04f017ef028813fb81bc0be05802bc14009f04700b803d69c1e40e006f835019e092030015004401e8003b81ca0d00384001fa0f207203841bc0d00660280124060ba45a707002780c002200f6d833c15409f046022c015d08e2e0a3035019b901a80cc06402d01580a80220097203501980c8022009002800c004,0x13481327130512e312c112a0127e125c123c121b11fb11db11ba11a4118f117a11651150112f10a510410fa70f5e0f080e6e0e150d980d270cc30c870c310bcd0b770b200a930a2d09d6098a093e091d085207f90788070a067f064d05cd059b0544051f04ed04a1046203fe03bf039e03210294025701cc0173011d00de006f0000))) else (if page < 15 then (if page < 14 then (0x14209f04cd082641234209f048d88286f41430207f038c081c40c302079038df82dc13f7e0af04fdf8286fc1637e0bdfe03f01dc081fc0f3fc07e01f8103f8186020a18082c6020bd8082fe020f1070c041f20f18083f41c30107e83c7d01a80b7901a8067901b8067f01b807fc80e4033080740330807c03384042019fc06e02ffc07602ffe03f017fe02f00ff101880befc1760b7bf05d827f841bc0d806802c40c1c20a104cf0828413fc20a1048c001fe0fd07282effc17e0b7ff05f82be020ff07cc041fe0fdff05f82ee020ff070ff82fc13f0107f83c68008001f00f00700300107d01e80b7101780b710168047d01d80b7880c405bc80a4033c80dc053880a4023e4072029c405a029,0x8650843082107ff07ea07d507b30791076f074d072b0716070106ec06cb06a9068806660650063a0624060e05eb05c805a50582056205420522050204e104c104a1048004600440041f03ff03de03bc039a0351032f030d02eb02ae028c026a02470224020201df01bd019a01430122010200e200c200a100810061004100200000) else (0xf003881b00c205c02d814009e02f0107883b81d40e807203401980b005601b3c41dc0e807082c0123fa0fa07a03b01b807cf004001c40dc06c02e014009a04a0180033c81e20d406782bc14009f049023805c01ebf45a707702f815e0aa04700b8050022b801fc0e2050027813406002daa812e08f01b80bc030017808003e00e0025c00fe071037014009a030016cb80fe06e01800bc04c00ec445a7070037814009a047018005c02200f5f81fc07f03981b80bd2e03f81b806002f015003a3c07f027807c0340110076f02ec14009f04d025803dfc08003f81e80dc05e01f00f00700300105f82e007f03881a80c805a02b015009e03e018009c044012008f903841ba0d906a033c17c0a004f824811c01ede06782bc14009f04d007b300d605c027813409402d010004401c00c88014005202000c804401d0007083781b00cf048f903b81c80be05782a414409204700bae00f004001fc0e206c02780473c15e0a004f824c03d9e0b904f824c03d62093af049824403d9806c02e013c09a04a016808002200e0067f83e81ec0ee06f01fab810006e01f00f006e03001780a8052020ee06782f815e0aa048df80fe07603701840bc01fff07203841b80d40678282000bc03e01e00e006002000f806801d720b704cfa03b00ed882b4153f20b905ac041fa0f9b10548246c415a09181018f882c4123e20b1054f882c415b0807c03b8404201dc4043e808604043620af056d882bc123e20b1057fe03b01bfe03b00fc080fff010fe031fc07b7a0b1bd05d82b7f417a0ad,0x11c0114310c6107d10340faa0f200ea00e3c0daf0d4b0cf40c670c1d0bc60b6f0b190a8f09c3092c08d6084c07f507ab072e06ca06810645063006010577052e04a4045b040403ae0331030f02ef02cd02ab028802660244022f020d01eb01c901a9018801750162014d012b010900e700c700a70092007f006c0059004400220000)) else (if page < 16 then (0x8003841b80d7068033c192060ed674238184001fe0e406b833c17c07102e013c09a01d8003c41ca0cf057e782bc1460a10177702bc1540a605080bbb81ce0cf05f02bc15a0a204900bb8183c81c80a30325f82e00fe07802000fe07103701b00ce05e0284001fa0f307803901b80cc8083b815e0a301771c1ce0c9aa81c7064813c0090007883b81d00d0057d7e08003940a204f026fe83c415a0a38083841bc0da06c03501a00cc04e7e03741b40d40660272000e206e035817009e04d0180033a084001fe0fd07903781ba0d006782f81600720384001fe0ea07203781ae0cf05f028a000ff072838419e070afc0e1068033c1920ad0510248020004bc05802b41540a404676b2bf04001c20de06783240e206c02e013409402f01000380190007f83f41dc0e407083781b60d0fe07e01fc0fa07a03701b00b804f026812807c03c0064001fa0fa07a03c415b0007f83e81ec0f1070833e000e506782c00e174014409e04901c40c204f02680bc04402000e804bfc1f40f807903c41cc0de06b033e2004f02680bc0400110064001e40e1067824c12204f00f4001f20f107703901a80cf06482c3401920ad051028012409104700433c14409f049023f8e0cf064e781c40dc06c030817009e04d01780800197e01a00c9058024411c08b01880be780ce05e028013c094030017808003e01a0076803301920ac0510280138092048823811400cf206a033c17c0a004f826812408e00f7903581a80cf05f828013e09a04c024811c08600f005ae00f003c81c40dc06702800c2c0071030814009e04d010007c03b5f812604f017803c009a00cf064831c1600a0048813e000e4070835c1a80cf0648282000ff072035c19e0be05b828a000ff075836c19e0be8003c81e20e406a033c1920b0054828b4e169c1ca022e8217007903c010007203701a00a0030afc0900080013681ac0d4051ec406a013809baa056026d80049022810c04f009004401e0048f02780bc02f010007c03400ee8071703081700b604f02680bc0400110070033a11c0c2e00f007202000e206c032014009e0309003601840b805b028013c09a0200088038019e20cf050024411c08cb001c40c205c02d814009e020,0x193418d0181c17df17a3175a16ea16ab161315bc157f155c151d14d31487145813e7139e132e1287121611cc114c110310350fc40f130ec90e720e350d8e0d1e0cc70c630bf20b820b460b230a990a26098f08f8087b07ca076606f506a9064605e2057e053404b60484040403d203a30371034f02dc027801de014400ad00640000) else (if page < 17 then (0x2000ff072035c1a80cf06302f81440918003fc1c80d7068033c18c0a204ff4107903c01200700085fa0680288140091046022c11002c01100780200048003fc1e00ee07383901b60d6067833017c0bc05802b414409f04c024811806c016007b1117441fc0f207203801bc0cf051028013e08e03881b00b805a02b014009a02c010007a000f207883a01c80d406782c0145ac0b604c025c124086ee07203781a80cf0650318144092048dfa072035019e0c9051028013c092016008803c0100024e015809a02200e8032020e407083681ae0d40660273901a80cf06482b41440a00490244021c80e006a033c1920ba051028012406001d00b0021c0c2fc0fe07c03c81c807f03d01c80d406402f6222e883b817608e01700b2020f206a033c14409f04d024803dc80e106a033c1920ad05102801240910085540e3835c09e004aa8110038814009e02000880300090007883901b40d706a033014409f04e01c009401ee406b833c14409002780e805802200f804801e0048802400e2050010004401c00cb00092048013c03e0120078013f810007f03d01b80bc05c02d812807c01afe071028013c04001f00d0044019bb42000fa07903b01c80e006d035017809c03e01c80c005c026eb833c1760a2050027c03d0007203841ae0d4064827efc0fe04001fc0f405e02780be000f107703b01ce0e406a033c1920708003fc1c80e106d035c1a80cc05102738e0d7064c001fe0e406b833c1760a2e504980f403bfc08003f81b80bc05c02d812807c03b00eff838413e093afc08a043013c03e00f0024001e20ec072035019e0930384401fe0cf04981c40a004f01000440199e0bb049824403d0007f83f41d80eb06e02b7fc19e093048807b7684001e20e406a028812606102e016c0a004f02680800190007883841a00cf064828812409102780438b83f81d40e603881bc09f7c07e01f40f4071036017007955022005002780c004001100600138185f81fc0ea0730390100079032016c09e03ebf03f810007f03c819c0bc03eed610007983c41c20c903c4001fa0f307883b01b40d4068033c1980c904e01c00b804f8003841ac0d0067832414409f04d024810c01eaa817e0a704b81fc07f03381780a004f02500bc009dac2f80fc03f81b00b805b00ec001e20ec068033c15e070aa817e0a703f810007f03381780a004f02500bc009dac2000ff07983c41c80d406781c00c205c02d813c09a0200067f01fc0f4071037017805e0260075800fe061027813404001d8003901c20dc06b835019e0c9da06582ac09e04ddda10107f83c81c807c03901900c10107903c41d40e4068033c1980c905782480e002e,0x1e461dc81d571d0b1c641b4a1a2e19bd197418f7184317fa17961719167515db158215111487144813d51330128c122811c2113810c90ffb0fa50f4e0eea0e6c0dee0dcb0d740d450cbb0c8c0c330bcf0b510b150abe0a8209c1093608dd08790806076c070806af05f0055804b1044b03f4034d027f020f01b80154011800a50000) else (0x10007903901c00d706a033c1980a004e024812008c03601700b6050027813409402c011007803a0100054001e20e406d035c1a80cc051027c13804a00f5e02c014609004600b0021fc0f007002400c005c02d813c09403e01d8074021c5c1fc0f207802400d806102e016c0a004f02500f807602f01000740210007903901a80cf06482f814409e04902400d806102f01700a002c011008003c0120080028009e00a304801b00c205c02d814009e02f0100042000ff07b03c81c80de06782f8145888bf20f2072033c17c0ad051023811602ee406b033c138056026808803bc0c1e40f007201b00c806102e016c0a004f010007c03400e8003fc1f40f2072038419e0be0514f01fc0c205e027813404001f00e806801d3c07a03081700b6050027812804001f00d003ac008003081780b805000ec041fe0ea072033c1980ad050027c11c08c04581b005801e9c02d015809a02200eeb106a01680ac054da05d02ac13809b04977834419fe40f107203781a80cf065031814408ee406a033c1600a2050024812208c008622079039019e0be054028811c08b01700b0051c0c2e00fe078039010007103601900a004f01864a07802e815c07103601840b8050027813403e01d00747813c05e01d808003e01d00774107f03c81c007e030620079039019e0be056828811c08b0174001fe0f2072036c1a80d0067832417c0a2049023b8183c81e00e403801931117e42000f207703901c20de06d834019e0c905f02b4144092017580078024812007f03881b00a004f017808003e0100027801c40d806102e014009e02f010007e000ff07e03e81dc0e407083781b60d606a033c1980b005702b414408f04601b00590007903c41c80d4067832415a0a2bf00e406a033c1920a205002480580220080012000ff07703901bc0d706782f81780b0056828811802c,0x152913db134312ed12491161102d0f960f250e980e350d740d030c790be20b8b0acc0a830a4409fb09d9095c08df084507ab06f70693064705c7052204d603fb034702ca01bd014c00b20000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1125 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4786 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x100040011009090000000000110051000000010001801a4000000100460010400
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4787 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4787 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4787 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4787 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4787 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4787 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4787 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4787 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4787 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4787 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4787 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4787 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4787 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4787 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4787 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4787 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4787 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 37, refAt (1088+i.val)<4787 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1125) : refAt i<4787 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4787, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1125) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4787, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1125
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3df0150c1404054302b30150c0e7c054302a10152c16dc054b02b50152c1754054b07810152c02a4054b05f90152c00e4054b02450152c2154054b00f30152c03e4054b05750152c171c054b01c100fd40a86045202a1804d80a86005a02a1839080a86043202a1822780a86089a02a181f780a8607be02a1841e80a860d4602a1835280a86054202a583c080a96111202a5805480a960ac602a5801c80a960b0a02a5842880a960b7a057a8150c026c054307210150c0864054303ef0150c0fb4054303dd0150c0f7c0543087b0150c0a940543029b0150c0a8406eb064b01bac007c06eb061501bac017c06eb00a901bac12b406eb0729032140ace0f2a02b382bc80ace0b7602b383db80ace0aa602b3804d80ace0e4202b3810c80ace089e02b3822680ace07de02b3811f80ace110a02b3831580ace0b0e02b382c180ace052202b3814780ace0b7a02b382c980ace107a02b3832c80ace0af602b382ce80ace015202b384288225a055b03dd0156c0f6c055b03df0156c08ac055b052f0156c113c055b08830156c1634055b05970156c1564055b05a30156c156c055b05a70156c1574055b07a10156c1edc055b05530156c026c055b002d0156c0fb4055b044d0156c1744055b022f0156c0a04055b02890156c15bc055b08850156c16c4055b088f0156c1754055b07fd0156c16dc055b06e10156c1bd4055b00c70156c230c055b084f0156c2194055b02450156c03bc055b00f50156c1c0c055b02ad0159c212c056701c102e440a060e420281822780a06089a0281811580a060a5e028183db80a060aa6028181f680a0606ea0281815980a060a02028182db80a06056a028182ea80a060de6028183c080a0611120281830c80a0601d20281814e80a0601aa0281826680a060a86028183a880a060cfe02808280c026c0a03002d0280c1c840a0302190280c08bc0a0303ef0280c0f7c0a0308090280c22c40a0305f90280c03dc10a902b3804d80ace005a02b3839080ace089a02b3811780ace049202b380d380ace09be02b383ec80ace040a02b3826b80ace048a02b382fc80ace0f4e02b3832c80aca073f009b01cfc00b4073f072101cfc0864073f044f01cfc0fbc073f03df01cfc161c073f028d01cfc16f4073f078101cfc15ec073f00a901cfc2144073f089701cfc22c4073f028701cfc20f405210375811580dd60a5e037583db80dd60aa60375804d80dd6005a0375839080dd604320375822780dd6089a037581f780dd607be0375844280dd609fe037582c380dd60b7a037582bd80dd610a20375845780dd611620375812280dd60522037580d3814220507044f0141c0dd4050706db0141c1b640507028301cfc14e4073f089f01cfc049c073f043101cfc10b4073f011d01cfc1f4c06dd0283811580a0e045e028381ba80a0e10d20283836c80a0e0db60283836b80a0e0a5e028380b580a0e089e0283822680a0e0f6e028382a980a0e07be028383ca80a0e118a028382bc80a0e1106028382dd80a0e073e0283826080a0e10be028383dc80a0e10920283828980a0e042e0283845280a0e02660283823080a0e027a0283821180a0e1142028381418140605120501815181406053e050180ad814060e22050184618140604920501826f8140611560501824481d0a050703dd0141c0f6c0507058d0141c165c050705590141c168c0507055b0141c169c0507055d0141c1b5c0507024b0141c0fb4050705d10141c08ac0507052f0141c1edc050705530141c08bc0507071f0141c0244050708ad0141c03a4050705f90141c1404050703c50141c1694050703c70141c16ac050703c90141c16c40507088f0141c17540507064d0141c1e1c0507067f0141c09f4050708b90141c1674050700f70141c03cc050705b70141c1a7c0b69027d8141809f604fa06bd826681d420a03071f0280c16340a0306d70280c166c0a0305990280c167c0a0305930280c03cc0a0307110280c160c0a0308b90280c1dfc0a0308c10280c1a7c0565039f836b80e7e0496039f811580e7e0a5e039f83db80e7e0aa6039f81f780e7e07da039f81ed80e7e07ba039f81ef80e7e10da039f813780e7e04d6039f82df80e7e0b26039f838f80e7e0122039f845680e7e0af6039f82cd80e7e0206039f82ee80e7e078a039f82ab80e7e0b4a039f81e380e7e0b56039f81e480e7e0b62039f82ea80e7e073e05018139814060c9a0501813681406099a050182a181902073f069701cfc1b3c073f0813013a40dd6089e0375822680dd604560375829780dd60f420375846480dd6073e0375844f80dd60dd2037481cfc14e4073f022b01cfc14bc073f07b701cfc154c073f03db01cfc0f74073f07f301cfc0f24073f05ab01cfc0f1c073f05a501cfc0f14073f059b01cfc0714073f056101cfc0dbc073f038d01cfc0474073f071f01cfc0244073f078301cfc049c073f038f01cfc1c54073f064d02ca40716085a01c582188071608f601c5829c807160a5e01c583db807160aa601c5839580716024e01c5809180716092e01c583e98071602fe01c58223807160e0201c582a08071206eb053901bac08ac06eb052f01bac1e8406eb016b01bac113c06eb044d01bac1edc06eb055301bac0f7c06eb089f01bac220c06eb086701bac191c06eb087f01bac088c06eb072701bac1c5406eb012b01bac045406eb052d01bac0dd4073f04c101cfc2124073f07ad01cfc1404073f042301cfc0604073f023d01cfc1af4073f039501cfc0e7c119703ab0465c0ea4119706bb0465c0264119706f5041c41af607da06bd82e881af607b606bd81ee81af60e3e06bd835e8232e078a08cb82d28232e078e08cb82d58232e079208cb84478232e0de608cb83c08232e01d20786835ec02440d7b071f035ec16340d7b059b035ec16640d7b059f035ec16540d7b06bd0465c1dfc119703b50465c1b7c1071037581bb80dd606ea08cb81bd8232e0e3e077e8464c08ac1193052f0464c1e841193044f0464c1134119307b70464c23240aa5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x883014fc1634053f0597014fc1564053f05a3014fc156c053f05a7014fc1574053f02ad014fc08a4053f02a1014fc15b4053f0289014fc15bc053f05ab014fc2214053f088f014fc0f1c053f05a5014fc0f14053f059b014fc164c053f0585014fc16f4053f057b014fc1774053f0851014fc155c053f0039014fc102c053f005f014fc0a7c054702af0151c230c0547088b032840a7e0452029f81ee80a7e07be029f841e80a7e0d46029f835280a7e0546029f814b80a7e053e02a5806480a960d6a04ac8150c1b9c054306e90150c08a40543044d0150c0fb4054305af0150c174c0543022b0150c14bc054307b70150c154c0543009b0150c00b4054307210150c08640543022f0150c0fbc0543) (ReplayFast.packedGroup 2 0x277813d809de0a1202778322809de03960277845e809da053f022f014fc08ac053f052f014fc1e84053f019b014fc0f7c053f0795014fc15e4053f07b7014fc154c053f009b014fc00b4053f0721014fc0864053f044f014fc1134053f03ef014fc0fb4053f03db014fc0f74053f))))
def a0 : List (Nat × Nat) := [(226,0x8003901a80cf06602b41460a004882300d8010), (315,0x8003e81bc0cf05f028c12007e03601840b805b028013c040010), (318,0xf2072033c17c0ac051024812008e01700b0050010), (320,0x71708003901ae0d406782f814409003601840b805b028013409402c011007c03a010), (321,0x3901ae0d4067828013808c03601700b6050026812805802200f007402000a), (335,0x100072035c1a80cf051028013809003601700b6050026812805802200f807402000a), (640,0x72035c19e0a204801fc0c205c02d813c09a04a016008803e01d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20182c9808060b0a020182de808060af6020182ee808060aae0201825d8080600b2020080a9c08ac02a7022f00a9c04e402a7044f00a9c113402a7052f00a9c1edc02a7055300a9c0fbc02a703df00a9c09ac02a705bf00a9c09bc02a7027300a9c15ec02a7084100a9c177402a7027500a9c12ec02a7009900a9c016402a7026d00a9c150c02a100598063801660dea00598110801660d7200598281801660d6a0059806a8016601c2005980738016600b2015381e9801ea0273044d009cc14bc02730885009cc231c04d500ff806b803fe0df200ff837b803fe118a00ff8375803fe0dba00ff810d803fe089e00ff8226803fe045600ff8297803fe0f6e00ff82a9803fe045e00ff81f7803fe07be00ff8048803fe117e00ff8260803fe0f7200ff8463803fe01fe0139813b804e60de6013983c0804e60c9a01398088804e601d20139813c804e602a2013982b1804e6053a013982c2804e6018e013982de804e601aa013982bd804e60e12013982ee804e6107201398084804e60aae0139814a804e6048a0139809c8054e02a6016480a8c133402a307f500a8c057402a30151023f409e605220279813e809e6018e0279833f8035204ef022b013bc14bc04ef07b7013bc154c04ef0091013bc0f7404ef03db013bc0f7c04ef0795013bc15e404ef05bb013bc160404ef058d013bc165c04ef0559013bc168c04ef055b013bc169c04ef055d013bc0fbc04ef028d013bc21ec04ef088f013bc0ad404ef03c9013bc1b7c04ef0809013bc16ac04ef00ad013bc044404ef00b1013bc0f1c04ef05a5013bc0f1404ef059b013bc164c04ef0585013bc16f404ef057b013bc177404ef0557013bc22e404ef0815013bc211404ef00f50313403fe118a00ff8226803fe107a00ff826f803fe0a1200ff83ec803fe110200ff8122803fe09ae00ff8146803fe050e00ff8147803fe0de600ff83c0803fe0e6a00ff8081803ea01af044f006bc08ac01af052f006bc1edc01af0553006bc0a0c01af00d7007fc14e401ff00ff013bc092c04ef06db013bc1b6404ef089f013bc049c04ef0123013bc11ec04ef0431013bc10b404ef011f013bc05fc04ef0447013bc1f4c04ef038b013bc1df404ef01e101c7403fe0a7200ff8115803fe0a5e00ff83db803fe0aa600ff804d803fe005a00ff8390803fe043200ff8227803fe089a00ff8117803fe07de00ff81f6803fe07b600ff81ee803fe07be00ff83d0803fe01fe02778207809de0826027783f9809de038a0277809f809de0792027782b0809de071a027782d5809de0b1a027781e3809de0b2e027782d2809de0ab2027781e2809de0b46027782cd809de0ab6027782c9809de0b4e027782c1809de0aba027782be809de0c3e027782bd809de0baa027782ef809de003a02778457809de116202778122809de0b6e027780d3809de047202778114809de0dd20277801c809de024e02778091809de0152027780bf809de088e027783d3809de0a82038e811cc10cc04730431011cc125404730509011cc1914047301cb011cc2264071d00ff8115803fe0a5e00ff83d0803fe02d600ff8227803fe0f6e00ff82a9803fe113e00ff8433803fe044600ff8374803fe0e4e00ff838a803fe10fe00ff807f808e6072a023981d5808e607520239837a8078201ff009b007fc00b401ff0721007fc03fc047306f3011cc1e0404730889011cc03a40473039d011cc031c01a900ff8390803fe043200ff81da803fe073200ff800f822c201af022b006bc14bc01af07b7006bc154c01af0283006bc026c01af0721006bc086401af044f006bc113401af022f006bc0fbc01af03ed006bc0f6c01af03dd006bc0f7c01af0277006bc092c01af06d7006bc1b6c01af06d9006bc21a401af08c5006bc220c01af058d006bc165c01af0559006bc168c01af055b006bc169c01af00d7007fc15b401ff0289007fc15bc01ff05ab007fc16c401ff03c7007fc175401ff05a5007fc0f1401ff059b007fc164c01ff0585007fc16f401ff057b007fc177401ff0557007fc080401ff064b007fc03fc04730239013cc078405550239834b808e60d9e0239840980aba040302970100c150c117101e1804d807860e4201e1810c807860c9601e18064807860d6a01e1806e8035201af03dd006bc0f6c01af0597006bc156401af05a3006bc156c01af05a7006bc157401af06db006bc1b5c01af024b006bc08ac01af052f006bc1edc01af0553006bc026c01af002d006bc1c8401af0219006bc113c01af044d006bc08bc01af03ed006bc140401af08ad006bc02a401af00e9006bc17e401af064b006bc09e401af00d700f0c0a4403c305b700f0c0a7403c305d500f0c133403c3054300f0c1fd403c3015d00f0c0544094500d781228035e0e4200d7810c8035e013600d783258035e0db600d7836b8035e049600d780168035e089e00d782268035e07be00d7834f8035e0d4200d780d38035e09be00d781008035e03c200d780f18035e08fe00d7811c8035e04f600d781428035e01ae0293801c80a4e112e0293836380a4e0b420293814980a6e0a860654806bc0fbc01af03ed006bc0f7401af03df006bc134401af001d006bc215401af00d7014dc1804053700f3014dc02cc056d0285804d80a160432028581f780a16051e0285814280a6e01e6029b836380a6e10aa0038813dc0a3404f7029b013dc150c04f7015100ae409e60db60279836b809e60a5e0279811f809e60d2e0279827f809e60a7e02798148809e6053a027982a1809e61002027980a88057204ef022b013bc14bc04ef07b7013bc154c04ef0283013bc026c04ef002d013bc1c8404ef0219013bc113c04ef044d013bc0fbc04ef03db013bc0f7404ef03df013bc1e8404ef029f013bc103c04ef0413013bc1fcc04ef0279013bc0f2404ef05ab013bc0f1c04ef05a5013bc0f1404ef059b013bc164c04ef0585013bc15fc04ef05e1013bc007404ef08af013bc22c404ef0245013bc09ec04ef01a7013bc09dc054306e90150c1b9c1189) (ReplayFast.packedGroup 3 0x153802f8054e00fe015380868054e0bee0153807b8054e01ea015383288054e102a0626809cc11340273052f009cc08fc02730885009cc14fc02730629009cc0a24027307df03ff403fe07b600ff806b803fe0df200ff837b803fe118a00ff81ef803fe0f2a00ff82bc803fe0b7600ff82c0803fe0b1a00ff82cb803fe0ab200ff82d1803fe0ab600ff82d3803fe0dd600ff836e803fe07da00ff8226803fe0ba200ff8227803fe045600ff8297803fe0f6e00ff82a9803fe045e00ff81f7803fe07ba00ff807f804e60272015380a980806108e020182b6808060512020182b7808060556020182d5808060b62020181e3808060baa020182d2808060ffa020182db80806078a0201804c808060b36))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15382d18054e0ab6015382d38054e0aba015382d78054e089e015382268054e045e015381f78054e07da015381558054e10f6015384478054e0bb2015384208054e0792015382db8054e0b56015383708054e078e015382d28054e078a015382cd8054e0b26015382c28054e0b7a015382bd8054e0bba015384288054e0aae0153801c8054e0816) (ReplayFast.packedGroup 1 0x15381158054e0a5e015383db8054e0aa60153804d8054e0432015381ee8054e07b6015381ef8054e0f2a015382bc8054e0b76015382c08054e0b1a015382cb8054e0ab2))))
def a1 : List (Nat × Nat) := [(44,0x2aa03c00fe07103601780a004f02500bc00e004), (107,0x1c80d706a033c14009c04601b00b805b028013409402c011007402000a), (127,0x3901ae0d4067827012008c03601700b6050026812805802200f007402000a), (156,0x4001e20e406d035c1a80cf06602c014409c0480180058010), (168,0x3c81c80cf05f02c015e0ad051024811c02e), (169,0x4001e00e406b835019e0a204e02400e006002e016c0a004d02500b004402000f806802000a), (240,0x1e008003881b00b605002780bc03e01d), (284,0x64a08003fc1f40de06782f81580a304d01f80d806102e014009e04d016007c03a00e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21b0034c1b7400d306650034c1bdc00d306f90034c1bac00d30069007fc1bec01ff06a9007fc1bf401ff00ff009cc00b40273009b009cc04e4027f0413009fc10c4027f042d009fc1fcc027f013f00efc1f4c03bf03c900efc0e3403bf04a100efc16ac03bf064b00efc007c03bf03c700efc17dc03bf08b100efc169403bf024500efc0e4403bf03c500efc069c047101398115804e60a5e013983db804e60aa60139804d804e6005a0139829c804e602d601398227804e6089a013981f7804e607b6013981ef804e60c8e0139843f804e602520139808a804e6088a01398223804e6023201398296804e610e60139809c8077e0ada01df82d58077e078e01df82d28077e078a01df82cd8077e03be020181008094e0dc20253837a8094e018e025380f08094e10720253844e8094e0ca20253833f8094e0af20253806a8094e0bb60253806e8094e0a4600388100c0f74040305710100c08ac0403052f0100c1edc040305530100c026c0403002d0100c08bc040303db0100c0eac040308950100c0e4c040305b10100c18640403067f0100c15bc040305a70100c156c040305a30100c1564040305970100c224c040302210100c1adc0403064b0100c007c0403005f0100c17dc040307b10100c016c0403040903134077e07ba01df82b88077e045601df82978077e0f6e01df82a98077e013601df80168077e0a7201df81178077e07da01df81ed8077e111e01df82eb8077e077e01df81d48077e0ade01df82d38077e0ab601df82d18077e0ab201df82cb8077e0b1a01df84498077e0c9601df800f8077e0f6601df82fb8077e0f6201df807a8189a0273044d009cc21cc0273044f009cc14b40273022b009cc14bc0273016b009cc21fc02730647009cc1edc02730553009cc026c0273002d009cc08bc027303ef009cc0fb4027303db009cc0f74027303df009cc04e403bf06f300efc1e0403bf088900efc02a403bf011100efc03a403bf05f900efc054c03bf05b700efc175403bf05b100efc0f2403bf05ab00efc0f1c03bf05a500efc0f1403bf059b00efc227403bf067f00efc035403bf00c500efc030c03bf04d100efc180403bf089700efc00ec03bf065100efc009c0bc5015383798054e0136015380168054e07de015381f68054e07ba015381ef8054e018e015384588054e01ea015383f88054e003a0600809cc113402730873009cc113c0273052d009cc08ac0273052f009cc05ac0273087f009cc1edc02730553009cc026c0273002d009cc08bc027303ef009cc0f6c027303dd009cc0f7c0273088f009cc0f24027305ab009cc0f1c027305a5009cc0f140273059b009cc164c0273013900a9c054c03bf080900efc22c403bf05f900efc007c03bf052300efc03dc03bf065100efc15e40bb5015382268054e10e6015381158054e0a5e015380b58054e10fe015382278054e0c8e015383db8054e0aa60153804d8054e005a0153829c8054e07da015381ed8054e07ba015382db8054e0bb2015382d78054e0aba015382d38054e0ab6015382d18054e0ab2015382cb8054e0b1a015384498054e0c960153800f8054e0f66015380548054e0f62015383218054e0b860153833e8054e0786015380ef8079a027303df009cc160c027303b5009cc16ec027308b1009cc15e4027305db0291403fe01fe01398218804e6085a013983e980dba01ff0623007fc160401ff0539007fc08ac01ff052f007fc05ac01ff044f007fc113401ff07b7007fc154c01ff03ef007fc0f6c01ff03df007fc191c01ff087f007fc04a401ff0115007fc111c01ff0119007fc14b401ff0873007fc03fc0273056d009cc0ddc02730387009cc0e14027305ab009cc0264027303c7009cc1694027303c5009cc166c02730593009cc22e402730585009cc18bc02730059025d403fe045600ff8297803fe0f6e00ff82a9803fe012200ff807f804e60de6013983c0804e60c9a01398074804e60272015380638054e01aa0153833f8054e06e2015380a880dca0273037d009cc0544070100ff8115803fe0a5e00ff83db803fe0aa600ff8048803fe07ba00ff81ed803fe0c4600ff82c0803fe0b1a00ff82cb803fe0ab200ff82d1803fe0ab600ff82d3803fe0aba00ff81f7803fe07da00ff81ef803fe06f600ff8447803fe0bae00ff81c4803fe079200ff836f803fe101200ff82d5803fe015a00ff8088803fe016200ff81e3803fe0b4a00ff81e2803fe0b3600ff82c9803fe117200ff82c2803fe108a00ff8317803fe01ea00ff840a8189a00d300d70034c1bac00d306f90034c1bdc00d306dd0034c086c00d303ed0034c113400d305d10034c113c00d3022b0034c14bc00d307b70034c154c00d3022f0034c0fbc00d303db0034c0f7400d303df0034c1e5400d308c50034c15e400d305bb0034c160400d3058d0034c165c00d305590034c168c00d3055b0034c169c00d3055d0034c03fc00d302190034c00b400d3009b0034c0a0400d301390034c054c00d302010034c01a404a706e10129c1bd404a700c70129c20e404a7084f0129c078404a708550129c03d404a700390129c037404a7010d0129c1fc404a7061b0129c180404a703c90129c082404a705ab0129c194404a703c70129c1694078900698115801a60a5e006983db801a60aa60069804d801a60432006981ee801a607b6006981ef801a60f2a006982bc801a60b76006982c0801a60b1a006982cb801a60ab2006982d1801a60ab6006982d3801a60aba0069810d801a6045e006981f7801a607da00698157801a60b6e00698356801a60baa00698129801a60b620069830c801a60792006982d5801a6078e006982d2801a6078a006982cd801a60b26006982c2801a60b7a006982bd801a60bba00698428801a60aae0069825d801a6081600698013801a600760069802f801a600fe006982fb801a600f600698034809ae07a6026b8313809ae01f2026b8328809ae0d6e026b835a81512040308c50100c1134040301a70100c2104040304df0100c22040511) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2190049c08bc0127022b0049c14bc012705550049c20fc012707930049c093c0127024d0049c05c4012707eb0049c0fbc012703dd0049c0f7c012707910049c15a40127061d0049c168c012703c90049c15b4012705590049c024c01f30597007cc163401f30581007cc16ec01f30579007cc077c01f30457007cc14b401f3063b007cc124401f30479007cc124c01f3041f007cc108401f3011b007cc125401f305cd007cc164401f30565007cc1e2c01f300f902fb4077e082201df827a815da027f022f009fc197c027f0749009fc1c9c027f0715009fc1cac027f0457009fc0ecc027f039b009fc123c027f048d009fc0e94027f01e1009fc07a4027f06f101db404e6078e013982d2804e6078a013982cd804e60b26013982c2804e6045601398297804e60aaa01398127804e6049a013980b8804e6086e0139821e804e607b6013981ec804e607ba013981ef804e601fe013982c6804e60b2e013982ac804e60b46013982b4804e60fd201398254804e600d601398317804e60c620139837d804e608aa0139843c814b201ff0581007fc158401ff0623007fc1cac01ff06fb00914035e0aaa00d7841f8035e09ee00d782ee8035e08ae00d783f480aa200d3078f0034c08ac00d3052f0034c22a400d3022f0034c21ac00d300090034c004400d303e30034c003400d303eb0034c0f9400d303e90034c083c00d303db0034c0f7400d307b70034c154c00d308b70034c113400d3044f0034c035c00d3) (ReplayFast.packedGroup 0 0x49c08440127))))
def a2 : List (Nat × Nat) := [(52,0x39019e09c02b013404401d), (73,0xd600e4070035019c0be048823c0b805b0270134094022010007c03400a), (107,0x58006d035019c0c90480048020004), (127,0x5f80680244118088016008803c010), (156,0x1ac01c80d4067028812208c039013405802200f004802000a), (159,0x2000e806c03581a80ce05882440d805b02800b003e01d), (169,0x5f82e00fe07802780fe07b03881b00c205b028013c09a022010007c03a00a), (239,0xafc0ce0498218014004)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90022c1554008b04f10022c093c008b024d0022c115c008b045d0022c117c008b01730022c14b4008b002d0022c00bc008b072b0022c055c008b04970022c12ac008b06e70022c1bdc008b07030022c1c04008b04210022c049c008b06d90022c1534008b01870022c08fc008b01d70022c08f4008b01cd0022c0924008b02070022c091403ed002f8278800be0aaa002f8239800be0746002f82c1800be10b6002f82dd800be0af205da8016c13c4005b05550016c0a9c005b05dd042d4002600d2000982398002607b20009821a800260ace000981e2800260b36000982c9800260b0a000982de800260af6000984548002610d600098004800b60022002d81f1800b6001a002d81f5800b607ca002d81f4800b6041e002d83c7800b607b6002d81ef800b600ca002d8227800b609ba002d82a9800b6005e002d8390800b6008a002d8016801ae0cbe006b836d801ae0e4e006b838a801ae0e56006b825b801ae072e006b80f0801ae1112006b8378801ae074e006b825880eb2005b04730016c0f7c005b03d90016c10d4005b05670016c0f14005b059b0016c164c005b05850016c16f4005b057b0016c0114005b06470016c026c005b002d0035c1c8400d702190035c121c00d704830035c08bc00d703ef0035c024c00d706dd0035c1bdc00d706a90035c1f1c00d701570035c08fc00d705830035c0e9c00d7006b007cc1e9c01f307c5007cc044401f300e9007cc17e401f30397007cc072c01f3015301d84024e08e6009381ef8024e07b20093821a8024e0ace009381e28024e0b36009382c98024e0b0a009382de8024e0af6009380228024e0c8e0093804d8024e005a009382438024e0906009381178024e0f06009380938024e096e009380c28024e1146009380bd8024e00d6009380ab8024e044e0093836c8024e0dce009383818024e0e0200938049803e6077a00f981dc803e60ce600f98079803e60bf600fa8049c12dc0127009b0049c00b4012707210049c08640127022f0049c1e9c012701110049c03a4012705f90049c0914012705090049c054c012703c10049c03cc07750079804d801e60e420079810c801e604420079835b801e6003e00798325801e601920079835a801e600be005a8035c026c00d707210035c086400d703d90035c10d400d705670035c0f1400d7059b0035c164c00d704730035c0fbc00d703df0035c160c00d703a70035c16ec00d707a70035c1f1400d705790035c02a400d703970035c176c00d706570035c057400d705570035c148c00d701550035c225c07410045804d801160e420045810c8011607de00458145801160bba00458428801160aae0045825d8011600d600458111801160e4600458399801160e2e0045825b8011604fe0045814c80116008a0079835b801e60c9600798064801e600be05448035c0a2c00d704870035c120c00d701570035c125c00d706d90035c1c0400d7014f0035c1f1c00d702b10035c0a6400d7023f0035c19cc03c1002f8239800be07b2002f821a800be0ace002f81e2800be0b36002f82c9800be0b0a002f82de800be0af6002f8243800be0906002f8117800be07de002f81ef800be00f2002f8017801ae0dee006b837c801ae0df6006b80ab80de2005f044f0017c11cc005f03df0017c0fbc005f022f0017c0f64005f04350017c159c005f03c50017c166c005f05930017c1614005f05bd0017c15ec005f00790017c191c005f04dd0017c154c005f07830017c12dc005f002f0035c1ba400d706db0035c1c5400d7072b0035c0e5c00d703790035c130400d701430035c04bc00d7045b0035c0bd400d707530035c1b0c00d7077f01d3400be089e002f8239800be07be002f81f7800be045e002f81ec800be086a002f82b3800be078a002f82cd800be0b26002f82c2800be0b7a002f82bd800be00f2002f8323800be0f06002f825b800be09ba002f82a9800be090e002f8242800be0906002f8238800be0456002f8093800be030a002f80cd800be0126002f8424800be00d6002f81d0800be074e002f8017803e60e3e00f98048803e60c7200f982fc803e6048a00f98079803e60ef203ae8049c12dc012704730049c0fbc012703830049c18bc012703790049c1c7c012705570049c1dfc012704ab01bf401e6089e00798243801e6090600798239801e608e200798138801e60516007982ee801e6095e007982ab801e600d60079837b801e60df204a68035c113c00d708490035c01ac00f306e9003cc1c1400f307ad003cc229402b1006b80ab801ae092e006b8373801ae114a07ac8032c121c00cb04830032c11c400cb022f0032c15ac00cb04570032c0f1c00cb07490032c20ec00cb02dd0032c129400cb01570032c125c00cb05590032c1b6400cb06e70032c1bdc00cb07030032c1c0400cb021d0032c159400cb07c70032c13bc00cb02df0032c00bc00cb070f0032c19cc00cb00f30032c019400d70101007d401a6115200698117801a607de006981f6801a610d600698004801a60022006981f1801a6001a006981f5801a607ca006981f4801a6041e006983c7801a607b6006981ef801a6045600698297801a600d2006b82aa801ae049e006b841f801ae0876006b821c801ae0ad6006b83c9801ae078e006b82d2801ae078a006b82cd801ae0b26006b82c2801ae0b7a006b82bd801ae01ae006b809c801ae00d60079836d804fa00d7002d0035c1c8400d702190035c0f7c00d703ef0035c08bc00d7022b0035c14bc00d705550035c20fc00d707930035c0f1c00d705a50035c0f1400d7059b0035c164c00d705850035c16f400d7057b0035c035c00d7024f0035c093400d701710035c10dc00d7043d0035c0fb400d703db0035c0f6400d703dd0035c04a400d701230035c084400d706eb0035c1aa400d700930035c1fa400d704a90035c01ac00f3009b003cc18c400f30601003cc115400f3052d003cc176c00f3011b003cc15e400f305bb003cc160400f30595003cc033400f3064b003cc01fc00f1) (ReplayFast.packedGroup 3 0x458164801160dea0045802681452002301a50008c1a3c0023022b0008c14bc002307b70008c154c002300870008c05140023079d0008c119c002302db0008c14dc002307710008c0b34002300e90008c19bc0c71000d80d28003608a2000d83dc80036111e000d827f800360a7e000d84508003602da000d821d8003602de000d831b8003603aa000d829680036091606068004c1e3c001303d90004c0f7c0013022b0004c21ac0013020f0004c0fa4001303e50004c0034001300110004c22a4001303ef0004c08bc001300690004c10d40013046d0004c11bc001304710004c11cc001304810004c120c001304870004c159c001303c50004c166c001305930004c1614001305bd0004c15ec0013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1a50008c1144002307b90008c1a3c0023022b0008c14bc002307b70008c154c002300870008c0f74002303f10008c1744002305c90008c0114002305130008c0514002300110032c04ec00cb024b0032c14b400cb00d50032c04b400cb00d90032c17ac00cb066d042940116047e00458114801160d3200458376801160d620045816d801160582) (ReplayFast.packedGroup 0 0x8c08fc0023))))
def a3 : List (Nat × Nat) := [(4,0x9c02b013404401d), (6,0x1c0c1c80db06a033c1940c9058028813e09204601c00c800a), (8,0xe065a8072036c1a80cf051028013e09c04902400e206e03601a80bc05c02680b403c01c009804401c00c), (22,0x2c003941ae0ce0480048020004), (23,0x5fa072835c19c0ac0160088024004), (60,0x1c40b604f01780a803e01d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22b0080c14bc020307b70080c154c020300870080c19ac020304fb0080c029c0203005d0080c005c020300650080c0f6c0203058d0080c165c020305590080c168c0203055b0080c142c020303c90080c16b4020304510080c01a4020303dd0080c16c40203088f0080c040402730097009cc00440273008f009cc046c027306cf03154046e0b6a011b81b3817520203078f0080c0f74020303db0080c1634020305970080c1564020305a30080c156c020305ad0080c11440203050b0080c0f240203088f0080c14fc020304ff0080c087c020304530080c229c020303c70080c1694020303c50080c166c0203022b0080c14bc020307b70080c154c0203056d0080c141c020306d50080c194c020308730080c1ef4020304430080c06d40203062b0080c10ec020301b70080c1324020304650080c119c020301c30080c03e4020307c30080c1bdc020306eb0080c122c020305430080c153c0203051d0080c1654020306e10080c14a40b310011827f80046097a00118125800460cea0011833e800460c56001183de80db2001b078f0006c0024001b00650006c0f6c001b05e50006c16ec001b05810006c1634001b05970006c1564001b05a30006c156c001b050b0006c0f24001b05ad0006c1144001b00690006c229c001b03c70006c1694001b03c50006c166c001b05930006c1614001b05bd0006c179c001b03df0006c1e54001b068f0006c08ac001b052f0006c1edc001b05530006c021c001b021f0006c114c001b03dd0006c1704001b07b90006c0694001b00110006c08c4001b000d0080c0834020300130080c14b40203016f0080c03e40203088f0080c01c40203021b0080c1b74020306eb0080c1aac020308530080c15b4020300d90080c023c020306f30080c1dc4020300d50080c1e1c0203089b0080c08f4020305b30080c0814020301ed02da403e608a200f98297803e609fe00f9829f803e6114200f980bb803e608fe00f980db81df2001b01a50006c0194001b04530006c1ee4001b078f0006c0f6c001b058d0006c165c001b05590006c168c001b055b0006c142c001b03c90006c1144001b00690006c179c001b03df0006c1e54001b068f0006c08ac001b052f0006c1edc001b05530006c021c001b021f0006c14c4001b08a70006c0f1c001b05a50006c0f14001b059b0006c0f74001b000d007cc08fc01f30071007cc086c01f306eb007cc1aac01f306ff007cc15b401f305eb007cc1bcc01f30093007cc176c01f30557007cc216401f30179007cc181c01f3013b007cc015c01f300d9007cc087401f30199007cc226c01f30055007cc07d401f3068d02cc4024e047e009380438024e08a6009382288024e07ba009381f88024e0ba2009383c38024e01b2009383e08024e0042009382ca8024e000a009382668024e0ea202ba8038c1e3c00e300650038c0f6c00e3058d0038c165c00e305590038c168c00e3055b0038c142c00e303c90038c01a400e305e70038c0f7c00e307950038c1a3c00e3022b0038c14bc00e307b70038c154c00e300870038c229c00e303c70038c169400e303c50038c166c00e3006f0038c032400e300190038c01c4012700d90049c00940127066f0049c19b40127056d0049c17ac0127053b0049c065c03650071811f801c60d1e007183c7801c6045600718297801c60f6e007182a9801c6010e00718285801c607ba007183b8801c601aa007182a7801c60de60071839d815b200df05950037c133400df06ed0308401ae047e006b83c3801ae01ca06948034c0f7400d305b10034c08ec00d300bf0034c030400d3088f0034c13fc00d3053f0034c074c00d306cf0034c0d9c0c9d006583c78019607b6006581ee80196093e0065823e801960fe6006582f3801960792006582be801960a16006582c0801960ab6006582c6801960b46006582ac8165a0023021f0008c08ac002305310008c0f6c0023078f0008c229c002303c70008c1694002303c50008c166c002305930008c16140023052f0008c1edc002305530008c0024002305e50008c16ec002305bd0008c1704002305810008c1634002305970008c1564002305a30008c156c0023050b0008c16b4002303c90008c004400cb021b0032c1aac00cb056d0032c013c00cb000d0032c01c400cb001303a24013e0d1e004f80438013e0456004f83798013e008a004f82f78013e0e8a004f8261818e2008b023f0022c18cc008b00770022c214c008b00d9006a40046034a001183dc800460d1e001183c780046045600118297800460f6e001182a980046010e0011810f8004607b60011845380046078e001182d280046078a001182cd800460022004581068011600e200458009801160a5a004583a2801160e3600458336801160cb6004582f580116009e00458096801160b2a004583768050a002301a50008c11440023078f0008c0f6c0023058d0008c165c002305590008c168c0023055b0008c142c002303c90008c1ee4002305e70008c1a3c0023022b0008c14bc002307b70008c154c002300870008c087c002305310008c0f74002303df0008c0044008b05f30022c0034008b023f0022c1dc4008b054f0022c137c008b06990022c0514008b046b0022c04ec008b05090022c155c008b024b0022c176c008b07870022c0fc40ba1000d8228800360456000d82978003607ba000d844780036001a0045827f801160a7e004580bb8011608fe004580db81df2002301a50008c11440023078f0008c0f6c0023058d0008c165c002305590008c168c0023055b0008c142c002303c90008c1ee4002305e70008c1a3c0023022b0008c14bc002307b70008c154c002300870008c087c002305310008c229c002303c70008c1694002303c50008c166c002303dd0008c0f7c0023006f0008c18cc002300730008c01d4002300770008c00340023023f0008c0044008b05db0022c155c008b06070022c04ec008b021d0022c1d64008b07ad0022c1654008b02290022c1a64008b05150022c1bd40a9d) (ReplayFast.packedGroup 3 0xd80068015e0cd60057800b8015e09f60057802b8040601b2010180808054e0ee2015382a78054e09fa0153826f8054e0272015381188054e027e015382b68054e0a760153834d8054e0e76015383e78054e0dd60153808d8054e1122015381028054e0d26015382a18054e03ea0153802a8054e0b2a0153802681662027f023f009fc1144027f06f3009fc023c027f00d5009fc046c027f00c9009fc07b4027f069f009fc1654027f06a30284404e608a601398228804e609fa01398347804e6045601398297804e60f6e013982a9804e6010e013981ee804e60792013982d8804e60e8a01398027804e6008a013982b6804e6049601398339804e60a76013983e78046a0203068f0080c1e3c0203))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd81e2800360b36000d82c9800360b0a000d8032800360b7a000d82f38003607be000d83ca800360d1e000d8115800360a5e000d83db800360aa6000d804380036043e000d82f2800360b76000d82c0800360b1a000d82cb800360ab2000d82d1800360ab6000d82d68003608a6000d82288003607ba000d8285800360792000d82d88003600d2) (ReplayFast.packedGroup 0 0xd80048003607b6000d83c780036114e000d81e3800360b4a))))
def a4 : List (Nat × Nat) := [(6,0x72035819e0b004e02400b405602680b404400c), (8,0x16007903c41c80d406783241600a204e01c00c205e02e014004001c), (34,0x678240100071036014009e04b018008002200c), (39,0x6782400e206c030817009e04d016808002200c), (50,0x39014609c02d015809a01c), (52,0x38183c81c80d406782c014409c036813405a01c), (53,0xe8470307202000e206c032014009e03e01e00e0060020), (55,0x6222fc83c81c80de06782c01440a004f823805c01e), (56,0x5f92d403c81c80de06e033c1600a004f827012008e03881680ac04d016807803800c), (73,0x1c0cc445f9072036c19e0be051027012008e04001c40d804f02680c004001c00c804c02200c), (124,0xf107203781b60d4067833018c0b0056028811c06c), (141,0xe820fc07902700f801c), (156,0x1bbc1fe0ee072036c1a80cf04e02400e206c02e013405a02000e004401c00c), (159,0xe826222fc85c01fe0ee06f036c13807103601840ba050027813406001c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13981e4804e60b6201398228804e6045601398297804e6114e013981e3804e60b4a013981e2804e60b36013982c9804e608a601398032804e60c8e01398034804e600ae013983db804e60aa601398042804e60202013982b6804e60a720139803a804e60d1601398049804e6011e0139808d804e6046201398379804e6012e0139811f804e604260139810f804e60f5e0139844f804e6024a013983d1804e602f20139820c804e6022e01398222804e6088e0139808c804e60bd6013982c4804e60d120139809c8054e0346015382a78054e1136015383708054e018e015380728054e0226015380748054e0d2a015383b38054e0142015383668054e0baa015380448054e0b1e015382b98054e0e62015380ed8054e0e5e01e4809cc11440273058d009cc166c02730199009cc060402730245009cc07cc027301ed009cc133402730599009cc153c02730595009cc1c3c0273001f0295404060a720101803a804060426010182298040608a20101828380406020201398354804920203068b0080c08fc0203050b0080c0f24020305b10080c1edc020305530080c045c020304450080c0464020305eb0080c1624020306890080c1d4c0203024b0080c1a6c020306d10080c153c0203089b0080c046c020306e10080c039402030693034a4024e010a0093811f8024e04560093811a8024e012e009383798024e0146009380748024e0bde0093803b8035200af078f002bc08ac00af052f002bc14e400af0453002bc019400af0647002bc01d400af03db002bc160400af058d002bc165c00af0559002bc168c00af055b002bc142c00af03c9002bc114400af0069002bc084c00af021f002bc1edc00af0553002bc0f7400af088f002bc024c00af00570080c020c0203056d0057c1b54104d009381ee8024e08a2009381e48024e111e009382298024e0c8e0093829c8024e0426009382d88024e0456009382978024e012600af821d802be088e00af807c802be024a00af8283802be0dba00af82b6802be0c5600af80478046a012704ff0049c0f74012703c90049c16c4012708730049c1dec012706cf0049c15b40127008f008d401d604260075810d801d60d8200758092801d6022e05ea802bc0f7400af0451002bc1e3c00af03db002bc160400af058d002bc165c00af0559002bc168c00af055b002bc142c00af03c9002bc223c00af0453002bc019400af0647002bc14e400af05b1002bc229c00af03c7002bc169400af03c5002bc166c00af0593002bc08ac00af052f002bc1edc00af0553002bc015c00eb06dd003ac1bac00eb06a9003ac1bf400eb0891003ac18ac00eb079b003ac15b400eb05eb003ac153c00eb011b003ac162400eb0097003ac004400eb06df003ac1a2400eb06e1003ac1a4c00eb0681003ac02bc0d29005780328015e08a20057827f8015e0f1e005781ed8015e0b2e005782ac8015e0b46005782ad8015e0a16005781e48015e00d2005782298015e0c8e0057829c8015e04260057810f8015e07ba005782d88015e114e005781e38015e0b4a005781e28015e0456005782978015e0f6e005782a98015e0f5e0057844f8015e024a005783d18015e08360057820c8015e088e0057807c8015e10e6005783be8015e0ef6005781198015e0346005781258015e0dae0057836c8015e0d9e0057828e8015e0ada005782a78015e01460057808d8015e0b32005780818015e0d2600578078803ea006f0453001bc191c006f0213001bc1144006f05c1001bc1bec006f01a5001bc1ebc006f0125001bc102c006f013b001bc045c006f07ad001bc051c006f021503d5400360f1e000d81ed800360012000d82f28003600ca000d82dd800360b02000d82c6800360b2e000d82ac800360b46000d82ad800360b5a000d82298003608a2000d81ee800360a16000d81e4800360b62000d845380036078e000d82d280036078a000d82cd800360b26000d82c2800360b7a000d82f3800360456000d8297800360f6e000d82a98003607be000d83ca80036010e000d834780036001a00378374800de0df20037836d800de00ae00378335800de002e0037827d800de01b20037801b801d6017e007583b8801d60a9e0075827e801d609be00758284801d6027200758232801d6027e0075839d815b2006f068f001bc1e3c006f022b001bc14bc006f07b7001bc154c006f0087001bc19ac006f04fb001bc0174006f003f001bc005c006f06db001bc1be4006f06e9001bc114c006f0451001bc0f74006f03db001bc1634006f0597001bc1564006f05a3001bc156c006f050b001bc0f24006f05b1001bc0194006f08a7001bc0f1c006f05a5001bc0f14006f059b001bc0f7c006f088f001bc13fc006f053f001bc1c4c006f0595001bc019c006f0037003ac1d1400eb0757003ac08ec00eb00c1003ac210c00eb011b003ac18dc00eb0177003ac1e7400eb01f1003ac153c00eb01bf003ac034400eb021d03b2400de08a600378228800de0a16003783c7800de04620037801b801d60ada00758283806ba006f06b7001bc005c006f066b001bc0864006f0087001bc114c006f0451001bc1e3c006f03dd001bc0f7c006f0097001bc023c006f0037003ac046c00eb03d5003ac176c00eb063d003ac034400eb054f003ac13f400eb01ed03224019e0d6e0067800b8019e0cd60067810c8019e00ea0067803b8019e006e0067831e8019e07aa05da802bc166c00af0593002bc161400af05bd002bc179c00af03df002bc1e5400af068f002bc08ac00af052f002bc1edc00af0553002bc021c00af0453002bc114400af03c9002bc179400af05bb002bc160400af058d002bc0f7400af05c1002bc1ee400af01a5002bc051400af0547002bc144c00af0469002bc119c00af013b002bc166400af0537002bc14b400af068d002bc15b400af016f002bc04b400af0131002bc19bc00af08a1002bc17ac00af059f002bc223c00af0711002bc1b2400af00bf002bc1bcc00af0695002bc024c00af0067002bc176c10b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b1001bc229c006f03c7001bc1694006f03c5001bc166c006f0593001bc1614006f05bd001bc08ac006f052f001bc1edc006f0553001bc01a4006f0037002bc01d400af00570080c08fc020300850080c1a2c02030101009cc15b402730097009cc1bcc02730093009cc08c40273008f009cc046c0273013900a9c1b7402a706f700a9c1bac02a706fd00a9c224402a705eb00a9c153c02a7089b00a9c1b8402a700c700a9c039402a7011300a9c03a402a7010900a9c1d9c02a700a100a9c091402a705d500a9c022402a701fd00a9c15cc02a701db00a9c163c02a706cd00a9c1b2c0d29013981ee804e60f1e013981ed804e60b02013982c6804e60b2e013982ac804e60b46013982ad804e60a16) (ReplayFast.packedGroup 2 0x5782e08015e034a0057809d80512006f078f001bc0f6c006f0009001bc1794006f0065001bc16ec006f0581001bc1634006f0597001bc1564006f05a3001bc156c006f05ad001bc114c006f000d001bc191c006f0539001bc087c006f0451001bc0f74006f050b001bc0f24006f))))
def a5 : List (Nat × Nat) := [(6,0x3901ac0cf04e02400b405602680b404400c), (27,0x3901ac0cf05802700b405602680b404400c), (43,0x1748b4e0db06782f81440a0047022c04401e), (51,0x2bf047819e092028013c09602f00f8044018004), (58,0xb500d006482c0138091047008403e01c), (73,0x33c0e206c030817009e04d018008003e00c), (87,0x1e20e1068033c1920a2049024409e010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15781258055e0d36015783688055e11360157805e8046a02ab0097031c404e60cd601398115804e60a5e013983db804e60aa601398043804e607ba013981e4804e60b6201398442804e604960139836b804e60daa01398367804e60ada0139808d804e6012e01398047804e6097a01398053804e60f82013982ca804e60a8601528023c1e3c008f022b0023c14bc008f07b70023c154c008f00090023c0f6c008f08a70023c0f1c008f05a50023c0f14008f059b0023c164c008f05850023c0194008f05bd0023c179c008f03df0023c1e54008f00870023c1794008f05bb0023c0034008f05830023c1604008f058d0023c165c008f05590023c168c008f055b0023c16b4008f04530023c1144008f050b0023c0f24008f03dd0023c1704008f07b90023c00dc008f088f0023c19a4008f01390023c086c008f06dd0023c1bac008f06ab0023c15b4008f06f30023c054c008f00c90023c1f04008f00d90023c011c02ab03e7006a4011e0f1e004781158011e0a5e004783db8011e0aa6004783e08011e014e004780438011e08a2004780328011e07ba004780238055602020155831c80556012a054e80a9c05440b29004783c78011e0456004782978011e0f6e004782a98011e010e004783e08011e014e0046809cc0024027303db009cc1e3c027308a7009cc0f1c027305a5009cc0f140273059b009cc164c02730585009cc0194027305bd009cc179c027303df009cc1e54027303dd009cc1794027305bb009cc16040273058d009cc165c02730559009cc168c0273055b009cc16b402730451009cc142c027303c9009cc08ac0273052f009cc003402730583009cc00dc0273088f009cc19a4027305c1009cc069402730453009cc1ee4027307b7009cc154c02730087009cc01bc027300c9009cc04ec027307c1009cc04e402a700d900a9c08c402a703e700a9c035402a7024b00a9c1bcc02a7053702b6404ee034a013b8229804ee08a2013b8337804ee0cda013b82b6804ee0bd6013b829d804ee032e013b8264804ee0366013b82338217a027303dd009cc1e3c027303db009cc0024027305e5009cc0194027305bb009cc16040273058d009cc165c02730559009cc168c0273055b009cc16b402730451009cc142c027303c9009cc08ac0273052f009cc229c027303c7009cc1694027303c5009cc166c02730593009cc16140273000d009cc160c02730037009cc223c027307b7009cc154c027305c1009cc114c027307b9009cc06940273006f009cc0324027305bd009cc179c027303df009cc1e5402730019009cc088402730669009cc021c027307c1009cc0174027300d9009cc01440273024b009cc1b5c027306d9009cc035402730547009cc015c0273023b009cc166402730533009cc1aec0273015b009cc087400b5005183c780146045600518297801460f6e005182a980146010e005181ee8014608a20051828580146079200518447801460f820051805380146008e005180858014601b20051802e8014601920051800c801460cd2005180d28014600ca00518028804e6016e01398080804e60a9e0139837a804e60d72013983b5804e60a3e0139828d804e60802013982e88186a020304530080c1ee4020304510080c1a641121005181ee8014608a2005181e480146111e005180648014608a600518115801460f6a0051806a801460ada005180d7801460de200518339801460c16005182a480db2008f078f0023c08ac008f052f0023c1edc008f05530023c0324008f01a50023c1144008f03dd0023c142c008f03c90023c16c4008f053b0023c228c008f056d0023c1ed4008f06390023c02f4008f00950023c046c008f054f0023c1a64008f069f0023c07b40409003782e0800de034a00378229800de0f7200378228800de110a0037836b800de0dba0037842f800de00ae00378234800de0a5a003780b782282001b078f0006c0f6c001b00090006c1794001b00650006c16ec001b05810006c1634001b05970006c1564001b05a30006c156c001b05ad0006c114c001b04510006c142c001b03c90006c229c001b03c70006c1694001b03c50006c166c001b05930006c1614001b05bd0006c179c001b022b0006c14bc001b07b70006c154c001b03dd0006c0f7c001b000d001bc083c006f03e9001bc0f94006f03eb001bc003c006f0795001bc14e4006f0647001bc00dc008f02230023c1ba4008f06f90023c1b6c008f07270023c1c54008f072d0023c2244008f012b0023c223c008f05950023c1624008f054f0023c0454008f01170023c0344008f06f50023c1ae4008f07710023c14b4008f05eb0023c0394008f00570023c1b04008f06890023c1a54008f001f0023c01440a2900378229800de0c8e003783c7800de0a7200378228800de07b6003782dd800de0b02003782c6800de0b2e003782ac800de0b46003782ad800de0a16003781e4800de114e003781e3800de0b4a003781e2800de0b36003782c9800de0b0a00378115800de0a5e003783db800de0aa6003781ee800de113e00378094800de04360037836e800de0dd60037837d800de0d5200378223800de023200378448800de0b82003782b6800de10e6003782c4800de0a9e0037804e800de111e00378340800de0dea003783b8800de01d204bc8006c087c001b078f0006c0f6c001b00090006c1794001b00650006c16ec001b05810006c1634001b05970006c1564001b05a30006c156c001b05ad0006c114c001b04510006c142c001b03c90006c229c001b03c70006c1694001b03c50006c166c001b05930006c1614001b022b0006c14bc001b07b70006c154c001b03dd0006c0034006f0539001bc191c006f00370023c088c008f06e90023c1be4008f06db0023c1c9c008f07150023c1cb4008f08910023c1ebc008f088f0023c1654008f05890023c153c008f00850023c0344008f06f50023c1ae4008f07710023c0384008f01130023c146c008f05d10023c015c008f001f0023c1384008f076b0023c011c0c35) (ReplayFast.packedGroup 3 0x7b700acc154c02b3008700acc005c02b303dd00acc114402b303c900acc223c02b3085300acc036402b3066900acc114c02b3015900b6c08c402db013f00b6c15b402db050700b6c055c0a6d013f81f3804fe07ba013f8228804fe111e013f8229804fe0b62013f8115804fe0a5e013f83db804fe0aa6013f8379804fe01aa013f844d804fe047a013f827e804fa02b3066b00acc08ac02b3052f00acc1edc02b3055300acc021c02b3001700acc0f7402b3045100acc0f2402b3088f00acc214c02b300d900acc029c02b3066900acc114c02b305b100acc055402b3056d00acc14ec02b3050700acc055c02b3060b00acc046c02b3067300acc02f402b3004502f64055e07ba015784478055e0b62))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16d829d805b60216016d806c805b600ba016d801f805b60cd2016d800b805b608a6016d8228805b6114e016d81e3805b60b4a016d81e2805b60b36016d81ee805b607be016d80a9805b61122016d8064805b60d6e016d8033805b60a9e016d83b2805b60a8a016d82f6805b6109a016d8203805b607ae075c80acc19ac02b3022b00acc14bc02b3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x16d81ed805b60b1a016d82cb805b60ab2016d82d1805b60ab6016d8285805b60456016d8297805b60f6e016d82a9805b6010e016d8335805b6014e016d80aa805b60ada) (ReplayFast.packedGroup 0 0x5b60f1e))))))
def a6 : List (Nat × Nat) := [(6,0xe406b033c13805a02b013405a022), (27,0x2e9169c1e20e406d835019e0c9056828804401e), (35,0x72035819e0b004e02400b4056026808803c00c), (40,0xd8a10007803901b60cf050027c13805c02d015809a02f010007002200c), (128,0x2000ff072036c1a80d0067832414409f), (156,0xdde6222fc83c81e20e406a033c1600ad051027012404d00f807002200c), (157,0x1bbcb500e406d835019e0c9051028013e09c0108078038011), (159,0x3819888bf217007803901b60d406782700c205d028013406001c), (169,0x31117e41e40e406782f81600ad051024811c02e), (170,0xb001c40c205c028013c04001f), (171,0x7030b804041e40f00720384138050027813406001c), (172,0x3779888bf20f0072036c1a80cf050027012004d00f807002200c), (182,0x5f92bf04442000e406d833c17c0b0056828811c07102e01680ac04d011007c02200c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3782d2800de078a003782cd800de0b26003782c2800de001a003782c1800de006e005184478014608a6005182e0801460f72005180238014607d6005181f28014607d200518107801460f6e005182a98014600a2009f836e8027e0dee009f83758027e0d56009f837f8027e02a6009f82b68027e0c9a009f804a8027e0a9e009f826f8027e0f3a009f843b811fa00a303dd0028c1e3c00a303db0028c002400a305e50028c019400a305bb0028c160400a3058d0028c165c00a305590028c168c00a3055b0028c16b400a304510028c142c00a303c90028c08ac00a3052f0028c229c00a303c70028c169400a303c50028c166c00a305930028c161400a3000d0028c160c00a300370028c223c00a305bd0028c179c00a303df0028c1e5400a306690028c170400a301a50028c114c00a307b90028c011c00a303eb0028c0f9400a303e90028c16c400a307b70028c154c00a3006f0028c00ac00a3056d0028c0144013f024b004fc1b5c013f069b004fc1b44013f0157004fc151c013f054f004fc046c013f0105004fc1664013f00f1004fc19dc01f5005183c78014607b600518004801460bca00518032801460b76005182c0801460b1a005182cb801460ab2005182d1801460ab60051828580146114e005181e3801460b4a005181e2801460b36005182d68014608a2005182c9801460b0a005182e080146034a00518229801460f7200518037801460056005182b6801460a76005182de801460bce005181ef801460f2a00518115801460a5e005183db801460aa60051800c8014607ba005181e480146001a005182c180146006e00518447801460cd20051802380146000e005181f58014607ca00518080801460a6e00518264801460a9e005180b68014608ce00518222801460886005180cb801460eb60051837a801460d720051806c801460226005180a380146102e005182f5801460cc200518011801460a360051810480146082a00518002801460bfe005180a580aea005703dd0015c1e3c005703db0015c0024005705e50015c0194005705bb0015c16040057058d0015c165c005705590015c168c0057055b0015c16b4005704510015c142c005703c90015c08ac0057052f0015c229c005703c70015c1694005703c50015c166c005705930015c16140057000d0015c160c005700370015c223c005707b70015c154c005700c90015c16f4005705e70015c0f7c005707950015c0064005706690015c011c005700070015c1704005701a50015c114c005707b90015c0fac005703e50015c0fa4005702350015c1bcc0057064d0015c21d4005700d50015c0254005704df0015c1a64005700d90015c038c005700e90015c0514005705470015c144c005700570015c008c0057009f0015c11ac005705990015c14b4005705570015c1d0c005706bb0015c04b4005701310015c176c005702430015c17ac0057059f0015c00ac0939004780048011e0bca004780328011e0b76004781ed8011e0f1e004784538011e078e004782d28011e078a004782cd8011e0b26004780068011e0b06004782c08011e0b1a004782cb8011e0ab2004782d18011e0ab6004782d68011e08a6004782288011e0a16004781e48011e0b0a004782de8011e0bce004781158011e0a5e004783db8011e0aa6004781ee8011e07be0047802380146044600518374801460df20051836d801460e4600518395801460e2e00518447801460f2a005182ca80146010a005180ac801460032005182e0801460f72005180d280146028a0051809d8014600a201398233804e610a60139829b804e601b20139809f815b2008f00090023c1794008f00650023c16ec008f03db0023c1e3c008f08a70023c0f1c008f05a50023c0f14008f059b0023c164c008f000d0023c160c008f05810023c1634008f05970023c1564008f05a30023c156c008f05ad0023c114c008f04510023c142c008f03c90023c1614008f05bd0023c179c008f022b0023c14bc008f07b70023c154c008f03dd0023c0f7c008f0047009cc084c02730539009cc191c02730867009cc1f540273021b009cc1b74027306eb009cc1bec0273056d009cc221402730153009cc170402730097009cc020c0273088f009cc1ad4027300c9009cc007c0273005b009cc05540273013f009cc0374027300e1009cc1e2c0273076f009cc0f5c0bb5005b80548016e015a005b83c58016e0ede005b81eb8176a008f00090023c1794008f00650023c16ec008f03db0023c1e3c008f08a70023c0f1c008f05a50023c0f14008f059b0023c164c008f000d0023c160c008f05810023c1634008f05970023c1564008f05a30023c156c008f05ad0023c114c008f04510023c0f74008f050b0023c0f24008f05b10023c1614008f05bd0023c179c008f022b0023c14bc008f07b70023c154c008f03df0023c1e54008f00870023c011c00b7066b002dc005c00b70139002dc223c00b70669002dc214c00b700d9002dc056400b706dd002dc1bac00b7005b00b7c0f9c02df013f00b7c15b402df053b00b7c141c02df016d00b7c137c02df07cf00b7c223402df011b00b7c032402df0673006a405b60a16016d81e4805b6111e016d82a7805b60dea089a802dc1e3c00b70009002dc0f6c00b708a7002dc0f1c00b705a5002dc0f1400b7059b002dc179400b70065002dc16ec00b70581002dc163400b70597002dc156400b705a3002dc156c00b7050b002dc16b400b70593002dc161400b705bd002dc179c00b703df002dc1e5400b70047002dc114400b70453002dc003400b70583002dc04e400b70159002dc1bac00b706f7002dc1b7400b7066b002dc08ac00b7052f002dc1edc00b70553002dc021c00b70017002dc0f7400b703c9002dc223c00b70853002dc029c00b7005d002dc00fc00b70669002dc055400b7056d002dc14ec00b70507002dc05b400b7017f002dc150c00b7088d002dc032400b706b7002dc019c00b7005b00b7c17b402df021d00b7c08ec02df015b00b7c105c0a65) (ReplayFast.packedGroup 4 0x5700090015c1794005700650015c16ec005703db0015c1e3c005708a70015c0f1c005705a50015c0f140057059b0015c164c0057000d0015c160c005705810015c1634005705970015c1564005705a30015c156c005705ad0015c114c0057050b0015c1614005705bd0015c179c0057022b0015c14bc005703df0015c1704005707b90015c0694005700370015c1ba4005706f90015c1b6c0057072b0015c1c5c005701450015c1e54005705950015c119c0057013b0015c00ac00a3053702b6400de001200378032800de0f1e003781ed800de0bca003782dd800de0b02003782c6800de0b2e003782ac800de0b46003782ad800de0b5a00378229800de114e003781e3800de0b4a003781e2800de0b36003782c9800de0b0a003782e0800de0f7200378023800de041e0037801b8014604260051829c801460df60126801bc0f6c006f078f001bc229c006f03c7001bc1694006f03c5001bc166c006f0593001bc1614006f0009001bc0194006f05e5001bc1704006f05bb001bc1604006f058d001bc165c006f0559001bc168c006f055b001bc16b4006f050b001bc16f4006f05e7001bc08ac006f052f001bc0f7c006f0795001bc00dc00a3021b009d400de07ba003783c7800de07b600378004800de0bca00378032800de0b76003782c0800de0b1a003782cb800de0ab2003782d1800de0ab6003782d6800de08a200378285800de079200378115800de0a5e00378453800de078e))
def a7 : List (Nat × Nat) := [(21,0xe406b033c13805a02b013404401e), (35,0xe406b033c13805a02b013404400c), (45,0x2bf058413c092037017806002f010007c01c004), (182,0x6c50b803f81e40f007201b00c805a02b014009e030)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b8450800ae00e6002b8463800ae10be002b810b800ae0846013c8006c1e3c001b03db0006c0024001b05e50006c0194001b05bb0006c1604001b058d0006c165c001b05590006c168c001b055b0006c142c001b03c90006c229c001b03c70006c1694001b03c50006c166c001b05930006c1614001b05bd0006c179c001b022b0006c14bc001b07b70006c154c001b03dd0006c0f7c001b05ad0006c1144001b04530006c0034005705830015c011c005703e90015c0f94005703eb0015c00ac006b0035001ec088c007b06f9001ec1b6c007b0723001ec1cac007b0733001ec1c5c007b088f001ec1e54007b0589001ec1654007b066b001ec005c007b00c9001ec2224007b056d001ec0144007b053b001ec141c007b06af001ec05fc007b0197001ec03c4007b05eb001ec03640ea900358015800d6008e003581f5800d607ca003581f4800d6041e00358004800d60bca00358032800d60b76003581ed800d60f1e00358453800d6078e003582d2800d6078a003582cd800d60b2600358006800d60b06003582c0800d60b1a003582cb800d60ab2003582d1800d60ab6003582d6800d608a600358228800d60a16003581e4800d60b0a003582de800d60bce00358115800d60a5e003583db800d60aa6003581ee800d607be0035801a800f60426003d829c800f60c8e003d8093800f60faa003d803a800f60dba003d8375800f60ada003d8442800f602a6003d801b800f60d6a088e801ac00ac006b0219001ac011c006b03eb001ac0f94006b03e9001ac0024006b05e5001ac0194006b05bb001ac0f6c006b078f001ac229c006b03c7001ac1694006b03c5001ac166c006b0593001ac0034006b0583001ac1604006b058d001ac165c006b0559001ac168c006b055b001ac16b4006b0453001ac1144006b050b001ac0f24006b0585001ac16f4006b05e7001ac08ac006b052f001ac1edc006b0553001ac0f74006b03df001ac1e54006b0007001ac19ac006b0017001ac00d4007b088f001ec19a4007b009f001ec1b74007b06eb001ec038c007b0519001ec136c007b017f001ec150c007b0595001ec0324007b06b7001ec2224007b056d001ec1ab4007b05eb001ec03c4007b00dd001ec0364007b0023001ec0004007b04bb001ec176c007b03d7001ec0f54007900f18228803c60a1600f181e4803c6111e00f182d8803c602da00f1806a803c60f9e00f183398046a01c703dd0071c114401c7078f0071c0f6c01c7058d0071c165c01c705590071c168c01c7055b0071c142c01c703c90071c223c01c702190071c114c01c708a70071c0f1c01c705a50071c0f1401c7059b0071c08ac01c7052f0071c1edc01c705530071c0f7c01c700370071c054c01c7056d0071c032401c7053b0071c224401c7054f0071c05b401c7009d0071c037401c700e10071c1dbc01c7078b0071c0f5c0bb5009f81ee8027e0f1e009f81ed8027e0012009f82f28027e00ca009f82dd8027e0b02009f82c68027e0b2e009f82ac8027e0b46009f82ad8027e0b5a009f82288027e0a16009f81e48027e114e009f81e38027e0b4a009f81e28027e0b36009f82c98027e001a009f82c18027e008e009f81f48027e07ca009f81f58027e0056009f80038027e006a009f84478027e0cd2009f81158027e0a5e009f83db8027e0aa6009f800b8027e0cd6009f810c8027e041e009f82298027e0b0a009f82de8027e0bce009f81ef8027e013e00e382a18038e0b2a00e380648038e111200e382b68038e01c600f1834d803c602ae00f182a7803c601ba00f18070803c6013a00f183c5803c60ede00f181eb8176a01c7050b0071c15b401c703dd0071c16b401c704510071c0f2401c7088f0071c1e3c01c7022b0071c14bc01c707b70071c154c01c700c90071c114c01c700650071c150c01c7017f0071c136c01c705190071c086401c705b10071c0f7c01c705370071c182c01c704650071c046c01c708870071c19cc01c7054f0071c226c01c7009d0071c037401c700e10071c1dbc01c7078b0071c0f5c0bb5009f81ee8027e0f1e009f81ed8027e0012009f82f28027e00ca009f82dd8027e0b02009f82c68027e0b2e009f82ac8027e0b46009f82ad8027e0b5a009f82288027e0a16009f81e48027e114e009f81e38027e0b4a009f81e28027e0b36009f82c98027e001a009f82c18027e008e009f81f48027e07ca009f81f58027e0056009f80038027e006a009f84478027e0cd2009f81158027e0a5e009f83db8027e0aa6009f800b8027e0cd6009f82298027e0b62009f82c28027e0b7a009f82f38027e006e009f82b68027e00a2009f81258027e0dae009f834d8027e0da2009f80ab8027e02a6009f82a78027e0236009f806e8027e01c2009f80898027e0192009f835b8027e0ed6009f804e8027e0ec6009f80848027e020e009f81eb8027e0806054a8028c1e3c00a304510028c114c00a303db0028c163400a305970028c156400a305a30028c156c00a3050b0028c15b400a305070028c14ec00a303dd0028c0f2400a3088f0028c19a400a3022b0028c14bc00a307b70028c154c00a300170028c19ac00a305b10028c019400a308a70028c0f1c00a305a50028c0f1400a3059b0028c0f7c00a305370028c132400a3060b0028c118c00a304390028c046c00a301810028c19cc00a3023d0028c137c00a304cd0028c035400a3054f0028c165400a300dd0028c038400a3009d0028c1d8c00a3076f0028c0f5c0bb500378285800de079200378447800de02aa00378444800de01d2003782ca800de02a600378351805b2006b078f001ac08ac006b052f001ac1edc006b0553001ac005c006b066b001ac0f74006b050b001ac0f24006b05b1001ac0194006b03db001ac08fc006b0885001ac092c006b06d5001ac1a5c006b06cf001ac15b4006b054f001ac046c006b0097001ac1b84006b0011001ac02a4006b0111001ac040c006b0763001ac146c006b0217001ac0f5c006b05fd001ac00d4006f00f1001bc19dc01f5) (ReplayFast.packedGroup 3 0x3dd0023c1134008f078f0023c0f6c008f05810023c1634008f05970023c1564008f05a30023c156c008f050b0023c0f24008f00650023c2124008f002b0023c223c008f022b0023c14bc008f07b70023c154c008f08a70023c0f1c008f05a50023c0f14008f059b0023c1304008f044f0023c1ee4008f006f0023c0064008f00870023c084c008f044b0023c211c008f056d0023c066c008f00350023c00f4008f054f0023c21d4008f00950023c0fac008f06390023c029c10a5003d8227800f60f72003d8260800f6089a003d834c800f61176003d82308144a006b0213001ac003c00e1002b8227800ae0f72002b8260800ae0456002b8297800ae02d6002b8226800ae0896002b83db800ae0aa6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x358037800d6045600358297800d60f6e003582a9800d6010e00358225800d60b2600358023800d60dae0035836c800d610d20035842f800d60a26003582b6800d603360035810b800d6114a0035809e800d608c20035801a801460832005182c18014602b60051811d801460c9a0051843a80146012a0051826f801460e8600518244822aa008f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3582d1800d60ab600358285800d6079200358032800d6109200358015800d6111e00358453800d6078e003582d2800d6078a003582cd800d6098200358227800d60f72) (ReplayFast.packedGroup 0 0x3581ee800d6089a003583c7800d607b6003582c0800d60b1a003582cb800d60ab2))))))
def a8 : List (Nat × Nat) := [(6,0x72035819e09c02d015809a022), (21,0x3c41c80d706a033c1740a204f827009a01e), (26,0x5d12d403901ae0cf058028013e09c02e01680ac04d0100078038011), (27,0x1b14c445f907903c01c80cf05802b414409204701b00c806102e01680ac05002780c004001f), (30,0x8003fc1c80d7067828814009f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c7001ac1694006b03c5001ac166c006b0593001ac0f74006b0639001ac029c006b0853001ac13ec006b03eb001ac160c006b064d001ac00dc006b054302ca400860f1e00218115800860a5e002183db800860aa60021800280086002e0021833580086010e0021800680086089a002182258008607ba002181ed800860012002182f28008600ca002182dd800860b02002182c6800860b2e002182ac800860b46002182ad800860a16002181e4800860b620021845380086078e002182d280086078a002182cd800860b260021844780086004200358125800d610d20035834b800d60d9e00358369800d60ada003582a7800d602360035804b800d6011e00358370800d6002200358054800d60222003583b1800d60a36003581eb800d60baa003582b9800d6103a00358301800d60a960035806580422004303dd0010c1134004303c90010c223c0043022b0010c14bc004307b70010c154c004300170010c19ac004300870010c112c004305b10010c18ac004308850010c1e6c004307df0010c046c004305830010c1624004308070010c003c0043063f0010c15b4004300a70010c025c0043008f0008400160f1e00058115800160a5e000580068001602d60005822780016089a000581ed800160012000582f28001600ca000582dd800160b02000582c6800160b2e000582ac800160b46000582ad800160a16000581e480016114e000581e3800160b4a000581e2800160b36000582c9800160b0a000582de800160bce000583db800160aa6000581ee8001607be000582e0800160982000583dc8001600aa000582b680016000a002183ca8008600a200218393800860e2a0021837d80086044600218374800860db600218395800860e5a00218447800860b2a002184248008610fe00218289800860b06002182c4800860de600218064800860b32002182a780086026600218097800860d1a00218026800860dca002182cf800860bd60021835f81d02000b078f0002c08ac000b052f0002c1edc000b05530002c0f6c000b00090002c1794000b00650002c16ec000b05810002c1634000b05970002c1564000b05a30002c156c000b050b0002c0034000b08a70002c0f1c000b05a50002c0f14000b059b0002c164c000b05850002c1704000b00550002c15b4000b00830002c113c000b07b90002c1304000b044d0002c112c000b03c90002c16f4000b03dd0002c084c000b066f0002c00d4000b02230002c1ba4000b06f90002c1b6c000b01450002c144c000b08490002c00f4000b00470002c2294000b012f0002c1664000b002b0002c153c000b06f30002c17ac000b06e50002c0254000b00730002c1484000b03e90002c0f9c000b00710002c05b4000b05950002c0364000b04cd0002c1dcc000b00050010401ce0a9e00738063801ce0a16007381e4801ce022200738074801ce0ece00738083801ce0212007380b6801ce01a6007382e8801ce07fa007382028186a00ab044b002ac14bc00ab086904234014600ca00518227801460f7200518260801460f1e00518115801460a5e005180b580146089a005181ed801460b02005182c6801460b2e005182ac801460b46005182ad801460a16005181e480146114e005181e3801460b4a005181e2801460b36005182c9801460f6e005182a98014607ba005181ef801460f2a0051829c801460df6005183dd80146024e005184248014600de005182c180146041e0051829a80146083a005182cc80146005600518034801460d2200518437801460d1a0051802680146111e0051826f8014600aa005180428014601be016c801ac0194006b044f001ac1ee4006b04c1001ac1134006b03dd001ac1e3c006b03db001ac1604006b058d001ac165c006b0559001ac168c006b055b001ac142c006b03c9001ac16c4006b08a7001ac0f1c006b05a5001ac0f14006b059b001ac164c006b022b001ac14bc006b07b7001ac154c006b0213001ac021c006b00350028c1b7400a306f70028c1bac00a306ab0028c1bfc00a3056d0028c17ac00a300470028c08fc00a306690028c1bcc00a300510039c0fa400e703e70039c023c00e7011b0039c01c400e705950039c133400e707510039c162400e700050039c008400e700d90039c05b400e704d703ec401c60cd20071811f801c6010e00718064801c60f820071806c8035200a3078f0028c0f6c00a305810028c163400a305970028c156400a305a30028c156c00a3050b0028c15b400a306f30028c019400a3044f0028c1ee400a304c10028c113400a3044b0028c0f7400a303c90028c16c400a308a70028c0f1c00a305a50028c0f1400a3059b0028c164c00a3022b0028c14bc00a307b70028c154c00a3019b0028c014400e3023b0038c0fac00e300bf0038c02f400e305830038c046c00e301530038c1f0400e300a70038c148400e300950038c153c00e3082d03ec40146047e005183c780146045600518297801460f6e005182a980146010e00518227801460f720051826080146089a005181ed801460b02005182c6801460b2e005182ac801460b46005182ad80146114e005181e3801460b4a005181e2801460b36005182c98014607ba00518027801460b06005180a980146019200518326801460f6a0051804a80146041e005182a78014609be08808027c084c009f000f00274011e089e004783dc8011e0982004781158011e0a5e004780b58011e089a004782258011e0f6e004782a98011e07ba004784478011e10ae0047803982282006b078f001ac08ac006b052f001ac1edc006b0553001ac021c006b0213001ac0194006b044f001ac1ee4006b04c1001ac1134006b03db001ac1604006b058d001ac165c006b0559001ac168c006b055b001ac142c006b03c9001ac229c006b03c7001ac1694006b03c5001ac166c006b03dd001ac2124006b006f001ac19c4006b0019001ac00ac006b088f001ac0324006b00350023c0fa4008f03e70023c214c008f00d90023c05b4008f00d50023c092c0079) (ReplayFast.packedGroup 3 0x37811f800de0f1e00378115800de0a5e003783db800de0aa60037800b800de0cd600378043800de042600378227800de089a003781ee800de07b6003782c0800de0b1a003782cb800de0ab2003782d1800de0ab600378285800de0792003782d8800de00ca00378453800de078e003782d2800de078a003782cd800de0de60037801a800de07d2003781f3800de011e00378038800de10a60037808d800de0b2a0037806c800de02da003780d3800de0d460037826b81f62006b078f001ac08ac006b052f001ac1edc006b0553001ac025c006b0669001ac08fc006b0017001ac19ac006b0087001ac084c006b03db001ac1604006b058d001ac165c006b0559001ac168c006b055b001ac229c006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51805b8014610a6005184268014600fa005180858014607ae0051803d801460a36005181ff8180a009b06e10026c0274009b06f50026c19a4009b00170026c19ac009b00870026c084c009b03db0026c0f7c009b00dd0026c0364009b01130026c1d8c009b06210026c214c009b00230026c146c009b03d70026c0f34009b000702ff400de0cd2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x51800b801460cd600518043801460426005181ed8014607ba005182a7801460dea0051806380146013a0051837080146009a005180b6801460a3e005181f58014607c2) (ReplayFast.packedGroup 0 0x51833480146047e))))))
def a9 : List (Nat × Nat) := [(2,0x72033c13805a02b013404401e), (16,0x1c80cf05802700e005a02b0134044011), (26,0x17441e40e406782c014409203881840b805a02b013403e011), (27,0x17442000e406b833c16009c03881840b4056026807c038011), (35,0x38184001c80d706a033c14409f04e01c009a01e), (38,0x2e207f03881680ac04f026808803e011), (39,0x19e07103601840b804f02680b4040011), (40,0x36283f81e40e403881680ac04f026808803e011), (42,0x3901c20d706a033013e09c), (56,0x8003881b009e04d017808002200c), (57,0x36285841fc0f2078039010007103201780b4056028013c07c030)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3581ef800d60f2a00358323800d60f1e0035829c800d6089a00358225800d607ba003581ed800d60b02003582c6800d60b2e003582ac800d60b46003582ad800d60a16003581e4800d60b6200358453800d6078e003582d2800d6078a003582cd800d60b2600358115800d60a5e003583db800d60aa60035803a800d6006a0063811f8018e010a006380318022604960089836b802260dba0089836c8022610d20089803b802260f760089809380226024a008982b6802260b060089810780226022e0089808c80226012e00898034802260f5e00898049802260bd6008982c48022608320089820d80226011e008983448022602360089834f802260a9e008980b680226018e008983708022601ca00898089802260d2a00898084802260d1a008981228022602ca05988031c179c00c703df0031c1e5400c7044f0031c113400c700650031c1e3c00c7022b0031c14bc00c700370031c018c011306a903d04018e0f1e006381ed8018e0b02006382c68018e0b2e006382ac8018e0b46006382ad8018e07ba006382a78018e0dc2006381158018e0a5e006383db8018e0aa6006382f38018e07be006383ca8018e0a72006380328018e0c8e0063803a8018e006a006380638018e010a0063811f8018e0a16006381e48018e0b62006384538018e078e006382d28018e078a006382cd8018e0b26006382b68018e012e006383798018e00c600898332802260dee00898375802260dfa008982f58022600ee008980398022602aa00898050802260462008981f380226011e00898116802260112009580b6802560236009580728025602260095828d802560e7a00958084802560baa0095812180256048a009582b98025603f6009580fe8025603ce009580ed802560372009582c7802560c6e009583658025603820095834a802560d9a0582803bc160400ef0593003bc1a2c00ef06b5003bc054c0b05006382f38018e0f1e006381158018e0a5e006381ef8018e0f2a0063829c8018e00ca006383238018e00ea0063801a8018e07b6006382c08018e0b1a006382cb8018e0ab2006382d18018e0ab6006382858018e0ada006383798018e0f6e006382a98018e012e006381ee8018e0a9e006383708018e018e006380428018e047e006381e48018e0b62006384538018e078e006382d28018e078a006382cd8018e0b26006383dd8018e024e006380928018e0b06006381078018e022e0063808c8018e00d2006383458018e0eda006382f58018e0b12006380498018e00e6006380728018e0226006383448018e0462006380478018e01420063828d8018e02120063834a8018e0236006380448018e0baa006381228018e044e006383668018e0ae6006380fe8018e03b6058e801bc113c006f0647001bc14e4006f052f001bc05ac006f044d001bc069c006f04df001bc21fc006f0181001bc1bac006f07bb001bc049c006f020f001bc10740a6900358032800d607be003583ca800d60c8e003583c7800d60a720035810c800d607ba003581ed800d60b02003582c6800d60b2e003582ac800d60b46003582ad800d60a16003581e4800d60b6200358453800d6078e003582d2800d6078a003582cd800d60b2600358115800d60a5e003583db800d60aa600358447800d609fe00358057800d60ada0035804b800d601060035801a800de04960037836b800de0dba00378324800de0d2e00378367800de0f7600378092800de041e0037829a800de0836003782a7800de0236003782c1800de02320037839f800de011e003782c4800de0b2a0037825e800de0d020037800f800de01a2005a801ac08ac006b052f001ac1edc006b0553001ac020c006b0097001ac13fc006b03df001ac1e54006b0647001ac14e4006b0219001ac1604006b0593001ac18ac006b0885001ac1e6c006b062d001ac21cc006b011b001ac160c006b0589001ac08ec006b01c3001ac111c006b0675001ac023c006b0681001ac122c006b0129001ac0494006b04bd001ac083c006b06eb001ac17bc006b073f001ac18cc006b0077001ac016c0b290021800280086001a002182268008607ba002183c78008607b600218004800860bca00218032800860b76002182c0800860b1a002182cb800860ab2002182d1800860ab600218285800860792002182d880086114e002181e3800860b4a002181e2800860b36002182c9800860b0a002182de800860bce00218115800860a5e002183db800860aa600218043800860cd600218010800d60dd20035837c800d60db6003583d0800d60ada0035804b800d6006a00378447800de00a2003780d3800de09be00378284800de0fb20037841e800de048a0037826b800de0b320037808d800de0cee0037805e800de011e00378411800de02060638801ac1e3c006b022b001ac14bc006b07b7001ac154c006b03db001ac1604006b058d001ac165c006b0559001ac168c006b055b001ac142c006b06db001ac1be4006b07a1001ac15b4006b0097001ac1ba4006b0223001ac005c006b066b001ac021c006b044f001ac1134006b08a7001ac0f1c006b05a5001ac0f14006b059b001ac164c006b03dd001ac0f7c006b0723001ac1c4c006b0725001ac160c006b0595001ac1624006b04fb001ac1adc006b003f001ac0174006b0063001ac1884006b03d5001ac176c006b0505001ac0334006b00d1001ac033c006b054f001ac180c006b079f001ac167c006b0687001ac010c09e50021800280086001a0021822780086089a002182258008607ba002183c78008607b600218004800860bca00218032800860b76002182c0800860b1a002182cb800860ab2002182d1800860ab600218285800860792002182d880086045600218297800860f6e002182a980086004200358028800d6006e00358434800d60d3e003582b6800d6023600358047800d2006f044b001bc1e3c006f03db001bc1604006f058d001bc165c006f0559001bc168c006f055b001bc142c006f0065001bc08ac006f0037004ac21040ad9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x52f0002c1edc000b05530002c0024000b05e50002c0f6c000b03dd0002c0f7c000b08a70002c0f1c000b05a50002c0f14000b059b0002c164c000b05850002c0194000b05bb0002c16f4000b05810002c179c000b058d0002c165c000b05590002c168c000b055b0002c142c000b03c90002c0034000b044d0002c113c000b016b0002c0014004302190010c0084006b0795001ac00d400c702230031c1ba400c706f90031c1b6c00c7072b0031c1c9c00c707150031c21fc00c707a10031c160c00c7088f0031c165400c7054f0031c15b400c700850031c007c00c700c90031c027400c7076d0031c197400c700dd0031c038400c7076f0031c1e2c00c703d702ed400d6089e00358032800d60bce) (ReplayFast.packedGroup 2 0xd821580036084a000d8115800360a5e000d83db800360aa6000d80438003600da000d816a800360c56000d8272800361066000d8442800360f36000d83de8003605b2000d824c800360476000d82c180036057a000d829e80036011a000d834980036001e000d8347800360bea000d8029800360082000d80b080b12000b078f0002c08ac000b))))
def a10 : List (Nat × Nat) := [(2,0x39019e09c02d015809a022), (6,0x5fa2e884001e40e406a033c1700b0051027012607002d8134038011), (27,0x8003fc1c80d706a033c1980b00510270122010), (59,0x31117441e40e406782f81600a204902380e2031)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e7006dc06d401b70831006dc065401b700d9006dc0b5c01b706f103c340286045600a18297802860f6e00a182a9802860cd600a181f6802860ba200a1800b80286006a00a181678028600da00a1806880286032a00a180508036e0de202d68068c0b3c01a3019f0068c14ec01a3052f0068c1edc01a305530068c026c01a302190068c08bc01a304c90068c06d401a306eb0068c1f7c01a308b30068c091401a301ef0068c0b2c01a3070f0068c00cc01a305f7001c402860cd200a1811f80286082200a18206802860cd600a183db802860aa600a180438028607ba00a1811680286032e00a180ca80286057200a1816b802860d8a00a180508034607d600d1805b80346106200d1830d8034601b200d1806281ea2014306690050c08fc0143066b0050c021c014303dd0050c0f7c0143022b0050c1e1c014300db0050c17cc014304b50050c001c0aed009f83a48027e0456009f82978027e0f6e009f82a98027e00da009f816a8027e0c56009f84198027e110a009f816c8027e0476009f82c18027e011a00888006c08bc001b03db0006c1794001b07930006c16ec001b05810006c1634001b05970006c1564001b05a30006c156c001b061d0006c0f24001b059b0006c164c001b05850006c16f4001b05e70006c08ac001b052f0006c1edc001b05530006c01b4001b03ef0006c0f74001b05c10006c0284001b000d004fc1d24013f0457004fc176c013f0491004fc1234013f0475004fc11e4013f0041004fc18d4013f036b004fc0264013f0061004fc173c013f0825004fc027c01a3066f0068c19b401a3034d0068c0bc401a3053b0068c068401a3019703574018606d6006181ef801860a1e0061823c8018608ea0061811180186010e006181ee801860e4600618389801860e4a0061819580186066e0061818f80186001e00618068801860d72006182828018600ba006180308037e010200df80878037e097200df838c8037e0e3600df84078037e0c2e05cc8050c08bc014303db0050c165c014305590050c168c0143055b0050c1874014303c90050c0fbc0143022b0050c14bc014307b70050c154c014303dd0050c1b5c014306dd0050c13bc014304570050c176c014304750050c11e4014306350050c16cc0143008f0050c173c014300a1006fc19bc01bf066d006fc0d3401bf02f1006fc14ec01bf01a1006fc065c0fc100a181ef802860a1e00a1823c8028608ea00a1836b80286049600a1803680286014200df804b8037e0d3600df83688037e06d600df84128037e06d200df804c8037e011a00df805e80272012f056d004bc0244012d00a1833480286010e00a1810980286014e00a1807480286012a00a18429802860b6e00a181f580286035200a1826280286047a00d48047c11e4011f04750047c1b64011f06d70047c092c011f00870047c0f24011f006d0047c08bc011f03dd0047c1b54011f06970047c1b3c011f06d30047c15b4011f036b0047c0da4011f03650047c022c011f00910047c19bc011f00ef0047c1964011f05f90047c0444011f02170047c207c011f06e50047c145c0b31000d82c9800360b0a000d8117800360f26000d82f2800360b82000d81ed800360b76000d82c0800360b1a000d82cb800360ab2000d82d1800360ab6000d830e800360b7a000d82f38003607de000d8115800360a5e000d83db800360aa6000d80068023e0922008f822a8023e091a008f823a8023e08f2008f82ed8023e0082008f81b58023e011e00a1841280286013e00a1810d802860cde00a1833680286069a00a18178802860a7600a180d080286032e01ac804fc1bd4013f022b004fc14bc013f07b7004fc154c013f0099004fc0f7c013f050f004fc01b4013f022f004fc0254013f0097004fc1aac013f01a1004fc14dc013f0231004fc1f7c013f009d004fc08ec013f00bf004fc132c013f070102c1402760cd2009d811f802760dea009d81ef802760a1e009d8043802760426009d83bb802760e9e009d80038027601b2009d8073802760976009d801180276079e007a804bc15b4012f008b029040256047e0095837a80256010e0095810980256014e009580748025610a6009581f581d3a011f022b0047c14bc011f035d0047c14fc011f008f004ac086c012b066f004ac19b4012b034d004ac0bc4012b01a1004ac065c0359008f81ae8023e0a7e008f81158023e0a5e008f83db8023e0aa6008f80208023e07be008f82878023e091a008f82488023e00da008f81178023e00c6008f811a8023e0d56008f82938023e0462008f83ef8023e1032008f83e58023e0476008f819580226001e07448031c0d7400c7053f0031c08ac00c7052f0031c1edc00c705530031c0dac00c700990031c11e400c704750031c0f2400c7006d0031c0f7400c7056d0031c022c00c706df0031c148400c701110031c014c00c707090031c19c400c7081f0031c165400c703650031c07240f79005380588014e014e005381ae8014e07be005382878014e010e005381098014e0972005380118014e000e0053825d8014e079e0053827c8014e00f60053818f8014e047a005380de8074200830699026c400360b0a000d8117800360f26000d82f2800360b82000d81ed800360b76000d82c0800360b1a000d82cb800360ab2000d82d1800360ab6000d830e800360792000d82de800360bce000d81f6800360456000d8297800360f6e000d82a98003607be000d822b800360ba2000d83a580036001a00418334801060042004180208014e059e00538337800d2008304270020c10a4008303ef0020c0fb4008303dd0020c0f7c008308370020c1aac008305510020c13a4008304ef0020c1d34008307610020c1bd4008300c70020c08a4008306ef0020c0b0c008302cb0020c0b1c008304ad0020c03dc0083010f0286400d60cd20035811f800d6010e00358109800d607ba00358045800d60de600358321800d6014e00358074800d610a6003581f581e1a004304110010c1034004300130010c00540aed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x66b004fc026c013f0087004fc084c013f03dd004fc08bc013f03db004fc1604013f058d004fc165c013f0559004fc168c013f055b004fc1874013f03c9004fc16c4013f0793004fc01b4013f03ed004fc115c013f05d1004fc027c0143023f0050c19a4014300a1006fc13a401bf06f5006fc031c01bf00db006fc1e1c01bf0797006fc0fac01bf00b7006fc214c01bf061b006fc01f401bf03ff003d4036e0dc200db800b8036e013600db806e8036e022600db83b18036e07f601088050c08ac0143052f0050c1edc014305530050c19ac014303ed0050c1744014300170050c00d4014302cf0050c14ec014306690050c08fc014300870050c0f740143019f0050c028401b70231006dc0fa401b7) (ReplayFast.packedGroup 2 0x5381ae8014e0a7e005382488014e091e005381158014e0a5e005383db8014e0aa6005380368014e09b2005380e38014e0f92005383748014e0d46005383de8014e0ada0053819b8014e06ca005380458014e0ce20053833e8014e00a60520804fc08ac013f052f004fc1edc013f0553004fc005c013f))))
def a11 : List (Nat × Nat) := [(6,0x71732503901ac0d406782700b604d0110078038011), (16,0xafc093027804401e004), (26,0x1d08e060e403881840b604f026808002200e), (32,0x2000ff079833c13e04f), (41,0x37795502000ff07983901a80cf04e01c00bc05b0268080038011), (48,0xe0655407f03cc1e20e405882700bc04f0268128038011), (49,0x1bbcc445f92aa04001fc0f307203801a80cf05802700e005b0268080038011), (68,0x19806c02e013c09a04a016808002200e), (71,0x6ef32518842020f3078839013805b0278134038011), (74,0xb081fc0e204f026808002200e), (75,0x6ef0b0038010005b0278134040011), (78,0x2aa01fc0e206e03601780b804f0268128040011), (79,0x17e8ba257e08003c81c80d606a033c13805b026807c038011), (104,0x4001fe0f207203601a80cf066028813809303001700b604a010007c03800e), (109,0x17107f02000fe06e02d813c03e011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4110031c08ac00c7052f0031c1edc00c705530031c20d400c7009b0031c021400c7023f0031c1d2400c703ed0031c174400c707950031c14e400c705810031c0f6400c703dd0031c018c013f04e9004fc1bd4013f00c7004fc023c013f009f0050c0b3c014306a90050c1e8c014300b30050c0344014307870050c028401bf00b7030d403460e9200d1835a803460cfe00d182ca80346057a00d1808f80346023201248059c1b84016702190059c0374016701130059c00e4016703fb008440286047e00a183d48028601a600a1816b80286046e00a1805a80286032a00a1815e8028602320174804fc0214013f008b00aa4023e0dc2008f810c8023e0152008f80888023e0072008f81fd8042200c703df0031c103400c704110031c08ac00c7052f0031c1edc00c705530031c20d400c700850031c08fc00c707490031c0f7400c705b10031c0fb400c705d50031c174400c707950031c14e400c7006d0031c08bc00c704df0031c018c011f02350047c1aa4011f04e70047c067c011f073b0047c083c011f05350047c06b4011f02310047c1f7c011f022d0047c1114011f01970047c0654011f02470047c1c04011f01250047c0ae4011f02d70047c047c011f06c50047c1bc4011f02c30047c0324011f06b50047c1f44011f07dd0047c08ec011f05c90047c186c011f01eb0047c1ea4011f00b30047c07fc011f00ed0047c090401d5006381158018e0a5e006383db8018e0aa6006380428018e07da006382e88018e045e006381ee8018e059e006380458018e0336006380318023e0476008f805f8023e017a008f805b8023e057e008f816c8023e105a05c88031c055400c700e90031c1bcc00c7023f0031c0fb400c705d10031c160400c7077f0031c1e1c00c708b50031c165400c7068b0031c00cc00c7011f0031c21840595004383a48010e084e004382148010e0b7a004382f38010e0f2a004383db8010e0aa6004382f28010e0b82004383df8010e0e8e004384178010e10560043808e8010e0df6004380148010e059e004381618010e0596004382748010e02920043808c8010e0122004380648010e0f4a0043807b8010e0dde0043815e8010e10160043802180b1a00c3022f0030c115c00c307490030c104400c3040d0030c0fb400c305d10030c0f7c00c307950030c14e400c303db0030c160400c3058d0030c165c00c305590030c168c00c3055b0030c187400c303c90030c1e4c00c3022b0030c14bc00c307b70030c154c00c303dd0030c0b5400c3062b0030c20cc00c308850030c1e6c00c308730030c0b6400c307df0030c08ec00c305830030c070c00c302bd0030c06dc00c304430030c111c00c306930030c122400c306810030c171400c300290030c13b400c308350030c018400c7021b0031c197400c701ab016740186045600618297801860f6e006182a980186045e0061822b801860a72006183a4801860f260061843980186088e006180148018609da0061804d8018609ca006183de8018605ae0061833d801860f360061815e801860d06006180468018600c2006382748018e0dc2006380778018e09d6075e8030c08bc00c304570030c14e400c307490030c08ac00c3052f0030c1e4c00c308730030c111c00c300290030c13b400c304430030c06dc00c304e50030c1ef400c307b70030c154c00c3006d0030c1f0c00c300d10030c136c00c300830030c20a400c3020f0094400a6023a0029837d80492001b022f0006c0f6c001b05e50006c1e4c001b05bb0006c1604001b058d0006c165c001b05590006c168c001b055b0006c1874001b03c90006c166c001b05930006c1614001b05bd0006c179c001b03ef0006c08ac001b052f0006c1edc001b05530006c0f74001b000d0014c19ac005300170014c00a400c3024b0030c018400c704550031c11d400c704790031c023c00c705db0031c18d400c705cf0031c018c013f036b004fc2094013f0095004fc036c013f0097004fc1d3c013f06d1004fc02f406d1006383348018e08aa0063836b8018e0cd6006380438018e0b26006382c08018e07be0063834f8018e0d36006381b48018e0ada006380468018e017a006380498018e0efe006380278018e000e006382ca8018e0b06006382ab8018e0a86006380e58190200c3024b0030c005c00c3066b0030c021c00c303c90030c08bc00c303ed0030c115c00c305d10030c018400c702d50031c19a400c700350031c0b3c00c701570031c1a6c00c704e90031c031c01b500618125801860cd60061804d801860792006181f68018607ba0061836a801860d2e00618367801860da60061804b8018609d20061816c801860222006183708018601de0061843180186019601088014c08ac0053052f0014c1edc005305530014c0034005300170014c19ac005300870014c08bc005303db0014c1794005307930014c16ec005305810014c1634005305970014c1564005305a30014c156c0053061d0014c166c005305930014c1614005305bd0014c179c005303ef0014c027c005304910014c11540053048d0014c11d4005304790014c176c005300290030c08fc00c306690030c014c00c3036b0030c209400c306f50030c036c00c307710030c1d3c00c305830030c08ec00c300bd0030c0da400c3070100ff4014e01360053810c8014e07de005381f68014e07ba005381ef8014e09b2005381148014e0d46005383528014e0d3a0053819b8014e067e005381a38014e0192005380198014e095a0053802f800e2005304750014c0f24005303dd0014c11e4005306350014c16cc005304930014c123c0053022b0014c14bc005307b70014c154c005300170014c19ac0053009b0014c166c0053058d0014c01b4005303df0014c0d74005300530014c0dac005300610014c018c005306e10014c206c005306e30014c207c0053010d0014c1d8c005306210014c00cc005300310014c0854005305990014c12ec005300270014c00a4014302f10050c167c014306b30050c1cdc099d) (ReplayFast.packedGroup 4 0x61823a801860792006181ee8018608f20061831a801860bce006181ef801860f2a0061822a801860c8e0061829c80186045e00618115801860a5e006183db801860aa60061837d801860082006183dd8018606d600618195801860132006180308027e0b9e009f82698027e010a009f84128027e0dea009f805f8027e0d16009f806a8027e0226009f80748027e013e00a1811a80286011600a1803180286033600a18385802860fde00a180848028601de0368804fc1bec013f048d004fc1244013f0539004fc14bc013f034d004fc0684013f01ad004fc14dc013f0445004fc1f7c013f0029004fc1c140995006380428018e011607808030c179c00c303df0030c1e5400c306fb0030c191c00c307b70030c154c00c3006d0030c08ac00c307270030c02bc00c307830030c00a400c3056d0030c083c00c301170030c111c00c3008b0030c020c00c306df0030c17ac00c304c70030c1afc00c3023b0030c17bc0c85004381178010e0f26004382c98010e0b0a004382de8010e0bce004381ef8010e0f2a0043829c8010e07b6004382f28010e0b76004382c08010e0b1a004382cb8010e0ab2004382d18010e0ab60043830e8010e0792004381158010e0a5e0043822b8010e084a004382138010e00c2004380218018e00c6009f810d8027e0cba009f83608027e059e009f815c8027e022e009f80cb804da00c703df0031c103400c7))
def a12 : List (Nat × Nat) := [(6,0x38b99281c80d606a033c13805b0268088038011), (20,0x34019e0b004f8244110010), (33,0xdda62208003c81c80d606a033c13805b0268088038010), (41,0x4001fe0f306782700e205b0278134060022010007c03800e), (48,0x1c5cdde5a808003cc1c80d4067828813e09c02d8134038010), (49,0x5800e206102d813c09a020), (71,0x2c20fe04001fc0dc05e02d808003e00e), (89,0x2e20fe04001fc0dc05e02d808003e00e), (104,0x6222fc834019e0c9050027012609103880c4038010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3df0071c103c01c7049f0071c104c01c702f70071c0c4c01c705e70071c1e3401c700550071c15f401c703110071c160401c7008b0071c038c01cb06430072c029c01cb00a10072c19c401cb05950072c1fe401bd00e382608038e0cfa00e3836f8038e062a00e3818c8038e03ba00e3834c8038e038e0202806fc113c01bf044d006fc165401a3012103ba40286085a00a1821880286082600a1821780286081e00a181098028607be00a1825c80286004600a1810780286001e00a1800380286041600a18185802860bbe00a18391802860fa600a18001802860cc600a180a680c22008705930021c16140087022b0021c14bc008707b70021c154c008700870021c05ac0087044f0021c11340087006d0021c08bc008703ef0021c1794008705bb0021c16f4008705c10021c1604008705e70021c0154008708570021c1ee4008700470021c176c0087056f0021c022c008700910021c010c014306650050c1be4014306eb0050c1bfc014305eb0050c0184014300010050c029c014305210050c19f4014306df0050c0d7c014303630050c07740143087d004fc10fc013f044100f3401860b02006182c9801860d1e006183388018602a605828000c0f7c0003050f0000c021c000302130000c2084000300230000c001c00030001025d4014e089e005383dc8014e0982005382268014e045e005382848014e1176005381228014e08c2005382fc8014e042e01408021c02440087058d0021c13040087022f0021c21240087003d0021c1664008703630021c1b7c008700f70021c190c008705f90021c0444008702170021c21140087075902ca40036000a000d81178003607de000d83c7800360456000d8297800360f6e000d82a9800360012000d82f28003607b6000d81ee8003607be000d82d4800360ad6000d83c9800360aba000d81e3800360b76000d82d2800360b02000d81e2800360b1a000d82cd800360b2e000d82c9800360ab2000d82c2800360b46000d82de800360ab6000d82f3800360c3a000d80068010e0f2a0043829c8010e0086005381258014e0dae0053836d8014e0dba005383338014e0db2005380298018600c2009f82478027e0922009f822a8027e08ea009f82498027e0bb6009f83238027e113e009f83dd8027e024a009f81078027e0656009f829a8027e022a009f808b8027e0232009f83458027e0832009f820d8027e0bd6009f818f8027e02d2009f83448027e068e009f83468027e013e00a1804d802860a4600a1838780286006600a1803a81ce2013f0647004fc1704013f0149004fc0514013f0871004fc05f4013f0225004fc058c013f073f027140186045e006181ed801860b1a006182cb801860ab2006182d1801860ab60061830e8018600a600618333801860dba0061836b8018607be006183ca801860a72006181e48018607da00618115801860a5e006183db801860aa60061822b801860ba200618206801860822006182778018601a20061841a8018600c2009f804f802860d8200a1815c80286022e0524804fc03a4013f009b004fc092c013f0063004fc0b3c013f069b004fc13a4013f00c7005940186010a0061811f801860496006181ee801860f0e0061805e80186016e0061816c801860c360061839780186018a006183d480b5a00a706dd0029c1b6c00a7024b0029c0f7c00a707950029c14e400a703c90029c08bc00a707930029c08ac00a7052f0029c1edc00a705530029c01b400a700530030c115400c3035d0030c191c00c3089f0030c1eec00c300af0030c1a5c00c306cf0030c083c00c3032b0030c15b400c3036b0030c0da400c300c10030c1a4c00c3008b0030c020c00c300ef0030c17c401f50053836e8014e0dae005381258014e045e005381f68014e0456005382978014e0f6e005382a98014e07ba005381ef8014e08ae005384478014e081a005382088014e09de0053836a8014e0d2e005383678014e0da60053841a8014e0136005381678014e09d20053816c8014e01160053832e8014e0106005383218014e01de005380888014e011e005380658218a0087022f0021c1e4c008705930021c1614008705bd0021c179c008703df0021c1e54008705390021c0f6c008705e50021c16ec008705810021c1634008705970021c1564008705a30021c156c0087061d0021c0f740087055d0021c08ac0087052f0021c010c00a704910029c115400a7048d0029c11e400a706470029c018400a703030029c027c00a7023f0029c014c0143021b0050c1974014306c10050c01d4014307bb0050c0d34014302f10050c1c14014304d30050c065c014304cb0050c1f7c0355005381158014e0a5e005383db8014e0aa6005382c98014e0b0a005382de8014e00c2005381818014e013e005380428014e07be005382f38014e07de0053822a8014e0bb6005382918014e01360053823c8014e08ea005383ca8014e0bca005382dd8014e0b02005380508014e0d520053842e8014e0656005383458014e00a600df81b58037e104a00df837a8037e016607708050c08ac0143052f0050c1edc014305530050c02140143023f0050c1154014306470050c14e4014303c90050c01b40143022f0050c0f740143056d0050c022c014306f30050c018c0143019b0050c03a4014307ef0050c0da4014300bd0050c2224014305ef0050c16540143020f0050c1c540143089f0050c04a4014306eb0050c0464014304d90050c0c7c0143067f044d4027e07be009f81158027e0a5e009f83db8027e0aa6009f82f38027e07de009f822a8027e0bb6009f82918027e0136009f823a8027e0792009f81ee8027e08f2009f831a8027e0b66009f83ca8027e0c8e009f829c8027e06ba009f83938027e015e009f803a8027e0ada009f80458027e0106009f804f8028606d600a18370802860dbe00a1832180286022200a1804780286103e00a1811e802860f7a0364804fc022c013f022b004fc14bc013f07b7004fc154c013f04d9004fc2034013f06eb004fc083c0f05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe380438038e042600e381f68038e011600e383c28038e002200e383218038e047600e383898038e0cfa00e380ec8038e0b2a00e380dd8038e0f1200e382b981752008705930021c16140087022b0021c14bc008707b70021c154c0087006d0021c08bc008705e50021c010c01c7021b0071c19bc01c707a10071c182401c7034b0071c0c4410ad004382c98010e0b0a004382f28010e07b6004380718010e0b76004382e08010e0b02004380238010e0b1a004381e48010e0b2e004382ac8010e0b56004382d18010e078e004382ad8010e0b4a004382d38010e078a00428071c164c01c705850071c15fc01c705e90071c08ac01c7052f0071c1edc01c705530071c021c01c7044f0071c0fbc01c7) (ReplayFast.packedGroup 2 0x72c003c01cb00170072c19ac01cb00870072c0f7401cb03df0072c08ac01cb00890072c1d5c01cb023b0072c186c01cb08110072c165401cb00cf031e4038e0a7e00e3827f8038e07ba00e381ed8038e0b1a00e382cb8038e0ab200e382d18038e0ab600e382d38038e0aba00e381158038e0a5e00e383db8038e0aa6))))
def a13 : List (Nat × Nat) := [(0,0x2aa044009e04d0180080032011), (6,0x3901ac0cf04e015809a022), (33,0xc44100072035c1a80cf04e01c00b604d0110078038011), (41,0x5842000ff07703901ae0cf05f028813e05e02e016c09401e), (48,0x31117441e40e406782f81600a20490238062011), (79,0x4001f20f60688324170078), (80,0xb00110078828c138092028013406002000e004802200e), (104,0x1e40f106a033c15e0a004f824805c01e), (111,0xc445f9078835c1a80cf050027c05c01e), (113,0x6222fc85802000f207883901a80cf05102700e006102f016c09a02000e004401c00c), (114,0x1d08e066222fc95502000f1072034019e07002f017009e04d02500b403e011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6690009c08fc0027022b0009c14bc002707b70009c154c002700870009c0fb4002705d10009c0fbc002703db0009c0f74002703df0009c022c002700910009c1bcc002700630009c029c002700e90009c00940027059b0009c0f14002705a50009c0f1c002705ab0009c0f24002700350009c1e1c002702110009c134400270013000ac0064002b050f000ac0054008700bf0021c02dc008700d30021c176c008706010021c02d4008705e70021c16fc008705bd0021c1614008705870021c157c008705630021c1ccc008706ed00a8400960bca002582dd800960b020025811f80096010e002581ef800960b26002582c2800960b7a002582e0800960bce002583dc800960bb60025842c8009607d60025800780096000e00258326800960b06002582ab800960b2a00258376822e20007078f0001c08ac0007052f0001c1edc000705530001c021c0007000d0001c05ac0007044d0001c00140007022f0001c0fbc000703ed0001c0024000705e50001c0f6c000703dd0001c00940007059b0001c0f14000705a50001c0f1c000705ab0001c0f24000705b10001c1fcc0007088f0001c1754000705bb0001c14fc000708850001c03940007008b0001c19bc000700430001c011c000700a70001c000c014b02230052c1a3c014b06850052c1e6c0b150003800b8000e0bca000382dd8000e010e000381098000e089e000381ec8000e07be0003825c8000e00460003827d8000e000e000381058000e0b0e000382de8000e0bce000382ed8000e00020003825d8000e0bd60003800180296032600a582c580296037a01748023c1edc008f05530023c0244008f02350023c1134008f06430023c0294008f00110023c19f4008f06df0023c08b4008f065f0023c15cc008f05b70023c06ec008f01dd00f34010e0cde004381158010e0a5e004382268010e07ba004383f98010e111e004384428010e0f6e004382a98010e010e004382278010e07de004381ef8010e008e004382df8010e05f2004382f38010e001e004383478010e0bb6004382878010e008600eb80538208201cb053f0072c113401cb052f0072c15b401cb018b0072c067401cb08070072c1abc01cb062903ef4010e0456004382978010e07ba004383f98010e111e004384428010e05f2004380078010e0f6e004382a98010e010e004381098010e07da004382e88010e00da004381178010e046a004380458010e0122004383218010e0f0a004380cd8010e0cb2004383ab8010e00220043836f8010e0476004381828010e0b92004383828010e060e004380f5807ea004b078f0012c08ac004b052f0012c1edc004b05530012c021c004b000d0012c05ac004b044f0012c1134004b00050012c08bc004b03ef0012c0fb4004b00090012c0f6c004b03dd0012c164c004b05850012c15fc004b05e90012c010c004b066b0012c005c004b00250072c127c01cb04310072c10cc01cb07f30072c0c4c01cb05e70072c14fc01cb057d0072c160401cb058d0072c165c01cb05590072c168c01cb055b0072c169c01cb055d0072c187c01cb00eb0072c028401cb003f0072c029c01cb00e50076c15bc01db018b0076c1e8401db019d0076c201c01db06af0076c1bdc01db06eb0076c1f7c01db07db0076c0c6401db07630076c085c01db00330076c059c061d00eb824f803ae0bce00eb82be803ae0b0200eb8338803ae0d0a00eb82ca803ae061200eb80e4803ae037a07e68072c022c01cb02350072c005c01cb066b0072c026c01cb00870072c113c01cb03ef0072c190c01cb00a50072c1ca401cb070d0072c19f401cb06df0072c08b401cb00a10072c0c5401cb03190072c00fc01cb01dd0072c069c01cb06210072c0854031100258021800960b26002582c280096089e002582268009607de002582f28009607b6002581ee800960b76002582de800960bce002582ed8009601d6002580128039601ca00ed8447803b6078a00ed81e4803b60b4a00ed82d580f1a01d7044f0075c0fbc01d705e70075c176c01d705810075c19ac01d7044d0075c08bc01d7022b0075c14bc01d707b70075c154c01d703df0075c08d401d708410075c062c01d707a10075c14ec01d7019d0075c201c01d706af0075c1bac01d706ad0075c1f7c01d706290075c17ac01d703630075c009c01d7003f0075c000401d706710075c018401d7054302ca4009e0dc20027800b8009e0cd60027804d8009e0ec6002783108009e006200278013812ea01cb03dd0072c0f6c01cb05810072c163401cb05970072c156401cb05a30072c156c01cb05a70072c157401cb044f0072c0fbc01cb05db0072c08ac01cb052f0072c1edc01cb05530072c005c01cb066b0072c026c01cb02190072c164c01cb00870072c113401cb006d0072c0fb401cb00250072c0d2c01cb05d70072c022c01cb00e30072c190c01cb00a90072c039401d707090075c1a3c01d706710075c00e401d705830075c165401d700330075c133401d705430075c19540b3100e582c080396002e00e5833580396043200e581ef8039601ca00eb82a1803ae0b2a00eb830a8016a01cb00a70072c02a401cb05810072c005c01cb066b0072c164c01cb00870072c084c01cb03df0072c12e401cb00230072c13ec01cb00070072c160c01cb04bb0072c0f3401cb00030072c188401cb05890072c08a401cb06b70072c1ccc02a500e3810c8038e089a00e3833e8038e0dbe00e381af8038e06c600e380ee8038e034e00e3826f8038e107a00e383a18038e0b3200e381228038e006608ae8012c0f6c004b05810012c1634004b05970012c1564004b05a30012c156c004b05a70012c08ac004b052f0012c1edc004b05530012c005c004b066b0012c026c004b02190012c164c004b00870012c084c004b03ed0012c1744004b006d0012c14fc004b08850012c160c004b000f0012c1a3c004b00250071c00fc01c700a70071c038c01cb056f0072c039401d7008d0075c0fdc01d703510075c1e2c01d7062b0075c1c4c0b29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2582b7800960ada00258287800960b62002582d580096078e002582d280096078a0025800a8009600fa0025806c8009601fa00258023800960f0e002580218009607ce00248023c1304008f044d0023c1bd4008f06730023c2254008f03510023c1a64008f07d90023c07ac008f04df02844010e047e004381ee8010e0f0e0043805b8010e0c36004380628010e00f6004381ff8034a004b04c10012c1134004b03f90012c0264004b08950012c1a64004b083d0012c1f64004b04d70012c1664004b011b0012c02f4004b067704114005607be001582878005609820015804380056042600158000800560046001581758005604160015837f8005603260015809780056028600158330804d20027) (ReplayFast.packedGroup 2 0x25822680096089e002580098009607b6002582f2800960b76002582c0800960b1a002582cb800960ab2002582d1800960ab6002582d3800960cd20025811f80096045600258297800960f6e002582a980096010e002581f6800960ba2002580368009607de002581ee8009607be002582de800960b82002582f38009600aa002583dc800960bb6))))
def a14 : List (Nat × Nat) := [(1,0x100072033c13807002b0134044011), (9,0x7903901a80cf0510270124071030816c09a0220100078038011), (10,0x2aa04401c00d7064827c13808e030013c09a0300100078038011), (18,0x2e904001c80d706a033c14409c038816c09a0220100078038011), (19,0x55408f01fc0b604f00f8064022004), (33,0xe847030b805381c808003881780a004f026812806000e), (35,0x74108003901c00d7067828813e09c04081c40c001c), (113,0x64a31084001e00e406b833c14409c04081c00c205c02d814009e04a010007c03800e), (114,0x6ef08003c41c80da06b835019e0cc05102700e0060)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x383db8000e0aa6000380438000e000a000381f68000e001a000382268000e0ba2000380b58000e089e000380368000e07de000380048000e07b6000381ee8000e07be00038001800960cd2002580128041e081e0107824f8041e0826010783f98041e0bce010781e48041e0afa010782d58041e0b02010781e38041e0b1a010782d28041e0b2e010781e28041e0ab2010782cd8041e0b46010782c98041e0ab6010782c28041e0b4e010782bf8041e0aba010782f48041e0f1a010780788041e05ee0107804d8041e0cd6010780828041e0622010780c58041e0f420107829d8041e033a010783578041e0cca010783568041e05c6010780838043e007e010f803e8043e01b2010f808780456021a01158386804560dea01158378804560c420115818c80456062a0115810a8045603ba01888087c10c4021f042f0087c08f4021f00c90087c1fdc0619010d811f8043600f6010d80698043601aa010d81ff80436016e06048083c10b4020f042f0083c084c020f00230083c1d54020f020b0083c053406110105833580416086201058217804160cd20105811f80416010e01058109804160116010583798041600c6010580538041601d20105804a8041609f601058429804160632010581858041607d6010584448041601aa0105818680416047a0105838b804160d46015e8078c0f7c01e3044f0078c08ac01e3052f0078c1edc01e305530078c0fbc01e3040f0078c104c01e303db0078c0f7401e3044d0078c1fcc01e303c90078c16ac01e303c70078c169401e303c50078c166c01e305930078c161401e3057f0078c17a401e3078d0078c10c401e306690078c08fc01e300870078c084c01e300550078c0c4401e3008b0078c024401e306f30078c19bc01e300630078c029c01e300e90078c025401e308530078c0c6401e303eb0078c003c01e306990078c193401e300d50078c0c2c01e3030d0078c08f401e301210078c1c5c02b900258001800960cd2002580028009607da0025800680096089a002582e880096089e002581f7800960f1e00258115800960a5e002583db800960aa600258004800960bca002581ed8009607ba002581ef800960b76002582c0800960b1a002582cb800960ab2002582d1800960ab6002582d380096004a00f1810d803c60e1600f1838c803c60cde00f18335803c60cda00f183d0803c605fa00f182b7803c60ada00f18307803c605d600f183dc803c6109200f1801e803c60b6200f18075803c60b5600f18097803c6068200f1844a803c6078e00f180a1803c601ee00f1804c803c60b4a00f18376803c60dde00f18084803c6078a00f18198803c60b3e00f18087803c6003204ac8012c0f74004b078f0012c0f6c004b00090012c1794004b05bb0012c1604004b058d0012c165c004b05590012c168c004b055b0012c169c004b055d0012c000c004b06690012c08ac004b052f0012c1edc004b05530012c021c004b000d0012c05ac004b044f0012c1134004b00050012c01b4004b022f0012c0fbc004b03ed0012c0f7c004b00250078c026c01e300170078c029401e300f10082c00fc020b005d0082c01f4020b00d90082c0404020b03c90082c15bc020b05ab0082c2104020b018b0082c1e84020b053b0082c0674020b06af0082c0f1c020b06eb0082c1ab4020b05a50082c0f14020b059b0082c164c020b05850082c16f4020b05e70082c17ac020b05db0082c009c020b05b70082c1754020b06190082c1dbc020b05950082c1334020b05430082c0574020b080500c040406089a010182e8804060f1e01018115804060a5e010180b5804060f6e010182a98040607ba010182d8804060086010182ea804060e1a0101837a804060de201018310804060b6e010182b980406042a010180d3804060322010180ee8062201e3044d0078c113c01e305e50078c16ec01e300250078c029401e3022b0078c14bc01e307b70078c154c01e300170078c026c01e303db0078c160401e3058d0078c165c01e305590078c168c01e3055b0078c169c01e306690078c021c01e302130078c0fb401e305d10078c05ac01e3006d0078c08bc01e303ef0078c0f6401e303dd0078c008c01e3020b0078c03c4020305bd0080c1614020305930080c166c020303c50080c1694020303c70080c16ac020303c90080c15b4020305b10080c03ac020308410080c062c0203053b0080c1754020305b70080c05d4020306f50080c036c02030237028f403c6045600f18297803c60f6e00f182a9803c6010e00f18109803c6002e00f18429803c6000e00f181f5803c60cd200f18011803c6089e00f181ee803c607be00f182f3803c60bb600f18000803c6097600f182f5803c6079a00f181e7803c601da00f182b7803c60d5a07a08076c08fc01db00eb0076c01ec01db007f0076c039c01db06210076c1c340f0d00eb8062803ae0186061a805ac1adc016b070f032840296045600a58297802960f6e00a582a980296002e00a581ee8029607b600a582c0802960b1a00a582cb802960ab200a582d1802960ab600a582d3802960aba00a5833480296047e00a5804380296042600a581f6802960ba200a58045802960de600a5803180296006a00a580538029601d200a5804a80296079200a5827d8029610a600a582d58029607d600a581e380296111200a5806a802960b4a00a5830c80296078a00a582ea802960b3600a582db802960b2600a582ca802960d4600a582c1802960a8600a5838b80542004b06690012c08ac004b052f0012c1edc004b05530012c021c004b03ed0012c1134004b05d10012c113c004b006d0012c08bc004b03ef0012c0f6c004b03dd0012c0f7c004b00130012c0094014b05850052c164c014b059b0052c0f14014b05a50052c0f1c014b05ab0052c0f24014b056d0052c16c4014b08470052c2104014b07a10052c1754014b05bf0052c16dc014b06ad0052c179c014b00990052c1bd4014b05eb0052c176c014b00010052c143c014b007d0052c03640085) (ReplayFast.packedGroup 3 0x10f82d28043e078e010f82d58043e0792010f82b68043e012e010f80488043e0222010f808180092020f044f0083c08ac020f052f0083c1edc020f05530083c1794020f05bd0083c1704020f05e70083c1304020f07b90083c2124020f05130083c176c020f002b0083c04bc020f00010177400960496002581f6800960b6200258447800960baa0025834b800960d9e00258369800960b6e0025808d8009601de0025807d8009610c6002583838009601960108800cc1b74003306db000cc1b5c0033044f000cc113400330211000cc0064004b050f0012c176c004b05e70012c16f4004b05bf0012c1614004b085f0012c2124004b05630012c2294004b04cd00ae4000e0f1e000381158000e0a5e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x10784348041e0dba0107836b8041e0496010780438041e089a010781ed8041e07ba0107825c8041e07d2010781f58041e020e010f82c28043e0b26010f82cd8043e078a) (ReplayFast.packedGroup 0 0x10781ef8041e0456010782978041e0f6e010782a98041e07de010781178041e0032))))
def a15 : List (Nat × Nat) := [(1,0x80039019e09c02b0134044011), (12,0x8083901b40d706a033c14409c027808803c01c009004401e004), (18,0x1c0c2fc17c08083c81c809c03801b00c805e02e016c09e01c), (82,0xba20f2072035019e0a204901c40c205b026808003e011), (90,0x325169c1e40e4067828812408601f80b004401f), (117,0x1d08e060e403881bc0c804f), (118,0x3a11c0c1c807103601900bc050027812808c030010007c02c00e), (120,0x72035c1a80cf051827c13807102d8134038011), (128,0xe061700a704781c80d706781c80e205e02b014009a04a018008003e00e), (130,0x28c138071030816c09e04d00f807002200e), (131,0x11008083901ae0d4067828813807002d81340600220100078038011), (134,0x1d08e2e1700a7028c10007103701780a004f026812806000e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1383db8004e0aa6001380368004e045e001381f68004e046a001380458004e0122001380418004e0032001380518004e002e001380818004e047a001380098008e04c6002382eb8008e0602002383238008e0c2a002382608008e0df60023819a8008e0dda0023838a8184200330675000cc1b7c003300190011c098c004703010011c0d8c004706fb001e40066089a0019842b8006604aa00198182800660e4e062a800bc14bc002f07b7000bc154c002f0091000bc08d4002f00a3000bc0444002f0103000bc004c002f0263000bc0c04002f06fb000bc2124002f003d000bc0d14002f0363000bc1b94002f00f700844004e089a001381178004e0a5e0013827f8004e0a7e001384428004e10ae0013817c8004e04aa001383938004e006e001383148004e0c5a001381838004e060a0013811d8004e01de00138349803ea0007000d0001c00140007022f0001c1e3c0007022b0001c14bc000707b70001c154c000700090001c000c002708690009c009400270013000bc005c003300190011c04140621001983c780066045600198297800660f6e001982a98006600120019800280066001a001980018006600260019800b800660cd60019804d80066004a0019833480066045e00198434800660496001980438006607da00198226800660ba2001982278006600da001981f7800660bca001981ed800660b7600198052800660b02001982b6800660b1a001982d5800660b2e001981e3800660ab2001982d2800660b46001981e2800660ab6001982cd800660b4e001982c9800660ade001982c2800660b7a001982f3800660bb60019800a80066007e0019803e8006601b20100800ac0f74002b00eb000ac19a4002b023f000ac021c002b0213000ac0f7c002b0853000ac008c002b03eb000ac001c002b0787000ac12ec002b00e7000ac0f3c00f5001380128004e00260015807880bda002700250009c08ac0027022f0009c21a4002706dd0009c1b6c002706d70009c113c0027044d0009c0fbc0027052f0009c1edc002705530009c1794002703db0009c0f7c002700190009c004c002b066f000ac19b4002b02fd000ac183c002b02eb000ac1ee4002b012f02894004e07b6001382f28004e0b76001382c08004e0b1a001382cb8004e0ab2001382d18004e0ab6001382d38004e0cd2001381f68004e089a001382e88004e089e001381f78004e0456001382978004e0f6e001382a98004e07ba001381ef8004e0026001582b78005605fa001582b6800560c1e00158075800560f7200158424800560b5600158289800560682001581e3800560266001582d2800560676001581e2800560e22001582cd800560b2600158037800560b0a00158110800560b7a00158256800560bce0015802e800560bb600148012c08ac004b022f0012c21a4004b024b0012c14bc004b07b70012c154c004b00870012c041c004b009b0012c19ac004b00170012c0094016b0313005ac0c44016b0697005ac1b3c016b008b005ac028c016b0319005ac0c5c016b0111005ac023c016b00ef005ac2114016b023d005ac1fb4061900258115800960a5e002583db800960aa600258083800960136002581178009610d20025836d800960dae002580b580096089e002582268009607de002581f6800960bca002581ed8009607ba002582dd800960b02002582c6800960b2e002582ac800960b46002582ad800960b4e0025805a80096069600258312800960ade002582b6800960d2e00258367800960da6002582d8800960b560025844a8009606a2002581e380096011a00258077800960b4a002581e2800960b36002582c98009600c2002582c2800960b7a002582f3800960bb6002580878009601fa002580858009610c60025805c80092021f00170087c19ac021f00870087c084c021f03d90087c0f7c021f04b90087c008c021f00010087c001c021f020b0087c0bac021f04bb0087c064c021f04f90087c05d4021f01bd018d402d60bca00b582dd802d60cd600b58115802d60a5e00b583db802d60aa600b5804d802d60db600b5836b802d6049600b58043802d607b600b581ee802d6011600b58051802d6015200b58053802d6022200b58081802d6016a010f80308043e0b36010f81e28043e0b4a010f81e38043e0b56010f81e48043e022a088e805ac08ac016b052f005ac1edc016b0553005ac005c016b066b005ac026c016b0087005ac084c016b03ef005ac1794016b03db005ac0f74016b03df005ac12e4016b0023005ac13ec016b03eb005ac001c016b0025005ac0f24016b05ab005ac0f1c016b05a5005ac0f14016b059b005ac164c016b0585005ac16f4016b05e7005ac176c016b0557005ac12ec016b040b005ac0f34016b00b503104041e0456010781178041e10d20107836e8041e0496010782978041e0f6e010782a98041e010e010782278041e089a010780838043e0626010f81888043e05ee010f834b8043e0d9e010f80458043e0122010f83378043e0632010f818b8043e0c86010f80778043e0222010f84228043e01a2030c8083c08ac020f022f0083c21a4020f06dd0083c041c021f066f0087c0d2c021f02fd0087c21240055010782f28041e0b76010781158041e045e010784348041e0dba0107836d8041e0dae010781258041e089e010782268041e0a5e010783db8041e0aa6010781ed8041e07ba010780878041e014e010780838046600c2011982cd80466078a011982d280466078e011982d58046607920119844780466022a056c8030c19c400c305810030c01840233054302ca404560da601158367804560d2e0115804880456011601158081804560222011581f68045607ba011582d880456004a011582ea8045602360115805c804560b6e011580778218a021f022b0087c14bc021f07b70087c154c021f00870087c1794021f03db0087c025c021f05ab0087c0f1c021f05a50087c0f14021f059b0087c164c021f05850087c1704021f08490087c00ac021f034b0087c022c0c85) (ReplayFast.packedGroup 3 0x23820c814d2002f06dd000bc1134002f022b000bc14bc002f07b7000bc154c002f05e5000bc0f6c002f0115000bc0f24002f05ab000bc0f1c002f05a5000bc0f14002f059b000bc164c002f0585000bc1704002f084900154004e089e001381158004e0a5e001383db8004e0aa6001380368004e045e0013800c8004e002e001380098008e04360023835f8008e00460025813180096060200258177800960a72002583238009609820025808b80096025e00258014800960dd205128011c113c0047052f0011c14fc004708570011c0954004702e10011c191c004707270011c045c024900198423800660f420019835480952002f034b000bc215c05f9001382278004e089a001381158004e0a5e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x869000bc008c002f053f000bc0094002f0255000bc0bf4002f0647000bc0494002f00170015c045c005706bf0170400961092002a800bc092c002f022b000bc14bc002f07b7000bc154c002f008b000bc020c002f001703214008e0dba0023836d8008e0a5e002381318008e06020023829c8008e0c8e002383dd8008e113e0023842f8008e041e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x52f0009c1794002703db0009c0f74002705bb0009c16040027058d0009c165c002705590009c168c0027055b0009c169c0027055d0009c004c002f06db000bc1b74002f) (ReplayFast.packedGroup 0 0x27044f0009c11340027022f0009c08ac0027))))))
def a16 : List (Nat × Nat) := [(1,0x39019e09c02b0134044011), (9,0xe406b835019e0a204e01c00b604d0110078038010), (10,0xe847032aa04401c8080038817809e04d025008002200e), (12,0x4001c80e106b835019e0c904e0078038010), (48,0x1888ba20f2072033c17c0b00510248062011), (138,0x7030b084041e40f107202700e006102d813c09a01c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1182ad800460b4e001182ae800460022002581258009610d20025834b800960d9e002583698009606220025818c80096062e0025818a80096011600258041800960cba00258321800960dc2002580778009602220025840e8009602120025806581812002302570008c08ac0023052f0008c008c002303110008c197400210023835481e82002303130008c095c002307270008c08ac0023052f0008c00440047067d0011c1b7c004703150011c0c64004701c703de40046045600118297800460f6e001182a9800460106001180458004606260011812b800460866001182188004601360011810c8004600da00118321800460152001180118004600220025837b800960dd60025839f80096061a0025800f800960f160025810b800960066002580b380c3a0047009b0011c08f4004701c70011c0724004703190011c0c340047001f0047400460e4e0011829c80046045600118297800460a820011831680046088e0011811d80046024600118107817ba001700130005c113c0017044d0005c08bc001705e50005c0f6c0017022b0005c16ec001705810005c1634001705970005c1564001705a30005c156c001705a70005c002c002308690008c008c0023065d00084008e0dba002381258008e0456002382978008e0f6e002382a98008e00da002381ee8008e0ade002381308008e0696002382d88008e0c92002384338008e0d2e002383678008e112a0023808d8008e041e002381928008e0dc2002380468008e0182002383498008e01de002383e68008e01f600238309817c2002306dd0008c1b6c0023024b0008c0f74002303db0008c1794002305bb0008c16040023058d0008c165c002305590008c168c0023055b0008c169c0023055d0008c08ac0023052f0008c1edc002305530008c026c0023006d0008c0fb40023008b0008c020c002306430008c0444002300110011c098c004705d70011c219c0047089f0011c0ca40047020f0011c17bc004700c10011c02ec004703610011c189c0047069f0011c1cbc004703630011c0d7c004706e1040e40046045600118297800460f6e001182a980046010600118045800460dba0011836d8004600da001181ed8004607be0011827f800460a7e0011808a800460792001182d580046078e001182d280046078a001182cd800460b26001182c2800460b7a001182f3800460f2a00118323800460c920011809280046041e00118223800460bde0011811d80752001700130005c113c0017044d0005c08ac0017052f0005c002c0023021b0008c1974002307a10008c09840023001701a54002e0456000b82978002e0016001180088008e04c6002381a58008e0d5207a08008c0f6c002305e50008c16ec002305810008c1634002305970008c1564002305a30008c156c002305a70008c0f74002303ed0008c11340023000b0008c18940023022b0008c14bc002307b70008c154c002300130008c026c002305d10008c113c0023022f0008c0f7c002304ff0008c2214002300e50008c16ac002303c70008c1694002303c50008c166c002305930008c1614002305830008c16f4002305e70008c1e54002307270008c02bc002306290008c1e6c002308730008c00dc002307bd0008c15bc002303510008c0c6c002301b70008c0d4c0023034f0008c1714002306790008c1a4c002300ef0008c1a04002306e10008c1a0c002304eb03af4002e07ba000b81ed8002e0bca000b82dd8002e0b02000b82c68002e0b2e000b82ac8002e0b46000b82ad8002e0b4e000b82ae8002e0026000b81158002e0a5e000b80b58002e089e000b82268002e0f6e000b82a98002e00da000b81f78002e07da000b81ef8002e0116000b80418002e0016001184478004604c6001182eb800460792001182d580046078e001182d280046078a001182cd800460b26001182c2800460b7a001182f3800460bb6001182918004601c6001183218004600220023843f8008e0dd200368008c026c002303630008c023c002304eb0008c032c0c4d000b81158002e0a5e000b83db8002e0aa6000b80418002e0116000b80098002e0136000b82278002e089a000b80368002e09fe000b829f8002e001600118323800460e4e00118439800460c5a001180088008e088e0023811d8008e025200238107817ba001700130005c113c0017044d0005c002c004706750011c19f4004706df0011c099c004702650011c09a40047062b0011c0774004701a70011c1ba411750017829f8005e0c8e001783938005e024a00178223821ca0017008b0005c08ac0017052f0005c1edc001705530005c020c001706430005c02b4001700a90005c16e4001705e90005c026c001703ed0005c1744001703ef0005c0f6c001703dd0005c0f7c001707950005c1774001708510005c179c001705bd0005c1614001705930005c166c001703c50005c1694001703c70005c16ac001703c90005c002c002f0223000bc1c4c002f0563000bc1dbc002f00cd000bc033c0c35000b81158002e0a5e000b84428002e04b6000b80458002e0f6e000b82a98002e0106000b83218002e0206000b80558002e0152000b829f8002e09fe000b804d8002e0432000b81f68002e0ba2000b80368002e07ba000b81ef8002e0c52000b83cd8002e10e6000b83de8002e00d2000b81338002e04b2000b811b8002e036e000b81328002e0bde000b83498002e0d02000b82e28002e0d06000b80058005e01f60017825d8005e07f6001780248005e0076001781e68012a0027022b0009c14bc0027016b0009c1edc002705530009c01b40027022f0009c004c002f0413000bc11ec002f0257000bc0c4c002f02f7000bc1124002f0539000bc1c9c002f011d000bc1304002f0055000bc1bec002f0029000bc1e0c002f0181000bc0c44002f0117000bc083c002f0535000bc071c002f01c9000bc022c002f0091000bc020c002f02e3000bc1f8c002f0319000bc0c34002f06bf000bc0c5c002f06df000bc03bc002f0845000bc04440c85) (ReplayFast.packedGroup 3 0x3df0008c1e54002305dd0008c0954002305e70008c1ee4002305bd0008c1614002305930008c166c002303c50008c1694002303c70008c16ac002303c90008c16c4002300eb0008c1754002300110009c1be4002706eb0009c004c007705b7001dc00940077025b001dc00ac007706b5001dc140c0085002b80a880972004b00850012c1a2c0ee1001382268004e09be00528008c0954002308490008c00f40023025f0008c16dc002306e50008c03dc0211000b81f68002e089a000b82e88002e045e000b81158002e0a5e000b83db8002e0aa6000b81ed8002e07ba000b80098002e0136000b800580046093e00118189800460bce001182be800460b02001182c6800460b2e001182ac800460b46))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13829a8004e0bde0013820c8004e017e0013817c8004e065e001384248004e0f5a001380638004e0646001381148004e01ee01088008c03a4002300b10008c0444002305b90008c17a40023022b0008c14bc002307b70008c154c0023000b0008c0214002303ed0008c1134002305d10008c113c0023006d0008c0fbc002303db0008c0f740023) (ReplayFast.packedGroup 1 0x4e0456001382978004e089e001384338004e0c8e0013829c8004e0222001383db8004e0aa6001380428004e089a001380368004e006e001380938004e041e))))
def a17 : List (Nat × Nat) := [(5,0x3901ae0d406782700e005b0268088038010), (8,0x2c2100072035c1a80cf051027012008002f01700b604d0110078038010), (9,0xb084001c80d706a033c1600a2050027012208003881780b805b0268078038010), (11,0x8003c81e20e406a033c1920a20500248122010), (17,0x8003901c20d706a033c192091), (18,0x2e007f038813c09a02d), (21,0x1e40e406782f81600ad051027012409004700b8038010)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5380428014e047e005380368014e017e005383b88014e0eee005380898014e041e005380848014e02560053807b8014e022e005381748014e109202e08025c1c74009707190025c086c0097023f0025c0494009701270025c045c0097020f0025c0b94009700bf03bb4011e060e004781798011e09820047808b8011e025e004780148011e0dd20512801bc14bc006f016b001bc21fc006f06e9001b400ee089e003b812a800ee04a2003b8260800ee0f72003b8424800ee007a003b8097800ee04be003b8134800ee028e003b807b800ee018e003b810b8213a002303db0008c1794002305bb0008c16040023058d0008c165c002305590008c168c0023055b0008c169c0023000b0008c08ac0023052f0008c05ac0023044f0008c1134002303ef0008c0f7400230011001dc011c00770023001dc15bc0077056d001dc16c4007705ab001dc0f1c007705a5001dc0f140077059b001dc164c00770585001dc16f4007705e7001dc176c0077003b0025c1bd4009708950025c21fc009706e9001b400ee07be003b8115800ee0a5e003b83db800ee0aa6003b81ed800ee0b1a003b82cb800ee0ab2003b82d1800ee0ab6003b82d3800ee0032003b8291800ee0046003b82b6800ee0b56003b81e3800ee0b4a003b81e2800ee0b36003b81ee800ee07da003b8226800ee0ba2003b82b7800ee01d6003b8227800ee0c8e003b804d800ee00da003b8025800ee064a003b8433800ee0e56003b8375800ee006e003b80a9800ee06a6003b8059800ea009703df0025c08ac0097052f0025c1edc009705530025c148c009700230025c026c009700850025c08fc009700bf0025c1a2c009700d50025c0374009700e10025c1dbc009703310025c1c54009700370025c02cc06a5004781158011e0a5e004783db8011e0aa6004780058011e07b6004782f28011e0b76004782c08011e0b1a004782cb8011e0ab2004782d18011e0ab6004782d38011e00220047800c8011e0136004782dc8011e0bd2004781f68011e089a004782e88011e089e004780368011e045e004781f78011e07be004783ca8011e0bba004781308011e10a2004782f38011e1082004780c58011e0f420047829d8011e033a004783578011e0b7a004781348011e0dd6004782c28011e0dea004780638011e0166004782c98011e004a004782cd8011e04b6004781e28011e0b4a004781e38011e0b56004781e48011e00760047812e8011e0a86002a801dc0f7c007706b5001dc00fc0077007f001dc02040edd001981f680066089a001982e880066089e00198115800660a5e001983db800660aa6001981ee800660032003b817e800ee0ade003b8130800ee0df6003b8424800ee007a003b82d8800ee01d6003b8433800ee0682003b81a9800ee008e003b8192800ee0dca003b807b800ee0132003b8012800ee022601088008c08ac0023052f0008c1edc002305530008c002c002300850008c08fc0023044f0008c11340023022f0008c0fbc002303ed0008c0f74002303df0008c08d40023008b0008c0244002306f30008c018c0023019b0008c02a4002300ad0008c0444002300b10008c03a400230011001dc004c00770647001dc00ec009706f70025c1be4009706eb0025c00dc009700490025c1754009705b70025c031c009706e10025c023c009701090025c006c0097001d0025c0914009700ef0025c03d4009706010025c16d4009707f10025c08ec03f5004981ee8012607b6004982f2801260b76004982c0801260b1a004982cb801260ab2004982d1801260ab6004982d3801260aba00498115801260a5e004983db801260aa60049804280126047e004981ef801260b620049830c801260792004982d580126078e004982d280126078a004982cd801260b260049803b801260b0a0049806a801260b7a0049805f801260bce004982c1801260bb6004980a9801260a46076e801dc11340077044f001dc002c0077022b001dc14bc007707b7001dc154c00770091001dc1bcc00770063001dc02a4007700b1001dc03a400770011001dc004c0077016b001dc219c00770049001dc1ba400770715001dc21fc0077003b0025c031c0097008f0025c00940097001f01904012604560049829780126089a00498227801260016004983db801260aa600498048801260de600498031801260152004980588012601d20049800880126002600498433801260c8e0049829c801260116004980428012600da004981f78012607be0049801b80126024e00498107801260bde0049805f80126065e004982c380126018e00498047801260b7a00498291801260bce05da8009c0864002705b90009c17a40027022b0009c14bc002707b70009c154c002700850009c0fb4002705d10009c01b4002703ef0009c0f6c002703df0009c1e54002705dd0009c2144002705e70009c16f4002705850009c164c0027059b0009c0f14002705a50009c0f1c002705ab0009c0f240027003f0009c010c0027025d0009c1c240027068b0009c1334002705430009c00e40027025b0009c00cc00270655012f40046045600118297800460f6e001182a9800460016001180318004601d200118058800460de600118048800460116001181f680046089a001182e880046089e001180368004607de001182f28004607b6001180088004e0c8e00138009801260df200498375801260df60049801b801260b82004982df80126060e004982c2801260bce00498012801260b26004982ed8012605f2004982cd80126078a004982d280126078e004982d58012607920049801f8012602a202fa801fc0214007f03df001fc1ad4007f050300214004e0456001382978004e0f6e001382a98004e00c6001380748004e0222001383798004e0122001380458004e02d6001382278004e10ce00138009800fe0dd2003f838a800fe10fe003f801d800fe004a003f817c800fe0642003f8424800fe108a003f807b80c8a0077008b001dc02140077023f001dc0cbc00770339001dc02fc0efd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x19838e800660f420019801d800660032003782b7800de04c20037804d800de0d82003782d8800de01d60037829c800de0c8e00378433800de006e004781758011e112a004781928011e022e0047805f8011e0ee2004780958011e0226004781078011e0212004781fa81dda00770719001dc1c2c0077021b001dc08ac0077052f001dc1edc00770553001dc02140077044f001dc01b40077008b001dc02440077065d001dc1afc0077003b0023c14e4008f06470023c219c008f00370023c011c00a700c70029c012c00a706e90029c014c00ab02f9002ac0b9400ab04c1002ac04bc0285005383db8014e0aa60053810d8014e089e005383238014e008e005380638014e0e3a0053838c8014e0e16) (ReplayFast.packedGroup 2 0x4607b6001182f2800460b76001182c0800460b1a001182cb800460ab2001182d1800460ab6001182d380046045600118297800460f6e001182a98004600160011804280046047e001181f680046089a001182e880046089e001180368004607ba0011800880066043600198385800660e32))))
def a18 : List (Nat × Nat) := [(8,0x8003901ae0d4067828813805b0268088038010), (9,0x1700a704781e40e406a033c14409c049024010007102f016c09a022010007c038010), (31,0x74238195502e014e07202000e205e027813409402f), (36,0x1d002e012e08f03c81c80d406782f81600a204e024811c080038817809a022010007c038012), (37,0xd006482c015809c04882380e206e02e014009a04a0108070030010)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33d0008c1f7c002306c70008c1a9c002303430008c00cc002305f7001c4003e047e000f826e8003e0aa6000f80438003e08e6000f81ef8003e05fe000f83558003e1092000f81a18003e001a000f81248003e0132000f837a8003e018e000f807b8003e0dca000f80848003e0216000f80898003e10b2000f81f581d3a001b02ff0006c1aac001b02d30006c12bc001b019d0006c0d6c001b06990006c050c001b045b0006c1184001b04c90006c228c0405000b81098002e0906000b82408002e096e000b80c18002e0daa000b83068002e098e000b83eb8002e0ff6000b811e8002e0446000b83918002e0e4a000b81ad8002e0666000b82c18002e063a000b835c8002e0a22000b802e81412000f03df0003c1374000f05530003c143c000f00870003c0f64000f04350003c159c000f03c50003c166c000f05810003c0b4c000f008b0003c002c000f023f0003c19a4000f06f30003c018c000f00a70003c03a4000f00950003c2164000f035b0003c0fac000f000f0003c001c001b077f0006c0354001b03270006c155c001b05950006c08f4001b014f0006c12cc001b07170006c1a8c02b9000b82258002e046a000b81158002e0116000b80cd8002e09ba000b82a98002e0122000b80368002e0792000b81e58002e07b2000b821a8002e0ace000b81e28002e0b36000b82c08002e06aa000b82388002e0ba2000b82378002e08da000b825b8002e0016000d8125800360dba000d834b800360d9e000d804b8003606b6000d81ac800360222000d807780036108a000d800680046011e0011827580046019605ca8006c037c05fd000b825b8002e07b2000b821a8002e0ace000b81e28002e0b36000b82c98002e090a000b82418002e0456000b83e38002e0e0a000b83918002e0b06000b80448002e0182000b80fc80d62000700090001c1e3c000703db0001c0f740007022b0001c14bc000707b70001c154c000700050001c0fb40007022f0001c01b40007000d0001c1134000705d10001c000c0017000b0008c00440037049f000dc095c003705e7000dc14e40037057d000dc16040037058d000dc165c00370559000dc168c0037055b000dc169c0037055d000dc00640037024b000dc1b6c003706dd000dc1b6400370869000dc0c440037008b000dc02440037001b000ec018c003b065d000ec1afc003b02f7000ec0b8c003b011700144006e04ae001b82098006e010a001b81158006e0076001b80938006e041e001b829a8006e0bde001b811d8126a003303db000cc0f740033044d000cc1fcc003303c9000cc16ac003303c7000cc1694003303c5000cc166c00330593000cc16140033057f000cc17a40033049f000cc179c0033057d000cc16040033058d000cc165c00330559000cc168c0033055b000cc169c0033055d000cc095c00330539000cc08ac0033052f000cc05ac003307b7000cc154c00330023000cc0c4400330019000dc086c0037065d000dc1afc003702f7000dc0b8c003704c1000dc047400370117000dc04bc00370029000dc1ba40a2500198379800660122001980458006608f6001981178006600da00198115800660826001982248006608ee0019820780066047e001981f680066089a001982e880066089e001981f78006607be0019803180066016200198074800660032001b801d8006e003e001b818c8006e104a001b80478006e0036001d800e8177a003f01a7000fc007c0301003b8074800ee0162003b8042800ee0422003b808f800ee061a003b8064800ee0d6a010c800fc0214003f023d000fc072c003f030d000fc007c007706b500864006608f60019823b8006605ee00198260800660df60019808e8006603020019811e800660026001980e780066044200198376800660e2a04be8009c13040027022f0009c0924002706990009c0514002701430009c085c002704610009c17e400270245010340046045600118297800460f6e001182a98004600160011804280046089e001182268004600da001181178004600220013836b8004e0db60013836e8004e10d20013800c8004e011600138009800ee0cba003b835f800ee006e003b829c800ee0c8e003b8433800ee024e003b8092800ee0096003b8107800ee0a6a003b808b800ee047a003b8064800ee0836003b839f80b9a006f044f001bc0954006f0251001bc1304006f07b9001bc04bc02850019836e800660db6001981258006607b6001982f2800660b76001982c0800660b1a001982cb800660ab2001982d1800660ab6001982d380066045600198297800660f6e001982a980066010a0019811f8006607da001982e88006600da001981ee800660ade00198130800660ada00198075800660a72001983238006610ce00198093800660b560019819280066041e0019829a80066078e0019805f800660d160019820c800660b4a001983bb8006601aa001981e280066011a001981fa8006607e600198089800660b36001984018006606a60019808480066108a00198370800660c1e07688009c0044002706dd0009c1b6c002706d70009c092c0027022b0009c14bc002707b70009c154c0027000b0009c02140027044f0009c11340027006d0009c0fbc002703ed0009c0f7c0027008b0009c0244002700630009c02a4002700ad0009c02c4002700e90009c006400270013001bc14e4006f0647001bc219c006f0127001bc0124006f020f001bc1754006f05ef001bc02fc006f00bd001bc161c006f032d001bc16f4006f069f001bc179c006f05b7001bc176c006f00c7001bc148c011d0019836e800660db600198115800660a5e001983db800660aa60019804280066089e001982268006600da0019800c800de0a7200378323800de10ce00378093800de041e0037829a800de0bde0037820c800de017e0037842f80be2003306dd000cc1b5c0033044f000cc08bc00330255000cc1304003307b9000cc212400330145000cc097c00330217000cc17e4003300f3000cc03dc00330267000cc1a7c04d1) (ReplayFast.packedGroup 4 0x8c0f7c002304dd0008c154c002302d30008c0b44002304730008c0f64002304350008c159c002303c50008c166c002305930008c1614002305bd0008c179c002305db0008c143c002305e50008c16ec002300870008c0f6c002307990008c0f1c002305ab0008c001c002303490008c002c002306690008c003c0023009b0008c11b40023046f0008c0d54002304710008c1744002303c90008c0f2c0023001f0008c006c0023019d0008c01b40023022b0008c0074002300110019c1bc4006708a30019c0d5c0067018d02644007e018a001f80618172a003b04dd000ec154c003b02d3000ec0b44003b0473000ec0f64003b0435000ec159c003b03c5000ec166c003b0593000ec1614003b05bd000ec179c003b05db000ec1794003b05bb000ec0f6c003b0799000ec0f1c003b05ab000ec001c003b0349000ec0f7c003b0087000ec143c003b000b000ec003c003b009b000ec19a4003b023f000ec0674003b006d000ec08ac003b001b000ec0044003b08a3000ec072c003b04c9000ec0ccc003b018f000ec18f4003b02ed000ec0fac003b0001000ec036401a9001b810c8006e06aa001b81688006e07ba001b81ef8006e0452001b834e8006e0d46001b83528006e0686001b81998006e067a001b80198006e095a001b802f800e2002302490008c0864002303490008c112c002302030008c0814002304590008c078c002302450008c06c40023))
def a19 : List (Nat × Nat) := [(1,0x1c80cf04e015809a022), (3,0xdde5d12aa03941ae0d406782700c205b0268080038011), (5,0xbf45d12aa03941c20cf04e01c00a002000e004401c004), (6,0x10007283841ae0cf04e01f803c01c), (7,0xaa810007283841ae0cf04e01c40b604d0100078038011), (8,0x4001fe0e506b835019e0a004e01700b604d0110080038011), (9,0xb084001fe0d7050027c11c05e02e016c09401e), (12,0x8003901ae0d4067828c13807102d8134038010), (13,0x1fe0e505f82700dc05e02d8134060022010007c03800e), (15,0x1d08e2e0ea07301c40de04f), (27,0x35c19e0be051028013809000f0070030010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2d30007c11cc001f06470007c01b4001f00110007c0bfc001f06fb000740046034e0011826e800460aa60011803180046016200118054800460122001180458004608e6001181ec80046086a001182b380046078a001182cd800460b26001182c2800460b7a001182f3800460fca001181698004605a2001182ed8004600da001181ef800460432001182918004600f600118009800460022001b80e58006e0666001b835a8016a002706a30009c006c002706b50199400460a460011810c80046049200118048800460406001181028004603c60011812280046067a00118457800460d8e00118018800460c42001181e8812ea001f0013017f4002e096e000b839381f1a000f044b0003c0b4c000f04850003c120c000f04730003c11bc000f022b0003c001c0017021b0005c19bc0017066b0005c19b4001703490005c0bfc001702ed0005c0674001704af0005c21240017018f0005c04bc001705130005c1b5c001706e70005c1a64001701b10005c1354001704cb03ef4001e07be0007826e8001e0aa6000781698001e05a2000782398001e07b20007821a8001e0ace000781e28001e0b36000782c98001e0b0a000782de8001e0bce000782ed8001e0a1e000780438001e00da000781ed8001e0bca000783cc8001e078e000782d58001e0792000781e58001e0b76000781aa8001e08e2000782e88001e08de000782368001e000e000b81a48002e0016000f800f8003e001e0011834d800460da2001181ad8004606b20011804c80046011a0011805e80272001f046d0007c11bc001f03550007c11c4001f05d10007c0f6c001f05e50007c1e64001f03c70007c16ac001f03c90007c0f2c001f04dd0007c154c001f03df0007c11cc001f05bb0007c0f64001f04350007c159c001f03c50007c166c001f05930007c0b4c001f02d10007c1614001f05bd0007c179c001f05db0007c021c001f050f0007c001c001f03490007c002c001f001f0007c19a4001f023f0007c084c001f006d0007c003c0023009b0008c0074002300110019c0d6c006706f50019c036c0067074f0019c034c006703eb0019c02dc006708530019c172c0067007d0019c0ffc00f5001d82368007608de001d81aa8007608e2001d82e880076003e001d833480076047e001d8043800760cca001d8356800760962001d81768007606ae001d8000800760de2001d806c8007601aa001d83d480076016e05ca8008c0f7c002304dd0008c154c002302d30008c0b44002304730008c0f64002304350008c159c002303c50008c166c002305930008c1614002305bd0008c179c002305db0008c143c002305e50008c16ec002300870008c0f6c002307990008c0f1c002305ab0008c001c002303490008c002c002306690008c003c0023009b0008c11b40023046f0008c0d54002304710008c1744002303c90008c0f2c0023001f0008c006c002302490008c067400230011000ec08c4003b01af000ec06c4003b08a3000ec11640405) (ReplayFast.packedGroup 0 0x7c018c001f00910007c022c001f))
def a20 : List (Nat × Nat) := [(3,0x1ca0d706a033c13805b0268088038011), (5,0x100072833c122070), (7,0x8003fc1ca0d7067827012207103701840b604f026808804001c), (9,0x1fe0e505f82700e206e02f016c09a022010007c03800e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1126 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1126 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1126 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1126 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1126 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1126 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1126 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1126 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1126 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1126 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1126 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1126 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1126 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1126 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1126 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1126 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1126 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1126 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1126 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1126 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1126 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1126 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1126 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1126 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1126 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1126 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1126 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1126 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1126 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1126 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1126 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1126 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1126 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1126 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1126 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1126 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1126 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1126 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1126 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1126 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1126 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1126 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1126 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1126 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1126 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1126 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1126 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1126 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1126 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1126 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1126 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1126 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1126 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1126 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1126 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1126 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1126 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1126 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1126 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1126 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1126 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1126 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1126 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1126 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1126 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1126 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1126 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1126 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1126 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1126 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1126 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1126 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1126 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1126 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 57, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1126 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4793) : outRef i%2≠0 → outRef i/2<1126 ∧ newAt (outRef i/2)=i := by
  by_cases he0_37 : i<2368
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4793 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4793 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4793 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4793 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4793 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4793 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4793 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4793 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4793 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4793 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4793 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4793 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4793 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4793 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4793 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4793 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4793 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 38, newAt (1088+i.val)<4793 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1126) : newAt i<4793 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
