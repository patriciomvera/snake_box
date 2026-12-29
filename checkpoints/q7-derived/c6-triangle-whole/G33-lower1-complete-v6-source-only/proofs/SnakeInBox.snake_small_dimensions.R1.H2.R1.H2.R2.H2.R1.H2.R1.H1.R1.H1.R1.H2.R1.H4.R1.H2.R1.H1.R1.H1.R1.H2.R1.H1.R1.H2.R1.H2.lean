import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x25a4392236113b44250bb1ea4255095112644210f6088c2240898855214c852214510743690b906c41b31ee47b31ec8552189c6f60e3455118950f443650b811d4250093826d09a10d842dc628087821f088457315c056e15b50b606b01ad06b848b121448406941a60590165059826c else 0x2c442762d40b5142bcb17458d14e1c147192624a4e1c58ac21c5c98729307182620a4d2b046fa25bc6f728e86f825acaae1be496d18b08de18a462a2ab062b237113e44310fa15808481590563155c840155083e28e055620fd10b11e84781eec7ba44f110a0e5083c0e408da0e4483a) else (if page < 3 then 0x445910343910c8260498025d097125dcbd125c8bd425e8bd52f40bd323948e333a514621248462110cd1472111344010e3431470c1c4070e42cc6991c087031c04c4618c8630311111243fc565140055d156cc2744450e211ed0b242c43300e6c39a2f0827c09e027709e427509e8bc4 else (if page < 4 then 0x8a422b08b022d38bce2c38acdff37f0dfb37e81ea06d81b906e8de2377cdde36c8db12b7cae02b8cae12b90ae22b94ae72ba11f047a91dc47391c6461517a45a115a452911944190e7432cacd2b2caca2b24d5235c4ab32ad4c49312ccee28f0a3e2900c2d2904c2f335d1e8451d130 else 0x37b0f251eb47ae3c84dd03c5cf161e6879b3c34e6a3998e673b98e683ac0ed71ba46ea1bc06ed389461b1870621187c61e38c856a15a05693b28e133848ec3383c5461530de4378cea03720e983a5cdc41184e8c0e003810e083850e10de038c0e2d376cdd90970e0a3930dbd3814e31))) else (if page < 7 then (if page < 6 then 0x2bd8af83bb0f5d3ba0f7b3ba8f5b3e34eeb3d70f7a3b74f523b68edb3d3cf8b3b70f502a94aaa2aa0aa72a98f433de4eb628bca3628cca3028c4f23275898e263ce6e39ace6c3d68e6d3cb0f49256c9672570962257895d23488d0213884b2130e1d3870f41386cf3d3864f3a3860f39 else 0x30d0ebe3ae8fc9404cbed39e0e7539d0e7739d8fed3fd4fec391cbbc2f68bd92f90bde3994bdd3990fb92f84be02f6ce623ed0be32f88e632d9ce243888e213880e1f2c88b212ca0b202c9cb263754fb82c7cb252c90b233ebcaef2bd0aeb2bdcaec2bc4af92bb4af22bd4afa2bb8af3) else (if page < 8 then 0x40b105c3e14d69359cd663e050183e0901a413cd28349cd2633fccfe33eccfd3d84f5e3fdcf5f3d94ff93d98ff63d90ff833c8f593d60f573398f333cd50493334c9d3280c9f3278c623178c613180c5f3bbcff03bc8eed3fc8ef33bb8ff43fbcef13fc4c533b90ee03f94ee24094c41 else (if page < 9 then 0x3facbc03eb4b003e88ada3654d9235ccd6b354cd2c340ccfa3394ca831a0c5b30fcbf42b5cac62adca552908996263097b239885d1f0471b1c1063315fc55e126039d09f8fa33e90fa53ea0faa3e98fa93eacfac363cd8e3634d8c362cd8a35fcd7e35b8d6c35b4f923e5102a3e4cf95 else 0x2280920224090020c082020008f01c007901bc07801b407601ac068019c07501940560170054016c0530144050013c04e053c148050013b04bc158048811103d00e503300b502a4072015c03800dc03f00d403400f803300f003100c002f00b802d00b002b00e8028009c02600e51f4)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x4a8153053414504f81350484120047c128047811d049c151053014404f41340494110045410a044c0f203c00fa03e00e4038c0e903840e703680dd031c0c603140c4030c0d103080cf02e40b302e00b202dc0ae02b00aa0280132049015a04480f703980ce02d808e023408c024c08b else 0x2b0124c4b8924b4b852e0292d2dd4b712db4b612d74b592d34b492d14b392cd4b3122748992c9489479d48752c648712c548812c41c512c3484d2c248552c115ad2c048352bf483d2be120920b48292bd48312bc11912bb4ae91ff48012b908b91fb06ec154053814604b412c04ac136) else (if page < 13 then 0x4d113431bd12164d0133f18912104cf133b153d20748183a3480d3350e251fa05c4d944cc4d704cc0d504cb92a14cacd004c9d3264c893214c7531c4a292894c5cc634c493114c3530c4c1d30649d12732fb9268499d2fb2d0d2604bd4aff4bc12ef49692eb4964acf49552544b992e5 else (if page < 14 then 0x32a528e4e1128d4e0d38232992814e012804dfd37e310927b49e937b4de8c2549dd37849d93772fd937549bd3744dccbbf49b526c2da1264498cb2d4d8d362494135f4d78aab491d35b4d68a3749113574d589db48dd3534d4896848d134f4d388d748b534b4d2883848892211c75219 else 0x34dccec1ef47c02c78b1d2c70cf0336871c15f857b15f4c4715f0b57125c4942c6449530a0c4d30c43a23128c2e30a416f04a4119041810502780480068018055809d011c019005cd914e60d834e5cd6a4aa4d2d4a953924e44d2b4a6538e4e34ce74a512934e28cce4a453874a41386))) else (if page < 18 then (if page < 16 then 0x3a5100d402900839f0e873a1102b3a0d0194054e824031009401ce44390cfe63908fe13f7cfd43f48b4137d4df43f28df23ec4fb036b8afd367d00b3f9cfe23f2cfc63f00f043c0cf023a04e7f39f8e7d3878e163850e093818e0037f4dd3372cdc936e4db736d0e173834dc336e8995 else (if page < 17 then 0x4aa929a4ae12b44abcd9640450233c14d8838a0ec047dd3674d98f7141990653d14f483d1cfdb4168f4641610563c98f293efcfbe3c9cfbd41290483c5103f40f503b3c04f0b3c2905b3c2504e412cf0840f903c40e8ed63f64ed540a0fd83b50fd74090ead3aa8fbc4058fbb3aacfba else 0x108d98056c10401dc16303e408403cc161046c0db052c0c0042c1521bb807a25540ca3bc011a041c961254c0610498963256814301ec1141c3c10c018871109f4da1058903906a10430580d2a3e3c70a0cf4e7b2b1ce793830bd24114bc923351f5237cd722374ca4411d2b74ad92b2)) else (if page < 19 then 0x3284109046009a03fc0cb01f0088048c0643674d9e04b81313be01573270f69366806001cc10301d00ba010090305741020320480018c1eb3e700f6032413701040fc09ecc991230091011804415340d3317404504701303664159016805f03ac0bc03400e817545b525601172580be5 else (if page < 20 then 0xa8afc3db8024254804b012407d01f80bd0df86e725580df389801d368009c026405e0250097017409502f8096367015e0e1809801c4ef63bd4021008895f3fecdf80df40d418680d6057cd97040003b02a0081007003d04040fd035c0d5027c0ad026cef900c80250080023006c0fe else 0x4e64f0000a401e000401f)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x37dcdf84d50f004d513543c8d354354011a4d513544d50f453d5cf58245420e4d51354388004e4d500774d5135408d002001ecf1201d0d401a693544d50d4f03713544d506ad0078c4c22780754d513544d50b8e01253544d501173d81354000400000e007801e411801d8ead01e801b else 0x4d513544d513544d513544d513544d513544d5135403c53544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513541ae13544d513544d513544d513544d513544d500390130d514d50e4d) else (if page < 3 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354 else (if page < 4 then 0x4d50f284d513544d513544d513544d513544d513542ab935439313544d513544d513544d513544d5135438bd3544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354 else 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354))) else (if page < 7 then (if page < 6 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354 else 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513542abd3544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354) else (if page < 8 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354 else (if page < 9 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354 else 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354 else 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354) else (if page < 13 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354 else (if page < 14 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354 else 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354))) else (if page < 18 then (if page < 16 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354 else (if page < 17 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354 else 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354)) else (if page < 19 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354 else (if page < 20 then 0x4d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d513544d51354 else 0x4d513544d513544d51354)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x38810406202f820310178046080c405e02d9784b65e11f9784465c0ae03700f806002f015009a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5a12996847e5a11d9602b007803001680a804800c9602b00d803001680a804800c9602b00d803c01800b404800cd603b01780af580ec05a02bd602f01680afb01780b40572908fca423329088ca015003801800a404c0240044a015006801c00c00520240046701b80bc04f9c05e029013ee02f014809f08104042019c204101080770810404201f8202100f80460808403e0198202100f80763e11d8f84663e1118f02780bc03e010007c0340168f02780bc03e010007c03400e8f02780bc03e010007c02c00ebe03f00f803fe01b00b803e3a1198e84470817404201d8e027007802000e806802800c8e02700b802000e806802800c8e02700b803c010007402800cb603b00f806ed80ec03a01bb601f00e806fb00f807403719088c60130038010006402c014004460130058010006402c01400446013005801c00800320140045701b807c02f5c03e01900bee01f00c805e20090018008002200e006002220090028008002200e00600221c08e017007802000f005001a1c08e027007802000f005001a1c08e02700b802000f005001a780bc03e00f,0xeb60e880e5a0e2c0e160e000dea0d860d220cbe0ca80c920c7c0c180bb40b500b220af40ac60a990a830a6d0a5709f3098f09610933090608d808aa087c084e082007f207dc07c607b0074c06e806840656062a061405fe05d0056c050804a404760448041a03ed03d70373030f02ab027d024f022201be015a00f60092002e0000) else (0xcf028813c08f4409e047007e7814409e04bd605b027812e8e10fcf063813c08f4109ad0425f40040010407c03c01c00c004182081020808704102041018e08204082039c102080e40438208102080f70408203d010e0810407a031c102080f40738204101f80870408203f018e0810407e039c102080fc07bfc08203f00fff02080fc05f0407e02f00fff02080fc06f0407e03700fc101f80dc05ffc08203f01dc101f80ec03f0407e03b017fd02080f403bf408203d016c101e80b403b0407a03500efd02080f40770407a03b00ec101e80ec05b3b096cec23f3b08ece817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007603200d4e817407a01f00f007602a00d7902080e4033e4082039014c101c80a403304072035014f902080e406f0407203700cc101c80dc0533708fcd816c07601f00e006e03200b4d816c07601f00dc06402600b7701b80cc04fc80dc0660279a84b66a11fe20410188047881040620298203101480478810406202d820310168046080c405a029,0xc300c010bd30ba40b760b600b310b1b0b050aa10a720a430a1409e509b609870958092908fa08cb089c086d083f081107e307b507870759072b06fd06cf06a106730645061705e905bb058d05770561054b04e70483041f03bb038d035f0331030302d502a70279026301ff019b016d0140012a011400e600b8008a005c002e0000)) else (if page < 3 then (0x5c423f7108edc423371088dc01e008003881b80d80500185c01e008003881b80d00500187f037813c05fbc0ce04f017ff037819c05ffc0de067027ef035813c05ffc0de06b027ff03881bc05ffc0e206f027f1037819c09fc40de06b027fd03881b405bc40da06b016fd03881b40d76b096da81d407a03701b00d604a0157903881a4053c40d2067014f903881a40cf630acd8423f6108ed8423361088d801c006102f01700b00500105801c008003081780b80500105801c008003081780b005001057c21f5e06f01f80c005f02b013803dfc0be05b00fff030817c03f840be05b00fff030817c0b7f40c205d00ee102e816c03bf40c205d02dd6c23f5b08ed681b407a02f01700b604a00d5601b007802c81580a804800c790308164033840b205700cf903081640af5708fd5c2335606b01d80bc05802b811802d53087d4421f5006801800a204e0260120021c40a204f008e1028813c023c40c2051027e781bc09e00fcf027811c01fbc09e047007e7813c09600f9e04b023803f3c0a204f007e781bc0a204f,0xc3f0c290c130bfd0be70b830b1f0af10ac30a950a670a390a0b09dd09af09810953092508f708c908b3084f082107f307c507af07990783076d075706f3068f062b061505b105830555052704f904cb049d046f0459044303df037b034d031f02f102db02c50261024b023501d101a301750147011800e900bb008c005e002f0000) else (if page < 4 then (0x56027012008d0450210019980ac04802341140840066602b013808d0450210019980ac04e024011a0840066682b412208dcd04e824411b5a09d04882373413a08d045e6824411a08bad04882341173a091046822f2815409a047023011600aa804c02401120860420023201500980448218108008c80540260120089042002324152091044e48264122089a904c824411352091044821e64122089043c081c40c20418103c8184083020790388106040fa061020c081f40e20418103f81840830207f0388106040fe079020c081fc0fa041bf85c6fe16bbf8586fe15bbf855efe141bf84eefe135bf84befe12dbf847efe11dbf8466fe111bf03f810007f03d01d80dc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebf03f80fe07a03b01b80bc03e8103f81ec0ef0207f03e81eff81ec0b603bfe07b03580eff81ec0d605bfe07d03d816ff81f40f606bee06702b80dff81dc0ae037fe07703380dff81dc0ce057fe07903b80dff81e40ee057fe07903b819ee216bb884b6e2129,0xc170bc10b6b0b150abf0a900a610a320a0309d409a50976092008ca0874081e07ef07c0079107620733070406d506a606770648061905ea05bb058c05760560054a0534051e050804f204dc04c604b0049a0484046e045803f40390032c02c80299026a023c020e01e001b201840156012800fa00cc009e00700042002c00160000) else (0x2a414e0a5044fb839c16e0a7e605702a014e0a2043009b9816c0a8053828810c026e705b82bc14f6e0af053821f9c15e0a9053db82bc1520a7e405602a014a0a20420093901680a80528288108024b505682a414bc20c1050824704142099048e0828413a091e1060828413f820a104f82470414209f04ce0828413e09dbe050027c134096047007b7814009f04d025811c01ede05f028013e09a047007b7817c0a004f825811c01edc05e028013a09a04a0232f014009d04d025011801cdc05002741340940460073701780a004e826812801cdc05e028013a09a0460073701780a004e825011801c9d04d825411bb40ba04f027013609200d6d02e813809b0490228035b40ba04f026c12408a00d6d82ec13e09bdb04f826c1177609f04d822f6c13e09d04dcf827413608bb8050026412c0940440063601700a004c8258128018b904c82541133209704a82275c16e09f04beb827c12e087d704f826412f6e09f04c825e7c132097043ea027013009504902100296a09d04c8256c01400910470230110010d0050024411c08c0440043401600910470230110010d0058028012208e0460043401600a00488238110010d10508244113a20b1048823744142091046d8824411a0899104782341135c09e048023c1140860076782bc11e08bcf057824411f9e091047821f3c12208f045e8833412208d,0xfb60f870f580f020eac0e7d0e4e0e1f0df00d9a0d440d150ce60cb70c880c590c2a0bfb0bcc0b760b200aca0a740a1e09c80972091c08c60870084107eb0795073f071006e106b20683065405fe05a80579054a051b04ec04bd048e045f040903da0384032e02d80282022c01fd01ce019f0170014100eb00bc008d005e002f0000)))) else (if page < 7 then (if page < 6 then (0xc105f82e4083820bf05e8107fc1820bf04fff830417e0afc105f82bc13ffe0c105f82df0417e0b704fe082fc16e0afff06082fc177820bf05d827f0417e0bb057e082fc1760b7fd06082f413bfa0c105e82b70417a0ad04ee082f416a09dc105e82d415bfa0c105e82ef0417a0bb04ee082f41760adbe05e02ec1640aa04d00ebe817c0bc05d82c815403afa05f02f01760b204d00ebe817c0bc05d82a813403afa05e02ec1640aa04d00ebec1760b3055fc83041720b7c105c82dc1337c0b805b82c814c09601b7b02f81700b7059029806dec0be05c02dc16409601b7b02e016e0b2053025806dec0be05b82c814c09601b7b82dc1660a7f405e02e016a0b204a00d3c81740b40598288124032f205d02d81660a204900cbc41820b1048e082c4152091c105882b4123e20c105882bf041620af048e082c415e0a9c105882bc15b7c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177702f815e0aa053023805dd80bc05802b415408c0167602f01600ad0520230059d40ba05702b01560a20157502b81580ab0510228055d40ba05602ac14408a0157582ec15608beb05782ac117d60bb05782aeec15e0ab045f582ec15a0abbb05682ac117d60af05682aebc15a0ab045dd82bc15a0ab,0xf680f390f0a0edb0eac0e7d0e4e0e1f0df00dc10d920d630d340d050cd60ca70c780c490c1a0beb0bbc0b660b100aba0a640a0e09df09b00981092b08d5087f082907d307a4074e06f806a206730644061505e605b705880559050304ad0457040103ab035502ff02a9025301fd01a701780149011a00eb00bc008d005e002f0000) else (0xe006c83581a80c804c0163e41c20d904cf08364192099f90708364193f20e106c835fc01c00d10670330190050f10708344123e20d10668247841a20cd048f8834419e091e1068833c123e20e1068833ffc1de0df067f0837c1a20cfee06f034019e0ca063023bb81bc0d0067832811c04eef067823c09fbe0cf047813fbc1be0cf027f7833c18e04fef067831c11fbe0cf063813f7c19e0c7047f7837c19e0c7ef067832c09fbe0cf065813f3c1960c7027e7832c18e08fdf067832c18fde0d1067813f7c1a20cf027e8833c18e08fec06e034019a0ca0460133ac1b60cb045ed833c19608beb066832c117b60cd065822f3c19a0cb045f3831c10e047d7063821c08fce0d7063811f3c18e087023f3833c18e047d7067831c08fae0cf063821f9c1ae0cf063e4831c10e047e7064831c08fae0c9063811f3c1920c7023f3833c1920c7808304142041808304162041c105882840830106082e4083820b90508107041720b1020c041820bd020e082f4142041c105e82c4083820bd05c8106020c105f81070417e0a1020e082fc162041,0xc880c320c030bd40ba50b760b200af10ac20a930a640a350a0609d709a8095208fc08cd089e086f0840081107e207b307840755072606f706c80699066a063b060c05b605870558052904fa04cb049c046d043e040f03e003b103820353032402f502c6029702680238020801d901a9017a014b011b00ec00bd008e005e002f0000)) else (if page < 8 then (0x1fe0fd07d836ffc1fa0fb075c001f20f607a03a01b00b88003e41ec0f407403600f10007c83d81e80d805c01e2000f907b03a01b00b803c7f83dc1ce0b7ff07b839c1affe0f907b82dffc1f20f706bff83e41ee0e78003c41dc0ec07402c00e10007883b81d80d005801c2000f107703a01a00b00387f03c01de0ea07303380ddfc0f007783a81cc0ae0377803bc1d40e606702b80ddfc0f0077839819c0ae0377f83bc19e0afef073833c15ffe0ef073833fbc1d60cf057ff83bc1d60afff07783ac19ffe0f107782bfc41de0e7067f883bc1d60aff107783ac19fe00ed07503901980ac0367e83c41da0adfd07683ac15be20ed07582b7e81dc0ec075832815406af10748324153e20e907382a7e41e20e9073fb03b81d00e706302980cdc20de06e03601a00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500183f81c00df06d035819c05ee006f83681ac0ce04f017bf81c00df06d035813c05efe070037c1ac0ce04f017bf81be0da06b033813c05eff06f833c13ffe0df06b833ffc1be0db04fef836c19e09fff06f836c19ffe0e106f827f841be0cf04fff83841be0cfe106f835c19fc20df06d827f841be0db067fe03801ba0da06a03300b9fa0e106e8277841ba0cd04efe83841ba0cde106e836c13bfa0e106e836fe81bc0dc06d832813405a,0xf990f6a0f3b0ee40e8d0e360ddf0db00d810d520d230cf40c9d0c460bef0b990b430aed0a970a680a390a0a09db09ac097d094e091f08f008c1086b083c080d07de07880759072a06fb06a5064f05f805a1054a04f4049e044803f2039c036d033e030f02e002b102820253022401f501c601970141011200e300b4008500560000) else (if page < 9 then (0x39e0cee7813b8e0c6e3811b820c0e0810202081ff03ffd81efe40f3ee077f1038f781bfb40dbd2069e1030ef817f740bbb2059d1028df80fef407b7603bb901cdb80decc06762031af017d680b6ac0574e027a1010cf807e7403b3601b9900ccb805e440231e00f8083c41c20c18083e41c20c18083f41c20c18083f41e20c18083f41f20c18083fc1c20c18083fc1e20c18083fc1f20c18083fc1fa0c18003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f4001fa0fa076037017807c8003f41e80ec06e02f00f9fc0fc07d83c81b40ba03d7e03ec1e40ea06d02e80f5fc0fb07903a81b40ba03d7f83ec1b60bbff07d83ac177fe0fb075836ff41f60eb05dff83f41f60bb,0x98e09780962094c09360920090a08f408df08ca08b508a0088b08760861084c08370822080d07f807e307ce07b907a4078f077a07650750073b0726071106fc06e706d206bd06a80693067e06690654062405f405c4059405640534050404d404a4044d03f6039f034802f1029b024401ed0197014100eb00bc008d005e002f0000) else (0xf004f01c003c005e504f007800bc009e030007800baa09e00f0016e813c03a00f0016d813c03600f0016b813c02e00f00168c13c01e002ff02700fc01c002f982700380059c039807000bca09c00e00178013806000e00175413801c002dd027007401c002d7027005c01c002d6027005801c002d182700380059e04e0078038005fe04c01f8030005f304c006000b3007300c001794130018002f002600c0018002dd0260074018002db026006c018002d7026005c018002d60260058018002ff024c0fc005fc04981f000bf009303c00164c0e6005f004981c000bca093002f0024c0c0005ce049813800b7409301d0016d8126036002d7024c05c005ac04980b000b5009301400167012601c002cc024c030005fe04801f8020005fc04801f0020005f3048004000b200730080017c0120070008001794120010002f002400c0010002ea8240020005ce0480138020005ba04800e8020005b604800d8020005b404800d0020005ae04800b8020005ac04800b0020005a804800a0020005a3048004000b3c09000f004000b3809000e004000b3009000c004000b2609000800178c1c0,0xd200ce40cb50c790c4a0c0e0bd20b960b670b2b0afc0acd0a9e0a620a3309f709bb097f0950091408d808a9087a084b080f07d30797075b071f06f006c1069206700641061f05f005c1059205630534050504d604a70478043c040003d103a20366033702fb02cc02900254021801dc01a00164012800f900bd0081004500160000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x1e00730380017f81ca07e002fe03940f8005f807281e000bca073002f803940e0005fe07001f80c0005fc07001f00c0005f807001e00c0005f3070018000bc00730300017c01c00700300017941c0060002ff03540fc005fc06a81f000bf00d503c0017540e6005f006a81c000bc00d50300017f819c07e02700179419c04e002f003380c004e002ea833809c005fe05d01f8074005ba03980e800bca0ba01d00175417403a002ff02d80fc036002db01cc06c005e505b00d800bc00b603000d800baa0b601b0016d00e6034002ea82d0068005fe05701f805c005fc05701f005c005f805701e005c005ae03980b800be00ae03800b800bca0ae01700178015c06001700175415c02e002f982b0058005ac03980b000bca0ac01600178015806001600175415802c002d702b005c02c002f982a0050005d505400a000b5c0a801700a000be00a3038001780146060002ea828c00b9c0a30270016e814603a002db028c06c005ae05180b800b580a30160017f813c07e00f0017f013c07c00f0017e013c07800f0017cc13c01e002cf01cc03c005,0xc9d0c6e0c3f0c100be10bbf0b900b540b180adc0aad0a7e0a420a1309e409b5098609640935090608ca089b085f083007f407c507960767072b06fc06cd069106620633060405c8058c0550052104e504b6047a044b041c03ed03be03820353031702e802b9027d024e021f01fd01ce019f01700141011200d6009a005e002f0000) else (0x8f017803ce80716239e8071bcf0e24473cf0e2f9c1c4c700b801c718379e286efc40dd7781b2eec363dd06c3b20d47621a7ec034dd4067ba70cef4c19ce78327112e74325112e74327ce0646225890148024c98622221c98627920c3c443920c4722110e4430f880140020c485ff880bec437880bf70e10de1c2fb86813401abf85d77e0b9c42f7e0ba6fa10bdf42e785812c016ba85aa215ba05a6215ba05ab730856e6169c2809400a5a82c1b4857f600aac41b5f0836be155c1808c006554209820110008fe07981f800bf80f303e0017e01e6078002ff03c00fc070002fe03c00f8070002fc03c00f0070002f983c00e0005,0x7a0077c07580741071d070606ef06cb06b4069d0686066f06580641062a061305fc05e505ce05b70593056f05580534051004ec04d504b1049a0483046c04480431040d03f603df03c803a4038d03690352033b0324030002dc02b802a1028a0273024f0238022101fd01e601cf01ab019401700141011200e300a7006b002f0000)) else (if page < 13 then (0x2dd169edc16961e04f007ad3164443b698b27690b230e0270039648afa219b2457fb2057d860130018afc569109d7c2b3884e12049004ab4154c423598aa70802400214f840f03021800d4004001013f89d73d03e80f53a89af3b03d80ed35898730895a26f9844af9b81dc06e95c49b95849993448793048590c4739084718e445d12fc7022d897e3811765e06f017a2e11262d111e2410d62310ce1a108619107e10102c4a30788122519401a00508143f5125c081f9892e040fd64a065012bf41ef891ff21efc8c0c60237bc3cbf70793e50ed447fe50edfc81d988fe3e05f00fbb61d088f7b41cf88f7b41d0f6439f,0x786076e07560732070d06f506dd06b90694067c06640640061b05f605d205ad0595057105590535051104f904d504bd04990481045c04440420040803f003d803c003a80390036b0346032e030a02f202da02c202aa0292027a02550230020c01e701c201aa01860162014b0127011000f900d500be009a00760052002e00170000) else (if page < 14 then (0x2640720193821bbc4c3c10de3c08dda261e046efe006ed9801c0060de06db12def036eeee36c896f771b6f761b665a06d016b6e1b1c4afb68d8a257db46c7db06c59581ac056d8c6b112aec6359ec43578957621ac65406a0153591a7f581a6c49fac0d3bab8d3727033809da78d1224dd38687126c980cc02668833989274319c4493240320091970c93968c8f920c6623bc90635c8c6338e817403ac6861f11be34310e3230fc6c0b601b62030588d71018370f182e3405a00d30617dc45f830bf3828bef1702b805d7e0bc622dbf05e5bec5e38b015802cbc85cf114de42e8de22e7c500a80145d02dd888ee716e44471102880456e8b4a21f,0x7d207ae07890771074c0734071c06f806d306bb0696067e06660642061d05f805e005c805a4057f05670542052a050604ee04c904b1049904750450042b040703e203bd0399038103690344032c031402f002cb02b3029b02770252023a022201fe01d901c101a90185016001480130010c00e700cf00b70093006e004900250000) else (0x1ec0e7ec0de06bce047013f7033809fb819c08fbc0ce047d2067023f581af9c0cf6203901a80cc0640117b02d806ed812c0377c0b601bf605f02ddd02d806ee816c097dc0ae017ae04700bdf02b811ec815c02fdc0b2057db02deb815ea407202d01580a8012e605be6057b6057a301980ac04e024011c00d9400b5400b3400b2400b28016a005d002c80161400b180166005b002f002cfc0fe03f7923bfcf80fc03e77e3b5cf00f803c76a3aa89ce7207901cbab1d044e3d58e87d50e833803c00e1d08e5a26be8472fe8072d9a81d406ae5c719133f2c38b899f961c6666073019b8c1c0c4cbc60e0bc58e02265e2c703,0x789077507540733071206f106d006af069a0685063b061a05f905d805b70596057505540533051204f104d004bb04a6045c04480434042003c903b503a1038d03790366035403430332031d030a02f802e702d702b3029b0277025f023b021601f201cd01b5019d01790154013c0124010000db00b6009e007a0055003d00180000)))) else (if page < 18 then (if page < 16 then (0xd504afa8357741abb20d5f206d03581a8092f3049ed824fcc1b7ae093f306bed835f54127e60d5db06aeb8357b419a08ddd0668237b41ba0cdd10668237b41a20cddd06883377419a0cbd1066832fa81b40cc0658228095d20c9044ec8324113d20d9064e4831c113b20c9063e8832418fcc0d6067032018e086e606b032018e0860237203501980c80427283579419baa0cde5064ea832734193560a3a7051d2828ecc1273609397049ca824f2c15608bcb04d822eac13608bab047822e6c11e08bab046822e6c11a08bc7053821f1c12e087a704b821f1c112087a7044821e5c112087a3045c9822e4c10f16087e6033,0x7880773075e0749073406f806e306ce06b906a4068f067a06650650063b0626060405e205c0059e057c055a0538051604cd04ab0489046704450423040103b8036f0333031e030902f402df02ca02b502a0028b02760261024c02370222020001de01bc019a017801560134011200f000ce00ac008a00680053003e002900140000) else (if page < 17 then (0x757139f2f135cff140ceb13dcd713bd102481140860426d8338895438e0d6fe07e03ec1e40ea06d7602f01600ad051f1c1fc0f207303901ae0a303f7602c015a0aa0520233e817c0bb05902a8135ce0e367232ee7032df982cfec1e7ee0f3eb06582afec1d60abef07582afbc1d60cbfb07783afb41d60abfb07683afbc1da0ebe7063829fdc1ce0a7f7073831fbc1ce0c7e9073829fa41ce0c7f7074839fbc1d20e7e5052fa8397b41cbd20e5f207503981c80a2f3051f5828fcc1d7ce0a3f3073f5839f94147e60e5eb072f38397ec1b609bfb06d832f7c1b609bfb06f836f7c1b60cbdd06d826f741b60cbdf06e836fdc1ae097d7063825fdc1ae0c7f706f835f7c1ae0c7d906b825f641ae0c7,0x873085b0843082b081307fb07bf0780073706fb0697064e060505ef05d705bf05aa05950580055e053c051a04f804d604b404920470044e042c040a03e803c603a403820360034b03360321030c02d002bb02a60291027c02670252023d0228021301fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x8003b81c00da06b03401900bc058028013409204302000c205e0180080038011002d1027c13a09b0430213681ac0a3002f9035818e09204501980b6047002ed035813801c002e9c3398017681ac0ba01d0016780ac04e00f0017681ac09f04d8218074005af853f002f903681ac09202d015800b780b804981f00f0034002c001e60dc05e01f000bb40ae049013805c005e006d018009c005fe06d03580fc005e1067830417c09f04b023803dc008003081780b605001e008003a005e706782f81600af047021c05d7c0b0051823805c005df06b827f901a80cc05a02b0017901a80cc0560270017b81ce0c105f02bc15208e0177703ac1820be05782a4144092047021005dc80b405600f0070036005e006d03580c0005e706382f81600af04700baf81600af051823805d000728360170078002f002000c205e02e014007802000e8017681ac0ce0270016c008003081780b00500107503800c004e002f202d015807401e00d8016c008003081780b805001070009e00faa4084d34671002f0507244012004f018008002200c0046b3072e9c0728017c01ca0708003fc1fa0e506082ee7e13c05801ca0e006b81840bc05c02801040419e0be05802bc1540a0048823810e04f0087283841be0cf0495f81fc08003f81e80ec04f01f7903841be0d404f824b941600af0568244117c7033813f8c83c81d40e6e3815c09f7e01ca0bc058022c059ca0e05c01e008003e81c40dc05002080b79683c81d407f03e81eed40ea03d01c40dc06b02500ec05bc107083781b00d00588183a01c5c1d40e6f2627fefe27ded6279,0x1250114310fa10cb105b101f0ffa0fbe0f820f2c0f070eb10e5b0e110dc80d8c0d500ced0c700c0d0bc40ba20b5a0b120aaf0a2509d00994093e08f508ab082e07f2079b075f070a06b3069006780653063b05d705bf059a0578052e0495040b03cf036b032202d902b602840261021501ff018e014200d1007a0048003000180000))) else (if page < 19 then (0x4001c20de06a82800c1cb02b013800bcb06d013800bb40c105f82800be04e02080b803e005bf03f81c0073037017808200595c1d40db06382f816008e01700163809c03d816c04001d002f1c13c04f00f00177c1b40cf04f818000bbc0da05f028013e09904700780380058003901c20d706a033c1400990424001c80e106f03701a80cf0500213c01b40d604901c000bde0cf05782880e00058003841bc0d80680283bc1cc0e406f036c19a0ca051026811c086002c001c20de06d834019a0a00304001e20ec0740340161b60cf065832010c0848e01840b602000e806800bb40d606a83041760a004d007000bcb8db26af13283981b40d602d011c00bb40d606a82f014009a00e00166804101d80dc06a02d002ed02380bc04e017008003e0160088017fc1e60ee06082f81760af051023810c08403f010405dfe0f207303681ac0d405f02ec15e005db26af07903981b40d606a016808e005e606f03681ac0d5068833c1900c105f028012008e04300b800bac09e04c025c10c016fa06d03581820be059016c03e01b002e502ec15e09d047023011600aff07983b81bc0beff07903981b40d606a02f817809a01d0017981b40d606a833c17c0b0047021805c005e0626707903681ac0d40390016fc11007f03781b40d605f02380bc05602700f805c02000d004400b7e07f01fc0f406e02f01580a204e02080f800b7c09e00f8003901c20de06e035019e0a00420183f810007f03701840bc05702800f8040017da06b027803c0058003cc1dc0d006682c00820310088016200ee06f03681ac0d4067828811c04e0208080022005d505c028013209600c5b912b82b805c0059c01dc0eb06f83681ac0d0066830415e09e038017a57073035819e0c705f02bc14408e043010406202e00880175783681ac05a02b0017bc1cc0da06b033c15e0a20380017ac19e0cb064028810c084f207503981b40d60510017681ac09800c00163804101d808003a01a002db912b895416c036002ed03581820bf01b00b800bb40d605700b800bb40d605b00d800b9a0c105882741340940208073c81cc0da06b033c1820be057828813a092047022c08202e00e75833c17c0b0057823811602e95c19c04e002e082dc15e0aa054823805d33071c1ae04f,0x19cb19811951192118a4184017ce1777173a16f11674160315921549150014b6141f13bb1371132812d1126111e1117e112710aa0ff90f7c0efc0e310de80d6b0d080ccc0c420bb80b520a7909e109c0094208b8087c07fe074c070306c4061e055e051204a2044c03f603ba0363031702c10285024901e6011b00b8008700310000) else (if page < 20 then (0x1b20d7054026412007103081780a004101800800200059843df068833c0dc05e027812808de50e843820b1cf05802800bc00f002f702f81600af051024811c08d044821005dc108c03941600af04c008002c005bc04101f00ec04001f00e805800bb704460fe06d827813006e03081780a0041017808003c005db822307f036c13c09803701840bc05002080f804001e002f0030417e06001d00b800bc80d406782c01440a004e824812208e0468210021bc0db05f028814009f047022410801ef2072033c17c0b0057828811c08d04580ba6804101d80dc06a005dc06d82f014009f04e8233901c20db067828012005e00f003c00bc80e106a034419e084ac040010407c03c01c00c005a02a01000179412208d044810404201f002ce020008203e01e00e006002000e806800bc106d03581580a804e024c0c202a013008003e0058003901c20da06b035019e0be0580280138091047023411207f027810405c02000f8016d815004101c806400bfc0e005602a013809802f010407c03b01b809804001f002e082fc14603a0170017f81d80e006e030417e0ac04e024812208a04481b80bc05002080ec05c02000f8017901a80d10678244109cc0e506d035800b9e0cd058028013a0910470043f81c00da06b03541780ba05002440dc05e028010407c02000f8017681ac0d505e028012208b00e0016000e106a83401410007083781ae0cf0648283820eb06782f8160090017003c00b7809c00f002c5c0ee05f02c014c08e0176f0363899438e0f2067f583341780b00568230117d60db06783201600a0048823810c08400875836c19a0be05e02b014008c04581980ac04e02080f806002f002c380db06682f014008c04580738e0db06782c412208e037019c07c02f002cae0ea073036c00bd60db064024411a0860425480ce05a023801655109871c1e40cf048004000bb40d60540248050005da06b033c17c0a004f823810c04101f80bc03c005e606d035819e0c8060828013e086017007801e005da06b0240020005d5e68707303681ac0d5039016808e005bf03f81b40d603b01b80c205e02080f800b7006d03581a20cf04902440dc068030810405e0058b02e010007583681ac0cf06082c012409103701a00820310178017d81b40d605f02e016402f014809c00bf40da06b02f81780b201780b4056005ee07583681ac0d5065024411a08b03b01b80bc05b02080f805e01f002c001c20de06a8282000f3077037c1b40d606082f814209e02f004000bb40d606a033c1900b0050024810c00f002f303681ac0d5067830417c086017003c00bbc0da06782bc12604e0078016200f002df81fc0da06b03401900a004901d80dc05f02d813807c005,0x1ed51e241db11d801d371cad1c3c1bcd1b0c1a4b19f5195118d4184a180017aa172d16e4165a15f7156d14c813ae136512a7125e1152110910cd106a0f920f220ee50e8e0e1d0def0d970d4b0cf50c6b0b930b2e0aa30a650a0f09d2096d0924088007dc07a00720069505f005160499041c033702fa025501cb014100de00bf0000) else (0x2610e7444210007803b81c80d806b833c17c0bc05c02c415e0ac0540288140099049024011c08904202000bc04101f00c005c02d014808003e018008003c018008002f903bc1c80cf057828a000d706782f815e09002080fc03e010002fba10007803901b00d7068033c1920be05c02bc12c09004482000bc03e01800a401e005984221072034419e0b104802240bc01f00780162107203601ae0cf050026412008802f00b801e005,0x542032f02e6025b014000a60000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1286 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5017 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x40000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000010001401001808000510291050205421100000000400000024001620181019120
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5018 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5018 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5018 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5018 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5018 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5018 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5018 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5018 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5018 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5018 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5018 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5018 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5018 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5018 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5018 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5018 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<5018 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<5018 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<5018 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<5018 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 6, refAt (1280+i.val)<5018 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1286) : refAt i<5018 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_10 : i<640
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
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
      · by_cases he7_8 : i<512
        · have h := seedPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
  · by_cases he10_15 : i<960
    · by_cases he10_12 : i<768
      · by_cases he10_11 : i<704
        · have h := seedPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
      · by_cases he12_13 : i<832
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
    · by_cases he15_18 : i<1152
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
      · by_cases he18_19 : i<1216
        · have h := seedPg18 ⟨i-1152,by omega⟩
          rw [show 1152+(i-1152)=i by omega] at h
          exact h
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<5018, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1286) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5018, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1286
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52f00bdc0e4c02f7088900bdc25ac02f7045b00bdc0ddc02f704cb00bdc14dc02f700a300bdc074c02f7015500bdc004c02f7017b00ba40286116200a183a2802860a5a00a18369802860d3200a1839a802860a1a00a18341802860e6e00a1845a802860cc200a1839980286096600a18332802860cce00a18336802860cea00a1833e802860d0a00a18345802860d2600a1834f802860d4a00a18356802860d6a00a1835d8028610ca00a1847a802860d9a00a1836d802860dc200a18375802860dfa00a1829980286014201e780af8079e0de601e783278079e03ae01e783298079e0cb201e7843d8195a03c7073b00f1c1ce403c7059500f1c165c03c7059100f1c164c03c7020f02c74057e0c96015f83238057e0c86015f831f8057e0926015f831e8057e0c82015f83228057e0c9a015f83248057e06b2015f81ad8057e069e015f830a8057e0c6a015f830d8057e0c32015f831d8057e0c42015f83198057e0c4e015f8317818aa014305210050c14cc0143052d0050c1cfc0143073b0050c1cdc0143038f0050c25a4014303830050c0e14014305390050c1384014301cf0050c030c0143015f0050c223c014301830031400be1376002f8000800be0b86002f845b800be08ea002f823b800be13f2002f818b800be0216002f8083800be021a002f8081800be1306002f839f800be0e7a002f839d800be0e72002f839b800be0916002f8252800be0922002f8157800be0552002f8155800be0942002f8137800be0ba2002f8504800be0c92002f80f1800be133a002f8050800be0c46002f80fc800be03ae002f832c800be10f6002f832b800be0ca6002f8327800be0c9a002f8322800be0c82002f831e800be0926002f8309800be03fa002f82f7800be0bd2002f82f1800be0bba002f82eb800be0b96002f82dc800be0b76002f82d6800be0b5e002f82d0800be0b46002f82cd800be0b3e002f82ca800be0b2e002f82c8800be0b26002f82c7800be03fe002f82db800be005e01e782d58079e0f1601e781178079a03ff073b00ffc1cdc03ff079700ffc091c03fd0493831b8124e0c66049383178124e0c56049383138124e0696049383128124e0c52049383168124e0c620493831c8124e0c6a0493840a8124e06aa0493830d8124e0c2a049383108186203fb05f700fec11d403fb047700fec0c3c03fb030900fec0c0403fb09fb00fec17f403fb05f300fec036403fb00df00fec182403fb05ff00fec183c0c0901f984c1807e6093601f9823a807e608ee01f9818b807e6086601f9839b807e6093a01f981c7807e6111201f984af807e612d201f983df807e6102201f983e380d8a0143073f0050c1cdc014309bb0050c22dc014304770050c0004014309830050c1244014302ab0050c122c014302a90050c09bc014305d10050c1234014302af0050c12840143049b0050c10fc014304750050c0c3c014303170050c042c014301070050c04340143073d0050c1cec014307390050c277c014309ff0050c1274014306130050c075c014309fb0050c1964014305fb0050c21ec014305f10050c195c014305eb0050c194c014305e50050c193c014305df0050c280c014305d90050c163c014305cf0050c1644014305bd0050c1654014305b10050c166c014305a50050c1684014305a70050c1674014305ad0050c16cc0143059f0050c1664014305b90050c16fc014305930050c172c014307db0050c175c014301fd0050c07e4014305dd0050c1e0c014307970050c178c014305b70050c17a40143002f0050c17bc014305ab0050c17f4014309450050c17cc014302210050c0284092501e384c18078e091601e382528078e137601e380008078e092201e385048078e0b8601e382e38078e0e7e01e3839b8078e116e01e3823b8078e13f201e381558078e055201e381378078e0ba201e382e98078e0bb601e382f08078e0bce01e382f68078e091a01e381578078e094201e3823a8078e061e01e381848078e060201e3818b8078e089601e3839c8078e140e01e383048078e0bea01e382428078e014601e382f98078e0bf201e383008078e0c1601e383088078e0c2e01e383098078e13f601e383078078e0bfa01e383028078e0bde01e382ff8078e0bd201e380728078e0bc601e3832c8078e0bba01e3843d8078e0bae01e3832b8078e0b9601e383298078e0b7201e383278078e0b5a01e382d08078e0b3601e382ca8078e0b2201e382c78078e03c6061d80f3818761406061d83e6818760f160a04830bc26ec0c2f010d030bc19240c2f08b7030bc11d40c2f0477030bc27e40c2f0317030bc042c0c2f0107030bc040c0c2f0983030bc27fc0c2f0623030bc26fc0c2f01d7030bc19640c2f087b030bc195c0c2f0653030bc193c0c2f064d030bc19140c2f0641030bc18f40c2f0637030bc18cc0c2f062f030bc18ac0c2f0627030bc0d2c0c2f0625030bc18a40c2f062d030bc18c40c2f0639030bc18d40c2f0805030bc0d340c2f0615030bc186c0c2f0621030c40d2e0c2e034b830e80d2e0c3e034b830c80d2e0c36034b81a581852137f098304dfc126c137f047504dfc11dc137f031704dfc10cc137f073704dfc1274137f039304dfc2224137f096904dfc26fc140308010500c1efc140307d501b1427fe093609ff839b827fe13be09ff84fe827fe093a09ff8327827fe03ae09ff8329827fe0cb209ff843d8195a0beb098302fac26ec0beb08b702fac11d40beb047702fac27e40beb031702fac0c040beb000102fac12440beb0a0702fac122c0beb04a502fac28240beb05c302fac171c0beb073f02fac1cdc0beb02ab02fac0aa40beb026f02fac17440beb05d302fac176c0beb05e102fac179c0beb05ed02fac17d413ff048d04ffc123c13ff02af04ffc128413ff048304ffc126c13ff030f04ffc0c2413ff044b04ffc040c13ff043304ffc1cec13ff073904ffc10e413ff096b04ffc127413ff01d704ffc196413ff087b04ffc195c13ff065304ffc193c13ff09ff0500c282c1401) (ReplayFast.packedGroup 3 0x1fd0050c184c014300a100bdc243c02f7017b00ffc075c03ff065900ffc21ec03ff065700ffc194c03ff064f00ffc079c03ff063500ffc201403ff034d00ffc0d6c03ff061500ffc186c03ff064900ffc186403ff064d00ffc188403ff064500ffc189c03ff064100ffc18ac03ff063d00ffc18bc03ff063703194079e0c9601e783238079e0c8601e7831f8079e069601e783128079e0c5201e783168079e0c6201e7831c8079e0c7601e7831e8079e0c6601e783208079e0c5e01e783228079e0c5601e783268079e0c4e01e783248079e06b201e781a78079e0c2a01e7830d8079e0c42061880bdc14cc02f7052d00bdc11d402f7047700bdc0c5c02f7044b00bdc1cf402f7073900bdc1cdc02f7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x44b0017c042c005f01070017c0434005f01030017c1cfc005f07370017c0004005f002f0050c0ab4014302b50050c0ac4014302b30050c14b40143050d0050c14cc0143026f0050c146c014309cb0050c1744014306230050c078c0143059b0050c1684014305ad0050c16e4014305cb0050c175c014305dd0050c178c014305e90050c17bc0143) (ReplayFast.packedGroup 0 0x17c170c005f09bb0017c22dc005f04750017c11dc005f09f90017c0c5c005f))))
def a0 : List (Nat × Nat) := [(23,0x72033c14005e010007c01e005), (175,0x9843df128836c19e06e02f013c094046), (241,0x15f02c4122005), (243,0x4c21ef897c4a20cf037013c094046), (252,0xe083b81c80db068033c1620a0048018001e005), (254,0x1e50e2c3820b1), (421,0x8103df067813c094046)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d82e1800b6005e002d801680286056a00a1815880286056600a180f1802860b3600a182d0802860b5a00a182dc802860b9600a180508073e0c4601cf81148073e0ba201cf82eb8073e0bba01cf82f18073e0bd201cf82f78073e03fa01cf83098073e045601cf80ff8073e039e022d8116808be11ae022f8402808be069a022f81ad808be09fe022f830a808be0c36022f8324808be03ae022f830c808be0c42022f832c808be0c4e022f843d808be0c56022f832b808be0c5e022f8329808be0c66022f8327808be0c6e022f8326808be0c7a022f832281902045b07ed0116c18d4045b01e70116c193c045b06530116c195c045b087b0116c1964045b01cd0116c075c045b01d50116c1464045b05870116c160c045b03ed0116c106c045b04170116c214c045b03d704194073e039e022d846b808b6072604fa80e7c1fb4039f047500e7c11dc039f030f00e7c0c04039f031700e7c18d4039f01e700e7c193c039f065300e7c195c039f087b00e7c1964039f022d00e7c13ec039f051700e7c15a4039f025500e7c072c039f01cf0117c074c045f08030117c2034045f05730117c15c4045f056f0117c0fd4045f041b0117c105c045f03fd0117c20f41065022d823a808b608ee022d8180808b61112022d8401808b606ee022d846f808b60a0a022d80e9813fa045709bb0115c22dc045709f90115c170c0457002d0115c078c0457059b0115c1684045705ad0115c16e4045705cb0115c1cfc045704770115c0ac4045702b30115c08a4045705d10115c175c045705dd0115c178c045705e90115c17bc045701fd0115c184c045701030115c0434045701070115c042c045700a10115c188c045702b50115c00bc045704750115c0c24045703010115c0c5c045709830115c10cc0457073b0115c1cdc0457015f0115c193c045706530115c195c0457087b0115c19640457022b0116c0734045b01d70116c0744045b05190116c161c045b04ff0116c1614045b03a30116c095c045b09e90116c0ffc045b02390116c204c045b023d0116c0874045b04130116c1f8403f5022b8115808b6073a022d81c7813ea045707f10115c08ac045b04fb0116c15a4045b02570116c072c045b081d0116c15cc045b04190116c0f5c045b03d10116c145c1065022b83f2808ae0e6e022b84b4808ae1026022b81c1808ae04ae022b8283808ae039e04fe8114c1cfc045307370114c1eb404dd01ff823a807fe08ee01ff8180807fe062e01ff839f807fe0e6e01ff8496807fe11f601ff8137807fe0ba201ff82eb807fe0bba01ff82f1807fe0bd201ff82f7807fe03fa01ff8309807fe02f601ff80ff808a606aa022981a6808a60746022981ad808a60c2a0229830d808a611c202298324808a60c32022980e6808a60c420229832c808a60c4e0229843d808a60c560229832b808a60c5e02298329808a60c6602298327808a60c6e02298326808a60c7a022983228190203ff092d00ffc18d403ff025500ffc079c03ff07a700ffc193c03ff096700ffc194c03ff01d700ffc195c03ff087b032c405ee125a017b8465805ee12de017b84c6805ee11be017b831a805ee0f4e017b80f3805ee12ce017b83fb805ee0c9e017b842e805ee10be017b8329805ee0cae017b843d805ee0cb2017b80e5805ee083608e08050c11dc014302b30050c0ac4014302b50050c11d4014303170050c1cfc014307370050c0dac014309cb0050c156c014305150050c15740143026f0050c075c014305d10050c1964014305d70050c21ec014305dd0050c195c014305e30050c194c014305e90050c193c014305ef0050c27f40143061300fe400b6005e002d8458800b60df6002d84dd800b6116e002d823a800b608ee002d84fc800b60602002d818b800b61306002d8219800b60e6e002d845a800b60e8a002d839e800b60e72002d839a800b60e66002d8245800b60cbe002d824d800b60906002d8244800b60d06002d8331800b60da6002d8332800b60cd2002d8337800b60cee002d833f800b60d0e002d8346800b60d2a002d834e800b60d4a002d8356800b60d6a002d835d800b610ca002d847a800b60d9a002d836d800b60dc2002d8378800b602f6002d8050800b60fd6002d846b800b60dce002d812a800b604ae002d821b800b60456002d8116800b61006002d8114800b60876002d847e800b6092a002d84b1800b6090a002d8243800b6013a002d824e800b612b2002d80168005a014308b10050c1bec014306ef0050c1d14014309830050c126c014306d30050c1cd40143048b0050c1a0c014307330050c120c014306650050c1cdc014308b50050c197c014306630050c19a40143066f0050c19dc0143067f0050c1a1c0143068d0050c1a540143069d0050c1a94014306ad0050c1ad4014306bb0050c2194014308f50050c1b34014306db0050c1b940143002f0050c1224014309bb0050c22dc014304750050c11dc014309f90050c0c04014304330050c2674014309e10050c0e740143049d0050c0954014300a1012b405ee1162017b837d805ee0e8a017b84c1805ee0936017b8369805ee0e6a017b8245805ee0d06017b8399805ee0906017b8332805ee0e6e017b845a805ee0cbe017b8331805ee0cd2017b8337805ee0cee017b833f805ee0d0e017b8346805ee0d2a017b834e805ee0d4a017b8356805ee0d6a017b835d805ee10ca017b847a805ee0d9a017b836d805ee0dc2017b8378805ee0dde017b8372805ee0912017b845b805ee08ea017b8219805ee0e7a017b839c805ee0686017b84ef805ee04aa017b812b805ee093a017b821b805ee0876017b8050805ee0fd6017b8115805ee045a017b8114805ee0dce017b847e805ee092a017b8242805ee090e017b804e805ee12b2017b80168005a0143043b0050c10dc014304830050c122c0143073d0050c1ce4014307370050c2674014306dd0050c08e40143023f0050c08f4014304870050c125c014308750050c2454014302250050c00b4014304850050c048c0029) (ReplayFast.packedGroup 3 0x4750017c11dc005f03010017c00bc014304330050c1274014309e10050c0e5c014308df0050c267401430803044440106116e0041823a8010608ee0041818080106005e004184c180106094a0041824d8010609160041818b801060e6e0041800080106008a0041802080286092200a1824e80286090a00a185048028612d600a180fc82672005f09830017c126c005f048b0017c22dc005f04750017c10cc005f07370017c0d0c005f09df0017c1274005f00450017c011c005f00490017c1224005f04870017c1214005f02550017c095c005f0225047e400b61376002d845b800b608ea002d823b800b613f2002d8180800b6062e002d8085800b6020e002d8086800b60206002d8219800b60e7e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d0017c26ec005f08b70017c11d4005f04770017c27e4005f03010017c260c005f04330017c0104005f04890017c00bc009300470024c0124014304870050c1214014300a100e7c08e4039f039d012b40286130600a1824480286086600a184ce8028611ae096c8017c260c005f09bb0017c27e4005f002d0017c0104005f04890017c22dc005f) (ReplayFast.packedGroup 0 0x5f))))
def a1 : List (Nat × Nat) := [(22,0x39019e0a002f008001e005), (23,0x39019e0a0048017801e005), (189,0x1ef89442000f006d035819e0c105f028011c06e030017809e04a023010403c005), (276,0xe405602a014a005)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd836680376043e00dd83368037611ea00dd83c7803760cea00dd8432803760f8600dd833e803760d7600dd841380376105600dd842580376108a00dd8492803760d6a00dd84ba803760d0600dd843a80376054600dd83568037608ae00dd817e8037605d600dd834280376088a00dd83cf80376050600dd8352803760d1600dd81c0803760d3a00dd8349803760d2e00dd8237803760d2a00dd834d803760d2200dd8346803760d4600dd8343803760d5600dd833f803760d6e00dd833c803760d6200dd84d780376016e00dd800d80376122a00dd8058802a20143002d0050c11fc014308670050c11ec014307c50050c26ec014300010050c260c0143002f0050c10cc014307370050c243c014308fb0050c028401bb08c9006ec1f0c01bb078f006ec1e5401bb021f006ec0a7c01bb02a7006ec080401bb0857006ec1efc01bb07e7041940286137600a1800080286121e00a1845b8028608ea00a1802080286008a00a1823080286005a00a1823f8028610ce00a1823d802860f8a00a184c180286005e00a1823c80286021200a1807e80286113200a1844a8028608ee00a18219802860e6e00a1822b8028605fa00a1817c8028605d600a184708028611e600a184e280286039a00a183df802860fae00a183ed80286043e00a183c7802860f8600a1841480286109600a18422802860fee00a18151802860f4a00a183d480286098200a182228028604a600a1847b80286003600a1805c80286122a00a1846e80286016200a1846a80286033600a88020c00b40083047f0020c219c0083047b0020c1f14008309bb0020c00040083043f0020c260c0083002f0020c2264008308950020c22dc008304770020c10cc008307370020c0124008306dd0020c0104014300a1006ec1d5401bb07e5006ec1efc01bb036f006ec14bc01bb056b006ec0e9c01bb08d5006ec0be401bb077104ba4028608fe00a184338028608f600a183e28028608f200a1839b80286121e00a1846580286074a00a181b78028605f200a183df80286119200a183f3802860fd200a183e18028611d600a183c1823e20093047b0024c1f14009307470024c1bfc009307370024c22d4009306610024c1d14009307350024c1ccc009307e30024c1fb4009307ef0024c2404009306d30024c1efc009306650024c0dbc009306670024c1bcc009305170024c15ac0093066d0024c1a0c009307210024c19d40093087f0024c19f40093071d0024c1a14009307150024c1a2c0093070f0024c1a4c009307070024c1a6c009306f90024c1a8c009306e90024c1aac009306df0024c1acc009306d70024c1ae4009306cb0024c22cc10c5004180168010608fe004184338010608f6004183e2801061306004184dd80106005e0041823c80106020a004180848010611320041844a80106116e0041823b8010608ea00418219801060e6e0041836e801060082004983aa801260fca004983f9801260f7e004981b7801260fb6004981b8801260a5e0049828b801260ad6004982b480126043e0049846a801260f1e004983b8801260f860049843a8012612ea0049842580126108a0049822b8012605f2004984f6801260546004982b9801260506004980e58012603360049829280126034e004980e18222a0083047f0020c219c0083047b0020c1f14008304790020c11dc008304750020c1cdc0083090f0020c232c0083036f0020c1efc008307e70020c1fa40083097f0020c23ac008308f90020c0c14008307830020c23240f85002f844a800be0e6e002f845a800be0e8e002f83a2800be0e6a002f8399800be0916002f832f800be0936002f824f800be0946002f8252800be0906002f8341800be0cc6002f8369800be1162002f837f800be0e42002f8332800be0cd2002f837d800be10fe002f8337800be0dde002f838e800be0cee002f838a800be0cfe002f8343800be0d1a002f834a800be0d3a002f8352800be0d5a002f835a800be0d76002f8432800be11ea002f8366800be0db6002f8370800be0dca002f8375800be0dba002f837b800be1202002f838781c1a005b09bb0016c22dc005b04770016c11d4005b09830016c10cc005b073f0016c040c005b010d0016c041c005b010b0016c27e4005b03010016c0c24005b030f0016c00b4005f083b0017c127c005f05d10017c0ab4005f01e30017c14c4005f059b0017c0004005f05a10017c16b4005f05b90017c1714005f05d30017c176c005f05e10017c179c005f05ed0017c00bc008306130020c07f4008305ef0020c17a4008305e30020c1774008305d70020c172c008305c30020c0374008300e30020c039c008306090020c17fc008305f30020c183c0083060502fc400be09fa002f823b800be056a002f82ba800be103e002f823a800be062e002f8017801060c46004180208012603ae0049832c8012610f60049832b801260ca6004983278012602be004980f38012613920049846b818d2008304fd0020c12f4008304750020c11dc008303010020c0c5c008305670020c2284008308df0020c2224008303b30020c095c008308030020c204c02f5002f81b5800be13fa002f82b3800be0c9e002f80eb800be0ca6002f832c800be10f606568016c26ec005b08b70016c11d4005b04770016c27e4005b030f0016c0c24005b03010016c0c5c005b010b0016c041c005b010d0016c040c005b073f0016c00b4005f00ed0017c0374005f00e30017c039c005f06590017c1824005f05ff0017c17cc005f087b0017c195c005f06530017c193c005f002f0020c0ac4008302b30020c078c008302290020c166c008305d10020c1684008305ad0020c16e4008305c50020c174c008305db0020c1784008305e70020c17b4008305f90020c18140083060f0020c184c008309fd0020c188c008301e70020c18d4008303550020c0d340083035b0020c18540083061b0020c1924008306190020c1934008306210020c1914008306270020c19040083062b0020c18f40083062f0020c18dc0c65) (ReplayFast.packedGroup 3 0x370093c22fc024f000d00934027e0e4e009f84408027e0e56009f83928027e110a009f83968027e034e009f80dd8027e0382009f845f8027e024a009f82668027e099e009f82648027e013e017b805b805ee010a00ee8073c1c6401cf057f0073c1c7c01cf087f039040376137600dd845b8037608ea00dd802080376008a00dd80168037608fe00dd84338037608f600dd83e280376000200dd8458803760df600dd837780376130600dd801780376112a00dd823b80376086600dd839b80376116a00dd8330803760e8a00dd839a803760e6600dd836e803760dca00dd8050803760eaa00dd83f2803760fe600dd8369803760f7e00dd8332803760db600dd83eb803760fb600dd83e9803760cce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d5001bc1db4006f087f001bc1c8c006f014f001bc1c74006f0727001bc1c54006f072b001bc1c3c006f0885001bc1c1c006f072d001bc1bdc006f06eb001bc1b84006f06db001bc1b34006f08f5001bc2194006f06bb001bc1ad4006f06b7001bc1abc006f06b1001bc1aa4006f019d001bc027c006f01a7001bc11b4006f01b1001bc0704006f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6cb001bc1b5c006f06df001bc1ba4006f06f5001bc1c0c006f070d001bc1c4c006f071b001bc0114006f043f001bc1d1c006f0745001bc1d04006f0735001bc1c84006f) (ReplayFast.packedGroup 0 0x1bc1aac006f06b3001bc1ae4006f0863001bc22cc006f))))))
def a2 : List (Nat × Nat) := [(22,0xcf050017801e005), (23,0x1c7048013c020005), (27,0xc3e26713289541fc0f206c02e816c0ac04c02000e407103701a80cc06102f01580a004101f007c034005), (32,0xe406882c014006002f007c01e005), (36,0xe383901ae0d1048818009e005), (80,0x1c80da06b03441600a002f007c01e005), (110,0x1c80de06b03441600a002f007c01e005), (115,0x74107903c00e0005)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x541000fc23ac003f08f9000fc0674003f0783000fc270c003f07c3000fc02e4003f001f001fc211c007f0841001fc0fec007f0561001fc0724007f01a7001fc06dc007f01b9001fc2794007f00ab001fc14f4007f044d015d400de0e8e0037837f800de1306003784dd800de005a0037823f800de10ce00378017800de08f200378084800de01fa0037844a800de08f60037845b800de08ee0037823a800de0866003783a2800de0e6e00378397800de00020037801b800fe0432003f810b800fe0f1e003f83e4800fe0cb6003f832e800fe11da003f8336800fe0cea003f833e800fe0082003f83f1800fe0fda003f83f7800fe1202003f8402800fe1002003f8369800fe0f7e003f80a7800fe0fbe003f80fb800fe0fc2003f80f7800fe03ea003f843a800fe09ba003f846c800fe139e003f801f8027e060a009f817c8027e12c609cc8020c1cbc0083065b0020c1974008308ed0020c19b4008306750020c19f40083047f0020c219c0083047b0020c1cdc008306dd0020c1f0c008309250020c209c0083082b0020c212c008308450020c2324008302a30020c0bac008304450020c1e64008308750020c0a4c008307e90020c07dc0f7d003784dd800de00020037821f800de130600378016800de08fe00378433800de005e0037844a800de08f60037845b800de08ee00378219800de0e6e0037845a800de0cc200378399800de0f8a00378020800de08c20037801b8027e0dba009f80508027e01ba009f83f28027e0fe6009f81d38027e0f7e009f83328027e0fb6009f83338027e043e009f83368027e0f1e009f833a8027e0f86009f833e8027e104e009f84928027e05f20974801bc26ec006f08b7001bc11d4006f0041001bc0114006f002d001bc11fc006f0867001bc11ec006f07c5001bc0004006f0747001bc1bfc006f0983001bc00bc006f0479001bc0424006f00fd001bc2264006f0895001bc11dc006f0433001bc1cdc006f08b5001bc1984006f0745001bc1cd4006f0733001bc1cc4006f07e3001bc1fac006f07ed001bc1fbc006f0901001bc202c006f0809001bc0cbc006f0331001bc2004006f06d3001bc1efc006f0665001bc1f5c006f07db001bc0dc4006f07d9001bc1f4c006f0667001bc087c006f066d001bc19d4006f067d001bc053c006f0127001bc2364006f0683001bc21d4006f0833001bc1a14006f0771001bc0a3c006f068b001bc07a4006f02a7001bc0a84006f0693001bc10ec006f03d3001bc1a6c006f06a3001bc1aac006f06b3001bc1ae4006f0863001bc22cc006f06cb001bc1b5c006f06df001bc1ba4006f06f5001bc1c0c006f070d001bc1c4c006f00e7001bc075c006f017b001bc070c006f0941001bc00dc013f00c7004fc03540aa100378398800de0e6e0037843a800de0e8e0037837f800de008a0037845a800de0cc200378399800de0cca00378333800de0cda0037839a800de0d0600378419800de0ee200378147800de03d20037821d800de0cea0037833e800de0d0a00378345800de0d260037834d800de0d4600378355800de0d660037835c800de10c600378459800de0d960037836b800de0dbe00378374800de0dea00378381800de0e1a00378389800de01ce003780eb800de0386003784a0800de08860037804f800de060e00378170800de039e003780f1800de04f2003780ee800da03c7044f01614073e089a02b880e1c11840387073d00e1c1cec038701c300e7c14a4039f04eb00e7c25dc039f00bf00e7c06bc004d01c3833a8070e0cfa01c383428070e0d1601c382308070e0e4201c3846a8070e10fe01c3838e8070e0e2a01c383878070e0e0e01c3837b8070e0dd601c383708070e0db601c383668070e11ea01c384328070e0d7601c3835a8070e0d5a01c383528070e0d3a01c3834a8070e0d2e01c383468070e0d2201c383438070e0cfe01c3833c8070e0ce601c3805f82372013f0731004fc1cdc013f0875004fc20cc013f028f004fc07a4013f043b004fc10fc013f0739004fc027c0387024500e1c113c0387027100e1c10f40387024900e1c07940387023100e1c0884038702c300e1c11340571017b839f805ee0e6e017b8435805ee136a017b813f805ee05be026c80a7c1cd4029f069900a7c1434029f053500a7c1a0c029f072100a7c1a14029f087f00a7c1a2c029f071d00a7c1a4c029f071500a7c1a7c029f070f00a7c1a94029f070700a7c1ab4029f06f700a7c1ad4029f06eb00a7c1aec029f06e100a7c2194029f06db00a7c1b3411e90127817e8049e08ae0127817c8049e05d6012781788049e013e012783d78049e0f62012784178049e07c602a2804fc1cdc013f08b5004fc1984013f0733004fc1994013f0667004fc19b4013f0675004fc19f4013f043f004fc1d1c013f06ff004fc1cd4013f0731004fc1a0c013f0875004fc20cc013f0685004fc1dc4013f028f004fc26d4013f068b004fc07a4013f0693004fc10ec013f0245004fc1a6c013f043d004fc0924013f06a3004fc1aac013f06b3004fc1ae4013f0863004fc22cc013f06cb004fc1b5c013f06df004fc1ba4013f06f5004fc1c0c013f070d004fc1c4c013f00e7004fc075c013f06a3004fc1184013f0037004fc0884013f009f0093c14a4024f09770093c153c024f05470093c14fc024f01b704a84027e0d46009f83558027e0d66009f835c8027e10c6009f84598027e0d96009f836b8027e0dbe009f83748027e0dea009f83818027e0e1a009f83898027e0e36009f83908027e11aa009f843f8027e0e46009f838e8027e0e4e009f838a8027e0e56009f83878027e110a009f83838027e0e5a009f837b8027e0dd6009f83708027e0db6009f83668027e11ea009f84328027e0d76009f835a8027e0d6e009f83568027e0d5e009f83588027e0d4e009f83548027e033a009f83508027e034e009f80db82792006f0045001bc1184006f0037004fc1354013f0529004fc25dc013f054f004fc151c013f009d004fc0214013f00b7004fc06ec01dd) (ReplayFast.packedGroup 4 0x3f836e800fe0dca003f83a3800fe0dfe003f84c1800fe005e003f823c800fe0212003f844c800fe08f6003f8219800fe0e8a003f839b800fe0e6a003f8398800fe0e5e003f83e2800fe003e003f8369800fe0f7e003f836d800fe06de003f83eb800fe0fb6003f81b8800fe0fb2003f83e9800fe0d9a003f810f800fe11ea003f83c7800fe10ca003f832d800fe0f86003f835d800fe0cba003f8413800fe1052003f8415800fe0d6a003f8476800fe0d06003f8356800fe0cda003f8352800fe0cea003f834e800fe0cfa003f834a800fe124a003f8342800fe1226003f8346800fe0d1e003f8345800fe0d0e003f8349800fe0cfe003f834d800fe0cee003f833c800fe0d46003f8353800fe0ce2003f8355800fe0d66003f835b800fe0d72003f8358800fe10c6003f8459800fe0d96003f836b800fe0dc6003f8375800fe0dee003f837e800fe0e0e003f8379800fe0e16003f8389800fe01ce003f803f800fe03ae003f801f802860fe600a184f18028610ea00a1833980286047a00a1805c80286008e00a180f480286088a00a1814b80286088e00a1814c80286013e00a183448028603ba00a18135802860cd600a1835080286013a00a184f28028601e600ee804fc026c013f004b004fc03bc013f00f10039400fe0fee003f81d6800fe0f4e003f83d480962003f047f000fc219c003f047b000fc11e4003f07e5000fc1f9c003f07e9000fc1fe4003f07fd000fc1ffc003f0565000fc152c003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3f84b8800fe116e003f823b800fe05da003f8179800fe05f6003f817b800fe08ea003f8182800fe05fe003f817e800fe08ae003f8458800fe0df6003f8377800fe112a) (ReplayFast.packedGroup 0 0xfe1376003f8016800fe08fe003f8433800fe006e))))
def a3 : List (Nat × Nat) := [(15,0x4001fc0d606a83381900bc05d02e016c0a004881b80cc05e02b010407c005), (27,0x3901600a002f007c01e005), (31,0xe406b034417e0b0050017801e005), (32,0xe406b03381900c1058024411c08d043015805c005), (79,0x5702000dc04101f00f006e03001780a8052020), (167,0x2dc899c4ca25507902b805c005), (225,0x59113389944aa22307f03c815809c04001b80d406603081780ac0500208080034005), (231,0x1e40ba05a02cc144092), (241,0x1ec0be05c02dc164096)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2983cf800a60d0600298419800a60d0a002983b8800a6136a00298345800a6077e00298349800a608de0029834d800a60d4600298355800a60d660029835c800a610c600298459800a60d960029836b800a60dbe00298374800a60dea00298381800a60e1a00298389800a601ce002980eb800a6038600298071800a6008e00298277800a609be00298271800a6034e0029802d800a6037200a8800fc26ec003f002d000fc11fc003f0867000fc00dc003f0971000fc1d1c003f06ff000fc260c003f002f000fc11e4003f0109000fc2254003f047b000fc22dc003f0477000fc11d4003f0433000fc1cdc003f08b5000fc1984003f0743000fc1d04003f073f000fc1cf4003f073b000fc1cd4003f0733000fc1b74003f001f0014c00fc005306650014c00a4008306670020c0864008302170020c19b40083078f0020c1f24008306750020c1f0c008300410030c1af400c3067d0030c209c00c308290030c20ac00c306830030c21d400c306850030c07bc00c307970030c07b400c301eb0030c1a2c00c306c30030c1efc00c302570030c148c00c304e50030c1a4c00c307e50030c157c00c3007b0030c02fc00c3069b0030c23ac00c307210030c1a8c00c3087f0030c1aac00c3071d0030c1acc00c306b90030c218c00c306bf0030c1b1400c306cd0030c1b5400c306e30030c1bac00c306f70030c1c1c00c3070b0030c1c5c00c307110030c017400c300670030c01a400c301b30030c0184012303990048c156c012300470048c04c40045006183fd801860ff2006183f2801860aca006181d68018601a6006180cc8018608c2006181d78018608e601a68014c10cc005300370014c26ec0053002d0014c11fc005308670014c25c40053001f0014c00fc005308b10014c1bec005306ef0014c2254005306dd0014c1b94005306d90014c1b44005307470014c1bfc005309830014c00bc005304790014c0414005301090014c03f4005308990014c11ec005308b70014c11dc005304750014c1d140053073f0014c1cec005307370014c1cd4005307310014c1cbc005307c50014c00a400c306d30030c1efc00c306db0030c0dbc00c307db0030c0dc400c307d30030c1b3400c3021f0030c23d400c3078f0030c219400c3065b0030c1f0c00c306bb0030c197400c308290030c20ac00c308470030c212c00c308450030c1ad400c308ed0030c1a0c00c306ad0030c19b400c306a50030c19d400c3069d0030c19f400c306950030c1a1400c3068d0030c1a2c00c306870030c1a4c00c306970030c19fc00c3069b0030c1a7c00c306790030c1a8c00c309b90030c1aac00c306af0030c1acc00c306b70030c1ae400c308630030c22cc00c306cb0030c1b5c00c306e30030c1bac00c306f70030c1bf400c307070030c1bcc00c3070b0030c1c4c00c3071b0030c039c00c3007f0030c075c00c307f70030c21d400c307550030c27a400c3023d0030c0e7c00c301e90030c111400c300610048c0a1c012306910048c023c012300670048c060c012301b30048c05dc012309770048c057411a9008f822a8023e017e09ae8030c1d5400c304490030c1ac400c300c50030c0184011f008f0048c1c84012308d50048c1c8c012307270048c1cac012308850048c1cb40123019b0048c069c012301b50048c06e4012301bb0048c01cc012300ad0048c02a40123044d0048c2334012300470048c03bc012304510048c0244014302c503544023e0efe008f83c08023e12ee008f80dc802b200c304550030c02e4135d003f83d3800fe0f52025a8014c1d040053047f0014c219c0053047b0014c1f14005306bd0014c1b74005304790014c1cdc005308b50014c1984005307430014c1cd4005307330014c1ee4005307e50014c1f9c005307e90014c14540053055f0014c1b0c005308eb0014c1994005306830014c1c84005306c70014c23e4005306670014c21fc005306c10014c1e0c0053066d0014c1c74005308650014c1f0c005306750014c1aec005308270014c211c0053084b0014c2104005308450014c19f4005306b50014c1a14005306ad0014c1a2c005306a50014c1a4c0053069b0014c1a7c005306a30014c26e4005306ab0014c1acc005306b90014c218c005306bf0014c1b14005306cd0014c1b54005306e30014c1bac005306f70014c1c1c0053070b0014c1c5c005307110014c00fc0053055b0014c0dd4005304690014c00a400c304710030c109400c3041d0030c0fa400c300610047c08ec011f04010047c255c011f05630047c04c4011f00470047c030c011f01d104614018608ca00618237801860fce006183f2801860e7e0061839d801860a96006182068018600c2008f81e28023e02ae008f82918023e02b2008f803d8023e016e00668014c156c005307e50014c1594005303ad0014c034c005301990014c0734005302570014c069c0053043b0014c08dc005301af0014c06fc005301290014c13940053002904ac400fe06e6003f82ae800fe007e008f80478028608e200a181cc80286084e04168047c1574011f007f0047c1594011f00d30047c0664011f01cb0047c069c011f01c500bb400fe0ffa003f83fd800fe08ca003f80ae800fe02b6003f8291800fe0ac6003f8216800fe05ca0410800fc26ec003f002d000fc11fc003f0867000fc00dc003f0971000fc260c003f002f000fc11e4003f0109000fc03f4003f0899000fc2254003f047b000fc22dc003f0477000fc11d4003f0433000fc1cfc003f073b000fc1cdc003f0457000fc0bf4003f02ff000fc0c14003f02fb000fc0bcc003f02ed000fc00fc003f0219000fc085c003f078f000fc1f24003f07c3000fc0104003f001f0047c20ac011f08410047c1efc011f01f70047c1f84011f01ef0047c07d4011f095d0047c21d4011f04ad0047c131c011f04b70047c12d4011f04bf0047c12c4011f00b90047c01fc011f01cb0047c016c011f00670047c023c014301830050c06cc014309e50050c223c014301a50050c062c11d1) (ReplayFast.packedGroup 3 0x2428014c1d1c005306ff0014c11fc005308670014c2404005307ed0014c1d14005307e30014c1b4c005307370014c22d4005306610014c1ccc005307ef0014c1994005306670014c19b4005306750014c19f40053014f0014c10ec005304790014c11ec0053031f0014c1efc005303310014c0cbc005308990014c22540053073f0014c1cec005300490014c1f6c005303710014c1f64005307d30014c0f74005300290020c21d40083086f0020c14440083050f0020c142c0083086d0020c016c008300b70020c01ec008301cd0020c019c008300790020c02d4008301b30020c01cc008300af0020c024c03490029833a800a60cfa0029821d800a60e8e0029837f800a60e6a002983c4800a6046e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f823c8007e0212001f807e8007e08f6001f845b8007e08ee001f823a8007e0866001f839b8007e006e001f84b88007e003e002983f1800a60fd6002983f7800a6100a00298405800a6063e002983df800a604aa0029812c800a608ae0029817e800a605ee0029817d800a605e600298176800a6087600298014801060432004180f78010603ea) (ReplayFast.packedGroup 0 0x1f84c18007e1376001f80168007e08fe001f84338007e005e))))
def a4 : List (Nat × Nat) := [(15,0x1c80b0050017801e005), (31,0x17c0a004f824c11c01e), (71,0x21c06d833414008c045810407a02d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70d001bc1c5c006f0711001bc1bc4006f07eb001bc1b9c006f0109001bc0004006f0531001bc0be4006f02eb001bc0bc4006f057d001bc1534006f0545001bc066c006f0021001bc02dc006f005f001bc062c006f01a3001bc06e40151001f84c18007e1376001f80168007e08fe001f84338007e005e001f823c8007e0212001f807e8007e1132001f844a8007e08f6001f845b8007e08ee001f823a8007e0866001f839b8007e116a001f83308007e0e8e001f83a28007e0e7e001f839d8007e0e72001f839a8007e0e66001f837f8007e003e00378225800de062e00378180800de061200378187800de055a0037815a800de056200378159800de00c20037836e800de006e00418014801060002004184b880106007e00418332801060cce00418336801060cea0041833e80106012200418369801060082004b83f88012e1052004b84168012e1062004b842e8012e10be004b84308012e0a56004b82c08012e0a3e004b83848012e0d06004b84c98012e1322004b83428012e0d16004b83498012e0d36004b83518012e0d56004b83598012e0d72004b84318012e1166004b83658012e0dae004b83718012e0dd6004b837b8012e0e0e004b83878012e10fa004b83888012e02ba004b80328012e00da004b80c18012e00a6004b8074805da008308b10020c1bec008306ef0020c26ec0083002d0020c11fc008308670020c2254008307470020c1bfc008308b70020c11d4008304770020c007c008303010020c260c0083002f0020c0ab4008300610020c1b74008306e50020c1d14008304790020c11ec008308990020c03f4008303170020c0c24008302b50020c0ac4008300370020c10cc008300290020c0004008309710020c00fc008300910020c1b4c008306db0020c1b34008308f50020c2194008306bb0020c1ad4008306ad0020c1a940083069d0020c1a540083068d0020c1cdc008308b50020c1984008307330020c1994008306670020c19b4008306750020c19f4008302b30020c112c008301090020c1cfc0083073b0020c1ce4008307350020c1cc4008307f70020c01040097082b0025c0c84009703330025c1a0c009707bf0025c21d4009706850025c1a1c009701ef0025c0cdc0097023d0025c1a2c0097068f0025c19fc0097021d0025c096c009701e90025c1a5c009706890025c19e4009701e50025c1114009706910025c023c009702270025c019c009709130025c01e4009700cb0025c012c00e5004184dd80106005a0041823f8010610ce004183a3801060dfe0041845b8010608ea0041823b80106003e004181808010613060041801780106055a004180308010608f20041823d80106112a0041844c8010601fa0041818b8010606120041815a8010605620041801b8010608660041836e801060052004180008010612e20041801f801060122004183fb8010602120041839b80106012600418020802860f7e00a1823080286113a095e8049c260c012709bb0049c00b40127047f0049c219c0127002f0049c22dc012704770049c007c012702b10049c1d54012708990049c2254012707470049c1bfc012704750049c0c04012702ad0049c0184012706dd0049c26ac012707710049c2354012705290049c20bc012704330049c00a4012700010049c25c40127003f0049c00dc012702b50049c112c012704790049c04240127047b0049c1cfc0127073b0049c1cdc012703230049c1f24012708750049c08740127023d0049c0cf4012707990049c07ac012702570049c13ac012703910049c205c0127039f0049c02fc012703dd0049c25dc012703bf0049c06cc012704650031402460fca009183f3802461382009182ae802460a4600918475802461196009180eb8024611f2009184e180246017e009180238237200c3047b0030c10cc00c307370030c22d400c306610030c1d1400c307330030c1f8c00c307ed0030c1fbc00c309010030c201400c3080b0030c1b4c00c306650030c199c00c3066d0030c19d400c3067d0030c053c00c300010030c095412e1003784c1800de137600378016800de08fe00378433800de005e0037800f800de04260037823d800de0f8a0037845b800de08ee00378159800de05620037815a800de055a0037823a800de061e00378184800de06020037818b800de089600378458800de0df600378377800de08f200378084800de01fa0037844c800de112a00378219800de0e6e0037845a800de0cc2003783a2800de0e7e0037839e800de0e760037839a800de0e6600378398800de0dba00378372800de005200378000800de12e20037801f800de0cca00378333800de0cda0037833a800de0cfa0037801b801860da6006183df801860db6006181b7801860fae006183e9801860d9a0061847a8018610ca0061835d801860d6a00618356801860d4a0061834e801860d2a006183468018600820061841380186105200618415801860666006183fb801860d060061843a801860eaa006184f1801860d0a0061834380186047a00618345801860cfe0061812b8018603d20061834b801860cf2006181cf80186088a0061834880186011e006184d78018600ce0061814b8018600d2006180c1801860366006182298018612ee0061845d8018611aa006180138018601da00618023801860ad2006180ae805da0083003f0020c11fc008308670020c11ec008307c30020c1e4c008302550020c096c008308190020c1fdc008303ad0020c20b40083085d0020c217c008304710020c0f7c08390037823f800de10ce0037823d800de0f8a0037823c800de0e7e0037839c800de0f72003783f2800de0fce003783fc800de0ffa003782ae800de0a3a003781ba800de11d6003784c6800de11f2003781cc800de0f06003782b2800de0f86003780e5800de108e00378420800de07f6003782b0800de02aa00378052800de02ea003780c080142005307370014c22d4005306610014c1ccc005304b30014c2494005306650014c19f4005306670014c19d40cd9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3783a0800de0f6e0037835e800de115a00378368800de0e86003783dd800de0d8600378363800de0d8200378432800de0d760037835a800de0d5a00378352800de0d3a0037825e800de104a0037839b800de08f60037823c800de112a0037844b800de0e0a0037837d800de0dde00378372800de0dba00378198800de10ea00378400800de02120037845b800de08ee0037823a800de0e7e0037839d800de08ae0037817e800de05fe00378180800de060a00378449800de118a00378223800de006e004184b88010605ee0041817d8010605e600418176801060a62004182be801060a8a004182a68010600f60041802e801060336004180c580106016e0041803380106036601a2801bc26ec006f08b7001bc11d4006f0477001bc0bfc006f002d001bc11fc006f0867001bc11ec006f0895001bc1d14006f001f001bc1ef4006f06d3001bc22ac006f06cd001bc1b6c006f0823001bc207c006f0821001bc225c006f0705001bc1bec006f06ef001bc1b94006f06dd001bc2004006f0305001bc2314006f0301001bc12f4006f0825001bc1cdc006f0479001bc0cc4006f0875001bc1d04006f07b7001bc1af4006f08ad001bc1b44006f0743001bc1eec006f06c3001bc1b1c006f06c1001bc2194006f06bb001bc1ad4006f06ad001bc1a94006f069d001bc0bf4006f0893001bc115c006f0577001bc1c84006f087f001bc1c74006f0899001bc1c24006f06e1001bc1bac006f06f7001bc1c04006f) (ReplayFast.packedGroup 2 0xde003e00378410800de1046003782bb800de0e420037843f800de0e3a003784dd800de005a0037823f800de10ce0037844c800de103e00378384800de0e8a003783de800de0da600378455800de0d9a0037836d800de0dc200378375800de0dee00378380800de0e1a0037838b800de0e22))))
def a5 : List (Nat × Nat) := [(15,0xe4050017801e005), (20,0x12b82b805c005), (27,0xbf050017801e005)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99d0024c219c0093047f0024c26f400930a090024c20cc0093029f0024c0a84009308db0024c2324009308d10024c09dc009304450024c21d40093048d0024c12540093033b0024c0a0c0093028b0024c026c009300cd0024c0d8c0093048f0024c125c0093038f0024c0e6c009300810024c02dc0093049d0024c12a4009301cd04ee400de0e8e0037837f800de0e6a00378219800de13760037845b800de08ea0037823b800de003e00378181800de062a00378000800de11b200378341800de009600378185800de08820037839b800de116a00378330800de0e8a00378399800de0e620037822c800de005a0037801b8012604ca00498108801260ea6004983f1801260fda004983f7801260da6004984e5801260cca0049823f801260cce00498433801260cda0049823c8012608f60049844c801260092005f84808017e0cea005f83e28017e065e005f81988017e0cfa005f83df8017e1066005f843a8017e029e005f83e98017e06e2005f83b88017e136a005f81478017e0542005f80f48017e07a6005f821d8017e0386005f80e68017e03ae05868025c04240097010d0025c11e40097047f0433400de0e760037800f800de137600378000800de005a00378108800de0b260037839c800de042a003782c7800de0b22003782cc800de0b3a0037845b800de08ee00378134800de08ea00378188800de061600378181800de06320037839e800de0e6e0037801b8012e10ce004b823f8012e020e004b80858012e06da004b84e58012e0ffe004b82ae8012e0ab6004b82cf8012e03ae004b82d48012e0cb2004b82da8012e10f6004b82e08012e0cae004b82e68012e0ca6004b82ea8012e0c9e004b82ee8012e13fa004b82f18012e0c26004b82f48012e0c1a004b82f78012e0082004b83078012e0c12004b806b8012e01b2004b82ff8012e0be6004b8303817f2008305f70020c180c008306050020c17f4008305ff0020c037c0be50037800f800de13760037845b800de08ee00378000800de005a00378134800de08660037823a800de06060037818a800de11b20037821f800de06320037839b800de08f20037823d800de112a00378085800de0f8a0037836e800de005200378464800de0f86003783ca800de054e0037814f800de10ae00378419800de12ea003783f3800de10ba0037842f800de0756003783df800de06e2003781f1800de08e2041a8016c10cc005b09bb0016c22dc005b04750016c11dc005b001f0016c0c0c005b03150016c2364005b09830016c1cfc005b073b0016c1ce4005b07370016c1294005b04830016c00bc005b04910016c219c005b047f0016c0d14005b09bd0016c0a7c005b02a10016c20cc005b04430016c09cc005b02770016c1114005b08db0016c1234005b04950016c21d4005b009b0016c0a2c005b02830016c125c005b048f0016c02dc005b00810016c019c005b006d00294007e1376001f845b8007e08ee001f823a8007e1306001f82198007e0e8a001f839f8007e0e7a001f839d8007e0e6e001f80168007e08fe001f84338007e08f2001f823d8007e112a001f844c8007e0212001f80178007e003e003783de800de103e00378410800de104600378412800de0aee0037825e800de115600378369800de0e120037844b800de0e4200378366800de0e0a0037843f800de0db60037837d800de0e3a00378370800de0dde00378375800de0de200378372800de0dee0037836e800de0e02003783f5800de100a00378405800de066200378386800de0dce0037843a800de0e2e00378388800de006e00418025801060002004180208017e0a62005f81568017e1136005f810c8017e042e005f82938017e03d6005f84ed8017e13ee005f82748017e003a005f805f8017e004e005f80348017e035e005f802f80186008a006182ba80186010a006180ae8018a00bf0837002fc20d400bf0821002fc207c00bf057d002fc0f8c00bf00d5002fc066400bf095d002fc11cc034d004b812a825c2008300370020c007c008308210020c208c008305770020c1c840083087f0020c1c74008309bb0020c00b40083047f0020c219c008308990020c207c008307090020c1d14008307bd0020c1b4c008308ab0020c1b34008306db0020c1b84008306eb0020c1bdc008307010020c1c34008307170020c1c44008304bd0020c2094008307370020c11ec008304790020c2254008308970020c1c14008306fb0020c1bbc008306e50020c1b74008303310020c21d4008308010020c2024008308050020c20e4008308350020c1eec008307b70020c260c0083002f0020c0414008301090020c03f4008308b70020c11dc008304750020c0004008305310020c0ab40083089b0020c149c008300410025c11c4009700450025c15d4009703750025c02140097015d0025c109c0097041b0025c11bc0097004b002fc05dc00bf01d3002fc0fe40af1004b82938012e02ba004b823a8012e010a004b84108012e08ee004b839f8012e0e76004b80c18012e030a004b80318012e1116004b80608012e0a9a004b8453815ea008b08370022c20d4008b04690022c0f3c008b042501f44010610460041840f8010610420041844b801060e0a0041837d801060e8a004183de801060da600418455801060d9a0041836d801060dc200418378801060fd600418373801060afa0041806a80106033200418020801160aea004580428011602ba004580e58011602ee004580e28069a0083057d0020c0354008308230020c15dc008307210020c207c008308210020c1d14008307bd0020c1b4c008308ab0020c1b34008306db0020c1b84008306eb0020c1bdc008307010020c221c0083071b0020c1c8c008307270020c1cac008308850020c2204008308970020c1c14008306fb0020c1bc4008307eb0020c1b9c008308390020c20dc008303730020c159c008300450020c0734008301a70020c0704008308a50020c1174008301310020c04bc008304e90020c15ec008302e70020c10ac0821) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3a70031c10cc00c700010031c11ec00c704750031c0c5400c703030031c225400c706dd0031c00a400c708c90031c03f400c702650031c00dc00c707350031c236400c706830031c110400c707370031c22d400c706610031c1ccc00c706650031c199c00c7066d0031c19d400c7067d0031c1a1400c7068b0031c1a4c00c7069b0031c1a8c00c706ab0031c1acc00c706b90031c218c00c708b30031c1b2c00c700610031c018c00cb08750032c1e5400cb02a70032c215c053d006384168018e0ee2006382198018e08f6006384dd8018e116e0063823b8018e08ea0063800f8018e062a006381818018e112a0063836e8018e0052006384648018e08f2006380858018e1132006381348018e04ca006380258018e0882006384c18018e0e7a0063839d8018e0f06006381478018e0f86006381508018e0f6a006383e48018e10aa006384298018e0fee0063810d8018e0eaa006383cb8018e03da0063846a8018e0702006382948018e12ee006382758018e08ba0063805f8018e035e00228030c1b7400c308330030c26ac00c3085f0030c218400c304ed0030c15b400c3058d0030c247c00c301cd0030c250c00c301310030c256400c3014b045c4017e08d2005f81e58017e0542005f842880f9a009300370024c10cc009309bb0024c22dc009304750024c11dc0093001f0024c0c0c009303150024c0004009308d90024c1104009309830024c1cdc009304a50024c120c0093002f0024c12440093) (ReplayFast.packedGroup 1 0x31c10fc00c7001f0031c26ec00c708b70031c11dc00c700490031c09a400c704790031c042c00c7))))
def a6 : List (Nat × Nat) := [(15,0x50017801e005), (22,0x3901a209002f00b801e005), (27,0x1c80d102f007c01e005), (32,0x76838b06082f0170041), (34,0x1fe0f107283041600af), (36,0x3901ac09002f007c01e005), (37,0x1bc09e00f), (47,0x10007883ac1a00be05802bc11c02e), (48,0xd5e0fe07503981c80e006b030417c0a204e01780ac050020808003e005), (49,0x1c707f03901ac09202f007c01e005)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa090034c234400d3029f0034c0a8400d304430034c111400d300690047c1fcc011f04c70047c12ec011f04ad0047c12ac011f00d50047c275c011f000f0047c0a04011f09f3025b401a613760069845b801a608ea0069823b801a6003e0069818c801a6062a0069801b801a600c600698433801a608fe00698219801a6060600698000801a611b200698220801a6009200698133801a604d200698081801a600c200698036801a6141200698032801a610660069814f801a6108600698039801a6054200698468801a611920069846d801a60c4600698085801a6020e00698132801a6087e00698025801a6062200698185801a613060069839f801a60e7a0069839d801a60e720069839b801a610ea006984f3801a60f4600698145801a60506006982c9801a60436006981b1801a60452006982cb801a603ca006981d4801a6101e0069840b801a60ba2006982cd801a60f66006983da801a60446006982cf801a60b4e006982d8801a60b7a006982e4801a60bae006982ee801a60bc6006982f4801a60bde00698020801a600f2006980348023e09de008f826c8023e0aa2008f80078023e018e09f2803cc1194078d0073823480f9200db073d0036c1ce400db04d70036c15b400db058d0036c003c00db01230036c073400db08bf0036c052400290065801b801961376006580318019610ce0065823f801960206006583118019602160065808380196003e0065845b8019608ee006580248019604d2006581338019604ca006582198019608ea0065818180196062a006580008019611b20065821f801960096006581888019606160065818c8019608820065839f801960e7a0065839c801960e6e006584138019607aa0065848380196053e0065815080196050a006581468019610b20065842d8019610a200658032801b606c6006d81d4801b6101e006d83f2801b60fe6006d8111801b610ea006d8467801b60b3e006d83c6801b604ea006d8114801b60b1e006d82e8801b60b22006d82ca801b60b36006d82d3801b60b62006d82de801b60b92006d82eb801b60bba006d82f1801b60bd2006d82f7801b60082006d8034801b609de006d826c801b60aa2006d82a4801b6001a006d8063827ca00d300d50034c182400d3060f0034c184c00d3015f0034c193c00d306530034c195c00d308790034c21ec00d306550034c196400d3019f0034c073400d3041302b8401861376006180318018610ce0061823f8018602060061800f80186116e0061823b801860092006181348018604ca0061801b8018611620061837d801860dde0061839a8018608660061823a8018606060061818a8018600020061846c801860d0600618220801860e6e00618397801860dba006183728018600d200618030801b611b6006d832d801b60cba006d8476801b60cda006d833a801b60cfa006d8342801b60d16006d8349801b60d36006d8351801b60d56006d8359801b60d72006d8431801b61166006d8365801b600da0073843a801ce0fe600738263801ce097600738256801ce123e007380e6801ce003a00738098801ce12b2007380a5822e200db07350036c10cc00db09bb0036c22dc00db04750036c11dc00db001f0036c0c0c00db03150036c000400db08d90036c1a0c00db072f0036c018c00db08670036c11fc00db04410036c012400db02650036c09a400db01030036c00dc00db06dd0036c22c400db06fb0036c1bbc00db06e50036c01a400db00610036c236c00db065b0036c197400db08ed0036c19b400db06750036c19f400db06850036c1a2c00db06930036c1a6c00db06a30036c1aac00db03d90036c0a7c00db02770036c110c00db02a10036c234400db08290036c099c00db09830036c1d1400db07390036c1cdc00db09e70036c0a2c00db02830036c086c00db01e50036c1ed400db06d30036c1b6c00db09130036c1b3400db00cd0036c274400db08f50036c1ac400db08650036c1aec0d6d0061839a801860d060061839b80186116a00618330801860e66006184198018600c2006d83fa801b60d96006d8332801b61166006d8333801b610c6006d8336801b60d72006d833a801b60d66006d833e801b60d56006d8342801b60d46006d8345801b60d3606928034c26ec00d3010b0034c007c00d308b70034c11dc00d302690034c099c00d302650034c1cd400d304330034c11d400d303030034c0c5400d300010034c236400d306830034c10fc00d304410034c1cdc00d308b50034c198400d307450034c1ccc00d308270034c0f5400d309070034c0a7c00d302a10034c110c00d302850034c0a3400d3085b0034c019400d303630034c0ea400d307e50034c1fcc00d306d30034c199400d308cf0034c21d400d306db0034c199c00d302750034c1b3400d3066d0034c23d400d306750034c219400d3067d0034c1aec00d306850034c244c00d3068b0034c033400d306930034c274400d3069b0034c1ac400d306a30034c1adc0d55006584c18019608660065839d801960e6e006583ca801960f82006583d9801960f92006580fd8086a00c7001f0031c26ec00c708b70031c11dc00c700490031c09a400c704330031c11d400c703030031c0c5400c700010031c236400c7043f0031c0c6400c707370031c11e400c7047b0031c225400c7010b0031c1b7400c700290031c232400c700630032c11c400cb00650034c20cc00d309ab0034c217400d3085f0034c0eac0835006582388019607a60065814f801960542006583ca80196051e0065842c8019610ea0065820c801960fe603aa8031c10cc00c709bb0031c000400c7047b0031c22dc00c704770031c11d400c7001f0031c0c5400c703030031c225400c706dd0031c00a400c708c90031c11e400c700fd0031c226400c700490031c09a400c702650031c236400c704410031c018c00cb07f30032c1fd400cb04c10032c131c00cb04bb0032c12b400cb09190032c073400cb07710032c235400cb001d0032c04c400cb09590032c052c1171) (ReplayFast.packedGroup 4 0xaf0063002bc219c00af047f002bc007c00af09bb002bc22dc00af0477002bc012400af0269002bc099c00af0265002bc00dc00af0433002bc11d400af0303002bc0c5400af0001002bc236400af043f002bc0c6400af0441002bc260c00af073f002bc1cf400af0739002bc018400af0471002bc0f6c00af029f002bc110c00af0065002bc01a400af0833002bc236c00af08d1002bc09dc00af0843002bc212400af0073002bc105c00af039b002bc245c00af090d002bc274c00af006d002bc003400af0017002bc12bc00af04bf002bc015c011f00890029401b61376006d845b801b608ee006d800f801b604ce006d8219801b608ea006d8181801b6062a006d846c801b61306006d839c801b60e6e006d843a801b613ce006d810d801b60fee006d83da8079200d307f10034c262c127d006581ed8019605420065822280196053e006582218019608e20065846c8019608ea0065839b80196120e0065814280196051a0065842c801960832006581cd8019611ee0065848b8019611960065847980196018e006584f980196001a006584868019604e20065813a8019613ae08748030c26ec00c300630030c219c00c3047f0030c040c00c3001f0030c22dc00c304770030c012400c302690030c099c00c302650030c10cc00c304750030c0c0c00c303150030c000400c308d90030c110400c300610032c019400d3006d0034c20cc00d3))
def a7 : List (Nat × Nat) := [(43,0x3901ac0af02f007c01e005), (49,0x71c1c80d602f007c01e005), (57,0x2000f107703a01a00b0), (60,0x1e00ed07503901980ac)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8870000c1c6c000307230000c1c9c000308810000c1cac000308850000c0004009307eb0024c1b9c0093001d0024c04c4009309590024c052c009308a50024c11640093010f0024c25741151000183a280006006e000183de800060da600018455800060d9a0001836d80006103e000184118000610420001844b800060e0a0001837d800060dde0001837280006003e000184dd80006116e0001823b8000613060001824f8000604d2000182b38000604ce0001826980006000200498298801260f6e0049823a80126062a0049818880126063200498220801260dba0049844a80126001e004980918012610ce004984fa8012606fe0049823f80126029200498462801260206004980ea80502006f0735001bc10cc006f09bb001bc22dc006f0475001bc11dc006f001f001bc0c0c006f0315001bc0004006f08d9001bc1a0c006f0319001bc1104006f0983001bc1cdc006f08b5001bc1984006f0747001bc1d14006f0733001bc22c4006f06ff001bc1bec006f0049001bc1f8c006f07eb001bc1fb4006f07ef001bc1b4c006f0665001bc199c006f066d001bc19d4006f067d001bc1a14006f068b001bc1a4c006f0037002bc124400af0699002bc053c00af0265002bc099c00af0269002bc1a7c00af0901002bc138400af04cb002bc14bc00af06a5002bc219c00af06ad002bc11fc00af06b5002bc040c00af0107002bc1aec00af0865002bc23d400af06cd002bc1b6c00af06e1002bc1bc400af06e7002bc007400af0131002bc256400af012b002bc052c00af0129002bc051400af0143002bc11bc00af0125002bc073400af0537002bc14ec00af03ed002bc0e84083500378024800de0fda00378219800de13760037845b800de08ea0037823b800de003e00378181800de062a00378000800de11b20037818c800de006e005782388015e00820057823f8015e10ce0057823c8015e08f6005784028015e1012005781978015e08360057820b8015e10a608328020c11c4008307ed0020c2824008303a10020c0a7c008302a10020c105c008304190020c2124008308590419400de0e8e0037837f800de0e8a00378024800de0fc600378369800de0e6a00378219800de13760037845b800de08ea0037823b800de003e00378181800de062a00378000800de11b200378341800de0e6e0037845a800de0cc200378399800de0fde00378332800de0cce00378336800de0cea0037833e800de0d0a00378345800de0d260037834d800de0d4600378355800de0d660037835c800de10c600378459800de0d960037836b800de0dbe00378374800de0dea00378381800de0fda003783a9800de006e004180258010606160041818c801060882004184c1801060e72004183988010600820057823f8015e10ce0057823c8015e08f60057844c8015e005e005784808015e01fa005781978015e06620057818f8015e04ca005781338015e04d2005783868015e10660057843a8015e0f7e005783898015e0ee20057802f8015e051e0057819c8015e03de005780738015e136a005780f48015e04360057821d8015e03ca005784818015e00ae006182b98018603ae01c2802bc035400af01cb002bc070c00af0525002bc139c00af04d1002bc150c00af0085002bc02fc00af009d04ec401060092004183f7801060fda004183f180106006e004182198010613760041845b8010608ea0041823b80106003e0041818180106062a004180008010611b20041802580106062200418185801060632004182208010613060041839f801060e7a0041839d801060e6e0041808180106020e0041808580106141200418311801060c920041814f8010605420041822180106088a00418030801061066004181928010611b6004184688010604ee004184218010610920041830a8010610ea004180398010613ce004183d180106051600418141801060b260041830d8010606c600418114801060b2e004181c9801060ba2004182cd8010600c6004181328010604ce00418111801060b3e004182d3801060b62004182de801060b92004182eb801060bba004182f1801060bd2004182f7801060082005780328015e00ae006982a8801a60a92006980638274200cb07ed0032c1fac00cb046f02054018e140e006382468018e092a006382508018e092e006382478018e093a0063804d8018e03ae006380448018e016e09dc8030c26ec00c308b70030c11d400c304770030c007c00c303030030c10cc00c300010030c0c5400c308d90030c012400c307ed0030c282400c3029f0030c110c00c302a10030c012c00c306490030c00dc00c301030030c188c00c3010b0030c041c00c307ef0030c1f8c00c303110030c0c2c00c303190030c110400c3073f0030c1cf400c307390030c1cdc00c309bd0030c241c00c302850030c0a3400c308590030c216c00c308cf0030c099400c302670030c09a400c308750030c08a400c3061b0030c088c00c303270030c1e3400c302750030c174400c3059f0030c185400c303630030c163c00c308070030c164400c305950030c166c00c305a70030c16c400c305bd0030c172400c305d70030c177400c305e30030c17a400c305ef0030c010400c300570030c154400c305490030c031c13a10057806a8015e0c12005783078015e0c260057830c8015e0c42005783138015e0c56005783178015e0c660057831b8015e0c7a005783208015e0c8a005783268015e0c9e005783298015e10ee0057832b8015e10f2005783288015e10f60057832a8015e034206588024c26ec009300010024c22dc009304750024c11dc0093001f0024c0c0c009303190024c11040093073d0024c1ce400930049002bc099c00af0269002bc018c00af0867002bc11fc00af0103002bc042c00af00570030c00a400c3090f0030c132c00c3052f0030c1b7400c3000f0030c048c00c300150030c047400c301490030c046c00c308bf0030c11ac00c301cd0030c074400c3053b0030c14e400c3039b0030c0ffc0835) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x378081800de0e6a00378219800de116e0037823b800de08ea0037800f800de062a00378181800de089200378463800de0d0600378000800de009600378220800de137a003781ea800de04ce00378134800de04c200378150800de09f600378496800de0a1200378146800de13de00378064813da000309bb0000c22dc000304770000c11d40003001f0000c0c54000303190000c1104000309830000c1d14000300370000c1ef40003081f0000c2084000308230000c20d4000308370000c15dc000308ab0000c127c000306d30000c225c000307210000c1b34000302650000c09a4000307050000c1b6c000304e90000c159c000306fb0000c1b84000306eb0000c1bc4000306f70000c1c040003) (ReplayFast.packedGroup 2 0x5782198015e13760057845b8015e08ee0057823a8015e003e0057818a8015e0606005782248015e118e005780008015e13060057839b8015e094a005782418015e133a005780168015e0912005785048015e1066005781ce8015e05420057846d8015e11920057843a8015e0f4603628024c09a4009302630244400de1376))))
def a8 : List (Nat × Nat) := [(0,0x2f007c01e005), (27,0x6dc07f03ac1ac0cf057817801e005), (32,0x4001fe0e406b833c17c0b0057828811c02e), (36,0x1c20c10508078020005), (43,0xea072035819e0af048017801e005), (50,0xfe07d83a81ae0ba)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d823d800b6063a002d8196800b6000e002d84c1800b60866002d839b800b611c6002d84d9822f2003f0461000fc0dac003f098d000fc24c4003f0219000fc1f7c0f7d000380008000e12660003823e8000e10ce0003823c8000e08f6000381958000e063a000381968000e0652000380038000e0eb6000384be8000e11220003823b8000e08ea0003822f8000e1306000382198000e0e82000383988000e0e5e000382248000e055a000380018007e01ee001f808c8007e0e92001f84d38007e0eaa001f84bc8007e130a001f84c382622000f00010003c24cc000f047d0003c219c000f09830003c1d14000f07330003c126c000f04a50003c120c000f04990003c1b4c000f09a50332400061306000184dd80006116e0001823b80006003e000180008001e000e002d824f800b604c204fc8003c26ec000f09830003c22dc000f04770003c007c000f00010003c00bc000f08670003c11fc000f01030003c0124000f004b0003c11d4000f03030003c0c64000f04410003c1cdc000f08b50003c1984000f07470003c1d14000f07350003c1ccc000f08b10003c1bfc000f06fb0003c00dc000f07e30003c1fac000f07ed0003c1fbc000f06d30003c1994000f06670003c19b4000f06750003c001c005b00570016c00b4008302650020c0984008304db0020c19ec008305010020c13c4008304fb0020c1a04008307210020c1a0c008306870020c1a34008306950020c1a74008306a50020c1ab4008306b50020c1aec008308650020c23d4008306cd0020c1b6c008306e10020c1bac008306f10020c1bdc008306e70020c1c1c008301310020c1c2c008300410034c1c4c00d305070034c1c6c00d307230034c1c9c00d3072b0034c221400d300690036c11c400db03a10036c018400db08330036c0f5c00db03f1020b401a6026200698396801a601a6006980e6801a61172006980a5801a60382006984b98069a005b07330016c1fbc005b06650016c1d14005b07e30016c1b4c005b07ed0016c1fac005b08b10016c1bec005b00490016c0c0c005b03190016c1104005b07370016c22d4005b07350016c122c005b065f0016c1274005b04890016c1a0c005b06630016c0974005b08d70016c19a4005b04870016c19bc005b06770016c19fc005b06870016c1a34005b06950016c1a74005b06a50016c1ab4005b06b50016c1aec005b08650016c23d4005b06cd0016c1b6c005b06e10016c1bc4005b06e70016c04c4005b002d0034c11c400d300410034c129c00d300610034c20cc00d303d70034c0fc4082d006182388018607a2006181fe81062008300c30020c07441185002d8243800b60262002d8254800b601a6002d80e6800b61172002d80a5800b60382002d84b98069a000f00370003c1d4c000f09bb0003c260c000f08b70003c11dc000f001f0003c0004000f002f0003c219c000f047f0003c040c000f00490003c012c000f04750003c0c54000f03030003c0c64000f04410003c10cc000f07450003c1ccc000f07310003c1cbc000f04490003c231c000f00070016c0104005b01190016c00b400c302650030c098400c304db0030c140400c304fb0030c142400c307510030c073400c301310030c237400c308b90030c035c00c3014b0030c070400c3097300d3400b61376002d845b800b608ee002d823a800b6003e002d818a800b60606002d8224800b60866002d801b800b60fda002d8463800b61306002d8000800b6005e002d8433800b608fe002d8504800b60542002d83f7800b60e6e002d801680186137a006182448018610660061846b80186064a0061846d8018606c6006183d1821d2006f08b1001bc1bec006f06ef001bc26ec006f0983001bc22dc006f0477001bc007c006f0001001bc00bc006f0867001bc11fc006f0103001bc0124006f004b001bc11d4006f0303001bc0c64006f0441001bc10cc006f0737001bc1cd4006f00370030c015c00c300610034c099c00d302610034c140c00d304f90034c13c400d304fb0034c24b400d309cb0034c1a0c00d309f10034c11c400d3039b0034c018c00d308330034c0f5c00d304190034c105c00d3081b0034c211c06c500618458801860df6006183778018600920061818180186063200618220801860e6e0061845a801860e8a0061839a801860e6600618245801860cbe0061824d80186094a0061824180186133a0061824e80186091200618341801860cc600618369801860cca0061812e8018604be006181ce801860cd200618243801860cde0061833b801860cfe00618343801860d1a0061834a801860d3a00618352801860d5a0061835a801860d76006184328018611ea00618366801860db600618372801860dba00618030801a608e200698031801a61066006981eb801a6083200698204801a607fe0069824b801a6094e0069805c801a60266006980e88230a00c704710031c0f4400c70405020c40186090a0061824e8018602460061839e801860e72006182548018601a6006180e680186125e006180a08018602920014802bc13cc00af02610248400be005e00578130825c2006f0433001bc26ec006f08b7001bc11dc006f0475001bc007c006f0315001bc0c0c006f0449001bc231c006f0001001bc0c64006f0037002bc11c400af03db002bc0a7c00af02a1002bc018400af00570031c098400c705030031c24b400c708330031c0e6c00c70849020b4018608e2006180008018613760061845b8018608ee0061823a80186003e0061818a8018606060061818c80186137a0061842c8018604c20061820c801860736092c801bc26ec006f0103001bc1cd4006f0433001bc22dc006f0477001bc11d4006f001f001bc0c54006f0303001bc1124006f08c7001bc1a0c006f08b1001bc1bec006f06ef001bc260c006f0001001bc0124006f004b001bc1104006f00370030c015c00c302670030c098400c305030030c13ec00c3092d0030c142400c30a090030c20cc00c309ef0030c0a7c00c302770030c033c09e9) (ReplayFast.packedGroup 3 0x4184998010608fa004184338010608f60041823c80106065a0041832d801060cba00418476801060cda0041833a801060cfa00418194801060eb6004184708010602760037839a800de11f60037848f800de0d0600378365800de0d0a00378459800de0d1600378431800de0d260037835c800de0d3600378359800de0d5606a28016c0004005b09330016c11f4005b08670016c11e4005b075b0016c11ec005b03290016c1b74005b032b0016c0c74005b032d0016c001c005b097d0016c2244005b04770016c11d4005b045f0016c260c005b04330016c1cdc005b03010016c0c14005b001f0016c00b4006f0139001bc2384006f09b304d5400b60002002d8499800b608fa002d8433800b608f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x31d0016c0cb4005b00310016c001c005b097d0016c2244005b04770016c11d4005b045f0016c260c005b04330016c1cdc005b002d0020c010400af07e5002bc1fcc00af09ab002bc256c00af09cb002bc1efc00af082f002bc26a400af09b3002bc0d8400af0875002bc112c00af0309002bc0ac400af0467002bc26b4136100418397801060002) (ReplayFast.packedGroup 1 0x700010001c24cc0007047d0001c219c000704790001c1d6c0007047b0001c0ca4000706dd0001c000c005300290016c0cac005b))))
def a9 : List (Nat × Nat) := [(0,0x17801e005), (1,0x3f81c80cf050007c01e005), (3,0x24001e005), (15,0x8003901c20de06783201600a00488238108010), (23,0x71c1820a10278078020005), (27,0xb720da06b01680ac005), (48,0x4001fe0fd075837819e0be), (49,0x4001fe0eb06f036c19e0be)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ab0003c059c000f01cb0003c00d4000f076b00d34000e0e6a0003847d8000e0d06000383978000e08fa000384338000e08f20003823d8000e065a0003832d8000e0cba000384768000e0cda0003833a8000e0cfa000383428000e0d16000383498000e0d36000383518000e0d56000383598000e0d72000384318000e1166000383658000e133a000384bd8000e11220003823a8000e0086000381958000e063a000383a28000e0e6e0003822b8000e060a000384c68000e12d2000383698000e13be000383df8000e08ba000381c38000e0712000383ea8000e10e6000381b08000e11ee000380028000e1066000383fb8000e07a2000380018131a000b08f70002c11f4000b08670002c11e4000b047b0002c0cac000b097b0002c2244000b04750002c23ec000b099d0002c0004000b073d0002c1cec000b07390002c1fd4000b058b0002c030c000b00230002c00ac000b000b0002c01f4000b008b0002c247411c9000382388000e08ce0003821f8000e0002000384168000e0792000383fb8000e12920003825f8000e098a0003800e8000e0396000380cb8000e006a000380d88069a000307410000c1cdc000307310000c1cbc000304330000c260c000300010001c117c000709330001c11f4000708670001c11e40007047b0001c1d6c0007097d0001c2244000704750001c11dc000700070001c000c000b0005000fc23c4003f00f7000fc0464003f0261000fc1d24003f09a7000fc1d54003f001f0014c155c005305130014c12e4005305530014c23040053080b0014c0cc40053031f0014c0964005302550014c21d4005307bf0014c1e5c005303010014c0bec005302190014c15640053036f0014c04d40aa9001f80008007e1266001f823e8007e10ce001f823c8007e0e82001f83ad8007e0e5e001f82198007e1306001f83988007e0006001f80028007e01ee001f83a48007e0232001f84d38007e0ece001f83b28007e0eaa001f83ba8007e0ee6001f83b78007e12fa001f84488007e08ee001f80038007e11e2001f81308007e08ea001f823d8007e08be001f839b8007e0652001f81968007e063a001f84e48007e11f6001f84cf8007e003e00298471800a6026a00298470800a605f60029801f800a604ae002984d0800a610ea0029811d800a611de0029847e800a60f42002983cb800a611ee00298023800a612b20029805c800a60162002980be800a60152002984cb800a600b6002981b0800a60432002981e8800a6056200298295820ca003f0001000fc24cc003f047d000fc219c003f0479000fc1d04003f075b000fc1cbc003f0433000fc260c003f0731000fc000c003f0005000fc03dc003f0749000fc0464003f09a7000fc1d54003f047b000fc0ca4003f08fb000fc1dbc003f09c9000fc0c74003f032d000fc25f4003f0891000fc11dc003f0007000fc23c4003f0261000fc11d4003f045f000fc1cdc003f036b000fc007c0053003f0014c095c005308750014c1e5c005300290016c0ad4043100298000800a612660029823e800a610ce0029823c800a60e82002983ad800a60e5e00298219800a6130600298398800a6000600298002800a601ee002983a4800a60232002984d3800a60eaa0029823d800a606520029818e800a60eea002984be800a611220029823b800a6000e00298478800a604c20029822f800a6027e00298230800a6027a00298238800a6065a002983b7800a6133e0029823a800a601a6002983bb800a606d60029839b800a613920029800f800a6007e002984c0800a6038a0029808b800a60e860029808a800a60ee6002984b3800a600fe002980e5805d2003f0301000fc0c14003d000380038000e0002000384998000e08fa000384338000e08f2000383ad8000e12fa000384488000e08ee0003823d8000e08be0003839b8000e116a000383308000e0e8a0003839a8000e0e6600038001800a60d92002982ab800a60a260029825c800a60aa600298482800a6116200298341800a60cca00298369800a60dba0029837d800a60cce002983f5800a6063e00298400800a60cda002983df800a60cea0029833e800a60d0a00298345800a60d260029834d800a60d4600298355800a60d660029835c800a610c600298459800a60d9e0029836d800a60dc200298378800a60dce0029809d800a6026e002982ac800a60aaa00298134800a6084e002981b78258a000700010001c24cc0007047d0001c219c000704790001c1d6c0007047b0001c0ca40007032b0001c1b74000700030014c2084005309ab04e44000e0002000384998000e08fa000384338000e08f2000383ad8000e08f6000381948000e0dba000381958000e063a000381968000e000e000384be8000e11220003823b8000e08be000382198000e0e860003839b8000e000600298134800a60052002d83f2800b61356002d84ad800b61396002d83df800b6105e002d84d4800b606c2002d8426800b612c2002d840980cfa0053072f0014c0004005309330014c11f4005308670014c11ec005304790014c0cb40053065b0014c1974005308ed0014c19b4005306750014c19f4005303290014c1d6c005300370014c04dc11c5000380008000e12660003823e8000e10ce0003823c8000e0eb60003823d8000e06520003836e8000e06560003818e8000e065a000380038000e08be000382198000e0e6e00038001800a60052002d83f2800b61356002d84ad800b61396002d81e880d82005300030014c11c40053072f0014c0004005309330014c11f4005308670014c11ec005304790014c0cb40053065b0014c1974005308ed0014c19b4005306750014c19f40053032b0014c0c74005303290014c001c0053075b0014c25f4005308910014c11dc005304750014c117c005309830014c10cc005307370014c23ec005300370014c04dc005308e30014c0dac005304270014c007c0053098d0014c0ecc005303010014c1efc005307d50014c0d84005303d10014c20cc0053085d0014c217c0835) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f803e8007e0016001f801c8007e00ea001f80198007e00de001f83ae8007e0ef6001f801b8007e0e9e08d28003c25ec000f08910003c11d4000f00d50003c11c4000f00030003c1cd4000f08fb0003c1a0c000f072f0003c11f4000f08670003c11e4000f047b0003c0cb4000f065b0003c1974000f08ed0003c19b4000f06750003c19f4000f06850003c1a2c000f06930003c1a6c000f06a30003c1aac000f06b30003c1ae4000f08630003c22cc000f06cb0003c1d04000f031d0003c1af4000f06bf0003c2674000f00430003c0cac000f043f0003c0004000f073b0003c1ce4000f07370003c1164000f09df0003c0da4000f00090003c157c000f09470003c1574000f099b0003c00e4000f) (ReplayFast.packedGroup 2 0x1f83978007e08fa001f84338007e08f2001f823d8007e065a001f832d8007e0cba001f84768007e0cda001f833a8007e0cfa001f84ce8007e12f6001f84488007e08ea001f80218007e063a001f847d8007e087e001f80008007e0e76001f839c8007e0e6e001f83b88007e1236001f81b08007e08ce001f81ea8007e121e))))
def a10 : List (Nat × Nat) := [(0,0x1e005), (1,0x3901c20de06d035819e0c105f828012008e02f013803e005), (2,0x7e03cc1de0da06b033c13809002e0138040005), (3,0x7203841bc0da06b034419e0c1050024011c07f02f013803e005), (15,0xeb06f03681ac0d0067824011c05e02700f803e005)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31839d800c60e72003184b4800c612c60031822e800c608b600318018801a60716006981c4801a60b16006983df801a6038e006980cb801a606f2006981bd801a60b120069848b801a6014e00698009801a60032006980d6801a60012006980808069a008f07450023c000c008f099d0023c010c008f00d50023c00a4008f06d30023c11c4008f07350023c23ec008f06830023c1d1c008f06ff0023c1cec008f07390023c1cbc008f07f70023c1e14008f04c10023c196c008f07210023c1974008f087f0023c23b4008f071d0023c19b4008f07150023c19d4008f067d0023c1a14008f068b0023c1a4c008f069b0023c1a8c008f06ab0023c1acc008f06b90023c218c008f08b30023c1b2c008f06d70023c1b7c008f00470034c00dc00d306e70034c255400d306ed0034c1bdc00d307070034c24e400d3070b0034c1c2400d307130034c05b400d3018d0034c015c00d304730034c10c400d301a50034c039c00d301ab0034c022c115d0057839b8015e13be0057806a8015e08e2005784b48015e12c6005780038015e08b6005783df8015e06f2005781bd8015e09860057848b8015e0392005780078015e034a005780de8046a008f07450023c000c008f099d0023c010c008f00d50023c00a4008f06d30023c1cd4008f08fb0023c1a0c008f072f0023c1fdc008f07850023c196c008f065d0023c23b4008f066d0023c19d4008f067d0023c1a14008f068b0023c1a4c008f069b0023c1a8c008f06ab0023c1acc008f06b90023c218c008f08b30023c1b2c008f06d70023c1304008f04710023c1d1c008f06ff0023c0004008f073b0023c1ce4008f074b0023c1b74008f06e30023c1bac008f06f70023c1c1c008f09390023c1c2c008f07090023c1c4c008f016d0023c0104008f04730023c10c4008f042d0023c039c008f04c50023c044c008f01970023c0024008f01ab00d3401060e6e0041800180106133a004180218010601aa004180148010613be00418238801060e7a0041839c8010612d2004184b18010608ba0041822d801060062004181c580106071200418262801060f7e004180e380106032e004181bc8010606f6004180d38010609860041848b80106035a004180538004a0063099d0018c23dc0063001d0016400a608e200298230800a6133a0029821f800a600020029839b800a6116a00298330800a60e760029839c800a60e66002983f4800a612fe00298002800a60cca00298239800a608620029822c800a60cce002984b3800a6001200298336800a602ca0029801c800a603560029833a800a6034e0029801a800a60066002980d2800a60cfa002983b5800a60ebe00368001c1cd4000708fb0001c1a0c0007099d0001c1d14000707370001c1cbc0007047d0001c25ec000708670001c2244000704790001c11ec000704750001c0cb40007031d0001c0cac0007065b0001c1974000708ed0001c19b4000706750001c19f4000706850001c1a2c000706930001c1a6c000706a30001c1aac000706b30001c1ae4000708630001c22cc000706cb0001c000c005303410014c0d5c005300050014c1b4c005307bf0014c21cc005300290018c2384006304270018c25a40063045d0018c0e24006308f70018c00b40063001d0018c006c006309490018c23cc006302ef049f400b60086002d821f800b60002002d839e800b60e76002d839c800b6004a002d8015800b6007a002d8005800b601b600348014c11f4005308670014c11ec005300030014c0d04005300050014c1cbc005304790014c0cb40053065b0014c1974005308ed0014c19b4005306750014c19f40053099d0014c25ec005308910014c11d4005300430014c0cac005308fb0014c10fc005300010014c1cec005307390014c1cdc005300d50014c00a4005b08330016c1fd4005b085f0016c2184005b08750016c1e6c005b02090016c1e74005b090f0016c01f4005b000b0016c00e4005b00330016c00d4005b075d0016c00dc005b09430016c0084005b02fd0016c0b3c11e500298238800a60e6a0029847d800a60d0600298397800a608fa00298433800a608f20029823d800a6065a0029832d800a60cba00298476800a60cda0029833a800a60cfa00298342800a60d1600298349800a60d3600298351800a60d5600298359800a60d7200298431800a6116600298365800a60e8a00298369800a60dae00298439800a60e6e0029818e800a60f7e00298195800a612f600298448800a608ea00298230800a6133a002983a3800a60dfe00298000800a60e760029839c800a60ee200298416800a60fee002984a4800a60982002983a5800a60dba00298469800a60dc6002983bb800a60eea00298375800a60dee00298383800a60e1600298389800a6000e00298498800a608e600298218800a6034a00298073800a60356002980458002a000f04710003c1cf4000f073b0003c1174000f03870003c0e24000f04c50003c23dc000f00c30003c071c000f00230003c06bc034900058230800160ff2000583fd80ed20007099d0001c25ec000708910001c11d4000700430001c11f4000708670001c11e40007047b0001c0cac0007031d0001c23ec000707370001c000c000b08e10002c109c000b098d0002c25a4000b09df0002c1efc000b045d0002c0e1c000b03890002c1f54000b03610002c0f44000b000504194000e0006000783978001e08fa000784338001e08f20007823d8001e065a0007832d8001e0cba000784768001e0cda0007833a8001e0cfa000784ce8001e12f6000784488001e08ea000780218001e06560007847d8001e087e000780008001e0e760007839c8001e08e20007806a8001e000e0029800f800a610660029842f800a610c200298014800b6006e002d83ae800b6129e002d8019800b600fa002d801c8002a0053099d0014c25ec005308910014c11d4005300430014c10fc005300010014c1cec005307390014c1d2c005309430014c00d4005300390014c06c40053000b0014c01f4126d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6d30018c11c4006307350018c23ec006306830018c22c4006306fb0018c0004006307370018c22d4006306610018c1cec006307390018c1ccc006300470018c1fd4006306650018c199c0063066d0018c19d40063067d0018c1a140063068b0018c1a4c006300310036c00dc00db06e70036c1bc400db06e10036c1b6c00db06cd0036c23d400db08650036c1aec00db06b50036c1ab400db06a50036c1a7c00db006d003fc11cc00ff0431003fc10bc00ff0581003fc162400ff0113003fc059400ff0189003fc002400ff01ab00d2401b6133a006d8021801b601aa006d8034801b60e6e006d84ef801b60e7a006d839c801b612d2006d84b1801b608b6006d8036801fe0f7e007f81bc801fe06f6007f82c4801fe122e007f80c4801fe001e007f8053801fe0026007f808e8046a00db045d0036c23ec00db099d0036c1cf400db073b0036c1ce400db03870036c0e2400db058b0036c23dc00db00c30036c008c00db002b0036c22bc00db044b0036c01f400db008b0036c24ac00db091d034c401a6087e00698000801a60e760069839c801a601fe006983ae801a600120069801c800ca006308610018c217c006300d50018c2674006300430018c000c0063043f0018c00040063073b0018c1ce4006300310034c0c1400d304310034c250c00d305810034c00d400d301130034c00e400110031839b800c60006003184ce800c600860031806a800c60052003184ef800c608e200318000800c60e7a) (ReplayFast.packedGroup 0 0x6307450018c000c0063099d0018c010c006300d50018c00a40063))))
def a11 : List (Nat × Nat) := [(1,0xe407083781b40d6067830414009002f013803e005), (2,0xe106f03541a00a0), (3,0x1c20dd06d035819a09303f81d80dc05e02080f8040005), (20,0x3841bc0da06b03541820a004801fc0bc04f01f008003e005), (22,0x30413809002f017008201f00e8068022005), (24,0x3981c80e106f03681ac0cf060828012007f02f010403e005), (32,0x2000e407083781b40d6067830414009304801fc0dc05e02d810403e005), (43,0x8003901c20de06d03581a80cf050024c0fe07603701780ae046020808003e005), (52,0x33c12005e02b813c08e03e010007c022005)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x709002bc209c0e21004782258011e010e004780418011e0116004782578011e09620047825f8011e0862004781f28011e07ce004781dd8011e078208328018c2384006300d50018c2674006300430018c10fc006300010018c1cec006307390018c1fa40063055f0018c2704006304730018c10c40063042d0018c10bc006309670018c158c006305610018c044c0063008b0018c0594006300090018c00e4006301790018c06ac006300350018c00cc006301750018c05dc006301a70018c0694006301510018c056c0063076b0018c1d7c11a90019800180066072a001984708006601aa001984ce800660086001981b28006611f600198000800660e760019839c800660e6e001983978006608fa001984338006608f20019823d80066065a0019818e8006606a20019832d800660cba00198476800660cda0019833a800660cfa0019800c800c60fce003183fa800c610be00318430800c60f7e0031843a800c6005a0031801c800c6001600318045800c60052003182188259a005b043f0016c0004005b00350016c00cc005b002d0018c1d74006d002d821d800b6003a002d84a1800b611ee002d817e800b60712002d80f88092a0053044b0495400660e6a0019847d800660d06001983978006608fa001984338006608f20019823d80066065a0019832d800660cba00198476800660cda0019833a800660cfa00198342800660d1600198349800660d3600198351800660d5600198359800660d720019843180066116600198365800660006001981a88006606a60019819580066063a001981ca8006611c20019806a80066133a001980218006606ca001983a3800660dfe0019821f800660002001983a2800660e760019839c800660e6e00198419800660ee20019800c800a60da6002983df800a60fee00298439800a60dae00298260800a6129200298390800a60e960029843f800a60dba00298469800a60dc6002983bb800a60eea00298375800a60dee00298383800a60e1600298389800a60e3e00298014800b60016002d801c800b60356002d801a800b60ed601a28014c01f40053008b0014c248c09650019839a8006611f600198341800660e5e0019823e8006610ce0019823c8006608f600198196800660cb60019832e8006611da00198336800660cea0019833e800660d0a00198345800660d260019834d800660d4600198355800660d660019835c8006610c600198459800660d96001983a080066063a0019835e800660d7e001981958006611c2001984ce8006600020019839d800660e72001983f4800660abe001984e08006613360019823980066060a0019818b8006608620019821680066085e001983a5800661276001984b3800660ac6001982b08006611a60019803e8006602ce001980cb80066030e0019800580066035601a88001c000c003300190014c11d4005304810014c11e4005300f5023d400660006001984ce80066087e00198000800660e7a0019839d800660e720019839b800660086001980148006611c20019821380066131a001984b48006613be0019822e8006612c60019800c800b60f7e002d81c3800b60712002d83ee800b611ee002d8016800c6003600318479800c605de00318020800c60fee003180188011e0f0a004783c38011e098a004781af8011e0416004780618011e082e004784a58011e00460047841f8011e0056004784578011e0896004780458011e12ba04be8020c21740083085f020d400c605de0031847b800c611f6003184ce800c60e7a0031839d800c60e72003183fb800c6098a00318061800c6004600318015800c6115e0031803e800c6010e00318259800c6095e00318504800c611a2094a800cc116c00330737000cc277c003308e1000cc26740033073d000cc1cec00330739000cc1f2c00330379000cc0dec00330917000cc00c40033085d000cc217c00330589000cc107c003300a7000cc0f6c00330013000cc243c003300190020c01f4115d0031848b800c611f6003184ce800c60e7a0031839d800c60e72003183fb800c6098600318053800c600260031800c800c6115e00318225800c600fa00318045800c609660031825f800c6141203e48014c2674005300430014c000c005307350014c23ec005306830014c1d1c005306ff0014c0004005307450014c1cec005307390014c1cbc005304710014c0354005300290018c1b4c006300310020c209c008308290020c1fdc008307850020c13040083065b0020c1c840083065d0020c21fc008308ed0020c1c740083066d0020c19d40083067d0020c1a140083068b0020c1a4c0083069b0020c1a8c008306ab0020c1acc008306b90020c218c008308b30020c1b2c008306d70020c1b7c008300410023c00dc008f06e70023c01a4008f06ed0023c1bdc008f07070023c1c2c008f07130023c1c5c008f07110023c05a4008f0047002bc11cc00af0431002bc10b400af00e7002bc131400af0113002bc223400af0009002bc06ac034d0047839b8011e13be0047806a8011e087e004780008011e0e7a0047839c8011e12c60047802b8011e08b6004783af8011e0312004780198011e09860047801d8011e06fa0047800a8245a008307450020c000c0083099d0020c010c008300d50020c00a4008306d30020c1cd4008308fb0020c1a0c0083072f0020c00c4008308290020c1fdc008307850020c196c0083065d0020c23b40083066d0020c19d40083067d0020c1a140083068b0020c1a4c0083069b0020c1a8c008306ab0020c1acc008306b90020c218c008308b30020c1b2c008306d70020c1304008307210020c21fc0083071d0020c209c008304710020c1d1c008306ff0020c1d2c008306dd0020c1b8c008306eb0020c1bdc008307070020c1c2c008307130020c1c5c0083071b0020c1c44008307230020c05a4008301990020c1c9c008300410023c220c008f04730023c10c4008f042d0023c1ca4008f01a70023c039c008f015b0023c0714008f01130023c022c02ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x47806a8011e133a004780218011e0e6a0047847d8011e0d06004783a38011e0dfe0047821f8011e00020047839d8011e0e72004783978011e0fee004783c28011e0f4a004783d38011e09820047832d8011e0e420047832e8011e10fe004784768011e0e3a004783368011e0cea0047833e8011e0d0a004783458011e0d260047834d8011e0d46004783558011e0d660047835c8011e10c6004784598011e0d960047836b8011e0dbe004780238015e00160057801c8015e03560057801a8015e00660057802b801a60dce0069801b801a60dda00698008801a6001e006983af801a60dee00698486801a6122e00698383801a6127200698164801a60e1600698119801a60e2e006981be801a60986006980e4801a6113e006980d2801a60efa006980b6801a60e220069841381c2200af0745002bc1b4c00af0735002bc23ec00af0683002bc1cbc00af07f7002bc1e1400af065b002bc197400af08ed002bc19b400af0675002bc19f400af0685002bc1a2c00af0693002bc1a6c00af06a3002bc1aac00af06b3002bc1ae400af0863002bc22cc00af06cb002bc1b5c00af04c1002bc1c8400af087f002bc1c7400af07a9002bc1e9400af08e1002bc035400af074b002bc007400af0021002bc1dac00af06dd002bc23dc00af08f3002bc1b8c00af02db002bc1bac00af024d002bc1bdc00af038b002bc1c1c00af0939002bc131400af070b002bc071c00af0717002bc069c00af016d002bc05a400af) (ReplayFast.packedGroup 0 0x4783a28011e0062004783698011e11c2))))
def a12 : List (Nat × Nat) := [(1,0x7203841bc0da06b033c1820a0048017803e005), (12,0xe407083681ac0cf060828012005e027010403e005), (20,0x10007983b81a00cd02080c4022005), (22,0xb7211e07d03841b40d606683041640a0045817808e04101f008003e005), (24,0x1fc0e106d03581aa0d0060828012005e027810403e005), (32,0x2000ff079837817c07e), (35,0x7f03c81dc0e407083681ac0d0060828012005e027810403e005)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a30036c118c00a10057847d8015e0e7e0057839c8015e0e6e005781468015e119e0057814e8015e1346005782218014a0057002b002bc20cc00af03f3002bc09dc00af0417002bc105400af0313002bc0c5c00af02c5002bc0b340549002b8203800ae051a002b820a800ae0832002b8186800ae062e002b816a800ae057a02a48014c1cdc005308b50014c1984005307330014c1fa4005306650014c199c0053066d0014c19d40053067d0014c10fc005300010014c00cc005300350014c10dc005300470014c00dc005300110014c003c0053090d0014c245c005302c904934007e1196001f821f8007e0002001f80e68007e01aa001f80a18007e117e001f80198007e006a001f83b18007e0eb200368005c0064001704750005c000c001708cb0005c1cd4001708fb0005c1a0c0017099d0005c010c0017043f0005c0004001707450005c1cec001707390005c1cdc0017072f0005c11f4001708670005c11e40017047b0005c0cb40017032b0005c196c0017065d0005c23b40017066d0005c19d40017067d0005c1a140017068b0005c1a4c0017069b0005c1a8c001706ab0005c1acc001706b90005c218c001708b30005c1b2c0017001f0005c1b4c001708730005c00a4001703a90005c0d4c001703510005c11c4001700570005c002c005700390015c00ac00db085f0036c218400db006d003ac115c00eb00d1003ac031c00eb090f003ac253411e50057823e8015e10ce0057823c8015e08f6005781958015e065a0057800c8015e08ea005780218015e11f60057803e8015e121e005784a78015e05f2005783ae8015e124206dc8014c11f4005308670014c1cd4005308fb0014c1a0c0053072f0014c11e40053047b0014c0cb40053065b0014c1974005308ed0014c19b4005306750014c19f4005306850014c1a2c005306930014c1a6c005306a30014c1aac005306b30014c1ae4005308630014c1d140053001f0014c1b4c005308730014c1cdc0053031d0014c1efc005308b30014c1b2c0053032b0014c0064005304750014c000c005308cb0014c2674005300430014c015c005300390014c051c005301ab0014c00ac0053085f0014c218400530029003ac01b400eb0457003ac034400eb093f003ac0f6c121d006d821f801b60002006d801a801b60066006d83ae801b6006e006d8010801b61286006d8177823ca005308610014c217c005307f50014c1cbc0053065b0014c1974005308ed0014c19b4005306750014c19f40053047d0014c219c005304790014c232c005300430014c10fc005300010014c2384005301cd0014c0354005300350014c00cc0053043b0014c1d74005300370014c0074005307630014c1dac005309430014c22e4005309350014c0bf4005303010014c0c14005304590014c119c00530029047f400ae0356002b801c800ae0056006d823e801b610ce006d823c801b611f6006d821f801b60002006d84a4801b61066006d83fb801b60e96006d83a7801b60ee2006d83d4801b611a6006d83bb801b60eea006d8018801b611c2006d8034801b6006a006d84ac801b608ae006d8063801b611ee006d849e801b605b608f28034c1fdc00d307a90034c007400d300210034c23dc00d308f30034c0bbc00d302db049e4015e08fa005784338015e08f20057823d8015e0656005781968015e11f6005784ce8015e00320057823a8015e00020057839d8015e0e720057839b8015e0016005780048015e08960057803e8015e0106005780458015e08b2005784878015e12ca005784948015e0692005781048015e10ea005783d48015e0f56005783fa8015e09620057825f8015e1066005781e08015e0ee2005781428015e07ce005781df8015e060a005781868015e0856005782128015e08de005782078015e08a602d6800fc1cd4003f08fb000fc1a0c003f072f000fc11f4003f0867000fc11e4003f047b000fc0cb4003f065b000fc1974003f08ed000fc19b4003f0675000fc19f4003f0685000fc1a2c003f0693000fc1a6c003f06a3000fc1aac003f06b3000fc1ae4003f0863000fc22cc003f06cb000fc1d04003f031d000fc1af4003f06bf000fc0cac003f0019000fc11d4003f0003000fc232c003f099d000fc010c003f043f000fc0004003f073b000fc1ce4003f07e7000fc1fa4003f055f000fc266c003f0833000fc011c003f0057000fc002c003f001f0034c112c00d3007d0034c0ea400d303530034c239400d302f9049d4015e11f60057823e8015e10ce0057823c8015e08f6005781968015e0e6e0057843a8015e06560057800c8015e08ea0057821f8015e0002005780158015e00720057801a8015e12b20057822b8015e01a20057847b8015e11ca0057810482422008f043b0023c0074008f00210023c255c11e500318238800c6039a0031806a80692003f08fb000fc11f4003f0867000fc11e4003f047b000fc0cb4003f0737000fc21d4003f0019000fc11d4003f099d000fc010c003f0001000fc1cec003f0739000fc002c003f0009000fc01f4003f00db000fc1164003f08e5000fc0824003d001982408006611220019823c8006608f60019807a825ea00070003000cc0e54003308e1000cc0d940033099d000cc10fc00330001000cc1cdc003308b5000cc19840033073b000cc1ce400330733000cc010c003300d5000cc00640063035b0018c00c4008f0047002bc1fd400af085d002bc217c00af0861002bc199400af0667002bc19b400af0675002bc19f400af00570034c002c00d300390034c01d400d300350034c00cc00d304370034c01a400db00370036c004400db000f0036c243400db09170036c0b2400db02c10036c0b0c00db04430036c244400db02f10036c05cc00dd0069821d801a601aa00698000801a60042006984a1801a611e60069817e801a6059e00698175801a6088a00698487801a602e60070802bc1fd400af0737002bc112c00af0087002bc022c00af051f002bc259c00af0431002bc0f9400af0029002bc0ef40f7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x66d003ac19d400eb067d003ac20cc00eb0069003ac00dc00eb0011003ac1d6400eb090d003ac050400eb02f5003ac11cc00eb01d1003ac01840989006d839b801b6116a006d8330801b60e66006d8397801b60cce006d8476801b60cca006d832e801b60f0a065a802bc23ec00af0019002bc11d400af0737002bc22d400af0661002bc1cfc00af0739002bc1ccc00af07e7002bc1fa400af0665002bc199c00af066d002bc19d400af067d002bc007c00af08e1002bc00a400af0457002bc036400af00db002bc034400af00c7002bc033400af052d002bc23cc00af090d002bc282400af002b002bc0d7400af0355002bc015c00db08330036c1dbc00db03f30036c09dc00db08d10036c0edc00db) (ReplayFast.packedGroup 2 0xff07ab003fc1d8c00ff0021003fc250c00ff08b9003fc23cc00ff0401003fc07440989007d8036801f60cda007d833a801f60cfa007d817a801f605de007d8486801f611e6007d8008801f600420036803ac1fdc00eb08cb003ac23ec00eb0019003ac11dc00eb0475003ac01b400eb))))
def a13 : List (Nat × Nat) := [(1,0x7203841b40d6067830414009002f010403e005), (5,0x3901b40d6067830414009002f013803e005), (12,0xe0036819e005), (15,0x5b90b004781c00da06b01fc0bc050020808003e005), (20,0x4781b40d606a830414005e01f008003e005), (21,0x7f83c81dc0e406f030417c0bb05b82bc14407e02080e806c02e), (24,0xbf01fc0ec06e030817808201f), (35,0xda06b03541820a002d807c036005), (43,0x16009404781c80e006d03581aa0cf06082800bc050027808003e005), (52,0x3fc1e40e606d03581a80c102d807c036005), (54,0xaf8005), (58,0x2c00ff07903981c80e006f03681ac0d406781780a002000f806c02e005), (62,0xff06d03581820bf00f806c02e005), (63,0xb003fc1b40d606082f812606102f016c0a0041010007c036005)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4380008010e0fee004384198010e1292004383d28010e0f52004382608010e0ee2004383a58010e11a6004383bb8010e0eea004384cc8010e03620043801a8010e003a004380108010e11ee004384798010e03ea0043816d809420073047d001cc219c00730479001cc11ec0073032b001cc0cb400730009001cc000c007308fb001cc006400730477001cc11d400730737001cc1f9c007307e9001cc20cc00730875001cc080c007300390021c115c008700d10021c14b4008702ad0483400e600da00398336800e60cea0039833e800e60e6a0039847d800e60d0600398342800e60d16003983a0800e608fa00398433800e608f20039823d800e6063a0039835e800e60e86003983dc800e60d86003983a3800e600120039837f800e611620039837d800e60fce003984db800e60db200398368800e60d8e00398360800e610ca0039835d800e60d6a00398356800e60d4a0039834e800e60d2e00398349800e60d3600398351800e60d5600398359800e60d7200398431800e60d7e00398459800e60d96003982af800e60656003984cd800e60e9600398419800e60ee200398469800e60eea003983bd800e60ee600398001800e6065a0039839b800e60fd20039843a800e604060039800c800e608ee00398023800e6000e00398465800e608ea00398000800e600520039801e800e600ee003980bf800e612b2003984e1800e605fa00398186800e606120039849d800e60892003984ca801ba005b00d50016c00c4005b01b100144001e08fa000784338001e08f20007823d8001e06560007818e8001e0012000780368001e0cda0007833a8001e0cfa0007839a8001e11f6000783418001e0d0a000783458001e0d260007834d8001e0d46000783558001e0d660007835c8001e10c60007800c8001e08ee0007823a8001e0e8a0007839b8001e08c2000780058001e0da6000783df8001e10e600078003800b608e2002d8213800b6072a002d8498800b608ba002d81c4800b611ee002d8016800e6003e0039822b800e601a200398063800e6019a00398020800e6121e0039803e823ca005b04710016c01b4005b066d0016c19d4005b067d0016c1cd4005b08fb0016c1a0c005b06850016c1a2c005b06930016c1a6c005b06a30016c1aac005b06b30016c1ae4005b08630016c22cc005b06cb0016c0074005b001b0016c2524005b08f30016c0bbc0081001f821f8007e0002001f839e8007e0e76001f801a8007e007a00248003c1cdc000f00090003c11f4000f08670003c11e4000f047b0003c0c74000f000b0003c1efc000f00030003c0dac000f032b0003c0cb4000f04350003c23ec000f00190003c11dc000f04750003c01b4000f066d0003c19d4000f067d0003c0004000f08e10003c0354000f0007000fc1fd4003f085d000fc217c003f0861000fc21d4003f01ef000fc00b4003f0203000fc01dc003f0219000fc112c003f0301000fc0c3c003f02ad000fc0ad4003f02b3000fc243c003f0581000fc268c003f0167000fc264c00dd000784708001e01aa0007823e8001e10ce000780368001e0cda0007833a8001e0cfa0007839a8001e11f6000783418001e0d0a000783458001e0d260007834d8001e0d46000783558001e0d660007835c8001e10c6000783a28001e0da6000784398001e08f2000780048001e1166000783658001e087e000780008001e0fee000784198001e1292000783d28001e0f52000782608001e0ee2000783a58001e11a6000783bb8001e0eea000780038007e003e0039821e800e6003a0039801a800e6007a003980d8800e612e601a2800fc23dc003f01f501274002e0012000b80018002e06d6000b80368002e0cda000b833a8002e0cfa000b839a8002e11f6000b83418002e0d0a000b83458002e0d26000b834d8002e0d46000b83558002e0d66000b835c8002e10c6000b83a08002e08fa000b84338002e08f2000b823d8002e063a000b835e8002e0d7e000b81958002e065a000b821a8002e1166000b83658002e0032000b823b8002e08ea000b839b8002e0fce000b83f48002e0abe000b84cd8002e000a000b84e08002e1066000b843a8002e0e96000b81ca8002e06a6000b81a38002e06a2000b81828002e062e000b83b88002e11c2000b810c8002e1276000b84698002e01aa000b80b78002e0eee098e8004c207c13910003800c8000e08ea000384ce8000e00860003847d8000e08ee000380368000e0cda0003833a8000e0cfa000380008000e0e760003839c8000e0e6e0003800180026001600098465800260222000980048007e0072001f802a8007e028e001f802b8007e003e00758470801d600ea007f822b801fe01a2007f8063801fe019a007f8487801fe11e6007f8486801fe07b6007f803e801fe10ba007f842f801fe10c2007f849f801fe083a007f81ae801fe0626007f84a6801fe03c6007f83c880b1200fb090d003ec1fdc00fb094b003ec1e9c00fb07ab003ec0fcc00fb0277015f401d600320075823a801d600da00758336801d60cea0075833e801d6003e00758470801d611960075823b801d6087e00758000801d600660075801a801d600fa0075803a801fe06b6007f803f8020e0fee0083842e8020e10be008384308020e083a008384a18020e08e60083801b8020e0eb208be803fc01f400ff0437003fc232c00ff006d003fc19b400ff0675003fc19f400ff07ab003fc01fc010700370041c00440107000f0041c1d640107090d0041c245c010701410041c0b24010701d50041c078c010703ef0261401d600320075823b801d611c20075803e801d6119600758036801d60cda0075833a801d60cfa0075803a8020e10be008384308020e0082008384a18020e08e60083801b8020e0eb208be803ac006400eb0477003ac238400eb007d003ac232c00eb0475003ac01b400eb066d003ac19d400eb067d003ac1fdc00eb00750041c0f5c0107007f0041c00dc010700110041c1d640107090d0041c0504010703f30041c11cc082d) (ReplayFast.packedGroup 4 0x780218001e08fa000784338001e00da000783368001e0cea0007833e8001e0e6a0007847d8001e0d06000783428001e0d16000783498001e0d36000783518001e0d56000783598001e0d72000784318001e0e8a0007801c8001e0da6000784398001e0e6e000780048001e08f20007823d8001e063a000783df8001e000e005584658015606560055800180156086a00558459801560d960055800c8015608ee0055823a80156087e00558000801560fee00558419801561292005583d2801560f5200558260801560ee2005583a58015600d20055846980156006a005583bd801560eea0055801e8015600ee005584ac8015611ee005580fa8015604a2005584858015605c6005584e38015609620055810380156121e0055803d801ba008707370021c00240087047d0021c219c008704790021c11ec0087031d0021c00e4008707bf0021c000c008709cb0021c001c008708cb0021c0cac0087032d0021c10d4008708fb0021c0064008704770021c11d40087043f0021c0ea400870043002ac1fd400ab082d002ac21d400ab0335002ac07bc00ab0203002ac086400ab0361002ac0ab400ab02b5002ac119c07c10043823e8010e10ce004380368010e0cda0043833a8010e0cfa0043839a8010e11f6004383418010e0d0a004383458010e0d260043834d8010e0d46004383558010e0d660043835c8010e10c6004383a28010e0da6004384398010e08f2004380048010e1166004383658010e087e))
def a14 : List (Nat × Nat) := [(1,0xe406d035819e0a0048017803e005), (3,0x3c81b40d606782800bc04e01f008003e005), (4,0x7283681ac005), (5,0x1c20da06b035419e0a002f013803e005), (15,0x9c02f017007c02000f8074034005), (22,0x1b40d606a830414007f03b01b80c205e020808003e005), (28,0x1b40d606a833c14005e027008003e005), (33,0x3f81b40d606782800bc04e01f008003e005), (62,0x1fe0f206d03581a80be05d82bc06c005)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84f0041c2164010705630041c23cc010700bb0041c02a4010700570041c243c0107005b0041c148c010702b10041c07cc010702e3014d4015e0892005781568015e040e02a08027c1ffc009f07fd0027c0bf4009f02ff0027c0be4009f02f50027c0bbc009f090f0027c2434009f08f30027c2794009f00110027c013c00af0193002bc025400af053d002bc11340575004380168010e11f6004380048010e0fce004384198010e07a20043800c8010e08ee004380018010e0ff2004383fd8010e0072004384658010e0abe004383908010e10fe0043838e8010e0e2a004380368010e0cda0043833a8010e0cfa0043839a8010e0d06004383428010e0d16004383498010e0d36004383518010e0d56004383598010e0d72004384318010e0e82004383da8010e0d7a0043835f8010e0e86004383dc8010e0d86004383628010e0d9a0043836a8010e0052004380bf8010e029a004380968010e00ee0043801e8010e000e004383a38010e0dfe0043823a8010e087e004383a58010e008e0043836e8010e12b2004383718010e0dd60043837b8010e0e0e004383878010e0e12004380218015e00ae008380b88020e02c6008382968020e0aba008381038020e06da0074802bc1f9c00af055f002bc1c8400af087f002bc1c7400af0715002bc1d1c00af0009002bc1bfc00af006d002bc19b400af0675002bc19f400af0735002bc23ec00af0683002bc1a1400af068b002bc1a4c00af069b002bc1a8c00af06ab002bc1acc00af06b9002bc218c00af0741002bc1ed400af06bd002bc1afc00af0743002bc1ee400af06c3002bc1b1400af06cd002bc1b5400af074b002bc1b7400af06e3002bc1bac00af06f7002bc1c1c00af070f002bc1c2400af08f7002bc20cc00af03d1002bc006400af0477002bc1fe400af07fb002bc00e400af08cb002bc1ffc00af07e9002bc11d400af007f002bc015c010704730041c0c34010704250041c1084010702490041c259c010705630041c07cc0107010f0041c223c0a45007f83f4801fe0032007f823b801fe08ea007f8000801fe06ba007f81a1801fe00ea007f8487801fe00fa007f8225801fe0566007f8037801fe009a09a2803ec243c00fb07e9003ec10d400fb08fb003ec000400fb0737003ec086400fb0217003ec07ac00fb01f3003ec21d400fb0523003ec076c00fb007b003ec268c00fb004d00374015e00320057823a8015e00c20057802b801f60ac6007d83b0801f601f6007d80e8822e200eb0435003ac006400eb0477003ac112400eb02ad003ac0a7c00eb093b003ac1e34042d005781e88015e08e20057820c8015e00c2005782378015e0ac600578097804a2008707e90021c0bf4008702ef0021c270c0087024104a9400e608c2003981b5800e6084e03ae8016c01b4005b066d0016c19d4005b067d0016c1cd4005b08fb0016c1a0c005b06850016c1a2c005b06930016c1a6c005b06a30016c1aac005b06b30016c1ae4005b08630016c1d04005b07b50016c1af4005b06bf0016c1d0c005b07b90016c1b0c005b06c50016c1b34005b06d50016c1b7c005b07e70016c157c005b07210016c21fc005b071d0016c0064005b04770016c00a4005b01b10016c1ff4005b07f90016c001c005b00090016c000c005b07470016c1bfc005b04750016c2384005b00390016c232c005b01cd0016c010c005b08270016c0154005b06e70016c00dc005b06ed0016c1bdc005b07070016c1c2c005b07170016c1c44005b01690016c00b400af01a7002bc11ac00af0189002bc064400af0195002bc158400af090d002bc158c00af02cb002bc10a407ed005583a5801560dba00558371801560dd60055837b801560e0e00558385801560e2e005583888015602d2005580cc8069a008708e10021c0734008707e70021c157c008707210021c21fc0087071d0021c1c540087006d0021c19b4008706750021c19f4008707350021c23ec008706830021c1a140087068b0021c1a4c0087069b0021c1a8c008706ab0021c1acc008706b90021c218c008707410021c1ed4008706bd0021c1afc008707430021c1ee4008706c30021c1b14008706cd0021c1b54008700290021c06c4008707fd0021c1fe4008707470021c0024008706ff0021c010c00ab074b002ac1b7400ab06e3002ac1bac00ab06f7002ac1c1c00ab070f002ac1c2400ab016d002ac00b400ab01a7002ac11ac00ab0187002ac063c00ab0197002ac158400ab090d002ac158c00ab02cb002ac10a407ed004380368010e0cda0043833a8010e0cfa0043839a8010e11f6004383418010e0d0a004383458010e0d260043834d8010e0d46004383558010e0d660043835c8010e10c6004383a08010e0f6a0043835e8010e0d7e004383a18010e0f72004383618010e0d8a004383668010e0daa0043836f8010e0fce004382af8010e0e420043843f8010e0e3a0043838a8010e0e8e004380048010e0dfe004383738010e006e004383768010e0dee004383838010e0e1e004383848010e02da004380c6800b2007308e1001cc1fec007307f9001cc1fa400730019001cc11dc0073006d001cc19b400730675001cc19f400730461001cc0dac007303af001cc11cc00730431001cc10b40073042f001cc259c00730563001cc158400730165001cc069c007301a5001cc065c00730189001b4001e0012000780018001e11f60007800c8001e08ee0007823a8001e0e6e0007823e8001e10ce0007823c8001e08f6000781968001e0072000780038010e08ae004380688010e018e0043806a8010e019a004384878010e11e6004384708010e07b6004381038010e129a007c8003c1cdc000f00090003c11f4000f08670003c11e4000f047b0003c0c74000f00390003c1efc000f00030003c272c000f032d0003c10d4000f08fb0003c0064000f04770003c11d4000f00430003c11c4000f0007002ac1fd400ab085d002ac217c00ab0875002ac07bc00ab0203002ac086400ab0317002ac0c0400ab0041002ac0d9c0839) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7d82b1801f610ea007d842c801f603a2007d8102801f61146007d803e8022608b2008981b680226111e09668042c1fa4010b04730042c1094010b04230042c259c010b05610042c043c010b0121045f4020e11f6008380048020e0fce008384198020e07a2008380438020e00320083823a8020e010600848043c05c4010f01630043c14b4010f055d0043c081c010f036d003a402160ff60085839e802160e760085847b80216004e0085848a8021608aa0085805f80216018600858479802160a46008582b180216080e008581e18104a010708fb0041c0024010707e70041c20cc010703d10041c11c4010700190041c11dc010704750041c01fc010704190041c01840107046f0041c101c0107) (ReplayFast.packedGroup 2 0x7d847d801f60012007d83f3801f61066007d81e8801f6010e007d800c801f608ee007d83fc801f60ff6007d801c801f61196007d8238801f60ffe007d83f4801f6086a007d823a801f60e6e007d847b801f612a6007d8127801f600fe007d8171801f60612007d8173801f603d6007d820c801f60a46))))
def a15 : List (Nat × Nat) := [(3,0xda06b033c14005e027008003e005), (22,0x3f81b40d606a833c14005e01f008003e005), (28,0x7f83841b80d80678304140091), (33,0x7303681ac0d506782800bc05b01f008003e005), (39,0x26c13407f83681ac0d506082fc0ce05702080f803e005), (42,0x74236289942fc0fe075035810007f02f016c09e03e), (43,0x3b819e0c105f02bc154091), (58,0xee07303681ac0d5068033c17c0af050024411c005), (62,0x2e012e08003fc1cc0da06b035419e0be050026812206702780f8038005), (65,0x4e825c11c08003fc1cc0da06b035419e0be05002440ce04f01f0080034005), (66,0x16008083fc1b40d606a83040c205e02b813c040005), (67,0xee07303681ac0d506782f8140091037819c09e005)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f83a28013e0da6004f84588013e0df6004f83778013e0e96004f836e8013e0dca004f836d8013e0d9a004f847a8013e10ca004f835d8013e0d6a004f83568013e0d4a004f834e8013e0d2a004f83478013e0e8e004f837f8013e0d16004f83498013e0d36004f83518013e0d56004f83598013e0d72004f84318013e1166004f83658013e0dae004f83718013e0dd6004f837b8013e0e0e004f83858013e0e26004f83a78013e0032004f823b8013e08ea004f839f8013e0e72004f84e38013e00fe004f801c8013e13d6004f83df8013e0962004f848b8013e0fea004f80f08013e0f9e004f849c8013e0d12004f80398013e0e12004f80408013e0146004f80738013e02a600508012c232c004b00090012c1cf4004b073b0012c1cdc004b09310012c1174004b00470012c009411ed004784658011e07620047822d8011e0e6e004780048011e12620047800c8011e08ea0047839e8011e0e72004780168011e07120047848b8011e0f7e004780098011e06f2004780538011e0986004782c481fda008700190021c11d4008704770021c0c04008702ff0021c0bf4008700290021c0024008700030021c23ec0087043f0021c01b40087066d0021c19d40087067d0021c0004008707370021c00d4008700330021c10ec008704370021c010c008f00370023c0044008f000f0023c2434008f09170023c0ba4008f08f30023c006c008f08f70023c00e4008f02030023c0814008f08750023c1e94008f02510023c083404690043821b8010e08760043800c8010e08ea0043823b8010e06020043817f8010e05fa004380048010e11f60043839b8010e00420043800e8010e11e60043847b8010e05d2004384868010e001a0043848b8010e0072004381018010e040a0043843a8010e0f4a004381288010e041a0234801cc272c00730435001cc271c00730217001cc077c0f7d002d81d8800b61262002d81bd800b6071207be8014c001c005300090014c000c005304350014c1d1c005306ff0014c01b40053066d0014c19d40053067d0014c1cd4005308fb0014c1a0c005306850014c1a2c005306930014c1a6c005306a30014c1aac005306b30014c1ae4005308630014c0064005304770014c11d4005300010014c1d0c005307410014c1cf4005307390014c1cdc005307b50014c1ee4005307e70014c1fa4005307f90014c1fec0053055f0014c00a4005b06bd0016c1b0c005b07210016c00ec005b00770016c0234005b011f0016c0534005b06bf0016c1b14005b087f0016c1b34005b071d0016c1b54005b06df0016c00b400730471001cc00e4008708cb0021c010c008f08270023c0f5c008f004f0023c011c00eb06e7003ac00dc00eb06ed003ac021400eb06f7003ac1c1c00eb070b003ac1c5c00eb0711003ac01d4010704170041c0d74010703430041c020c010f090f0043c05ac010f005d0043c148c010f02b10043c0864010f02170043c07b4010f08750043c0764010f09170043c003c010f0123000a4020e086a008382248020e055a008381508020e11b60083810c8020e0f320874803ac232c00eb0019003ac11d400eb046b003ac0fcc00eb03eb003ac243400eb0561003ac004400eb01d5003ac048400eb0141003ac03fc02350047800c8011e08ea0047823b8011e0052004780468011e005a004780278011e0086004784138011e0012004780018011e0ff2004783fd8011e0072004784658011e00da004783368011e0cea0047833e8011e0e6a0047847d8011e0d06004783428011e0d16004783498011e0d36004783518011e0d56004783598011e0d72004784318011e0e82004783da8011e0d7a0047835f8011e0e86004783dc8011e0d86004783628011e0d9a0047836a8011e0fce004782af8011e0e420047843f8011e0e3a004780bf8011e025a0047803b8011e007a004783ff8011e0fd2004780038011e0e8e0047837f8011e087e004783a58011e008e0075836e801d612b200758371801d611ee00758375801d60dee00758383801d60e160075838b801d60e220075807c801d600ea008380418021e08e6008781868021e084a008782108021e0492008784b38021e0ac6008780f98021e021e008780b08021e111e05228041c0f5c010704710041c0064010704770041c11d4010700010041c10640107041d0041c0d74010703430041c21240107007d0041c243c0107007f0041c05ac0107005d0291401fe086a007f8158801fe03e60218802ec017400ff007b0038401f60892007d815680a7a00eb08f7003ac1fa400eb046f003ac04a400eb012f003ac158c00eb02e7003ac100400eb0953003ac270c0481004f83ff8013e0ffa004f83f48013e0fce004f847d8013e05fa004f817f8013e05ea004f81778013e121a004f84798013e13ca004f829e8013e0576004f822680ada008700190021c11dc008700090021c000c008707f90021c1fec0087002d0021c00e4008708cb0021c11c40087006d0021c19b4008706750021c19f4008707350021c23ec008706830021c1a140087068b0021c1a4c0087069b0021c1a8c008706ab0021c1acc008706b90021c218c008707410021c1ed4008706bd0021c1afc008707430021c1ee4008706c30021c1b14008706cd0021c1b54008706df0021c1f9c0087055f0021c1c840087087f0021c1c74008707150021c00a40087017f0021c0534008700b30021c02640087008d0021c01dc0087003d0021c001c008704350021c1d1c008706ff0021c11d4008700010021c20cc008703d10021c010c009f06e70027c00dc009f06ed0027c1bdc009f07070027c1c3c009f07090027c013c00eb0087003ac021400eb0083003ac10ec00eb007d003ac10f400eb001b003ac23cc00eb0407003ac106400eb035d003ac0d0c00eb0075003fc243c00ff0089003fc0b4400ff0445003fc01fc011700710045c112c04310089821e802260e7a0089839d8022608aa0089816e802260046008980998158a00ff073b003fc1cdc00ff0291003fc0a2403f5) (ReplayFast.packedGroup 3 0x7370041c0734010700750041c081c010702030041c08140107090f0041c21d4010701730041c1fd4010709990041c069c010709390041c0674010707090041c23cc0107018f0041c0ba4121900758470801d60e6e00758004801d613960075821a801d611f60075810c801d6009e007584f5801d608ce007583d4801d60f56007583fa801d6034e00758419801d608de007580ce801d610ae00758167823ca00a308e10028c1cf400a3073b0028c23dc00a300270028c25cc00a309150028c039400a301a70028c23cc00a301730028c0bac121d004f821a8013e0e6e004f80048013e1396004f810b8013e0432004f80368013e0cda004f833a8013e0cfa004f839a8013e11f6004f83418013e0d0a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6750041c19f4010707350041c23ec010706830041c1a140107068b0041c1a4c0107069b0041c1a8c010706ab0041c1acc010706b90041c218c010708b30041c1b2c010707450041c1b4c010706d70041c1d2c010706dd0041c1b8c010706eb0041c1bdc0107074f0041c0064010704750041c11dc010703050041c0c04010702fd0041c23840107) (ReplayFast.packedGroup 0 0x107006d0041c19b40107))))
def a16 : List (Nat × Nat) := [(18,0x23811808003781b40d606a034019e0a00300080034005), (20,0x1b40d606a833c14005e01f008003e005), (22,0x8003901c20de06a034019e0a004e8264108060), (28,0x1c80d406782c014009d04c824411c084), (33,0x4781b40d606782fc14005e01f008003e005), (35,0x11808003781b40d606a034019e0a004e8180040005), (39,0x4a02000ee07303681ac0d406782c014009d04882380b6005), (40,0xbf04701fc0da06b030417e09c02f016c09e04101f0080034005), (46,0x12e05701b80d604101f00bc05a00e), (58,0xbf04a02000fe07303681ac0d406782f01600a004e824411c08002f016c07c005), (62,0x3b81820be057829812208e), (63,0x3401820ad050027412208e), (65,0x2fc12807f03981b40d606a033c17e0a004e82440c205e02d813c07c005)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x518352801460d3a0051834a801460d1e00518345801460d2e00518349801460d3600518351801460d5600518359801460d720051843180146116600518365801460dae00518371801460dd60051837b801460e9e00518470801460e6e005184e580146086a0051800c8014608ee0051823a801460e7e0051839c8014600a2005382398014e061a005381898014e062e005380418014e010a0053810c8014e042e005384e38014e00fe0053848b8014e13d6005383df8014e0d22005383fa8014e03c20053849c8014e0d12005383848014e0102005380518014e02da00538029801d60ef201a48028c06c400a300770028c00f400a3003b0028c01b400a3066d0028c19d400a3067d0028c1cd400a308fb0028c1a0c00a306850028c1d1400a306d30028c002400a308b10028c1bec00a306ef0028c1d2c00a306dd0028c1b9400a306db0028c1b3400a308f50028c219400a306bb0028c1ad400a306ad0028c1a9400a3069d0028c1a5400a3068f0028c1a2c00a306930028c1a6c00a306a30028c1aac00a306b30028c1ae400a308630028c22cc00a306cb0028c1b5c00a306e30028c1bac00a306f70028c1d3c00a308e10028c1cdc00a309cb0028c006400a304770028c11d400a300010028c014400eb0025003ac073400eb0083003ac01d40113044b0044c0c3c011302ad0044c0acc0113090f0044c1a24011301730044c26640113006f0044c11ac0113004d0044c264c011307090044c21841271008384708020e11f60083800c8020e08ee0083839b8020e040e008381018020e040a008384878020e10ea008380b98020e0f52008383d58020e034e008382378020e032e008380ce8020e098a008384798020e05ce02d2803ac06c400eb0059003ac238400eb0019003ac11dc00eb00750041c013c010702db0041c119c010708f30041c0674034d0051803b8014600b200518036801460cda0051833a801460cfa0051839a8014611f600518341801460d0a005183a2801460da6005180048014611620051837d801460dde005183a5801460dba00518372801460db6005183668014611ea00518432801460d760051835a801460d5a00518352801460d3a0051834a801460d1e00518345801460d2e005183a3801460dfe00518349801460d3600518351801460d5600518359801460d720051843180146116600518365801460dae00518371801460dd60051837b801460e0e005183a7801460e6e005184e58014600320051823b8014608ea005180008014606ba005181ad8014600fe00518027801460d220051822580146055a0051815980146121e005183448014602e60051802e8014600de00518026801460e12005183878014612720051843e80146105a0710800ac2384002b0029000ac001c002b0019000ac11dc002b0475000ac01b4002b066d000ac19d4002b067d000ac0bfc002b0043000ac00ec002b003d000ac06c4002b0083000ac20a4002b07f7000ac1e94002b07a7000ac0224002b08f7000ac0144002b001b000ac0074002b08f3000ac00dc002b02e9000ac0bac002b00150045c24340117090f0045c10e4011702330045c0644011701730045c2664011701a50045c232c011701c90045c0df409850051847b8014605fe0051817e8014611c200518036801460cda0051833a801460cfa0051839e801460e76005180288022e004e008b848a8022e006e008b80728022e0186008b805e8022e11e6008b84748022e05d6008b80c48022e121e008b80b980692011300830044c20a4011300290044c1fdc011304c10044c1c840113087f0044c1c74011307a90044c1e94011308270044c010c011301b10044c00ec011300190044c11d4011304770044c0c04011302ff0044c0bf4011308e10044c01b40113066d0044c19d40113067d0044c1cd4011308fb0044c1a0c011306850044c1a2c011306930044c1a6c011306a30044c1aac011306b30044c1ae4011308630044c22cc011306cb0044c1d14011306d30044c1b5c011300070044c0024011300030044c1d1c011306ff0044c1cdc0113043d0044c02140113024d0044c0054011300370044c0154011301cd0044c071c011308cb0044c0e2c0989008380218020e03620083804c8020e00ee0083801e8020e00760083800c8020e08ea0083823b8020e060a008381808020e05fe0083817e8020e11c2008383a28020e0052008383698020e000e008380048020e0006008384588020e0df6008380368020e0cda0083833a8020e0cfa0083839a8020e11f6008383418020e0d0a008383458020e00020083839b8020e01060089837380226006e00898378802260dc20089836d802260d9a0089847a8022610ca0089835d802260d6a00898356802260d4a0089834e802260d2e0089800a80226010a0089847b80226010e0089800d802260876008984798022605d20089817580226121a00898487802260322008980088022602e6008980d180226034a008982378022601d20089807580226012e0089803880226089a0089822280b3a002b08e1000ac1cf4002b0739000ac245c002b000f000ac005c002b00150044c03a40113009d0044c1d5c011309110044c05cc0349008780048021e11f60087839e8021e0e760087847b8021e004e0087800f8021e122a0087805f8021e01860087822e8021e11e6008783488021e11ce008783fb8021e1066008783d48021e0f56008782628021e05120087820180b3a010b04390042c10f4010b00390042c080c010b02050042c21d4010b07a50042c1e9c010b07a90042c0944010b020d011a4020e0086008380d88020e00b20083801e8020e00760083800c8020e08ea0083823b8020e060a008381808020e0e6e008380048020e0006008380148020e1396008380038020e010a0083800e8020e11ee008380418021e008e008781ae8021e06b6004e8042c0064010b04750042c11dc010b03050042c0c04010b07370042c0024010b09cb0042c0144010b00830042c0094010b035d0042c0d6c009d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6eb0028c1bdc00a307070028c1c2c00a307130028c1c6c00a3074f0028c10f400a300150028c238400a300070028c000c00a300190028c11dc00a304750028c10fc00a300010028c00d400a301b10028c014400a708270029c20a400a707f70029c1c8400a707a50029c1ea400a7087f0029c1c8c00a7071d0029c1c9c00a700550029c220c00a701cd0029c071c00a707290029c232c00a702e70029c0e2c0499005180d88014600b200518036801460cda0051833a801460cfa0051839a8014611f600518341801460d0a005183a2801460da6005180048014611620051837d801460dde005183a5801460dba00518372801460db6005183668014611ea00518432801460d760051835a801460d5a) (ReplayFast.packedGroup 2 0xa307470028c002400a306ff0028c01b400a3066d0028c19d400a3067d0028c1cd400a308fb0028c1a0c00a306850028c1a2c00a306930028c1a6c00a306a30028c1aac00a306b30028c1ae400a308630028c22cc00a306cb0028c1d1400a300290028c1b4c00a306d70028c1d2c00a306dd0028c1b8c00a3))))
def a17 : List (Nat × Nat) := [(10,0x3f81b40d606782fc14005e01f008003e005), (40,0xfe06d035819e0a004e81780b603e010007c034005), (66,0x72035019e0bc05c02c01440a004e8264122084), (67,0x11604702000e606d03581a80bc04e017808203e010007c034005)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21839a8008611f600218341800860d0a00218345800860d260021834d800860d4600218355800860d660021835c8008610c600218459800860d96002183a280086005200218369800860dae0021836f80086000e0021800480086000600218458800860df6002183a3800860dfe0021800c8008608ee0021823a80086087e0021800080086087a00218010801360dce004d801b801360de2004d8376801360e9a004d8370801360dee004d836d801360e0e004d8366801360e16004d847a8013610ca004d835d801360d6a004d8356801360d4a004d834e801360d2a004d834b801360d1e004d8029801360876004d8026801be104e006f8414801be0fee006f8390801be0f4a006f83d3801be0f56006f843f801be0e3a006f838b801be0e22006f80b4801be0112006f8019801be0076006f803b801be00de008b81038022e121e008b802e8022e0962008b80f98022e05c602508044c00440113000f0044c2434011309170044c0b24011302c70044c09f403c5004d8029801360876004d8036801360cda004d833a801360cfa004d839a8013611f6004d8341801360d0a004d83a2801360052004d8369801360012004d8458801360df6004d8010801360dce004d8378801360dc2004d836d801360d9a004d847a8013610ca004d835d801360d6a004d8356801360d4a004d834e801360d2a004d8347801360d16004d834b801360d26004d834d801360d46004d8355801360d66004d835c8013610c6004d8459801360d96004d836b801360dbe004d8376801360dee004d801b801360e9a004d800a8013611c2004d839b801360006004d84e580136000e004d800c8013608ea004d821f801360002004d8041801360066004d801d801360362004d80268022606ba008981038022604060089810280226121e0089843a8022602e6008983fa8022612720089838480226031a008980d2802260062008982398011a010700090041c23ec010700190041c11dc010707370041c10dc010700110041c003c0107090d0041c245c010702c90041c0204010707f70041c1e14010707a50041c1eac010702350041c0b1c010700830044c0774011304430044c00e401130207013d4020e087a0083823b8020e08ea008381848020e041e02508040c21740103086100f14014e00da005383368014e0cea0053833e8014e0e6a0053847d8014e0d06005383428014e0e8a005380148014e0da6005380048014e11620053837d8014e0042005383738014e0de2005383708014e0db6005383668014e11ea005384328014e0d760053835a8014e0d5a005383528014e0d3a0053834a8014e0d1e005383458014e0d2e005383a38014e0dfe005383498014e0d36005383518014e0d56005383598014e0d72005384318014e1166005383658014e0dae0053836f8014e0dda0053837b8014e0e0e005383858014e006e005383a68014e087a005384708014e000e005380018014e00320053823b8014e08ea0053821f8014e00020053801a8014e00760053803b8014e00a600818413802061052008183fb802060e42008183d2802060f520081843f802060e3a0081838b802060e22008180b48020600de0081810380206121e0081802e802060962008180f98020605c60250803ac11bc00eb019b003ac0b4c11e5006f839b801be0012006f84e5801be0032006f823b801be08ea006f8000801be00fe006f8028801be0d22006f8156801be00ba090e8029c000400a7043f0029c00d400a701b10029c00f400a7003b0029c01b400a7066d0029c19d400a7067d0029c1cd400a708fb0029c1a0c00a706850029c1d1400a700290029c1b4c00a700090029c22c400a706fb0029c008400a706e70029c1bc400a706e10029c1b6c00a706cd0029c23d400a708650029c1aec00a706b50029c1ab400a706a50029c1a7400a706950029c1a3c00a7068b0029c1a5c00a706930029c1a6c00a706a30029c1aac00a706b30029c1ae400a708630029c22cc00a706cb0029c1b5c00a706df0029c1bb400a706f70029c00dc00a7074d0029c238400a700070029c000c00a707370029c013400a702070029c080c00a702050029c014c00df090f0037c21d400df04730037c05cc00df07f50037c069400df09390037c06340e11004d803b801360076004d83a3801360012004d837f801360e0e004d83a6801360e6e004d84e5801360032004d823b8013608ea004d80008013600fe004d8028801360d22004d822580136055a004d815980136121e004d83448013602e6004d802e8013600de004d8026801d60e1200758387801d612720075843e801d6105a07108029c01b400a7066d0029c19d400a7067d0029c1cd400a708fb0029c1a0c00a706850029c1a2c00a706930029c1a6c00a706a30029c1aac00a706b30029c1ae400a708630029c22cc00a706cb0029c1d1400a706d30029c1b5c00a706df0029c1b9c00a706ed0029c1bdc00a700370029c1d3400a708e10029c1cdc00a700090029c272c00a700190029c11d400a7035d0029c081c00a702030029c081400a700250029c243c00a708750029c073400a701730029c1fd400a701a50029c24e400a7018d0384401460e6e005180048014613960051821a8014600320051823a801460e7a0051839c80146042e005184e3801460072005183df80146122e005180f080146001e0051834480146014600168010c10f4004300150010c1cdc004300090010c000c004300290010c272c004308fb0010c0064004304770010c10fc004300510010c10ec004300210029c1da400a708f30029c0b6c00a700550029c1fdc00a707870029c1e9400a707ab0029c014c00eb024d003ac094400eb0943003ac0b5c00eb0827003ac1f7c00eb01f3003ac21c400eb0445003ac1f4400eb07bf003ac0e2c00eb0295003ac0c6c00eb03a9003ac081c00eb0a0901b14015610be005584308250a00a700210029c23cc00a7043b0029c002400a708fb0029c1eac00a707f50029c250c00a702d70029c21641065) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4d8004801360006004d8014801361396004d83a2801360da6004d8003801361162004d837d8013600da004d8336801360cea004d833e801360e6a004d847d801360d06004d8342801360d16004d800c8013608ee004d823a80136087e004d8000801360e7a004d839d80136006a004d801d80136007a004d803b801360362004d801380136122a004d822a8013601be004d80708013601ca004d805f8013611e6004d80268014e0dce0053801b8014e0de2005383708014e0db6005383668014e11ea005384328014e0d760053835a8014e0d5a005383528014e0d3a0053834b8014e010e005383488014e062e005380298022e00de008b81038022e0406008b81028022e121e008b843a8022e02e6008b80388022e0f52008b83d58022e088a02d68037c10d400df02190037c085c00df01f70037c077c0f7d0053839e8014e0e720053848b8014e001e00168026c23dc009b08e10026c01b4009b066d0026c19d4009b067d0026c1cd4009b08fb0026c1a0c009b06850026c1a2c009b06930026c1a6c009b06a30026c1aac009b06b30026c1ae4009b08630026c22cc009b06cb0026c1d14009b06d30026c1b5c009b00190026c11dc009b074b0026c1d3c009b09730026c1b74009b01a70026c1b8c009b04670026c05cc009b016d0026c1bac009b090f0026c1c24009b06f70026c0ab4009b02070026c0a84009b09390026c0a040a550021800a8008611c200218036800860cda0021833a800860cfa) (ReplayFast.packedGroup 0 0x1360042004d847b80136002a004d8470801360e6e))))
def a18 : List (Nat × Nat) := [(16,0x3f81b40d6067828013a05e01f008003e005), (38,0x7f03981b40d606782800bc03e010007c034005), (40,0x8a02300da06b035019e0b0050027412208e02b808003e005), (42,0xf306d03581820be02d807c036005), (55,0x1c80d406802c015a0a004c824411c084), (58,0x1b40d605f02f016409a03f81ec0d6005), (64,0xf305f02e016e096), (65,0x1cc0da06b035019e0be050027413409102b807c02e005), (68,0x39c1b40d606082f816409602b807c02e005)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7350011c23ec004706830011c1a14004707450011c1b4c004700090011c22c4004706fb0011c1b9c004706f10011c1b84004706db0011c1b34004708f50011c2194004706bb0011c1ad4004706ad0011c1a940047069d0011c1a540047068f0011c1a2c004706970011c0034004700130011c1fdc004704c10011c1a4c0047069b0011c1a8c004706ab0011c1acc004706b90011c218c004708b30011c1b2c004706d70011c1b7c004706ed0011c1bdc004709390011c1c24004700370011c1ea4004707370011c272c004700190011c11dc004704750011c00040047007f0011c0144004706910011c112c004703090011c0ab40047093d0011c243c0047005b0011c05c400e1001380048004e11f60013800c8004e08ee0013823a8004e0e7a0013839c8004e0e6e001380108004e061a001381898004e062e001382138004e0846001380428004e1196001382c48004e122e001380538004e024a00128010c217c0043085d0010c11c4004300410010c0d6c0839001b80368006e0cda001b833a8006e0cfa001b839a8006e11f6001b83418006e0d0a001b83458006e0e8a001b83698006e0012001b84588006e0df6001b83778006e0e96001b836e8006e0dca001b836d8006e0d9a001b847a8006e10ca001b835d8006e0d6a001b83568006e0d4a001b834e8006e0d2e001b800c8006e08ee001b823a8006e0e7e001b839d8006e0fee001b84198006e0f4a001b83d48006e0036002181ae80086040e0021848780086003a0021822a8008605c60021816d800860d22002184798008600f60021802d8019a003b043d000ec1cdc003b0009000ec272c003b0019000ec11dc003b024d000ec0944003b045d000ec07d4003b0017000ec0094003b0061000ec11840719001b847d8006e0012001b84198006e07a2001b800c8006e08ee001b823a8006e0036001d8186800760612004e800dc01b40037066d000dc19d40037067d000dc1cd4003708fb000dc1a0c00370685000dc1a2c00370745000dc1b4c00370009000dc22c4003706fb000dc1bbc0037074b000dc1b74003706e5000dc1b6c003706cd000dc23d400370865000dc1aec003706b5000dc1ab4003706a5000dc1a7400370697000dc006400370477000dc1cdc003709cb000dc01fc00370691000dc20cc003703d1000dc1fdc003707a9000dc1e940037043d000dc11d40037073f000dc1cec0037093d000dc093400370251000dc02dc003701f5000dc005c0037004f000dc112c003702ad000dc019c0037005b04874005e08ba001782138005e0842038c8006c0024001b08fb0006c0064001b04770006c11d4001b073d0006c1ce4001b07370006c0bf4001b02ff0006c0c04001b02f50006c0214001b090d0006c245c001b009d0006c0034002d00158008800560052001580048005600060015800c8005608ee0015821f8005600da00158336800560cea0015833e8005600020015801a800560066001580218005608760015804180056006e0015802a801a20023006d0008c19b4002306750008c19f4002307350008c23ec002306830008c1a140023068b0008c1a4c0023069b0008c1a8c002306ab0008c1acc002306b90008c218c002308b30008c1b2c002307450008c00a4002306d30008c1b5c002306df0008c1cdc002300090008c000c002309cb0008c001c002307470008c1bfc002300190008c11dc002304750008c10fc002300010008c2384002300150008c0084002308f70008c004400370827000dc20a4003707f7000dc1e9c003707a9000dc1eac003704c1000dc1c840037087f000dc1c7400370023000dc00740037001b0013c1b9c004f00370013c23cc004f06ed0013c0224004f06f70013c00cc004f07070013c06c4004f070b0013c1c5c004f07110013c05a4004f00270026c069c009b088d0026c01d4009b02dd02624009e08ee0027823a8009e08e6002780e58009e03920027825f8009e09860027815a8009e079a002781dc801ca004707ab0011c1ea4004708f70011c23840047043f0011c00040047073d0011c1cec004700350011c00f4004701b10011c009c004709150011c1154004700e50011c02fc004708f30011c0b5c004702d30011c12c40047046f0011c0a04004701a70011c05cc121d001180108004611ee0011800a8004611c200118036800460cda0011833a800460cfa0011839a8004611f600118341800460d0a00118345800460d260011834d800460d4600118355800460d660011835c8004610c600118459800460d96001183a280046005200118369800460dae0011836f80046000e0011800480046000600118458800460df60011800c8004608ee0011823a80046087e0011800080046009a0011821d80046003a0011800d800460dce0011801b8004611e600118378800460dda00118370800460dee0011836d800460d9a0011847a8004610ca0011835d800460d6a00118356800460d4a0011834e800460d2e001180078004600660011801e8004600d6001180d8800460046001184168004610be00118430800460022005381698014e10d2005381038014e04060053816c8014e088a02948011c1d34004708f30011c2384004707f70011c24e4004707ab0011c1c240047016d0011c0634004701a30011c06940047046f0011c071c004702d30011c0b740989001184798004611ee0011839b800460012001184e580046086a0011800c8004608ee0011823a800460e7e0011839e800460e760011842f8004610c2001181698004610d20011822a80046061a001181848004605ba0011816c80046088a001180118004604320011810b800460b16001183488004600ce001180998004600f6001184ea8232a001f00090007c23ec001f00190007c11dc001f04370007c0044001f000f0029c243400a709170029c0b2400a700810029c1fdc00a708330029c1e1400a707a50029c1eac00a702350029c0b1c00a701dd0029c110c00a7027b0029c112400a702ad0029c081c00a70a090029c0a340541) (ReplayFast.packedGroup 4 0x13801e8004e00b2001380358004e00ee001380068004e0026001b83fb8006e1066001b83d28006e0f52001b82608006e0036001d8034800760dce001d8011800760de2001d83768007606ba001d8103800760dc2001d837b80076121e001d836d800761272001d8366800760e12001d847a8007602e2001d8432800760d76001d835a800760d5a001d8352800760d3a001d834b80076003a002581718009605b6002583488009611e60025803d8009600b60070800ec10f4003b0737000ec0024003b09cb000ec0064003b0477000ec0934003b0251000ec1174003b01f5000ec005c003b0047000ec0184003b046101c64006e001a001b80098006e0fee001b82608006e0f52001b83d28006e11f6001b80048006e1066001b80368006e0cda001b833a8006e0cfa001b839a8006e0d06001b83428006e0d16001b83498006e0d36001b83518006e0d56001b83598006e0d72001b84318006e1166001b83658006e0e8a001b83698006e0dae001b836f8006e1162001b837d8006e0032001b823b8006e08ea001b80008006e0036001d8373800760de2001d8376800760dc2001d837b800760db6001d849c800760d9a001d83848007611ea001d8432800760d76001d835a800760d5a001d8352800760d3a001d834b800760046001d81ae80076040e001d800e80096121e002581718009605b6002580b8800960d22002584798009600f60025802d801c20047006d0011c19b4004706750011c19f40047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13833a8004e0cfa0013839a8004e11f6001383418004e0d0a001383458004e0d260013834d8004e0d46001383558004e0d660013835c8004e10c6001384598004e0d96001383a28004e0052001383698004e0dae0013836f8004e000e001380048004e0006001384588004e0df60013800c8004e08ee0013823a8004e00020013800a8004e0076) (ReplayFast.packedGroup 0 0x1380368004e0cda))))
def a19 : List (Nat × Nat) := [(6,0x11807f83681ac0d406782fc14009d048808003e005), (7,0xe606d03581a80cf05f02ec14009102b807c02e005), (8,0x1fc0da06b033c14005e01f008003e005), (9,0x7f83981b40d6067828013a05e01f008003e005), (11,0x4041fe0dd06d03501980c1), (16,0x2000ff079833c17c04f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1286 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1286 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1286 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1286 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1286 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1286 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1286 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1286 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1286 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1286 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1286 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1286 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1286 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1286 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1286 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1286 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1286 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1286 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1286 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1286 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1286 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1286 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1286 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1286 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1286 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1286 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1286 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1286 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1286 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1286 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1286 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1286 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1286 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1286 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1286 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1286 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1286 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1286 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1286 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1286 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1286 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1286 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1286 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1286 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1286 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1286 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1286 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1286 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1286 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1286 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1286 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1286 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1286 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1286 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1286 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1286 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1286 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1286 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1286 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1286 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1286 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1286 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1286 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1286 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1286 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1286 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1286 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1286 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1286 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1286 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1286 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1286 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1286 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1286 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1286 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1286 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1286 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 20, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1286 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4948) : outRef i%2≠0 → outRef i/2<1286 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4948 → wantedMask (newAt (0+i.val))=get4 s20 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4948 → wantedMask (newAt (64+i.val))=get4 s20 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4948 → wantedMask (newAt (128+i.val))=get4 s20 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4948 → wantedMask (newAt (192+i.val))=get4 s20 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4948 → wantedMask (newAt (256+i.val))=get4 s20 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4948 → wantedMask (newAt (320+i.val))=get4 s20 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4948 → wantedMask (newAt (384+i.val))=get4 s20 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4948 → wantedMask (newAt (448+i.val))=get4 s20 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4948 → wantedMask (newAt (512+i.val))=get4 s20 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4948 → wantedMask (newAt (576+i.val))=get4 s20 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4948 → wantedMask (newAt (640+i.val))=get4 s20 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4948 → wantedMask (newAt (704+i.val))=get4 s20 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4948 → wantedMask (newAt (768+i.val))=get4 s20 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4948 → wantedMask (newAt (832+i.val))=get4 s20 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4948 → wantedMask (newAt (896+i.val))=get4 s20 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4948 → wantedMask (newAt (960+i.val))=get4 s20 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4948 → wantedMask (newAt (1024+i.val))=get4 s20 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4948 → wantedMask (newAt (1088+i.val))=get4 s20 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4948 → wantedMask (newAt (1152+i.val))=get4 s20 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4948 → wantedMask (newAt (1216+i.val))=get4 s20 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 6, newAt (1280+i.val)<4948 → wantedMask (newAt (1280+i.val))=get4 s20 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1286) : newAt i<4948 → wantedMask (newAt i)=get4 s20 i := by
  by_cases he0_10 : i<640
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
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
      · by_cases he7_8 : i<512
        · have h := newPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
  · by_cases he10_15 : i<960
    · by_cases he10_12 : i<768
      · by_cases he10_11 : i<704
        · have h := newPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
      · by_cases he12_13 : i<832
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
    · by_cases he15_18 : i<1152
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
      · by_cases he18_19 : i<1216
        · have h := newPg18 ⟨i-1152,by omega⟩
          rw [show 1152+(i-1152)=i by omega] at h
          exact h
        · by_cases he19_20 : i<1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
