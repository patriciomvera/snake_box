import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x20088a144811020854214084c75f205c18c070c81c070881906f8818057c1421e0477c1dec13e1de87670d3c5140d245e90d2c6b40d34512179c34a1acc438083820c42c05e810701dc06e853606e01b706d853114c01b41138138111c34e055413004b81af06b41fe07b019c05ec121 else (if page < 2 then 0x460112e41c41cf2ca81cc2c88b1f2c64ae805281482b58ad341bd1631b249461b346cb1b289571b60a1d25506da2554a1b2a806db25586b924e400124d4a7b1ae0a0717b88a817a89ac2298a7a17b48a7451880f149c526201c9aa2014a0620189a910f0960257c355200c8a42004933 else 0x4541140443d0c12f00951253894d2ea8ba522b48ab2d2c8af2d24cbc453c810202480d2c38808202cb0c329114e1dd11ab453510c2efc6d51b4c6d11af86c21aec6bc1b146bd17c45f42d185f330645281474520147cbfd46690730d6835c0d6cb012c00b3d2cf114a086823b2b881e3)) else (if page < 5 then (if page < 4 then 0x2ab4ab02ab8ab12accaaf2ac8ab42ad4c7c47b11eb47a51e347811d5471d1af45f917345a9153450d12c4448a9c2a6ca9a2a64a9847a11a745f5172454911143f8a8b2a24a88351ca802a08c1f29fca833084cc1479d17c2860a132830a0e300ca0d283cc0532a89af47491ad469517b else 0x2688f633c74f3d3c6cf4c3c70f3b3ce8f1a24c492524ac9272498f0f3d10f3c22608992268f2e204cf313ca8dfa3ca47f71fe8f0c3c447763c48db43c2cf083c1cea13b24ed53b1c6b01a9c6a417705de177c52914ac52c3ae8df5142450a3a40dab3a28da93a1c22138dcda5368cdec) else (if page < 6 then 0x3f94e283908fad3eb0baf2ee4bb3390cfab2cd4af92be0fa73b8cabe2b0caba2b18abb2b00ac82af0ac12b10ac92af4ac22b14ac73e34ee93b60ed63b6cf4f3b5cf6f3d34f823d38f6e3d0ceca3d00f423cfcf803d04a783aecf213a90ea33a94f6d3c80a042800f68267c9a726809a1 else 0x116c2413e6cf9f40c8fa03e78fa13e8d05d3e90d693594d64355902a3e1cf89409502734f101a3498f733dd50133dd10154124d0033fccfb3d48f543324cc63d18f4a3f88f483f8105132bccb03c9cfc63f14f25410cca031dcc7531d0fe73fa8c263b50fdd4080c163f04eac4038bfa))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x104c41810083dc0e5c3370cc432a0cf03230c703130c2c3000bb42e30b5c02b0b1c2b90aa429d0a2c27809902522aa91ed3f8cb913f1cb163e94ad13e64aa835c0d6d356cd493504d2a348cd033330cb831f4c3d30c4c142f30aa62a50a25259095a25148b2209080e1e246de1b18542 else 0xafc2b10a902d90a4c28209742d80920d4a3570d153540d1034dcceb3398cf03368c993250c9d31a4c6f3130beb2fd0bdf2a9ca6c29c4a582940a4628c49f427e499726707f01fd87521d5871e1a606921a7468619f8676198c64e180c5d317345d817005b916c05a0163c55a1538506) else (if page < 10 then 0x4d4134f4d389a848c534c4d2d34a24c922e4d213474d188a0489d3444d0d3421ffd21c486c6e14cf52124cf06b248413394ce1337179920a4cd53344ccc51048052000d991fd47f034847d532c47dd32b064d1f247cd32a04651f100682d60b542d40b702d30b482db0b402cf0b682ce else 0x4a31381328528a4a24c7e4a1d37c4ded37a31ed27a4de13774dd8c1749d137449cd3732fed27149c126f2f392694db52684db136b2e3d2664da92654da52644da0b3a4979366497536549713632bf935d4d7135b4d6924b4d6535849253574d58a7949093554d513534d48a0548fd23e)) else (if page < 13 then (if page < 12 then 0x2cb8b2d2084b2c1e20aef2bb87862bb4ca53230cc332b86e01d14ca62cac53f306c45a2bb04362f90bd23474c23301c3652d1cb412c80b1706480182d20b0b2c18aff0de01c506ec1b9069014404801030e7012635b138f356938e35012a2341129e4e2538834092924e1538432e928d else 0x26b52b04abd2ab4a8cd7100140114030c082b68fff38251f04d893614d7d35e3d95061418105f3ce0f363f490524140f193c5cfb54110ef3415504841150213a74e9a3ecd00f398102640510102c48d9335ecd8d3630d8a3624d883614d823600d873610d8135fc9633438d052080823) else (if page < 14 then 0x2500ff104f4d7d225401d007001b362c1c122501971fd45db3638d91363c5d90020ef22eb0fe93914bb1085cf923e44f393d7492d3bbcf8c24a0ff535e062e3b9cf9324889292ef09201dc86d21b50d7e001caeb226d033075020d08c800d47b82382a14cac004cd482e609ae31e4ba4 else 0x13900b44e590b3491d049cab60810ef12858cf633e42dd35e8cf72e88e5e35a81a708182182ef8c642e48b902820ff633f8cab2f2cca80774d922eac6b5))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x4dcd3734dcd3734dcd3734dcd37333453734dcd3731d70cd94dcd3731d3c2c24dcd3734dcd3734dcc5171414f7d2a5c7e64dccd714dccd792a48c2b35e8b8b080d3730cc8d700808d3225f0ca2313cd6c08713734dccd6b23f821b0cf033d000400e35d801035c82170c9cd680b04000 else (if page < 2 then 0x4dcd3734dcd3734dcd3734dcd37308653734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd37339393734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd37300693734dcd373 else 0x4dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3731f513734dcd373209d3734dcd3734dcd3732dbd3734dccbef4dcd3734dcd3734dcd3734dcd37339293734dcd37324993734dcd3734dcd3734dcd3734dccd7e4dccb754dcd3734dcd3734dcd373)) else (if page < 5 then (if page < 4 then 0x4dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dccc804dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd373 else 0x4dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dccdd44dcd3734dcc00f4dcc2244dcd3734dcc22335ecd58) else (if page < 6 then 0x4dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd373 else 0x4dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd373))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x4dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd373 else 0x4dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd373) else (if page < 10 then 0x4dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd373 else 0x4dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd373)) else (if page < 13 then (if page < 12 then 0x4dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd373 else 0x4dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd373) else (if page < 14 then 0x4dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd373 else 0x4dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd3734dcd37327a53734dcd3734dcd3734dcd3734dcd373))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 7 then (if page < 3 then (if page < 1 then (0x8203101780a6080c405e02d9784a65e11f9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9702b80dc03e01780a804c00e9602b00d803c01800b4054024c405e02d015ca815406a01700b00560220056b01780ac017ac07602f015f602f015802f580bc05a02bbc05a02b005f602f01680ae500a803400e00600290130023380bc04e007ce037017809f380dc052027ce02f014809ef014809c00fb80bc052027d405a029012e102080840238408202100cc101080640238408202100ec101080740238408202100fc1010807c0230404201f00cc1010807c03b0807c03a0118203f010807e3c09e02f00f804001f00d005a3c09e02f00f804001f00d003a3c09e02f00f804001f00b003a3a1118203d01080763809c02e00f004001d00d00523809c02e00f004001d00d0032d80ec03600bb603b00f806ed807c03600bec03e01b005db00e806c0176c03e01d00df601f00e806fe01d00d802eb80dc03e017ae01f00b801f700f806402f04062021008c40120050018008002200e0044f017803c00f3c03e00f003cf017803c0173c03e00f005ed02680b401b3403a011006f402200d005c9014806401348064012007,0xdb00d820d540d3e0d280cc40c600bfc0b980b6b0b070ad90aab0a7e0a500a2309f6099209640936090808da08ad08800853082507f707c9079b076d073f071106e306b50688065a05f60592052e051804ea0486042203f403c60398036b033d030f02e202b60288025a022d01ff019b016d013f011100e300b50087005b002d0000) else (if page < 2 then (0x14b0a2d2c2574b081e581ac09600bcb035816c097ac09e04b005eb02d813c0979606b026812f5813c09a04bcf063813c08f8e057023801f3813c08e007c702b812408f9c09e049023d142074109bd0010004101f00f007003001050018008002080f807803801850018008002080f807803801050018008002080f807003001050018008002080f0070030010608204082031c102080c40438208102080e704082039018e0810407a021c102080f40638204101e80e70410204101fe0810407e021c102080fc063fc08203f00fff02080fc05ffc08203f01bc101f80dc05ffc08203f01dc101f80ec03f0407e03b01bfd02080f403bf408203d016c101e80b403bf408203d01ac101e80d405bf408203d01dc101e80ec03b0407a03b016cec25f3a05d01e807c03c01d80c80553a05d01e807c03c01d80c80353a05d01e807c03c01d80a8035e4082039014f902080e406b04072035014f902080e406f04072037014c101c80dc06b3605b01d807c03801b809802dd4072035019f603701a80cf88104062011e204101880a78810406202d8203101680a78810406202f,0xce50ccf0cb90ca30c740c450c170be90bba0b8c0b5d0b2e0b000ad10aa30a8d0a770a1309af094b08e708830854082507f607c707980769073a070b06dc06ad067f0651062305f505c70599056b053d050f04e104b304850457042903fb03e50381031d02b9028b025d022f020101d301a50141011300e600b8008a005c002e0000) else (0xb884bee212db8847ee2111b803c010007103701b00d0050b803c010007103701b00d0030b803c010007103701b00a0030b803c010007103701a00a0030fe071037813f881bc0ce04ffa06d02680b7881b409a02dfa0710368137881b40d602de206d0358137e81c40da06bb584bed40ea03d01b80d806b02500ab881a4092029f207103480a7c81c40d2049d206702480a7881a40ce029e20690338127c81c40d2067b384becc0e603b01b80d0067023009ac214fb084bec211fb0038010006102f01700b0050b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020fe05f027807ff817c0ae01fbe057027807ef816c09e01ffe06102f807f0817c09e01ffa05d0268077e81840ba01dfa06102e8137e81740b601dfa06102e816eb40da03d01780b805b025006bc8164092019f206102c8067c81640ae019f206102c815ea614ba9840f8814409a011e205102780470814409e011e205102781270814409e049e205102781370814409e04da784be9c06e02f014009e04a023003b3c09e047007e7814409e047a603300d805c028013409400c,0xd200d0a0cf40cde0cc80c640c000b9c0b380b0a0adc0aae0a800a520a2409f609c809b2094e092008f208c408960868083a080c07f60792077c0766075006ec0688062405c0059205640536050804da04ac047e0450042203f403c603620334030602d802aa0294027e0250022201f401c60198016a013c012600c2009300640000))) else (if page < 5 then (if page < 4 then (0x4081e40c20418103c81c40830207d0308106040fa071020c081f40f20418103f81840830207f0388106040fe079020c081fc0fa0418103f81f40c37f0bedfc2f37f0b8dfc2d77f0b3dfc2c37f0addfc29f7f0a0dfc2777f09bdfc25f7f096dfc2537f08fdf81fc08003f81e80ec06e01f5f81fc08003f81e80ec05e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f5f81fc07f03d01d80dc05e01f5f42e37d0a6df42837d09ddf425f7d08fdf423b7c07e02000fa07a03a01b00797c07e02000fa07a03601700797c07e02000fa07403601700790207f03e81eff81ec0b603bfe07b03580eff81ec0d605bfa07b02d80eff81f40f603bfe07d03d816ff81f40f606bbc85c6f2141bc03e010007903b01d00d0038bc03e010007903b01a00b0038fe07702b80dff81dc0ce037fe077033815fc81dc0ce037fe07903b80dff81e40ee057fe07903b819fe81e40ea035b88586e214fb88536e2141,0xb070ad80aa90a7a0a4b0a1c09ed09be098f09600931091b090508ef08d908c308ad08970881086b0855083f0829081307fd07e70783071f06bb065705f305dd05c705b1059b0585056f055904f50491042d03fe03d003a203740346031802ea02bc02a60290022c01c8019a016c013e011000e200b4008600580042002c00160000) else (0x7a02f01700b50520250069760b705a82cfc41820b1054f883041620adc105882b4153e20c105882bf041620af054f882c415e0adc105882bc15b620af05682a7b817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eee05f02c015e0a604700bbb817c0af055029811c02ebf05782ac14ffa0ed05e82b70417a0b1056de02c015a0aa0520230059d80bc05682a814808c0167602f01600ad0520230059da0bd05682afa81740ac055828811402aeb05d82bc157d60af05682aebc15a0ab045dd82bc15a0abb805802a414c0a404400a3a01700b00548290110028e905c82a414f7e0b7057829f9816c0a8053828810c026e705b82bc14f6e0af053821f9c16e0a9053f382bc1520a7b705782a414fc20c10508267841820a104ef0830414209fc1050827c13bbc0be050027c13409600f6f02f814009f04d023803dbc0be050027c12c08e00f5e028013a09a04a0230039b80bc04e826812808c00e6e02f014009d04a02300397409e04e026c12408a00d6d02e813809b0490228035b40ba04f026c12408a00d6d82ec13e09bdb04f826c117b00b804c825812808800c6c02e014009904a0220031ae0b704f825edc13e097043eb82dc132097b704c825c10f6e09f04c825f3813c090047822810c00ecf057827c11f9e0af047821f3c13e08f043e782bc11e08b,0xf8f0f390f0a0edb0eac0e7d0e4e0e1f0df00dc10d920d3c0ce60c900c3a0be40bb50b860b570b010aab0a550a2609d009a109720943091408be08680839080a07b407850756072706f806c9069a066b063c060d05b70561050b04b5045f040903b3035d030702d802a9025301fd01ce019f01700141011200bc008d005e002f0000)) else (if page < 6 then (0x3c41c20d1067f703781a00cf065031811d9e0cb063823fbc19e0cb063ef833c1960c7d1067823c09fbe0d1067813f4419e0c7027e8833c18e08fd1067832c18fd60cf065812f9c1ae0c7023f3833c18e047e7067832418f0006082f81780b80580282020c10508106020c10588107041620a1020c041820b9020e082e4142041c105c82c40830106082f4083820bd05081070417a0b1020e082f417204180830417e041c105f8284083820bf05881070417e0b9020e082fc17a04180830417e0bdc105f82f4143fe0bf057827efc1760af04fff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e0afff06082fc177820bf05d82bf0417e0bb05bfe830417a0adc105e82b413b820bd05a82b7f417a0bb056de82ec16a0adfd06082f4177820bd05d82b7e817c0bc05d82c815403abb05982ac137f20c105c82a7041720a904cdc82d4152099c105c82d4133f20c105c82df041720b7054fb02f81700b7059029806dec0be05c02dc14c09601b7c83d41720b5bc05c02d41640a404a00d3d01780b805a82c8148034f405c02d41640a404a00d3d01780b50590290128034,0xd260cf70ca10c720c430c140be50bb60b870b580b290afa0acb0a9c0a6d0a1609e609b609870957092808f908c9089a086b083c080c07dd07ae077f0750072006f106c2069306640635060605d705a80579054a051b04ec04bd048e045f0430040103d2037c034d031e02ef02c002910262023301dd01870158010200ac00560000) else (0x4b805e3c01f0107883841830107c83c41830107c83c41c30107e83c41830107f83841830107f83c41830107f83e41830107f83e41e30107f83f41830007f83e81ec0ee06f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07e8003f41f40ec06e02f00f9fa0f50768377fc1f60db05dff83ec1d60bbff07d83ac1b7fe0fd07d836e000f907b03a01b00b803c7c83d41d20d9fe07c03dc1e40e605b01dbfc1ee0d705bff83dc1ce0b7ff07b839c1aff20f707382dffc1f20f706bff83e41ee0e78003c41dc0ec07403400e10007883b81d80e805801c3c41dc0ec0740340160070f1077833c15fe20ef07382bff01e00ed075039019806cfc07683a81c80cc05601b3c41da0cd056fe83c41da0adfd07883b419be20ed07582b7c41da0eb066fe83c41da0ebf007483981c80c805401a3e01d20e60720320150068f907883a4153f20f10748327e41d20e7064f883a41ce0a9f907883a41cfec0ee074039c18c0a60334001c20de06e03601400608003841bc0dc06802800c10007083781b00d00500183841be0d7067f0837c1b60cffc06e83681a80cc04e0173f41c20dd04efe83841ba0cdfd07083741b7f40de06e036c19409a02d7c83841b20c9e106c835c133f20e106c835fd81bc0d806b831812c056,0xeab0e960e810e510e210df10dc10d910d610d310d010cd10c7a0c230bcc0b750b460b170ae80ab90a8a0a330a0409ae097f0950092108f208c30894083d07e607900761073206dc06860657062805f905ca059b056c051604c0049104620433040403d5037f032802d1027a024b021c01c601970168013900e300b4008500560000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0xfe04281f8027e6085009f802140e0013ba04280e80273c08500f004ff812008503f0043f012008503e0043e012008503c0043cc1200850084802140e6010f004802140e0010900428194021c009004281800212008502a8042e812008501d0042d812008501b0042d012008501a0042d01200340080016b81200850170042b01200850160042a012008501400424010a0230084f024010a01e0084e024010a01c0084c024010a018008480214026010cf063830409e047020f18381cf06773c09dcb06572c095c706371c08dc106070408101040ff81fff40fbf607bf903cfb81dfd40ebe2071ed036f481a7840c3be05fdd02eec8167440a37e03fbd01edc80e6cc06762031af017d680b6ac05752029a7013d080867c03f3601b,0x8d808a908870858082907fa07be07820746071706e806ac067d0641061205d6059a055e052204e604aa046e043f040303c7038b035c031302fd02e702d102bb02a5028f02790263024d02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x2d015c09001a00b8021680ac04800d0058010b405402400680280085a028c1200340085a02400680230085a027812003400f0042d013009001a00600216809304800d00216809001a004c021fc0fc04281f80f9fc0f304281fbf810a07e039fe03cc10a07cfc04281f00e7f00f304281e3f81e008503f01c3f01e008503e01c3cc1e00850387802140e6070fe04281f80cbf808503e0197cc10a065fe07002140fc060f307002140c1e00e004281c00c1f808503e0157cc10a055f004281c00abe60c00428103f817408503f00ebcc17408501d5d02140e603af005d02140e003aba04281940757408502a80ebf816c08503f00dbcc16c08501b7f02d010a07e01a7982d010a034fe05402140fc028f30540214051fc08503f008fcc10a023ba04280e8047fc09e04281f803df809e04281f003de609e042807a7810a07300f78027810a07000f4f02140ca01e9e042815403d7409e04280e803d3c085011807bf813808503f0073f013808503e0073cc13808500e4e02140e601cf004e02140e001c9c04281940393808502a8072e813808501d00727010a02300e4f027010a01e00e79826010a018,0xd460cfd0cb40c6b0c2f0bf30baa0b610b250ae90aad0a7e0a4f0a2009f109c20986094a091b08ec08bd088e086c0830080107c5079607740745071606da06ab067c0640061105e205a60577053b050c04d004a104720450042103e503a9037a034b030f02e002b102750246020a01ce019f01700134010500d6009a006b002f0000)) else (if page < 10 then (0x622307e20306e1e305c680b401a60e2fc88bf0717ef0617e70517de2e05700bafd179445b7e8bcf7e0bcb7d8bc71602b0059798ba2229bcc5d3bc85d1bc45cf8a0150028ba45bd111dd02dd888e22051008ade16a6dd169443f6e8b4f0f027803d6a0b2621db50595b4c593b4859187013801cb2857f10cd942c0d922bfd902bec3009800c5802b5884ebf15a44270902480255a8aaa211ad0553108c2009000855429f882eaa1506a9082ea914fe0a045002aa014ac40f4f840f4f8a5703021800d4a840b020210009fc0b404801f8068010fc05a02400f80340087c02d012007801a0043cc16809001a0042d012007301a0043c016809003800d0021ca0b404800d00216809003280d0021c00b40480180068010d505a0240068010b40480154068010,0x91f090708ef08d708b3088e0876085e0846082207fd07e507cd07b50791076c0754073c0724070006db06b60692067a0655063d061905f405dc05c405ac05880563054b0533051b04f704d204ad04890464043f041b03f603de03c603ae038a0365034d0335031102f902d5028c024301fa01be0182013900fd00c10078003c0000) else (0x72c38b899f961c6666073019b8c1c0c4cbc58e022659901c8064e086ef130f04378f02377f00376cc00e00306f036d896f781b77771b6f761b665a06d016b6e1b1c4afb70d93b68d8a257db46c79581ac056d906b312aec63588957621abc4ab2a03500a9ac8d3a24fd6469fd6069b127eb034eeae34dc9c0ce02769e34489374f1a2f4e1a1c49ba70d13a68d0a24dd3468793019804cd14675124e8a33be8833989274419d74319c4493a10ce3240320091980c9b978c97970c93968c8f930c6e23bc98639c94637c9063311de4831ae46319c740ba01d63831188df1c18971b188f1a188719187e3605b00db12183c46b888c1a235,0x7af078a0772074e0729070406e006bb06a3068b0673064f062a061205fa05e205be05990581055c0544052004fb04d604b1048d04680450042b041303fb03d703b2039a0375035d0338032002fc02d702bf029a0282025d02450221020901f101d901c1019c0184016c0147012f011700f300ce00b6009e0086006e004a00250000))) else (if page < 13 then (if page < 12 then (0x1ec0d604bde06b025ed03580af681ac097dc0ce027ee067023ef033811f4819c04fa40ce047ee069033f5032f581af9c0cf6203901a80cc06401173011eb033fb02d812ee816c037ec0ba05bee05700bf702b811ea8057a8156e8157cc0e7b605bd702bd480e405a02b0150025b40ba04dda051026ed026812e940ca035016809c04c025d2819406a02d013809600aa201900a804c02400132813728126a81266812760139602b005cb00d802eb00d802e580340171c04e007b802400f0a0058c02760079f81fc07ef2477f9f01f807cefc76b9e01f0078ed4755139ce40f20397563a089c7ab1d0faa1d067007801c3a11cb44d7d08e5fd00e5b3503a80d5cb8e32267,0x81907f807d707b60795077407530732071106f006cf06bb06a6069106470633061f05fe05dd05bc059b057a05660552053e0529051404ff04b504940473045203fb03a4035a03460332031e030a02f802d702b602960275025402350220020d01fc01d801c0019c01840160013b011700f200da00c2009e00790061004900250000) else (0xbc03e010007d03c81d80b004101af9313ff7f13ef6b13cf57139d10248114086042408044012005001800963065831c0e406402a012c08e02200900136c19c44aa1c706b49c2480e3815ee00f004001c40dc06c024811ff01f00f507903901a9d80b005682a814808ce7071b3b19873a197f39197738196fcc167f60f3f7079fa83cfec1d60abed07582afb41d60cbfb07683afbc1da0ebf7073829fa41ce0a7e9073831fdc1d20e7f207503981c80a2f3075f9839fac1cff60dd06dfb835c12fae0c704bef835c18fee0d906bf903681ac0d404979836fcc1afb60d7ea06d033019608a02573035819c0c8063821b901a80cc06402139410baa085cd042e482169410b2a0858d042c482168c10b260858b042c38217980cfd81cfa81cf5812c057ec0d602b,0x92c08bb08a3088b0873085b081f07d5074a070b06da0676062d05e405ce05b6059e0586056e05590544052f051a04f804d604b404920470044e042c040a03e803ac03970382036d034b0329030702e502c302870272025d024801ff01b6017a01650150013b0126011100fc00e700d200bd00a80093007e006a0056004200210000)) else (if page < 14 then (0x13509980de04f017f1c1ce0cfae03b01b80ae04f01f00e006e030017809800fe20e406a034419e0848b01fa0eb06082c010a02cb9c08500272c19c0850026d833810a004ce60d606702162e07702f81600a601680ac017fa0f106082f015a0850165702280dc04a01f00c005e02a00d003801800b8a01d00b005302140510e036c1780a00428072be02175982174e19cc10b740b2209c04280738e07203201680a804c009001c009fe0f2077839019e0a29a84cc07f037813f8e0d7067ef833c11f0007f83cc19e0be027cb815c06e035810407c02f016803a000ff07e83ac1bc0cf05f4001fe0eb06f036c19e0bef007683a81c80cc0564001e20ee07403401610007883ac1a00be05802bc11c02ef2077839019e0af0514001fa0fa07a03b01791703b817c0b0053023805dbc0d8e2650e383c819f0007203841bc0dc06a033c140084ee06f02f81600af051028013e08e04200b803d0007083781b00d00507f83cc1dc0de05f75833c17c0b0057823811602ec105b82bc1540a904700ba660e3835c09fce0cf05f02c015e08e04380ba6c07601f00e006e03201358010006102f01600a0020b002000c205e02e01400415481095500140060026702b811e2c07582f01600a404600b382839220050018008002200e00640017808203e01e00e006002000f806801d05081809e01f007cb815c072037019007c03b01b80c005e0220090038009ca0e041420602780bc01f7c07e02000fa07a038816c09a03c95838e0cf033cb425612707000e406402a0088024004e5a0f207501fc0fa07b930490071028813ef80fc04001f40f4079036010406bc107083781b00d005881825a12b01fc0be04f,0x133d12ff12dc124511fc11a4117f114f112010ee108910330f9c0f510f060eee0ed60eb10e720e010db80d7a0d570d350ceb0c7a0c230bcc0b830b390ac80a7f0a3509dd099109200889083f080307a0074a071906b6065f060805b105990567054604ee04d6047f03f503b7030502ef02b10240020f0190014401060095003e0000) else (0x1d58e8471930717444cc25a12b088c4262110e083f81e40ee072033c1680af051024812008403f813c08203701a00c005c0100070012f81680af048022c0f606b01a0043c81be0d4067827c1257005a02c415e09001a00c0021e40ee072030417c0af054828812408e04200bafc1680af04800dc068010007001e7013003b81d80e406a033c16008404081fc0832e05a024006e034017804001de40f1077839019e0a29202f00f807883a415208003c81d80c20389c02000f2072034019e0b005682a41440709c02000eb068033c1600ad0387f82d01200340084001e20ee07403901a80cf05802127008003ec1ee0f207703901a00b005101c25a12b01840be04fff079037c1a80cf0497041fe0fa07b03b81bc07ee8471909702b80cc04f01f00c005e00e005c4012004902380c00400110074b815c06702380f806002f0074cc2480e3813e000fd07c83b01d20e106803341780a003e018266127092009d27039c09d7e07f02000fe06e02b813c07c0379984901c7067ce010007703b01a00b00384901c7067819e4c124033c0e2051fe06f033c7013805c02080ec04001f00e80339815c0a8053828810d3509980e206f027f1825c06e03580bc05a01f,0xdf50c4a0bda0b910b2d0a960a26098d092908e0085407c80763072706b6062a05ec05a3054c04bf045b03f703c6032e02fd02d90268023701df01ae0170014f00de009500570000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<931 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5008 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x4000040000000002000000000000000000000000000000000000000000000000000000000000000000400000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400440000000000008000a000000000000000000020000000000000000000000000000000000000000000000004004401000008000001080040005001080000000000080020091400000014010
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5009 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5009 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5009 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5009 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5009 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5009 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5009 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5009 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5009 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5009 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5009 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5009 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5009 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5009 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 35, refAt (896+i.val)<5009 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<931) : refAt i<5009 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<5009, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<931) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5009, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<931
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7815b8029e0e8200a781268029e0e7a00a7823d8029e012600a780778029e0e2600a780ed8029e03ce00a7839f8029e04ce00a7835c8029e070a00a781178029e01be00a782618029e015e00a78053811f609ca047d81258144201df02b70077c07cc01df01f50077c162c01df056b0077c09d401df0231035c401960e5a0065824a80196090e0065823b80196091a006581ee80196090200658244801960d3a006582b8801960ace00658241801960a9e0065827c8019608f20065826a8019608e200658237801960966006582568019607be0065835280196095e0065825a80196097a0065826380196099e0065826b8019609be006582748019609e600658280801960a160065828c801960a4600658330801960a5a0065829d801960a8e006582a9801960abe006582ae801960aaa006582a6801960ab2006582b4801960d16006581dc80196017a00658247801960b260065833b801960b1e006582c3801960aea006582b2801960ade006582bc801960b02006582be801960b12006582a5801960a7e00658299801960e2e0065836b801960e360065833280196078e006582c2801960b22006581dd801960ae6006582a0801960d5a0065839b8019602be006580ea801960e26006581db8019603e6006580fa8019603e2006580f7801960b16006582b580196092200658249801960e6a0065838c80196074e0065819980196065a0065819a801960a6a006582c1801960d760065823e8019601de00658032805720e3301f3038cc162c0e3306f9038cc07d40e33056b038cc07bc0e3303b7038cc1ce40e330345038cc0b740e3302d1038cc0c940e330719031141aee0e6a06bb832081aee0b0606bb818f81aee035206bb839581aee0ac206bb816e81aee061606bb818981aea0e2706d70389c1a040e2701c90389c1b5c0e2706810389c071c0e270713039dc06540e770557039dc15ec0e770629039dc18ec0e770561039dc06a40b0506ad839681ab6092a06ad824381ab608ee06ad824681ab607ba06ad824081ab6091206ad834e81ab60ae206ad82b381ab6090606ad82a781ab609f206ad823c81ab609aa06ad823881ab608de06ad825981ab6095a06ad81ef81ab60d4a06ad825781ab6096a06ad825e81ab6098e06ad826781ab609ae06ad826f81ab609d206ad827981ab60a0206ad828581ab60a3206ad829181ab60cc206ad829681ab60a7606ad82a381ab60aa606ad82af81ab60aba06ad82aa81ab60a9a06ad82ac81ab60ad206ad834581ab6077206ad805e81ab6091e06ad82c981ab60cee06ad82c781ab60b0e06ad82ba81ab60aca06ad82b781ab60af206ad82c081ab60afa06ad82c481ab60a9606ad829f81ab60a6606ad838b81ab60dae06ad834081ab6077606ad829881ab60cc606ad829281ab60a3606ad828681ab60a0606ad827a81ab609d606ad827081ab609b206ad826981ab6099206ad825f81ab6096e06ad825881ab609ee06ad828e81ab609de06ad83a281ab601a606ad806a81ab6049a06ad815781ab6056e06ad839d81ab60a2206ad823a81ab60d4606ad801281ab6006e06ad80e781ab6039206ad838981ab6035a06ad82ab81ab60c5205608126c0e44049b048f0126c120c049b04810126c153c049b04890126c1a74049b05710126c159c049b055d0126c1554049b054b0126c14fc049b04f90126c11dc049b04790126c1354049b04710126c11bc049b04b30126c12b4049b03df0126c1a94049b04af0126c12d4049b04bd0126c131c049b04cf0126c135c049b04df0126c13a4049b04f30126c1404049b050b0126c1464049b05230126c1984049b05330126c14b4049b053b0126c1534049b048d0126c164c049b06770126c163c049b05870126c121c049b05750126c151c049b05530126c1564049b05650126c15bc049b05790126c1604049b07170126c1c6c049b06650126c0f1c049b05310126c198c049b05250126c146c049b050d0126c140c049b04f70126c13bc049b06c30126c0f74049b055f0126c15a4049b068b0126c0eec049b03b90126c09340d5b06750356c08140d5b06ad03a3c1cf40e8f026703a3c19040e8f047b03a3c093c0e8f0083023e409360722024d8247809360906024d8240809360a9e024d8244809360d3a024d82b8809360ace024d82ae809360aaa024d82a5809360a7e024d827c8093608ee024d823c8093609aa024d82388093608de024d825980936095a024d81ef809360d4a024d825780936096a024d825e80936098e024d82678093609ae024d826f8093609d2024d8279809360a02024d8285809360a32024d8291809360cc2024d8299809360a5a024d829d809360a9a024d8246809360b26024d833b809360b1e024d82c380936090e024d82ba809360a8e024d82a9809360ab2024d82b2809360ade024d82bc809360b02024d838b809360e36024d833280936078e024d8298809360cc6024d8292809360a36024d8286809360a06024d827b8093609de024d83618093607ba024d82af809360ad2024d8345809360776024d81dc809360402024d839e8093604ce024d823d80936049a07478041811f20e8b048f03a2c120c0e8b048103a2c153c0e8b048903a2c1a740e8b057103a2c159c0e8b055d03a2c15540e8b054b03a2c14fc0e8b04f903a2c11dc0e8b047903a2c13540e8b047103a2c11bc0e8b04b303a2c12b40e8b03df03a2c1a940e8b04af03a2c12d40e8b04bd03a2c131c0e8b04cf03a2c135c0e8b04df03a2c13a40e8b04f303a2c14040e8b050b03a2c14640e8b052303a2c19840e8b053303a2c14b40e8b053b03a2c15340e8b048d03a2c164c0e8b067703a2c163c0e8b058703a2c121c0e8b057503a2c151c0e8b055303a2c15640e8b056503a2c15bc0e8b057903a2c16040e8b071703a2c1c6c0e8b066503a2c0f1c0e8b053103a2c198c0e8b052503a2c146c0e8b050d03a2c140c0e8b04f703a2c13bc0e8b06c303a2c1cb40e8b049503a2c0f740e8b055f03a2c15a40e8b068b03a2c1d140771) (ReplayFast.packedGroup 3 0x6582a680196091e00658246801960b260065833b801960b1e006582c380196090e006582ba801960a8e006582a9801960ab2006582b2801960ade006582bc801960b020065838b801960e360065833280196078e006582be801960b0a006582c8801960b12006581ee80196092e0065824c801960a6200658331801960a4a0065828d801960a1a006582818019609ea006582758019609c20065826c8019609a60065826480196097e0065825b801960962006582548019609420065824e801960956006582af801960ad200658345801960776006581dc801960ae6006582658019609da0065827b801960a3a0065805e8019600ca00a781be8029e0d2200a7834b8029e09de00a7823a8029e0d86))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6582b3801960aba006582aa801960a960065829f8019609f20065823b8019608f20065826a8019608e200658237801960966006582568019607be0065835280196095e0065825a80196097a0065826380196099e0065826b8019609be006582748019609e600658280801960a160065828c801960a4600658330801960a6600658296801960a76) (ReplayFast.packedGroup 0 0x65839680196092a00658241801960902006582a78019609120065834e801960ae2))))
def a0 : List (Nat × Nat) := [(50,0xb404800dc068010), (294,0x2f816809001a00c405c010), (861,0x4d425a08003f41f20f207883a81c80e106a033c1820a204201fc0f6041), (905,0x9a84cc25a12b05f81fc08003f813c07c037), (908,0x4e026007e83e41dc0ec072035019e0c104202040fe041)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d50053c11c4014f046f0053c12cc014f04ad0053c0f7c014f06a50053c12bc014f04b50053c12f4014f04c70053c133c014f04d70053c137c014f04e90053c13cc014f05010053c143c014f00650053c1414014f050b0053c1464014f05230053c1984014f05330053c14b4014f053b0053c1534014f048f0053c1234014f05930053c19dc014f058f0053c161c014f04870053c15d4014f05470053c154c014f05590053c1594014f056f0053c15e4014f05810053c1c5c014f071b0053c1994014f03c70053c0f74014f055f0053c15a4014f068b0053c0eec014f03b90053c1504014f050d0053c140c014f04f70053c13bc014f02b30053c0934014f00ef0053c0804014f00a70102c0b74040b02d70102c09d4040b073f0102c122c040b017b0102c0614040b01e70102c1c2c04190201810080816040a06748106c121c041b04770106c1234041b03dd0106c1204041b04890106c1a74041b05710106c159c041b04830106c153c041b04f90106c11e4041b04d50106c11c4041b046f0106c12cc041b04ad0106c0f7c041b06a50106c12bc041b04b50106c12f4041b04c70106c133c041b04d70106c137c041b04e90106c13cc041b05010106c142c041b05190106c148c041b06610106c14b4041b053b0106c151c041b05530106c157c041b055d0106c1554041b054d0106c1564041b05690106c1a2c041b03bb0106c152c041b053f0106c14c4041b06630106c1494041b051b0106c143c041b00650106c1414041b02b30106c123c041b05930106c19dc041b058f0106c161c041b05750106c1594041b056f0106c15e4041b05810106c15f4041b05890106c14cc041b07170106c1cb4041b04950106c1b5c041b06810106c0ee4041b022f0106c19d4041b023d0106c0844041b03830106c0304041b01c70106c0eb4041b028b0106c0dfc041b020d0239c00d408e70041023940846090602118240808460a9e02118244808460d3a021182b8808460ace021182ae808460aaa021182a5808460a7e02118298808460cc602118292808460a360211827c8084608ee0211823c8084609aa021182388084608de0211825980846095a021181ef808460d4a0211825780846096a0211825e80846098e021182678084609ae0211826f8084609d202118279808460a02021182878084600ca02118282808460a160211828c808460a4602118330808460a6602118296808460a76021182a680846091e02118246808460b260211833b808460b1e021182c380846090e021182ba808460a8e021182a9808460ab2021182b2808460ade021182bc808460b020211838b808460e360211833280846078e0211823a808460e8202118108808a2045f04870117c11dc045f048d0117c0f74045f04810117c1224045f069d0117c15c4045f05670117c120c045f054f0117c13e4045f04790117c1354045f04710117c11bc045f04b30117c12b4045f03df0117c1a94045f04af0117c12d4045f04bd0117c131c045f04cf0117c135c045f04df0117c13a4045f04f30117c1404045f050b0117c1464045f05230117c1984045f052d0117c14ec045f05470117c154c045f055f0117c1574045f05550117c1534045f05590117c15a4045f068b0117c0eec045f054b0117c14fc045f05310117c198c045f05250117c146c045f050f0117c0194045f05050117c0acc045f072d0117c1254045f05330117c123c045f05930117c19dc045f058f0117c161c045f05750117c1594045f056f0117c15e4045f05810117c1c5c045f071b0117c1994045f03c70117c0ee4045f022f023dc030408f70475023dc1d040431022f8243808be08ee022f8246808be07ba022f8240808be0912022f834e808be0ae2022f82b3808be0906022f82a7808be09f2022f823c808be09aa022f8238808be08de022f8259808be095a022f81ef808be0d4a022f8257808be096a022f825e808be098e022f8267808be09ae022f826f808be09d2022f8279808be0a02022f8285808be0a32022f8291808be0cc2022f8296808be0a76022f82a3808be0aa6022f82af808be0aba022f82aa808be0a9a022f82ac808be0ad2022f8345808be0776022f82a5808be0a7e022f8298808be0cc6022f8292808be0a36022f8287808be00ca022f8282808be0566022f8247808be0b26022f833b808be0b1e022f82c3808be0aea022f82b2808be0ade022f82bc808be0b02022f82be808be0b12022f8299808be0e2e022f8396808be092a022f836b808be0d02022f80e3808be0392022f83a1808be0b06022f831d808be0af6022f82fa808be0326022f8083808be0aae022f82ef808be0c520560810cc0e0c04330229010cc08ac04330213010cc08640c5d00ef8243803be08ee00ef8246803be07ba00ef8240803be091200ef834e803be0ae200ef82b3803be090600ef82a7803be09f200ef823c803be09aa00ef8238803be08de00ef8259803be095a00ef81ef803be0d4a00ef8257803be096a00ef825e803be098e00ef8267803be09ae00ef826f803be09d200ef8279803be0a0200ef8285803be0a3200ef8291803be0cc200ef8296803be0a7600ef82a3803be0aa600ef82af803be0aba00ef82aa803be0a9a00ef82ac803be0ad200ef8345803be077600ef82a5803be0a7e00ef8298803be0cc600ef8292803be0a3600ef8287803be00ca00ef8282803be0a1a00ef8281803be09ee00ef8277803be056600ef8299803be091e00ef82c9803be0cee00ef82c7803be0b0e00ef82ba803be0aca00ef82b7803be0af200ef82c0803be0e2e00ef838d803be0cca00ef81e3803be092e00ef824c803be09ea00ef8275803be09c200ef826c803be09a600ef8264803be097e00ef825b803be096200ef8254803be094200ef824e803be095600ef81dc803be06fa00ef834b803be08ea00ef83a0803be014e00ef816e803be045200ef8115803be042600ef8108803be0c5e00ef810c819d2014f04ef0053c1afc014f023d0053c08fc014f06750053c1acc0c81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x23d828c808f60a46023d8330808f60a5a023d829d808f60a8e023d82a9808f60ab2023d82b2808f60ade023d82bc808f60afa023d82c2808f60b22023d834e808f60ae2023d82b3808f60aba023d82aa808f60a96023d829f808f60a66023d82a0808f60a9a023d82c7808f60b0e023d82c0808f60e2e023d8343808f60b16023d81cd808f60762023d8396808f6092a023d81ee808f60abe023d82b4808f60d16023d81dd808f60a62023d8331808f60a4a023d828e808f60c82023d82bd808f60326023d80c5808f60aae023d8248808f60c52023d81bc808f60ac2023d80d6808f60346023d8288808f60926023d8150808f6065a023d81a2808f606c6023d8192808f60c46023d8293808f6061a023d808781212045f03910117c0204045f007d0117c01fc045f058b0117c1394045f04db0117c1be4045f07310117c0dd4045f03790117c166c045f05970117c1a24045f018b0117c18ec0af5020d836b808360d02020d8102808360af6020d831d808360b06020d80d4808360bfe020d82b080836020e020d8314808360bae05568102c1a04040b05f50102c064c040b01070102c155c040b05df0102c18a40ac100ef81c7803be00ee00ef803a803be0c0200ef82fb803be0b0600ef831d815ea014f04830053c1204014f054f0053c1224014f069d0053c15c4014f05670053c1574014f05550053c152c014f053f0053c14c4014f06630053c1494014f051b0053c13e4014f04770053c11e4014f) (ReplayFast.packedGroup 2 0x8f6091e023d8246808f60b26023d833b808f60912023d8243808f60aea023d8241808f60902023d82a7808f609f2023d823b808f608f2023d826a808f608e2023d8237808f60966023d8256808f607be023d8352808f6095e023d825a808f6097a023d8263808f6099e023d826b808f609be023d8274808f609e6023d8280808f60a16))))
def a1 : List (Nat × Nat) := [(83,0x3b816809004000d005c010), (119,0x4d426609701ec0ee06e01f00c005e00e), (256,0x19e0af051024811e084), (258,0x9684ac14e03f81ec0ee06e033814009e00e), (262,0x9a84cc25a12b05380fe07b03b814009e00e), (264,0xbe05a028012008e04380d003c010), (268,0x1e40de06a02f816e0a004f824811c08b), (279,0x39689f04f027013308b04500f2072035019e0c105102100fe07b03b810406202f), (286,0xee07302d012007b03b8144068010)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12b837c804ae0e62012b81ba804ae06f6012b81bc804ae0b36012b8242804ae0b2e012b8399804ae0682012b81d3804ae0662012b819b804ae0d12012b829a804ae025601b28037c1cb400df04950037c121c00df04770037c123400df03dd0037c120400df04890037c1a7400df05710037c159c00df04830037c153c00df04f90037c11e400df04d50037c11c400df046f0037c12cc00df04ad0037c0f7c00df06a50037c12bc00df04b50037c12f400df04c70037c133c00df04d70037c137c00df04e90037c13cc00df05010037c142c00df05190037c148c00df06610037c14b400df053b0037c151c00df05530037c157c00df055d0037c155400df054d0037c156400df05690037c1a2c00df03b90037c02fc00df04970037c126400df049d0037c152c00df053f0037c14c400df06630037c149400df051b0037c143400df05030037c13d400df04eb0037c138400df04d90037c134c00df04c90037c12fc00df04b70037c12c400df04ab0037c12a400df04a10037c14cc00df048f0037c164c00df06770037c163c00df05870037c15d400df05650037c15bc00df05790037c160400df07170037c1a4400df038f0037c15f400df05890037c1b5c00df071b0037c199400df03c70037c161400df05910037c0eec00df04ed0037c0eb400df023b0037c190400df057b0037c17dc00df018b0037c01cc00df00750037c124400df006f0172c0e4405cb00810172c139405cb058b0172c0cc405cb06f90172c0de40e1d023b8396808ee092a023b8243808ee08ee023b8246808ee07ba023b8240808ee0912023b834e808ee0ae2023b82b3808ee0906023b82a7808ee09f2023b823c808ee09aa023b8238808ee08de023b8259808ee095a023b81ef808ee0d4a023b8257808ee096a023b825e808ee098e023b8267808ee09ae023b826f808ee09d2023b8279808ee0a02023b8285808ee0a32023b8291808ee0cc2023b8296808ee0a76023b82a3808ee0aa6023b82af808ee0aba023b82aa808ee0a9a023b82ac808ee0ad2023b8345808ee0772023b805f808ee092e023b824c808ee093a023b82a5808ee0a7e023b8298808ee0cc6023b8292808ee0a36023b8286808ee0a06023b827a808ee09d6023b8270808ee09b2023b8269808ee0992023b825f808ee096e023b8258808ee0956023b8254808ee0942023b8299808ee091e023b82c9808ee0cee023b82c7808ee0b0e023b82ba808ee0aca023b82b7808ee0af2023b82c0808ee0e2e023b8348808ee071e023b8287808ee00ca023b8282808ee0afa023b82c4808ee0dae023b838d808ee0cca023b81e3808ee0b0a023b82c8808ee09c6023b8276808ee0bce023b831d808ee0b06023b8367808ee09ca023b8126808ee0722023b8040808ee00fe023b82c5808ee09b6023b837c808ee0642023b811d80b96068202e5818e80b96066e02e581728188a049b04770126c11e4049b04d50126c11c4049b046f0126c12cc049b04ad0126c0f7c049b06a50126c12bc049b04b50126c12f4049b04c70126c133c049b04d70126c137c049b04f90126c120c049b04810126c153c049b04890126c1a74049b05710126c159c049b055d0126c1554049b054b0126c14fc049b05310126c198c049b05250126c146c049b050d0126c140c049b04f50126c13b4049b048f0126c1234049b05930126c19dc049b058f0126c161c049b04870126c15d4049b04e90126c13cc049b05010126c142c049b05190126c148c049b06610126c14b4049b053b0126c151c049b05530126c1564049b05650126c15bc049b05790126c1604049b057d0126c1624049b05330126c1534049b07170126c1cb4049b04950126c1b5c049b03dd0126c157c049b05690126c1a2c049b03b90126c02fc049b038f0126c125c049b04990126c1274049b04eb0126c1384049b04d90126c134c049b04c90126c12fc049b04b70126c12c4049b04ab0126c12a4049b04a10126c1a44049b063b0126c160c049b06cf0126c1394049b05e70126c143c049b00650126c1414049b06810126c1614049b05910126c0eec049b05410126c138c049b051d0126c01dc049b00750126c1c84049b00690126c180c049b06a30126c1444049b00550126c16a4049b02ad0126c0a7c049b04db0126c041c049b028f0126c09dc049b039b0126c1a1c049b02e30126c162c049b037b0126c0c84049b04850126c0d04049b010b0126c0cdc0a69022f805f808be045e00ee811ec1cb4047b0495011ec121c047b0477011ec1234047b03dd011ec1204047b0489011ec1a74047b0571011ec159c047b0483011ec153c047b04f9011ec11e4047b04d5011ec11c4047b046f011ec12cc047b04ad011ec0f7c047b06a5011ec12bc047b04b5011ec12f4047b04c7011ec133c047b04d7011ec137c047b04e9011ec13cc047b0501011ec142c047b0519011ec148c047b0661011ec14b4047b053b011ec151c047b0553011ec157c047b055d011ec1554047b054d011ec1564047b0569011ec1a2c047b03b9011ec029c047b00bf011ec125c047b0499011ec1274047b054b011ec14fc047b0531011ec198c047b0525011ec146c047b050d011ec140c047b04f5011ec13ac047b04e1011ec1364047b04d3011ec1324047b04bf011ec12dc047b04b1011ec12ac047b04a9011ec1284047b0533011ec123c047b0593011ec19dc047b058f011ec161c047b0575011ec1594047b056f011ec15e4047b0581011ec1c5c047b0691011ec15f4047b0589011ec1b5c047b0681011ec1614047b058d011ec1654047b0599011ec19ec047b0679011ec1c6c047b0665011ec0f1c047b0591011ec0eec047b0541011ec138c047b04ed011ec071c047b01c9011ec08bc047b00ef011ec0424047b020d011ec0e6c047b0687011ec162c047b023d0126c18ec049b05830126c1a24049b01a90126c124c049b05610126c0dd4049b06290126c155c049b018d0126c1244049b06bb0126c0c7c049b04850126c0d14049b010b0126c0ccc0a69) (ReplayFast.packedGroup 3 0x12b8280804ae0a16012b828c804ae0a46012b8330804ae0a5a012b829d804ae0a8e012b82a9804ae0ab2012b82b2804ae0ade012b82bc804ae0afa012b82c2804ae0b1a012b82ca804ae0b32012b833d804ae0cf2012b834e804ae0ae2012b82b3804ae0aba012b82aa804ae0a96012b829f804ae0a66012b82a6804ae0cee012b82c7804ae0b0e012b82c0804ae0e2e012b838d804ae0cca012b81e3804ae0b22012b81ee804ae0abe012b82b4804ae0d16012b81dd804ae0772012b82a0804ae0a62012b8331804ae0a4a012b828d804ae0a1a012b8281804ae09ea012b8275804ae09c6012b8276804ae0722012b8040804ae019e012b8065804ae00fa012b803f804ae0b16012b8272804ae09b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12b80f4804ae014e012b8396804ae092a012b8247804ae091a012b82c9804ae0912012b8243804ae0aea012b8241804ae0902012b82a7804ae09f2012b823b804ae08f2012b826a804ae08e2012b8237804ae0966012b8256804ae07be012b8352804ae095e012b825a804ae097a012b8263804ae099e012b826b804ae09be012b8274804ae09e6) (ReplayFast.packedGroup 0 0x12b811e804ae03d6))))
def a2 : List (Nat × Nat) := [(55,0x29c12e07702d014009003b80d005e010), (149,0x7702d012008003b00d0062010), (279,0x1cb44f827813809a84cc22c11404b81e40e406a033c1820a204201fc0f6077037010405e00e), (286,0x5f81dc0b40480200068010), (294,0x53825c0ee07382d014009001a00c005e010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d8345801760af2005d81dc801760776005d82be801760b02005d82c2801760e2e005d838d801760b22005d833280176078e005d839680176092a005d8032801760a0a005d802e801be076e006f80f9801be03ea006f80f8801be03de006f82c5801be0ad6006f8248801be0926006f839a801be0522006f838c801be0666006f8196801be0c46006f8320801be0646006f8183801be06960356802ec123c00bb048d002ec164c00bb0677002ec163c00bb0587002ec122400bb0487002ec15d400bb0483002ec120400bb054f002ec13e400bb0477002ec11e400bb04d5002ec11c400bb046f002ec12cc00bb04ad002ec0f7c00bb06a5002ec12bc00bb04b5002ec12f400bb04c7002ec133c00bb04d7002ec137c00bb04e9002ec13cc00bb0501002ec142c00bb0519002ec148c00bb0661002ec14b400bb053b002ec151c00bb0553002ec156400bb0565002ec15bc00bb0579002ec160400bb057d002ec162400bb069d002ec15c400bb0567002ec157400bb0555002ec152c00bb053f002ec14cc00bb054d002ec1c5c00bb072d002ec125400bb06d7002ec15a400bb055f002ec1a0400bb0585002ec163400bb0595002ec166400bb067b002ec19e400bb071b002ec199400bb03c7002ec164400bb03dd002ec125c00bb0499002ec14c400bb0663002ec149400bb051b002ec143400bb0503002ec13d400bb04eb002ec138400bb04d9002ec134c00bb04c9002ec12fc00bb04b7002ec12c400bb04a9002ec128400bb049d002ec12ac00bb068b002ec0eec00bb03b9002ec150400bb04e3002ec13b400bb005d0037c1b0c00df07350037c11fc00df048b0037c1a4400df00bf0037c1c2c00df006f0053c0424014f01d50053c071c014f020d00e4401be0102006f805f801be00ee006f803a801be00ce006f80f3801be038e006f81178072200cf01730033c05c400cf05fb0033c17c400cf05830033c18ec0af5005d824780176091a005d82c9801760cee005d82c7801760b0e005d824480176090e005d82ba801760906005d8240801760a9e005d827c8017608ee005d823c8017609aa005d82388017608de005d825980176095a005d81ef801760d4a005d825780176096a005d825e80176098e005d82678017609ae005d826f8017609d2005d8279801760a02005d8285801760a32005d8291801760cc2005d8296801760a76005d82a3801760aa6005d82ac801760aca005d82b7801760af2005d82c0801760afa005d82c4801760d3a005d82b8801760ace005d82ae801760aaa005d82a5801760a7e005d8299801760a9a005d838b801760e5a005d824a801760dae005d82b4801760abe005d8340801760e36005d833280176078e005d82c2801760b22005d81ee80176092e005d824c801760a62005d8331801760a4a005d828d801760a1a005d82818017609ea005d82758017609c2005d826c8017609a6005d826480176097e005d825b801760962005d8254801760942005d824e801760956005d8345801760776005d81dc801760ae6005d82a08017609c6005d82768017609ee005d805380176071e005d834880176017e005d811e80176039e005d80ea8017603ba005d81728017600de005d8033801760256005d803b8017600ea005d8126801760af6005d802b801760e3a005d802e8080e09b60203824d8080e0d4602038101808ee0b62023b8031808ee0b5a023b823a808ee020e023b8272808ee006e023b8343808ee04ee023b811d80c36008a030d82c580c3606f6056a8172c125c05cb04990172c127405cb04ab0172c12a405cb04a10172c1a4405cb05870172c160405cb071b0172c199405cb03c70172c0b7405cb02cb0172c0b8405cb02e50186c0204061b007d0186c01fc061b058b0186c1394061b04db0186c1be40e6102e581c780b960b0e02e582c080b960e3602e5833280b96078e02e582be80b960b1202e5803b80b9600ea02e5810880b9609ca02e5811d80b960bce02e5831d80b960e4202e582c180b960d4602e5830180b9600aa02e582d480b96020e02e5826d80b96073602e5834381cc20477038f011dc01d404770077011dc1c6c04770665011dc0f1c04770641011dc15ec0477071d011dc0174047706a3011dc16c404770107011dc0e6c04770687039740846071e0211803a80846070e0211803b808460d9e02118376808460b0602118351808460c760211802e815ea00cf023d0033c077400cf01d50033c073c00cf072d0033c125400cf04870033c11dc00cf048d0033c0f7400cf04810033c122400cf069d0033c15c400cf05670033c120c00cf054f0033c13e400cf04790033c135400cf04710033c11bc00cf04b30033c12b400cf03df0033c1a9400cf04af0033c12d400cf04bd0033c131c00cf04cf0033c135c00cf04df0033c13a400cf04f30033c140400cf050b0033c146400cf05230033c198400cf052d0033c14ec00cf05470033c154c00cf055f0033c157400cf05550033c153400cf05590033c15a400cf068b0033c0ee400cf00a70033c02fc00cf04970033c126400cf049d0033c152c00cf053f0033c14c400cf06630033c149400cf051b0033c143400cf05030033c13d400cf04eb0033c138400cf04d90033c134c00cf04c90033c12fc00cf04b70033c12c400cf04ab0033c12a400cf04a10033c14cc00cf048f0033c164c00cf06770033c163c00cf05870033c15d400cf05650033c15bc00cf05790033c160400cf07170033c1a4400cf038f0033c143c00cf00650033c141400cf057d0033c162400cf06d70033c1a0400cf05850033c164400cf03bb0033c150400cf04e30033c13b400cf051d0033c01bc00cf012b0033c01dc00cf00750033c093400cf057b0033c015c00cf071d0033c017400cf04db0033c126c00cf06a30033c0a3c00cf00670108c16c4042300630108c16b4042305110108c041c042304e50108c0ab40423029f0108c1a1c042302770108c0844047702e3011dc162c04770383011dc00dc0477037b011dc01140909) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6c70032c0cb400cb031f032040176095a005d827c8017607ba005d823b8017607be005d823880176090e005d823c8017608de005d824080176091a005d8241801760912005d8247801760d4a005d82ba8017609aa005d8259801760a9e005d82c9801760d3a005d8257801760cee005d82b880176096a005d82c7801760ace005d825e801760b0e005d82ae80176098e005d82aa80176099e005d82a58017609ae005d829f8017609be005d82988017609d2005d83318017609e6005d8292801760a02005d828d801760a16005d8287801760a32005d8291801760cc2005d8296801760a66005d829d801760a8e005d82a6801760aa6005d82ac801760abe005d82b2801760ad2005d82b7801760ae6) (ReplayFast.packedGroup 2 0x3bb058700eec15f403bb058100eec162403bb057b00eec18ec0b05012b81d1804ae05fe012b818c804ae062e012b831c804ae0c62062e8053c0c54014f03130317401be0e1e006f8363801be065e006f81928188a002300750008c01dc002300550008c018c0d45000d800680046002206a28032c1c3c00cb))))
def a3 : List (Nat × Nat) := [(6,0x55402780bc01e004), (8,0x155025c0ae03700f806002f01680a401c004), (46,0x5a0240068010), (50,0x13804001fa0f907903c41dc0e406802c0144070), (51,0x9a84cc17007802000e206e02800c0056027), (55,0x13804001f20f107703ac1c80d406802c0108070), (83,0x1e40e106f835019e092), (149,0x4001f60f707903c41c20de06a033c140092), (238,0x3a11c640d4066), (264,0x2aa09a84cc22e09703b817c0b0037010407c03001780b401c004)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e1005dc153401770715005dc0594017705a5005dc1a7401770571005dc159c0177055f005dc15a40177068b005dc0ee4017700bf005dc02ec02b703f500adc0f8402b706d900adc1c9402b7034f01b24055e07d2015781ea8055e07da015782d28055e07ca015783108055e0d3a015782b88055e0ace0157830f8055e0a9e015783088055e09aa015783078055e079a015782598055e0406015782568055e095e0157825a8055e097a015782638055e099e0157826b8055e09be015782748055e09e60157827e8055e0a120157828a8055e0a420157832f8055e0dbe015782a38055e0aa6015782af8055e0dc2015782a68055e0ab2015782b48055e0d16015781dc8055e0776015781f78055e0b260157833b8055e0b1e015782c38055e0aea015782b28055e0ade015782bc8055e0b02015782bd8055e0e2a015780b28055e0d7a015782be8055e0b12015783818055e02fe015780ee8055e02ae015b81eb8056e0722015b80888056e0cc2015b82918056e0a32015b82858056e09fe015b827a8056e09d6015b82708056e09b2015b82698056e0992015b825f8056e096e015b82588056e02b6017d81ed805f6001a017d8390805f600ea017d802a81a8a02cb03c700b2c1bbc02cb06af03324056e02ca015b81fa8056e0c42015b830e8056e07de015b81f68056e0b26015b833b8056e0b1e015b81f48056e0aea015b830f8056e07ca015b82a78056e0c22015b81ea8056e09aa015b83078056e079a015b82598056e0406015b82568056e095e015b825a8056e097a015b82638056e099e015b826b8056e09be015b82748056e09e6015b827e8056e0a12015b828a8056e0a42015b832f8056e0dbe015b82a38056e0aa6015b82ac8056e0aca015b82b78056e0af2015b80ee8056e0bd2015b81d48056e0b4a015b834e8056e0ae2015b82b38056e0abe015b83708056e0a9a015b82b48056e0d16015b81dd8056e04de015b83648056e0772015b81648056e05be015b816e8056e0b0e015b82c08056e0af6015b80cf8056e0d86015b80ad805f606ce017d81b2805f6075a017d81a3805f6069a017d81f8805f60c5e017d82ab805f602b2017d804d805f603fa017d831c805f60332017d81ce805f6023a017d818d80f9a02cb03ef00b2c0fb402cb059300b2c19dc02cb058f00b2c188402cb03e900b2c15d402cb061f00b2c0f9402cb054f00b2c184402cb03d500b2c135402cb060f00b2c0f3402cb04b300b2c080c02cb04ad00b2c12bc02cb04b500b2c12f402cb04c700b2c133c02cb04d700b2c137c02cb04e900b2c13cc02cb04fd00b2c142402cb051500b2c148402cb065f00b2c1b7c02cb054700b2c154c02cb055900b2c159402cb056f00b2c15e402cb01dd00b2c169402cb069d00b2c15c402cb056700b2c157c02cb06e100b2c153402cb056900b2c1a2c02cb03bb00b2c09bc02cb03d900b2c059402fb03b900bec0b4402fb02d700bec0b2402fb02dd00bec0e4402fb058700bec160402fb057d00bec162402fb057b00bec1c5402fb070300bec079c02fb017d0117c0444045f06610117c148c045f05190117c142c045f04ff0117c13d4045f04eb0117c1384045f04d90117c134c045f04cb0117c0ed4045f01f30117c1c4c045f06810117c071c045f01c90117c0f84045f03ad0117c06ac045f01a90117c1804045f023f0117c0a34045f03e30117c1584045f027d0117c1b94045f005d0117c02bc045f005100384056e07d2015b81ea8056e07da015b82d28056e07ca015b83108056e0d3a015b82b88056e0ace015b830f8056e0a9e015b83088056e09aa015b83078056e079a015b82598056e0406015b82568056e095e015b825a8056e097a015b82638056e099e015b826b8056e09be015b82748056e09e6015b827e8056e0a12015b828a8056e0a42015b832f8056e0dbe015b82a38056e0aa6015b82af8056e0dc2015b82a68056e0ab2015b82b48056e0d16015b81dd8056e0772015b81688056e05be015b830d8056e0c3a015b82a58056e07de015b82c98056e0cee015b82c78056e0b0e015b82ba8056e0aca015b82b78056e0af2015b82c08056e0af6015b838a8056e021a015b82be8056e0b12015b83818056e03ba015b82f48056e03ce015b80c38056e0742015b83928056e0e82015b80538056e07ea015b81e98056e07ce015b80f98056e008a015b809f8056e0392015b81cf8056e0762015b83448056e06c603f280abc0b2402af02df00abc12b402af060f00abc0f3402af04b300abc044402af066100abc148c02af051900abc142c02af04ff00abc13d402af04eb00abc138402af061100abc0f5402af04d500abc136402af04d300abc132402af04bf00abc12dc02af04b100abc0fbc02af062100abc187c02af05a500abc09dc02af027300abc0f6402af03db00abc003402af070100abc1b3c02af03d300abc02fc02af00bb00abc1d0402af03f500abc0f8402af06d900abc0d3c06c9015181f5805460b72015181ea8054607da015182d2805460b6e01518310805460d3a015182b8805460ace0151830f805460a9e015183088054609aa0151830780546079a015182598054604060151825680546095e0151825a80546097a0151826380546099e0151826b8054609be015182748054609e60151827e805460a120151828a805460a420151832f805460dbe015182a3805460aa6015182af805460dc2015182a6805460ab2015182b4805460d16015181dd805460aea015182b2805460ade015182bc8054607de015182c9805460cee015182c7805460c32015183098054602e2015180b980546074a015180ab8054602b6015180a8808be07e2022f81eb808be03ba022f814c808be048e022f813b808be02ca03d88088c1b840223054b0088c14fc0223061d0088c186c0223052d0088c14cc022305410088c149c022305b5029a40436021a01118088808be0a6a022f8293808be0a82052e8101c18340407060b0101c1294040704a70101c127c040704a30101c16840935) (ReplayFast.packedGroup 3 0x15b805d8056e07b6015b83618056e0b4a015b834e8056e0ae2015b82b38056e0abe015b82b48056e0d16015b81dc8056e07ea015b83928056e06ca015b81b38056e069e015b81a68056e07c2015b83178056e016a015b81af80f8a01770611005dc0f54017704d5005dc183c017703cd005dc12cc01770203005dc12b4017704af005dc12d4017704bd005dc131c017704cf005dc135c017704df005dc13a4017704f3005dc13f401770509005dc145401770521005dc197c017703ef005dc0fb401770593005dc19dc0177058f005dc161c01770621005dc0fa401770575005dc187c017703e5005dc153c017706df005dc151c01770553005dc156401770565005dc15bc01770579005dc16040177))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15b826b8056e09be015b82748056e09e6015b827e8056e0a12015b828a8056e0a42015b832f8056e07da015b82c98056e0cee015b82c78056e0b0e015b83108056e07d2015b82ba8056e0c3e015b81f28056e0a9e015b836f8056e0a8e015b82a98056e0ab2015b82b28056e0ade015b82bc8056e0b02015b83708056e0a9a015b838a8056e02ca) (ReplayFast.packedGroup 1 0x15b81f78056e0c22015b81ea8056e09aa015b83078056e079a015b82598056e0406015b82568056e095e015b825a8056e097a015b82638056e099e))))
def a4 : List (Nat × Nat) := [(93,0x80039c17c09004280fc05e010), (134,0x1a78ce60cc06401c40a204f), (136,0xcea085), (168,0x2e00f0048021410006e0280124060010), (171,0xb882c4120085038819807c010), (173,0x80039c17c09004281f807e010), (178,0x673133033810a04f), (257,0xaa4085)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22f81f1808be07b6022f8156808be0d86022f811f81afa023b0187008ec0fbc023b03ed008ec164c023b0677008ec163c023b0587008ec1884023b03e9008ec15d4023b061f008ec0f94023b054f008ec1844023b03d5008ec1354023b060f008ec0f34023b04b3008ec080c023b04ad008ec12bc023b04b5008ec12f4023b04c7008ec133c023b04d7008ec137c023b04e9008ec13cc023b04fd008ec1424023b0515008ec1484023b065f008ec1b7c023b0547008ec154c023b0559008ec1594023b056f008ec15e4023b0581008ec15ec023b061b008ec1874023b06e1008ec152c023b054d008ec1c54023b010d008ec055c023b00c7008ec15f4023b0589008ec1c0c023b017f008ec1694023b069d008ec15c4023b0567008ec157c023b0569008ec1a2c023b03bb008ec0ee4023b0111008ec1984023b0523008ec1464023b050b008ec13fc023b04f5008ec13ac023b04e1008ec1364023b04d3008ec1324023b04bf008ec12dc023b04b1008ec0fd4023b011d0117c0ae4045f02b50117c0ac4045f03db0117c0f84045f03e30117c0034045f0081034a40476030e011d8370804760c22011d81ea8047609aa011d830780476079a011d8259804760406011d825680476095e011d825a80476097a011d826380476099e011d826b8047609be011d82748047609e6011d827e804760a12011d828a804760a42011d832f804760dbe011d82a68047607de011d81f6804760b26011d833b804760b1e011d82c3804760c42011d81f4804760aea011d830f8047607ca011d82a7804760a8e011d82a9804760ab2011d82b2804760ade011d82bc804760b02011d82bd804760e2a011d830d804760c3a011d82a580476021a011d81fa80476042a011d80b2804760e4a011d836c8047602ae011d806380476033e011d80c0804760afa011d82c2804760b1a011d82ca804760b32011d833d804760b4a011d834e804760ae2011d82b3804760abe011d82b4804760d16011d81dc804760222011d8330804760a46011d828c804760a16011d827f8047609ea011d82758047609c6011d81b28047606ce011d81d6804760c86011d81a380476069e011d81a6804760c92011d81f88047607c2011d8317804760aae011d83738047603fa011d80498047606b2011d81af804760c72011d80438047602b2011d82cd8047607c6011d80cc804760152011d81ce80476023a022f806f808be07ce022f81c280c6a042b03e9010ac0f54042b03ed010ac1694042b03e5010ac1884042b069d010ac15c4042b0567010ac187c042b054f010ac1844042b04d5010ac183c042b03cd010ac12cc042b0203010ac12b4042b04af010ac12d4042b04bd010ac131c042b04cf010ac135c042b04df010ac13a4042b04f3010ac13f4042b0509010ac1454042b0521010ac197c042b06df010ac151c042b0553010ac157c042b06e1010ac1534042b0559010ac15a4042b068b010ac0eec042b03b9010ac0444042b0661010ac148c042b0519010ac142c042b04ff010ac13d4042b04eb010ac1384042b04d9010ac134c042b04c9010ac1304042b0617010ac1854042b03b7010ac0dcc042b02e1010ac0b54042b02db010ac0dbc042b03e7010ac0fc4042b0727010ac04f4042b06a9010ac050c042b0049010ac0e7c042b022301e8404f60c2e013d8309804f6073a013d8090804f6042a04b88063c1b84018f06110063c0f54018f04d50063c183c018f03cd0063c12cc018f02030063c12b4018f04af0063c12d4018f04bd0063c131c018f04cf0063c135c018f04df0063c13a4018f04f30063c13f4018f05090063c1454018f05210063c197c018f06df0063c1534018f07150063c0fa4018f03ed0063c1694018f03e50063c1884018f069d0063c15c4018f05670063c187c018f054f0063c151c018f05530063c157c018f05590063c15a4018f068b0063c0eec018f03b90063c0444018f06610063c148c018f05190063c142c018f04ff0063c13d4018f04eb0063c1384018f04d90063c134c018f04c90063c1304018f06170063c184c018f03990063c031c027b00c5009ec05f4027b03f5009ec056c027b0373009ec0b84027b02db009ec0dbc027b03e7009ec0fc4027b0727009ec04f4045f01210117c0e74045f0215025c405f60732017d8308805f607aa017d826a805f60c1e017d81e6805f60966017d8101805f6095a017d8257805f6096a017d825e805f6098e017d8267805f609ae017d826f805f609d2017d8279805f609fa017d8284805f60a2a017d8290805f60cbe017d81f7805f607da017d82c9805f60cee017d82c7805f60b0e017d8310805f607d2017d82ba805f60c3e017d81f2805f60a9e017d836f805f60a8e017d82a9805f60ab2017d82b2805f60ade017d82bc805f60b02017d8370805f60a9a017d838a805f602ca017d82d2805f60d3a017d82b8805f60ace017d82af805f60ad2017d8345805f60772017d8088805f60cc2017d8291805f60a32017d8285805f609fe017d827b805f6017e017d8060805f6017a017d81ed805f607a6017d81f0805f60d86017d8103805f6047e06be80abc184402af03d500abc135402af060f00abc0f3402af04b300abc080c02af04ad00abc12bc02af04b500abc12f402af04c700abc133c02af04d700abc137c02af04e900abc13cc02af04fd00abc142402af051500abc148402af065f00abc0fbc02af03ed00abc164c02af067700abc163c02af058700abc188402af03e900abc15d402af061f00abc0f9402af054f00abc1b7c02af054700abc154c02af055900abc159402af056f00abc15e402af058100abc1b8402af054d00abc15ec02af071500abc059402af05a500abc1a7402af057100abc159c02af055f00abc15a402af068b00abc0eec02af03b900abc0b7402af02df00abc0b2402af015700bec02ec02fb03db00bec056c02fb00c100bec02f402fb00b900bec0f4c02fb03e100bec0f8c02fb020700bec1d0402fb022900bec08ac02fb021300bec086c0c5d) (ReplayFast.packedGroup 3 0xc7828a8031e0a4200c7832f8031e0dbe00c782a38031e0aa600c782ac8031e0aca00c782b78031e0af200c782be8031e0b1200c782c38031e0b0200c782d28031e0d3a00c782b88031e0ace00c782af8031e0dc200c782a68031e0ad200c783458031e077600c781dc8031e022200c783308031e0a4600c7828c8031e0a1600c7827f8031e09ee00c7827a8031e09d600c782708031e09b200c782698031e099200c7825f8031e096e00c782588031e0a9600c7830e8031e0c3600c780ee8031e0af600c7838a8031e0e0600c780868031e02ca00c780ab8031e018e011d808e808be076a022f80f9808be0e26022f8340808be038e022f81f0808be0392022f8106808be0356022f81be808be001a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc780c38031e030a00c781f78031e07da00c782c98031e0cee00c782c78031e0c4200c781f48031e0aea00c7830f8031e07ca00c782a78031e0c2200c781ea8031e09aa00c783078031e079a00c782598031e040600c782568031e095e00c7825a8031e097a00c782638031e099e00c7826b8031e09be00c782748031e09e600c7827e8031e0a12) (ReplayFast.packedGroup 0 0x31e03ce))))
def a5 : List (Nat × Nat) := [(99,0x2e209004281c40cc010), (158,0x8601700a004281e40c2059), (190,0x39c16009004281fc07e010), (266,0xb004041fe090042814009e010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4bf005ec12dc017b04b1005ec1864017b0615005ec05fc017b0187005ec031c017b05e1005ec160c017b00bd008ec0fd4023b0215008ec02d4023b011d0091c0b24024702c50091c0ae4024702b50091c0ac40247069f0091c0f6c024703e10091c0f8c0247007d0091c00340d29011d80c3804760c42011d834e804760ae2011d81f78047607d2011d82ba804760dc2011d83088047607aa011d826a804760c1e011d81e6804760966011d810180476095a011d825780476096a011d825e80476098e011d82678047609ae011d826f8047609d2011d82798047609fa011d8284804760a2a011d8290804760cbe011d836f804760a9a011d830f8047607ca011d82a7804760a8e011d82a9804760286011d830d804760c3a011d82a580476021a011d805e8047607ea011d810a8047607da011d82c9804760cee011d82c7804760b0e011d82ac804760aca011d82b7804760af2011d82c08047602ca011d8392804760db2011d82be804760b12011d8063804760bc2011d82c1804760386011d80cf804760b0a011d82c6804760b2a011d82cc804760cf6011d82d2804760ace011d82af804760ad2011d8345804760776011d81dc804760222011d8330804760a46011d828c804760a16011d827f8047609ea011d82758047609c2011d826c8047609a6011d8264804760982011d830b804760c26011d83668047606ca011d81b3804760d96011d82cd80476075a011d81d88047606ba011d8317804760ac2011d80fc8047607c6011d83188047606a2011d831b804760692011d80548047607c2011d81f8804760d1e011d804a80476029e011d80cd804760332011d829a804760312011d82a08047607be011d8297804760a4e011d8091804760972011d81498085a016b060f005ac187c016b03ef005ac1844016b03d5005ac1354016b03cd005ac12cc016b0203005ac12b4016b04af005ac12d4016b04bd005ac131c016b04cf005ac135c016b04df005ac13a4016b04f3005ac13f4016b0509005ac1454016b0521005ac197c016b03ed005ac164c016b0677005ac163c016b0587005ac1884016b03e9005ac15d4016b03e5005ac153c016b06df005ac151c016b0553005ac1564016b0565005ac15bc016b0579005ac1604016b069d005ac15c4016b06e1005ac1534016b0143005ac0594016b03f5005ac1c94016b06d9005ac1694016b0567005ac157c016b0569005ac1a2c016b03b9005ac0e64016b0365005ac0d9c016b06cb005ac0d74016b062f005ac0f8c016b0351005ac02d407c100bd81f7802f607da00bd82c9802f60cee00bd82c7802f60c4200bd81f4802f60aea00bd830f802f607ca00bd82a7802f60c2200bd81ea802f609aa00bd8307802f6079a00bd8259802f6040600bd8256802f6095e00bd825a802f6097a00bd8263802f6099e00bd826b802f609be00bd8274802f609e600bd827e802f60a1200bd828a802f60a4200bd832f802f60dbe00bd82a3802f60aa600bd82ac802f60aca00bd82b7802f60af200bd82be802f60b1200bd8063802f60bc200bd82c1802f60b0e00bd82c0802f60d3a00bd82b8802f60dc200bd82a6802f6028600bd80b2802f60b4a00bd82b3802f60abe00bd82b4802f60d1600bd81dd802f6077200bd808e802f6073200bd805f802f6018200bd805e8055e0172015781ed8055e07a6015781f08055e07c6015783618055e040e015783a08055e04a2015781338055e05ba015781158055e04520157810d8055e0426062e808ec1884023b069d008ec15c4023b03ef008ec0fa4023b0575008ec1b84023b0611008ec0f54023b04d5008ec183c023b03cd008ec12cc023b0203008ec12b4023b04af008ec12d4023b04bd008ec131c023b04cf008ec135c023b04df008ec13a4023b04f3008ec13f4023b0509008ec1454023b0521008ec197c023b06df008ec1534023b061f008ec0f94023b054f008ec151c023b0553008ec050c023b0567008ec157c023b0559008ec15a4023b0681008ec0fb4023b05a5008ec1a2c023b03b9008ec07cc023b03b5008ec031c023b01e7008ec0614023b061b008ec1874023b054b008ec0434023b0593008ec19dc023b058f008ec161c023b0565008ec15bc023b0579008ec1604023b057d008ec1624023b0703008ec0eec023b0111008ec1984023b0523008ec1464023b050b008ec13fc023b04f5008ec13ac023b04e1008ec1364023b04d3008ec1324023b04bf008ec12dc023b04b1008ec1c4c023b01c9008ec071c023b03e1008ec0834023b0193008ec0034023b0557008ec0f6c023b0629008ec0acc023b0561008ec047402af01ad01f14050e078a014382a18050e0d7a0664808ec031c023b0709008ec0fa4023b03d5008ec0fb4023b05a5008ec0f94023b0621008ec1a74023b0571008ec159c023b061f008ec153c023b0611008ec1354023b060f008ec0f34023b04b3008ec080c023b04ad008ec12bc023b04b5008ec12f4023b04c7008ec133c023b04d7008ec137c023b04e9008ec13cc023b04fd008ec1424023b0515008ec1484023b065f008ec1b7c023b0547008ec154c023b055f008ec1b84023b054d008ec1564023b0569008ec1a2c023b03b9008ec07cc023b03b5008ec0fbc023b0593008ec19dc023b058f008ec15d4023b0565008ec15bc023b0579008ec15f4023b0589008ec1784023b0583008ec179c023b01e7008ec061c023b0185008ec0ea4023b0587008ec1604023b03bb008ec0444023b0661008ec148c023b0519008ec142c023b04ff008ec13d4023b04eb008ec1384023b04d9008ec134c023b04c9008ec12fc023b04b7008ec12c4023b054b008ec1874023b061b008ec0434023b0165008ec1a04023b01c9008ec071c023b020d008ec0eb4023b05ed008ec062c023b0193008ec0df4023b000d008ec0fc4023b0557008ec0f6c023b0291008ec18a4023b06c3008ec0944023b0561008ec099c023b06b1008ec176c023b02df008ec0cac023b0357008ec0e74023b0303008ec050c07cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc782b88031e07de00c781f48031e0aea00c783708031e0c2200c781ea8031e09aa00c783078031e079a00c782598031e040600c782568031e095e00c7825a8031e097a00c782638031e099e00c7826b8031e09be00c782748031e09e600c7827e8031e0a1200c7828a8031e0a4200c7832f8031e0dbe00c782a68031e0c3e00c781f28031e0a9e00c782a38031e0aa600c780a18031e07da00c782d28031e0ace00c782af8031e0ab200c782b48031e0d1600c781dc8031e0c2e00c7830a8031e0c1a00c782b08031e005200c7809a8031e006e00c7810e8031e007e00c7811380f42017b061b005ec1874017b06e1005ec152c017b0611005ec0f54017b04d5005ec183c017b03cd005ec12cc017b0203005ec12b4017b04af005ec12d4017b04bd005ec131c017b04cf005ec135c017b04df005ec13a4017b04f3005ec13f4017b0509005ec1454017b0521005ec197c017b0621005ec1a74017b0571005ec0fbc017b03e9005ec15d4017b06df005ec1534017b061f005ec0f94017b054f005ec151c017b0553005ec050c017b010d005ec0fb4017b0593005ec19dc017b058f005ec161c017b0559005ec1594017b056f005ec15e4017b0581005ec15f4017b0589005ec1c0c017b05a5005ec159c017b055f005ec15a4017b068b005ec0eec017b03b9005ec0444017b0661005ec148c017b0519005ec142c017b04ff005ec13d4017b04ed005ec13ac017b04e1005ec1364017b04d3005ec1324017b) (ReplayFast.packedGroup 0 0xc781f18031e07a600c783108031e0d3a))))
def a6 : List (Nat × Nat) := [(90,0x4001d609004281f807e010), (94,0x17104802140e2010), (99,0x4781b40bc05d028013c09004280f802000e), (161,0xde06c713289381e404e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8182bc802060afa008182c4802060b0e008182c0802060b4a008182b3802060abe008182b4802060d16008181dd80206077200818088802060cc200818291802060a32008182858020609fe0081827a8020609da008182a5802060c3a0081830d8020607520081838180206021a0081805e80206023a008180f9802060102008580b88021602e6008580a8802160a4e00858297802160a820085829a8021602c6008580b48021602ce008580ee802160b06008581ec8021607e6008580a9802160dee0085813b80f5a010303e90040c0f54010303ed0040c1694010303e50040c18840103069d0040c15c4010305670040c187c0103054f0040c1844010304d50040c183c010303cd0040c12cc010302030040c12b4010304af0040c12d4010304bd0040c131c010304cf0040c135c010304df0040c13a4010304f30040c13f4010305090040c1454010305210040c197c010306df0040c151c010305530040c157c010306e10040c1534010305590040c15a40103068b0040c0ee40103011d0040c07cc010300bd0040c186c0103061d0040c152c010303ef0040c15d4010301430040c0434010305930040c19dc0103058f0040c161c010305650040c15bc010305790040c16040103057d0040c1624010307030040c0ea4010303bb0040c0444010306610040c148c010305190040c142c010304ff0040c13d4010304ed0040c13ac010304e30040c1864010306150040c184c010303910040c0204010b00870042c0214026b03db009ac0f5c026b03d9009ac04d402b3064100acc08e402b306e700acc092402b303a500acc0b3c02b3017700acc0e9c04ad013581d4804d60c320135830a804d60c260135834f804d6049e01358167804d60cce01358123804d6074e013581d2805da023b03a9008ec1844023b03d5008ec1354023b060f008ec0f34023b04b3008ec080c023b04ad008ec12bc023b04b5008ec12f4023b04c7008ec133c023b04d7008ec137c023b04e9008ec13cc023b04fd008ec1424023b0515008ec1484023b065f008ec0fbc023b03ed008ec164c023b0677008ec163c023b0587008ec1884023b03e9008ec15d4023b061f008ec0f94023b054f008ec1b7c023b0547008ec154c023b0559008ec1594023b056f008ec15e4023b0581008ec1a74023b0571008ec1b84023b054d008ec050c023b0165008ec1694023b0567008ec157c023b0569008ec1a2c023b03bb008ec0ee4023b0111008ec1984023b0523008ec1464023b050b008ec13fc023b04f5008ec13b4023b04eb008ec138c023b0619008ec1854023b03f5008ec1b64023b0725008ec0474026b013500acc0e4402b3008700acc021402b303d900acc053c02b3036500acc0d9c02b3015700acc190402b3064d00acc194c0ccd015783218055e0c9206e680a7c1884029f061d00a7c1864029f061500a7c0b54029f036b00a7c1a7c029f025700a7c0e9c0675013581fa804d6017a0135830d804d60c3a01358370804d60a9601358308804d607aa0135826a804d60c1e013581e6804d6096601358101804d6095a01358257804d6096a0135825e804d6098e01358267804d609ae0135826f804d609d201358279804d609fa01358284804d60a2a01358290804d60cbe01358310804d60d3a013582b8804d607de013581f4804d60aea0135836f804d60a9a0135830f804d607ca013582a7804d60a8e013582a9804d6028601358086804d607da013582c9804d60cee013582c7804d60b0e013582ac804d60aca013582b7804d60af2013582c0804d60afa013582c4804d60e06013581d4804d60b4a013582b3804d60abe013582b4804d60d16013581dd804d607720135830c804d60c260135809a8053e076e014f816f8053e05b6014f81b78053e02e2014f81f88053e074a014f80ac8053e048e03d6809ac0fd4026b011d009ac183c026b061f009ac0fbc026b0611009ac0f54026b04d5009ac0f34026b04b3009ac080c026b04ad009ac12bc026b04b5009ac12f4026b04c7009ac133c026b04d7009ac137c026b04e9009ac13cc026b04fd009ac1424026b0515009ac1484026b065f009ac0fb4026b0593009ac19dc026b058f009ac161c026b0621009ac0fa4026b0575009ac0f94026b054f009ac1b7c026b0547009ac154c026b0559009ac1594026b056f009ac15e4026b0581009ac1a74026b0571009ac1b84026b054d009ac050c026b0165009ac1c94026b06d9009ac02f4026b061b009ac1874026b054b009ac0434026b057d009ac1624026b0703009ac0ea4026b0585009ac1634026b0595009ac1664026b067b009ac1694026b0567009ac157c026b0569009ac1a2c026b03b9009ac0d94026b0367009ac048c026b062f009ac0d34026b0349009ac15ec026b03f1009ac07f4026b014f00b84048e0752012383658048e06b2012382c18048e0b36012380b08048e03f20172808ec0fbc023b03ed008ec164c023b0677008ec163c023b0587008ec1884023b03e9008ec15d4023b061f008ec0f94023b054f008ec1844023b03d5008ec1354023b060f008ec0f34023b04b3008ec080c023b04ad008ec12bc023b04b5008ec12f4023b04c7008ec133c023b04d7008ec137c023b04e9008ec13cc023b04fd008ec1424023b0515008ec1484023b065f008ec1b7c023b0547008ec154c023b0559008ec1594023b056f008ec15e4023b0581008ec15f4023b0589008ec1a74023b0571008ec1b84023b054d008ec050c023b0703008ec1694023b0567008ec157c023b0569008ec1a2c023b03bb008ec0ee4023b0111008ec1984023b0523008ec1464023b050b008ec13fc023b04f5008ec13ac023b04e1008ec1364023b04d3008ec1324023b04bf008ec12dc023b04b1008ec132c023b0399008ec0b14023b02cb008ec0ae4023b02bb008ec0ad4023b02b1008ec0f6c023b03d3008ec0f84023b03e3008ec0034023b0081008ec1a54023b0079008ec031c023b0629008ec1b94023b0557008ec00fc023b001f008ec04dc006d) (ReplayFast.packedGroup 4 0x4bd0042c131c010b04cf0042c135c010b04df0042c13a4010b04f30042c13f4010b05090042c1454010b05210042c197c010b06df0042c151c010b05530042c157c010b06e10042c1534010b05590042c15a4010b068b0042c0eec010b00810042c0fac010b02750042c0f6c010b027b0042c0f5c010b00570042c0fbc010b05750042c050c010b01110042c1984010b05230042c1464010b050b0042c13fc010b04f50042c13ac010b04e10042c1364010b04d30042c1324010b04bf0042c12dc010b04b10042c0034010b05930042c19dc010b058f0042c1594010b056f0042c15e4010b057d0042c1624010b05870042c1604010b06ff0042c0ee4010b02df0042c0594010b07350042c152c010b061d0042c186c010b03a50042c0554010b05ef0042c0d14010b05270042c0bfc010b052f0042c0f9c010b05410042c1c9c010b05350042c170c010b05c70042c041c010b01090042c0524010b00750042c0314027d00818310802060d3a008182b88020607de008181f4802060aea00818370802060c22008181ea8020609aa0081830780206079a008182598020604060081825680206095e0081825a80206097a0081826380206099e0081826b8020609be008182748020609e60081827e802060a120081828a802060a420081832f802060dbe008182a6802060c3e008181f2802060a9e008182a3802060aa6008180a18020607da008182c9802060cee008182c7802060ab2008182b2802060ade))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3e50042c1884010b069d0042c15c4010b05670042c187c010b054f0042c1844010b04d50042c183c010b03cd0042c12cc010b02030042c12b4010b04af0042c12d4010b) (ReplayFast.packedGroup 0 0x42c0e9c010b03e90042c0f54010b03ed0042c1694010b))))
def a7 : List (Nat × Nat) := [(64,0x4802140e2010), (66,0x16209004282000da0690338140060010), (145,0x9f04d417008003fc1f60de06d833c17c0710370140082030), (167,0x45810107f83c01820b0056821408202c), (171,0x4500f707382c010a028)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b50011c12f4004704c70011c133c004704d70011c137c004704e90011c13cc004704fd0011c1424004705150011c14840047065f0011c1b7c0047054d0011c187c004703e50011c153c004705470011c154c004701430011c0fb4004705930011c19dc0047058f0011c1564004705650011c15bc004705790011c17a4004701dd0011c186c0047054b0011c1874004700090011c14d4004705410011c14bc004705270011c0394004700810011c0fac004705a50011c159c0047055f0011c15a40047068b0011c0eec004702790011c0f640047057d0011c1624004705870011c1604004702750011c0f6c004706ff0011c0444004706610011c148c004705190011c142c004704ff0011c13d4004704eb0011c1384004704d90011c134c004704c90011c12fc004704b70011c12c40047000d0011c09ec004703d70011c021c004700110011c07540047014d0011c0424004700570011c18ec004700850011c052c004703ad0011c008c017b0063005ec0ed4017b020500e44018e07d2006381ea8018e07da006382d28018e07ca006383108018e0d3a006382b88018e0ace0063830f8018e0a9e006383088018e09aa006383078018e079a006382598018e0406006382568018e095e0063825a8018e097a006382638018e099e0063826b8018e09be006382748018e09e60063827e8018e0a120063828a8018e0a420063832f8018e0dbe006382a38018e0aa6006382af8018e0dc2006382a68018e0ab2006382b48018e0d16006381dd8018e0772006381648018e05be006381f78018e0b260063833b8018e0b1e006382c38018e0aea006382b28018e0ade006382bc8018e0b02006380a18018e02ca006380408018e07d60063839a8018e07ea0063839280d92004703e90011c0f54004703ed0011c1694004703e50011c18840047069d0011c15c4004705670011c187c0047054f0011c1844004704d50011c183c004703cd0011c12cc004702030011c12b4004704af0011c12d4004704bd0011c131c004704cf0011c135c004704df0011c13a4004704f30011c13f4004705090011c1454004705210011c197c004706df0011c151c004705530011c157c004706e10011c1534004705590011c15a40047068b0011c0eec004703b90011c0b24004702df0011c0fbc004705930011c19dc0047058f0011c161c004705750011c15940047056f0011c15e4004705810011c050c004701650011c0204004703eb0011c1cd4004703a10011c1a040047036501fa400260102000981f58002607d2000981ea8002607da000982d28002607ca00098310800260d3a000982b8800260ace0009830f800260a9e000983088002609aa0009830780026079a000982598002604060009825680026095e0009825a80026097a0009826380026099e0009826b8002609be000982748002609e60009827e800260a120009828a800260a420009832f800260dbe000982a3800260aa6000982af800260dc2000982a6800260ab2000982b4800260d16000981dd8002604f2000981ec8002607de000982ba800260286000982c9800260cee000982c7800260aca000982b7800260af2000982be800260b12000982c3800260b020009813a8002607b60009837f80026022200098330800260a460009828c800260a160009827f8002609ea000982758002609c20009826c8002609a60009826480026097e0009825b800260962000980068002604f6000981eb80026010e00098008800260212000982f48002603ba000982e1800260012002380b58008e07e6002380318008e004601068043c0fa4010f03d50043c0fb4010f05a50043c0f94010f06210043c1a74010f05710043c159c010f061f0043c153c010f06110043c1354010f060f0043c0f34010f04b30043c080c010f04ad0043c12bc010f04b50043c12f4010f04c70043c133c010f04d70043c137c010f04e90043c13cc010f04fd0043c1424010f05150043c1484010f065f0043c1b7c010f05470043c154c010f055f0043c1b84010f054d0043c1564010f05690043c1a2c010f03bb0043c0204010f03eb0043c09d4010f03db0043c0ee4010f02df0043c02fc0169006381f48018e07aa006381f68018e0b4a006381f28018e0c420063834e8018e0ae2006382b38018e0c3e006382a78018e0c220063826a8018e0c1e006381e68018e0966006381018018e095a006382578018e096a0063825e8018e098e006382678018e09ae0063826f8018e09d2006382798018e09fa006382848018e0a2a006382908018e0cbe0063836f8018e0a8e006382a98018e0abe006383708018e0a9a006382ac8018e0ad2006383458018e0776006381dc8018e05920063816f8018e07de006382c98018e0cee006382c78018e0b0e006382ba8018e0aca006382b78018e0af2006382c08018e0286006380b28018e0742006383408018e0d9a03f48011c18840047069d0011c15c4004703ef0011c0fa4004705750011c1b84004706110011c0f54004704d50011c183c004703cd0011c12cc004702030011c12b4004704af0011c12d4004704bd0011c131c004704cf0011c135c004704df0011c13a4004704f30011c13f4004705090011c1454004705210011c197c004706df0011c15340047061f0011c0f940047054f0011c151c004705530011c050c004705a50011c0444004706610011c148c004705190011c142c004704ff0011c13d4004704eb0011c1384004704d90011c134c004704c90011c12fc004704b70011c12c4004703ed0011c159c0047055f0011c1564004705690011c1a2c004703bb0011c0204004703eb0011c09d4004703db0011c0034004705930011c19dc0047058f0011c15940047056f0011c15e40047057d0011c1624004705870011c1604004706ff0011c09e4004703d90011c0ee4004702d10011c0b74004706170011c18540047060d0011c03a4004706a10011c1a8c004705570011c018c004706290011c1ba4004705610011c0e04004700230043c089c07a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x381f28000e0c420003834e8000e0ae2000382b38000e0c3e000382a78000e0c220003826a8000e0c1e000381e68000e0966000381018000e095a000382578000e096a0003825e8000e098e000382678000e09ae0003826f8000e09d2000382798000e09fa000382848000e0a2a000382908000e0cbe0003836f8000e0a8e000382a98000e0abe000383708000e0a9a000382ac8000e0ad2000383458000e07760003813c8000e07b2000381f78000e0aea000380a18000e0b260003833b8000e0b1e000382b28000e0ade000382bc8000e0afa000382c48000e0b0e000382c08000e04ea000381ed8000e0dfe000380888000e0cc2000382918000e0a32000382858000e09fe0003827a8000e09d6000382708000e09b2000382698000e09920003825f8000e096e000382588000e001a0003813d8000e07ae000380438000e0022000380a68000e00f6000382f48000e03ba0003802b8000e0c160003831d8000e0e0a000381dc8000e05ae000381648000e0982000382a58000e0c3a0003830d8000e00120003829a8000e0a82000382978000e0a4e000380728000e0046000380aa8000e0296000380688000e075a0003802f8000e00c60003800180216032a008580c9802160972008581f0802160516008581078155a004706210011c1a74004705710011c0fbc004703e90011c15d4004706e10011c1844004703d50011c13540047060f0011c0f34004704b30011c080c004704ad0011c12bc0047) (ReplayFast.packedGroup 0 0x380408000e07d6000381f48000e07aa000381f68000e0b4a))))
def a8 : List (Nat × Nat) := [(1,0x7582c41200850368140060010), (49,0x1ec0b104802140fc010), (67,0x1d60b1048021407e010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2380e38008e041a002380858008e021e0023829a8008e0a4e002382a0814ba001303e90004c0f54001303ed0004c1694001303e50004c18840013069d0004c15c4001305670004c187c0013054f0004c1844001304d50004c183c001303cd0004c12cc001302030004c12b4001304af0004c12d4001304bd0004c131c001304cf0004c135c001304df0004c13a4001304f30004c13f4001305090004c1454001305210004c197c001306df0004c151c001305530004c157c001306e10004c1534001305590004c15a40013068b0004c0eec001303b90004c0b44001302d70004c0b24001302df0004c0b74001303ef0004c164c001306770004c163c001305870004c15d4001305650004c15bc001305790004c1604001301430004c0594001300810004c0fac001307350004c15f4001305850004c1634001305950004c16640013067b0004c0444001306610004c148c001305190004c142c001304ff0004c13d4001304eb0004c1384001304d90004c134c001304c90004c1304001304cb0004c0fd4001300630004c1c94001303670004c0d1c0013034d0004c04ac001303f10004c18bc001303e70004c04f4001301ff0004c0d64001306e50004c1c9c0013059b0004c01240013012d00a04000e0c420003834e8000e0ae2000381f78000e07d2000382ba8000e0dc2000383088000e07aa0003826a8000e0c1e000381e68000e0966000381018000e095a000382578000e096a0003825e8000e098e000382678000e09ae0003826f8000e09d2000382798000e09fa000382848000e0a2a000382908000e0cbe0003836f8000e0a9a0003830f8000e07ca000382a78000e0a8e000382a98000e0286000382d28000e0222000383308000e0a460003828c8000e0a160003827f8000e09ea000382758000e09c20003826c8000e09a6000382648000e097e0003825b8000e0962000381f68000e0ace000382af8000e0ab2000382b48000e0d16000381dd8000e0102000381f58000e04ea000381ed8000e001a000382c98000e0cee000382c78000e0aca000382b78000e0af2000382be8000e0b12000382c38000e0b020003837f8000e04f2000381ec8000e04f6000381eb8000e0772000381648000e05be0003816e8000e02ca0003839a8000e0b0a000382c68000e0b2a000382cc8000e0cf6000380438000e00220003803c8000e0376000380ea8000e0006000980048008e07ea002380318008e0e4a002381b38008e0d96002383668008e0762002380958008e06ba002382b08008e0b36002381f38008e07c6002380938008e0152002380fd806ca001300870004c0fa4001303d50004c0fb4001305a50004c0f94001306210004c1a74001305710004c159c0013061f0004c153c001306110004c13540013060f0004c0f34001304b30004c080c001304ad0004c12bc001304b50004c12f4001304c70004c133c001304d70004c137c001304e90004c13cc001304fd0004c1424001305150004c14840013065f0004c1b7c001305470004c154c0013055f0004c1b840013054d0004c1564001305690004c1a2c001303bb0004c0204001303eb0004c09d40013060b0004c09ec0013063b0004c1c14001303ef0004c164c001306770004c163c001305750004c15940013056f0004c15e4001305e90004c0774001301430004c15f4001305890004c161c001305810004c0f6c001306ff0004c0ee4001302d10004c0b7c001301650004c1cd4001303b50004c1a04001300090011c0714004701c70011c0ec4004701af0011c07d4004701f10011c0fcc004703e70011c0fc40047032d0011c029c004702ff0011c1a0c004706c10011c0d54068900098310800260d3a000982b88002607de000981f4800260aea00098370800260c22000981ea8002609aa0009830780026079a000982598002604060009825680026095e0009825a80026097a0009826380026099e0009826b8002609be000982748002609e60009827e800260a120009828a800260a420009832f800260dbe000982a6800260c3e000981f2800260a9e000982a3800260aa6000980a1800260ace000982af800260ab2000982b4800260d02000982d280026022200098330800260a460009828c800260a160009827f8002609ea000982758002609c20009826c8002609a60009826480026097e0009825b800260962000981f6800260d16000981dd800260102000981f58002604ea000981ed80026001a000981dc8002605ae0009816480026075a000980ca800260326000981f0800260516000982ab8002606fe0009810980026041e000981e980026079e00098020800d2000700810001c0fac000703e90001c0f54000703ed0001c1694000703e50001c18840007069d0001c15c4000705670001c187c0007054f0001c1844000704d50001c183c000703cd0001c12cc000702030001c12b4000704af0001c12d4000704bd0001c131c000704cf0001c135c000704df0001c13a4000704f30001c13f4000705090001c1454000705210001c197c000706df0001c151c000705530001c157c000706e10001c1534000705590001c15a40007068b0001c0eec000702790001c0f64000703ef0001c15d4000701430001c164c000706770001c163c000705650001c15bc000705790001c15f4000705890001c161c000705810001c09d4000703db0001c1bfc000701110001c1984000705230001c14640007050b0001c13fc000704f50001c13ac000704e10001c1364000704d30001c1324000704bf0001c12dc000704b10001c00340007027b0001c0f5c000700870001c00440007014d0001c17a4000701dd0001c015c0007063b0001c0ee4000702df0001c0b74000701650001c1cd40007054b0001c18740007061b0001c0e9c000700030004c0e6c001301030004c1714001303450004c14d4001303a50004c0ca4001305410004c052c0013052f0004c0eb4001305270004c018c0013010f0004c064c001303e70004c155c001300a70004c0c0c062d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x381ea8000e09aa000383078000e079a000382598000e0406000382568000e095e0003825a8000e097a000382638000e099e0003826b8000e09be000382748000e09e60003827e8000e0a120003828a8000e0a420003832f8000e07de000381f68000e0b260003833b8000e0b1e000382c38000e0c42000381f48000e0aea0003830f8000e07ca000382a78000e0dbe000382a38000e0aa6000382ac8000e0aca000382b78000e0af2000382c08000e0d3a000382b88000e0dc2000382a68000e0286000380b28000e0afa000382c48000e0b4a000382b38000e0abe000382b48000e0d16000381dd8000e0772000380888000e0cc2000382918000e0a32000382858000e09fe0003827a8000e09d6000382708000e09b2000382698000e09920003825f8000e096e000382588000e05be000381648000e04ea0003813c8000e07b6000381ec8000e0dfe000380068000e000600098320800260b060009805d800260d9e0009808480026028e000980ea800260012004180118010607ce00418053801060102004181f5801060c22004181ea8010609aa0041830780106079a004182598010604060041825680106095e0041825a80106097a0041826380106099e0041826b8010609be004182748010609e60041827e801060a120041828a801060a420041832f8010607de004181f6801060b260041833b801060b1e004182c3801060c42004181f4801060aea0041830f8010607ca004182a7801060dbe004182a3801060aa6004182ac801060aca004182b7801060af2004182c0801060d3a004182b8801060dc2004182a6801060286004180b2801060ace004182af801060ad2004182d2801060d16004181dc801060afa004182c48010607760041813a8010607b60041837f80106022200418330801060a460041828c801060a160041827f8010609ea004182758010609c20041826c8010609a60041826480106097e0041825b801060962004180068010605be00418164801060c820041805d8010604f2004181ec801060b0600418367801060212004180ea80106028e00418004801060046004181f38010605fe0041834080106076a0041816e80106063200418341801060082006380e48018e03de006380f88018e07e6006381f88018e061600638181818ba008303ef0020c0fb4008305930020c19dc0083058f0020c1884008303e90020c15d40083061f0020c0f940083054f0020c1844008303d50020c13540083060f0020c0f34008304b30020c080c008304ad0020c12bc008304b50020c12f4008304c70020c133c008304d70020c137c008304e90020c13cc008304fd0020c1424008305150020c14840083065f0020c1b7c008305470020c154c008305590020c15940083056f0020c15e40083057d0020c1624008305830020c1a74008305710020c15a4008306890020c06a4008303f30020c0c2c0ac1002383408008e076a002383708008e0a960023830e8008e0c36002380fa8008e0392) (ReplayFast.packedGroup 0 0xe0102000381f58000e0c22))))
def a9 : List (Nat × Nat) := [(1,0xb10480214060010), (17,0x19cc4d426612d09582fc14e04281fc0dc061027810407c00e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6410000c0c7c000303f10000c07c4000303210000c0f5c0003009b0000c1914000306470000c1624000305830000c07a4000301e50000c077c000301d10000c073c000303a50000c0e9c000300a70000c0e8c000306d70000c1a04000303bb0000c0444000306610000c148c000305190000c142c000304ff0000c13d4000304eb0000c1384000304d90000c134c000304c90000c12fc000304b70000c12c40003061d0000c1834000306290000c1584000301a90000c03cc0003015d0000c189c0003038b0000c0bf40003037d0000c0164000303190000c1adc0003039f0000c0e74000303050000c0494000301990000c0f3c000305ad0000c063c000306a30000c0f8400030001002fc017c00c700550031c0f6c00c702b301354016607d2005981ea8016607da005982d28016607ca00598310801660d3a005982b8801660ace0059830f801660a9e005983088016609aa0059830780166079a005982598016604060059825680166095e0059825a80166097a0059826380166099e0059826b8016609be005982748016609e60059827e801660a120059828a801660a420059832f801660dbe005982a3801660aa6005982af801660dc2005982a6801660ab2005982b4801660d16005981dd80166070a00598118801660466005981e98016607a200598010800da00af01eb002bc0fbc00af03ed002bc164c00af0677002bc188400af03e9002bc15d400af061f002bc0f9400af054f002bc184400af03d5002bc135400af060f002bc0f3400af04b3002bc080c00af04ad002bc12bc00af04b5002bc12f400af04c7002bc133c00af04d7002bc137c00af04e9002bc13cc00af04fd002bc142400af0515002bc148400af065f002bc1b7c00af0547002bc154c00af0559002bc159400af056f002bc15e400af057d002bc161400af0591002bc163c00af0587002bc160400af069d002bc15c400af06e1002bc153400af0143002bc059400af0081002bc0fac00af0735002bc0bfc00af070f002bc0e9c00af00a7002bc0e8c00af058d002bc165400af0599002bc19ec00af05a5002bc159c00af055f002bc15a400af068b002bc0eec00af03b9002bc0cc400af032d002bc0f6400af059b002bc07bc00af00b1002bc015c00b30557002cc18a400b30561002cc068c00b301b3002cc0e7c00b30129002cc0c6400b3023301e84015e07d2005781ea8015e07da005782d28015e07ca005783108015e0d3a005782b88015e0ace0057830f8015e0a9e005783088015e09aa005783078015e079a005782598015e0406005782568015e095e0057825a8015e097a005782638015e099e0057826b8015e09be005782748015e09e60057827e8015e0a120057828a8015e0a420057832f8015e0dbe005782a38015e0aa6005782af8015e0dc2005782a68015e0ab2005782b48015e0d16005781dc8015e07de005782c98015e0aea005782b28015e0ade005782bc8015e0afa005782c28015e0b1a005782ca8015e0b320057833d8015e0cee005782c88015e0b1e005782c38015e0b02005780a18015e02ca005780408015e07d60057839a8015e05fe005783878015e065a005782cd8015e03de005782f48015e03ba005783288015e0c76005780f48015e03c6005783638015e074a005780538015e0b120057836b8015e07760057830c8015e0c26005780c98015e0d42005780a58015e070e0057802b8016607ae00598193801660492005981f880166072a0059816c801660332005981ce81ada00af0387002bc184400af0621002bc0fbc00af03d5002bc135400af060f002bc0f3400af04b3002bc080c00af04ad002bc12bc00af04b5002bc12f400af04c7002bc133c00af04d7002bc137c00af04e9002bc13cc00af04fd002bc142400af0515002bc148400af065f002bc0fb400af0593002bc19dc00af058f002bc161c00af03e9002bc15d400af061f002bc0f9400af054f002bc1b7c00af0547002bc154c00af0559002bc159400af056f002bc15e400af0581002bc1a7400af0571002bc1b8400af054d002bc050c00af0165002bc020400af03eb002bc1cd400af05a5002bc159c00af055f002bc15a400af068b002bc0eec00af0057002cc016400c703db0031c0f8400c702b301354010607de004181f6801060b260041833b801060b1e004182c3801060c42004181f4801060aea0041830f8010607ca004182a7801060c22004181ea8010609aa0041830780106079a004182598010604060041825680106095e0041825a80106097a0041826380106099e0041826b8010609be004182748010609e60041827e801060a120041828a801060a420041832f801060dbe004182a3801060aa6004182ac801060aca004182b7801060af2004182c0801060afa004182c4801060d3a004182b8801060dc2004182a68010602860041836b801060ace004182af801060ad20041834080106076a004180408010607d6004182c2801060b1a004182ca801060b320041833d801060b4a0041834580106077200418004801060bd2004181968010603ba004182cd8010603de004180e480106038e004180d1801060326004182b0801060c5205568004c0fbc001303ed0004c164c001306770004c163c001305870004c1884001303e90004c15d40013061f0004c0f940013054f0004c1844001303d50004c13540013060f0004c0f34001304b30004c080c001304ad0004c12bc001304b50004c12f4001304c70004c133c001304d70004c137c001304e90004c13cc001304fd0004c1424001305150004c14840013065f0004c1b7c001305470004c154c001305590004c15940013056f0004c15e4001305810004c15f4001305890004c1a74001305710004c1b840013054d0004c050c001306d70004c159c0013055f0004c15a4001306810004c0ed4001300810004c0fac001305a50004c1a2c001303b90004c1904001305830004c0c7c001303f10004c07c4001301c90004c071c001301a90004c0634001305610004c18a40aad) (ReplayFast.packedGroup 4 0x182a9800060ab2000182b2800060ade000182bc800060b020001834e800060ae200018370800060a9a000180a18000602ca0001839a8000600060001817f800060d8e000181d2800060afa000182c2800060b220001838780006014e000181d1800060b4a000182b3800060abe000182b4800060d16000181dd80006077200018088800060cc200018291800060a32000182858000609fe0001827a8000609d6000182708000609b20001826980006099200018260800060082000180f48000600ae000183208000606420001818f8000607ae000181f8800060136000180f8800060002005982ab80166031a005980cc80166073a0059808f80166062e0059811a812e2000303e90000c0f54000303ed0000c1694000303e50000c18840003069d0000c15c4000305670000c187c0003054f0000c1844000304d50000c183c000303cd0000c12cc000302030000c12b4000304af0000c12d4000304bd0000c131c000304cf0000c135c000304df0000c13a4000304f30000c13f4000305090000c1454000305210000c197c000306df0000c151c000305530000c157c000306e10000c1534000305590000c15a40003068b0000c0ee4000300810000c0fac000303ef0000c164c000306770000c163c000305870000c15d4000305650000c15bc000305790000c1604000301430000c0594000307350000c000c000302ff0000c1b1c0003057d0000c1614000305910000c1c3c000300410000c015c0003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1826a800060c1e000181e68000609660001810180006095a0001825780006096a0001825e80006098e000182678000609ae0001826f8000609d2000182798000609fa00018284800060a2a00018290800060cbe000181f6800060b260001833b800060b1e000182c38000607d2000182ba800060c3e000181f2800060a9e0001836f800060a8e) (ReplayFast.packedGroup 0 0x180408000607d600018308800060c42000181f78000607aa))))
def a10 : List (Nat × Nat) := [(0,0x80038412008503f80f8060010), (4,0xbf03a81d209004281fc07c010), (32,0xbf03b41d209004281fc07c010), (43,0x17f08003ac1c20b004802140fe010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1430005c1b5c001701110005c1984001705230005c14640017050b0005c13fc001704f50005c13ac001704e10005c1364001704d30005c1324001704bf0005c12dc001704b10005c0f8c001700870005c0f6c001702b70005c0f4c001700c70005c002c001f000f03514021e071e008780068021e00c200768042c0fbc010b03ed0042c164c010b06770042c163c010b05870042c1884010b03e90042c15d4010b061f0042c0f94010b054f0042c1844010b03d50042c1354010b060f0042c0f34010b04b30042c080c010b04ad0042c12bc010b04b50042c12f4010b04c70042c133c010b04d70042c137c010b04e90042c13cc010b04fd0042c1424010b05150042c1484010b065f0042c1b7c010b05470042c154c010b05590042c1594010b056f0042c15e4010b05810042c15f4010b05890042c1a74010b05710042c1b84010b054d0042c050c010b06d70042c159c010b055f0042c15a4010b06810042c0ed4010b05a50042c1a2c010b03bb0042c0724010b01c70042c1c4c010b01930042c0f84010b05570042c0ab4010b06290042c0f8c010b01ad02b0401ee0002007b81f3801ee0006007b802c801ee07de007b81f6801ee0b26007b833b801ee0b1e007b82c3801ee0c42007b81f4801ee0aea007b830f801ee07ca007b82a7801ee0c22007b81ea801ee09aa007b8307801ee079a007b8259801ee0406007b8256801ee095e007b825a801ee097a007b8263801ee099e007b826b801ee09be007b8274801ee09e6007b827e801ee0a12007b828a801ee0a42007b832f801ee0dbe007b82a3801ee0aa6007b82ac801ee0aca007b82b7801ee0af2007b82c0801ee0afa007b82c4801ee0d3a007b82b8801ee0dc2007b82a6801ee0286007b836b801ee0b4a007b82b3801ee0abe007b82b4801ee0d16007b81dc801ee0222007b8330801ee0a46007b828c801ee0a16007b827f801ee09ea007b8275801ee09c2007b826c801ee09a6007b8264801ee097e007b825b801ee0962007b8031801ee001a007b803d802160212008580ea8008a00f70621003dc1a7400f70571003dc0fbc00f703e9003dc15d400f706e1003dc184400f703d5003dc135400f7060f003dc0f3400f704b3003dc080c00f704ad003dc12bc00f704b5003dc12f400f704c7003dc133c00f704d7003dc137c00f704e9003dc13cc00f704fd003dc142400f70515003dc148400f7065f003dc1b7c00f7054d003dc187c00f703e5003dc153c00f70547003dc154c00f70143003dc169400f70111003dc198400f70523003dc146400f7050b003dc13fc00f704f5003dc13ac00f704e1003dc136400f704d3003dc132400f704bf003dc12dc00f704b1003dc003400f7038f003dc000c00f70059003dc0fb400f70593003dc19dc00f7058f003dc161c00f70559003dc159400f7056f003dc15e400f70581003dc15f400f70589003dc1b5c00f70165003dc020400f703eb003dc1cd400f70567003dc157c00f70569003dc1a2c00f703b9003dc13dc00f70619003dc185400f70211003dc01dc00f703d9003dc0e2c00f7033103334018e07de006381f68018e0b260063833b8018e0b1e006383108018e07d2006382ba8018e0c3e006381f28018e0a9e006383088018e07aa0063826a8018e0c1e006381e68018e0966006381018018e095a006382578018e096a0063825e8018e098e006382678018e09ae0063826f8018e09d2006382798018e09fa006382848018e0a2a006382908018e0cbe0063836f8018e0a8e006382a98018e0ab2006382b28018e0ade006382bc8018e0bd2006380ee8018e0c76006382d28018e0d3a006382b88018e0ace006382af8018e0dc2006382a68018e0ad2006383458018e0772006380fa8018e00b2006382c38018e0b02006382be8018e0b12006380a18018e0dae006383408018e076a006380b28018e0102006381f58018e0e6a006380888018e0cc2006382918018e0a32006382858018e09fe0063827b8018e07b60063835f8018e04ce006383628018e070e006381c58018e049e006383288018e04a2006381cd8018e05e6006381ec8018e0686006381f18018e074a006380528018e00be006382ab8018e0c52006382b08018e035a006380e48018e03c2006380ec8018e013a006381c08018e0bba006383538018e070a006380148018e045603d2802fc0ed400bf0193002fc1a8400bf01c7002fc078c029500598308801660c42005981f78016607aa0059826a801660c1e005981e68016609660059810180166095a0059825780166096a0059825e80166098e005982678016609ae0059826f8016609d2005982798016609fa00598284801660a2a00598290801660cbe005981f6801660b260059833b801660b1e005982c38016607d2005982ba801660c3e005981f2801660a9e0059836f801660a8e005982a9801660ab2005982b2801660ade005982bc801660b020059834e801660ae200598370801660a9a005980a18016602ca005980408016607d60059839a801660b4a005982b3801660abe005982b4801660d16005981dc801660732005980be80166017e00598060801660172005983208016607b6005981e98016607c60059812880166040e02668000c000c000300810000c0fac000306110000c0f54000304d50000c183c000303cd0000c12cc000302030000c12b4000304af0000c12d4000304bd0000c131c000304cf0000c135c000304df0000c13a4000304f30000c13f4000305090000c1454000305210000c197c000303ef0000c0fb4000305930000c19dc0003058f0000c161c000306210000c0fa4000305750000c187c000303e50000c153c000306df0000c151c000305530000c1564000305650000c15bc000305790000c16040003069d0000c15c4000306e10000c1534000301430000c0594000305a50000c159c0003055f0000c15a40003068b0000c0ee4000302ff0000c000400b30399002cc05f400b300bf002cc030400b30641002cc0f6c00b306c5002cc081c07a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf830f8003e07ca000f82a78003e0c22000f81ea8003e09aa000f83078003e079a000f82598003e0406000f82568003e095e000f825a8003e097a000f82638003e099e000f826b8003e09be000f82748003e09e6000f827e8003e0a12000f828a8003e0a42000f832f8003e0dbe000f82a38003e0aa6000f82ac8003e0aca000f82b78003e0af2000f82c08003e0afa000f82c48003e0d3a000f82b88003e0dc2000f82a68003e0286000f836b8003e0b4a000f82b38003e0abe000f82b48003e0d16000f81dd8003e0222000f83308003e0a46000f828c8003e0a16000f827f8003e09ea000f82758003e09c2000f826c8003e09a6000f82648003e097e000f825b8003e0962000f81568003e055e000f81f08003e07b6000f80068003e00b600748005c0fa4001703d50005c0fb4001705a50005c0f94001706210005c1a74001705710005c159c0017061f0005c153c001706110005c13540017060f0005c0f34001704b30005c080c001704ad0005c12bc001704b50005c12f4001704c70005c133c001704d70005c137c001704e90005c13cc001704fd0005c1424001705150005c14840017065f0005c1b7c001705470005c154c0017055f0005c1b840017054d0005c1564001705690005c1a2c001703b90005c0eec001702cb0005c0b14001700030005c0164001703ef0005c164c001706770005c163c001705870005c15d4001705650005c15bc001705790005c16040017057d0005c16240017) (ReplayFast.packedGroup 1 0x3e0006000f802c8003e07de000f81f68003e0b26000f833b8003e0b1e000f82c38003e0c42000f81f48003e0aea))))
def a11 : List (Nat × Nat) := [(0,0x4001c209004281fc060010), (5,0x4b823c0da05f82e812008503f80c005a010), (7,0x12e05f82ec12008503f819c060010), (44,0x16009004281fc07e010), (47,0x1cc08003f81b80d006702f015c07c026), (49,0x4001d60be058024011c08503f818405c010), (61,0x10007582f812008e04281fc060010), (66,0x17e05f824010a08003f819c07c010), (67,0xaa812e037013c07c03b01800bc05a004)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5710020c159c0083061f0020c153c008304d50020c183c008303cd0020c12cc008302030020c12b4008304af0020c12d4008304bd0020c131c008304cf0020c135c008304df0020c13a4008304f30020c13f4008305090020c1454008305210020c197c008306df0020c151c008305530020c157c008306e10020c1534008305590020c15a40083068b0020c0ee4008300010020c0f9c008301f50020c000c008300590020c0fbc008305750020c050c008306810020c0eec0083061d0020c1864008306170020c1854008303a70020c0ce4008302a10020c0104009300cd0024c02ac009300af0024c1a9c009303df0024c0f440093039f0024c0894009302230024c0a6c009302d9014340106071a004180ed8010603a6004180018010607d2004181ea8010607da004182d28010607ca00418310801060d3a004182b8801060ace0041830f801060a9e004183088010609aa0041830780106079a004182598010604060041825680106095e0041825a80106097a0041826380106099e0041826b8010609be004182748010609e60041827e801060a120041828a801060a420041832f801060dbe004182a3801060aa6004182af801060dc2004182a6801060ab2004182b4801060d16004181dd80106077200418088801060cc200418291801060a32004182858010609fe0041827a8010609d6004182708010609b200418269801060992004182608010601be0041803880106070a004180268010600a2004181718010609720041814980f7a007303e9001cc0f54007303ed001cc1694007303e5001cc18840073069d001cc15c400730567001cc187c0073054f001cc1844007304d5001cc183c007303cd001cc12cc00730203001cc12b4007304af001cc12d4007304bd001cc131c007304cf001cc135c007304df001cc13a4007304f3001cc13f400730509001cc145400730521001cc197c007306df001cc151c00730553001cc157c007306e1001cc153400730559001cc15a40073068b001cc0eec007303b9001cc0abc007302b7001cc0f8c007303d3001cc029400730045006f4006e0c22001b83068006e0d7e001b81348006e055e001b81c58094a001f038d0007c076c001f01cf0007c1884001f06110007c0fbc001f000b0007c1904001f03e90007c0f54001f03ed0007c1694001f03e50007c1a74001f05710007c159c001f061f0007c153c001f04d50007c183c001f03cd0007c12cc001f02030007c12b4001f04af0007c12d4001f04bd0007c131c001f04cf0007c135c001f04df0007c13a4001f04f30007c13f4001f05090007c1454001f05210007c197c001f06df0007c151c001f05530007c157c001f06e10007c1534001f05590007c15a4001f068b0007c0ee4001f00010007c0f9c001f01f50007c000c001f00590007c15d4001f01430007c1a04001f05930007c19dc001f058f0007c161c001f05650007c15bc001f05790007c1604001f01650007c0204001f03eb0007c1cd4001f057d0007c1614001f05910007c0eec001f061d0007c1864001f06170007c1854001f037d0007c0bd4001f02070007c1c3c001f06c70007c0f4c001f03a70007c0ce4001f03210007c0c7c001f00450007c00dc001f03d70007c0fc4001f03810007c026c001f00df0007c0e5c001f00ab0007c02bc001f03df0007c0f44001f02270007c0894001f02d90007c0d8404fd000b81f48002e07aa000b81f68002e0b4a000b81f28002e0c42000b834e8002e0ae2000b82b38002e0c3e000b82a78002e0c22000b826a8002e0c1e000b81e68002e0966000b81018002e095a000b82578002e096a000b825e8002e098e000b82678002e09ae000b826f8002e09d2000b82798002e09fa000b82848002e0a2a000b82908002e0cbe000b836f8002e0a8e000b82a98002e0abe000b83708002e0a9a000b82ac8002e0ad2000b83458002e0772000b80008002e07ce000b80fa8002e0006000b802c8002e07de000b82c98002e0cee000b82c78002e0b0e000b82ba8002e0aca000b82b78002e0af2000b82c08002e0afa000b82c48002e0286000b836b8002e0d02000b80b28002e0102000b81f58002e0e6a000b82c28002e0b1a000b82ca8002e0b32000b833d8002e0b22000b80888002e0cc2000b82918002e0a32000b82858002e09fe000b827b8002e09ea000b82758002e09c2000b826c8002e09a6000b82648002e097e000b825b8002e0962000b82f48002e0c76000b80ee8002e0016000f803d8003e06fa000f817a8003e0e1e000f83638003e0e5e000f81d38003e0ca2000f81968003e074a000f80208003e07b2000f82cd8003e03aa000f80f58003e0162000f81088003e07b6000f81358003e070e000f802f8003e0aae000f83148003e0ac2000f80938003e034601b28005c0fbc001703ed0005c164c001706770005c163c001706210005c0fa4001705750005c187c001703e50005c153c001706110005c0f54001704d50005c183c001703cd0005c12cc001702030005c12b4001704af0005c12d4001704bd0005c131c001704cf0005c135c001704df0005c13a4001704f30005c13f4001705090005c1454001705210005c197c001706df0005c151c001705530005c1564001705650005c15bc001705790005c17a4001701dd0005c16940017069d0005c15c4001705670005c157c001706e10005c1534001705690005c1a2c001703b90005c07d4001700030005c0164001705870005c16040017057d0005c1624001701430005c1b5c001706810005c0eec001701110005c1984001705230005c14640017050b0005c13fc001704f50005c13b4001704eb0005c1384001704d90005c134c001704c90005c12fc001704b70005c12c4001704cb0005c1864001706150005c0b14001702cb0005c1a7c001700850005c073c001701d50005c003c001703e30005c002c00370087000dc18a4003706e5000dc0f6c00370557000dc0124003702b3000dc0adc003703e1000dc0f4c0037001b001cc007c0071) (ReplayFast.packedGroup 3 0x5470007c154c001f055f0007c1b84001f054d0007c1564001f05690007c1a2c001f03b90007c0004001f03e70007c07d4001f00030007c0164001f05930007c19dc001f058f0007c161c001f05750007c1594001f056f0007c15e4001f05810007c050c001f01650007c0204001f03eb0007c1cd4001f03bb0007c0444001f06610007c148c001f05190007c142c001f04ff0007c13dc001f038d0007c003c0073001b001cc08e40073023f001cc191c007303d7001cc0f84007306c7001cc024c0073039b001cc00e4008302670020c0d0c0083060d0020c0e34008306110020c0e2c0083000b0020c094c008301e10020c0fa4008303d50020c0fb4008305a50020c0f94008306210020c1a740083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6410007c0fa4001f03d50007c0fb4001f05a50007c0f94001f069d0007c15c4001f05670007c187c001f054f0007c1354001f060f0007c0f34001f04b30007c080c001f04ad0007c12bc001f04b50007c12f4001f04c70007c133c001f04d70007c137c001f04e90007c13cc001f04fd0007c1424001f05150007c1484001f065f0007c1b7c001f) (ReplayFast.packedGroup 0 0x1f03db0007c076c001f06210007c1844001f03ef0007c002c001f))))
def a12 : List (Nat × Nat) := [(5,0x4001d609004281fc060010), (7,0x17f080024010a07f01800b805a010), (13,0x8b81dc0ea06082c015e0ac053023810a02e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58f0005c161c001705750005c15940017056f0005c15e4001705810005c15f4001705890005c050c001706d70005c0594001707350005c0444001706610005c148c001705190005c142c001704ff0005c13dc001704f50005c13ac001704e10005c1364001704d30005c1324001704bf0005c12dc001704b10005c1864001706150005c0e3c0017000d0005c0024001701d50005c01dc001702110005c0e2c0017025b01ec400260dae0009834080026076a000980e480026038e0009801180026021200ee8000c000c000300590000c0fbc000303ed0000c164c000306770000c163c000305870000c1884000303e90000c15d40003061f0000c0f940003054f0000c1844000303d50000c13540003060f0000c0f34000304b30000c080c000304ad0000c12bc000304b50000c12f4000304c70000c133c000304d70000c137c000304e90000c13cc000304fd0000c1424000305150000c14840003065f0000c1b7c000305470000c154c000305590000c15940003056f0000c15e4000305810000c15f4000305890000c1a74000305710000c1b840003054d0000c050c000306d70000c159c0003055f0000c15a4000306810000c0ed4000301650000c0204000303eb0000c1cd4000305a50000c1a2c000303b90000c0444000306610000c148c000305190000c142c000304ff0000c13d4000304eb0000c1384000304d90000c134c000304c90000c12fc000304b70000c12c4000300010004c0f9c001301f50004c002c001306410004c179c0013000f0004c0024007301c9001cc071c00730713001cc1b1c007303ad001cc0f84007302f1001cc0c740073023f001cc0f6c0073000d001cc03bc0073010900114003e0c42000f83088003e07de000f80058003e0c82000f82f38003e0006000f802c8003e07da000f82c98003e0cee000f82c78003e0b0e000f81f48003e0aea000f830f8003e07ca000f82a78003e07aa000f826a8003e0c1e000f81e68003e0966000f81018003e095a000f82578003e096a000f825e8003e098e000f82678003e09ae000f826f8003e09d2000f82798003e09fa000f82848003e0a2a000f82908003e0cbe000f836f8003e0a8e000f82a98003e0ab2000f82b28003e0ade000f82bc8003e0b02000f82be8003e0b12000f834e8003e0ae2000f83708003e0a9a000f80a18003e0dae000f80408003e07d6000f80888003e0cc2000f82918003e0a32000f82858003e09fe000f827a8003e09d6000f82708003e09b2000f82698003e0992000f825f8003e096e000f82588003e09c6000f82d28003e03aa000f8007800e6071e00398006800e60e420039803a800e60d46003981c3800e600aa00398373800e6064203d68007c000c001f03e90007c0f54001f03ed0007c1694001f03e50007c1884001f069d0007c15c4001f05670007c187c001f054f0007c1844001f04d50007c183c001f03cd0007c12cc001f02030007c12b4001f04af0007c12d4001f04bd0007c131c001f04cf0007c135c001f04df0007c13a4001f04f30007c13f4001f05090007c1454001f05210007c197c001f06df0007c151c001f05530007c157c001f06e10007c1534001f05590007c15a4001f068b0007c0eec001f03b90007c1864001f06150007c184c001f03db0007c003c007303d9001cc00e4008302c50020c0b1c008302b30020c096c008302570020c0f84008302610020c010400a300930028c092407ad00398007800e607b2003981ed800e603d6003980ec800e60c4200398308800e607de00398005800e60c82003981f4800e607aa003981f6800e60b4a003981f2800e60d3a003982b8800e60ace0039830f800e60a9e0039826a800e60c1e003981e6800e6096600398101800e6095a00398257800e6096a0039825e800e6098e00398267800e609ae0039826f800e609d200398279800e609fa00398284800e60a2a00398290800e60cbe0039836f800e60a8e003982a9800e60abe00398370800e60a9a003982ac800e60ad200398345800e6077200398000800e607ce003980fa800e600060039802c800e60b260039833b800e60b1e003982c3800e60aea003982b2800e60ade003982bc800e60b02003980a1800e602ca00398040800e607d60039839a800e60afa003982c2800e60b1a003982ca800e60b320039833d800e60b22003981dd800e6022200398330800e60a460039828c800e60a160039827f800e609ee0039801c80146074e0051819a801460b36005183448014600920051812a80146071600518125801460082005181f180146072a00518064801460142005180da80146075600518046801360c32004d830b8013604fe03de8024c099c0093026b0024c0bd40093064703634010607de004181f6801060b26004183108010607d2004182ba801060c3e004181f2801060a9e004183088010607aa0041826a801060c1e004181e68010609660041810180106095a0041825780106096a0041825e80106098e004182678010609ae0041826f8010609d2004182798010609fa00418284801060a2a00418290801060cbe0041836f801060a8e004182a9801060ab2004182b2801060ade004182bc801060afa004182c2801060b1a004182ca801060b320041833d80106001e004181ec801060102004181f580106066a004182cd80106074e004181ed8010603d6004180f28010603b60041833b801060b1e004182c4801060016004182c1801060b4a0041834e801060ae2004182b3801060abe00418370801060a9a004182b4801060d16004181dc801060002004181f38010603ea004180018010600b2004182c3801060b02004180a1801060dae00418088801060cc200418291801060a32004182858010609fe0041827a8010609d6004182708010609b200418269801060996004181c5801060496004181f18010603560041812a8010602ba00418079801060152004180d9801060ac20041806f80106025a004181c281b920073070f001cc0d0c007302f5001cc191c0d7d) (ReplayFast.packedGroup 4 0xf82a68003e0ab2000f82b48003e0d16000f81dd8003e0102000f81f58003e0002000f81bc8003e07e2000f81dc8003e05aa000f816d8003e06ea000f81f78003e0cd2000f80268003e0132000f82c98003e0aea000f82b28003e0ade000f82bc8003e0afa000f82c28003e0b1a000f82ca8003e0b32000f833d8003e0b36000f80568003e0222000f83308003e0a46000f828c8003e0a16000f827f8003e09ea000f82758003e09c2000f826c8003e09a6000f82648003e0982000f81708003e06f6000f81f38003e027a000f81668003e076e000f80018003e00b2000f833b8003e0b1e000f82c38003e0b02000f80a18003e02ca000f80ed8003e03d2000f806f8003e0cfe000f80228003e031e000f80c68003e07a6000f81f08003e0aae000f81038003e0e82000f8109808a2001703e90005c0f54001703ed0005c1694001703e50005c18840017069d0005c15c4001705670005c187c0017054f0005c1844001704d50005c183c001703cd0005c12cc001702030005c12b4001704af0005c12d4001704bd0005c131c001704cf0005c135c001704df0005c13a4001704f30005c13f4001705090005c1454001705210005c197c001706df0005c151c001705530005c157c001706e10005c1534001705590005c15a40017068b0005c0eec001700810005c0fac001700010005c0dec001703e70005c0ee4001702d50005c0b34001703b70005c000c001700590005c0fbc001705930005c19dc0017))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf83108003e0d3a000f82b88003e0ace000f830f8003e0a9e000f83088003e09aa000f83078003e079a000f82598003e0406000f82568003e095e000f825a8003e097a000f82638003e099e000f826b8003e09be000f82748003e09e6000f827e8003e0a12000f828a8003e0a42000f832f8003e0dbe000f82a38003e0aa6000f82af8003e0dc2) (ReplayFast.packedGroup 0 0x2e0016000f81ed8003e07d2000f81ea8003e07da000f82d28003e07ca))))
def a13 : List (Nat × Nat) := [(0,0x20009004281fc060010), (4,0x33989a84cc25a12b05f810a08003f818409e04101f00c005e00e), (5,0x2fe09004281fc060010), (36,0x4001e20ee073833c17c0b005782a809e02e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3db0015c00340057002b0020c0b14008302cb0020c0aec008302b10020c1a7c008303d30020c0f8c008300b10020c021c008300610020c01e4008300a30020c0274008300c70020c007c0dc9002b81f7800ae07d2002b81ea800ae07da002b82d2800ae07ca002b8310800ae0d3a002b82b8800ae0ace002b830f800ae0a9e002b8308800ae09aa002b8307800ae079a002b8259800ae0406002b8256800ae095e002b825a800ae097a002b8263800ae099e002b826b800ae09be002b8274800ae09e6002b827e800ae0a12002b828a800ae0a42002b832f800ae0dbe002b82a3800ae0aa6002b82af800ae0dc2002b82a6800ae0ab2002b82b4800ae0d16002b81dd800ae0b26002b833b800ae0aea002b82b2800ae0ade002b82bc800ae0afa002b82c2800ae0b22002b80a1800ae0b1e002b82c3800ae0b02002b80b2800ae0102002b81f5800ae0e6a002b8001800ae0002002b81fa800ae06e2002b8005800ae0b12002b8007800ae0b06002b801c800ae07b6002b80ee800ae0bce002b81d6800ae0e4a002b81dc800ae0222002b8330800ae0a46002b828c800ae0a16002b827f800ae09ea002b8275800ae09c2002b826c800ae09a6002b8264800ae097e002b825b800ae0962002b830c800ae0c2a002b81b3800ae0d96002b81ae800ae0c9a002b8329800ae0c5e002b82b0800ae07c6002b81a1800ae0cce002b81a8800ae0152002b81d2800ae07b2002b81f0800ae010e002b8030800ae00b6002b8051800ae029a002b804e800ae0296002b80158010601d206a2801cc183c0073061f001cc1c9400730621001cc18440073038f001cc0ae400730367001cc1ca400730653001cc0bd404cd000f80058003e07d2000f81ea8003e07da000f82d28003e07ca000f83108003e0d3a000f82b88003e0ace000f830f8003e0a9e000f83088003e09aa000f83078003e079a000f82598003e0406000f82568003e095e000f825a8003e097a000f82638003e099e000f826b8003e09be000f82748003e09e6000f827e8003e0a12000f828a8003e0a42000f832f8003e0dbe000f82a38003e0aa6000f82af8003e0dc2000f82a68003e0ab2000f82b48003e0d16000f81dd8003e0102000f81f58003e0002000f81fa8003e06e2000f80018003e07de000f82c98003e0cee000f82c78003e0b0e000f82ba8003e0aca000f82b78003e0af2000f82c08003e0286000f80b28003e0e6a000f82f08003e0af6000f83218003e0c92000f83638003e05ea000f8007800e6071e0039815c80992001f00010007c0fd4001f000b0007c0fbc001f03ed0007c164c001f06770007c163c001f05870007c1884001f03e90007c15d4001f061f0007c0f94001f054f0007c1844001f03d50007c1354001f060f0007c0f34001f04b30007c080c001f04ad0007c12bc001f04b50007c12f4001f04c70007c133c001f04d70007c137c001f04e90007c13cc001f04fd0007c1424001f05150007c1484001f065f0007c1b7c001f05470007c154c001f05590007c1594001f056f0007c15e4001f05810007c1784001f057b0007c0d3c001f03e10007c1694001f069d0007c15c4001f05670007c157c001f06e10007c1534001f05690007c1a2c001f03b90007c0d1c001f03f10007c0254001f00810007c0fac001f03bb0007c0dc4001f01430007c0594001f07350007c000c001f06430007c0d0c001f03a70007c0d34001f05570007c0444001f06610007c148c001f05190007c142c001f04ff0007c13d4001f04eb0007c138c001f01570007c17a4001f03ad0007c1384001f04d90007c134c001f04c90007c12fc001f04b70007c12c4001f03db0007c0034001f00530007c01d4001f06fb0007c057c001f06a30007c01ac001f00f500ae4002e07d2000b81ea8002e07da000b82d28002e07ca000b83108002e0d3a000b82b88002e0ace000b830f8002e0a9e000b83088002e09aa000b83078002e079a000b82598002e0406000b82568002e095e000b825a8002e097a000b82638002e099e000b826b8002e09be000b82748002e09e6000b827e8002e0a12000b828a8002e0a42000b832f8002e0dbe000b82a38002e0aa6000b82af8002e0dc2000b82a68002e0ab2000b82b48002e0d16000b81dd8002e0102000b81f58002e0002000b81fa8002e06e2000b81f78002e0b26000b833b8002e0b1e000b82c38002e0aea000b82b28002e0ade000b82bc8002e0b02000b80a18002e02ca000b83928002e0e6a000b82be8002e0b0a000b82c68002e0b2a000b82cc8002e0cf6000b82c48002e0772000b80888002e0cc2000b82918002e0a32000b82858002e09fe000b827a8002e09d6000b82708002e09b2000b82698002e0992000b825f8002e096e000b82588002e0996000b81b28002e0e46000b81628002e0596000b815c8002e0576000b815a8002e0562000b81d88002e07b6000b81e98002e07c2000b81f18002e0dfe000b80068002e0d2a000b803c8002e0146000b80638002e06b6000b81ac8002e0dca000b82c18002e0b36000b80598002e003e000b803480272000300030000c0204000303eb0000c18840003069d0000c15c4000303ef0000c0fa4000305750000c1b84000306110000c0f54000304d50000c183c000303cd0000c12cc000302030000c12b4000304af0000c12d4000304bd0000c131c000304cf0000c135c000304df0000c13a4000304f30000c13f4000305090000c1454000305210000c197c000306df0000c15340003061f0000c0f940003054f0000c151c000305530000c050c000303ed0000c164c000305590000c15940003056f0000c15e40003057d0000c16140003058d0000c1654000305990000c19ec000306770000c163c000305890000c161c000305810000c1694000305670000c157c000305690000c1a2c000303bb0000c0ed4000306810000c1b5c000300590000c0004001703b70005c0dd4001703790005c166c001703f10005c002c001f01c90007c071c001f01a10007c062c03b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4df0015c13a4005704f30015c13f4005705090015c1454005705210015c197c005706df0015c151c005705530015c157c005706e10015c1534005705590015c15a40057068b0015c0eec005700810015c0fac005700010015c0fd4005703710015c000c005703ef0015c164c005706770015c163c005705870015c15d4005705650015c15bc005705790015c1604005701430015c0594005707350015c15f4005705850015c1644005705890015c0ee4005701110015c1984005705230015c14640057050b0015c13fc005704f50015c13b4005704eb0015c1384005704d90015c134c005704c90015c12fc005704b70015c12c4005704cb0015c1864005706150015c003c005705830015c00e40057) (ReplayFast.packedGroup 2 0x15c002c005703e90015c0f54005703ed0015c1694005703e50015c18840057069d0015c15c4005705670015c187c0057054f0015c1844005704d50015c183c005703cd0015c12cc005702030015c12b4005704af0015c12d4005704bd0015c131c005704cf0015c135c0057))))
def a14 : List (Nat × Nat) := [(0,0x9004281fc060010), (5,0x1ec09004280f8060010), (7,0x4802140f406e03580f8060010), (21,0x4802140fa07a03700f8060010), (28,0x9c02000ff07b83c81dc0eb06783041600af04281f80e004f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb827f8002e09ea000b82768002e07de000b830c8002e0c2a000b83098002e0016000f81628003e058e000f815c8003e07b6000f803e8003e00fe000f834f8003e07ae000f83208003e064202468005c0fa4001703d50005c0fb4001705a50005c0f94001706210005c1a74001705710005c159c0017061f0005c153c001706110005c13540017060f0005c0f34001704b30005c080c001704ad0005c12bc001704b50005c12f4001704c70005c133c001704d70005c137c001704e90005c13cc001704fd0005c1424001705150005c14840017065f0005c1b7c001705470005c154c0017055f0005c1b840017054d0005c1564001705690005c1a2c001703bb0005c0204001703eb0005c0dc4001703ef0005c164c001706770005c163c001705870005c15d4001705650005c15bc001705790005c1604001701430005c0594001707250005c0ed4001700010005c0e44001707350005c15f4001705850005c1644001703b90005c0444001706610005c148c001705190005c142c001704ff0005c13dc001704f50005c13ac001704e30005c1864001706150005c0d9c001703650005c1ca4001702f50005c002c001f06410007c00e4001f064d0007c194c001f03db0007c199c001f007d01ec4002e0722000b80ab8002e0c92000b803f81afa000300810000c0fac000303e90000c0f54000303ed0000c1694000303e50000c18840003069d0000c15c4000305670000c187c0003054f0000c1844000304d50000c183c000303cd0000c12cc000302030000c12b4000304af0000c12d4000304bd0000c131c000304cf0000c135c000304df0000c13a4000304f30000c13f4000305090000c1454000305210000c197c000306df0000c151c000305530000c157c000306e10000c1534000305590000c15a40003068b0000c0eec000303ef0000c0004001703f50005c0dc40017000b0007c0e64001f015b0007c02d40c81000b80008002e07ea000b83108002e0d3a000b82b88002e07de000b81f48002e0aea000b83708002e0c22000b81ea8002e09aa000b83078002e079a000b82598002e0406000b82568002e095e000b825a8002e097a000b82638002e099e000b826b8002e09be000b82748002e09e6000b827e8002e0a12000b828a8002e0a42000b832f8002e0dbe000b82a68002e0c3e000b81f28002e0a9e000b82a38002e0aa6000b80a18002e07da000b82c98002e0cee000b82c78002e0ab2000b82b28002e0ade000b82bc8002e0afa000b82c48002e0b0e000b82c08002e0b4a000b82b38002e0abe000b82b48002e0d16000b81dd8002e0772000b80888002e0cc2000b82918002e0a32000b82858002e09fe000b827a8002e09d6000b82708002e09b2000b82698002e0992000b825f8002e096e000b82588002e0996000b80058003e0082000f81c78003e0dfe000f80068003e001e002b8162800ae0596002b815d800ae056a002b8158800ae07a6002b81f0800ae07c6002b834a800ae00f2002b8063800ae0c52002b8372800ae0aae002b800f800ae007e002b809b800da001f06210007c1a74001f05710007c0fbc001f03e90007c15d4001f06e10007c1844001f03d50007c1354001f060f0007c0f34001f04b30007c080c001f04ad0007c12bc001f04b50007c12f4001f04c70007c133c001f04d70007c137c001f04e90007c13cc001f04fd0007c1424001f05150007c1484001f065f0007c1b7c001f054d0007c187c001f03e50007c153c001f05470007c154c001f01430007c0fb4001f05930007c19dc001f058f0007c1564001f05650007c15bc001f05790007c15f4001f05890007c161c001f05810007c002c001f00410007c1bfc001f002b0007c0fcc001f05a50007c159c001f055f0007c15a4001f068b0007c0eec001f00810007c0fac001f00010007c0fd4001f03710007c0594001f07250007c1cd4001f03670007c1b34001f03b10007c003c0b05004181f48010607aa004181f6801060b4a004181f2801060c420041834e801060ae2004182b3801060c3e004182a7801060c220041826a801060c1e004181e68010609660041810180106095a0041825780106096a0041825e80106098e004182678010609ae0041826f8010609d2004182798010609fa00418284801060a2a00418290801060cbe0041836f801060a8e004182a9801060abe00418370801060a9a004182ac801060ad200418345801060776004180408010607d6004180008010607ea004181b88010607de004182c9801060cee004182c7801060b0e004182ba801060aca004182b7801060af2004182c0801060286004180b2801060e4a00418001801060e6a004182be801060b0a004182c88010607b60041815c801060072004181b3801060c8200418394801060c920041817a80992005703e90015c0f54005703ed0015c1694005703e50015c18840057069d0015c15c4005705670015c187c0057054f0015c1844005704d50015c183c005703cd0015c12cc005702030015c12b4005704af0015c12d4005704bd0015c131c005704cf0015c135c005704df0015c13a4005704f30015c13f4005705090015c1454005705210015c197c005706df0015c151c005705530015c157c005706e10015c1534005705590015c15a40057068b0015c0eec005700810015c0fac005700010015c0fd4005703710015c0fbc005705930015c19dc0057058f0015c161c005705750015c15940057056f0015c15e4005705810015c050c005701650015c1c94005707350015c0ee4005701110015c1984005705230015c14640057050b0015c13fc005704f50015c13ac005704e10015c1364005704d30015c1324005704bf0015c12dc005704b10015c132c0057002b0020c0ec4008303670020c0b14008302cb0020c0ae4008302bb0020c0ad4008302b10020c0f6c008303d30020c0f84008303e30020c0034008306950020c069c008300790020c1584008306290020c1b94008305570020c007c0083003f0020c04dc006d) (ReplayFast.packedGroup 4 0x2b82a9800ae0abe002b8370800ae0a9a002b82ac800ae0ad2002b8345800ae0776002b81dc800ae058e002b8162800ae0016002b81fa800ae0002002b8061800ae0196002b806a800ae0722002b8040800ae07d6002b81f7800ae0aea002b80a1800ae0b26002b82b2800ae0ade002b82bc800ae0afa002b82c2800ae0b1a002b82ca800ae0b32002b833d800ae0cee002b82c7800ae0b12002b82c3800ae0b02002b830c800ae0c2a002b8320800ae0b06002b8007800ae00fe002b8041800ae07b6002b81ec800ae0566002b8157800ae04ae002b8375800ae04b6002b81f0800ae07c6002b81d3800ae0b36002b81c5800ae0e26002b80d5800ae03b2002b80f5800ae0142002b80da800ae0726002b8045800ae0756002b814280f7a001f00010007c0e44001f00810007c0fac001f06190007c184c001f03d70007c0c84048d000b80008002e0722000b80408002e07d6000b81f48002e07aa000b81f68002e0b4a000b81f28002e0c42000b834e8002e0ae2000b82b38002e0c3e000b82a78002e0c22000b826a8002e0c1e000b81e68002e0966000b81018002e095a000b82578002e096a000b825e8002e098e000b82678002e09ae000b826f8002e09d2000b82798002e09fa000b82848002e0a2a000b82908002e0cbe000b836f8002e0a8e000b82a98002e0abe000b83708002e0a9a000b82ac8002e0ad2000b83458002e0776000b81dc8002e0222000b83308002e0a46000b828c8002e0a16))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b81f6800ae0b4a002b81f2800ae0c42002b834e800ae0ae2002b82b3800ae0c3e002b82a7800ae0c22002b826a800ae0c1e002b81e6800ae0966002b8101800ae095a002b8257800ae096a002b825e800ae098e002b8267800ae09ae002b826f800ae09d2002b8279800ae09fa002b8284800ae0a2a002b8290800ae0cbe002b836f800ae0a8e) (ReplayFast.packedGroup 0 0x2b81f4800ae07aa))))
def a15 : List (Nat × Nat) := [(0,0x480214060010), (5,0x7f824010a010), (7,0x1ce0b80480214050010), (21,0xea05f824010a010)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf82858003e09fe000f827a8003e09d6000f82708003e09b2000f82698003e0992000f825f8003e096e000f82588003e09c6000f830c8003e0c2a000f81c78003e001a000f803e8003e00fe000f81ec8003e07ae000f8007800fe0642003f8167800fe051e003f8373800fe04b6003f81f0800fe070e003f81c5800fe0e26003f80ea801ca004f03ef0013c0fb4004f05930013c19dc004f058f0013c161c004f06210013c0fa4004f05750013c187c004f03e50013c153c004f06110013c0f54004f04d50013c183c004f03cd0013c12cc004f02030013c12b4004f04af0013c12d4004f04bd0013c131c004f04cf0013c135c004f04df0013c13a4004f04f30013c13f4004f05090013c1454004f05210013c197c004f06df0013c151c004f05530013c1564004f05650013c15bc004f05790013c1604004f057d0013c1624004f069d0013c15c4004f06e10013c1534004f01430013c002c004f03f50013c1b5c004f05670013c157c004f05690013c1a04004f05a50013c1a2c004f03b90013c0eec004f00010013c030c004f00d50013c0e44004f00810013c0fac004f05850013c1634004f05950013c1664004f067b0013c0444004f06610013c148c004f05190013c142c004f04ff0013c13d4004f04ed0013c13ac004f04e10013c1364004f04d30013c1324004f04bf0013c12dc004f04b10013c1864004f06150013c184c004f0027001fc0e3c007f000d001fc01f4007f007f001fc0f64007f069f001fc1bdc007f03d7001fc0cc4007f0667001fc0b3c007f029f001fc166c007f038b001fc0924007f03e3001fc0694007f0387001fc0724007f01d500394009e0002002781c88009e0102002781f58009e07d2002781ea8009e07da002782d28009e07ca002783108009e0d3a002782b88009e0ace0027830f8009e0a9e002783088009e09aa002783078009e079a002782598009e0406002782568009e095e0027825a8009e097a002782638009e099e0027826b8009e09be002782748009e09e60027827e8009e0a120027828a8009e0a420027832f8009e0dbe002782a38009e0aa6002782af8009e0dc2002782a68009e0ab2002782b48009e0d16002781dc8009e0c320027830a8009e07b600278013800fe0106003f81ec800fe0662003f81278199a004f03db0013c0fbc004f03ed0013c164c004f06770013c163c004f06210013c0fa4004f05750013c187c004f03e50013c153c004f06110013c0f54004f04d50013c183c004f03cd0013c12cc004f02030013c12b4004f04af0013c12d4004f04bd0013c131c004f04cf0013c135c004f04df0013c13a4004f04f30013c13f4004f05090013c1454004f05210013c197c004f06df0013c151c004f05530013c1564004f05650013c15bc004f05790013c17a4004f01dd0013c00ac004f000b0013c0fd4004f05a50013c1a74004f05710013c159c004f055f0013c1b84004f054d0013c15a4004f068b0013c0ee4004f03bb0013c0004004f00c30013c033c004f00d50013c0e44004f05870013c1604004f01430013c0594004f00810013c0fac004f07350013c15f4004f05890013c0f5c004f0027001fc0b6c007f028f001fc0a64007f0297001fc0f84007f03f1001fc0f3c007f0713001fc0654007f01e9001fc015c007f03e7001fc018c007f0121001fc0bd4007f0199001fc0e940d8d002781eb8009e07de002781f68009e0b260027833b8009e0b1e002783108009e07d2002782ba8009e0c3e002781f28009e0a9e002783088009e07aa0027826a8009e0c1e002781e68009e0966002781018009e095a002782578009e096a0027825e8009e098e002782678009e09ae0027826f8009e09d2002782798009e09fa002782848009e0a2a002782908009e0cbe0027836f8009e0a8e002782a98009e0ab2002782b28009e0ade002782bc8009e0bd2002780ee8009e0c76002782c38009e0b02002782be8009e0b120027834e8009e0ae2002783708009e0a9a002780a18009e0016002781fa8009e0dae002782b38009e0abe002782b48009e0d02002782d28009e0d16002781dc8009e0776002780008009e0186002780678009e01aa002780698009e0722002780408009e07d6002780b28009e0222002783308009e0a460027828c8009e0a160027827f8009e09ea002782758009e09c20027826c8009e09a6002782648009e097e0027825b8009e09620027830c8009e0c26002781238009e0492002781d28009e064e002781c38009e046e0027802f8009e07e2002781f08009e0aae002780c58009e0e26002783148009e06a6002780e78009e03ae002780f18009e03d2002782b08009e011e002780a58009e0332002781bf8009e020a002780748009e0796002781ce8009e0d46002781808009e0e82002781e98009e004e00368015c002c005703f50015c0fa4005703d50015c0fb4005705a50015c0f94005706210015c1a74005705710015c159c0057061f0015c153c005706110015c13540057060f0015c0f34005704b30015c080c005704ad0015c12bc005704b50015c12f4005704c70015c133c005704d70015c137c005704e90015c13cc005704fd0015c1424005705150015c14840057065f0015c1b7c005705470015c154c0057055f0015c1b840057054d0015c1564005705690015c1a2c005703b90015c0eec005700010015c030c005700cf0015c0354005703910015c0204005703eb0015c15d4005705650015c15bc005705790015c0444005706610015c148c005705190015c142c005704ff0015c13d4005704ed0015c13ac005704e10015c1364005704d30015c1324005704c10015c0fbc005705930015c19dc0057058f0015c1864005706150015c184c005702c50015c0b34005702c70015c0b2c0057002b001fc17a4007f069f001fc0774007f007d001fc020c007f0085001fc0f6c007f03d7001fc07a4007f0057001fc0acc007f0247001fc0f9c007f03e1001fc0e94007f0327001fc0654007f03f1001fc04f40331) (ReplayFast.packedGroup 3 0xf833b8003e0b1e000f82c38003e07d2000f82ba8003e0c3e000f81f28003e0a9e000f81ea8003e09aa000f83078003e079a000f82598003e0406000f82568003e095e000f825a8003e097a000f82638003e099e000f826b8003e09be000f82748003e09e6000f827e8003e0a12000f828a8003e0a42000f832f8003e0dbe000f82a38003e0aa6000f82ac8003e0aca000f82b78003e0af2000f82c08003e0afa000f82c48003e0d3a000f82b88003e0dc2000f82a68003e0286000f80058003e07ea000f836b8003e0b4a000f82b38003e0abe000f82b48003e0d16000f81dc8003e0776000f80008003e0186000f806a8003e0722000f80408003e07d6000f80888003e0cc2000f82918003e0a32))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x111001fc1984007f0523001fc1464007f050b001fc13fc007f04f5001fc13ac007f03d5001fc1354007f060f001fc0f34007f04b3001fc080c007f04ad001fc12bc007f04b5001fc12f4007f04c7001fc133c007f04d7001fc138c007f03d7001fc0c84007f023903734003e0c42000f83088003e07de000f80138003e0c82000f81f68003e0b26) (ReplayFast.packedGroup 1 0x1fc003c007f03db001fc1884007f0611001fc0fbc007f0027001fc1904007f0001001fc0e44007f0081001fc0fac007f))))
def a16 : List (Nat × Nat) := [(7,0x48021405e010), (19,0x75824010a010), (21,0x5f824010a010), (31,0x480214050010)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bf001fc0ff4007f042b001fc1694007f05cf001fc1154007f044b001fc19c4007f0399001fc119c007f003f0022c118c008b03770022c0db4008b04510022c11ac008b00450024c1794009307090024c17d4009306ab0024c071c0093008b0024c04cc009304430024c0af40845004580d0801160bfa004580788011601ee0045807c80116039a0045836d80116032e0045833980116023205c8800ac0374002b0015006d400fe075e003f80df800fe007e00458342801160bde004582ff81792008303bb0020c1a4c008303c30020c0f24008303bd0020c0efc008303c10020c0ff40083042b0020c1694008305cf0020c11540083044b0020c19c4008304470020c119c008303a50020c0914008303270020c118c008300950020c07dc0083002b0020c00fc008300dd0020c005401b5003f80c4800fe03ee003f804a800fe033a003f80df800fe0d0a003f80cd800fe0bfe003f80c8817920057065b0015c1954005706190015c185c005702830219400a6071a0029830a800a60c3200298138800a604b6002981cb800a60cce0029819a800a60662002981d3800a6071e0029814f800a6054e00298154800a6001600298316800a608ce00298208800a6086600298221800a6001e0029819f800a6004a00298014800ae077e002b81e4800ae0cca002b81dc800ae078a002b816a800ae05a6002b8162800ae008e002b8368800ae04ce002b8235800ae06fa002b8369800ae05ea002b8103800ae03de002b80d2800ae0172002b8013800ae0846002b8098800ae025a002b800f800ae006e002b80dc806ca0053000f0014c110c005304670014c0e5c005300290015c0e64005702c50015c0ae4005702b30015c0adc005702c10015c0b0c005703b90015c11ac005704370015c108c005706930015c06940057008b0015c007c005703c30015c027c005702f70015c0bb4005701bd0015c009c005701ed0015c04b4036500298007800a608ce002981cb800a6071e00298133800a606fa0029817d800a60da600298103800a605de002981e1800a60d6a00298211800a60d2600298235800a6003e0029801e800a60772002980f7800a6034a0029805c800a605aa00298169800a6004e00298096800a60266002980d9800a6037200368013c0c6408a10025830f800960c3a002581cf80c42003305d7000cc04e4003301cb000cc073c006d000f831e8003e0c56000f830d8003e0c16000f81e38003e0c4a000f81df81992001706210005c187c001706110005c183c001705a50005c19040017000b0007c0f1c001f06f10007c1994001f062f0007c0ef4001f02e901df4002e067a000b81c78002e0dfa000b81e48002e0cca000b81dc8002e078a000b816a8002e058a00488000c18840003069d0000c15c4000305670000c080c000306e10000c187c000306190000c1854000306110000c183c000305a50000c12b4000303e50000c0fbc000303cd0000c0fb4000303d50000c0fa4000304af0000c153c000304b30000c164c000304d50000c15d4000304b50000c19dc000304bd0000c163c000304c70000c161c000304cf0000c135c000304df0000c13a4000304f30000c13f4000305090000c1454000305210000c197c000306df0000c151c0003054d0000c154c000305590000c157c000305650000c15a40003056f0000c1a2c000305790000c0ee4000303bb0000c1604000301430000c0594000300810000c0fac000307350000c0004001703910005c00ac001700270005c19040017000f0005c0f6c0017003f0005c020c001703d90005c002c0033025b000cc0b540091000b83108002e0d3a000b82b88002e0ace000b830f8002e07ca000b82a78002e0c22000b81ea8002e09aa000b83078002e079a000b82598002e0406000b82568002e095e000b825a8002e097a000b82638002e099e000b826b8002e09be000b82748002e09e6000b827e8002e0a12000b828a8002e0a42000b832f8002e0dbe000b82a38002e0aa6000b82af8002e0ab2000b82b48002e07de000b81f68002e0b26000b833b8002e0b1e000b82c38002e07d2000b82ba8002e0aca000b82b78002e0af2000b82c08002e001600198370800660a9a001980a1800660afa001982c4800660b4a00198345800660772001981dd800660002001980618006607ea0019806a80066001e001981ed80066004e001983208006600320025811f8009607c2002583898009603b20025801f800960106002581ec800960b0600258065800960102002581f5800960c320025830b800960716002581258009607c6002580d5800960142002581c9800960116002581ef80096054e00258140800960dd6002581438009605120668800cc0fa4003303d5000cc0fb4003305a5000cc0f9400330621000cc1a7400330571000cc159c0033061f000cc153c00330611000cc13540033060f000cc0f34003304b3000cc080c003304ad000cc12bc003304b5000cc12f4003304c7000cc133c003304d7000cc137c003304e9000cc13cc003304fd000cc142400330515000cc14840033065f000cc1b7c00330547000cc154c0033055f000cc1b840033054d000cc156400330569000cc1a2c003303b9000cc00040033003f000cc020c003303d9000cc003c003303db000cc0fbc00330593000cc19dc0033058f000cc15d400330565000cc15bc00330579000cc15f400330589000cc009c00330583000cc00ac00330587000cc160400330143000cc002c003303f5000cc1b5c00330681000cc0eec003300c3000cc0354003300d3000cc0e4400330165000cc0204003303eb000cc1cd400330111000cc198400330523000cc14640033050b000cc13fc003304f7000cc13d4003304eb000cc1384003304d9000cc134c003304c9000cc12fc003304b7000cc12c4003306bf000cc09ac0033037d000cc081c0033024b000cc0f4c003303e3000cc06ac003301c9000cc073c00330037000cc00d400330029000cc009400330561000cc1a8c00330629000cc00640aad) (ReplayFast.packedGroup 3 0x3c1000bc0f0c002f06f3000bc0b9c002f02f9000bc0bec002f02ed000bc1904002f0269000bc099c002f05cf000bc0ff4002f042b000bc112c002f0455000bc119c002f0447000bc0e1c002f0243000bc0e64002f0671000bc10dc002f0241000bc0e24002f0041000bc091c002f06c7000bc0e54002f03b7000bc0054002f00e1000bc076c002f003f000bc10cc002f02a3000bc0a54002f0443000bc1004002f00170022c1794008b00f10022c03dc008b00f90022c1b6c008b06730022c038c008b01190022c16f4008b00e702e44005e086e001781cc8005e0be6001782fa8005e011e0017800b8011608460045815f8011608d6004580d280732007f01db001fc0384007f03b7001fc0ef4007f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2981e1800a60bfa00298078800a601ee0029807c800a60cd60029836d800a60ce600298071816f2002f038d000bc0e3c002f0621000bc1864002f0615000bc184c002f0611000bc182c002f05a5000bc09c4002f0667000bc096c002f03a7000bc0cc4002f0335000bc0e5c002f0029000bc0eec002f03c9000bc1a4c002f03bd000bc0efc002f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2981c6800a60c420029830e800a60c320029830a800a60b4a002980b0800a606760029812c800a60cce0029812e800a60776002981e4800a60d26002981de800a60782) (ReplayFast.packedGroup 0 0x2981d9800a608ba0029822a800a6089600298215800a607fa0029831f800a60b9e))))))
def a17 : List (Nat × Nat) := [(0,0x24010a010), (5,0xf207883a81820bd05802bc154085), (7,0x3cc19c085), (10,0xa0030010004101f00f0070011), (11,0x1e20af05682a810a011), (12,0x7f027810007f03d015c08e03e010007c03400e), (18,0xfc06e8368138085), (19,0x8003cc1bc0dc068028010a060), (20,0x17007983c015a0aa04282000fa06b), (21,0x7982e010a034)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x782a98001e0a8e0007836f8001e0cbe000782908001e0a2a0007828b8001e0a12000782888001e09fa000782798001e09d20007826f8001e0dba000780198001e0af6000780ee8001e0afe000782bc8001e0b0a000782b78001e0b1a000782b28001e0b2a000782cc8001e0b3a0007833e8001e0b3e000780d28001e000e003d829a800f60a72003d829e800f60a8a003d82a4800f60a56003d82a8800f60cda003d82ad8155a000f01170003c04bc000f0007001ec06cc007b01c10080400ce077a003382d2800ce0dea0033826e800ce09ce00338278800ce09f600338283800ce0a260033828f800ce0cba0033830e800ce0e1a003382f7800ce0be600338295800ce02ea0033829e800ce03060033829a800ce022e00338097800ce000e01008002c012c000b03bd0002c0004000b00050026400b60daa002d82d2800b60dea002d826e800b609ce002d8278800b609f6002d8283800b60a26002d828f800b60cba002d8310800b60c3e002d822b800b608ca002d8226800b60b36002d82ba800b60b26002d82a7800b60cf6002d8337800b60b32002d82b1800b60b2a002d82b6800b60b1a002d82bb800b60b0a002d82be800b60afe002d82bc800b60af6002d8388800b60ade002d8346800b60a56002d82b2800b60a6e002d82ad800b60aa205448002c1734000b03bd0002c0004000b060f0002c1834000b05a50002c00bc000b00330002c1164000b04690002c0ffc000b042d0002c1114000b04270002c1054000b001f0002c0884000b03090002c0e7c000b002d0002c0014007b0007001ec16fc007b06db001ec03ec0ce500338000800ce005e003382e6800ce077a00338019800f60b7e003d807e800f6007a005180288014e0bc6005383028014e0c0e005382108014e0882005382078014e00da005380da8014e003e005380608014e037a009c801ec1734007b060f001ec1834007b05a3001ec16cc007b03f7001ec0fe4007b0221001ec0304007b006d001ec0c24007b039f0027400be0ba2002f82e9800be0baa002f820d800be0876002f8204800be0362002f800f800be007a002f80db800ba00a305cd0028c0efc00a303bd0028c000400a305a50028c00cc00a305bf0028c03ec00a3011b0028c172400a300eb0028c19cc00a304170028c101400a304290028c007c00a3003d0028c030400a301a5000c400ce0b9a00338000800ce0c1e00338306800ce0b4a003382d7800ce0b62003382d5800ce044200338184800ce073e00338016800ce080e0033805c8013a005b00890016c011c005b003300164013e034a004f804e8013e037a01b28019c00cc009f01b70027c1c7c009f069b0027c06c4009f01170027c17ac009f05c10027c03fc0b79004d8025801360b9a004d8307801360c1a004d81fd8013608b6004d822480136081a004d82308013608be004d821f80136083e004d802380136034a004d805c80136003e004d8110801360032004d8184801360b92004d81cf801360236004d80d9801360b7e004d80db80136000a07068025c00fc009704610025c07bc08bd003f80f9800fe03f2046c801dc188400770611001dc1694007703c9001dc1a4c007703bd001dc0efc007703c1001dc0f0c007706f3001dc0b9c007702eb032040056002e0015832b800560cb20015822e80056001e0015801d8005608ce00158018800560776001582238005607920015834980056077e001581e18005605f20015817b80056002a003f81db800fe03e6003f81b4811aa002b003b000ac119c002b0045000ac00c4002b03bb000ac1a4c002b03c3000ac0f04002b03c9000ac0ef4002b0017000ac1174002b0455000ac112c002b042b000ac0ff4002b05cf000ac1694002b0015001fc0604007f003f0025c17e4009705fd0025c03c4009700f70025c03e40097066b0025c1b6c009705bd0025c038c0ce5004581c6801160c320045830a801160cce0045812f8096a0063038d0018c1864006306150018c09bc006302ab012d4005600760015823380056001e0015800b8005608ba001581c7800560c32001583098005607760015822380056079200158349800560112001581df8005607860015817c8005605f60015802280056002a003181ca800c6009200318015800c6085e00318048800c604da00318124800c6086e003181218099a002b0447000ac185c002b0615000ac0054006300d90018c0e5c006303850018c00c40097004f0025c1044009704510025c0c3c044500458007801160776004581e480116077e004583498011607860045817b8011605f200458223801160cb60045832c8011607320045835a8011608d60045805c8011608860045815280a720077000f001dc005c0077045d001dc18fc0077063d001dc0e340077038f001dc186400770615001dc18440077060b001dc0ecc00770041001dc096400770667001dc0e5c0077025d001dc0e440077026d001dc0eec00770447001dc10bc007703c9001dc1a4c007703bf001dc0f0c007702f9001dc0bec007702f7001dc0124007701f9001dc011400770181001dc0374007700d7001dc0e6400770385001dc00ec0097004b0026c098c009b04230026c1004009b03870026c08a4009b020b012040126072a0049804b800aa008b06190022c1854008b00170022c18fc008b03b30022c0104008b06670022c0e34008b02590022c0974008b03bb0022c0f24008b0029001f401060c420041830e80106074e033a801fc0efc007f03bd001fc187c007f044b001fc153c007f000f001fc1174007f0455001fc10ac007f03fd001fc173c007f05a5001fc1bd4007f04dd001fc139c007f04f1001fc13ec007f0507001fc144c007f051f001fc1974007f0621001fc1a74007f0571001fc159c007f061d001fc0e44007f026f001fc09b4007f03bb001fc10bc007f0693001fc0f04007f03c3001fc19c4007f05e5001fc054c007f068d001fc1c34007f05f3001fc05c4007f055f001fc14ac007f0117001fc154c007f0535001fc151c0a79) (ReplayFast.packedGroup 4 0x5710002c187c000b060f0002c1834000b06d50002c1b4c000b02070002c03b4000b062f0002c1734000b06cb0002c012c000b002d0002c00bc000b054f0002c19bc000b05630002c15b4000b00050003c0064000f05750003c1af4000f05770003c154c000f05470003c1b7c000f065f0003c00cc000f05210003c164c000f05170003c19dc000f0007001ec1444007b058b001ec1034007b0461001ec107c007b0591001ec02e4007b01a5001ec007c007b0585001ec0884007b057f001ec0c24007b057b001ec0e7c007b05f3001ec17d4007b01b3001ec07ac039900338302800ce0c0e00338304800ce084200338234800ce088200338207800ce036a0033800f800ce0182003380de8027a003305a5000cc1bd4003304dd000cc139c003304f1000cc13ec00330507000cc144c0033051f000cc197400330621000cc1a7400330571000cc159c0033061d000cc186c003305b9000cc16ec00330459000cc10f40033040b000cc107400330527000cc14d4003300b9000cc069400330047000cc007c003300190019c14ac006705570019c14f40067055f0019c154c0a8d0007833b8001e0b1e0007801d8001e0772000780448001e0daa000782d28001e0dea0007826e8001e09ce000782788001e09f6000782838001e0a260007828f8001e0cba000783378001e0ac6000782b68001e005a000780258001e0a52000783108001e0d3a000782b88001e0dc60007825d8001e0c3a0007835e8001e0aee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6670002c005c000b00310002c0104000b064b0002c0ee4000b038d0002c096c000b02c50002c099c000b037d0002c193c000b064d0002c18ec000b05e90002c0b54000b02a90002c0a7c000b03970002c0e9c000b05a50002c1bd4000b04dd0002c139c000b04f10002c13ec000b05070002c144c000b051f0002c1974000b06210002c1a74000b) (ReplayFast.packedGroup 1 0xb03bf0002c0ef4000b00010002c0054000b003b0002c0eec000b026f0002c0e3c000b06190002c1854000b))))
def a18 : List (Nat × Nat) := [(2,0x71c19e0af05682a8120085), (10,0x1e60af05682a810a011), (22,0x71c1f80f2073033c10a07c), (24,0x1fa0c105782b4154085), (29,0x7001e4085), (31,0x1fc0fc04282040e2041), (32,0xfc07803b41d4085), (34,0xfd05802b4154085), (36,0xf30428104072029), (37,0x1fc0fc0780214102041), (39,0x7e02e810007f03e81b00b803e01e00ec05401a)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4d81da80d9a008f00430023c012c008f002f0023c0304008f00370023c0514008f017b0023c00cc008f040d0023c117c008f003d0023c044c008f012d0353400f60632044e8019c0224006701150019c05bc02e5002f8021800be088a002f821a800be08c2002f805b800be0112002f834c800be0122002f804b800be0872002f811b810c200330131000cc04ec00330319000cc0d9c08a50007801d8001e0772000783718001e0976000782628001e0c420007834e8001e0ae20007830f8001e0c22000782668001e08320007820f8001e0836000782128001e08060007820b8001e083a000782108001e09a2000780448001e022a000782a78001e03f20007826a8001e0aea000782c98001e09ae0007833b8001e09be000782c78001e09d2000782798001e09fa000782848001e0a2a000782908001e0cbe0007836f8001e0a8e000782a98001e0ab2000782b28001e0ad2000782b78001e0ac2000782bc8001e0252000780d38001e03ba000780d98001e02da000780e1805ca000b00010002c0054000b003b0002c0eec000b026f0002c0e3c000b06190002c1854000b06670002c005c000b00310002c0104000b064b0002c0ee4000b038d0002c096c000b02c50002c099c000b037d0002c18ec000b02d30002c0aa4000b029f0002c186c000b060f0002c1834000b060b0002c1694000b03bf0002c0014000f06f10003c1894000f02090003c18cc000f06350003c0e0c000f022d0003c0e04043d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1a50023c070c036500378021800de01820037809d800da0043017b0010c06e4004300330010c117c0043043f0010c06940365001d8307800760c1a001d81c0808820033003b000cc0ee40033004d000cc012c00330001000cc187c0033060f000cc18bc00330025000cc172c00330007000cc0064003b0047000ec0144003b00c1000ec004c003b040d000ec104c003b0407000ec05bc003b0033000ec0694003b01e700e44004e0182001382d98004e0002001380218004e0b4a0013800f8004e00420013800e8004e08820013821f8004e0876001382148004e0b92001380448004e022a001380198004e0232001380bc8004e02f6001383398004e0026005382d3800d200a304450028c007c0829) (ReplayFast.packedGroup 2 0x2700210009c011c002700430009c03040027013b0009c00dc002700350009c007c0027043f0009c101c0027016f0009c00cc002700130029c079c00a705d900e34007e003e005382068014e0826005380198014e034a005380e1806ca008f04190023c107c008f04250023c00cc008f))))
def a19 : List (Nat × Nat) := [(2,0x38e0af05682a8120085), (3,0x1f80f2078036817409e04e02140d806a02780f003c011), (9,0xfe07e03c017409e04e024010a08003f81b00b804f02080f002200e), (12,0x8003f01f40f207803b81bc0da06802f81740b4057829c14009e04e024010a06c035013c07800e), (14,0xba04f0270136085), (23,0x7f03c01740b4057829c10a08003f017808203c00f806802200e), (25,0x17007802000fe071036013c082011), (27,0x11e04f01fc09e04100f806802200e), (30,0x10007803781b80d005002140e0060), (38,0x2000ff07d03b81bc0be), (40,0x3f817409c04281f803e01b)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<932 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<932 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<932 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<932 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<932 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<932 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<932 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<932 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<932 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<932 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<932 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<932 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<932 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<932 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<932 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<932 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<932 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<932 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<932 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<932 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<932 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<932 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<932 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<932 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<932 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<932 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<932 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<932 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<932 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<932 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<932 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<932 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<932 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<932 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<932 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<932 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<932 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<932 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<932 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<932 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<932 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<932 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<932 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<932 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<932 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<932 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<932 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<932 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<932 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<932 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<932 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<932 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<932 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<932 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<932 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<932 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<932 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<932 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<932 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<932 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<932 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<932 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<932 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<932 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<932 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<932 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<932 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<932 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<932 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<932 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<932 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<932 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<932 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<932 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<932 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<932 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<932 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 51, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<932 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4979) : outRef i%2≠0 → outRef i/2<932 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4979 → wantedMask (newAt (0+i.val))=get4 s20 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4979 → wantedMask (newAt (64+i.val))=get4 s20 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4979 → wantedMask (newAt (128+i.val))=get4 s20 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4979 → wantedMask (newAt (192+i.val))=get4 s20 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4979 → wantedMask (newAt (256+i.val))=get4 s20 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4979 → wantedMask (newAt (320+i.val))=get4 s20 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4979 → wantedMask (newAt (384+i.val))=get4 s20 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4979 → wantedMask (newAt (448+i.val))=get4 s20 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4979 → wantedMask (newAt (512+i.val))=get4 s20 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4979 → wantedMask (newAt (576+i.val))=get4 s20 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4979 → wantedMask (newAt (640+i.val))=get4 s20 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4979 → wantedMask (newAt (704+i.val))=get4 s20 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4979 → wantedMask (newAt (768+i.val))=get4 s20 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4979 → wantedMask (newAt (832+i.val))=get4 s20 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 36, newAt (896+i.val)<4979 → wantedMask (newAt (896+i.val))=get4 s20 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<932) : newAt i<4979 → wantedMask (newAt i)=get4 s20 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
