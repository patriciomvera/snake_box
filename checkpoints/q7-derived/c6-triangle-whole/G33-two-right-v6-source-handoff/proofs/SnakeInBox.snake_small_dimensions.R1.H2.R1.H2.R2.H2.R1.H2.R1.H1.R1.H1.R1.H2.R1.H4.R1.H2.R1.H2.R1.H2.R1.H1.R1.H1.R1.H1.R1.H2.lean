import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x470d1bd46ad14e45d05e34530505142914b13b119d463d17e45c515d452885e0b8c2de452428c2448237243890d06f019c21e819b21d019845b915b451c2c714102d10b2d15a451826909bc26a09ac5f908ac5f508a81b213901b413d4191063c520063804e13d82fd06242270be0176 else 0x46b91a4461517845911512940a452930a472918a3228b8a3028e4a3128e8a38264c98d307898c3074c1c23d08f2366d1d747251be46b518445dd1501ea47af1ea91d31cb07931e6879131b06bc1aec5d5107c41e304c41d303cc0e46b1183453c2ea0c10bfb2fe830608ecbf206941a2) else (if page < 3 then 0xfac3ec0fc43ee0fb42ee3a08eca3c2ce803b1cec53af01fd3ab4ea53a88ea139dd1eb47a11e346c518845ed1542e2cb882e1cb8647a51e747891c146c11a645e91532dc0b752dd0b732dc4b722d94b6736dd1e646bd1794548b042c08b002c34afc3684a742a951e047611ca47151bf else 0x3e250a23e2d0e74280f313cc10c83ca509a4324f063168c5b31fcc8d31f4c8a3224c8c3b94c0442bcbbf2ef8bc2421d0863e38b552d6cb582d5cb562bb8a9b298d04b25e897d3b7cedc40548da23887711dc87771dd477317bced73e64ed53b505c116fc5be3aacf691464f723dace86)) else (if page < 6 then (if page < 5 then 0x3998e633984e6044ace543948e5141bd07243f506e41c50fc41cd0ff449ce384190e23416905c416d05d43b911e414cdfc37d8df837dcdcb43490d64344dbc40c503040bcdae40310a742990a5365cd633568d5d3570d5b3ee10cb4338fb7433d0ca4334d013408d0343e0ced3384f8d else 0x1238487232047a11c847111b046b119c466169c4480f4c3d20f283d70ee43cf0f003a30d403290f5031c4214ba139b4e683968e4638a0e1b3810dd2370cdb836b0da235acd213440cea3280c232e54b812c54a6c2974a3b267091922047bd1e6c60614c4503138c4250c2424207ac1a6) else (if page < 7 then 0x8c422f067819305f5224488d2204870e11382ce0a3764dd8375ce15383cd3934e0d3734b4b3e2cd4b422c98ad22b44aca2af4a8325b8965257496925348cb22d0e16384ce0d376cd3b2d008c91d4075d1d045a616945a416a85911588e123830dda13844c134e84c412cc4b12cfc966 else 0x3d550fe3d510ed43a4be73adceb6428d09e3ad108a42250884290fde3f70fdb3f68f503d24f483b0cec13af8eba3d28ed93b3ce8e3a14e7e29ace103824e082460c0236cc87d2200bbd2ef087e2eecd9c36d8da036744d33068c122fdcbf62fd01fc0440c1b3054bd612704541114444))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x41f501f41143083f890753f15044146c307217c7b0009824b37f8f093c34f442e1111431d8979444d1153f9cfdd3e3d04c44c513044bd01d42d501b448d1214470ff144491104438fd93f98fe54498fe4447511a3f8d111443d10d3e8d0b23e88fa143e50b043dcf7c43a8f7b3d14f56 else 0x329121b00a00324310c5f1cd8cc910bc72a3cf42101de42df41050c64314f2f3efce7313b82a40a8909839b82650b982e13e40b833d98f1b2e242e23d90f040120c653330c7041fcf42010c04b3b10f3a3f5cf433d002e83d348603d2c7811df4e5b0fccf5239c02003f60fd63c70c81) else (if page < 11 then 0x1f5c7d638d0e30399ce58489d22635d52253328cd1328cccb2f5121e2f5521f2bbd21a2bc4b5c4865218485c8e4485888b2398982485521348492110094e6a484120f483920d483120a482120347f11fa47e11f747d11f347c91f147b02a5392ce3c3590d653288c5d2d78a9e2610d74 else 0x10b800c110443810d84340a348fe241029d0a7c29c0a54294083c16e05b0c9d326cb992e60b972fa8b692e40b8e2de0a5f2998a64294ca522958cfd341c5da1ed07b31ed8dce37344e513c4e2038882f439005c5171c30b110cdd33750e063814e0737fce0035b0d9435bcd6e36606cd)) else (if page < 14 then (if page < 13 then 0x26145cc23b88e9359ce3d3964d683808418100cfbd419cfc94185062411c28a37d09921e80f07397827c00ac26600cc1ec01407ae0af426c09b82dc0b741ee1eb4d7235cc4c63334c600c1442737ccded37b0d9631f06cf37e4df51b1854c0b30fe84400d6d3550a340110770354cd93 else 0x3ca1007408c6a81abc7b81ee47ba1ef0b93413d0484091025409d0693e00f1e3c80fc83f28e033598e013eccfcb412507635a4fd1412907a4211109442912c442d12d1ad45cd1738af3173c5c82890a2528a078b28890553ed0d613e0cfb13c85070415d13544d906b4430fb544b87a3) else (if page < 15 then 0x9782e90130fe009e86bd3034c0c095826730585e2091c25b099026100d8e560a4c4091b2028b1030045261804110189870b80dd634442e4344c24f1db4b943cd0f3339b102e2660f4f09342731ad02463974e651e742e73f007743e186b31ad86b72c2cb13402500a44d0f233c94a5c else 0x12283f546b0094c2591f042d7400ca4409f8280292c8a10960aa709ec6aa288025441f015d28f8fd21ab87d905706a900d4a2309d42d40d5c3a91aac6ac1ab40342928c1128b4a49))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x9602ba49e0286399907c2e8c97e0a5827d42312780120a563a48c9a49e00000a746da0a286e53d8825015ac27c0a910ea0a8429e1ba8e390a686fb0a88c4931502810a241b1453826909fc2950a2c29c38c5121369827809e91600950a5d1b64d5a0a9428f095c2931bb42920a50291 else 0x49e127849e127849e127849e076449e127849e12780a4127849e127849e12781b4127849e127849e127849e02a649e06e9446415e49e004b09e527841a86dd49e0f903cb1278389c44f44a127838e127849e02993930e1449e028810702f73b7127809dca6949e027b49e12780a6cf51) else (if page < 3 then 0x49e127849e127849e127849e005349e08b80a0ccb549e12780bf828449e1278014927849e127849e12780a0127849e127833fc7f249e127849e028749e127849e12780a083fb49e12781b3c2a349e06db49e127849e127849e0e4349e027e49e06dc098805149e07f33b6d27843a5118 else 0x49e127849e12781b3527849e127849e127849e127849e127849e127849e127849e127849e127849e127841a527849e127849e127849e127849e127849e127849e127849e127849e127849e038049e07c349e127849e127849e12780f4127849e1278375527849e127814b127849e1278)) else (if page < 6 then (if page < 5 then 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e12781b4527849e127849e127849e127849e127849e127849e1278423927849e127849e127849e127849e127849e0a7849e127849e127849e127849e127849e127849e127849e1278 else 0x49e127849e127849e127849e127849e127849e127849e127849e127849e02cc49e01b049e127849e079d49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278) else (if page < 7 then 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278 else 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278 else 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278) else (if page < 11 then 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278 else 0x49e127849e127849e127849e127849e02a049e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278)) else (if page < 14 then (if page < 13 then 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278 else 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278) else (if page < 15 then 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278 else 0x49e100649e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e12781b4d27849e127849e127849e127849e1278))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x5042774109bd0425f41088cec23b3a05d01e807c03c01d80c803537088cd816c03e01c00dc06402600b4d816c07601f00e006e03200b4d42233405a01d007803801a80c80292f096cbc2532f08fcbc23b2f08ccbc2232e05701b807c03001780a804d2e05701b807c03001780a801d2e05701b807c030017809801d2d088cb015806c01e00c005a02a0066b01d80bc057d80bc05600bd602f01680afb01780b40572805401a007003001480980119c05e027003e701b80bc04fb80bc04e007ce02f014809ef014809c00f1f08ec7c2331f088c7813c03e010007c03401600747813c05e01f008003e01a00b47813c05e01f008003e01a00747813c05e01f008003e0160074742331d088c7013805c010007403401400647013805c01e008003a01a00647013805c01e007403401400647013805c01e008003a0140065d01e8074037d807403600bec03e01d00dfc03a01b005c60130038010006402c01400446013005801c008003201600a46013005801c00800320140045900c805c02bb807c02e007dc032017003ee01f00c805fe01900b801e2809402a00d00300150090013500e806402b3c05e01f007cf017803c00f3c05e00f005cf017804401f48064012007,0xe170e010deb0dd50dbf0da90d450d2f0ccb0c670c510bed0bd70bc10bab0b950b7f0b690b050aa10a3d0a2709c309950968093a090d08a9087b084d082007f207c507af07990783071f06bb065705f305dd05c7056304ff049b0437040903dc03af0383031f02bb0257022901fc01cf01a20176011200e500b70089005b002d0000) else (0x171097dc425b7108fdc423b7108cdc42237007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061fc0de04f017ef033813c05fbc0d604f017ff03781ac05fc40de04f017ff03881bc05fc40de06b017fd036813405bc40da04d016fd03881b409bb40d604d016fd03681ac09bc40da06b026f903881a4053c40d2067014f903881a40cf610a7d842836109bd8425f6108fd8423b61088d801c006102f01700b00500105801c008003081780b80500105801c008003081700b005001057c2975e06f01f80be05a02b013803dfc0be04f00fff030817c03f840be04f00fff030817c09ff40ba04d00ee102e813403be40c205900cf10288134023840a204d008f1030814409b4409e04d008f1028813c09b840a204f026d3c25f4f08fd3c2234e03701780a004f025011801d9e04f023803f3c0de04f025e7817c09e04bcf028813c01f3c09a04b005eb02781340978e067023801f3813c08e007,0xc090bf30bdd0bc70bb10b9b0b850b210abd0a5909f5099109630935090708d908ab087d084f082107f307c507970769073b070d06df06b1069b0685066f06590643062d061705b3054f04eb04d504710443041503e703b9038b035d032f030102d302a502770249021b020501ef01d901750146011700e800b9008b005d002e0000)) else (if page < 3 then (0xd0050024411c08c0440043401600910470230110010d0058028012208e0460043401600a00488238110010d0058028012208c0440042b813c090047822810c00ecf04f823c10f9e09f047822f3c13e091047e7824411e087cf048823c1173e091047822eb412208d045e502a813408e046022c015920a904c822724152091044e48264122089a904c824411392091044821efe17dbf85c6fe161bf84befe11fbf8476fe111bf03f810007f03d01d80dc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebf03f80fe07a03b01b80bc03ebe85e6fa171be8586fa137be84befa12dbe8476fa111be02000fa07a03a01b00b803cbe03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f00fa07a03a01b00b803cbe03f010007d03a01b00b803cfa07b03580eff81f40f603bfe07d03d81aef2171bc84bef211dbc8446f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f804001e40e806802c00e3c81a40b2039fe07703380dff81e40ee067ba03d00f807503901900a8034fa07903a80d6e2161b8853ee2141b884eee2137,0xd580d020cac0c560c000baa0b540b250af60ac70a980a690a3a0a0b09b509860957092808f908ca08b4089e08880872085c0846083007cc0768070406a0068a0674065e06480632061c060605f0058c052804c4046003fc0398036a033c030e02f802e202cc02b6025201ee018a015c012e0100009c006e00580042002c00160000) else (0x3841b20c904cfc83841b20c9e106c835c133f20e106c835f841b20d7064f8834419e091e1068833c123e20e1068833f4419e0c9048f0834419e0c9f1077834419fdc0de068033c1940c60476f034019e0ca063023809ddc0de068033c19408e02777833c11e04fef06f833c09f9e0c7047813fbc19e0cb027ef833c19604fef068833c09fd60cf065822f6c19e0cb025f5836c19e0cbcf063821c08f920c7043811f3c1920c7023f3833c1920c7d7067832418ff40be05e02ec1640aa04d5f02f01760b20550268075f40be05e02ec1640aa01d7d02f81780bb0590268075f40be05e02ec15409a01d7d02f01760b20550268075ec0be05c02dc1640a601b7a02f01700b50590290069e40ba05b02cc1440920195d82dc16a0b3bc05802b41540a404600b3b01780b005682a811802ceb05d82ac117d60ad055822fac1760ad055dc02c01520a60520220051d00b805802a414c0a40145f028013e09a04b023803dbc0a004f826812c08e00f6f02f814009f04d023803dbc0be050027c12c08e00f6f02f813e09a04b023803db409e04e026c12408a00d6d82ec13608bdb05d827c137b609f04d822eec13e09b045ec02e014009904b0250031b00b8050026412c08800c6c02e014009904a0220031b209904b82268413e09904beb02d8130097049021802dae0b704f825f5c13e09904bcf826412e087,0xfb60f870f580f290efa0ecb0e9c0e6d0e3e0e0f0de00db10d5b0d050caf0c800c510c220bf30bc40b950b660b370b080ad90aaa0a7b0a4c0a1d09c70971091b08c5086f081907c3076d071706e80692063c060d05de05af0559050304ad0457040103ab035502ff02d002a10272024301ed01970141011200e3008d005e002f0000))) else (if page < 6 then (if page < 5 then (0x10007f83e81ec0ee06f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fd0107f83ec1df0007e83e81e80ec05e01f2000fd07d03b01b80bc03e4001fa0f4076037017807cff07d836c177fe0fb07582effc1f60eb06dfe83ec1b60bbfd07d83ac177fa0fb075836ffc1fa0fb05dff83f41f60dbff07e83ec1d70007c83d81d00d805c01e3e41ee0d905cfc03dc1e40e606b02d80edfe0f706b82dffc1ee0e705bfc83dc1ce0b7ff07c83dc16ffe0f907b835ffc1f20f7073fe83e41ea0b58003c41dc0ec07403400e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e1fc0f007783a81cc0ae0377f83bc1ce0cfff07883bc19fe20ef073833ff01da0ea072033015806cfd07883b415bfa0ed07582b7c41da0eb056fd03b81d80eb06502a80d5e20e906482a7e41e20e9064fc83a41ce0c9f1074839c193ec0ee074039c18c0a60334001c20de06e03601a0060e106f03701b00d00500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c1fe0df067827ffc1be0d7067ff837c1b60cfe106f833c13ffe0e106f833f841be0d7067f0837c1b60cfe006e83681a80cc04e0173f01ba0da06a033013805cfc07003741a80cc04e0173f41c20dd06dfd03781b80db06502680b5f00d906b035019009802c7c83841b2099,0xfed0f960f3f0ee80e910e610e0a0db30d5c0d2d0cfe0ccf0ca00c710c420c130be40bb50b5e0b2f0ad90aaa0a7b0a4c0a1d09ee09bf0990093908e3088c083507df07b00781075206fc06cd069e066f061905ea05bb058c055d050704b0045a040303ac0355032602f702c80299026a023b020c01b60160010a00db0085002f0000) else (0x39415802c009e702b009c02c009d4024c0e6028ba05400e8050013fe04f01f803c013fc04f01f003c013e004f018003c013ce04f013803c013ac04f00b003c013a804f00a003c0139804981cc0313c09800f0060027fc09003f01cc021f809003e01cc021e009003981c0021ca0900398043801200730300043c01460900380043801460900300042e814609001d00427812007300f0043c013009003800600212609003980428c12001300871c18dc7023404103fe07ffd03efd81efdc0efe6073f1038f781bfb40dbd606be9034f3819f840c3be05fdd02eec8167440a39a04dbf01fde80f6e407366033b1018d780beb405b5602ba7013d080867c03f3601b9700bca80564c027220118f007c5802e240130e007,0x8aa087b083f081007d40798075c072006e406a8066c063d060105c50589054d051e04e204a6046a042e03f203a9037a034b0335031f030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 7 then (0x9601b005d601b005c7013801e700b801ec00fc58e07c08ddfac0d3b978c97fc0fc03f01f00e7fc0f803f01e00e7f80f803e01e00e7fc0f003f01cc0e1f80f003e01cc0e1f00f003c01cc0e1f80e503e01cfe01ca078039ff03800fc0730307e03800f80730307c03800f00730307803800e60700307f02e80fc07301d7802e80e607001d7282e80e603ae005d01cc0c003afe05b01f80e6036fc05b01f00e6036f005b01cc0e0036e005b01cc0c0036fe05a01f80e6034fe07e02b00fc07c0167f02b00fc0730167802b00e60700167282b00e602ce005601cc0c002ce505401cc051c00a80398180051fc0a303f01cff014607c039fc028c0f0073f005181cc0e1c00a30398182e814607301d54028c0e6028f004f01cc0e001ee504f01cc03dc009e039818003dfc09803f01cc031f809803e01cc031f009803c01cc031ca0980398063f81c009803f0180031f80ac04c01f0058018fc04981f00e7f009303c01cfc01260730387f03940fc013fe07001f80c0013e004981cc0c1ca0e0030004fc019c070027004f8019c060027004ee812607301d56024c0e602c,0xce00cbf0c9f0c7e0c5e0c4d0c350c1d0c050bed0bb10b750b390afd0ac10a850a560a2709eb09af0973093708fb08bf08900854081807dc07a00764072806df06a30667063805fc05cd059105620533050404d504a604770448040c03dd03a10365032902ed02be0275022c01fd01ce019f01700134010500d6009a005e002f0000) else (0x6d824fcc1b7ae093f306bed835fa81b40cc0658228095d20c9044ec8324113d20d9064f48344193920c7044f4832418fb20c9063e8832418fca0c9b3051d5828e9c1474a0a3b3049cd824e5c1279608d045d582341173608d045c7823411746093a3045c9822e8c10f260878b043f3019fb039f7039f5039fb03580afd81ac097ec0da06bce047013f7033809fb819c08fbc0ce047d2067013e9033811fb81a40cfcc0d7cc0cfac0cfcc027b40ba04dba051026ed026812ee81340974409a04ba503280d405a027012c0153400b9409b5409b340939804f6013b804ea013,0x6ef06da06c506b0069b0686063d061b05f905d705b505930571054f052d0518050304ee04d904c404af049a048504630441041f03fd03e803d303be03a90394037f036b03570343032f030e02ed02cc02ab028a026902480227020601e501d101bd01a90195017401530132011100f0009900850071005d00490036002400120000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x8003fc1fa0eb06f033c17de00ed07503901980ac8003c41dc0e806802c37813c01ffc0fc07c03c81e00e4051c001fa0fa07a03b01790007083781b00d00504001e20ec0740340161ac09e04c025c10c016be04f007cd80ec03e01c00dc064026b002000c205e02e01400415500140060024400a0030010004401c00cf007281c39419e092048823f9419e09f049023f941c20df067824afc0fe04001fc0f407602780fb6203978e067027df807282f016008b01669c3398397a01c5c1d40e6afc0a3ec05e02c015a0a3fa05f02ec1640aa04d7982cfec1e7ee0f3f5079fd83ac157f60eb065f683ac157f60ed075f783b41d7ee0ef073f28297d41cbda0e5e9072f903a81cc0e405179828fac147e60ebe7051f9839fac1cfca0a3f3072f583979c1cbf60db04dfd836c197be0db04dee836c137f60dd06dee836c197be0dd06def835c12fee0df06bec835c12fe40da06b0350125e6093,0xabc0a650a1c09d209b1095b091108c7087d0834081307bc0765073306dc06ba067e0642060605a2058a0567051b04f604c404ac04700427041203fd03e803d303b1038f036d034b0329030702f202dd02c802b302770262024d02380223020e01f901e401cf01ba01a501830161013f011d00fb00d900b700950073005100150000) else (0xd8869b06a0153391926aa021800c004aa808a00500138c0cee3013a000f2070837c19e0a0027807b6283f81e407e03201680adfc0fa07b03301900ac054011004b2502e813c03a00f4001f20f207203841bc0dd0678280125b809403e01800bc05a01a0070030017e40d606a033c17c0bb050027c11c01e9701b807c030017809801d0007883b81d00e406a033c161e20e406a034419fc80e106a034419fc80d4068833c1230007203841bc0dc06a033c141b60cf065832010da809c04c0254124014cc056027011a08a00666027012008d0450033901a80cc0645102481140868e00f004001d00980325c07f02780f807603001780b401d2e03f813c07c03001780a801dd60db05f02f01760aa04d5f810007f039813c07dec0be05c02dc14c096d1067823efc08003f81cc0bc03ef005702000e206e036014007c03001780a801dbc0be050027c134096de05f028013e096047554017804401e004d380e5038814409fbb8d8a05a02b6f02f813e000ff07d03b81bc0bef2070837c1a80cf04955409702b80dc03e01800bc05a0290070012aa013c05e00f0027903781a80be05b828013e092047022fc81be0d4067827c125e40f1077839019e0a2ff079037c1a80cf0497f83ec1ee0f207203501960a20494b815c06702380f806002f0075f02e016e0ae054024e6c07301f00e006e026be05c02dc14c093cf05f028012601e9e049807bf812607e8003841a00cf06482c01400910460043c41de0e4067824f9815c0a8053828810d5c08a037012807c03001780a803400e006002ffc1e40ef072033c1450007f83b81c80de06b82f81760a2df067823e000ff079833c17c04f,0x130c12da12c21290125e1248123211ce1175110610c710490fcd0f500ef90e950e590e1d0de10d7d0d410cf80caf0c660c370c080bbe0b4d0ae90a930a490a0009de099408fd08b4086b082c07ed07bb079a07500707067a063b05be0575052c04e30473040f03c6037c0340030402e202c00242020601bd012600dd006c004a0000)) else (if page < 11 then (0x2e916a4144022ba05a7051008bb483f81f007e03c76907e03e00f8078ed60fe03f76b07e01f3b51d0fb41d07a01c0c1c8064e7c717d8a0da06b01680adbb8d8a0d602b6b106d03500b4054ddc0da06b01680ada70ce60c802469c32fe9a06401234d19cf25188416c036c94623c900b601b64a31082e8075920c43888bf7880bf37e8ba20a80145fa2e9dfa05602a0058028bf00a80145fa2e882b00597e0ba3740b536a0b03698aff5f8114086005001800935c2000809ac4af9a84ad95c48795848595448390c44b90444788c40be886f7cf0ddf7a1a9eec34fd48657a70c9f4c192e94323be85a7690230019da41fc0fc03f01f3b583e00f1c08dda0e00306ef07001835883581a805602a6b034d833809d92017403ac400b401a5f805600b38b1bb41c8064,0x936090408d208930854082f080a07f207da07a807900751071f06e006a1066f06570632061a05e805d005ab057905610549053104ff04e704a80483045104390421040903f103a503800368035003380320030802f002d802c002a90292027b0264024d0236021f020801f101cd018e01690137011200d300a1007c005700320000) else (0x1c80d406603201680ac054011004b901680ac05401100480140060025d40e405a02b01500252b03901680ac05400946c0e405a02b01500251503901680ac0540097503300f406e03601ac0b8050026812805400c9683a80f406e03601ac09402abe83a80f406e03601ac09402ab883300d805c028013409400cbe83300d805c028013409400cb083300d805c028013409400c8e83300d805c028013409400c8883300d805c028013409400cbf822809402a00d003801800bb0821808c02600b003801000797821808c02600b003801000789440d06801422310241a00508183e106503180940468143df06503180940468103dd06503180940468103df065012bdc1ce82f817803e01e7c03a305f00fbdc1cf82f807def0e8417803ce806ea0b805900e0065d00ddc164032e706e60b20196ec34d05800c3741a582c0061b902c006121888e0de06e01780b921088e0dc02e6542ff050026804001ac985fa0a00106482fb05000832205000826b12b41dc06e9a84ab07701bafe169825812801600a5f82d304a00525584001f40f604001e80ed3542000f604001dad2047003a6a84001f408003d5a82bf8260031698130018b005550490240024010afc555049004bb51cfc1e40f003901c3a083c81e007203876a3a083c80e5da0e7e0f203974307901cbb51d041e0070e860f003870307503981c806a0330193a11c5c1d40e6035019ba11c0c1d40e40350193a11c0c1cc0e40330193a01c5c1cc066ba45a7051027804401e,0x113510c61057100d0fc30f790f2f0e980e340dd00d6c0d080ca40c400bdc0b780b140ab00a7e0a4c0a0009b40968093608eb08ba08890858080d07dc07ab077a0749072506d906a7065c062b05fa05d605a40572052704f6049d045e043a03fb03c903a40358032602da029b02690237021201e001bb0162011600ca007e004c0000))) else (if page < 14 then (if page < 13 then (0xc405e02de4052019f2039014e202f014c081e40c30207d03cc081fc0fb0207d030c081f40e3880bc023080740230005f02f01700b0050404173720a1bd05cdf82e6e41635806c02e014009a04a01e00c005a02a0067883b81d80e106782c00e1d042020f203901b409a02df003881b00c205e02e014009e02f010678288124091047ff83e81e20de06782f80fd2c035813405e02d00e8032aa04b823811a037019c0b805a01800bc04001d00700300140048e017004001d0098032aa01b80bc050017808003e01100700300092f08d01b00b805a01780b404001e00e804801800aba01c7051024810c0670090012c007103081780b80500105c02800c005a01d00d004401db00b802f01680a804001d00d00339817007602f010007403400cf403c01d80c805e02d013003a5c03b01780b404c00e9704a815406e03500bc058026011004401c00aed616007883b81d60d005801c00c205e02e0140041c0c1e40ea07303900c9d08e060ea07303900c9a6c1fc0f206a01f80c8013dd805a02b5f028813e7812c01f748aaa0a204f008803c0128003c41dc0ec072035019e0b00384001fa0f207883901a80cf05802880e10007e83c81e20e406a034019e0b005101c3a01c5c0d406680039419e0b0038013ee8027804401e8003b81ca0b00384001ca0d005801c32403f81fa0dc06d833c19407e02d00e804401eba00fe04c01f80440188f017807c02000f805801dd00e2e0a38003f41f40e506e74238183900d40660324001fa0f207203841bc0d005002480c1d00e2e06f02780beaa04b80dc06701f00c005e02d007001378140093047007a000fd07903901c20de068033014009203074238b828c0d4066,0x136413441324130312e312c1129f127d125b1239121911f911af11991184116f115a114510bb1065100c0f8f0f530efd0ea60dd80d8e0d010c5c0bf60b9f0b3d0ace0a6c0a0a09c009280881083507e90790076b074a072906d0065f05e10556052404da04a8046b042e0394034802f102cc028f024301c50186010600ca003f0000) else (0x3c4162091f105882a7c41620ad8403e01dc202100ee2021e4043e8086040430203fbd05d82d6f41637a0b5056de82ec15bfa0bd056fe82f41774209f04cd082641234209f048d88286f41430207f038c081c40c302079038df82dc13f7e0a1bf058df82f6040fe061808286020b18082f6020bf8083c41c30107c8386020f9078c041fa0e18083f41e3e80d403bc80d4033c80dc033e4072037f203900cc201d00cfe037017fe03b017ff01f80bff017807f880c405f7e0bb05bdf82ec13fc20de06c0340162060e105082678414209fe10508246000ff07e8394177fe0bf05bc041fe0f98083fc1fbfe0bf05dc041fe0e1ff05f827e020ff078d0010003e01e00e0060020,0x826080407e207c007a0077f076c075907460731071c06fa06e506c306a1067f065d063b061905f705e205cd05ab0589056705450530051b050604e404ce04b804a2048c046904460423040003dd03bd039d037d035c033b031b02fb02db02ba029a02790257023501ec01ca01a8018601490127010400e100bf009c007a00570000)) else (if page < 15 then (0x32402f81780b204d01b80a004f017809804001100670332404b82000f307202f8170067032013c06002f00757e0480040009b40d606a028ef013809003381680ac04e02680bc04401d00676b08003ac1b60bc056817409a01dd880d402701375c1a805a02701372404741e40db06a033c14009004581d80a0032017809804402000b0044019dacc900eb06d833814009c048022c0ec06e030813809a02f013007402600cd502b01372404e817403201780b4035b00b8050026812805e0200088038019b80a004f01800bc0540260100044019ac09a02f016808003a0130064400a004f017808002200caa811002800bc0400110060013f41f40f407603700f9e008003881b80d805c02801340940300064001fc0f206a01fc0e404f01800b403a011e040d405081800b405602a008803dfc0e2050027813407803001680a80190007f03c814004f01800b403a011aa812e03f819c06002f01680380097003f81c40a004f02680c005b55025c11e037017806002f010007c01c0048003f81e40d005001fc0c806002780c005a01d008dc00fe071037014009a030016cb80fe06e01800bc04c00e8003b81a00c904981e00e6070bf03f80fe073037017a5c07f03700c005e02a0075f81fc07f03d01d80dc05e9e02f017007c03b010007c03a00e0067903841ba0d906a033c17c0a004f824811c01ec900ba05b00fe000e106f037019e0918003841bc0d80678247b583f81f0081fd07d03ac1c20db056fe02000fa07403881b80d005c016d8824e7813808102f017004001f00e806801c00c8e02700b803b010007c03a00cf004001f40f407103701ac0b80500180077300d805c027813409402d010004401c00cff07d03b81ce0de05b81fbfc1f40f607703780fd5c08003700f807803701800bc0540290104b815c06e03580f805e02d0077f83901c20dc06a033c141c20cf04f826812c08e00f5c82dc133e80b403be80ec03bf407a01df407302039b905b82a7e41720a98083f41f3620a9048d882b412302031,0x170e166715b31581155214bb1448141613da12e511f011ce117510f9107d101b0fc40f5e0f150e8b0e000d8d0d110ca00c2d0bc90b3c0a970a3309dc0978092e08d708800803076c073a06f006a60674062b05bb05a6051c04b8042e03a4034e0305027b021701c1016b01490129010900e800d500c0009e007c0059003700150000) else (0xe8264a2fd1744b5057f0b8050025e10007f03c81d60e406f035c1a80cf066032417c0bc05b828814009c04801fc0e406e034019c0b405602a014009e04d01f00c005e026011008003a0100070032000ff072035c19e0be05b828b7796a0afe100072035c1a80cf050008403bae0a205002400ce05a02b013c09a030017809804402000e804001e00ce406b82f013806702d01580a004f02680bc04401d0088033b59c082fc0fe06a02840ec06e02f81680ac05402780bc0457009703a81c80d7037019c0b4056028013406002f011003bc81e20eb072035019e0c905802b4153d042e010107901f80dc06702800c3a084442000eb07203781ae0d406782c00e406e034014009a04a0180074019dac22210007903c41c80d406782c0144050026812803a00ce8217008003c81e00eb06f033c17c07203701a00a0030c900b901b00a2000e406b828814009c03381680ac050027813405e026011007402200cc9410007f83901ae0cf05f02880fc03a01b6b02f013809003381680ac04d017808803a00cdde5fa2e884bc2000fe07583901b60d405e02c00ce050027813405e02000eeef2fd174425e10007f03c01d60e406d82f00ce050027813406002fdde5d2051028412409003f814009e04d017808803a0100078032000ff075836c19e0be8e01c80b405602781340960220100074018006e826ef0b804001e00eb06d82f00e406e034014009a0308003c81e20e406a033c1920b0054828b779748afe0e406d835019e0c9051028004402100ee9c2d38394045bbcb0014e08e03241700b0054829814009c04902400e406e02d01580a004f026811807802b014008804001d0080038018006d8a17008083c81d60e406781d80e406e03401680ac050027813406002f01000772504701e40d606a033c17c0a2050024812004f017808804001d008003c018004e825fa2e883c81d60e406a033c19207201880bf779928b4e11c07f83901a80cf05f828814009c026808804001d0066c5325169c23c0f205f82dc14406402d015809e022010007401d92823a0f205f828812409003381680ac04f02680c005e0260110043c81d40e6072035812409002b0134021dac28010007903c41c80d406783241600a201f00e006002000ef4136284bc2020f207583900dc06702d01580a004f02680c004001ded66c50b004041e40f1075839019e05a02b014009e04d010007725036c1ac0d406782f81440a0048013c05e026011008003a0100078030009d04dde17008003c01c80db06a033c1980a003901b80d00500187412fc05c01e40b105481c80dc0680280137b585f81fc076037018409e02fe8217007903c010007203701a00a0030,0x1e801c121bae1b211a3c197e18bd17fe1781170e1619155814a41472138c12ff1268117310980fca0f800ee80e340db60d0f0cdd0b4c0a4a094808ae07d30705062a05ad04df040403360241017300e600800000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1001 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4648 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank) i else 0x2000000000000000000000000000000000000000000000000000000000000040000000000000000000400000000020000000001000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000001000080000000000140040810409092005080000510010000800441800451a0004001804520015000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4649 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4649 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4649 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4649 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4649 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4649 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4649 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4649 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4649 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4649 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4649 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4649 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4649 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4649 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4649 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 41, refAt (960+i.val)<4649 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1001) : refAt i<4649 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_8 : i<512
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4649, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1001) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4649, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1001
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ec83cbc12cc0f2f076b03cbc0aa40f2f04d103cbc0fe40f2f07cd03cbc1f440f2f050d03cbc1e540f2f068f03e741e56071a0795827881e560f06079580aa81e4a074b03fb01d2c0fe4074b028701d2c0024074b058101d2c1294074b06cf01d2c0614033d007183b5801c60742007183bb801c608ae0071827b801c60716007183d9801c607ee007182b3801c606e2007182b0801c606de007182ac801c60aa2007181fc801c6055200718268801c6071e007183e4801c60ef60071829e801c60852007182be801c6071a007182a1801c60a9e007182a9801c609fa007182ae801c609fe00718259801c606e6007182b7801c60f32007182ca801c60a96007182bf801c607f600718073801c6074a0071814a801c60d8a00718366801c600e20795812b81e5600ca0795803d81e5600c60795806181e56018a0795827881e560d46079583c981e560a1a0795826f81e56095a0795834a81e560d2e079580fb81e56044a079582c081e560b420795815781e5601620795801a81e5600660795832681e56003e07958007817f20f2700a703c9c1b1c0f2700ab023440316085200c583e7803160ab600c583538093a00e306cd0038c1b1400e302950038c0e3c00e3077b0038c14f400e304290038c15f400e305430038c153c00e305590038c154400e3054b0038c15fc00e3053f0038c0fec00e303f90038c11b400e304a90038c002400e307ad0038c167400e305810038c15dc00e303830038c0e1c00e304a50038c1a5400e306df0038c11fc00e307cf0038c143400e305a10038c15d400e3055b0038c029c00e306af0038c19c400e306a70038c01c4018b00c5023440e960ed603a581d080e960eee03a5822b80e9609ee03a581c580e960f6603a581fb80e960ace03a581b880e960ac203a581b780e960ab203a582a880e9607f203a5815480e9609a203a581c780e960f9203a583bd80e960a7a03a5821480e960afa03a581c680e960a8603a582a780e960aa603a5827e80e960aba03a5827f80e96096603a581b980e960ade03a583cc80e960b2a03a582a580e960afe03a581fd80e9601ce03a581d281e4e0d7e079383c981e5604ae079583c681e560d520795837c81e560dee079582d081e560b020795828681e5603f60795825281e5609be0795835b81e560446079581578082a04af0429012bc0fe404af029d012bc016404af0747012bc1a9c04af06a5012bc15dc04af055b012bc155404af0219012bc121c04af025703cac09b40e41079381c581e4e0ed6079381fb81e4e0ace079381b881e4e0ac2079381b781e4e0ab2079382a881e4e0a96079382bf81e4e071e079383bd81e4e0a7a079381fd81e4e07f20793822b81e4e09ee0793814381e4e0012079383e581e4e0b020793835481e4e094a079380cf81e4e030605a081d2c1dac074b03a101d2c1ddc074b045701d2c13dc074b038b01d2c1ecc074b03f701d2c159c074b037101d2c1584074b036f01d2c1564074b055101d2c0fe4074b02a901d2c1344074b038f01d2c1f24074b077b01d2c14f4074b042901d2c15f4074b038d01d2c150c074b054f01d2c154c074b04fd01d2c1574074b04ff01d2c12cc074b037301d2c15bc074b079901d2c1654074b054b01d2c15fc074b03fb01d2c039c074b07cd01d2c1f2c074b07d101d2c1434074b03a503c9c0a9c0f27079303cac13940f2b079703cac01940f2b015303cac13c40f2b078303cac1e540fa7011102ad40e960ed603a581c580e96071e03a583bb80e960f6603a583e480e960ef603a5829e80e96085203a582be80e960a8603a582a780e960aa603a5827e80e960aba03a5827f80e96096603a5822b80e9609ee03a5815480e9609a203a583e880e960a1a03a581d080e9607ee03a582b380e9606e203a582b080e9606de03a582ac80e960aa203a581fc80e96071a03a581b980e960ade03a583cc80e960a9603a582bf80e960f9a03a583e580e960b2a03a5807380e96074a07d382ad81f4e0d4e07d3827281f4e00f607d380a981f4e049e07d3827881f4e0222078283e8c0fec0fa303f903e8c137c0fa304ad03e8c07dc08e5024f82148093e07f2024f81648093e0432024f82438093e08fe024f813c8093e0aea024f812781f460e2207d1828881f460cea07d1835681a02074b077701d2c1ecc074b07c901d2c10a4074b076b01d2c0e84074b045701d2c13dc074b038b01d2c0fdc074b056701d2c0dc4074b056101d2c0dbc074b055901d2c1544074b03f901d2c0aa4074b04d101d2c0e3c074b077b01d2c14f4074b057d01d2c0e34074b054301d2c153c074b055301d2c13f4074b055d01d2c13fc074b04b301d2c0dcc074b056f01d2c1e64074b054b01d2c15fc074b07cd01d2c1f2c074b03fb01d2c039c074b07cf01d2c13c4074b074701d2c030c074b03a503e8c0ac40fa304ad03e8c14340fa300a703e8c1b1c017103a583bb80e960f6603a583e480e96085203a583b580e96074203a5822b80e9609ee03a581c580e9607ee03a582b380e9606e203a582b080e9606de03a582ac80e960aa203a581fc80e96055203a5826880e96071e03a583bd80e960a7a03a582be80e96071a03a582a180e960a9e03a582a980e9609fa03a582ae80e9609fe03a5825980e9606e603a582b780e960f3203a582a580e960afe03a583e680e960f9603a5807380e960f9e03a5827880e960e8e03a580a980e960b2a03a583e880e96074a07d383c181f4e0a1a07d3826f81f4e03ee047283e8c1dac0fa303a103e8c1ddc0fa300e703e8c115c0fa304f703e8c1ecc0fa303f903e8c0e2c0fa303f703e8c159c0fa3037103e8c15840fa3036f03e8c15640fa3055103e8c0aa40fa304d103e8c10a40fa3038f03e8c1f240fa3077b03e8c14f40fa3057d03e8c0e340fa3054303e8c153c0fa3055303e8c13f40fa3055d03e8c13fc0fa304b303e8c0dcc0fa3056f03e8c1e640fa3054b03e8c15fc0fa307cd03e8c1f3c0fa304f103e8c1a8c0fa307cb03e8c1d1c0fa3007b03e8c03fc0fa1) (ReplayFast.packedGroup 4 0x426071e010983bb804260f66010983e4804260ef60109829e804260852010982be804260a86010982a7804260716010983b58042607ee010982b38042606e2010982b08042606de0109803880426008e010982ad804260ab2010982a8804260086010982a6804260e16010982a98042609fa010982ae8042609fe01098259804260a96010982bf80426055201098268804260212016383548058e0df20163837b8058e0b42016382c08058e0a1a016380fd8058e0306016380b18063a021307770084c039c021304570084c13dc021307b30084c0e3c021307c90084c1dec021304290084c0e2c0213076b0084c0fdc021305670084c0dc4021305610084c0dbc021305590084c15440213054b0084c15fc0213053d0084c15f4021305430084c153c021305530084c13f40213055d0084c13fc021303a10084c0fe40213038d0084c12cc021303730084c15bc021305950084c01c4021303af0084c011c0213055b0084c1e5c021306c30084c0e94021300430084c15340213070b0084c0ec4021303a90084c0124021302970084c0aa4021304d10084c1e640213053f0084c0fec0213078d0084c1e74021301570084c03e4021301070084c04240f1707a903c5c1e2c0f5b059703d6c17b40f5b04f103d6c1e0c0f5b074103d6c14340f5b079f03d6c1adc0f5b071102ba417b6055205ed8343817b60d1605ed8286817b60aea05ed8053817b601ae))
def a0 : List (Nat × Nat) := [(56,0x3ac1c80bc04e02400ce05a02b014009a02f013008803a00c), (98,0x1dacc946210a004001fe0eb072035c19e0be01800bc04001d), (132,0x3ac1c80bc050027012006702d01580a004d017808803a00c), (295,0xed614008003fc1d60e406b833c17c03e01b80c004001d), (299,0x76b325188425c0eb072035c19e06e01800bc04c00e), (758,0x1dacdde17108083fc0e2050026812803a00c), (969,0xb001fc0c2050027813404001d), (970,0x1dacd8a0fe07901d80dc06102d01580a004f02680bc04001d), (971,0x3b59b14b5057f08003901ae0cf05b828814007603701680ac050027813405e01d), (1000,0x8003901c20d706a033c1920a0)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4270083c01c4020f06d70083c1ba4020f06c90083c198c020f06c10083c0a94020f03a10083c0e34020f038f0083c07dc020f02970083c0124020f00430083c0ea4020f03b10083c011c020f03af0083c0b64020f077b0083c14f4020f057d0083c150c020f054d0083c153c020f07a50083c154c020f055b0083c13f4020f04970083c1574020f04030083c13fc020f07ab0083c12cc020f04f10083c0dcc020f07a30083c15bc020f07990083c1e1c020f00ff0083c03e4020f0107016dc1e6c05b7079f03a040b66084e02d9820d80b660dae02d9836480b660d8202d9815280b66053a02d983b580b66071602d981c680b66071e02d9833580b660cda02d9800180b660ec202d9801780b6600be02d9804980b66099a02d983d480b66012202d982fe80b66056202d9816c80b6e0b2a02db82b780b6e06e602db82b480b6e0aca02db827f80b6e0f5602db82ae80b6e0ea602db827e80b6e0aa602db82a780b6e0a0602db837280b6e0a0e02db835280b6e00a2005a816cc053405b300f5016cc017c05b3002f016cc10a405b30427016cc106c05b306d7016cc1ba405b306c9016cc1b0405b302a5016cc18bc05b3076b016cc0e3405b307bd016cc1eec05b3056f016cc0dcc05b30565016cc1eac05b30577016cc1e0c05b30741016cc143c05b3037d016cc136c05b302af0015407de031e01f7822b807de09ee01f78073807de085201f781c5807de0ed601f78285807de06e201f782b0807de06de01f782ac807de0aa201f782a5807de0afe01f78154807de083601f78268807de084e01f78038807de0dae01f78364807de0d8201f78152807de074201f7814e807de071a01f781c7807de03ee02d983bd80b660a7a02d982be80b660a8602d982a780b660aa602d9827e80b660aba02d9827f80b660ad602d9825980b6607fe02d983d580b660f4602d983c480b6606e602d9827880b660ade02d9835180b660b2a02d983cc80b6600b202d9803d80b66018602d983c980b660a1a02d9826f80b66095a02d9823980b6603fa02d980ff80b660a2202d9839980b660b4202d9835581a0203ef045700fbc13dc03ef00e700fbc0e8403ef042700fbc18bc03ef038d00fbc106c03ef050100fbc15b403ef059300fbc1b5c03ef06c900fbc1b0403ef02a500fbc0e7c03ef076b00fbc0e2c03ef066b00fbc19b403ef000300fbc1d9403ef076100fbc0a6403ef002f00fbc017c03ef04cd00fbc139403ef074700fbc17e403ef06a500fbc1a8403ef049500fbc100c03ef07ab00fbc074c03ef075300fbc13c403ef063900fbc13fc03ef037d00fbc157403ef002b00fbc13f403ef02af00fbc02a403ef061702894063e0716018f83b58063e0a16018f81548063e0836018f82688063e0852018f82138063e00e2018f836b8063e0d82018f81d08063e071a018f81c78063e09ea018f83b98063e059e018f81668063e0ad6018f82598063e07ca018f81f38063e0106018f81d88063e075a018f81d58063e039a018f80e78063e07fe018f81b98063e0a12018f82678063e0ade018f82ae8063e050a018f82ca8063e09fa018f82fe8063e0eda018f81828063e08e6018f82058087200e303a10038c0ad400e3076b0038c0e2c00e3038f0038c1ddc00e304570038c039c00e304f70038c1ecc00e303f70038c0fe400e305670038c0dc400e3007100c7c106c031f042f00c7c10d4031f045900c7c114c031f07a100c7c12cc031f04fd00c7c14f4031f037300c7c1dec031f037500c7c0274031f066b00c7c19b4031f000300c7c1d84031f045100c7c017c031f00f500c7c1654031f018500c7c1394031f074700c7c058c031f06ed00c7c1a94031f07c100c7c15dc031f06d900c7c141c031f069100c7c187c031f057500c7c0afc031f00d70077406160aa6018582a78061607420185814b806160086018581d480616008e018583dc806160a8e018583c28069a02c7055300b1c153c02c7054300b1c0fec02c704e500b1c1d1c02c702a700b1c1a9c02c706a100b1c15dc02c7055700b1c187402c7021900b1c117c02c7018500cf401c60f66007181fd801c607f2007181fb801c60eee0071822b801c609ee007181d0801c6056a007183b5801c60716007181c6801c6071e00718154801c609a2007180388058e0556016381cc8058e0136016383168058e013a0163804c8058e0112016383bd8058e0a7a016380848058e0792016382148058e07be016381f08058e05ba0163816d8058e0c6a0163835e8058e0fa20163814a8058e0d9a0163834a8058e0eae016383508058e0e7a0163816c8058e038a016381488066a0213076b0084c0aa4021304d10084c0fec021303f90084c0fdc0213038b0084c0e340213057d0084c150c0213054f0084c154c021304fd0084c1574021304ff0084c12cc021303730084c14340213056f0084c12b4021301f70084c1a64021305970084c1af4021306230084c082c0449007183d9801c607f6007181fc801c60eee0071815a801c60ed6007181c5801c6071a007181c7801c60f920071803880426085a0109831a80426078a010981e48042605a2010981b98042609660109827f804260aba0109827e804260aa6010982a7804260a86010982a0804260a7e010982ce8042609f6010981bb813e200e3038f0038c1ddc00e307b30038c1f2400e3077b0038c14f400e3076b0038c0aa400e304d10038c0e2c00e303f70038c159c00e303710038c158400e3036f0038c156400e305510038c152c00e303f90038c115c00e304f70038c039c00e303a10038c0e3400e304290038c15f400e305430038c153c00e305530038c13f400e3055d0038c13fc00e304b30038c0dcc00e3056f0038c165400e307990038c01c4021300430084c0ea4021300470084c0ebc0213054d0084c156c0213010900b1c0a5402c706c500b1c1b6402c706cd00b1c1e9402c707cf00b1c165c02c704f100b1c1e5402c706d500b1c1a8c02c7050d00b1c1e0402c7069500b1c055c02c7058100b1c02c4028d) (ReplayFast.packedGroup 4 0x49c0e2c0127076b0049c0fdc012705670049c0dc4012705610049c0dbc012702a90049c106c012704d10049c1b04012706d70049c1dc4012704570049c13dc012707d10049c039c012704290049c109c012706e90049c1b24012702a50049c0e840127062f0049c0e340127038f0049c19ac0127066d0049c000c012707610049c1edc0127002f0049c024c031f00bd00c7c0124031f03a900c7c0ec4031f004700c7c1334031f07a900c7c0244031f05fd00c7c0ac4031f07bf00c7c15bc031f037300c7c143c031f04b300c7c029c031f079300c7c13fc031f002b00c7c1574031f002300c7c13f4031f07b500c7c141c031f055300c7c1d4c031f06e500c7c153c0a05010783b58041e05520107820d8041e09a2010782148041e084e010780388041e0dae010783748041e0d82010781d08041e0716010781c68041e071e010780c78041e08ae0107827b8041e020e01f78155807de013601f7804e807de013201f783bd807de0a7a01f782be807de0a8601f782a7807de0aa601f7827e807de0aba01f7827f807de0ad601f78259807de07fe01f781b9807de0a1a01f782b7807de095a01f78239807de0b2e01f781f7807de094604e28083c063c020f04570083c13dc020f00e70083c10a4020f038b0083c1dac020f050b0083c0dc4020f05610083c0dbc020f05590083c1544020f054b0083c15fc020f053f0083c0aa4020f041b0083c1344020f))
def a1 : List (Nat × Nat) := [(56,0x2f013809003381680ac04d017808803a00c), (73,0x1d60d705e82700ce05a02b014009a02f011007402200c), (131,0x75835813809003381680ac04d017808803a00c), (132,0x169c1c80d7068033c14409c03901c00c005c02d015809a022), (177,0x76b32404b81ca0d706782800dc030017809804400e), (194,0x3a099202e00f207402900dc067028013405e027)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d8167800b6059a002d82b5800b60966002d81f4800b607ca002d81f5800b607ce002d8041800b6039a002d80e7800b607fe002d81b9800b60a12002d8267800b60ade002d82ae800b6050a002d827e800b60bfa002d8049800b6005a01038081805a60d8a0169836c805a60d2601698286805a6013e01698183805a608e20169821c811ea020701070081c1b0c020706ff0081c165c0207009f0081c0c14020706990081c102c0439009383748024e0dae01068016c0e1c005b03830016c0e14005b03810016c0a24005b00930016c0a54005b06d90016c1b34005b06930016c1b6c005b050d0016c0bc4005b00a70016c1a84005b002d0081c00fc020700770081c00e4020702870081c05f4020701670081c0f3c020703d10081c0bf4020704c703b44024e0206009380838024e0d96009383618024a020f02890083c05dc020f03cd00bc4040e05120103814f8040e0cfe010380bb8040e02ce02fc8049c106c0127038d0049c0dcc0127056f0049c13d4012702cd0049c0eac012703a70049c0a24012703a10049c0a74012700930081c0a1c020701690081c0f34020702f10081c05dc020706a10081c1bfc0207049d0081c03fc0f4d009381c38024e070a0093820d8024e071a009381b98024e0ade009381448024e02f2009380bf8024e0e060093837f8024e079e009381e88024e05fa009383d38024e098e0093808181da200e303a10038c0ad400e3076b0038c0e2c00e3038f0038c01c4012702a50049c1b04012706630049c1b24012706e90049c1b5c012700930083c041c030b03f700c2c0fe4030b077100c2c159c030b045700c2c039c030b037100c2c13dc030b018f00c2c10bc030b043500c2c1164030b045300c2c1e84030b061f00c2c12cc030b04fd00c2c14f4030b04b500c2c1a7c030b037300c2c1dec030b037500c2c19ac030b000300c2c1d84030b045100c2c017c030b00f500c2c1654030b018500b14063e0ed6018f83b88063e08ae018f827b8063e07f6018f81fc8063e056a018f83178063e0716018f81c68063e071e018f81548063e09a2018f82168063e0c6a018f83e88063e078a018f81e48063e06e6018f82878063e0966018f837b8063e0132018f827f8063e0aba018f827e8063e0aa6018f82a78063e0a86018f82a08063e0a7e018f80c7807de05a201f782ce807de09f601f781bb813e2031f076b00c7c1dc4031f00e700c7c19b4031f000300c7c1d84031f005f00c7c03d40f890107815a8041e0ed6010781c58041e071e010782858041e06e2010780838063e08ae018f80738063e09ee018f80c7807de083a01f78217807de086a01f7822c807de08a601f783d0807de0c3e01f782b5807de096601f7827e807de0a7a01f7825a807de0d3e01f781ff807de06e601f782a9807de0ef601f781ba807de0a9e01f78335807de000601f783b0807de08a201f782a1807de00be01f7807a807de030a01f78272807de0d4a01f78350807de0a0e01f7830e807de08be04e680c7c0ad4031f01a900c7c0274031d01a983b5806a6071601a981c7806a60ef601a9829e806a6032e01a981fe806a6085601a982b5806a60afa01a9827f806a60a8601a982ae806a60a9e01a9827e8154a032f042d00cbc0f2c0f21018f815a8063e0c5e018f81c68063e0a02018f82288063e01ce018f83b58063e0716018f83358063e0cda018f80018063e0ec2018f802f8063e01ea018f80c78065e07fa019782b58065e0aca0197827f8065e06e6019782ae8065e09fa077c80c7c1dac031f02a900c7c1344031f03a100c7c0ad4031f038b00c7c0e34031f042d00c7c18d4031f059500c7c0f74031f03df00c7c0f6c031f03e100c7c1de4031f037300c7c15a4031f04ff00c7c1574031f04fd00c7c154c031f054f00c7c063c032f004300cbc0614032f054700cbc0fcc0351018f82a98063e0a9e018f82a18063e09ca018f83a38063e0d4a018f83508063e0aee018f82838063e0c3a018f81378063e032e044a8083c0e2c020f076b0083c142c020f03710083c0ad4020f03890083c0e34020f038f0083c13d4020f07730083c0b3c020f02cd0083c15ac020f04b30083c020c020f03b10083c0eb4020f03fd0083c0ffc020f03730083c18d4020f03e30083c107c020f04530083c1e84020f055f0083c13f4020f053d0083c1424020f077b0083c0744020f066b0083c133c020f04fb0083c166c020f03830083c0e1c020f04cd0083c1dbc020f02ab0083c028c0c31009381d08024e0ed6009381c78024e0836009382148024e020e009383b88024e08ae0093827b8024e0126018f81558063e0732018f804d8063e013a018f804c8063e0212018f829e81dea012704290049c0e2c0127076b0049c041c012703f70049c159c012703710049c15840127036f0049c1564012705510049c152c0127057f0049c1dc4012704570049c13dc012700e70049c0aa40127041b0049c1344012704270049c01c4012706d70049c1b04012703a10049c0e340127038f0049c024c031f077b00c7c14f4031f057d00c7c150c031f054f00c7c154c031f04fd00c7c1574031f04ff00c7c12cc031f037300c7c1f34031f056f00c7c1654031f079900c7c063c03ef01f7016cc011c05b303af016cc1e5c0ab501f783b5807de074201f783b8807de08ae01f7827b807de071601f781fb807de0ace01f781b8807de0ac201f781b7807de0ab201f782a8807de084e01f7820d807de055201f78268807de085201f781c7807de0ef601f7829e807de0afa01f781c6807de0a8601f782a7807de0aa601f7827e807de0aba01f7827f807de096601f781b9807de0ade01f783cc807de0b2a01f78073807de0f96025680c7c1dac031f02a900c7c106c031f04d100c7c1b04031f06d700c7c1f44031f038b00c7c154c031f04fd00c7c1574031f04ff00c7c12cc031f050d00c7c0fdc031f056700c7c0dc4031f056100c7c0dbc031f077100c7c109c031f06c900c7c0e34031f007b00c7c030c031f00c500c7c1e4c09e1) (ReplayFast.packedGroup 3 0x45700c2c13dc030b04dd00c2c039c030b02a900c2c1344030b042900c2c0a24030b029d00c2c100c030b065500c2c1eac030b017900c2c05ec030b057700c2c056c030b015f00c2c0584030b06a300c2c133c030b059f00c2c151c030b016700c2c0f3c030b03d100c2c1aa4030b067900c2c010c030b050300c2c131c030b071500c2c141c030b004d00c2c0174030b075500c2c01ec030b078f02cb405a60512016981f5805a603be01788081c0024020706a10081c0a74020700870081c007c020704890081c0a64020700510081c07140a0d002d81c5800b60ed6002d8285800b60552002d820d800b609a2002d8214800b6084e002d8038800b60742002d81c6800b6071e002d827a800b60ee6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d100e7c10a4039f029d00e7c0e3c039f010300e7c14ec039f008100e7c0124039f005900e7c01ec039f009700e7c03fc039f078f00e7c165c039f018f00e7c1eec039f00f100e7c0ac4039f039700484063e0196018f80668063e0a22018f83848151a030b066900c2c0a8c030b055300c2c153c030b03a100c2c109c030b059500c2c106c030b) (ReplayFast.packedGroup 1 0x39f000900e7c1a84039f06f900e7c0a8c039f055300e7c153c039f03a100e7c109c039f059500e7c115c039f04f700e7c039c039f02a900e7c106c039f))))
def a2 : List (Nat × Nat) := [(22,0x75835813806702d015809c04d017808803a00c), (56,0x13809003381680ac04d017808803a00c), (73,0xd005e8244116088), (129,0x192017c0bc059026811406e027813406002f00f807401800b), (131,0x1a00b00500244116088), (180,0x68033c1920c7058028012204f), (194,0x3a09920b4c10007583581a80be05e02c0140092048819c0a004f02680bc03a00c), (199,0xed65f805c81c40d2067), (203,0xf207503981c80d6048015809a010), (212,0x1d40e6072035812005a02b0134044010), (231,0x1d04c9057e08003ac1a80be05e02e41640b004d022810c067028013c09a030017807c03a00c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2db814480b6e078202db816d80b760a2a02dd80bf80b7607d602dd80af80b7607e202dd82ec80b7609ae02dd82cf80b760b9e02dd82d580b760d5202dd829380b760b6e02dd829180b760a3a02dd828f80b760a4202dd829280b760b9a02dd82ea80b760bb602dd816e80bc605a202f182dc80bc608de05ac816ec104c05bb0411016ec1cd405bb05bd016ec029c0a1902db81ff80b6e084e02db81e780b6e07a202db826380b6e05a202db817780b6e09da02db838a80b6e009a07548168c12940341003d822b800f609ee003d8214800f60ad6003d81ff800f60caa003d820d800f6071a003d81b9800f60ade003d83b5800f609ba003d8154800f609a2003d8213800f60512003d81d0800f602f2003d81f9800f60466003d82cb800f60d3e003d820d800f6071a003d81b9800f60ade003d81d0800f6084e003d83b5800f608ae003d827b800f60552003d8268800f60512003d826e800f60852003d82b5800f607fe003d832a800f602f2003d81f9800f60466003d82cb800f602f6003d80ad800f6099e003d81e7800f602ce003d8142800f602c2003d80af800f60506003d8073800f60716003d8285800f606e2003d82b0800f606de003d82ac800f60aa2003d814e800f6071e003d8168800f6054e003d8025800f60a9e003d816d800f6007a02dd82cf80b760afa02dd82a680b760a8a02dd802180b76019a02dd806c80b7600b202dd807f803c2007b03a1001ec109c007b0457001ec13dc007b03ff001ec10a4007b04cf001ec0a14007b02db001ec0a9c007b041b001ec0e34007b0373001ec15bc007b0597001ec039c007b038b001ec1dac007b050b001ec0dc4007b0561001ec0dbc007b0559001ec1544007b029d001ec0e3c007b003d016ec17f405bb0081016ec012405bb0059016ec03fc05bb05df016ec1e9c05bb0013016ec003c05bb00cd016ec156c05bb054d016ec1b3c0c39003d8354800f6054e003d81c0800f6070a003d81c1800f605ba003d8149800f60072003d801e80bc6007e02f1800e80bc60e1e04cc816ec0e0c05bb0187016ec0bb405bb02ef016ec1c5405b102db83b580b6e071602db81c780b6e001202db800380b6e0bfa02db81c180b6e030e02db817680b6e05de02db838a80b6e05d202d9833e800c2030f04a500c3c1b3c030f018700d140b460ed602d1822b80b4609ee02d1815480b46083602d1826880b46051202d1826e80b46085202d181ff80b460caa02d180bc80b4607e602d1811980b4602f602d180ad80b46099e02d181e880b46079e02d180b380b46050a02d180af80b46050602d181c680b4606e602d182b780b460ab202d182a880b46084e02d181d080b46071e02d1833480b460f5602d1826380b46054602d1827880b460d4602d1802580b460a9e02d182aa80b460e2602d180a280b46030a02d182cf80b460afa02d182a280b460f5e04ca8119c10a4046704270119c106c046704a30271406160d46018581d080616084e018582ca8061608ae0185827b8061601ce018583b58061605520185820d8061609a20185821480616053a018581c580616071e01858354806160062018582fe8061600920185802c8061600f6018583c7806160d020185836a8165a028b076b00a2c0e2c028b038f00a2c0024028b000700a2c17f4028b003100a2c0ba4028b04a500d04012e0a86004b82be8012a022303a10088c109c0223041b0088c0e34022303730088c15bc022305950088c115c022304f70088c039c022304290088c154c0223054f0088c150c0223057d0088c0444028b029f00a2c1b2c028b072d00a2c1c0c028b06ff00a2c1c14028b040300a2c1954028b050300a2c165c028b054700a2c1eac028b071500a2c0364028b004300a2c0334028b057700a2c03c4028b06a300a2c1d54028b00ff00a2c0134028b04e500a2c141c028b000900a2c139c0c390111829e804460aa6011182a780446074201118213804460836011181c68044606e6011182b7804460b2a0111822b8044609ee0111826e8044601ce011181548044609a2011182148044605120111814e80446071e011180ef80446030a01118153804460096011181e180446078e011180338044602220145829d805160102014580248051600b2014580618051601fe014580a2808ce02ee023380bc808ce09aa02338241808ce03c6023380b7808ce0926023380e7808ce0b2e0233810e808ce0df202338288808ce03ee02338286808ce03fa0472810ec1b44043b00cb0076407de014e01f7805681912039f041b00e7c0afc039f02330313405160786014581418051602be014582ef805160b3e0145800980516001e014582ab805160d9e04928088c0f54022303c70088c0f5c022304570088c13dc022300e70088c021c022301450088c124c0223016f0088c1b3c0223069b0088c1a14022307190088c155c022305070088c12440223050d0088c0444039f005100e7c008c039f05e303c14051607b2014581e38051607ae014581538051601ce0145814e80516003e0145824480516053201458028805160a0e01458344805160d3a014580de805160922014582ab80516058a0145805880516008e0145808880516028a01cf80a98016200cf03c70033c0f0c00cf00050033c001c0a75004b81d08012e08ae004b827b8012e03be004b829e8012e0b2a004b826e8012e01ce004b81448012e0caa004b80bc8012e02f6004b81418012e02b6004b80af8012e02c2004b82678012e0b3e004b82a38012e02ce004b83548012e0086004b833e8012e0a06004b838a8012e0062004b82cd8012e0952004b83038012e00f6004b80338012e0f1e004b80258073e019a05968018c1aa4006303810018c0e0c006304cd0018c00c40039018581d080616083601858213806160852018581548061609a20185822b8061609ee018582a9806160a9e018580ef806160a7a0185833480616030a01cf81eb8073e078601cf81e38073e07b201cf80e78125203bf069f00efc19e403bf059700efc1e940a8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x580888001609fa000582ae8001609fe000582b58001607fe0005832a80016007a000583818001605ba000581c680016084e00058365800160f56000582788001606e6000582b78001607420005837f800160b2e0005814f800160a16000581b8800160ac2000581b7800160ab2000582a8800160a96000581c78001608da00058315800160012000580028023e000e008f804780b6e0bfa02db816d80bc60b0202f1825280bc6032a01a0816ec0a2405bb04cf016ec135405bb015b00bf40b6e070602db81c280b6e070202db820d80b6e09ba02db836a80b6e0a7202db829b80b6e0a6602db829680b6e0bba02db835180b6e085202db81ff80b6e0caa02db80e980b6e055202db826880b6e084e) (ReplayFast.packedGroup 2 0x47c1a8c011f04570047c13dc011f07ab0047c0ffc011f05590047c1544011f04270047c106c011f02d10047c1874011f04ed0047c1514011f07af026540016055200058038800160852000583b58001608360005826880016005a0005822b8001609ee0005826e800160716))))
def a3 : List (Nat × Nat) := [(2,0x6ef08003ac1ac0bc05002700ce05a02b014009a02f011007401e00c), (24,0x4c00f007001d00c804c018008), (30,0x1bbcd8a10007583581780b005002440ce05a02b014009e04d017808803a00c), (37,0x3a097e02000f207203501920b00510280124091033813c07c02f0110074018004), (51,0xafc09302780bc01e004), (71,0x37799282000f0075836c1a80be05e02e81580a004d02380fe067028013c09a030017808803c00e), (136,0xdde64808003ac1ac0d405e0280138091033814009e04d017808803a00c), (162,0x1e40cf05f028013409804902380e405a02b013c09a03c01c00bc04401d0078030014008), (194,0xe8210007582c013007f03381680ac04f02680f0070030017808803a0190070030014008), (195,0x1e40d606a033c17e0a004f8268130092047021803c016), (231,0x8003c41dc0eb06a033c1600ad), (239,0x7412fc04001e40e406a033c1920b005101c806202f), (251,0x16003881840a004f026808003e01d), (270,0xb803c00f2071037019c0a0030), (281,0x4001e20eb074035019e0b0), (360,0x1e40d406782f814009f04d024811c01e), (364,0x4c00f005201d00c804c018008), (366,0x6803301920ac0510280138092048823811400c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1118213804460742011181c580446071a011182a1804460a9e011182a98044609fa011182ae8044609fe011182598044609e2011181b9804460a1a011183d8804460d46011183c9804460d8e011182b7804460156011180aa804460f32011180a380446075e0746800ac10a4002b0427000ac0e3c002b04a9000ac0024002b0493000ac18a4002b0403000ac0bcc002b07ab000ac029c002b02f7000ac1934002b00bf03c940016083600058038800160ed6000580168001608ae0005827b8001609ba000581548001609a20005821480016084e000581d0800160716000581c680016000a0015835f800560d8600158333800560222001581438005602d6001580b68005602de0015832a800560926001581eb8005607fe001581ec800560ad6001582b28005609fe001581b9800560aba001582b78005609fa001582a9800560a9e001582a1800560afa0015829e80056002a017780bb806560d3e0195833c806560b2e019583e18151a02ef03a100bbc165402ef06a100bbc1be402ef06bf00bbc0b2c02ef00e700bbc0a7402ef038f00bbc040c02ef053b00bbc012402ef005900bbc030c02ef00ff00bbc054c02ef07c100bbc0b2402ef079300bbc02c402ef050d00bbc051c02ef06bb00bbc043c0a21001582a9800560a9e001583508005607b2001581eb8005601ce0015814480056053a001581c78005605520015826a800560a06001580bb800560cfe001581418005602c200158081800560936001582a3800560a76001582ab8005600860015804080056002a019582ef80162022306670088c1b0c022306bf0088c106c0223076b0088c115c022304f70088c1374022300e70088c0aa4022304d10088c10a4022302890088c0ad40223029d0088c0e2c0223038f0088c05e4022302830088c056c0223015f0088c05840223048b0088c0444032b03d700cac0ffc032b03c700cac0f64032b049500cac125c032b056b00cac1a84032b000900cac13fc032b055d00cac13f4032b055300cac155c032b054f00cac011c032b054300cac151c032b057d00cac19e4032b053d00cac167c032b010300cac0164032b001100cac14ec032b008102ef404460ed601118154804460836011182688044605120111822b8044609ee0111826e804460d86011180bc8044602c2011180af8044602b6011181418044602f60111835f804460716011182858044606e2011182b08044606de011182ac804460aa20111821480446084e011181d080446071a0111820180446099e0111800980446050a011180b380446079e011181e88044609fa01118263804460aba0111827f804460966011181b9804460ade0111801c8044602220195837c806560d42019580ca806960cfe01a5833c81522032b041b00cac0e34032b04b300cac0dcc032b056f00cac039c032b042700cac0e84032b029d00cac0e2c032b038f00cac1e34032b04e500cac016c032b004900cac010c032b05fd00cac1524032b004d017c404460d7e011182ac804460aa2011181548044608360111826880446084e011181d080446007a01118168804460f32011182a6804460a8a011182768044600860111838a804460cb201118026804460c76011180348015200730285001cc1dac0073038b001cc0e3c00730009001cc001c0073003d001cc0b44007305fd001cc153400730545001cc0ba400730715016c40016083600058038800160ed6000580168001608ae0005827b8001609ba0005807380016055200058268800160852000582138001607420005814e800160716000581c780016000a003982b4800e60aca0039827f800e607fe003982ae800e60caa0039827e800e60aa6003982a7800e60a8600398009800e6053e00398365800e60e0600398382800e60f560039816e800e60a06003982a3800e6050a0039838a800e600860039801e800e60df200398350800e600120039802c800e600ca00398031800e600d200398266800e60bfa0039801c80446011e0111828380446035e04c68047c1be4011f07150047c0134011f07290047c0e6c00a900398149800e609ba00398144800e6052200398209800e60822003981e7800e6006a0039801c8023e09b6008f80bf8023e015a008f80588023e001e008f80af80c62007b03ff001ec1874007b04a5001ec06540341001382148004e0aa6001382a78004e0a86001382be8004e0a7a0013822b8004e09ee001381ff8004e0caa0013820d8004e0ed60013826e8004e01ce001381548004e09a2001381448004e07420013814e8004e0716001381c78004e02f2001380bd8004e0506001380ad8004e02be001380b08004e099e001382cf8004e0a8e001381428004e02ce001381e78004e07a20013833c8004e0086001382818004e0e2a0013816c8004e0b36001382fe8004e0952001380408004e007a001381538004e0956001382ef8004e001e001380098023e0c3a008f83678155a007b0553001ec153c007b0543001ec131c007b0507001ec18ec007b05df001ec0a3c007b000f001ec06940c390005820d8001600e2000583b580016005a0005822b8001609ee0005826e800160716000582858001606e2000582b08001606de000581548001609a20005821480016084e000581d080016071a000581b9800160ade000580888001609fa000582ae8001609fe000582b58001607fe0005832a80016007a0005814f800160d9600058381800160dfe000583d5800160b2e000582788001605ba000580028023e050a008f804b8023e05e2008f804780bf6035e04c68178c1a8c05e305590178c154405e3041b0178c065405e301990178c187405e304ed0178c151405e307af02654025e0daa009783518025e01ce0097814e8025e01620097816d8025e0102009780248025e00b20097804b80bc601fe02f1804880bc6072e00ee816dc1be405b70293016dc039c05b703a1016dc0a7405b7038b016dc0e3c05b705fd016dc0e1405b70035016dc00fc05b70065016dc025405b707a9016dc12740121) (ReplayFast.packedGroup 3 0x1958007806560bbe005880bbc1a8402ef00e700bbc109c02ef041b00bbc0e8402ef029d00bbc0e3402ef037300bbc143402ef056f00bbc02b402ef059500bbc0b6c02ef057700bbc012402ef079300bbc030c00b1016d81e0805b6050a016d8350805b60836016d8038805b60ed6016d822b805b609ee016d826e805b60552016d8268805b6084e016d8144805b60c5e016d81c6805b60522016d81e7805b602fa016d8141805b607e6016d8119805b602d6016d82b7805b60a1e016d8053805b6015a016d8395805b605b6016d8234805b60102016d8024805b6001e05e080b5c0e8402d7059500b5c165c02d7009702bb4044608ae0111827b8044601ce011183b58044605520111820d8044609a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1820d8000609a20001821480006084e000181d080006053a000182ca8000602d6000182bb800060f4a00018058800060a8e0001816d80006008600018000806560102) (ReplayFast.packedGroup 0 0x181e080006050a000183508000608ae0001827b8000601ce000183b5800060552))))
def a4 : List (Nat × Nat) := [(0,0x7412fc04001fc0eb058022c0ce05a02b014009e04d01800bc04401f00e806401c00c), (2,0x1d60d605e028013806702d01580a004d017808803a00c), (9,0x32403ac1b60bc058028012206702d015809e04d017808803a00c), (10,0xba410007583801ac0d406782f813c050027813405e022010007401e00c), (28,0x2fd03c81b60cf05f02b01500a004d026012408e04581c80b4056027813405e02200e803c018008), (30,0x17401e40db06a033c17c0a0047022c04401e), (71,0x96047015809c02680ec06002f016807c03a00c), (75,0xf003f81c40ce05a02b014009e04d01800bc04401f00e803801800a), (136,0x17e8ba210007f03ac1c00db05e02c00ce05a02b014009e04d017808003a00e), (181,0xe820fe07903c00ce05a02b014009e04d01800bc04401f00e803801800a), (182,0x10007f03ac1c00b004f027013608e045819c0b4056028013c09a030017808804001f00e806401c00c), (187,0x1bbc1fc0eb070019c0b4056028013c09a030017808804001f00e803801800a), (365,0x6702f01680ac050027813407c030017808803e01d0070030014006)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3981ff800e60f560039832a800e602f2003980bd800e60506003980ad800e602be003980b0800e607e600398267800e6046600398142800e602ce0039801c801860cfe0061833c81522007306a1001cc039c00730429001cc109c0073041b001cc0e840073029d001cc1dac0073038b001cc0e340073038f001cc05ac0073056f001cc0dcc00730569001cc13fc0073055d001cc13f400730553001cc153c00730543001cc151c0073057d001cc010c0073059f001cc0164007302d9001cc17f400730081001cc003c0bbd0011803880046005a0011800080046002a001183508004607420011822b8004609ee00118002800460dae00118374800460d9200118360800460836001183b58004609ba00118073800460552001182688004608520011821380046053a001181c580046071a001182b5800460aca001182018004609fe001181b9800460786001181e3800460aba001182b78004609fa001182a9800460a9e001182a18004603be001182be80046002200398241800e603c60039801c80186010e0061800f8018609d200618244801860a0600618028801860dca0506801cc10a400730553001cc153c00730543001cc15f40073053d001cc1dac007303a1001cc106c00730427001cc0aa4007304d1001cc115c007304f7001cc0e3400730373001cc15bc007301df001cc1654007306a1001cc1be400730071001cc1374007300e7001cc0a740073038f001cc14ec00730049001cc016400730063001cc007400730177001cc05ac00730473001cc0fbc09c5001d837c800760592001d823f8007604f6001d82ba8007604da001d8054800760e5205068008c154c0023054f0008c0f1c002306a10008c1be4002306d70008c1ba4002306c90008c198c002302890008c0a74002301790008c05ec002302830008c057c002301610008c13540023059f0008c126c002305470008c1b9c0023067d0008c155c002300430008c141400230011000ec0164003b000b000ec01840039001581d08005608ae0015827b80056000a0015836b800560dd200158364800560d8200158152800560836001583b58005609ba001581c5800560a16001581b8800560ac2001581b7800560ab2001582a8800560a96001581548005609a20015821480056084e0015814480056071a0015824a8005608060015832a800560f56001580bc8005602f6001581418005602b6001580af8005602c20015826780056050a0015801e80056079e001582a1800560a9a00158168800560a9e0015833c800560b02001582a9800560b3e0015827e800560cfa001582ae8005609fe001582598005609e2001581b980056030a056e8002c1b5c000b06e90002c1b24000b041b0002c1dac000b04dd0002c0e2c000b050b0002c0dc4000b05610002c0dbc000b05590002c1544000b02a90002c1344000b04290002c109c000b02890002c0a1c000b00090002c05e4000b017b0002c1254000b02830002c056c000b015f0002c0584000b04030002c133c000b01670002c0f3c0071000180168000608ae0001827b800060716000183b5800060a16000181b8800060ac2000181b7800060ab2000182a8800060a96000182148000600e20001800280006052a00018362800060d9a00018349800060db60001800a8000602220001832a800020223076b0088c0e2c022303d70088c0ffc022303d90088c124c0223056b0088c1594022306a10088c13fc0223050d0088c1574022300a70088c02b4022304fd0088c1cf4022305070088c07140223044100e0400060ed6000181c5800060a16000181b8800060ac2000181b7800060ab2000182a8800060a96000180168000608ae0001827b80006000a0001814a800060d8a000183668000600e200018349800060db60001800a800060db20001820d8000609ba00018073800060c5e000181c6800060a02000182b68000605520001826880006085200018213800060512000181d0800060806000183d58000602220001830e800060d4200018000806be099e01af8140806be02b601af80be806be09aa01af814d806be034a01af80d780bc60e0202f1834f80bc60cf202f180b680bc60b2e02f182cc80bc60ade02f182bb80bc60eea02f1828780bc608d202f180aa80bc6017e02f1806480bc6028e02f183d480bc6075a009080d7c0654035f008700d7c007c012901a5821380696083601a5805680696016201a58287806960aee01a582ca815ba012b06a1004ac039c012b029d004ac00d4012b0065004ac0254034b049d0048406560d42019581d0806560716019581c7806560bfa0195816d80656015a0195805880c32000300710000c0014000306db0000c0e2c0003076b0000c142c000303710000c15840003036f0000c1564000305510000c00b4000302950000c1b14000306d90000c1a4c0003054b0000c115c000304f70000c1b34000300150000c1eac000301110000c1874000306a10000c1b74000304290000c15f40003059f0000c18bc0003038d0000c106c000305010000c15b4000302a90000c1344000304270000c0e840003038f0000c0a140003000100cac19fc032b069f00cac19e4032b016d00cac165c032b059900cac15bc032b057700cac143c032b00b100cac1e4c032b00a700cac0304032b00bf00cac00cc032b064d00cac003c0bf9016d836c805b60d8a016d8214805b6084e016d820d805b60946016d83d2805b6039e05488000c0a14000300710000c0014000306db0000c0e2c0003076b0000c142c000303710000c15840003036f0000c1564000305510000c00b4000302950000c1b14000306d90000c1a4c0003054b0000c115c000304f70000c1b34000300150000c1eac000301110000c1874000306a10000c1b74000304290000c15f40003059f0000c106c0003062f0000c0e340003016d0000c05dc000305690000c13fc0003055d0000c13f4000305530000c153c0003000100cac15bc032b050f00cac029c032b00ad00cac1cf4032b050700cac06bc098d) (ReplayFast.packedGroup 3 0x118381800460dfe0011816e800460b2e0011801e800460ade001182a18004606e6001182a7800460ad2001182a98004609fe001182ae813f2000b041b0002c1dac000b04570002c13dc000b04dd0002c0aa4000b04d10002c109c000b02890002c0e84000b038b0002c0e34000b00130002c05e4000b04fd0002c0fcc000b055d0002c08cc000b04ff0002c165c000b04b30002c15bc06e50001820d8000600e2000183b580006005a0001822b8000609ee0001826e800060716000182858000606e2000182b08000606de000182ac800060aa2000181548000609a200018214800060512000181d080006000200058152800160d8200058364800160dd20005836b80016000a0011800a800460022))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x38b0008c004400730693001cc1b6c0073050d001cc187400730569001cc150c007304ff001cc153c0073055d001cc13f40aa5001180168004600020011804d80046083600118038800460ed60011822b8004609ee0011826e8004605520011826880046085200118213800460742001181c580046071a0011824a8004608060011832a80046000a) (ReplayFast.packedGroup 0 0x8c00b4002300010008c0264002300710008c1dac0023))))
def a5 : List (Nat × Nat) := [(0,0x75835813806702d01580a004d017808803a00c), (2,0x2000eb06d82f01600a004882380e006702d015809e04d017808803a00c), (8,0x4001d60d605f02f013806702d015809a02f011007803a00c), (10,0x1d60d605e82440ce05a02b013c09a02f011007803a00c), (14,0x1dacc9011c08003fc1dc0eb06f033c17c09c026807c03a00c), (74,0x4f019c0bc050027812806002f010007c03400e), (136,0x7583801ac0be05e027812605a02b013c09a02f010007401c00c), (182,0x5fa07883ac1a80cf0648284058028), (202,0xfe070019c0b4056028013c09a030017808803e01d0070030014006), (210,0x6ed07f03ac1c0072032017c09e01f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a90025c13440097015f0025c0584009703f30025c08cc0097015b0025c133c009702850025c05ec009701670025c00e4009701d70025c039c009704270025c0e2c0097038d0025c0e3c009703730025c14340097056f0025c1bdc009700a70025c012c018b05970062c153c018b069f0062c154c018b04fd0062c1574018b04ff0062c0184018b002d0062c1914018b05fd0062c030c018b00490272401860562006180558018603d200618243813c200730429001cc1dac0073038b001cc0e3c0073046d001cc022400730007001cc17f40073002d001cc12cc007304ff001cc1574007304fd001cc154c0073054f001cc150c00730547001cc140c0073057d001cc1c54007302d902cf400b6084e002d820d800b6071a002d81b9800b60a1a002d82b7800b60dee002d8053800b60b2e002d8326800b6017e06448009c0a240027041b0009c1dac002707710009c115c002704f70009c1374002703fb0009c10a4002706550009c05ec002702a90009c1344002701790009c056c002704cf0009c0f3c002701670009c0a14002703f30009c08cc002701610009c057c002702830009c1f44002704270009c0e2c002706690009c0a8c002700050009c00540027054f0009c154c002704fd0009c1574002704ff0009c12cc0027050d0009c0264002500158004800560d420015837c800560512001583b58005608ae0015827b8005609ba0015832a8005602f6001581548005609a2001580bc8005602b6001582678005602ce001581428005602c2001580af800560506001580738005607420015814e800560c5e001581c580056071a001581c7800560a8600158025800560a8e00158281800560afa001582b7800560cf200158021800560e2a001582cf800560a1e0015802c8005605b2001580568005600ca001582fe80056001e06128009c1dac002707710009c0024002706a10009c1be4002703fb0009c10a4002702a90009c106c002704d10009c0a24002704570009c13dc002704dd0009c1954002701790009c056c002704cf0009c0a14002703f30009c08cc002707d10009c0e2c002703f70009c159c002703710009c15840027036f0009c109c002703a10009c0e340027038f0009c0dcc0027050d0009c15bc002700a70009c02b4002705950009c012c002705970009c19140027054f0009c1a7c002700c70009c031402ed000581c5800160ed6000581fb800160ace000581b8800160ac2000581b7800160ab2000582a8800160a96000583b88001608ae0005827b8001601ce000581fd80016085200058213800160836000581d080016071a00058168800160c3a000582c0800160a86000582a2800160a9a000582cf800160a9e0005838a800160cfe00058021800160d520005816c800160aa6000580a2800160bee0005827e800160aba0005827f800160966000581b9800160a1a000582b780016014e000582ca800160b2e0005812b8001601b206488000c1dac000302a90000c106c000304d10000c10a4000304270000c01c4000302890000c0e840003062f0000c0e340003002d0000c115c000304f70000c1374000300010002c0e64000b009b0002c18b4000b00990002c0224000b00050009c1b04002706e90009c1b5c002700150009c0a4c002706f90009c1a840027073d0009c004c007303ff001cc195400730179001cc0fc4007303f3001cc08cc00730597001cc15bc0073050f001cc12b408e50013836b8004e0dd2001383608004e0836001383b58004e09ba001381548004e09a2001382138004e0512001381c58004e0ad6001382b28004e08060013827f8004e0a1a001381e38004e0aba001382478004e09aa0013827e8004e0dca05068002c00b4000b00010002c0264000b009b0002c01c4000b03a10002c1dac000b038b0002c0e34000b00050009c1b0c002706c50009c0044002705690009c1594002704ff0009c004c0073055d027e40046084e0011820d8004606e600118286800460ade0011835e8165a000b002d0002c0004000b00990002c026c000b041b0002c01c4000b076b0002c115c000b04f70002c1374000b02a90002c1344000b04290002c109c000b02890002c0e84000b038d0002c0044000b06cb0002c1b34000b0005001cc0ffc007303c7001cc159400730373001cc14340073056f001cc123c00730597001cc1354007304a300e74001608ae0005827b80016085200058213800160ed600058201800160caa00048008c00b4002304570008c13dc002300010008c0224002300990008c18b40023009b0008c0e640023041b0008c01c40023076b0008c1374002302a90008c1344002304290008c109c002303a10008c18bc0023038b0008c0e3400230011001cc0a4c007306f9001cc1a840073073d001cc00e400c306d90030c1a4c00c3050d0030c044400c3050f0030c15a400c305650030c195400c3056f0030c13fc00c301d30030c165c00c3055d0030c128c00c304e30030c091400c304fd0030c0fa400c3043d0030c141c00c301e90030c104c098d00398008800e60df200398149800e6005a0039822b800e609ee00398000800e601120039804d800e6083600398038800e60ed60039826e800e6055200398268800e6085200398213800e60512003981d0800e6071a0039801c8018607fe006181e3801860e5a00618088801860aca006182478018606e60061826a801860ade006182cb80186094601ce801cc00b400730001001cc18b400730399001cc0044007306f9001cc1a8400730293001cc115c007304f7001cc02240073073d001cc02640073009b001cc106c00730071001cc1dac007304dd001cc0aa4007304d1001cc10a400730427001cc0a24007303a1001cc18bc0073038b001cc0e3400730403001cc195400730005001cc1c0c007306ff001cc0b7400730597001cc15bc00730373001cc143c00730569001cc12b400730699001cc136c007304ff001cc0fc400730411001cc15740073017f001cc13f4007303d1001cc131c0a0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1380bc8004e02f6001381418004e02b6001380af8004e02c2001381f98004e099e001381198004e050a001380b38004e079e001380098012e054e004b801c8012e009600c582598031609fe00c582ae8031609fa00c582a9803160a9e00c5800a803120097050d0025c0264009500c5826780316050a00c5822b8031609ee00c5807380316074200c5814e803160ed600c581c580316071e00c582a1803160a8e00c58281803160afa00c5830e803160cf200c58021803160e2a00c582cf80316094a00c580d18031600b200c5816c80316051e00c582fe80316010205de8025c0e84009704570025c13dc009702890025c106c0097076b0025c1374009704290025c1954009701790025c0a0c0097) (ReplayFast.packedGroup 2 0x97050d0025c02640097038b0025c0e3c0097046d0025c001c0097002d02fe4004e0ed6001381548004e0836001382688004e0ee20013822b8004e09ee001383e88004e07f6001382148004e0caa001380e48004e09ba001382138004e0512001381d08004e0716))))
def a6 : List (Nat × Nat) := [(0,0x3ac1ac09c03381680ac04d017808803a00c), (2,0x3c01d60e006b82f81580a8050026813008e03381680ac04d01c00bc04401e00e8030014008), (8,0x1bbc2020eb03901c00c8060), (9,0x4001d60d705e02c014009103381680ac04d017808803a00c), (10,0x2fc04001e40e407002c01440a004902440ce05a02b013c09a02f011007c03a00c), (22,0x1bbc1e00eb07001c80bc050026807402600c), (28,0x3c01d60e006782b015009803901680ac04f02680bc04401d0078030014008), (37,0x1bbc1e00eb07001c80b4056027813405e02200e803c01800a), (48,0x1b141e40e4068033c1940c605102380c806102f81680ac04f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc90081c021c0207001f0081c02540207019b0081c0ac4020701a50081c040c028b048700a2c1f3c028b02a100a2c1214036d00c9834f80326013600c983508032608ae00c9827b80326085200c9821380326083600c9816d80326032a00c9804b80326056200c982438032604f600c9821f807a2018b038b0062c0e3c018b00990062c029c018b00ad0062c0144018b05fd0062c007c018b00350062c1cac018b00c1023440146070a0051832680146007e00348025c1dac009700010025c1dc4009704570025c13dc009700130025c1b64009702a90025c01c4009702950025c1994009706cd0025c1a4c009706dd0025c1b6c009700910025c0fec009704290025c19540097041b0025c1374009702890025c1344009704cf0025c056c0097017d0025c1354009700bb0025c0a040097038b0025c0fdc009705670025c0dc4009705610025c0dbc009705590025c15440097054b0025c00e4009701c90025c039c009704270025c0e840097038d0025c150c0097054f0025c154c009704fd0025c1574009704ff0025c12cc009703730025c14340097056f0025c0264009700a70025c1654009707990025c0834009705970025c1b4c0097004b0028c021c00a3075b0028c0aec00a300d70028c15d400a302730028c0b1400a302670028c097c00a3043f0028c155400a305770028c018400a306a50028c0144018b00230062c178c0291004b83b58012e0716004b827f8012e0966004b82868012e08ae004b827b8012e084e004b81d08012e071a004b81c78012e0bfa004b80408012e009600c580ed8031603ba00c5821f80316015600c5813d818c201770429005dc109c0177041b005dc128c039d009183b5802460ee20091822b8024609ee009181c58024607ee009182b38024606e2009182b08024606de009182ac802460aa2009182a5802460072009181fd8024608520091832a8024605520091820d8024609a2009180e48024609ba009182138024607420091831780246071a009181428024603ae00918048802ee010200bb8259802ee09fe00bb82ae802ee09fa00bb82a9802ee0a9e00bb82a1802ee0afa00bb830e802ee0b3e00bb8032802ee009200bb8287802ee0ade00bb82cb802ee013600bb80b5802ee043200bb8243807a200cb02890032c19fc00cb06790032c140c00cb05470032c059c00cb016100be40126015a0049804c801260d42004980738012605b60049802480196001e006582728019600ca00328048c1dac012307710048c115c012304f70048c075c012303c10048c0a140123038b0048c0fdc012305670048c0dc4012305610048c0dbc012305590048c15440123054b0048c00e4012303fb0048c10a4012306550048c0aa40123041b0048c1344012301c90048c1374012300e70048c109c012302890048c0e84012302b50048c0a740123062f0048c0e34012302bf0048c128c012307a50048c188c012304e30048c073c012301e90048c189c0123048b0048c0fcc012302b10048c1024012304070048c12840123043d0048c10ec0123017d0048c130c012303cf0048c018c012306a10048c02240123050d0048c143c012304b30048c15bc012304ff0048c16540123055d0048c15d4012304fd0048c02a40123073d0048c06fc0a0d00898350802260ed6008981c580226013200898053802260e7a008980df802260a0e008982aa8022609fa008982a7802260aba008982a38022609fe0089833c8022602ee04b28031c156400c705510031c152c00c7076b0031c0e2c00c7038d0031c187400c705810031c150c00c7054d0031c151400c7059f0031c153c00c706790031c010c00c7067d0031c1c5400c705530031c156c00c704fd0031c1a9c00c7055d0031c139400c704ff0031c01ec00c704b30031c13c400c706810031c1b1c0a1900398214800e6084e003981c6800e6071e00398236800e6011200398254800e6001200398314800e60c3a00398179800e60a8600398053800e60a9e00398326800e60aa60039805f800e609fa003983c9800e608d2003982ae800e60c6200398338800e604320039823f80bd2002700010009c0fec002700710009c10a40027076b0009c1dc4002704570009c13dc002706550009c0aa40027041b0009c1344002701c90009c1374002700e70009c109c002703a10009c18bc0027038b0009c0e34002707d10009c004c0073029f001cc197c007306cb001cc1c0c007306ff001cc1c14007302dd001cc0a14007301d7001cc0204007304b3001cc13fc0073055d001cc13f400730553001cc153c00730543001cc151c00730503001cc15f400730043001cc00e400c700910031c1a8400c704e50031c019400c70063005dc030c017700ff005dc02ec018b009b0062c0264018b05970062c15bc0a1d00bb838a802ee074200bb81c6802ee002e00bb8287802ee0ade00bb82cb802ee019a00bb806c803c2002f06f9000bc029c002f00ad000bc02ec002f0027000bc184c002f02ad000bc0a34002f00170062c0a3c018b019102cf402460aa6009182a7802460a060091838a802460a86009181fd802460c3a009182528024603420091825380246033e009181488024603260091839c802460306009182838024609ca009182cf80246009a009180318024600d2009183548024600aa009181cd800aa00730285001cc0fec00730429001cc19540073041b001cc1dac007304dd001cc1dc400730427001cc0a2400730009001cc1874007304a5001cc06840073019f001cc0f3c00730183001cc05fc00730283001c4020608ae0081827b80206085200818213802060836008181d080206071a008181b9802060a1a008182b7802060b2a00818025802060562008180558020603d200818243815da009703a10025c012c010304270040c106c0103038d0040c0dcc0103056f0040c165c0103050d0040c029c010300990040c1bdc010300e70040c0e2c0103038f0040c00b4010306450040c195c010305fd0040c0324010303970040c02040121) (ReplayFast.packedGroup 3 0x398174800e605de00398176800e60e2a02d88009c0e2c0027076b0009c0004002703f70009c159c002703710009c15840027036f0009c1564002705510009c152c002703fb0009c01c4002704290009c1dc4002704570009c13dc002706550009c0aa40027041b0009c1344002701c90009c1374002700e70009c109c002702890009c0e840027062f0009c0e3400270013001cc0a5400730665001cc1b64007306cd001cc1a4c007306dd001cc1b6c007300390025c0244009704cf0025c0a040097015b0025c05f4009704d50025c02ec0097004b0064c1874019306a10064c03140193050d0064c143c019304b30064c15bc019304ff0064c165c0193055d0064c026c0193069f0064c13f40193))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5610002c0dbc000b05590002c1544000b054b0002c0aa4000b041b0002c1344000b01c90002c039c000b04290002c0b44000b061d0002c1604000b054d0002c167c000b067d0002c1aa4000b00050025c128c009706830025c07a4009700630025c1024009704070261400e60ed6003981c5800e6071e00398004800e6000e00398168800e60bfa) (ReplayFast.packedGroup 1 0x2c0e84000b04270002c0fec000b076b0002c1dc4000b04570002c13dc000b06bf0002c1b14000b00390002c199c000b038b0002c0fdc000b05670002c0dc4000b))))
def a7 : List (Nat × Nat) := [(2,0x4041d60e006b83401940ac0540298134098047019c0b405602680bc04401e00e8030014008), (9,0x8003ac17809c03381680ac04d017808803a00c), (11,0xb4c16008f04701c00b805002700c2050027813407c03c00f807401c00c), (28,0x1e40cf05f02b01500a004d026012408e03901680ac04f02680bc04401d0078030014008), (36,0x9e03381840b4056027813406002f011008003e01d00c803801800a), (40,0x13c05e02e00f804001f00e804c01c00c), (50,0x5f80680324160091047022c06202f), (64,0xdde0f007583801a00ca06302380ce05a02b013c09a02f011007401800a), (68,0xc940fe07d03ac1c00be05e02a815009e04d019c0c205e02d015809e04d017808804001f00e803801800a), (93,0x4001e20eb06a033c1600ad), (98,0x4f02700e406102d015809e04d01f008804001f00e8038018006)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4981c580126071e00498266801260bee004982cd8193a000f00390003c039c000f00010003c01c4000f039f0003c0e84000f02b50003c18bc000f038d0003c0aa4000f00810003c0f8c000f00070024c1ba4009307030024c1bfc0093047d0024c0124011304470044c0ff4011304430044c1594011304750044c0dcc0113050d0044c161c011306f70044c029c011305730044c16340113004b0044c035c0ae9004981c6801260a0200498228801260ed6004981c5801260c6a004982cb8012606e600498287801260ad20049837b80126014e0049827f801260096004982ae8012601b20049827e801260a06004982a98153a000f00710003c0ad4000f03a10003c0004000f00390003c039c000f00810003c07bc000f03e30003c0a24000f039f0003c18bc000f076b0003c0e2c000f038d0003c0e3c000f00890003c0ff4000f04010003c10ac000f056b0003c1594000f06550003c13fc000f03730003c1434000f01790003c05ec000f055d0003c161c000f06f70003c0a0c000f015b0003c057c000f01610003c13f4000f05730003c133c000f05530003c0a14000f01670003c153c000f05030003c150c000f05470003c0194000f07150003c15f4000f053d0003c167c000f02d90003c17f4000f059b0003c001c009300910024c15dc009304810024c1a1400930049030e4024601320091837b80246071e009183c980246018607508044c0ad40113038d0044c0f8c011305010044c1144011300e70044c0e840113076b0044c0e2c0113042d0044c18d4011305950044c113c011303c90044c0dcc0113050f0044c15a4011306f70044c029c011304ff0044c1574011304fd0044c154c0113054f0044c0164011305970044c012c011302bb0044c0364011300d70044c140c011305750044c1b8c0899005982a180166014e0059804c801660dee005980f78016601ce0059814e80166057e0059804180166050e005980f18016602de00598121801660c3a0059811680166045e0059835080166015a00598288801660a8e0059833b801660cf2005980218016601720059806180162010705430041c1504010700990041c1bdc010701ef0041c0f8c010702890041c0aa4010701790041c05ec0107015f0041c0584010703f30041c1354010705a10041c151c010704e30041c11c40107067d0041c19e40107023d0041c08dc010705770041c15d4010706a30041c1b1c010707930041c1c44010700c70340402060716008183b5802060a16008181b8802060712008181548020609a2008182b180206083a008182188020608660081822c8020609fa008182b5802060966008182a98020606e600818286802060a9e008181ba802060dee008180538020608a2008182ca8020601020083830f8020e0dfe04628040c012c010300d90040c035c010305030040c15d4010306e30031c09c400c7040f013a4012e0da6004b834f8012e057e004b804c8012e0eb6004b80458195a0073038b001cc1dac0073050b001cc0dc400730001001cc01c4007303a1001cc0ad40073038f001cc0aa4007304f5001cc1dcc007302cf001cc0b340073056b001cc12cc00730083001cc0e9c007303ab001cc0734007301d1001cc0ff4007303ff001cc0dcc007304fb001cc134400730375001cc1e8400730451001cc14f400730595001cc166c00730381001cc0e1400730005001cc0c24007304ad001cc07cc00730221001cc0abc00730207001cc15d400730711001cc00a4007300f9001cc00540073029f001cc1c0c007306ff001cc0bfc00730463001cc03640073066f007940056086200158217800560c3200158238800560d3e001583378005601ae00f28002c10c4000b042f0002c1bdc000b00a70002c1934000b00f90002c0014002b0013000ac1864002b0471000ac1a7c002b009f000ac1b4c0f01001381558004e03ea001382318004e0d3e0013836981e02000b029f0002c1c0c000b06ff0002c0bfc000b04630002c027c000b00d900784000600e200018144800060ed6000181c58000605520001820d80006084e000182148000609a2000180008001607f6000583b88001608ae0005827b8001609ba000580e4800160caa000580028004e0d82001383648004e0dd20013836b8004e02f2001380bd8004e0fa2001380ad8004e07e6001382678004e0466001381428004e03ae001381e78004e0102001382598004e09fe001382ae8004e09fa001382a98004e0a9e001382a18004e002a0013816881872000b00010002c0fec000b00710002c10a4000b076b0002c1dc4000b04570002c13dc000b06550002c106c000b04dd0002c0fdc000b02a90002c1344000b04270002c0a24000b00130002c1b0c000b06c50002c05e4000b03f10002c0014007302b3001cc12b4007306b7001cc088c007302af0105400160742000582138001607f6000583b5800160ee20005822b8001609ee00058214800160caa0005835f800160d8a000581448001608360005826e800160d86000580bc800160506000581548001609a2000580af8001602c2000580ad80016099e000581428001602f6000581e78001602ce0005801c8001607a2000580eb80016056a0005814e800160916000581f9800160596000581c58001607ee000582b38001606e2000582b08001606de000580e48001601ce000580028012e0df2004b83508012e0096006380408018e09660063827f8018e0aba0063827e8018e0aa6006382a78018e0a86006380328018e0a8e006382818018e0afa006380218018e0e2a006382cf8018e09ca0063833e8018e00f606808025c1a84009706f90025c0a4c009706c30025c1afc009704570025c13dc009704290025c109c0097041b0025c0e840097062f0025c1dac0097038b0025c0e34009702bf0025c128c009706b50025c1a0c009702470025c06940097043b0025c02240097050d0025c143c009704b30025c15bc009704ff0025c16540097055d0025c15d4009704fd0025c02a40097073d0025c06fc0a0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1f30024c0a240093039f0024c0ad40093076b0024c0e2c0093038d0024c0aa4009300490044c0f8c011300870044c0ff4011304010044c10ac0113056b0044c1594011306550044c13fc011303730044c05e40113055d0044c161c0113015b0044c0fc4011303f30044c13f4011305730044c133c011304730044c154c011302850044c0854011301e10044c084c0113054f0044c11ec011305770044c150c011300650044c16340113061d0044c026c01130009004b4021e07c6008780f98021e0566008781448021e085a008781e58021e0ef2008782568021e0c060087839a8021e09b6008781f88021e07de008780fe8021e081e008780bc8021e03c60087823d8021e08ee008781648021e04f6008783908021e0d1e0087816180962009301f30024c0acc009300e70024c0e2c0093076b0024c142c009303710024c0a24009303a10024c0ad4009303890024c0aa4009304d10024c158c0093041d0024c10bc009304310024c1164009307a10024c187c009304fd0024c11c40093056b0024c12cc0093053d0024c12d40093069f0024c154c009303ff0024c083c009303730024c153c009304610024c1cd4009302210024c0dd4009305430024c05e4009302af0024c081c009304110024c1144009305950024c15d4009307110024c035c0093066f0024c1d6c009300ef0024c18ac009300870024c03fc009300f90024c0124011306a90044c1be40113059f0044c18740113018b038c401260742) (ReplayFast.packedGroup 0 0x93))))
def a8 : List (Nat × Nat) := [(0,0x1d609c03381680ac04d017808803a00c), (2,0x1d042000f2072833c12207203701a00c204d017807402600c), (3,0x2000e006b033c14009c03381680ac04d017808803a00c), (9,0x3a085c01e40e5068833c12207203701a00c202f), (10,0x2e0100072834016007d03701a009a02f), (28,0x2000d6067828013806702d015809c04d017808803a00c), (36,0x10007503841ac0cf058028012206702d015809e04d017808803a00c), (37,0x33c0e206e03601840b804f02680bc04000c), (44,0xed65f82bf84001e20e006a033c1920b0050027012208a033818409e04d017808803a00c), (49,0x4001fa0f4076036c17807c), (64,0x10007503981c00d6067832012207203701680ac04f02680bc03a00c), (65,0x3b597e0afe100078835019e0c9058028013809104702280c204f02680bc03a00c), (67,0x2000f207503981c20d606a033c1980c9058028012204f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x783608001e0cce000783628001e0d860007835f8001e0596000780008001e05120007815a8001e053a000783178001e07160007800380066088a001982238006607fa0019820080066085600198224800660ad6001982b2800660caa0019827f800660a1a001980bc8006602f6001982ae800660dee001980ad8006602c20019827e80066099e00198245800660aa6001980b38006607a2001981e7800660a9e0019828180066038e001982a38006600ca0019838a800660a0e0019835280066009a0019838f80066037605568003c1dac000f02a90003c1344000f00490003c13d4000f00e70003c0ad4000f038d0003c1404000f04510003c1374000f06c10003c1b14000f06c30003c1afc000f02890003c0e2c000f042d0003c18d4000f03cb0003c0dcc000f050f0003c15a4000f06f70003c029c000f00990003c13fc000f00890003c1574000f02930003c05bc000f04e70003c13f4000f02d10003c05e4000f05070003c154c000f02910003c0584000f07130003c153c000f002b0003c151c000f00bf0003c03e4000f06790003c1e4c0f81000580008001600e2000581d080016056a000583b58001607160005815480016000a000781fb8001e07f2000781fd8001e0ee2000782b38001e08ae000780738001e06e20007827b8001e000e0019822c8006608a6001983d08006608c2001982598006609fa001981b9800660aa6001981ba800660a9e00198228800660a86001982ca8006600b200198159800660d26001980f98006604220019839a800660442001981568006603f6001980fc80066080a00198157800660b3e00198288800660416001981638006600320043814f8010e0d960043837f8010e0e0a0043825c8010e0b2e004382a38010e0c3a0043825a8010e043a004380218020600120081807f8058a003306ab000cc1aa400330433000cc10c40033042f000cc115c003304f7000cc039c00330289000cc0e840033038b000cc0e340033061f000cc05e400330471000cc12d40033069f000cc0874003300cb000cc1b4400330283000cc03dc003300f9000cc0484003300190040c1934010301150040c002c010305fb0086401660b2a0059821980166086200598154801660a1a0059837b80166014e0059810680166001e0059830f8016600960059806c8016601ae00598281801660aea00598371809c2000f076b0003c0014000f07710003c115c000f04f70003c0fec000f03f90003c0fdc000f00010003c01c4000f02b50003c18bc000f038b0003c0e34000f02a90003c1344000f05010003c10b4000f06350003c1144000f03730003c12cc000f04ff0003c1574000f04fd0003c001c00b3069303e84001e0aa6000782a78001e0a86000781f08001e07be000781e48001e08ae0007827b8001e01ce000781d08001e0a1e0007837b8001e014e000780078001e000e0059836b801660d9a0059836d801660c3a0059835080166001200598056801660e7a0059828380166038a005981488066a001f07030007c1bfc001f05030007c165c001f00d900254001e014e0007837b8001e0742000782ca8001e0792000782278001e08ae0007827b8001e01ce0007802c8001e0b2e000780258001e05760007806c8001e01ae000782818001e0aea0007837181132000b00010002c01c4000b03a10002c0ad4000b076b0002c0e2c000b050b0002c0dc4000b00390002c001c000b06930002c003c000b03e30002c1164000b04530002c15ac000b04b30002c13f4000b03ff0002c0dcc000b050d0002c154c000b03750002c153c000b04510002c150c000b00050040c13d4010300e7004040016083e0005820e800160742000581c780016059e0005816680016074e000581d58001603a2000580028191a001f00710007c0004001f00390007c001c001f06db0007c1b74001f06930007c1b34001f06d70007c0a54001f039f0007c0e84001f02b50007c18bc001f076b0007c0e2c001f038d0007c0aa4001f04d10007c0124001f04f50007c0224001f03fd0007c10ac001f04810007c15ac001f05650007c13fc001f03730007c1434001f055d0007c161c001f00990007c13f4001f05730007c154c001f05770007c153c001f06a30007c02ac001f07930007c150c001f00c10007c15f4001f061d0007c167c001f00090007c0314001f000f0019402260ed6008981c580226071a00898216802260c6a008981ef8022607c2008983bc8022606e600898287802260ad2008980538022609fe008982ae8022609fa008982a9802260a9e008982a1802260c3a0089835080226001200898056802260e7a008982838022603860089820b80712009302cf0024c07340599003981c5800e60ed600398285800e6056a003981c4800e6071a0039827b800e608ae003983b9800e60a12003982b5800e60966003982af800e607fa003981b9800e607c606348003c0e2c000f076b0003c142c000f03710003c0004000f00710003c00e4000f00e70003c001c009302b30024c07cc009300490044c0a7c0113065f0044c1b2c011306e90044c1cb4011307030044c1bfc011307050044c02240123041d0048c114c0123045d0048c118c012304030048c13f4012302210048c12d4012305530048c103c012304110048c153c012305470048c140c012300cd0048c1c54012300d90048c03c4012300fd0048c0154012302990048c0134012301bf02834022601ce008981cf80226056a008983b5802260716008981c68022605520089823e802260112009182238024607fa00918221802460ad6009182b28024608ea0091827f8024606e6009182ae802460b0e0091827e802460ae6009182c6802460aea0091804d8024601ae00918337802460152009183ad8024601de009183158024601fe077c8044c1344011301f30044c0acc011302890044c10b4011304ad0044c100c011306030044c0f24011307350044c136c011304d50044c0fc4011301fd0044c103c0113017f0044c11dc011301e30044c0b2404f5) (ReplayFast.packedGroup 3 0x1e50021c0c3c0087027700df4001e000a000783628001e0d86000781658001e0002000780388001e0512000781cf8001e056a0007814e8001e0ed6000781c68001e0552000782688001e09ba000780248001e09ea000780738001e02d2000780038010e0d0e0043835b8010e0d760043835e8010e04820043800c8010e07fa004382008010e0856004382b28010e0caa004381b98010e02f2004380bd8010e0b0e004380ad8010e0ae6004382c68010e099e004382bb8010e0a220043804d8010e0d3e0043810e8010e07a6004383518010e021e004380ab8010e03d2004381588051a0033047702164001e0ed6000781548001e09a2000780248001e09ea000780738001e00e20007826e8001e000a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3a10009c0e3c002704f50009c0b3c002702cd0009c0e9c002703ab0009c0744002704d90009c133c002706470009c11540027003d0009c0e14002703830009c0e1c0027064d0009c1964002702930009c1a84002706410009c00fc002700770009c03e4002700370009c0a640027004d0009c1da4002700130021c0ac4008700af0021c06640087) (ReplayFast.packedGroup 1 0x2700a70009c1bdc002705530009c153c002705430009c0ffc002704610009c107c0027041d0009c0f8c002706c10009c1b14002706c30009c1afc0027))))
def a9 : List (Nat × Nat) := [(2,0x20009c03381680ac04d017808803a00c), (3,0x72035819e09c03381680ac04d017808803a00c), (7,0x1d04bf00f206782c412207203701840b804f02680bc04000c), (9,0x3a099202020e506d835019e091033818409c04d017808803a00c), (12,0x7f03f01f00f207803a81cc0e4), (28,0x3a81ac0ce03381680ac04d), (36,0x71c19e0c9), (68,0xdda0f207503981c80e006b02f817809e02b013c09a02f011008003a00c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4870023c085c008f07ab0023c07a4008f06cb0023c1b3402d1004381ff8010e08520043832a8010e0836004383b58010e09ba004380e98010e0552004382688010e00920043827a8010e0132004380538010e0dee004383178010e071a004382808010e0842004382c18010e0572004382138010e0716004382ff8010e001e004383268010e017e004383c98010e0aee004382438010e042e004383d58010e03d200438366805a2000b04290002c15f4000b053d0002c1dac000b02a90002c106c000b04d10002c0124000b04f50002c0264000b00a70002c1bdc000b02b90002c0004000b038b0002c0e34000b038f0002c1dec000b07610002c00bc000b00bd0002c1934000b07930002c17fc000b05770002c0eec000b07ab0002c011c000b06cb0002c1a24000b06850002c0014008703530021c1ca40c39000780538001e0dee000783b58001e05520007820d8001e09a2000780248001e09ea000782148001e084e000782b98001e0b22000781dd8001e000e004382c68010e00960043815d8010e01b20043806b8010e0aea00438021801de09ba0077802c801de090e0077812f801de00e2007781ff801de03a60077810b801de0f560077832a801de0d9600778366801de02d201e88038c100c00e3020d0038c0c0400e306e301394016601320059837b801660aee005983c18016602aa07928021c15cc008700070021c16340087076b0021c0aa40087041b0021c1344008700490021c13d4008706f70021c029c0087004b0021c035c008705750021c0364008702bb0021c109c008705910021c0eec0087039d0021c0264008702b90021c10a40087038b0021c142c008703710021c15840087036f0021c1564008705510021c152c0087038f0021c010c00b301d3002cc099400b30047002cc150c00b30545002cc153c00b30553002cc13f400b3055d002cc13fc00b30795002cc121c00b307ab002cc08c400b30689002cc1a1400b301ad002cc155400b3063f002cc008c00b30021002cc18a409f10047804c8011e0dee004782148011e071e004782be8011e0a7a004783bd8011e0ec20047805e8011e029a004780fb8011e0f060047830e8011e0d0a07aa8021c109c008704030021c0834008703c70021c1cb4008703010021c134c008706e30021c06c40087044101394001e084e000782c88001e077a000782b98001e0ed6000781548001e0836000782688001e00920007827a8001e0132000780538001e0dee000782148001e057e000782708001e0946000780038010e0ec2004380218011e0dfe004783128011e048a004782ba8011e0576004783888011e0ce2004780968011e027e004782f58011e011606368021c10a4008704270021c106c008704a30021c1644008703bb0021c15cc0087076b0021c0aa4008704d10021c0124008704f50021c0264008706f70021c10840087038b0021c0e3c0087077b0021c0b4c0087053d0021c100c0087057d0021c150c0087054f0021c154c008704fd0021c1574008704ff0021c1e54008702c90021c12840087026b0021c1eac0087027f0021c1b2c0087068f0021c08cc0087022d012c4001e084e000782c88001e0776000782b98001e05520007820d8001e09a2000780248001e09ea000780a68001e0f06000780028001e0d96000783968001e0f5604028002c02f4000b04290002c109c000b041b0002c128c000b04e10002c0afc000b02a90002c1344000b00490002c13d4000b00990002c029c000b06f70002c18dc000b008b03de400060ed60001800080016000a0007827b8001e00720007822b81dc2000b00050003c0b2c000f00010003c0e84000f02b50003c1dac000f038b0003c0e34000f00070021c0fdc008703f90021c1dc4008705670021c039c008703710021c010c008f04590023c12cc008f03730023c0dd4008f04510023c1654008f0047002cc143400b30687002cc1adc00b306bb002cc1af400b304f1002cc15d400b30511002cc118c00b306a3002cc043c00b300a9002cc035c00b300cb002cc1a7c00b300f3002cc12d400b3075b002cc055c00b3008b00a34011e0742004782ca8011e08b2004780738011e071a0047837b8011e0132004780098011e007e004782318011e01ae004782ba8011e0d16004783838011e09e2004783ca8011e021e05108021c0e84008702b50021c18bc0087076b0021c0e2c0087038d0021c14040087042d0021c18d4008704510021c0dcc008704b30021c13fc0087055d0021c13f4008705530021c153c008700370021c00fc0087050f0021c1a1c008706b70021c1aec008706bd000c400fe0742003f82ca800fe01ce003f837b800fe014e003f8009800fe00960596801bc1b04006f06c3001bc0aec006f0659001bc11340a050013804c8004e0dee001380738004e05960013835c8004e0d06001382888004e0aee001383518004e0156001383c98004e021e001380aa8051a000f00050003c1b04000f06670003c0b2c000f00010003c01c4000f03a10003c0ad4000f076b0003c0e2c000f038d0003c142c000f03710003c001c0027041d0009c10cc002704350009c1164002704530009c15ac002704b30009c13f4002703730009c154c002703750009c1144002705950009c004c006f050d001bc1a1c006f06b7001bc1aec006f06bd001bc13c4006f0575001bc1444006f0463001bc1a8c006f00df001bc043c006f0711001bc02a4006f00d7001bc032c006f069f001bc03cc006f0157001bc0404006f0141001bc052c006f0129001bc0494006f010b001bc141c006f0505001bc06e4006f02a1001bc06d4006f0557001bc011c006f06ad02354004e07420013820e8004e0b2a0013822c8004e0ed6001381c68004e0dee001380538004e002600378073800de01320037801b800fe08c6003f8025800fe01ae003f82ba800fe0d16003f8383800fe09e2003f83ca800fe021e0510801bc0264006f00e7001bc1bdc006f038d001bc1ae4006f0683001bc1444006f04f1001bc043c0f29) (ReplayFast.packedGroup 4 0x35c0aa400d7041b0035c134400d700490035c13d400d7038f0035c10a400d705530035c153c00d705430035c15f400d7053d0035c0ffc00d704270035c165400d7039d0035c166c00d704a90035c026400d700a70035c1bdc00d705710035c19b400d707610035c00bc00d7005f0035c01b400d700bd0035c04d400d707930035c010c00d700770035c163c00d706d30035c012c00d706450035c07dc00d700b70035c0aec00d700d90035c035c00d702b10035c187400d705030035c144c00d706e30035c099400d704750035c09cc00d704110035c020400d7000b0035c167c00d706df0035c068400d701a30035c0a9c00d706cf0035c060400d704e50035c0d3400d70045027d4002e077e000b81dc8002e014a000b82bd8002e0496000b81a28002e0d66000b83588002e0016006a8040c05cc010301710267401de084e00778023801de0db20077837d801de0ea605028023c10a4008f04270023c106c008f04a30023c0afc008f03bd0023c073c008f06270023c1894008f05030023c0aec008f036d0023c1c54008f067100964010e0aa6004382a78010e0a86004383d58010e0d12004383428010e0a0e0043839481872000b05430002c074c000b03ff0002c1dac000b02a90002c106c000b04d10002c0124000b04f50002c10a4000b04270002c0004000b00050021c1374008706550021c010c008f03bb0023c0164008f))
def a10 : List (Nat × Nat) := [(0,0x9c03381680ac04d017808803a00c), (2,0x3b597e02000eb06d833c13806e03081680ac04d017808803a00c), (3,0x3a184001d60e006b033c13806e03081680ac04d017808803a00c), (5,0x1da42680fe07e83d40fc073030816403a019), (9,0x76b08083c40ce061027813405e01d), (27,0x3a097e02020f205181c80da04d), (31,0x3a084041e40cf036019c0c204f02680bc03a00c), (33,0x64808e04001fe0eb06d833c13805c011008003a00c), (35,0xbf017c08003f81e20eb06a033c16007e03981840b801d), (44,0x76b07f01d80dc061027813405e01d), (53,0xed474132404001d60e006d835019e09c037018409a02f011007402200c), (56,0x4001fa0fa07903b01c00da06b035019809c03e01cc0b802c), (64,0xcf051027c12408f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a30080c1b540203014b0080c0534020301530080c053c020301570080c0564020307610080c13240203074f0080c01540203077b0080c0a64020305030080c1b8c020300f10080c1ca4020305070080c099c037900f18349803c6092600f18279803c602de06048065c0f64019703d70065c1254019707290065c07140a0d004d81c7801360552004d820d8013609a2004d80248013609ea004d8213801360806004d8033801360e5a004d81ec80136078e004d8214801360842004d816480136090e004d810980136009a00cb839a8032e0e6e00cb80fe8032e041600cb812f8032e08fe00cb813f8032e0d1e02588026c026c009b069f0026c0a74009b038f0026c0aa4009b077b0026c134c009b07610026c017c009b01350026c01340197029b0065c0154019702350065c1b8c0197047f0065c06c4019702a70065c0a6400b5005582ba801560e220055806b804aa009b00f50026c015c009b069f0026c0afc009b05530026c153c009b05030026c1c54009b00d90026c0154009b00ef0026c0a64009b004d0065c19bc019705070065c15d4019706e10065c09b40197068900e140326077600c981dc80326077a00c982b9803260e5a00c9815480326083600c9826880326085200c98213803260b1a00c9825180326039e00c98271803260c4e00c983d2803260c4a00c98035803260e8a00c9828180326056e00c9815d8032605f600c982ba803260cf600c9838a80326015200c9833a80326025600c980a180462000b076b0002c0aa4000b041b0002c1344000b00490002c13d4000b04290002c109c000b04210002c0004000b062f0002c0e2c000b038d0002c00140193050d0064c143c019305690064c1594019305850064c13fc019305730064c16440193055d0064c13f4019305530064c153c019305430064c15f40193053d0064c0324019700e70065c0384019500e782148039e0afa00e7829e8039e07fe00e781548039e083600e782688039e084e00e781c78039e052a00e783358039e0d5200e7837c8039e0ef600e782cf8039e09ba00e7832a8039e02be00e7804b8039e02f200e7816e8039e0d96003c8065c03240197069f0065c0aa40197041b0065c1344019700490065c13d40197038f0065c0e74019703ff0065c166c019704a90065c0efc019703bd0065c0334019707ab0065c032c01cf02a70073c1b2401cf06890073c1a1401cf068f0073c0e5401cf07750073c0d3c01cf03230073c0d1c01cf05030073c1c4c01cf063d0073c008401cf00450073c13a408cd00cd815480336083600cd826880336009200cd827a80336013600cd834f80336071e00cd81ce803360b3600cd825480336077600cd81de80336085200cd81ae803360d4600cd836a80336029600cd80a880336029a00cd80a98033602ae00cd83b0803360e9e00cd83bd80336067600cd826e803360caa00cd804b803360db600cd8191803360162074c8065c1eac019706890065c1a140197034f0065c0c8c01970021031f40326055200c9820d8032609a200c980248032609ea00c9821480326084e00c981ab8032609c200c980648032e0c4a00cb80038032e0152035a8064c109c0193038d0064c0e3c0193029f0064c1b2c019306d90064c1bfc019306fb0064c1eac0193077b0064c140c0193074b01ae4001e0852000782138001e0836000781ab8001e0946000781dd8001e0772000781de8001e039e000782718001e0c4e000783d28001e0c4a000780358001e0a060007815b8001e05760007819b8001e06b6000781ac8001e0e2a0007833a8001e02560007833d8001e028601188002c1dac000b02a90002c106c000b04d10002c0124000b04f50002c18bc000b038d0002c1404000b00010002c1084000b05830002c10a4000b04270002c0e2c000b038f0002c1bdc000b00a70002c0014000f02bd0003c11e4000f04b10003c0234000f00e90003c0384000f00070064c031c019304f10064c15dc019304ff0064c16540193058f0064c1574019304fd0064c154c0193054f0064c150c0193057d0064c14f4019300470064c0a7c019306d90064c1bfc019306fb0064c1dec0193075302814011e05520047820d8011e09a2004780248011e09ea0047804c8011e014e004783138011e008e00c9815d817aa018f04270063c1084018f041b0063c085c018f026b0063c1eac018f027f0063c0a9c018f06cb0063c1a24018f06850063c1a3c018f02c30063c0964018f006b0063c165c018f03270063c1cf406a5006b81168138a000f076b0003c0aa4000f041b0003c1344000f00490003c13d4000f00990003c109c000f04210003c0e34000f05650003c100c000f03730003c1cb4000f05850003c15cc000f058d0003c1384000f06270003c18dc000f02bb02f4400160ed600058154800160836000582688001600920005827a80016013200058053800160dee0005831780016071a0005828080016000200058210800160b060005815c80016085200058213800160716000581c780016000e000583068001606e6000582b4800160aca0005827f8001607fe000582ae8001609fa000582a9800160a9e000582a1800160afa0005829e80016000a006b82ca801ae073a006b82cd801ae0952006b80358031e0ef600c7826e8031e0caa00c780488031e0d3e00c780258031e01b200c782818031e012e00c7836d8031e0c3a00c780568031e03ee00c780608031e0186074c804bc1c0c012f0179004bc05ec012f015b004bc059c099d009181ff8024608520091832a8024608360091826e802460aa6009182a7802460a86009180e980246084e009182c78024609460091837f8024609c6009183138024607d2009181f980246087a009180f48024602f20091815880246094a00918209802460dae00918366802460c3a00918263802460d420091839e8141a00ef03ff003bc10a400ef0655003bc074c00ef0049003bc13d400ef0427003bc106c00ef0487003bc085c00ef07ab003bc07a400ef06cb003bc1b3402d1) (ReplayFast.packedGroup 3 0x4ff0026c0dcc009b028b0026c1574009b05850026c17fc009b04fd0026c15cc009b03bd0026c0ee4009b03bb0026c154c009b054f0026c150c009b057d0026c14f4009b00c90026c0434009b00e10026c040c0099010d8335804360df2010d807881dea020702a90081c106c020704d10081c0124020704f50081c026c0207069f0081c0afc020702af0081c02a40207039b0081c15d4020701010081c15dc020706a30081c1b540207014b0081c055c01dd0101820d8040604260101838d804060d9a047e8026c0aa4009b041b0026c1344009b00490026c13d4009b009b0026c1a7c009b038f0026c109c009b04030026c019c009b05530026c153c009b03d90026c0f5c009b004d0080c15dc0203))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10382138040e0836010382518040e0842010381648040e04d6010383d58040e04fe010383658040e0d1e010381618040e00d602588026c1dac009b02a90026c106c009b04d10026c0014009b01ed0026c0124009b04f50026c0ae4009b04290026c109c009b04210026c0004009b038b0026c0e34009b038f0026c15ac009b05650026c100c009b) (ReplayFast.packedGroup 0 0x40e0852))))
def a11 : List (Nat × Nat) := [(2,0x10007583801ac0cf04e01680ac04d017808803a00c), (3,0x5f808003ac1c00d4067832416007303801800b801d), (35,0x5f808003f81e20ee075835019e0b003f01cc0e0061026812803a00c), (38,0x10007583681ac0cf04e01680ac04d017808803a00c), (42,0x76b0be03f00f4074038817009a01d), (53,0x10007c83c41dc0e406a033c1920b0), (59,0x8003fc1d60db068033c192091), (72,0x1da8e8264808003ac1b60d4067832412207002e00bc04402000e804001c00c), (75,0xd006482b41440a0049024411c010), (99,0xe8210007f83b81d60db06b035019e0c903f01c00bc05c010007401c00c), (100,0x3a197e02000eb06a034019e09303981c009a01d), (101,0x64808e033c17c0bc055028013809302e008003a00c), (102,0x15f81fc0eb070035019e09203981c40dc06002680bc04000c), (115,0x17401d60db06a033c13804d011008403a00c), (120,0x8003c81c20cf049824409e01e), (128,0x8003fc1fa0eb07083701a80cf), (129,0x2000ff07883ac1bc0db06b035019e0c9), (134,0xafc100079038419e093027808403a004)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x724800dc07b400370049000dc13d400370427000dc11cc00370753000dc0fbc00370341000dc1bec0465000380028000e009a000381078000e0ed6000381548000e0836000382688000e03da000381598000e00920003827a8000e0716000382858000e06e2000382b08000e06de000382ac8000e0aa2000382a58000e0852000382bf8000e0572000380008000e071a000381c78000e0006001b815f8006e0d3e001b80708006e0136001b80218006e055e001b80548006e0736001b826d8006e0e6e001b81128006e0aea001b834b8006e055a001b80fe8006e0202001b82888006e0e66001b82bb8006e01de001b83518006e01ea001b80ab8006e01ee001b80878006e098a001b83bd8006e0bfe001b82d08006e0702001b81c18006e0d56001a8021c1dac008702a90021c106c008704d10021c0124008704f50021c026c008700e10021c1a7c008702bf0021c083c008703ff0021c07b4008702b30021c109c008700430063c0ef4018f03b90063c0eec018f00770063c15dc018f06a30063c1b54018f014b0063c055c018f01590063c03bc018f00550063c0aec018f00d70063c182c018f02070063c0994018f06d70139401de041e007781ff801de085200778213801de08420077820d801de059200778243801de04d6007783d5801de04fe00778366801de0d1e0077826d801de09d602588021c1dac008702a90021c106c008704d10021c0124008704f50021c026c0087069f0021c0ffc008701ed0021c0ae4008704290021c109c0087038b0021c0e340087038f0021c1644008705ff0021c18340087064d0021c0dcc0087002f0021c03e4008705690021c043c008704ff0021c1574008704fd0021c154c0087054f0021c150c0087057d0021c14f40087077b0021c1954008706930021c01dc008700970021c15dc0087074f02814000e000a000380268000e041e000383b58000e05520003820d8000e09a2000380248000e09ea000383178000e071a000382808000e0002000382108000e0b06000380018010e008600c7815e8031e08f200c782588031e01d200c78063815da000702a90001c106c000704d10001c07b4000702b30001c0124000704f50001c10a4000704270001c0abc000703990001c02a4000704db0001c1cdc000702250001c15d4000706d90001c07f4000701010001c1894000707330001c15dc000705970001c0b8c000706a30001c19b400070003006dc119401b7014d02624010e000a004380268010e041e004380e98010e07fe004383b58010e05520043820d8010e09a2004380f68010e00920043827a8010e0716004382858010e06e2004382b08010e06de004382ac8010e0aa2004382a58010e0852004382bf8010e0a7e004382138010e0842004380008010e071a0043808a8010e077a004381ce8010e0776004380218036e0a7a00db82be8036e0a8600db82a78036e0aa600db827e8036e0aba00db827f8036e096600db81b98036e0b0a00db82c68036e094600db80818036e024a00db806d804ae0b3a012b832a804ae0dfe012b8349804ae02d201e8806dc15dc01b706a3006dc0ee401b703bd006dc0aa401b7041b006dc134401b701ed006dc0acc01b70049006dc13d401b70427006dc0a7401b7038f006dc12a401b7012b006dc0a7c01b706d9006dc1bf401b706fb006dc1a6401b70603006dc153401b70545006dc07f401b70575006dc12ac01b70715006dc036c026707330099c04ec0265012b8024804ae09ea012b8254804ae0aee012b8351804ae0852012b8213804ae0836012b8251804ae053a012b80e7804ae0f4a012b8035804ae0a8a012b82a6804ae0e66012b833f804ae0956012b80a981312024b05770092c1a8c024b02a90092c106c024b04d10092c07b4024b02b30092c0124024b04f50092c10a4024b04270092c0274024b066d0092c000c024b04650092c01e4024b014d0092c052c024b070d0092c1ccc024b078f0092c07f40d31004380008010e000a004380268010e07fe004380e98010e041e0043808a8010e073a004383b58010e05520043820d8010e09a2004380f68010e00920043827a8010e0c5e004381c68010e0a02004382108010e0b060043815c8010e0852004382138010e0716004381c78010e0b36004380928010e0b1a004383068010e06e6004382b48010e09fe004382ae8010e02560043827e8010e008601448095c0ee4025703bd0095c07b4025702b30095c0124025704f50095c0e3c025702a90095c0534025701590095c043c0257077b0095c1954025706930095c025c025706030095c0cfc025703650095c1c54025700db0095405160aee01458351805160776014581de805160566014583b5805160716014581548051602960145839f805160ce6014583e3805160c0605748021c0124008704f50021c12a4008704290021c109c0087041b0021c0b24008704870021c01dc0087004300a2c031c028b077b00a2c00bc028b062d03af40496073a012581ff804960b36012581078049603a601258154804960836012582688049603da012580248049609ea0125821480496084e012581c78049609460125808180496024a014583bd805160caa0145837f805160d26014580b4807a2024b05770092c1a8c024b03bb0092c0ef4024b02a90092c106c024b04d10092c07b4024b02b30092c0124024b04f50092c10a4024b04270092c0e3c024b009d0092c19b4024b075f0092c01e4024b014d0092c052c024b070d0092c1ccc024b078f0092c07f40d31011583b58045605520115820d8045609a2011580f68045600920115827a804560c5e011581c6804560a0201158210804560b060115815c80456085201158213804560716011581c7804560b22011582ff804560b2e01158306804560c9a011582518045606e601158017804560ad20115827f804560aba0115827e804560aa6011582a7804560a86011582be804560a7a01158087804560ef60115832a804560dfe011583498045602d201e88087c02740ec1) (ReplayFast.packedGroup 3 0x91829e802460b3600918254802460122077a8021c10a4008704270021c106c008704a30021c1dac008702a90021c1344008700490021c13d40087038f0021c12a40087020f0021c074c008702b30021c0ae40087038b0021c02740087066d0021c11940087005f0021c0534008700430063c1d04018f07430063c0a64018f008b0063c02c4018f07670063c1d5c018f02bb0063c136c018f040f01184010e0ed6004381548010e0836004382688010e00920043827a8010e071e004382548010e013a004383368010e08ca0043802f8010e0076004382148010e084e004382518010e0566004381c58010e00360043836c8010e0eae004380e78010e0cb6004383a68010e06820043815d8010e0116))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x595000dc0e74003703ff000dc154c0037054f000dc150c0037057d000dc14f40037059b000dc12a40037020f000dc02440037009d000dc19b400370043000dc0234003700e9000dc1d9c0037001b0063c0aec018f06d903134024600920091827a80246084e009182ca80246073a009181ff802460852009182a9802460a9e009182a1802460afa) (ReplayFast.packedGroup 1 0xdc10a400370427000dc106c0037058f000dc128c0037076b000dc0aa4003704d1000dc0124003704f5000dc0e3c0037))))
def a12 : List (Nat × Nat) := [(1,0xed6100075835819e09c02d015809a02f011008003a00c), (13,0x3b51d04e0464808003f81d60e106d833c0e005c02d015809a02f011008003a00c), (59,0x10007f83ac1c20db06b035019e076), (135,0x44009e04d017808002200c), (162,0x1dace0417e08003f81e40e407083781a009203981b80b4056027813405e022)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50d0092c150c024b05690092c153c024b04ff0092c154c024b055d027e4010600020041800180106000a004181ff801060d8a0041835f801060596004183b58010605520041820d8010609a2004180248010609ea0041831780106071a00418280801060842004182c18010605720041821480106084e004181c580106071e00418020804960d3e012580708049601360125808a804960ae6012582ca804960c1a012581ce8049606e601258287804960ad2012580538049601b6012580258049609fe0125815d8049601b20125806b804960aba0125827e804960aa6012582a7804960a8601258281804960afa0125829e804960b360125825480496024a013381b6804ce0e0e013381b5804ce026201338232804ce017a0133805c804ce0562012a8098c0b9c026304dd0098c1954012d012b82be804ae014e012b804d804ae07fe012b80fb804ae016e012b830e804ae014a012b8040804ae033e012b82cf804ae007a012b80c08133a024b01d30092c0ae4024b04290092c109c024b041b0092c121c024b068b0092c085c024b026b0092c08c4024b02090092c06ac024b02050092c141c024b0291031f404560ed6011581548045609a2011580248045609ea0115804d8045601c20115834f804560d8a011581658045601ee011581de804560772011581dd80456022201158345804560aee0115802c804560d460115826280456029a011580ab80456021e011583a78045605be0115819d8045609ba0115832a8025a022302bf0088c15d4022300d70088c010c022301410077403de0ed600f78154803de09a200f78024803de09ea00f7804d803de01c200f78317803de071600f781c6803de0b2200f782ff803de0c1a00f78287803de014e00f78025803de0c9a00f7806b803de017e00f782ba803de0f2600f78345815da008300010020c000c008300050020c0ffc008306c50020c1afc008302cb0020c1dac008302a90020c106c008304d10020c0124008304f50020c18bc0083038d0020c1404008304210020c160c008302b90020c10a4008304270020c0e2c00830041007bc15cc01ef0595007bc163c01ef060d007bc0ef401ef03b9007bc1ad401ef0683007bc0dcc01ef050f007bc15a401ef00a7007bc026401ef04ff007bc157401ef04fd007bc154c01ef054f007bc150c01ef00db007bc0db401ef004d007bc1c4401ef012f007bc0ac401ef013f02344036e013200db83518036e098a00db80aa81e4a009b00990026c029c009b03b90026c0ef4009b036d0026c1c44009b012f0026c04d4009b01370026c04fc009b010f0026c00ac009b00b90026c0b9c009b02910026c02b4009b06550026c06840c3900418165801060ed600418154801060836004182688010600920041827a801060c5e004181c6801060a0200418000801060842004182c180106057200418213801060036004181de801060772004181dd801060082004d82bb801360d46004d807480136098a004d802c8013602b2004d81ab801360d6a004d81ad801360e22004d8054804ba008303b90020c0ef4008301d30020c0b2c008302a90020c1a0c0083068b0020c085c0083026b0020c0d5c008305750020c029c008307110020c04bc008302090020c04dc008302050020c0a440055001b83178006e0716001b81c68006e0b22001b82ff8006e0b2e001b83068006e070a001b835a8006e0d06001b82878006e0aea001b82bb8006e014e001b804c8006e0e22001b83c98006e017e002a8002c1b04000b06c50002c1afc000b02cb0002c1dac000b02a90002c106c000b04d10002c0124000b04f50002c0ae4000b04270002c1084000b038b0002c0e34000b05650002c100c000b03730002c0a2c000b04950002c1614000b05ff0002c0a4c000b06f90002c1a84000b00090002c15cc000b03bd0002c0ee4000b03bb0002c0444000b06870002c1adc000b06bd0002c15dc000b03150002c1634000b045b0002c05640085000381c58000e0ed6000382858000e06e2000382b08000e06de000382ac8000e0aa2000382a58000e0852000382bf8000e05520003820d8000e09a2000381c78000e000a000380f68000e009a000381078000e0006001b814a8006e0cd6001b83548006e0df2001b826d8006e08e6001b82088006e07e2001b80ff8006e0b3e001b82d08006e0b02001b83bd8006e02de001b80d08006e0d9601788001c00140007004d0001c083c000701d30001c0ffc0007076b0001c0aa40007041b0001c1344000701ed0001c0acc000700490001c13d40007062f0001c0e34000705010001c0004000704210001c160c000705710001c0ae4000704290001c109c0007038b0001c0e3c00070003000dc15cc00370595000dc1834003703bd000dc0e74003703bb000dc0efc00370373000dc01dc00370569000dc13fc0037055d000dc13f400370553000dc153c00370543000dc15f40037053d000dc166c003704a9000dc006c008302bf0020c1a7c008300e10020c026c00830041006dc119401b700c7006dc03d401b7014d006dc0abc01b7039b006dc03bc01b7008d006dc089401b706d1006dc07f40af5004180248010609ea004181c7801060952004182a9801060a9e004181078010607fe004180f680106085200418154801060ef60041832a801060d260041839b801060e6a0041804b8010605ba004182088010607e20041828180106050a004180498010602f2004180bf801060e2a00418233801060d96004183828010607a2004182a380106098e004180208036e0c7a05068063c026c018f069f0063c0eec018f03bd0063c1194018f01350063c0534018f008d0063c0244018f02070063c0994018f07310063c0814018f03410063c0a440c85009181dc80246077a0091802180db2011b06a30046c1b5408b5004383888010e01ae00438337804c20037020f000dc1dac003702a9000dc106c003704d1000dc07b4003702b3000dc163c0037001b0021c0abc008704db0021c0894008706d90021c0fbc0465) (ReplayFast.packedGroup 3 0x57d0063c14f4018f059b0063c12a4018f013b0063c1194018f00c700a3c03d4028f039b0077404ee0092013b827a804ee071e013b8254804ee0a86013b82be804ee0a7a013b804d804ee01c2013b834f804ee07fe013b814e804ee0552013b83bd804ee0caa013b804b804ee02f2013b8281804ee05ba013b80b0804ee01b2013b801e804ee0a8e013b8077804ee0d42013b807f812aa0267038b0099c0e34026705ff0099c1654026705750099c1c44026700d70099c1334026700f90077404960b2e012581de804960772012581b38049606ca0125835180496098a01258388804960152012580ac804ba008300010020c000c008300050020c1dac0083038b0020c0104024b06f70092c039c024b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6bd0063c0494018f009b0063c0384018f069f0063c0014018f020f0063c07b4018f01d30063c0ffc018f06c50063c1b0c018f06bf0063c0ae4018f04290063c0e2c018f038f0063c04cc018f03bd0063c0e74018f03b90063c0444018f05730063c1834018f03730063c15a4018f04ff0063c1574018f04fd0063c154c018f054f0063c150c018f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x41b0063c1344018f00490063c13d4018f04270063c18bc018f038d0063c1404018f00010063c1084018f05830063c000c018f02cb0063c0104018f06870063c1adc018f) (ReplayFast.packedGroup 0 0x18f076b0063c0aa4018f))))))
def a13 : List (Nat × Nat) := [(1,0x8003ac1ac0cf04e01680ac04d017808803a00c), (2,0x10107583681ac0cf03301680ac04d017808803a00c), (13,0x1dace8210107903901c009c03901c00d406602d015809e04d011008003a00c), (32,0x7583801ac0cf04e01680ac04d017808803a00c), (33,0xbe03f00fa07a03a01c409a01d), (38,0xba00fe07e03801bc0cf05f028814009c04902000fc073030813c09a02f011008003a00c), (70,0xbf03f80fe07a03b01c409e02f), (72,0xbe03f81f807e03981c409a01d), (99,0x75835819e09c02d015809a02f011008003a00c), (109,0x8003f81cc0c204f02680bc04001d), (123,0xed610107903901c00cf03901c40d406602d015809a02f011008003a00c), (136,0x1dac1f808003d01d00e206e028013406001d), (138,0x1dac2020f2072038019e0a204901c40d406602d015809a02f011008003a00c), (146,0x1d041fc0fc07903c0100070027813405e01d), (149,0x2e805801e40e006f036c1a80cf05f028814008003c81c40c204f026808804001d), (152,0x7f03901a80cf06482b41440a004901f80e6010), (153,0x1d041f80f207802000e407103701a80cc05a02b014009a030011008003a00c), (157,0x5f82aa03c81e00db06a034019e0c905f02c01440a004e02000e204d017808802000c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50055c0b2c0157076b0055c0aa4015704d10055c0124015704f50055c18bc0157038d0055c14040157056d0055c0e2c0157000d0055c006c0157056f0055c1844015706090055c160c015706210055c0dcc0157050f0055c0214015705690055c1594015700a70055c0264015704ff0055c0ffc0157055d0055c13f4015705530055c153c015705430055c15f40157053d0055c04a4015705990055c15dc015706a30055c02ac02ab079300aac055402df05e900b7c0ecc029101298362804a60d8601298154804a609a201298024804a609ea012981c7804a609c20129835a804a6094601298114804a6048e0129815d804a60472012982f2804a6021e012983bd804a60caa0096800dc00040037000d000dc0b2c003702a9000dc165400370597000dc006c025305770094c1ad4025300850094c0394025306a30094c15d4025307110094c02a4025300d30094c048c0253012d0094c0564025305eb0094c18b40291000d8165800360c5e000d81c6800360a02000d82b6800360716000d81c7800360552000d8341800360d16000d8346800360b2e000d82cc800360aea000d8288800360ade000d8310800360e22000d80548003601a6000d828780036010a000d804c800360bd6000d82f4800360bce000d809480036016e000d832680036004e000d808580036014a000d82fa80036051a000c8002c1dac000b02a90002c1344000b00490002c13d4000b038d0002c001402df016f00b9c0ff402e7042300b9c159402e7037300b9c143402e7058500b9c162c02e700a700b9c026402e7057300b9c021402e700e500b9c15dc02e706a300b9c1b1c02e700ab00b9c1e4c02e7015500b9c17a402e703b300a4405be000a016f83b5805be0552016f8268805be0092016f827a805be0c5e016f81c6805be0a02016f82b6805be0716016f81c7805be02de017382b7805ce0c2201738304805ce0b0601738310805ce06e601738287805ce010a017382b4805ce014e0173804c805ce09fe017382ae805ce09fa017382a9805ce0a9e017380b8805ce0b32017382bb805ce0d4601738363805ce0156017383c9805ce02aa017382f4805ce0766014880b8c012402e304f500b8c128c02e3022900b8c138c02e3029f00b8c1b6402e306ff00b8c1bec02b5016f82c8805be000a016f83b5805be0552016f8268805be0092016f827a805be0c5e016f81c5805be071a016f82ca805be0b2e016f82bb805be0d46016f8074805be02de017182ba805c6015201718339805c602e201738287805ce013201738055805ce0f26017380aa805ce017e017380a4805ce0c9a04ee80b8c138402e302a900b8c134402e3038d00b8c161402e3060d00b8c08ec02e3022900b8c034c02e304e300b8c092402e306fb011c405be0b22016f83b5805be0552016f8268805be0092016f827a805be0c5e016f81c5805be071a016f81c7805be02d6016f8053805be0a1a016f8287805be0ad2016f82c2805be09fe016f8212805be0aba016f8312805be09fa016f814f805be0db2016f837f805be0df6016f82a9805be0a9e015a80b5c164402d7076b00b5c0aa402d704d100b5c012402d704f500b5c18bc02d7038b00b5c0e3402d7016100b5c143c02d7009900b5c1b1c02d700ab00b5c1e4c02d7015500b5c02fc02d7014900b5c193402d705ff00b5c021402d703b302f4405860ed601618270805860552016182688058600920161827a805860716016181c680586071e016182c2805860c1a016182128058604760161811480586010a016183128058604920161814f805860db20161837f805860df60161815d8058602b6016182a7805860aa60161827e805860aba0161827f80586096601618286805860132016182f481e4a02b7054300adc140c02b7057d00adc1d4c02b7053d03bd4051e0aca014783bc8051e0806014781b98051e085a014783968051e0ade014782cb8051e091a014781148138a000b076b0002c0aa4000b04d10002c0124000b04f50002c0e2c000b000500a3c0ff4028f048100a3c15ac028f056500a3c13fc028f050d00a3c1574028f00a700a3c13f4029d0005831780016071a00058280800160ada000583b58001605520005826880016000a014780a38056e0b2a015b82cc8056e0b06015b811480102028f021700a3c1644028f076b00a3c0aa4028f04d100a3c0124028f04f500a3c0e34028f050100a3c0e2c028f014700adc165c02b7056f00adc184402b7060900adc188402b7037300adc143c02b7048700adc021402b7056900adc029c02b7009900adc13fc02b7055d00adc13f402b7014f00adc12bc02b702c500adc09bc02b7026100adc141c02b7057500adc014c02b700d302f94053e0aa6014f82a78053e0a86014f81538053e0d12014f83428053e0a0e014f830e8053e0012014f805681cf2028f021700a3c1dac028f02a900a3c1344028f004900a3c13d4028f038d00a3c1404028f038b00a3c0104028f022900a3c08b4028f058900a3c18d4028f008500a3c0394028f037300a3c143c028f056900a3c029c028f009900a3c13fc028f055d00a3c13f4028f00c700a3c0b14028f026f00a3c0984028f050700a3c15d4028f005300a3c034c0be500c7811e8031e059200c783298031e0e4200c783478031e058602588020c08f4008304e10020c085c008304e30020c0924008306cb0020c1bec008302bb0020c12bc00830261011c400160aca000583bc800160806000581b980016085a00058243800160e5a000582b7800160b2e000581148138a000700010001c18bc0007076b0001c0e2c0007038d0001c0aa40007041b0001c1084000704270001c1344000705010001c160c000700490001c13d4000700030002c0b2c000b00050020c0104018f06870063c1adc018f06bd0063c0494018f069f0063c0384018f009b0063c031c028f00e700a3c150c028f054f00a3c154c028f04fd00a3c1574028f04ff00a3c12cc028f037300a3c1614028f057300a3c1644028f03bd00a3c0ee40221) (ReplayFast.packedGroup 4 0x8cc0efc023303bb008cc0ee4023303a3008cc0e74023303bd008cc0b040233076b008cc0aa4023304d1008cc0124023304f5008cc0e2c0233038d008cc0e3c023302c9008cc0464027b032f009ec0c44027b058d009ec163c027b0357009ec10b4027b0487009ec100c027b04a1009ec1834027b00a7009ec0dcc027b0569009ec13fc027b055d009ec13f4027b0553009ec053c027b054f009ec12bc027b0279009ec150c027b026f009ec0984027b0255009ec0934027b057d009ec0d4c027b0575009ec1ce4027b0349009ec1444027b053d009ec1c4c027b063f009ec19c4027b06ad009ec166c027b012f009ec008c027b0467009ec04f402ab00450235404660776011981dc80466077a01198160804660552011982688046601560119815b8046604520119811680466045e0119821680466066201198194804660796011983bc80466065a0119833b804660cf60119825080466014e0119808c80556018e015580a18055604de0155813080556065601558199805560e26012e8055c08f4015704e30055c01040157072d0201400160ed6000581548001609a2000580248001609ea00058001800160002000581c680016000a00ab80558055607fa01558211805560aca015581b9805560a1a015582c2805560b1601558053805560132015582b9805560b1a01558042805560d6a01558341805560aea015582bb8055601a6015582f481e4a015700010055c000c0157))
def a14 : List (Nat × Nat) := [(1,0x3ac1ac0cf04e01680ac04d017808803a00c), (2,0x3901c00d606782700e407002d015809a02f011008003a00c), (6,0x8083fc1e40e407002700e407003301680ac04f026808003a00c), (13,0x74108083c81c80e004e01c80e005a02b013c09a02f011008003a00c), (32,0x4001fe0f107503a01c80db06a033c198070), (85,0x8003fc1e40f107503a01c80d606a033c198070), (99,0xff07d03e01e40f107303781ac0cf), (140,0xe8210007f83a81c80e006b033c0e6070033015809a02f011008003a00c), (148,0x15f82020f207883a81ce0e406a033c14409203801700a004d02500bc04000c), (163,0x2000f207503901b40d606a033c19207203801900b4056), (167,0x19201fe0bf030817009e02f011008003a00c), (173,0x5f808003f81e40ac051028012004f018008803a004), (176,0x74238184001fc0fd07903c41c80e006781fc0e006602e01680ac04d011008003a00c), (181,0x2000fe07e83c81e20e4070033c0fe07203801b80cc05c02d015809a03e011008003a00c), (184,0xbf010007f03c81e20e7072035019e0c9051008803a004)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d8024801f609ea007d8070801f6014e007d8025801f601ae007d81cb801f60576007d8369801f60592007d8000801f60006007d805c801f6077e007d81dc801f60746007d81ce801f6077a007d80aa801f60136007d834f801f60716007d8285801f606e2007d82b0801f606de007d82ac801f60aa2007d82a5801f6071a007d81c7801f60c6a007d8306801f6084a007d80e5801f6047e007d82b9801f60222007d80b7801f607fe007d810b801f604c2007d8257801f60b46007d813f801f60e46007d8153801f60d96007d8366801f60cc2007d8364801f60d12007d8342801f60b5e007d8126801f6036e007d82d9801f604e6007d8297801f60a22007d828c801f6081a007d8295801f60b82007d8294801f6015a007d82a1801f60a9e007d82ad801f60aaa007d8356801f60e26007d831f801f60046007d8340801f60b92007d8010801f600fa00c182e5803060c5200c1824c803060bae00c181bd8119a015b009b0056c0384015b069f0056c0e3c015b057d0056c1874015b053d0056c0024015b00ad0060c07dc0183059b0060c0304018700c303a6405be000a016f8369805be0a72016f83b5805be0552016f8268805be0092016f827a805be01c2016f8001805be071a016f8000805be02aa016f831a805be047e016f82d8805be0a62016f805c805be0772016f804d805be077a016f834f805be0746016f8306805be0ae6016f8088805be0396016f8212805be014e016f8025805be01ae016f806c805be072e016f815d805be077e016f81c5805be071e016f82b5805be0806016f8106805be00e2016f827f805be07ae016f81e1805be078e016f81ea805be07b2016f8396805be0602016f82dd805be04c6016f82ae805be07ea016f82df805be0dc6016f8181805be09fa016f82e2805be0e26016f831f805be0d4a016f8011805be0aa6016f80a7805be0ba2016f8010805be0a9e016f8249805be092a016f82a1805be0436016f80ce805be0db6016f82be805be0982016f8169805be0a7a016f82ed805be0efe016f829d805be06f605d4805cc05540173062f005cc1dac017302a9005cc134401730049005cc13d40173013d005cc026c017300e1005cc1a7c017302bf005cc0e2c0173038d005cc0e3c01730591005cc02e402df059500b7c15dc02df06a300b7c1b5402df00bf00b7c143402df050f00b7c15a402df056500b7c18d402df060d00b7c13fc02df03ff00b7c109402df00d100b7c157402df00ef00b7c13f402df00f500b7c03fc02df015700b7c03f402df055300b7c043c02df065100b7c153c02df054300b7c140c02df057d00b7c14f402df077b00b7c137402df065500b7c025c02df06db00b7c187402df000900b7c02c402df04c900b7c0edc029100bf804d802fe01c200bf81c5802fe071a00bf8053802fe009600bf83c9802fe01a200bf805f805be0c9a05fe80aac1dac02ab02a900aac134402ab004900aac13d402ab00e100aac0e3402ab03fd00aac108c02ab056500aac0dcc02ab050d00aac162c02ab00a700aac03440095013d8070804f6071a013d8280804f60ade013d8310804f60a1e013d8068804f6014e004a805cc16440173076b005cc0aa4017304d1005cc0124017304f5005cc026c017300e1005cc1a7c017302bf005cc18bc0173038b005cc0e340173038f005cc1654017300b9009ec1434027b050f009ec15a4027b0565009ec1834027b0635009ec13fc027b03ff009ec085c027b0085009ec0344027b0425009ec08fc027b055d009ec13f4027b0553009ec153c027b0543009ec15f4027b053d009ec0464027b075b009ec03bc027b00a9009ec03d4027b00fd009ec15d4027b010f009ec1944027b0261009ec1dec027b0503009ec12bc027b04dd009ec1954027b06cd004b40466059201198337804660da2011982ba804660a220119813080466049a027e805cc16440173076b005cc0aa4017304d1005cc0124017304f5005cc026c017300e1005cc1a7c017302bf005cc18bc0173038d005cc14040173038b005cc029c0173004b005cc1b4c017300d1005cc04cc017305ff005cc16240173060d005cc0a2c0173023f005cc0dcc01730403005cc128401730569005cc0984017304ff005cc12bc0173055d005cc13f4029d000583b5800160552000582688001600920005827a800160c5e000581c6800160a020005800180016000200058002802e6074600b98310802e6023200b9804c802e60172013d81ab804f601b60366805cc1b14017306c3005cc0b2c017303b9005cc0ef4017302a9005cc134401730049005cc13d4017306b5005cc02e4027b035b009ec0d74027b0711009ec02a4027b06a3009ec1314027b01590097402e609c200b981dc802e6077a00b98160802e6055200b98268802e6009200b9827a802e6014e00b9806d802e6066a00b98248802e606da00b98216802e6094600b98388802e6045200b98097802e6048e00b9809a802e6057600b9811c802e6021e0130804cc1b14013306bf004cc0b2c013303b9004cc0ef4013302c1004cc1a0c0133068b004cc0cbc01330311004cc163c01330357004cc15d4013300a7004cc026401730711005cc04bc01730135005cc04dc0173013f005cc043c0173002b005cc02e4027b02e3009ec0a44027b00ad009ec1954027b02d1019340466071a0119828080466074601198310804660ed6011981548046609a2011980248046609ea0119808c804f6027a015581ab8055601b60366809ec0b04027b076b009ec0aa4027b04d1009ec0124027b04f5009ec0e2c027b038f009ec04f402ab037300aac143c02ab056900aac13fc02ab055d00aac13f402ab055300aac153c02ab00db00aac0cd402ab017102164036e0d8e00da809ec0eec027b03a3009ec0b04027b02a9009ec1344027b0049009ec13d4027b038d009ec1834027b0635009ec15cc027b0229009ec08ec027b0577009ec138c027b00e9009ec0a7c027b06d9009ec1bfc027b06fb009ec0164027b033b009ec1d4c05bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6f827f801be07fe006f810b801be0aba006f827e801be0aa6006f80a7801be0a9e006f82a1801be0a06006f8060801be084a006f80e5801be047e006f82be801be015a006f813c801be095e006f829e801be0526006f8040801be093e006f812a801be049a006f820b801be04de006f8130801be0b36006f80f4801be033a006f839c801be0696006f82bc801be0952006f826e801be051e006f8356801be05ca006f8037801ce00e604648060c085c018303ff0060c1dac018302a90060c1344018300490060c13d40183042d0060c0ccc018302610060c1b8c018304af0060c09cc018300890060c1134018301e30060c1044018302930060c1b6405a1007d8002801f60ed6007d8154801f609a2) (ReplayFast.packedGroup 2 0x1be0592006f8000801be0006006f8002801be0172006f81df801be0776006f81ce801be02aa006f8317801be0ed6006f8154801be09a2006f8024801be09ea006f809e801be0ae2006f804d801be01c2006f834f801be0716006f81c7801be014e006f8025801be0576006f806c801be01ae006f803e801be06e6006f82b4801be0aca))))
def a15 : List (Nat × Nat) := [(2,0x1c80e006b033c13807002d015809a02f011008003a00c), (55,0x8003fc1c80e006b033c13806102d015809a02f011008003a00c), (76,0x1d042020ff070035019e09c03981c009e04d017808003a00c), (86,0x5d00510278124071030813c09a02f011008003a012), (92,0x10007503901c00d606781c80e206602d015809a02f011008003a00c), (95,0x33c0fe07203881980c205a02b013c09a02f011008003a00c), (109,0x3f81cc0c204f02680bc04001d), (140,0x76b08003fc1dc0e706f036c102071), (158,0x74037683901c00cf038819809e04d017808003a00c), (170,0x3cc1d40e4070035819e07103301680ac04d017808003a00c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x790010c0d84004302090010c0444004300550010c1c44004300d70010c0384004301370010c04fc004305eb0010c00ac004306450010c07540043037f0010c0a44004302050010c0e440043026f0010c02d4004303510010c00840165007981ff801e6086600798218801e6083a00798163801e604c200798348801e600c600798307801e606a200798364801e60dae00798208801e60c7e00798010801e6064a0079822f80b4200eb00a7003ac10cc00eb0431003ac0e3c00eb0463003ac008c00eb06e9003ac1bfc00eb06fb003ac0b8400eb0503003ac028400eb075f003ac1c5400eb0135003ac01cc00eb02c70031401ce0772007381de801ce06c200738338804ba00df04190037c160c00df00a70037c0ffc00df04330037c10c400df041d0037c164400df05950037c162400df00570037c0afc00df069f0037c027c00df06d30037c037400df00d10037c1d6c00df00ef0037c0ed400df00fd0037c1c9c00df06510037c15d400df05030037c1b8c00c5005781c78015e08c6005780118015e0dfe0057837d8015e0ef6005782818015e0142005783b18015e0ca2005782cd8015e00ae075e8022c0a74008b06a30022c038c0955002382318008e0c36002380f581862000b00030002c0004000b076b0002c0aa4000b04d10002c0124000b04f50002c00140047069f0011c03840047009b0011c0554004700230022c0b2c008b06bf0022c1b14008b00450037c01b400df03bd0037c0ee400df03bb0037c01bc00e705730039c044400e7068b0039c016400e7030b0039c0cb40229006f81ce801be0ed6006f8154801be09a2006f8024801be09ea006f8317801be071a006f8280801be0716006f8300801be0c1a006f81b9801be0a1e006f82b4801be0aca006f8053801be09fe006f81ff801be0aba006f827e801be0aa6006f82a7801be0a86006f8056801be0526006f8040801be05a2006f8273801be0522006f831f8141a00db062f0036c1dac00db02a90036c134400db00490036c13d400db013d0036c03dc0b29004583b5801160552004582688011600920045827a80116013600458070801160d3e0045815f801160c5e004581c580116071a004581c780116010a00458068801160eb60045807780116014e0045807a8011601fa00458286801160a1e00458087801160ca2004582b4801160aca0045831a8011609fe004581ff80116084a004582ae8011609fa004582a9801160a9e004582a1801160a06004582be801160a7a004583bd8011609ba0045832a8025a0047076b0011c0aa4004704d10011c0124004704f50011c00140047009b0011c03840047069f0011c000c004700010011c0e2c0047038f0011c02e40047039d0011c01bc004700230022c1434008b030b0022c0cb4008b035d0022c15a4008b06a30022c1b54008b04c50022c13fc008b01510022c0534008b01530022c055c008b055d0022c043c008b074f0022c13f4008b02df0022c0cec008b05530022c1374008b06550022c153c008b00970022c150c008b06db0022c15f4008b03230022c14f4008b00090022c02c4008b059b03a64008e0172002381df8008e0776002381ce8008e02aa002383178008e0ed6002381548008e09a2002380248008e09ea0023809e8008e0ae20023804d8008e01c20023834f8008e0716002381c68008e071e002380538008e00960023806d8008e0da60023815d8008e072e0023806c8008e01ae0023819a8008e0922002382788008e0682002381b68008e085a002382018008e09fe002383718008e0aba002380318008e09fa002382a98008e0a9e002382a18008e0afa002380568008e0a7a002381498008e094a002380408008e0b36002382548008e0b4a0023828b8008e0046004580ee80116086e004580ec801160b4e0045829a801160a6200458022801b6081e006d820b801b604d2006d82dd801b60c2e006d8005801b60bb6006d8389801b60d96006d8366801b60d9e006d82e9801b60b96006d82da801b6036e006d82e3801b60b86051a8022c1694008b05170022c0db4008b00630022c1244008b03350022c0efc008b03bb0022c0ef4008b02730022c16a4008b04110022c14bc008b052b0022c176c008b05d30022c002c008b06cb0022c1b34008b069b0022c1b3c008b05b50022c0d54008b01b70022c146c008b07130022c170c008b05cb02e34002e0526000b80ce8002e0342000b80c48002e0db6000b82cf8002e05ce000b82328002e00da000b805e8002e001600b68011c0124004704f50011c0e74004704910011c0cd4004705530011c153c004705430011c15f40047053d0011c166c004704a90011c0204004704a50011c0a4c0047036d0011c018c004701cb0011c1b4c004700e10011c1a7c004702bf0011c01cc004702730011c1054004701e90011c185c004704dd0011c0fb4004707130011c1a940047063f0011c0b9c004700230022c1194008b04670022c01e4008b005f0022c02f4008b00f50022c1a04008b04e50022c02dc008b00ed0022c044c008b02970022c011400eb057b003ac089c00eb025301a6401ce066a00738248801ce010200738252801ce052600738206801ce0822007380f4801ce09ba00738173801ce08ca0073802f801ce00da0073805e801ce016e00738005801ce06420073836f801ce05a2007380d1801ce054e00738367801ce030200738272801ce069a00738022813ea00df00010037c000c00df00050037c02e400df03bf0037c0ee400df03a30037c0ef400df01550037c1dac00df02a90037c134400df00490037c13d400df009b0037c038400df069f0037c18bc00df038d0037c0b2400df006f0039c143400e7050f0039c0c2c00e7032d0039c159400e706350039c183400e704a10039c121c00e705730039c046400e701110039c098400e704af0039c09fc00e707230039c0a9c00e706890039c1a1400e7024d0039c0d1c00e7034f0039c0c8c00e703590039c1ab400e707130039c008400e706810039c01fc00e9) (ReplayFast.packedGroup 3 0x5750015c15dc005707110015c034c005701230015c1a8c005700e30015c04b4005701590015c04dc005701490015c00ac00df00af0037c0a4400df061d0037c117c05a10021822c800860966002181b98008606ea002182868008607fe002182198008608620021820c8008600de002181de80086073a002181d1800860772002181dd800860b36002182c4800860ae60021803a800860d3e0021804f800860da600218010801e60aee00798351801e601be007980a5801e60222007980ab801e6058e007983a4801e600c60079837180cf2004304590010c12cc0043050d0010c1b4c0043009f0010c1a7c004303b90010c0e8c004303bd0010c029c0043076b0010c0aa4004302c90010c085c0043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b82a1800ae0832002b82c1800ae014e002b820f800ae083a002b82c8800ae0b2a002b82c4800ae0056006f8231801be0d3e006f804f801be01ba006f8068801be0096006f8077801be09ea006f807e801be059e006f8166801be0ca2006f80e8801be08aa04ce8015c1b14005706bf0015c0b2c005700a70015c1074005706b50015c1a0c0057) (ReplayFast.packedGroup 0 0xae0d82002b8361800ae0596))))
def a16 : List (Nat × Nat) := [(2,0xe4070035819e09c02d015809a02f011008003a00c), (5,0xed25a607f03f41ea0e006f02f813e09a04702000fc07303081700a0030010007401c00c), (16,0x5f82bf04001d40e5070036c19e09c03301680ac04d017808003a00c), (17,0x100072833c160070), (21,0xe2e5f808083a81ca0d40678270124072033018409a02f011008003a00c), (34,0xaa812e03f81ac06002f01680a401c004), (43,0xbf057e080039419e09203801ac0c204d017808003a00c), (54,0x10107903901c00cf03901c40d406602d015809a02f011008003a00c), (57,0x5f01f80e503981840b803c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49004ec13d4013b009b004ec0384013b069f004ec0afc013b029d004ec0e2c013b038d004ec0e3c013b056b004ec1594013b0779004ec100c013b04ff004ec0dcc013b042d004ec0f0c013b03c7004ec1574013b056f004ec1834013b01cb004ec13f4013b0595004ec0214013b00d1004ec154c013b03f5004ec153c013b0543004ec15f4013b053d004ec019c013b009d0059c1244016706a30059c1b54016704bd0059c1d6c016700ef0059c0edc016702af0059c03d4016701570059c05240167010f0059c0ac40167073703bd4027609be009d81548027609a2009d814e802760426009d82438027603d2009d803f80276055e009d838d802760e6e009d834a805d200ff0049003fc13d400ff009b003fc038400ff069f003fc0afc00ff038f003fc1d9c00ff075b003fc1dec00ff06d1003fc1cd400ff01fd02884014e0ed6005381548014e09a2005380248014e09ea005383178014e071a005382808014e0ada005380028014e09be005381598014e0006005380008014e07160053803f8014e07fa005381ff8014e041e005380528014e084a0053802980276015e009d82cb802760b32009d82b7802760c12009d8310802760aee009d81b980276010a009d8351802760ad2009d827f802760aba009d827e802760aa6009d82a7802760a86009d82be802760a7a009d801d8027609b6009d830580276055e009d82ba802760e22009d8069802760246007c801dc1a8c007702b3001dc1dac0077038b001dc0e3c00770693001dc1d5c0077077b001dc0024007700b1001dc043c0077009d001dc192c0077003b0059c166c016703830309402be084a00af826f802be09a200af8159802be094600af8114802be09c600af8124802be0db200af837d802be057600af8305808e200a7076b0029c0aa400a704d10029c072c00a704250029c083c00a703fd0029c012400a704f50029c15b400a704df0029c0e2c00a7038d0029c0e3c00a704870029c029c00a705970029c166400a7056f0029c182400a706210029c0dcc00a700850029c15a400a704ff0029c157400a704fd0029c154c00a7054f0029c150c00a7057d0029c14f400a700ab0029c15d400a707110029c02a400a700d30029c014c015f04150057c103c015f01e90057c1cdc015f02870057c1dec015f009d03b34014e0aea005381648014e04fe005382578014e049a005383448014e0a22005382838014e0cea00538029802be024e00af82f7804b2009f00850027c013c015f06510057c01e4015f05f10057c0a9c015f02c50257402ae07fe00ab81fe802ae056600ab8305802ae04c200ab8366812ba014f04d10053c08a4015500a581fe802960b2200a581078029607fe00a583b580296055200a5826880296009200a5827a8029609be00a58159802960b0600a582c4802960b2e00a582ca80296010a00a5807280296013e00a582bb802960d4600a580508029609b600a5830580296055e00a582ba802960e2200a58069802960246007c8050c1dac0143038b0050c0e34014306350050c0dcc014305690050c13fc0143055d0050c13f4014305530050c153c0143042d0050c0f6c014303df0050c0f24014302a90050c1b5c014306d90050c1a4c014301970050c134c0143066d0050c1d64014301b302814027e041e009f81fe8027e09be009f82688027e0566009f80558027e07de009f81168027e044a009f82078031a00ff076b003fc0aa400ff04d1003fc012400ff04f5003fc0e2c00ff038d003fc15ac00ff0565003fc1de400ff0147003fc13fc00ff0373003fc111400ff0447003fc100400ff0443003fc108c00ff055d003fc18cc00ff058b003fc13f400ff0573003fc163400ff0085003fc039400ff0553003fc153c00ff0543003fc15f400ff053d003fc008400ff0577003fc1a8c00ff0079003fc140c00ff0075003fc15d400ff0711003fc02a400ff00d3003fc048c00fb0673003ec0aa400fb012d003ec17ac00fb0159003ec18b4029100798072801e6053a007981c7801e60ec600798328801e60b3600798034801e60952071c803ac08dc00eb06e3023a401be0536006f838a801be01aa006f802781972004302c90010c084c0043023d013f40016000600058317800160ed6000581c580016071a000581c78001605520005800280086052a00218335800860d520021837c800860dee00218286800860a1e002182b4800860aca0021822c8008609fe002181fe8008607fe00218268800860c6a002182ae80086084a0021827e800860aa6002182a7800860a86002182be800860c3a0021829e800860b3e00218040800860ef6002180af8008609ba0021804b8008602f20021816e800860d96003c8002c000c000b038b0002c1dac000b050b0002c0dc4000b00010002c0014004304190010c107c004304590010c114c004307a10010c15ac004304b30010c13f40043053d0010c0ffc004303730010c1434004305530010c0dd40043054f0010c150c004300210037c0b2c00df06c30037c1b0400df002b0037c0ef400df039d0037c0e8c00df03bb0037c166c00df05890037c15cc00df006f003ac118c00eb069f003ac027c00eb0027003ac15dc00eb06a3003ac037c00eb00db003ac052c00eb04f5003ac055c00eb02cf003ac0b3400eb0749003ac074400eb045502674009e08c60027804f8009e0d3e002781dc8009e077a002783338009e0d8a002781658009e014e002781c78009e0d16002783468009e06c20027802a8009e06be002783888009e01ae0027809a8009e026e0027809f8009e0282002783af8009e004e0075805b801d601d6007583bd801d6051a00758156801d6014a00758067801d606360075819c801d602ba018c8037c1b1400df06bf0037c0b2c00df00a70037c0ffc00df041f0037c107400df06b50037c1a0c00df03610037c15dc00df07110037c1a8c00df00db0037c01cc00df04f50037c056400df02cf0037c0b3400df04bf0037c074400df00af0037c133c00df03250037c117c0079) (ReplayFast.packedGroup 3 0x54f0027c150c009f057d0027c14f4009f004f0061c140c018700c10061c043c018700f50061c1794018700ef0061c0abc018700a90061c1b44018702250061c07f40af100c183bd803060caa00c183498025a017b02bf005ec0464017b0575005ec02a40eb500b9815f802e60c4200b98099802e602320594805bc1644016f009b005bc0afc016f02a9005bc10b4016f0583005bc1624016f0595005bc0214016f00d1005bc02d4016f0575005bc02a4016f066f03ad402d607b600b581ef802d6079200b581ff802d6056600b58163802d60c1600b58103802d604c200b5836b802d60db200b58349802d604e600b58269802d608fa00b3814d806ca013b0591004ec1dac013b02a9004ec1344013b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5010027c15b4009f05930027c1dac009f02a90027c1344009f00490027c13d4009f009b0027c0384009f069f0027c0afc009f04df0027c0acc009f038b0027c0e3c009f00b70027c1094009f023f0027c02ac009f00b90027c0214009f00d10027c02f4009f05950027c15bc009f03730027c15a4009f04ff0027c1574009f04fd0027c154c009f) (ReplayFast.packedGroup 1 0x27c0014009f00010027c000c009f00530027c0274009f020f0027c0ffc009f062f0027c0e34009f))))
def a17 : List (Nat × Nat) := [(2,0x3801ac0cf04e01680ac04d017808803a00c), (16,0x4001fe0fa07b03c41c20cf), (19,0x3b595f8aa810107f83c01ca0e004e01cc0c204d017808003a00c), (29,0x1c08afc0e105082480fe06e02d015809e04d017808804000c), (39,0x8003fc1e40e406b033c13807202d015809a02f011008003a00c), (41,0x4001c80d606782700e407002d015809a02f011008003a00c), (55,0xd605c028013409403001780b403a00c), (58,0x2000fd07d03d01e20ad), (60,0x15f812406b027813407c02f016808003a00c), (62,0x1fc0fc03f81f40f406e036017009e04d02500f807800c), (63,0x3b595f82000e106f033c192071036017009a04a017808001c00c), (78,0x2000f207503901c20da06b033c0e407103301680ac04d017808804000c), (79,0x10007f83c41d40e607203841b60d606a033c198070), (80,0x2000fe07903a81cc0e4070835814209c03f81c80ac04f02680bc03a00c), (82,0xe2e10007503981c80e106d835819e09c03901c00cc05602680bc03a00c), (83,0x8003fc1e40f1075039c1c80d606a033c198070), (85,0x10007f83f41dc0e407083781b60d0), (87,0x10007903c41d40e707203841bc0d40678330124070), (89,0x1780b005682a814808c), (90,0x4001fe0fd07903c01d40e407083781b60d0066028c13800c), (91,0x71708003fc1e40ea07303901c20de06d834013807203881b80cc04f02680c003a00c), (96,0xafc0e1068033c1920ad0510248020004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a9005ec1344017b0049005ec13d4017b009b005ec0afc017b02b3005ec0e2c017b00ef005ec0e6c017b00bd0061c1b34018707570061c12bc018707290061c09bc0a0d00bd8109802f6077600bd81dc802f6058200bd826f802f6056600bd838d802f6043e00bd8275802f6055a00bd80ff802f606d200bd818f802f60d560116805cc04640221005b83b58016e0002005b80018016e000a005b83178016e071a005b82808016e09be005b80128016e009e005b834f8016e0552005b82688016e0092005b827a8016e01c2005b804d8016e0426005b80438016e047e005b80e58016e084a005b81dc8016e0746005b81de8016e0582005b81c58016e071e005b82b58016e0aca005b82018016e09fe005b81b98016e0aba005b83068016e09fa005b82b98016e0aa6005b82a78016e0a86005b82be8016e0a7a005b80338016e013e005b83688016e00b60110804fc0b24013f0313004fc08ac013f024d004fc07f4013f0279004fc198404b9005b81098016e016a005b82498016e0d42005b81e38016e0786005b80248016e09ea005b804d8016e01c2005b834f8016e057e005b81dd8016e0772005b814e8016e0552005b804f8016e01de005b81cb8016e0736005b806c8016e07ea005b81808016e03d2005b83718016e02ea005b83498016e0e6a005b81568016e03fe005b80fe8016e05d6005b82888016e0d56005b808b8016e023e005b808e8016e00b600b98394802e6053200b98283802e60d1200ca805ac0f54016b03d7005ac1a54016b0685025d4027e0776009f81dc8027e0092009f827a8027e01ea009f80908027e021e009f81698027e0e6a009f81568027e03fe009f80fe8027e05d6009f82888027e0d5601168043c0afc010f03b90043c0e8c010f03bd0043c0b04010f02a90043c10b4010f05890043c1de4010f00b50043c15cc010f03330043c19bc0221004f83178013e071a004f82808013e0746004f83108013e0582004f83b58013e0552004f82688013e0092004f827a8013e09be004f81598013e009e008780438027e013a009f82568027e015e009f82c68027e0b1e009f81b38027e0c1a009f80748027e028a009f80a68027e021e009f81718027e0d26009f839b8027e0c16009f82758027e0e660124804ec1094013b02c1004ec1cb4013b0311004ec128c013b0229023d4021e0746008781608021e0ed6008781548021e09a2008780248021e09ea0087826f8021e0c5e008781c68021e0a02008782168021e0c6a008782c48021e0796008781978021e066a008782b98021e095a008780748021e028a008780a68021e021e008780d48021e0d260087837f8021a009f03b90027c0ef4009f02c10027c0aa4009f04d10027c0124009f04f50027c137c009f02c90027c084c009f004f004ec1094013b01cb004ec08fc013b00a7004ec0c44013b0403004ec02ac013b0365004ec1c44013b00a9004ec014c013b02e3004ec043c013b0135004ec04bc013b0675004ec0d8c013b022b004ec0934013b01fd004ec09e4013b0661012e4014e0caa0053839b8014e081a01e88027c0b04009f042d0027c1de4009f009f0197400960ed6002581548009609a2002580248009609ea002580028009609be00258001800960002002581c580096071a002581c78009600a60025815f800960d3e00258070800960136002580128013e07fa004f82008013e0846004f82158013e0ad6004f82b28013e09fe004f81b98013e0aba004f82c28013e0b16004f827e8013e0ae6004f80428013e01a2004f82a98013e0a9e004f82a18013e0afa004f829e8013e009e009d82bb802760d46009d836a8027600f2009d8077802760a06009d807a80276021e00c08027c154c009f054f0027c150c009f02a90027c1344009f00490027c13d4009f04810027c1b34009f06890027c1a14009f071b0027c141c009f061d0027c0abc009f05e70394400960ed6002581548009609a2002580248009609ea002580298009601c20025831780096071a00258280800960ada002580028009609be00258001800960716002582858009606e2002582b08009606de002582ac800960aa2002582a5800960002002582c980096013a002581ff80096041e002580278009601720025821280096017a002580428009601a2002580128030e0b2a00c382b78030e06e600c382b48030e09fe00c382ae8030e09fa00c382a98030e0a9e00c382a18030e0afa00c3829e8030e018600df806a8037e055e00df80548037e09b600df801d8144a01ab00d1006ac012401ab04f5006ac021401ab009b006ac038401ab069f006ac0afc01ab038f006ac0aa401ab05e5006ac1d6c01ab006f006ac043c01ab066f006ac1b5401ab00c101a14030e07fe00c3804d8030e01c200c3834f8030e057e00c383b58030e055200c382688030e056600c381c78030e0c1600c381038030e0d2600c3801d8030e044a00c383bd8030e03fa00c380878030e0af600c3807a8030e0da200ee8012c15fc004b02a90012c1344004b00490012c13d4004b009b0012c0384004b069f0012c0afc004b04df0012c0acc004b038f0012c15dc004b06a30012c1b54004b075b0012c03bc004b02af0012c03ec004b01050012c03d4004b04db0012c1cdc004b02250012c043c004b06950012c1a5c004b01fd0012c1dec004b05a10012c1444004b053d0012c1aac004b05810012c1a04004b00090012c02c4004b0025001a402f60b2200bd804d802f601c200bd834f802f6057e00bd8317802f6071a00bd8280802f6056600bd83b5802f6071600bd8310802f60c1a00bd82ca802f606e600bd82bb802f60ad200bd836a802f609fe00bd8099802f60aba00bd8305802f609fa00bd801d802f60aa600bd829e802f60a9e00bd82a1815f201730591005cc1dac017302a9005cc134401730049005cc13d40173009b005cc03840173069f005cc0afc01730583005cc162401730595005cc0214017300d1005cc15dc017306d5005cc02840173075b005cc0abc09b5) (ReplayFast.packedGroup 3 0x2f8002800be004a002f8027800be0136002f8070800be0d3e002f8317800be071a002f8280800be0746002f8310800be0ae2002f81dc800be073a002f81de800be09be002f81c5800be071e002f8109800be010e002f8212800be0396002f811f800be00b6002f81ff800be0156002f8029800be0172002f82b9800be0c1a002f81b9800be0ad2002f827f800be0aba002f827e800be0aa6002f82a7800be0a86002f82be800be0a7a002f82cd800be0ef6002f8254800be021e002f80178017e00be00bd807a802f6023600bd809a802f6008600bd805e8030e0dda00c383688030e09ca00c382bc8030e052e00c381158030e049a0226805ec1dac017b04df005ec084c017b00ab005ec0ffc017b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3c70004c12440013055d0004c1a8c0013008d0004c13f4001301510004c0534001301530004c154c0013010f0004c153c001302d30004c150c001300f10004c15f4001302930004c0024003f00b1000fc14f4003f0747000fc00d4003f0033000fc007c00b70379029d400be0ed6002f8154800be09a2002f8024800be09ea002f8000800be0006) (ReplayFast.packedGroup 1 0x4c03840013069f0004c0eec001303bd0004c0b040013076b0004c0e2c0013038f0004c15ac001307790004c100c001304ff0004c0f0c0013))))
def a18 : List (Nat × Nat) := [(4,0x10007f03841b40d606781cc0e205a02b013c09a02f011008003a00c), (18,0x2000e406b033c13807202d015809a02f011008003a00c), (23,0x2000ff072035819e09c02d015809a02f011008003a00c), (39,0x10007503901c20d606781cc0e006602d015809a02f011008003a00c), (41,0x4001dc0e106f036c1a00cf0630288124091), (78,0x10007383901a00cf064824c0e6070), (79,0x2000ff077039c1c20de064824c0f0073), (90,0xff070837813e093), (92,0x3b584001fe0fc077039c1bc0db03d01d00e206e028013406001d), (106,0x57e07f03f01c20d0067832414409203881ac0b804d017808003a00c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2981c6800a60c42002982ff800a60b2a002981c0800a6070a002982ba800a601520029806b800a60052005f807c803ba00b7009b002dc1dac00b7038d002dc159400b70403002dc0dcc00b70423002dc162c00b70633002dc021400b700d1002dc15cc00b7075b002dc02a40ae9002f8004800be0df2002f8354800be0cd6002f837a800be052a002f83b5800be0552002f8268800be0092002f827a800be000a002f826f800be0c5e002f81c6800be0a02002f8159800be0006002f81c5800be0a16002f81b8800be0ac2002f81b7800be0ab2002f82a8800be0a96002f8000800be071e002f80178016e057e005b80708016e009e005b81fe8016e07fe005b81078016e0c16005b826d8016e043e005b82068016e09d6005b81f88016e07ce005b80ff8016e0b3e005b802d8017e08ee005f82bf8017e0b02005f82d08017e0102005f83bd8017e0e76005f8365805e200b7020f002dc0ffc00b703fd002dc02dc00b70425002dc08fc00b70581002dc020403d1004f81598013e0ad6004f83bc8013e09fe004f82ae8013e09fa004f82a98013e0a9e004f82a18013e0afa004f830e8013e0b3e004f810a8013e03fe021e8017c0024005f06a90017c19ac005f06ef0017c0a54005f076b0017c0aa4005f04d10017c0124005f04f50017c0014005f04df0017c18bc005f038d0017c1404005f02b30017c000c005f00010017c00bc009f03fd0027c0ffc009f020f0027c0294009f00af0027c182c009f021f0027c1094009f01cb0027c0094009f01ff0027c121c009f0053016a400be0ed6002f8154800be09a2002f81c5800be071a002f82b5800be0aca002f83bc800be028e002f827f800be06e6002f8200800be0846002f82ae800be003e002f80d4800be09fa002f832a800be0dfe002f82a9800be02f2002f82a7800be02be002f82a1800be0afa059e8004c1dac001302a90004c1344001300490004c13d4001300050004c137c0013062f0004c0e34001305010004c000c001300010004c0e2c001300090017c0b2c005f06bf0017c1b0c005f06c50017c1a1c005f06b70017c1aec005f06bd0017c00bc009f02c10027c0ef4009f039d0027c0e8c009f03b90027c0eec009f04770027c1884009f01250027c1a7c009f00e10027c026c009f01110027c15cc009f060d0027c0dcc009f05690027c1594009f04ff0027c0ffc009f055d0027c13f4009f05530027c153c009f05430027c15f4009f053d0027c166c009f013b0027c043c009f01350027c0534009f008d0048400be0ed6002f8154800be09a2002f8024800be09ea002f826f800be0c5e002f81c6800be0a02002f81c5800be071e002f8012800be0d3e002f8070800be0136002f80178013e07fa004f81ff8013e08ee004f801a8013e010a004f80688013e0eb6004f80778013e0152004f807a8013e01fa004f82ba8013e021e004f83288013e0b2a004f82b78013e06e6004f82b48013e09fe004f82ae8013e09fa004f82a98013e0a9e004f82a18013e0a06004f82be8013e0a7a00c0801ac04cc0c41002f83b5800be0552002f8268800be0092002f827a800be004a002f804d800be01c2002f834f800be09be002f81c5800be071a002f82b5800be0aca002f83bc800be09fe002f81b9800be0aba002f82b7800be09fa002f82a9800be0a9e002f82a1800be0afa002f829e800be005e00358200800d60846003582c5800d60c660035806a800d60ae600358054815d2005f076b0017c100c005f05950017c04cc005f04910017c15d4005f00a90017c048c0e4d0025831780096071a00258280800960ada0025800f8009606e6002582b28009607fa00258092800960b3200258304800960c42002582bb800960aea00258042800960d460025838880096015200258069800960246007c800fc1634003f056f000fc1614003f042302cb400260ed6000981548002609a2000980248002609ea000980028002609be0009831780026071a0009828080026056600098001800260716000982858002606e2000982b08002606de000982ac800260aa2000982a58002600020009801280026074600098310800260ae20009802780026005e000980048007e07fe001f81078007e003e00358212800d60afe0035829f800d60066003582b9800d60c1a003581b9800d60ad20035827f800d60aba0035827e800d60aa6003582a7800d6006a005b83378016e0daa005b83688016e06da005b82bd8016e040e005b80fe80892006b039d001ac0ffc006b0543001ac15f4006b053d001ac166c006b020f001ac1dac006b02a9001ac1344006b0049001ac13d4006b00e1001ac0eec006b03bd001ac0b04006b04df001ac00d400b7005b002fc043c00bf0135002fc053400bf008d00484016e0552005b82688016e0092005b827a8016e071e005b82548016e0a86005b82be8016e0a7a005b81078016e07fe005b804d8016e01c2005b834f8016e057e005b826f8016e0ef6005b80608016e0caa005b83498016e0e6e005b839a8016e05ba005b82818016e055e005b81f88016e01b2005b83ad8016e02f2005b80778016e0116005b83658016e01f6005b807f8016e0e9a003c801ac0ffc006b03bb001ac0ee4006b02c1001ac1dac006b02a9001ac1344006b02b3001ac182c006b0207001ac1a4c006b0697001ac00ec006b0225001ac0b9c006b0615001ac0ab4006b01fd001ac043c006b036b001ac046c006b06ab008b400ce013600338070800ce0d3e003381dd800ce0772003381ce800ce077a00338160800ce0566003381c7800ce0aee0033836a800ce011a00338088800ce02a2003380a6800ce02a600338305800ce021e00338349800ce0d2a003382ce800ce05ae00338254800ce0162074c800fc026c003f00e1000fc1a7c003f03bb000fc0ee4003f03a3000fc0ef4003f02c1000fc18bc003f038d000fc1404003f02b3000fc10b4003f0589000fc0cd4003f0573000fc1b54003f008d000fc0444003f014d000fc182c003f010f000fc1a4c0351) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4df0004c0124001304f50004c0024004b02950012c1bbc004b06f10012c1bcc004b06f50012c19ac004b06a90012c1be4004b00250017c0b04005f03bd0017c0e74005f03a30017c0ee4005f06210017c00bc00bf06bf002fc1b0c00bf0687002fc1adc00bf06bb002fc1af400bf0495002fc11dc00bf0125002fc100c00bf00e1002fc026c00bf0111002fc15cc00bf060d002fc0dcc00bf0569002fc13fc00bf055d002fc13f400bf0553002fc153c00bf0543002fc04ec00bf057d002fc14f40b35002f81dd800be0772002f81de800be0582002f8024800be09ea002f826f800be0566002f8027800be09e6002f81ff800be09b6002f810f800be0c16002f8157800be09d6002f8156800be03fe002f818f800be063a002f8097800be028601168012c0024004b06f90012c1aa4004b066b0012c1bd4004b06f10012c1bbc004b02950012c1dac004b02a90012c1344004b00490012c13d4004b00050012c137c004b062f0012c0e34004b05010012c0acc004b00030012c0e2c004b050b0012c0dc4004b05610012c0dbc004b05590012c1544004b054b0012c0004004b038f0012c00bc004b06bf0012c1a1c004b06b70012c1aec004b06bd0012c1254004b0025002fc038400bf009b002fc016c00bf03fd002fc083c00bf0477002fc15fc00bf0029002fc021400bf00d1002fc03bc00bf075b002fc03f400bf02af002fc02a400bf0651002fc088c00bf01ff002fc168400bf00c1018b400a60716) (ReplayFast.packedGroup 1 0x4c0014001300010004c18bc0013076b0004c0e2c0013038d0004c0aa4001304d10004c14040013))))
def a19 : List (Nat × Nat) := [(4,0x3901ac0cf04e01680ac04d017808803a00c), (15,0x1c0c1e00e403901c00cc064), (20,0x38b83f01e40f004e02000e407103701a80cc05a02b014009a03c018008803a00c), (25,0x76b2c004001fc0e407083781a009203981c409e04d017808003a00c), (26,0x1c5c1f80f207802000e407103701a80cc05a02b014009a030011008003a00c), (39,0x4001c20da06b03501a00cf06482800b405602a008803c018), (45,0x1f80f007503901b40d604902000e206e03301680ac04f02680c003a00c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x20f002ec14f400bb038f002ec1a7c00bb00dd002ec15d400bb0045002ec028c00bb077b002ec1cd400bb02ad002ec1cdc00bb0411002ec103c00bb0693002ec0ffc00bb0655002ec0e4c00bb02ab002ec19bc00bb00a9002ec1c4400bb02c9002ec034400bb02bf002ec154c00bb054f002ec150c00bb04d9002ec133c00bb005f002ec0edc00bb0127002ec141c00bb0689002ec09f400bb003d002ec0b0c00bb06a1002ec017400d305110034c080c00d302590034c1c5c00d30069003dc1c1400f70703003dc151c00f70503003dc033c00f70651003dc03f401e500698337801a60a9e00698083801a602f600698334801a602ba006980b3801a60dd6006982a3801a60a0600698282801a6019e0069808581cba00bb0553002ec153c00bb029d002ec080400bb025b002ec094400bb059f002ec155c00bb06af002ec1c7c00bb0681002ec151c00bb007b002ec1c1400bb01a7002ec0a5c00b9005f81428017e0152005f83888017e025a005f809c8017e0bde005f83288017e0532005f82818017e02ce01648022c19bc008b00a90022c0344008b02bf0022c1c9c008b03b503ad400be058e002f8103800be04c2075c8012c1164004b04310012c10bc004b041d0012c0e34004b038f0012c118c004b00230012c07c4004b02490012c0a7c004b06ff0012c1bf4004b06fb0012c08f4004b077b0012c151c004b05030012c13c4004b066b0012c1d8c004b06510012c166c004b00690012c12dc0089) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x66b0034c1be400d3077b0034c187400d306550034c1cdc00d307350034c1a140e75005f806e8017e0d3e005f815f8017e041e005f81ff8017e053a005f81c68017e071e005f82788017e0482005f802f801a60aea00698022801a605560069804d801a60146006983bd801a60caa0069839b801a6081a01e4802fc037400bf069f002fc083c00bf038f002fc0b1c00bf0207002fc018c00bf0737002fc1b8c00bf077b002fc140c00bf00a3002fc194400bf00fd03a44017601ba005d834f80176041e005d81ff801760a7a005d81c780176005e005d82ba80176008a005d8155801760146005d83bd801760caa005d839b8017600ba005f804d8017e081a005f827a8017e03ce005f80e880b3200bb) (ReplayFast.packedGroup 1 0xbb042f002ec107c00bb041d002ec0f8c00bb038f002ec164400bb0595002ec162400bb0025002ec017c00bb005d0034c0a5400d3))))
def a20 : List (Nat × Nat) := [(18,0x17e0afc100072838419e09203801ac0b405602680bc03a00c), (23,0x1fe0fd07a03b01c20db), (34,0x7d03881b80d605002680c003a00c), (46,0x1d04e2e6c532417e0ba05a62bf04001e80ec07503981ca0e106f036c1ac0d4067829012407203301680ac04d017808803a00c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1002 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1002 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1002 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1002 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1002 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1002 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1002 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1002 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1002 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1002 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1002 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1002 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1002 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1002 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1002 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1002 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1002 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1002 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1002 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1002 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1002 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1002 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1002 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1002 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1002 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1002 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1002 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1002 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1002 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1002 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1002 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1002 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1002 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1002 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1002 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1002 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1002 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1002 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1002 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1002 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1002 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1002 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1002 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1002 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1002 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1002 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1002 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1002 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1002 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1002 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1002 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1002 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1002 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1002 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1002 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1002 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1002 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1002 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1002 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1002 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1002 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1002 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1002 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1002 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1002 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1002 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1002 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1002 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1002 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1002 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1002 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1002 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1002 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 56, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1002 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4728) : outRef i%2≠0 → outRef i/2<1002 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he37_55 : i<3520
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
      · by_cases he46_50 : i<3200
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
            · have h := routePg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
        · by_cases he50_52 : i<3328
          · by_cases he50_51 : i<3264
            · have h := routePg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
            · have h := routePg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
          · by_cases he52_53 : i<3392
            · have h := routePg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
    · by_cases he55_64 : i<4096
      · by_cases he55_59 : i<3776
        · by_cases he55_57 : i<3648
          · by_cases he55_56 : i<3584
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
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
      · by_cases he64_69 : i<4416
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4728 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4728 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4728 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4728 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4728 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4728 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4728 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4728 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4728 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4728 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4728 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4728 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4728 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4728 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4728 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 42, newAt (960+i.val)<4728 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1002) : newAt i<4728 → wantedMask (newAt i)=get4 s21 i := by
  by_cases he0_8 : i<512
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
