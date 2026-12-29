import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x159c5c03cacf1d3c3cefd164cefc04ec4f504e84f413cc13913c84f103f859503ec59116400f8163cefb15bc0b013b00af139052401b451e14704f03be83180df40f403cc3750dd031d01880610c440a204c813004b412c037c0dd03680d903600a902b00a702980a501200450108041 else 0x1e4480b1f3078e3c50f02050077f0414104040c7cb04087ca1f24f133c040b502d80b41de40751e4807301c80711e2c78a3d14f393cb8f203c48f001bfc39d174039917346e90e705cc3ce0f113bfc5980e046ce0d6c5730d545720d506b00d5c5713cdcf103bf85280c802e815a02db) else (if page < 3 then 0x23ec8fc25b86bc1af46bf3db0f3e18fc63c18f863d187461e17505d317647f523e05751f147c33dacf163c10832223c8a1104c414105441c10788a20e843a50e8039f22587f122403600d9035f1f047bf0d888811ef82f50be02f30be82f41ee82f71fa07b63d94f5f3d34f3c3c54f03 else 0x2e00b8339f8e712bb4e6f3908e3e29a0e22360cdd43614dd737fcd693800d4d3530db134d4dd8345cdaa2f18bbd2ef0cf533ccb1b33c8ced34b8aaa33b0cea2aa0ce83394ce333885092f1cb102b08a9d1d4c7541d7cf593c647021c208a4243870625c06ef1bc06f23c606d21b54892)) else (if page < 6 then (if page < 5 then 0x38d4ec738dceef38e0ef038a0eba3aecee93820e093b9cea93788eac3b7493824d893224d493424ccd9a3ba8d8a363ce8e35b0d703a14d6f3a10ee334e8d3e39b0d3834f0e6b3b60c5c3180e82306cc1e39a4c193a8ce672f5cbd12f40e662f50e7d2f38e632f58e862f3ce652f48e7b else 0x22f08001ffc7fb1f607d61e987a31b786da1a8469917dc5f217a85e717805df16b05a9153cd9e194cce0138c9a926789912614973246c90f24208fd23d08e123408a9224c84920b07d51e687091bd46d61b0864f18d45dc167457d14bc4a30e9838c0d9432c0c08272051410702e4077) else (if page < 7 then 0x39e0e763b90ed93400cff3b68ed03b34bfb3a90e583344c51313cb1630b4c0e3030c082b40ac02968a5128d4a1b290059b1f4c905240452b14b479823c48ec14145040e287cf0ca8795220c794220087112ec1380e601350de03770dd835d0d480ab0c580e003780dc01bc04b3e58f91 else 0x25b4ef1367ce40391042e1d30a00248091e27bcdb7175424c248c2c532f89af0628df61b283ec24bc5600d00de73e4cb052754ccc276495a28442513e609693a24ec027c4a04279cdb825a0239009884227a06c7332492e32c8d28333cd6e1dd01201ad0c2a3338d3400049aa37149d4))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x12d04b112b485b212c01a161058214485100c3430b032c10f04400320210085034c0d003300cd00e003500d895d234c8d223604b812dc3930d2c87f3e507b51f98f8f3e406ad1b9cf8e1b98f8d177466c3e28f893e148c3231085e201c8081ed06ae19b85ba0aa02a921a4f8200c00ca else 0x11dc47011b411e0468119042811c0c1c50e21f872d1cb0b5d3b10e8129a8a422f80e4c2afcd403afcbdc3114a6e2c080052a18ae728ccd252a24b012c1858932c0d073568d03129cca337a4e0d3a3cca13084e10383873c31905191d14c02368cd7c3734be23014a2e28b4b6531244b5) else (if page < 11 then 0x105c966280844d125487b25d49d8263c9812de4439056805c022807c0a7004d32c499700fc79d05dc348175c92925f8506282844833a49ed25f4a0b2b98de4086c0921be4449031044f115c1ef081411807cc6a3087822316b41f10da0195061c07901fc0781dd409302540960630471 else 0x21807ef217087c2cc48c236c01fa183c8e32d2c25905482520c6c68b152415c359c93935f846505ec46f0118d552f04c160af442118301b407102f02eac5812f14c98053cafe1590ecb074c5381bdc7412f2053a20e0e2c1280cc3067c1fe07ec442170cef505cc96f05746230824412)) else (if page < 14 then (if page < 13 then 0x2af4e702ba8e6e2aece7437c8e753a80e050474b3026848cb09245ff1200b522cbcca23b58da10b648b61e405f31cd4bb714c069406c01d60fb8569246441a150847514c4c93361c2c91d3c46807985e50df07fc11105390f684503b30cc73728bc906ac2750dfc2b90ad853714c87c0 else 0x1fc0ed433f8da010bc9da11f819e12d868624b09ae057c1bc06cc61c247045236d42ec118c9ea1a1033a273443d3724ebe1bb89cb33083cf24a820a18849ee281891f0bac8e223f8cc032ecd230bbc92106189eb37d057b3df036c22508620da498e2634c9b2b70e723a68e7f39ccc28) else (if page < 15 then 0xf8417a31a874b0af81560a2080c06e01ba362c7572128214084417227f42ce05f474e0afccb42d3030137543410ff4d2c269000226989283584af635a0ed5058073b2114d4118101d402902c705bc4622498bc4249c3df0b5ce9c2ba087d01f860012948a83a94e063418b8f24dc7e1 else (if page < 16 then 0x3660eca376cc671138a843770b0024b41cb378c44a05641b21288bc32654e1f0b68183119ccc510cc17e073c1ca182002701c03042f2ca88048410c0614300052416a02a0e2e15f0c9608b810b10d85ee318cc9a0554d90342038d0bf078d0fbc47307381ac05d417f364c1ea1ca85e3 else 0x3e7023108d42343a28ef309cc51607483e00698265072021808802323890e23)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3bf8efe068cefe3bf8efe3bf8efe3bf8b4c3bf81a50b982e53bf8efe0fdcefe3bf8efe3bf8efe3bf8efe10f4efe0690efe3bf8efe3bf81c63bf8d953bf84803bf8efe3bf8efe3bf8efe06d4efe3bf8cff3bf8000180cd6d0b107e31fa8d6a2a50d7539641b70d042bf37ac7de38bc001 else 0x3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf81a23bf8efe3bf8efe3bf8efe3bf843f0590efe3bf8efe1b9cefe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe0ba4efe3bf8efe0b5cefe3bf8efe3bf8efe3bf8efe3bf84513bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe) else (if page < 3 then 0x3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe else 0x3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe0978efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe38e4efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe)) else (if page < 6 then (if page < 5 then 0x3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe else 0x3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe) else (if page < 7 then 0x3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8e583bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe else 0x3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe else 0x3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe) else (if page < 11 then 0x3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe else 0x3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe)) else (if page < 14 then (if page < 13 then 0x3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe else 0x3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe) else (if page < 15 then 0x3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe else (if page < 16 then 0x3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe else 0x3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x8203101780a7880c405e02d9784b65e12997847e5e111de03101780ae5a111f405a025006ed01880b404b880b404a00df406202d012ed01680ac04b680ac04a00df405a02b012e202d0158097580ec05600bd603b01780afb01780ac017ac07602d015eb01780b4057780b405600bec05e02d015ca4223c40d2031014e20290128027901880a404b4809c04a009c4052027012e701b80bc04fb80bc04e007ce037014809f701780a404f4a06501480963e1118403e01b00bdb01d807c0376c03e01b005f601f00d802ed807c03a01bec03e01d00dd701b807c02f5c03e017003ee01f00b801f700f806402f8804401a009a204d0088036680b402200d9a01d0088036d00e804401b3405a00d005cd00e80340173402200d005da011006802fa011006802e881240220099202900c8026480a4022009920190088026900c804401324052009003c900c802400f48044012007c8044012007,0xabc0a8e0a600a4a0a340a1e0a0809da09c409970969093c090f08e108b40887085a082c07fe07d107a307750748071b070506d706aa067d0650062305f505c8059a056d053e052804fb04cd049f04720444041703e903bb038e03610334030602d802aa027d024f022101f301c6019a016c013e011000e200b500870059002c0000) else (0x37813c096047de05f028813f7814409e04ba204f025811e9a11fa68446e813408a00dba04d0258116d813c09600bd604d025802ed813409600bd605b026812e7813409600bd604f026812ed813c09a04ba4847e92111b20490228026c812408e009920470228026c812408e045ce04f023801f3815c09e047ce049023801eb812408e0079e049023801f3813c092047ae04f024811e82137a084be8212da084a68211fa08446040fa04101efd02080f403bf408203d016c101e80b403bf407a03b016fd02080f40770407a03b00ec101e80ec05b3b097cec23f3b088fb01d80cc057d80cc05601b8103c8104073e408203900cf902080e40530407202900cf901c80dc053c80dc052019f204101c80de080e406e0198203901b80a66e12f9b847e6e111ee037019809f7019809c02f0406202f008f101880bc053880bc052011,0x9fe09d009a2097409460930091a08ec08be089008620834080607d807aa077c07660750072206f406c60698066a063c060e05e005b2058405560540052a051404fe04e804d204a304750447041903eb03bd038f0361034b0335031f02f102c4029502670239020b01dd01b0018201540126011000fa00e400b60089005b002d0000)) else (if page < 3 then (0x8103c81d40d30207903b81a6040f207703af7033815c06fe40ee05701bf903b819c06f710a7dc425f7007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206e0340140061bc0ce04f017ef035813c05ff40da04d016f1036813405bf40e206d016f103681ac09b0207903881a7881a4092029f20710348127881a40ce049b0853ec211fb08447081740b205181030817c0b30206102f8176f815c09e01fbe05b027807f0817c09e01fc205f02b807f0817c0b601f8103e81840bbf40ba04d00efd030817403b840ba04d00edd02d813403bf40c205d02de102e816c09b020790308167c8164092019f206102c806708164092019f206102c8127c81640ae049c205902b8067c81840b2057c205902b812708144092011c2051026804688134092011c205102780468813c092011e205102781268813c09a011c205102781368813c09a049a785369e149a784ee9e12fa7847e9e111,0xb580b290afa0acb0a9d0a6f0a410a2b0a1509b1094d08e908850857082907fb07cd079f07710742071406e606b806a2068c06760648061905ea05bc058e05600532050404d504a70479044b041d03ef03c1039203640336030802da02ac027e0250022201f401c60198016a013c010e00e000b20084006e00580042002c00160000) else (0xcf065831c11fa20cf065823fc41da0d1066f6837419a0cbeb067832c117d60cf066832fa41b20c9062f4832418e0c5e7067831c10f0107f830417ffe0bf05d82bffc17e0bb05bff830417e0afff06082fc16ffe0c105f82eff41820bd056ff83ec17e0bbfb05d82cc1577e0bb05982aefc17a0bb059fc83041720a9ff07b82fc16f7e0b7059829efc1720b7059f88304162091f105882bc123820b10578247b417a0ad052f682c415a0a5b1056829411b7a0b10568296c415a0ab052f883a41620a9e90548294113d20b90548297a41620a9052d882a414a089b905882a414bd20a90538296e41520a7052d882a414e0a5e5054829404be20d105882473415a091046d6824411a08bc90548244113020790308106040fa061020c081f40f2041be8506fa11ffa07502e80f6040fa07501ec081f40ea05d8103e81d40dbf40f606d01ec081f40f6075f606b02d80efe81ec0b603bfa07b03580eef211ff207502c80e6040f207501cc081e40ea059,0xb700b410b120ae30ab40a850a560a2709f809c90999096a093b090c08dd08ae087f0850082107f207c3079407650736070706d806a9067a064b061c05ed05be058f05600531050204d304a404750446041703e803b9038a035b032c02fd02ce029f0270025a0244021601e701b80189015b012c00fe00d000a2008c005e002f0000))) else (if page < 6 then (if page < 5 then (0x2020ff0788306020ff0788386020ff07c8306020ff07c83c6020ff07e8306020ff07e83c7fc1f60f705ffe83d41da0ddfd07d83b41bbfa0fb07a83b7fc1f60eb05dff83f41f60bbff07e83ec1d7fe0f7073835ffc1f20f705bff83e41ee0d7ff07c83dc1cf0007883b81d80e806801c2000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c2000f107703a01a00b00384001e20ec0740340160070f107683a41630107f83c41dffe0ef06782bffc1e20ef057ff83c41de0cff1076833415bfa0f107682b7f41e20ed066f883b41d60adf107683ac19bfa0f107683afe41d20c9054fc83c41d20a9f907883a4193d20e706482a7c41d20e7054f883a41ce0c9f907883a41cffa0dd0668277f41c20dd04efe83841ba0cdf906c8324133f20e106c8267e41c20d9064ec835c192099f907083641afc20d906b8327c41c20d1048f88344192091e10688324123e20e10688327c41a20cd048f883841a20cdd10668324123e20d10668327c41a20cf048f883841a20cfd10678324123e20d106783274419e0cd048f8834419e0cd,0xcb60c860c560c260bf60bc60b960b670b380b090ada0aab0a7c0a4d0a1e09ef09c00991093a08e3088d083607df07880759072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7e03800f8060fc06701f009df00ce03c013b8019c0600277003300c004cce0660138099c00c803001233819004e0247002e80c003ace05d0138075c00b603000db3816c04e01b7c02b80f002ee0057018005d9c0ae02700bb3015c04c0175d02b807402eb605700d805dc00ac03000b33815804e0166702a009c028d982cb66032d282934a024808207fc0fffa07df903cfb81dfbc0dfda06deb035f481a79c0cfca065e1030ee8177640b3a2051cf027e5812f1c08f7a03dbb01ddc80e6dc06f62031af017d680b6ac05752029a7013d080867403b3601b9900ccb805e440231e00f8d006c5802e240130e007,0x7670738070906da06ab067c064d061e05ef05c0059105620533050404d504a604770448041903ea03bb038c03760360034a0334031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 7 then (0xfb075832fb41d60cbfb07683afdc1d20e7ed0728297a41ca0a5eb073f583979c1cbee0d704bfb83641afb20d7063d2828f7414209dbd05082768413a08da104e826f64142099b90508266741333608f045c782341178e097043e3823c10f1e089043d282162c10fbc0d602bde06b025fb03781af781b40d79c08e027de067013ef033811fb81bc0cfbc0d2067ea065012ed0328096f816c037740b604bbe05700bdf02b811fb81640af640ae047be05902bf502aca023ba01d006dd0108076100e8036e8074037e80740370807403764072019b202100cc2019004d900c805e5803401758034017b006802e3809c00f1c012007e046efd6069d,0x7cc07aa0788076607440722070006eb06d606c1069f067d065b06460624060205e005be059c057a05650543052104ff04dd04bb04a604910470044f042e040d03ec03cb03aa0389036803470326030502e402c302a202810260023f022b021801f701d601b60195017501550134011300f300d200b1009100720051003000180000) else (0xd906940e9b20d283d2e816c0b4059f2032018bc80cc062da60a0030010003e01d80c0052020c00204001ea0e407083781a00b40500212000f107703901a00cd05802881080708003c41dc0d006482c01440840387f83c41c20c905a02441090107f83d41e20e405a5c01e008003881b80d0050016d54017807c01ffe0fd07883901a00b005102100e169804201f008c001fe0ee072037817c0b70516c03401980c906302201091e02f00f803e01a00b003bf01f60ea06e82ead302b015007d02080f40736980c202100fff83c41d80e806082bc0e1888150028b4c01c00c4001f20f60740360171bb8d63fa0ec070834019a0c404667828812208f0427883b41cc0cd0516782bc14408f0426941e2071e106e836419a0b4042554027807c01fd00e07f80f507202d00e9fe0df067ff83841bf6809c04c0213841820b40508213041680a10488213f01f00f507202d3e01ea0e405a01d2aa007c02200faa800a003700338198071028f082d01420910425e010007903b01d00b0038f107503a41920a28003c41dc0ec06082e4152070f1076839815a0a2d282b4153fe0f10778390145a507282b74a0c1020d300f606c02d814009e04d0066cc076037cb04f0270137d40e6072028a000f907a03c41b00b8054e9406b4408a04302134a0b5af051024411e084,0xf2c0f090ee60eb70e950e730e000deb0d7a0cfc0c8b0c350beb0b870b550ae50ab30a4f09f909a20966090d08db08850860083b07f107d907830747070b06cf06ac06630631061905dd05bb0599056a052e04f204b6047a0448042303e703ab0354031802b402780255021901f601d3016f014c011d00ee009700810052003c0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x17703901a80cc0640115b40e406a03301900452b03901a80cc0640116040e405a02b01521207202d01580a933011002800d4f07501e80dc06c03581280552f07501e80dc06c03581280554f07301d80dc068033811804d2f07301d80dc068033811804d4f06b01d80bc05802b811802d1f06b01d80bc05802b811802d3808a02e012807802a010007403400e006002e2209c02e00f004001d00d00323e09c02e00f004001d00d00326010c05802300e004c02000c805801c008003c4413005801c008003201600447c13005801c008003201600453c11404a015006801c00c005cbc11404a015006801c00c005c4411404a015006801c00c005c7c11404a015006801c00c005cbc10c046013005801c008003c4410c046013005801c008003c7c10c046013005801c008003f4303974238183a81c806a03274238183981c806603271637683900c9748b520a20115d02d3828804569813801cb4c09800c6ee36283580adbb0d8ba70ce60c802465f06601334e197f4d19cf2f188416c036c460ba01d65e311e5e31082e80759c8c437e41680ae01a00bb1117e4168034bf45d3bf05d1b4c57fe046ed07001837783800c1ac41ac05602a6b034d833809da7419c04ecbe0c802462305b00db1002d00697e015802cad45550480042bf0240021b10d36054afc555aa8086042001aaa022810800a,0xf990f4f0f050ebb0e7e0e410e110dad0d490ce50c810c1d0bb90b220abe0a5a09c3095f08fb0897083307cf076b070706a3063f062705db058f055d052b04f904d404af047d04650433040e03f603de03ac0387036f033d032502e602b4029c0284026c023a021501e301b1018c01670142011d00f800c600a1007c006400320000) else (0x2c008003081780b805801058010006102f01600a0020b001840bc05c02c01400414c03601700a004d02500329806c02801340940440065300b8050026812808800c88014006002000880380194c03601700a004d02200326c07601f00e006e02600b4d80ec03e01c00dc064026bb01f80f007703901980ad8004081f80f807803001030008103f01e00e00600207f83c41c20cf05f023bfc1f40f607883b81c3fa0f107083781b00cdd0058028012208b0446802c0140091046021fd81bc0d806b831812ddc0de068033c1940c6ca055026811c08c045fd03b81d80eb06502aa000ff07d03d81dc0def605c02dc1640a604b7e030017a0b40560273401600a00488230111d80d0066832818808c840120050018004801ba01a00c90630310111dc0de068033c18c08bc6053025811c088043fc03a41cc0e406402a3a01b00d00648310111b80d0066832818808cec06e034019a0ca0465d02b81580ab04500ab901680ac0540294145ec0ee074039c18c0a6fc07683a81c80cc0567702f81600af055029a640b201d00d00660228003841bc0dc06c0282000f907b03d01d00b88003f41f40ec06e02f2000e106f03701b00d08003841bc0dc0680283e81780bb05902a81350007e83e81e80ec05e4001fa0fa07a03701790005f02e016009d0206002fc1740b6057027b9816c0ae054029c04d0005e02e01600a00207c03001720b40540263fc1820bf05a02cffc17e0b405982bfe01ee0e606b02db5816c09e04c025fe01b20d606402639819c0c8063821b5819c0c8063821b3815c09e048023ff01c00dd06602730207203501980c8022,0x128e123711e01189113210db1084102d0fd60f7f0f280ed10e7a0e230dda0d910d480cff0cb60c6d0c240bdb0b920b480aff0ab60a6d0a2409da0991094808ff08b6086d082407db07920749070006b7066e062405da0590054604fc04b20469041f03d5038b034202f902af0266022a01ee01b20176013a00fe00c20086004a0000)) else (if page < 11 then (0x1bb8d8a05f027807f4a0738003f41c20de06802d0140084b4c14006002000f203e01d80c004174034a09e0208086d30157a086941fe0f707703840f8078d283fc1f40f707203841b20cf050823c109d041f807ce820f803c7b82d815c0a7047e942800fc06002d810003e01800b40412005001f00e406002f01500a404a020008803a7812005001f00c004e02000f8068022007aa808b037017809e04d02480dc04c01f0044801600a003801b80c003e0190088038011d00cd06483041680b005482881220840084f01780a004901f00dc04001f008803000fe20ee07482f81760b005782a414a0a2ff07e83e41ee0ee07082d01660a203f4f02180bc04601b80bc04001f004001e000e106f03401680a00420130091698aa81100280124060020008803be41ae0c1050026412208700c74238182d014a084035019805b0007883b819a0c905802880e10007f83e41e80f105b82a40f1ea0b605a02cc14a075012f883901680b105782941094006001f407c0380180083d81dc0e706302c41520a5f107202d01620a50488212000f9073836016e0a903c7883901820b40588294109fe0ee07603ac19a0bb045c001f20f607883841920b8a701780a004f025011801d2803400e00600290130022f808003e81d00d805c01e50018008001f00e00600209501a807402c015808801540060020007c03c0180082800c004000f80780380104b807c03001780a804c00e9701b807c03001780a801d2c03600f006002d01500325c06e01f00c005e0260075d80fc07803b81c80cc036a701b80bc050027811801d4e03701780a004f025003ad807c03801b40d40640164b80dc03e01780a804c00e9d01e807c03c01d80a80351e02f00f804001f00d003a3c03e010007c0340160074400a00200088038018008880140060020008803801110018008002200e00600229006802c01400920460225200b00500248118088008a401a00b005002481100114803401600a004902300223c05e01f008003e01600758010006102f01700a0020,0x173d16fe16e81684161115d215ba155414c914a4147f144313c5132e12a41217118d110310790ffc0f7f0f020e910e1e0dbb0d550cf10c8d0c370be10b8a0b340ade0a870a3109db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x32f96981a209103081740b2054d625a603081740b2054026eb102d01580a9bb8d8a05a02b6941c80d0060824411da507002b0150060d906941740b3f0070034415c09104001b80c003e014003b1103c015c031017e220d28197b81c80de068033c14a08ece057007c01fbb8d8a5a6037017807c02f014809404001f008803b4a0e4067830415c06000f803f4a0b605700b803e01c00becc1f807c01d00db2f069417404101e80a23e0c0040014007c03001480940400110074001fa0fa07083341780adf00386942000ff07e03e41c80df06082f81760b6057eee362858010006102c014009e020c441a50880140060020008803ac007d03081780b00500104d80ec03e01c00dc03e009003e941fe0e406f830416e0b005782b34a0ff072030415e091ff06f03601ae0c605b8267771b1434a06102780f806002000f8047771b140c205f00fe220d2810406202fddc6c52d3047809e03e010007c01dbb8d8a5a608f017807c02000f803b110694082031008e941c80e106782c01400919783a810207d03d01d40dc06b02d80f807602ad283901820b1048e941ea0e407083781a00c10504001840bc05001e80c004001d008803bf41d60bb05802b411928070032016c090034018007003001780a7661a507c03d41c969834a11e07003381820ad04d02440e206002880f807601f0075d10d280b00517c04001f40d805f02d80f2000ff06082ec1600ad05001034a10007f838419a0c1048e220d280b0051a507003381820a904881c40d2051d283fc1c80e1068033c18374034a09e0480086000ff07c839019e0be05155403701780a004f01f00ac04e02000f803ba11c0caa812e07201b80c803e01800bc05200eaa81b309702b00dc03e01800bc0580290075a60d2850018008003e81e40a803e01980c0041c0c2e00f004001e40e206e02800c005bb20d283f41f369828011006002000a003e018008002200ee820f503e01e00eb69822004101e80e406002d012808002200ee80717037813c05fc0caa81a509702100e206e01f00c005e02d0076b102f815009e01f,0x17be175816ff16cd169b1651161415e4155a151b14f614a0147113ca1366130f12d2128611fb11a4118f10f71084101e0fc70f630ef20ea80e520dd20d930d540ce10c6e0c2f0bd80b400b030a9f0a2209d9094e09110843081107ba075606ff06cd065c060505c6056f04e2044803bb032102a1027101e401a5011800d9003f0000))) else (if page < 14 then (if page < 13 then (0x75035c1980cb04575835819a0cbd6066832c117ac0cf066832f5c19c0cc065822b7c1ac0cbfc07d83a81ae0bafb06b032ffc1f60eb06b7f83ec1ac0bba601c40d605c028013409400cff072038419e0a5048823bc01820a8040780278120061f003080bc03e00ff007002b813c02ef00106cc1fe0ee075039819e0b405802bc1580a804777037819e0cd052824411da507f83e41c20d00506220d28396000ff07c83b81bc0be05a02ce50068024810406e0300148098023e00e407002b80de060ddc6c52aa01ac09e04b023e9415c0650177410d284001fe0ee07202f816007c03c01034a10007f83901820b705482474a06601d80dc05e02b0146230d980e806da50a704780dc05e02a014009e03e010007c01dac4cbe1a50a703381980c8037015003e00ee060f507803901c00cf06603201820ba04702040ea06e02800f806002f014007ffc1e00e4067830412208103701800a002f014f8039019c0ae037eb1030817c0a801fe061b20b803fc1e00e4060824410006e0280138060028d621a50b003f01f00e0066032013c08002800834a0ba03580bc056028d283fc1c80e106082f81600a0d283fc1c80e106082bf11155034a11002800c005e020008eb12d305f01c20dd06682000fa06c02f8150083ac4b4c16004001e40c205e02a0140041ac42c014e07002000dc054028013c04000ed283fc1ea0e405702440c00480176b107f83ac1c20cd02a00ec03e01bfc06703300e206d0275f82d306942800c004000f806e0300105f80d280b0051c08d8a5a60b00380100050026812404001fba01a50a082d813c09002800f8060020d986941f80f50727f83f41f60e4067831c145f00f706382db4a0e4068033c182091aa811e05b017807c03b010007c01da506702b813c00fd625a607e83841ba05400f806f771b14b4c111040813408203e01d80e405202000f80465806c01d80c005a02a00e80474a0e501600a34a0ae01700b0051bb8d8a5a603081740b2049,0x168b164f162015f115c2158615641528150614d714a8144413ee13bf1390135413181303126b121511cb11a6114210d11088102f0fff0f720f0e0eb70e850ded0d600c5e0bc70b8b0b4c0a9809fe09b409500906089307f9077906ec067b060805bf053f050d0480040003c3036d033e02f40281024401de012a00c6009600590000) else (0x1ac41c005d02b0137641a5072f883b81bc0cf066832414b7e0bd05b02d01678882800c004000f80760300148083b81d00de068033c1920c6062028811e084ff07e83b81da0dc06b033c1920800106b104001c80dc06102a014009e03e011008003e00ead60b4051008b4a05101d00da000fb07c83c41dc0ec072034019a0c405a02c414a070f707883901bc0d8068033c1920b6051022010969823e0c004000f806002d012808002200ed625a608f01780a803e010007c01dac4b4c14e08f01b80bc05402780f804001f00774238183900de06402780be000ff07883901bc0d006783181600a204201f80e1888b4c1a50a0030010007d01f00c0041a507f83c41c80cf06082cf11069406202f008eb12d3058010006102f01500a004d0107883901bc0cf0528288122084d9833809c03a01b62206000d0038018f1072037819e0cd05102381095f8220090043814009a03001780832f18843660ba05b4001fe0fd07b03b81d60debe02000fa07a03a017008203bf1077037819e0c905102381090007f83901a00cf05f028b4a09e00f7f83c41d00e407083401600a2038742381955025c0b405282100dc03e01800bc05a00ee847032e886941c8084037813c05fa507883901c20af04882134a0f1072033c17c0af0510212000f1072033c19a0b005102100e174434a0310178046e886940cbd08e065d10d2839c1c80840356941fe0f1072033c1820be0516942000ff07c83b81c80c105b82c0145a507f83c41dc0e907383901a20c105802bc15a0a8ba21a502080c40230007883b81c80e106682c01440840385a60d284401e20e40588278108050024804401ddc0de06783241440910427e03ec1da0d705d78039012208003700a6fd86963e0d703d01780b805b025006b771b141ae05ad620d702d0153a81ae07a03701b00d605e02e016c09402a00d7f83f41e80e106b02f00f9fe0fd07883ac1ac0cb05d82cc0f90007d83841ac0d00506b02ec13608beb06b033c197fa0e106e835b841ba0d6066ee8358197f40de06e035819409a,0x1761172216ff16a9166d15fa157014f3144c141a13ea133812a1121411a1110710ae10090f890f320ef30e730e100dd30d940d310cbe0c7f0c280bc40b610b0a0ae70a7709d0095d090608a2083107f207cd07670703068505e005a105230489043303f703ae03960332030002ce023701e10171012700f800c9009a006b00490000)) else (if page < 15 then (0x6b12d305801ea0e004001d40a002000fda60d284401ca050018008002200ed283c01ca0c105f027b661a508003fc1e20e405f02ec170040b4c16102f014007c030010007c023ac4c461a507f83901820bf02f014009e02f010007c02200ed621a508003fc1e20e404801f40c204f02080432f84001e20ee07202c014a070030814409fac4c465540d284001fe0fd07883b81c80af04001840bc05401f008003e00ed626232aa069423c10007f83f41e20e402f015007c02000f803b4a10007f83f41f20f1077039015fd0434a10007f83c41dc0e405782040c2041d281a80cc05a02b0153819888aa81a509703900dc06401f00c005e00ed284b81c80ba03700f807603701800bc01d88834a0ba037014007c03b01b80bc0400110076942000e406082f81600a205002131106941f80f804001840bc04f0180080023ac4b501b30d283f016809e04001840bc05002080f806c020008803be01c00ce0408138083a507c02040c204f02080f804001f008c001fe0ee07203781680b3057828bc41dc0e4070833c14a08ed381a506603200a2011d284001fe0fd07883901760b7d621a508003fc1fa0f507883001640ae04f02400c806002a00f807602000c6b108f81d80b405802a013c09203700fe942000ff07a83c41c00c105f02f016c0b0054e941fe0f106082f81600ae040e942200b6057014005202000f805c02200e004001b661a5078830417c0b0040c001f80f107703a01c80be05e02ec1600ac04d01c3661a508003fc1f20f107203801820be05802b7661a508003fc1f00f1072037017c0bc05c82c01500980464001fa0f407883701780adba21a5072e220d2814007c02f015009804001100740017c0bc0580264081c00cc06402400a3da0ba05702b0157a507282b805dd08d625540a701b80c8054028013c03e00ed284402000f907883b819a0ae04f01a80a002e0100038013a508802b813c05002080c405c020008da60d2844015c09e02800c005c020008803b5896982c007903081780b805402801340410007883b81d80e006703301600900386942000e406082f81760b0048c001e20ee07203341600a504881c2d305801980a204001f40c205e028008003f88834a0ff05f8288062022008ff83f41ec0f107703781adfe0fd07b83c41dc0e6072033c18c08bcbe0e006601740ada00b00500248118060020008803801188815c0a2017622057028805c022e040e006b833014405d8003fc1f80f607703a81bc0d78003fc1ec0ee06f02effc1dc0e8073835c18c0a6c441a508003c41dc0ec06e034019a0c806002b81210007883b81d80e506801c34e033014404c,0x1df71d771d041cba1c3c1bc91b081a6e19e118ec181e17ad172016d6163c15b1151714a61419133e12f51277120611b011641100100b0f8b0ef30e8f0dea0d930cee0c560b970b400b1b0a9b0a510a1509d909a9091c085d07df075206c5064705e3057204e5047f042903ac036d02f102bf0280023401d001860130008900320000) else (if page < 16 then (0x7c03dc1e20e90720320163a508083fc1c3a508003fc1f00e4070833c16fa507f83e41c80e1067830015c09ea003000f203e01e00c0041a507f83c41c80e10678324176088d283fc1fa0f9078839019e0b78003ec1e20e106f03601a00cd06202e81190007e03ec1f20f107703b41c80d006602940e1ac4aa81a508f01780a8051010007c01da508003fc1f20f107203841a00cd06482e3a085002000ff07083341920c001f00e0060020aa812f037018409e03e010007c02200eaa812f03701780a004f01f008003e00ed283fc18009e010e941fe0e405782474a09f03f6941fe0f1072038417dd08e0655409403900f206f03200ec07003001780ac052011e065540d284b825806f01e00dc06002f01680a802200ed625a60b002000fa061028013c041fe0fd07883901bc0be0516220d285002020ff06000c0052020d284401ca050020808002200ed621b30d284780bc054010007c01d97c34a0e006402000dc054027808003e00ed283901c00ce066032015c06e03201800bc05402780c005fac4aa814e078834412206e02f015009e00e00369429c0ce06603200dc05e02a014009e02f003da62aa047819c06e02f016c09e04d02480f806e02f010807c02da5078839019e0c1048f403841ae0d006483101114c036017c0b60500268033641a50a7813c09a04902380ec05c00e0067423819bb8d8a5540a703900dc06402f013c09201100769419c0cc06401440231002880c005e02d01580a004a02000b804401da508f81b80c805101800bc05a020008803ad3155025806c024810406002f0168044013b20d283c41dc0d0060f8039015c08003700a74a0f507883901c20cf06082834e069429c0cc06401b80bc054027803aaa053c0ae04f02680a804201f00b803801974034a11004f02400a002f01680834a11e057027812005e02a00bb4a10007e83c41dc0ed07403841bc0c806082fc1600ae054827b4a100070833c19a0a0d283b41c20ce06082fc0a004e01800b404001f008803b641a5057c001fe0fa07703a01ce0d70536940f8075030816409201cd284001c80af028813c023bb8d8a5540278134096047d625a609d03d410207a03a816409203e01d80a803f97c2c00e0066032010005e028008358869423c0ba02f015004001f00769423c0b602f015007602000f803b4a11002a014009a049018008002200ec441a50880140082020008803b641a508003c41dc0d00586b12e806c834a09e04001840bc050010003b4a03fd906942000ff05f024008002e,0x1cab1c551c251bc11b501af91a881a2419991901188117f6175c16dc165c161f15e215bf157514b41400138d133712c4126011ed116010a110070f6f0ea10e570e010daa0d1f0c6b0c210b890afe0a710a2709de097a08fa086d07fa079606ca068005ce05ab054704f0049904400399032602b3024201c4015e0107007a00640000) else (0x174434a0ff06002d013c06e030808001d74434a0ff05f818401d74434a0ff078003ae886941fe0cf0075d10d283fc1e20e1067dd10d283fc1f1a507f83c41c8090007d3c1cc08103c81d40dc067023009ae8955034a14f035813c09a03b01b80c405e01f00765f0b004001e20ee07002c014408003c81c00bc050010007f5886cc34a11e04801840bc050018008003e00ed283fc1e20e4017803ee8869410006e030814009e02000f803ae8869425c11007f830012006e028012405e00eba21a509704401fe0f105882400a004f024803ae886c834a10007f83c41a00bf037003ae886cc34a0ff06702fe000ff07e03e01ee0e907083401980bf,0x7cd074d070106c206830637060505bb054a04a303e2034802fe027e01e4014a00ca007e0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1042 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3996 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000008000000000000001001000004000000000004002000000000000000100004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3997 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3997 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3997 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3997 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3997 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3997 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3997 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3997 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3997 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3997 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3997 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3997 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3997 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3997 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3997 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3997 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 18, refAt (1024+i.val)<3997 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1042) : refAt i<3997 ∧ rawSeed i=rootMask (refAt i) := by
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
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<3997, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1042) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3997, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1042
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24b83818092e0542024b81668092e04ea024b813f8092e0a5a024b82988092e0ade024b81eb80fca041701cb0105c0b44041703670105c0b3c041703230105c0c94041704430105c15d4041706570105c10b4041704350105c0c04041706fd0105c0b2c041707df0105c1b04041701ad0105c0e54041705f50105c18e4041707cf0105c00ec041701510105c0924041703b70105c0f04041703770105c107c0417034d0105c092c041704090105c082c051303c70144c196c051306a10144c1c0c051302cd03c84092e039a024b83978092e0396024b81688092e06ce024b81678092e0646024b81928092e0886024b81658092e0fbe024b81458092e0efa024b83d38092e0102060480e6c195c039b042d00e6c10d4039b030100e6c1bf4039b02d500e6c0b44039b037500e6c0ddc039b02cf00e6c06b4039b039500e6c0dc4039b036f00e6c072c039b036700e6c0c8c039b032500e6c110c039b041f00e6c1014039b057500e6c0b2c039b07df00e6c1b04039b034d00e6c0e0c039b049100e6c0934039b03c100e6c092c039b03d300e6c1f8c039b01cd0144c10240513028901c0c1054070303b701c0c0f0c070306c501c0c1974070304e501c0c104c070302a101c0c17d40703011d01c0c154c0703063901c0c00ec0f9d0289816880a2606ce0289816780a2606460289819280a2608860289820f80a26039a0289820480a260596028983ef80a2606ea028981bb80a2607060289837e80a2605aa0289824880a26049a028981e080a2607a6028983f180a2607e60289812580a260cae0289821680a26086a0289818080a260796028980e580a260aea0289836080a260b02028983e780a260076028983e880a2605620289808b80a260e060289813e8106a039b02cb00e6c1f7c039b02d100e6c0dd4039b037700e6c0e0c039b06fd00e6c0b54039b049100e6c0934039b03c100e6c0f4c039b07e300e6c092c039b065700e6c10b4039b043500e6c0c04039b02cf00e6c06b4039b039500e6c0dc4039b036f00e6c072c039b036700e6c0c8c039b032500e6c110c039b057500e6c1b04039b034d00e6c0e04039b01cd0144c19740513025b0144c0964051304150144c0b340513027d0144c09e4051302750144c0ac4051302130144c0864051305810144c18d40513015103e7409360596024d83ef809360cbe024d83bd81f8a039702d100e5c0d9c039702cf00e5c0c8c0397032500e5c110c0397041f00e5c1014039702cb00e5c1f7c039706c100e5c0e0c0397028900e5c0f94039703bd00e5c0ea40397040900e5c102c0397036f00e5c0dc40397065700e5c1bf40397039500e5c06b40397072f00e5c10b40397043500e5c10540397024d00e5c1974039701cd00e5c072c084307e3032f4102e05a2040b81b38102e059e040b81918102e064a040b82218102e083e040b81658102e0fbe040b83608102e080a040b81d48102e0812040b81f28102e0512040b81a68102e0fc2040b83068102e076e040b83348102e0daa06608192c0b2c064b07df0192c1b04064b03870192c0e0c064b04210192c1ce4064b03250205c102c084704230222c198c088b06650222c1f84084d042381928108e0e72042382108108e070e042381c18108e101a0423840b8108e0fc204268205c0c94081703830205c0e1c081704210205c10940817042d0205c10d4081703010205c0f2c081707390205c0b2c081707df0205c1b04081702d10205c0d340817041b0205c102c084707e30211c197c0847081b0211c205c084706b902f44102e0706040b81c38102e0842040b82128102e085a040b821a8102e0602040b81e58102e0836040b81928102e0e72040b81658102e0fbe040b83608102e0c5e040b82f281832064b08190192c0e0c064b03870192c1084064b04250192c10b4064b04350192c0c04064b03cb0192c0c0c064b07390192c1ac4064b02cb0192c1f7c064b06c10192c15f4064b044d0192c0b3c064b03230192c0b44064b03670192c1bbc064b034d0192c1e0c064b081d0192c1054064b081f0192c0e5c064b02790192c108c064b041b0192c1f74064b08030192c0ffc064b079d0192c0c94081704270205c1604081706bb0205c2014081702b10205c086c081702110205c0854081704370205c104c081706410205c0404081701050205c201c081708090205c1aac081701e30205c10440817042f0205c1d8c081706b30205c102c088b08130222c1abc088b04490222c0114088b05190222c0184088b005b0222c16a4088b04010222c01340ac50423840c8108e103e0423813c8108e0e72042381688108e06ce042381cb8108e0782042381c18108e070e042382108108e084a042382168108e086a0423840e8108e082a042381808108e0796042381818108e0596042383ef8108e0d82042382be8108e089a042381a68108e104204238211811160a7a044583af811160ee20445814a81116088a0569814f815a60d76056983a38202a088b07390222c0e4c088b08190222c0b1c088b02d10222c0d9c088b03970222c09e4088b03830222c0e1c088b04210222c1094088b042d0222c10d4088b03010222c0f2c088b03030222c0eec088b034d0222c14f4088b064b0222c0b24088b075f0222c0ebc088b06ab0222c109c088b07810222c0b54088b06550222c175c07f5042381c18108e070e042382108108e084a042382168108e086a0423840e8108e082a042381658108e0fbe042383608108e02860423840c8108e103e0423813c8108e0e72042381688108e06ce042381cb8108e0782042381808108e0796042381818108e0776042381678108e06460423834d8108e084604458222815a60afa05698226815a6069a056983c1815a607e6056983f1815a610460569835d815a6084e056983ce815a60fc2056982a3815a60ed6056983b4815a60ee2056982b7815a60ee6056983ad815a60d4e05698151815a6101e056982ee815a6017e056982b4816a2104702cb0411c1f7c104707e30411c0e0c1045) (ReplayFast.packedGroup 3 0x249821680926086a02498180809260dfa02498165809260fbe024983608092604160249820a809260b02024983e7809260076024981e08092606ea024981bb80926083e024983fe8092604b60249838180926054202498158809260436024983be81022041703c10105c0b44041703770105c09240417020b0125c1ff40497020903814082e0492020b81e08082e0cae020b82168082e086a020b81808082e0796020b81818082e0776020b81688082e06ea020b81bb8082e059e020b80d68082e072a020b837e8082e0396020b81b38082e0646020b81928082e0886020b82ba8082e0596020b83ef8082e0d82020b83c18082e0bea020b831c8082e0f9e020b805f8082e0416024b81588092e04b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x65700d5c10b40357043500d5c0c04035706fd00d5c0b2c035707df00d5c1b040357020b00d5c10540357058100d5c1f3c0357003b00d5c0f040357037500d5c0ddc0357041f00d5c096c0357070300d5c0a84035702b100d5c06ac0497077d0204409260396024981688092606ce0249816780926064602498192809260886024982ba809260cae) (ReplayFast.packedGroup 1 0x35701cb00d5c0b440357036700d5c0b3c0357032300d5c0c940357044300d5c15d40357))))
def a0 : List (Nat × Nat) := [(213,0x6942000ff07883b81ca020), (229,0x6941fe00f), (230,0xd283fc1ca0af), (261,0x34a0ff078839419e020), (292,0x6941fe0f107703941c2020), (294,0x1a507f83c01ca0be), (402,0x174434a0ff)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3981b3800e6064600398221800e6083e00398202800e60aea00398360800e60afa00398226800e6069a003983c1800e606e600398225800e602ba0039802e800e602d6003980b6800e6057a003980ad800e602b2003982b6800e60b12003981e8800e60b42003980eb800e604be00398059800e6031e003981e6800e60a4a0039828b800e60b7200398112800e606120039801c8033e0bf600cf821f8033e080200cf81d38033e062200cf81a58033e008600cf80678114a01ab0171006ac041401ab03bb006ac0b2c01ab07df006ac0c9401ab059b006ac06ac01ab07e3006ac172c01ab0295006ac16dc01ab05bb006ac18ec01ab00d3006ac085c01ab007d006ac07b401ab05a3006ac0ac401ab02cf006ac0e0c01ab0493006ac0b5401ab03ff006ac0cdc01ab03fd006ac078c01ab01e5006ac176401ab02d1006ac0d9c01ab0323006ac110c01ab06c1006ac0f5401ab0577006ac072c01ab041f006ac101401ab0575006ac0e1c01ab040f006ac10a401ab057d006ac113401ab072d006ac0c0401ab0435006ac1c0401ab0439006ac1eac01ab042d006ac10c401ab042b006ac051401ab0147006ac17bc01ab0479006ac035401f30373007cc112c01f3015d007cc039401f3005d007cc05ac01f3016d007cc11c401f3015b007cc063c0b1100d580b8803560bb200d5822480356019600d580228035602aa00d582368035602da00d580b48035602f600d580c9813a201a703830069c0b2c01a707df0069c1f8c01a7007d0069c124c01a702d50069c0ff401a702950069c06ac01a700d3006ac0ed40b6900d381658034e0fbe00d381928034e0b3600d380d58034e0fc600d382e58034e0c2200d3831d8034e059e00d381c18034e00fa00d382498034e05aa00d381ff8034e066e00d381688034e06ce00d381918034e088600d383608034e07aa00d380e58034e070e00d382078034e085200d382198034e0aea00d382038034e087600d3820f8034e080a00d382be8034e089a00d383c18034e05ca00d3820d8034e083a00d3817c8034e079600d382bf8034e060200d3821a8034e085a00d382f78034e0eca00d380828034e01f200d3828f8034e0a3a00d383278034e089600d381b98034e089200d380698035601aa011382fc8044e01de03a6807cc0b4401f30367007cc0b3c01f30323007cc0c9401f30443007cc107c01f30405007cc0b2c01f307df007cc1b0401f303d5007cc166c01f301ab007cc1f8c01f305cb007cc0b9401f30783007cc0e0c01f3007d007cc124c01f302d5007cc0ffc01f30337007cc184401f3063b007cc106c01f303cb007cc0c0401f30435007cc10b401f305ef007cc0e1c01f3040f007cc10a401f30433007cc15d401f30407007cc10ec01f3041d007cc072c01f30765007cc01dc01f301e3007cc0bbc01f305f7007cc176401f305b7007cc0a5401f3034d007cc0e9401f300f90089c06a4022705ab0089c13740227035701c2403e605a200f981b3803e6059e00f98191803e6064a00f98221803e6059600f983ef803e60d8200f981ea803e60bb200f980d5803e60fc600f982cd803e60c2200f9817c803e6022600f98179803e6074a00f9820f803e6080a00f982e5803e605ca00f983c1803e6070600f9803e803e6092600f9816a803e607fe00f9819b803e60c7600f9820d803e6079600f98180803e6086a00f98216803e60bde00f981c3803e6081e00f98214803e6086600f982ba803e6080e00f9821d803e6083a00f980e5803e60eca00f981dd803e603c600f98177803e603ca00f98175803e60b6e00f981f0803e6052a00f982be803e6089a00f981a6803e6096e00f9816d803e60b3e00f982af803e6034a00f98029803e6047600f9811a803e609be00f98266803e60ada00f98224803e6080200f98143803e6008a00f980ba803e6006600f98236803e601f20458803ec176400fb01ab003ec0b2c00fb07df003ec1f8c00fb0325003ec166c00fb05b7003ec172c00fb02d1003ec0d9c00fb02cf003ec0c8c00fb0443003ec1b0400fb03d5003ec0a5400fb01cb003ec0e0c00fb0387003ec103c00fb0429003ec10cc00fb0575003ec101c00fb043b003ec107c00fb0405003ec0d3400fb0783003ec18c400fb075f003ec0b9400fb041d003ec194400fb02cd003ec09ec00fb0277003ec0eec00fb069d003ec199c00fb056d003ec0bfc00fb05f1003ec0e6400fb0611003ec0b6c00fb007d00afc057c02df058300b7c05c402df058f00b7c167c02dd01ab8165806ae0fbe01ab81c1806ae0dfa01ab816a806ae035601ad832f806b6049a01ad824981f8a0357065700d5c10b40357043500d5c0c04035703cb00d5c0b440357037500d5c0ddc0357036700d5c0b3c0357032300d5c0c940357044300d5c0b2c035707df00d5c1b04035703c100d5c06ac035b07e300d6c0f54035b059b00d6c09fc035b041b00d6c073c035b021b0129406ae078201ab80e6806ae0e5e01ab832b806ae085a01ab821a806ae060201ab81e5806ae060601ab8168806ae06ea01ab81bb806ae072a01ab837e806ae057201ab80e5806ae06ce01ab8167806ae064601ab8192806ae088601ab820f806ae080a01ab82ba806ae059601ab83ef806ae0d8201ab82be806ae089a01ab81a6806ae0f0601ab81c1806ae041601ab820a806ae0b0201ab83e7806ae00ee01ab8081806ae035601ad8161806b6049e01ad8396806b6056201ad8129806b6054201ad835e806b60b26060480d5c072c035702d100d5c0d9c035702cf00d5c0c8c0357032500d5c110c0357057500d5c195c0357042d00d5c10d40357030100d5c1bf4035702cb00d5c1f7c035706c100d5c082c0357041500d5c1604035707cf00d5c02fc0357015100d5c0f04035703cb00d5c0c0c035703bb00d5c0b4c0357037500d5c0ddc035701ad00d5c0e540357078300d5c0924035705f500d5c06ac049702cd0125c09e4049702750125c09fc0497056d0125c15bc049706290125c1644049702b10125c0a8404b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x295001cc16dc007305bb001cc18ec007300d3001cc085c0073007d001cc07b4007305a3001cc0ac4007302cf001cc0e0c00730493001cc0b54007303ff001cc0cdc007303fd001cc078c007301e5001cc1764007301cb001cc0b4400730367001cc0c8c00730443001cc107c00730405001cc15d4007306c1001cc0e1c0073040f001cc10a400730433001cc15f40073044d001cc1e0c00730079001cc023c00730171001cc035400730415001cc105c007302e9001cc0bb4007302f5001cc0bc400730435001cc10b400730425001cc17bc00730039003dc0e2c00f70449003dc011400f70155003dc05b400f70169003dc0b0400f70161003dc064c00f70621003dc168400f7040d003dc162400f701e1003dc099c00f70099003dc05ec00f704a9003dc14d400f70687003dc08ac00f7060b003dc173c00f70695003dc110400f703a7003dc0c7400f70285003dc016c00f700eb022c400e60596003983ef800e6064a003982cd800e60356003983f1800e60b960039814a800e60b6e003982dd800e601aa0039820a800e6086a00398216800e60bde00398069800e6042e00398178800e600fa003980f6800e60b460039817a800e603c600398176800e603ca00398174800e60706003981c3800e6081e00398214800e608660039820b800e602e200398055800e600f6003981dd800e60c7600398158800e6059e00398249800e605aa003981ff800e6066e003981fe800e60bb2003980e5800e605a2) (ReplayFast.packedGroup 1 0x7303bb001cc0b2c007307df001cc0c940073059b001cc06ac007307e3001cc172c0073))))
def a1 : List (Nat × Nat) := [(28,0x381869425e0ff078038405e021), (62,0x1a507f83c017c021), (105,0x1a507f83c01a0021), (213,0x6941fe0e5)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x398221800e60d82003981ea800e6052a003980e5800e60aea003982be800e6089a003981da800e60b76003982d1800e6042e0039831d800e60072004183888010605ba0041816f801060c4a004181718010605c20041821680106086a004181808010607960041832080106060600418085801060776004180208013e00b2004f81b98013e0896004f80728013e02ba004f80348013e00da004f802f8013e009e007980ab801e60c06007982c4801e600c2007980c4811ca00bf03cb002fc0c0c00bf01ab002fc15f400bf044d002fc0b3c00bf03ff002fc0cdc00bf044b002fc039400bf0109002fc0b2c00bf07df002fc1b0400bf02d1002fc0d9c00bf0323002fc0c9400bf0443002fc15d400bf0581002fc072c00bf041f002fc101400bf0505002fc141c00bf07bd002fc033400bf00c9002fc03cc00bf03a7002fc106400bf05fb002fc00cc00bf005f003cc06340d25006d814a801b60566006d8189801b6095a006d81e7801b6056a006d818e813e200d302cf0034c013400d303110034c180c00d303cf0034c01ac00d3031f033540166035600598165801660fbe00598192801660b36005983f1801660b96005981c18016600fa005982498016605aa005981fe8016607fe005980698016605620059814a801660b6e005982dd801660c760059801c8016603ca0059816e8016603c60059816f8016605a2005981b380166059e00598191801660886005983608016607aa005983128016605c6005980f6801660b4600598170801660e2200598216801660aea0059810b8016603960059821a80166060200598320801660082005981e5801660606005981dd80166020e005980b980166021200598085801660b020059819b801660bb20059820f80166080a005982be80166089a005983c1801660892005980658016602aa0059802c801a60c0600698034801b600c2006d8035801b600da007981f3801e600f2007b80c7801ee0722007b82c4801ee0d2a007b82fd801ee0302007b80bd801ee0f52046a803cc145c00f30793003cc0c5c00f30505003cc0c44079d00598165801660fbe00598192801660b36005980d5801660fc6005982e58016607060059803e8016609260059816a8016607fa005981688016606ce0059816780166064600598221801660d82005981ea80166007200598312801660bb2005981ff80166066e005982be80166089a0059838880166085a0059821a801660602005981e5801660606005982248016602aa0059814a801660b6e005982dd8016605c6005980658016601a600598158801660c76005980f28016605ba005980f18016605be005980f6801660b4600598170801660aea0059810b8016603960059832080166008200598084801660b020059820f80166080a005981a6801660f5e0059802380166009a0059823780166102a00598282801660ac6005980bc8016605ce0059818980166070a0059820c801660aa2043e8020c0b44008303670020c1c440083042d0020c10d4008303010020c0f2c008303030020c0eec008301730020c0b3c008303370020c17640083057d0020c1134008300590020c0dcc008304490020c032c008301550020c05b4008301690020c0584008301930020c180c008305890020c01041029005981688016606ce0059838880166085a0059821a801660602005981e5801660606005981dd8016602e60059816780166066e005982ec801660afa00598226801660896005980728016602ba005980b68016602d6005980ad8016602b2005982c4801660c06005980c78016600b20472801cc0b2c007307df001cc0c940073059b001cc06ac007307e3001cc172c00730295001cc16dc007305bb001cc18ec007300d3001cc085c0073007d001cc07b4007305a3001cc078c007301e5001cc072c00730383001cc0e1c0073040f001cc10a400730433001cc0b4400730367001cc0b3c00730323001cc110c00730575001cc101c007306c1001cc1e0c00730039003cc0c0c00f303cb003cc0c0400f30417003cc10d400f3057f003cc10b400f30431003cc10ac00f307ab003cc17bc00f3010503b1400e60596003983ef800e6064a003982cd800e60356003983f1800e60b960039814a800e60b6e003982dd800e60c7600398069800e6042e0039803e800e603da003982d1800e6059e003981c1800e609260039816a800e607fe0039819b800e603c6003980f2800e6039600398168800e606ce00398191800e608860039820f800e6080a003982be800e6089a003983c1800e600720079803c801ee06e6007b8225801ee00f6008382ca8020e0c660526803dc06ac00f7063b003dc176400f701cb003dc0b4400f70367003dc0b3c00f70323003dc0c9400f70443003dc107c00f70405003dc15d400f702cb003dc1f7c00f706c1003dc1e0c00f705ef003dc020c00f7042d003dc104400f7042f003dc18cc00f70435003dc10dc00f70519003dc0c0400f70415003dc057400f70043003dc190400f70581003dc039400f703a7003dc040c00f70473003dc00cc00f7018d003dc0f6c00f7002d02fd401e6007200798165801e60fbe00798192801e60b36007980d5801e60fc6007982e5801e6052a007982db801e60b760079831d801e601a60079810b801e600fa007980f6801e60b4600798167801e6070600798249801e605aa007981ff801e6066e007980f1801e603ca007982ec801e6039600798168801e606ce00798191801e608860079820f801e6080a007982ba801e60d82007982be801e6089a007983c1801e608920079803c801ee0bde007b8216801ee0822007b8217801ee086a007b821b801ee0826007b8022801ee0602007b820a801ee02aa007b828c801ee0c82007b82c0801ee0196007b802d801ee0206007b8237801ee074e007b80bc801ee0052007b83e2817ea00f301ab003cc072c00f302d1003cc0d9c00f302cf003cc0c8c00f30325003cc110c00f3041f003cc101400f30783003cc148c00f30765003cc01140821) (ReplayFast.packedGroup 3 0xd3001cc0ac4007300390027c0b94009f041b0027c1074009f06510027c0f2c009f03010027c10d4009f042d0027c17bc009f07650027c0414009f01710027c0104009f02f90027c0f1c009f02030027c081c009f004f002cc1ebc0c6d004f831e818fa0083043b0020c10740083041b0020c0ac40083057f0020c147c0083051d0020c193c008307950020c112c008302f70020c0dcc0083020f0020c1124008300cb0179400e601a600398158800e6059e003981c1800e60596003983ef800e60fc60039803e800e609260039816a800e607fe0039819b800e607fa003980f1800e603ca003980f6800e60bb2003980d5800e6064a003982cd800e60b6e003982e5800e605a2003981b3800e60646))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ab001cc1f8c007305cb001cc0b4400730367001cc0b3c00730323001cc110c007306c1001cc0f54007301cb001cc0e0c00730387001cc103c00730429001cc10cc00730575001cc101c0073043b001cc107c00730405001cc15f40073044d001cc0d3400730783001cc01f400730493001cc078c007302d5001cc0ff4007303ff001cc0cdc0073) (ReplayFast.packedGroup 0 0x7302cb001cc1f7c00730325001cc166c0073))))
def a2 : List (Nat × Nat) := [(28,0xd283fc1e0021), (32,0xe846c52aa05381c80e006882440dc064030013c03e00e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d81b3800f6059e003d8191800f6064a003d8221800f6083e003d8165800f60fbe003d8360800f6069a003d83c1800f60706003d8150800f6007a004f802c8013e0206004f80348013e0602004f821a8013e085a004f82e18013e0db2004f81e88013e07e6004f82048013e075e004f813f8013e0ebe004f83248013e03c6004f8027801f60436006c8034c15d400d30581037240166054200598157801660356005981688016606ce0059801c801660cbe005981cb801660782005980e580166059e0059819180166064a00598221801660aea0059820f801660596005983ef801660d82005981a68016600b2006983fe801a60d4a00698034801f60436007d810a801f60812007d836c801f6085a007d821a801f60c8203008034c0b4400d303670034c0d3400d307fd0034c0a8400d301ab0034c00e400d3065f0034c0e5c00d303c10034c1a9400d307dd0034c0ed400d302cf0034c0c8c00d303250034c110c00d3041f0034c0e0c00d303e30034c01a400fb06bf003ec095c00fb0409003ec0e8c00fb0659003ec200400fb04e3003ec1c2400fb069f0346401660542005981578016605a2005981b380166059e0059819180166064a0059822180166083e0059802c801f600d2007d8204801f600da007d81f9801f60b86007d8216801f600f6007d8180810d200f7042d003dc0fcc00f70039003dc197c00f702d1003dc0d9c00f701ab003dc0f0400f7034d003dc0f8c00f7056f003dc0b2c00f707df003dc1b0400f70383003dc0e1c00f7040f003dc10a400f70433003dc0b3c00f70323003dc0c9400f70443003dc15d400f70407003dc017c00f70397003dc072c00f70783003dc15f400f703cb003dc1b9400f7041b003dc061c00f70151003dc02fc00f7019b003dc068400f707cd003dc1bc400f703ed003dc0fa400f70279003dc0ff400f7056d003dc01e400f7014d003dc04ac00f70121003dc0f3c00f705fb003dc02e400f7052b003dc025400f70185003dc191400f7018b0363401e607e6007980d0801e60aea0079827f801e602660079809c801e60bf6007981e7801e6013e00798295801e60162007980cc801e60c8a007980bb80e8200db01ab0036c0b4400db03670036c00e400db065f0036c0e5c00db034d0036c0e0c00db03af0036c09fc00db07b10036c1d7c00db0493016a401a60542006980d5801a605a2006981b3801a600720069832f801a6072e006981e0801a6039600698167801a6064600698192801a60886006982ba801a60596006983ef801a60d82006981a6801a60db200698042801a6085a006981f9801a6086a0069813f801a60602006981f7801a607da0640802cc0b2c00b307df002cc1b0400b30383002cc0e1c00b3040f002cc10a400b30433002cc0b4400b30367002cc0b3c00b30323002cc0c9400b30443002cc15d400b30407002cc017c00b302a1002cc0a7c00b30039002cc197c00b301ab002cc072c00b3041f002cc1e0c00b302b1002cc190c00b300590034c054400d304090034c1b6400d300850034c10b400d303f30034c10d400d303010034c189c00d3077503a34017e0286005f820d815fa00b30039002cc197c00b30219002cc084c00b302b1002cc0abc00b301cb002cc0b4400b30367002cc0b3c00b30323002cc0c9400b30443002cc107c00b30405002cc15d400b307c7002cc1eac00b307c90180400f60542003d80d5800f605a2003d81b3800f60072003d832f800f6072e003d81e0800f60396003d81c1800f6070e003d8207800f60852003d8219800f6059e003d8191800f6064a003d8221800f60aea003d8203800f6083e003d8202800f60596003d83ef800f60d82003d82be800f6089a003d81a6800f60532003d801e8016600fe0059804080166096e005981f9801660812005981d78016604fe005982d2801660ebe0059838f801660926005980f28016605aa005983c38016605620059810d80166043200598027801660206005983968016600820059818080166028607aa8027c00e4009f01cb0027c0e0c009f03870027c103c009f04290027c10cc009f02d10027c0d9c009f02cf0027c0c8c009f03250027c110c009f05750027c101c009f041f0027c1014009f02cb0027c1f7c009f06c10027c1e0c009f05c10027c106c009f01430027c1b94009f060f0027c0c04009f04350215400e60356003980e5800e60706003981c3800e6081e00398214800e6086600398168800e606ce00398167800e6064600398192800e60886003982ba800e6080e0039821d800e6083e00398202800e60596003983ef800e60d82003982be800e6089a003981a6800e60f060039814a800e60fc6003981ea800e60b36003982e5800e60b6e0039801c8013e0782004f81cb8013e04fe004f83e18013e0ebe004f838f8013e0926004f80f28013e03c6004f816a8013e07fe004f83c38013e066e004f810d8013e0432004f81728013e0836004f820e8013e05d6004f81778013e05f2004f817b8013e05e6004f81e58013e0dc2004f82bf8013e0082004f81808013e0f96004f80828013e086a004f82168013e009e005982d080166008e00598026801660a32005982b18016600b604008027c15f4009f044d0027c0b2c009f07df0027c1b04009f02d10027c0d9c009f02cf0027c0c8c009f03250027c110c009f041f0027c1014009f03830027c0e1c009f040f0027c10a4009f04330027c15d4009f04070027c072c009f01ab0027c0f54009f059b0027c1f8c009f034d0027c0a54009f05b70027c00e4009f027f0027c1d7c009f04930027c0b54009f03ff0027c0cdc009f03970027c1e1c009f021b0027c172c009f02e50027c10ec009f041d0027c1f0c009f02f90027c1b84009f00410027c0414009f03c10027c1c7c009f02190027c106c009f057f0027c1f2c009f02f70027c078c009f02ef0027c0794009f02eb0027c1e0c009f00610027c01ac009f05190027c0114009f00430027c153c009f03a70027c0394009f02850027c00cc08b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5982078016608520059821980166059e0059819180166064a00598221801660aea0059820380166083e00598202801660596005983ef801660d82005981a6801660f060059821a80166085a005982f6801660eca0059803b8016600ea00598062801660b820059802c801fe00fa007f8204801fe0ba6007f83f3801fe0222007f808a801fe0836007f8380801fe0872007f83fe801fe0d4a007f829e801fe07e6007f83f4801fe054a007f83f5801fe0ada007f83fb801fe013a007f82c38168200fb0039003ec197c00fb03c1003ec06ac00fb02d1003ec0d9c00fb02cf003ec0c8c00fb0325003ec110c00fb034d003ec1e0c00fb0383003ec150400fb006d003ec0f8c00fb03f3003ec15bc00fb06dd003ec068400fb019f003ec106c00fb056d003ec0e8c0cb10059803a8016600720059832f801660396005981c180166070e00598207801660852005982198016605a2005981b380166059e0059819180166064a00598221801660aea0059820380166083e00598202801660596005983ef801660d82005983c180166056200598316801660fca00598204801660436005e8027c0eec009f003d0027c00e4009f01ab0027c072c009f02d10027c0d9c009f02cf0027c0c8c009f03250027c110c009f041f0027c1014009f02cb0027c1f7c009f06c10027c1e0c009f01030027c0414009f00690027c0c04009f04350027c10b4009f05ed03b2400f60072003d832f800f60356003d80e5800f605a2) (ReplayFast.packedGroup 1 0x5981dd80166007a005980d58016605a2005981b38016600720059832f80166072e005981e0801660396005981c180166070e))))
def a3 : List (Nat × Nat) := [(28,0x6941fe021), (30,0x1d0434a0ff037013c06202f), (39,0x1c0c34a14f07f81b809e02f), (44,0x1c0cd381a507f81b809e02f), (47,0x6c5070017c09e01f), (52,0x358969823c04f01f008003e00e), (54,0x34a0ff0680304160091), (60,0x1ac4c465a60d985e02c014006001f40f206102f016007c020), (61,0x1d04d626230d283fc1c00d006002c00dc04f), (62,0x741377988834a14007f8340122030)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f80368013e0e22004f81f98013e0b86004f82938013e009e00598166801660fa6005982968016600c605a08027c0b44009f03670027c0b3c009f03230027c0c94009f04430027c1e0c009f02cb0027c1f7c009f06c10027c00e4009f01cb0027c0e0c009f03870027c103c009f04290027c10cc009f05750027c101c009f003d0027c0c0c009f05c10027c040c009f03cb0027c0c04009f057f0027c06ac009f065f0027c0e5c009f03c10027c0d34009f071f0027c0fb40f55003d8168800f606ce003d8167800f60646003d8192800f60886003d820f800f60776003d802c800f60542003d8041800f6085a003d801e8013e0562004f80478013e009e04088047c10d4011f03010047c0f2c011f01ab0047c0b44011f03670047c00e4011f065f0047c0e5c011f03c10047c0d34011f01110047c045c011f04370047c106c011f07fd0352400f60f06003d8165800f60fbe003d8360800f605a2003d81b3800f6059e003d8191800f6064a003d8221800f60396003d801c800f60106003d8216800f6086a003d8180800f600d2003d8081800f602a2003d81e5800f600b2003d8150800f6007a008f81dd8023e0356008f832f8023e072e008f820f8023e080a008f82ba8023e0afa008f82268023e0706008f83968023e066e008f83268023e07fe008f816a8023e0922008f83ee8023e0836008f83138023e059a008f83b48023e0e8603f28041c0164010702a10041c00f4010703bb0041c06ac010702d10041c0d9c010700390041c197c010703970041c0f04010701cb0041c0e0c010703870041c103c010704290041c10cc010702cf0041c0c8c010703250041c110c010705750041c101c0107041f0041c1014010702cb0041c1f7c010706c10041c15f40107044d0041c1e0c010705ed0041c1c3c0107079d0041c1f84010702d50041c1024010704910041c16f4010707dd0041c0fcc0107005f0041c09fc010707430041c1e5c0107007b0041c190c0107072d0041c147c0107051d0041c05440107003b0041c0c04010700830047c106c011f07950047c1eec011f07010047c153408710083801c8020e0cbe008381f98020e04fe008381508020e0356008381688020e06ce008381cb8020e0782008380e58020e059e008381918020e064a008382218020e0aea008381658020e0fbe008383608020e0706008381c38020e081e008382148020e0afa0083827e8020e0a02008381948020e06620083823b8020e0106008f80948023e0256008f821c8023e0c96008f82a681c72010703cf0041c0c84010705110041c0134010700db0041c0c140991007b802f801ee02a6007b8081801ee0b82007b828a801ee0a06007b820d801ee09fa007b8280801ee061e007b818d80f3a00b3003d002cc0eec00b30039002cc197c00b301ab002cc072c00b30383002cc0e1c00b3040f002cc10a400b30433002cc0b4400b30367002cc0b3c00b30323002cc0c9400b30443002cc15d400b30407002cc107c00b302cb002cc1f7c00b306c1002cc016400f7070f003dc1e7400f707e1003dc0b5400f70409003dc124400f707dd003dc017c00f70083003dc174c00f70101003d4020e00720083832f8020e0356008381c18020e0f3a0083816a8020e0922008383ee8020e05a2008381b38020e059e008381918020e064a008382218020e083e008383f08020e0812008381a68020e0a8e008381e08020e0396008381c38020e081e008382148020e0866008382ba8020e080e008381658020e0fbe008383608020e0f06008381588020e0f2e0083808b8020e07c6008381668020e04fe0083820d8020e0ade008382e08020e017e06dc803dc00e400f701cb003dc0b4400f70367003dc0b3c00f70323003dc0c9400f70443003dc15d400f702cb003dc1f7c00f706c1003dc1e0c00f705d3003dc00ec0c850059801e8016607760059801c801660356005980e58016605a2005981b380166059e0059819180166064a0059822180166083e00598202801660aea00598165801660fbe00598360801660afa00598226801660f060059821680166086a005981808016600d2005980818016600b2007b8204801ee0fc2007b8027801ee0c9a007b815881cb200b30783002cc0b2c00b307df002cc1b0400b302d1002cc0d9c00b302cf002cc0c8c00b30325002cc110c00b301cb002cc00e400b30435002cc0c0400b30069002cc040c00b300bf002cc00ec00b30575002cc160400b303cb002cc107c00b30405002cc020400b3051f002cc147400b304f3002cc143c00b30305002cc0c34074d004f83c18013e0596004f83ef8013e0d82004f81688013e06ce004f81678013e0646004f81928013e0886004f80e58013e0072004f82168013e086a004f81808013e00d2004f80818013e055e004f80d58013e0cbe004f81cb8013e0782004f82ba8013e069a004f81c18013e0a82004f80368013e00f6004f83fe8013e07d6004f838f81902007b03bb001ec0abc007b01ab001ec0b44007b0367001ec00e4007b065f001ec0e5c007b03c1001ec072c007b02cf001ec0c8c007b0325001ec110c007b041f001ec1014007b0575001ec0b2c007b07df001ec1b04007b034d001ec1e0c007b0383001ec00f4009f004f002cc0164010703010041c0f2c010705810041c1b8c010700770041c02fc010705230041c149c010705970041c0ac40107007f0041c10b4010700810041c1024010705410041c01b40107007b0041c1ff4010703eb0041c1c7c0c81008181588020600720081832f802060356008181688020606ce0081816780206064600818192802060886008181a6802060f06008181c18020602220081808a80206022e0081821b8020608260081820d80206076a008183fe802060aaa008181d88020607e6008183f480206054a008183f5802060ada0081804a802060142008182bc81bb200ff01ab003fc072c00ff02d1003fc0d9c00ff02cf003fc0c8c00ff0325003fc110c00ff041f003fc101400ff0783003fc17b40ec9) (ReplayFast.packedGroup 3 0x5a0802cc0ac400b3003d002cc0c0c00b303cb002cc0c0400b301ab002cc0b4400b30367002cc00e400b3065f002cc0e5c00b303c1002cc0e0c00b30387002cc103c00b30429002cc10cc00b302cf002cc0c8c00b30325002cc110c00b30575002cc101c00b3043b002cc107c00b3034d002cc013c00b30409002cc044400b30117002cc1c0400b3041d002cc1ff40d49004f801e8013e0606004f81e58013e0602004f821a8013e085a004f81688013e06ce004f81678013e0646004f81928013e0886004f83c18013e0596004f83ef8013e0d82004f801c8013e0396004f81c18013e070e004f82078013e0852004f82198013e0aea004f82038013e0b82004f805f8013e00ee004f80d58013e0fc2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5983ef801660d82005981c180166070e00598207801660852005982198016605a2005981b380166059e0059819180166064a00598221801660aea00598203801660afe005983c1801660072005980e5801660b820059832f8016603560059820f80166069a0059802c8020e0542008382a08020e0a8e008382048020e0e22008382f38020e0f6a) (ReplayFast.packedGroup 0 0x59801e801660606005981e58016606020059821a80166085a005982f6801660596))))
def a4 : List (Nat × Nat) := [(30,0x7030d283fc0dc04f), (39,0x6941fe0d005802440dc04f), (44,0x1a507f81b80a204f), (61,0x1b14b4c14f07002000a004f01f008003e00e), (63,0x381988834a12e07f81b806002f), (64,0xe826ef32f86942800ff028813c060011), (71,0x197c34a0ff058014409e011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7dd006ac017c01ab041b006ac034c01ab02cd03b44034e007200d380e58034e0ba600d3805e8034e029e00d383c18034e070e00d382968034e0a6200d3827e8034e0b6600d3818a81b42019f00b30067c06ac019f02d10067c0d9c019f00390067c197c019f03970067c0f04019f01cb0067c0b3c019f03230067c0c94019f04430067c107c019f04050067c0b2c019f07df0067c1b04019f07830067c10d4019f03010067c01a4019f003b0067c02fc019f05530067c162c019f04130067c0b340a9900b3801c802ce0cbe00b380d5802ce039600b38168802ce06ce00b38167802ce064600b38192802ce088600b382ba802ce059600b383ef802ce0d8200b383c1802ce070600b38055802ce085a00b3821a802ce060200b381e5802ce0b0200b38034802ce060600b380a8802ce007600b381dd802ce016600cf81f98033e010a00cf83948033e0f3a00cf816a8033e092200cf83ee8033e083600cf80658033e059a00cf813c8033e0c52056c8065c10b4019704350065c0c04019703cb0065c00e40197065f0065c06ac019703830065c1e74019702d50065c1244019707dd0065c106c019703030065c0eec019707830065c0b2c019707df0065c1b04019702d10065c0d9c019702cf0065c0c8c019703250065c110c019701cb0065c01a4019701510065c15d4019705810065c0e5c0197041f0065c1014019707690065c1f5c0197076f02b7402ce015600b38216802ce086a00b38180802ce079600b38181802ce077600b383c1802ce059600b383ef802ce0d8200b38168802ce06ce00b38167802ce064600b38192802ce088600b380e5802ce007200b38034802ce011a00b3801d802ce02a200b382ba802ce0b0200b380d5802ce0cbe00b381cb802ce078200b381a6802ce070600b3813f802ce0d4a00b382a6802ce07de00b3820d802ce082600b380fd802ce04b600b380598032e019600cf825b8033e053a00cf80678034e045e00d382b68034e024e00d384088034e09f600d383a38034e0eea00d382498034e03ca00d383018034e05aa00d382088034e008e00d380258034e009a00d381ff8034e0a2200d380bd8034e064200d382f1813ba019f02d10067c06ac019f03830067c0d9c019f00ab0067c0d34019f00390067c197c019f03970067c0f04019f027f0067c1a94019f042d0067c1534019f04130067c0fbc019f01fb0067c096c019f02cb0067c1f7c019f06c10067c0b3c019f03230067c0c94019f04430067c15d4019f04350067c0c04019f05810067c1e0c019f01cb0067c01a4019f01510067c02cc019f00cb0067c12dc019f029d0067c0234019f003b0067c0f2c019f03030067c00f4019f057d0067c1134019f04c10067c1aac019f04110067c033c01a706e10069c1dd401a703370069c026407fd00cf80d58033e05a200cf81b38033e071600cf815f8033e007200cf832f8033e072e00cf80e58033e059600cf83ef8033e0d8200cf82be8033e089a00cf83c18033e059e00cf83268033e0e5600cf83018033e089200cf80238033e009600cf819d8033e09de00cf801481d120197042d0065c10d4019703010065c0f2c0197041b0065c00e40197065f0065c09fc019703030065c0eec019707830065c0b2c019707df0065c1b04019702d10065c0d9c019702cf0065c0c8c019703250065c110c019701cb0065c01a4019701030065c0544019705750065c16040197003d0065c06ac019703970065c0f040197041f0065c10140197057d0065c1134019702990065c08e4019702330065c15b4019701270065c2044019707470065c1dd4019701e50065c1934019706030065c1044019704490065c01ac0197055d0065c0cec0197033d0065c0e9c0197074b0065c03bc0a6d00b3801c802ce0cbe00b3813f802ce086a00b38180802ce079600b38181802ce077600b380d5802ce05a200b381b3802ce072e00b381e0802ce059600b383ef802ce0d8200b383ce802ce03ce00b3802c802ce0e8600b3804c802ce102200b3811c815b2015701ab0055c0b44015703670055c00e40157065f0055c0e5c015703c10055c0d34015702cf0055c0c8c015703830055c1b64015705bd0055c1c6c0157070f0055c0fcc0157079d0055c09fc015702d50055c1534015703ef0055c1d54015701fb0055c096c015700590055c0264015703990055c156c015705cd01fd4026600720099832f8026604fe009980d5802660fba009981688026606ce009981c180266096e0099839f8130200b301ab002cc0b4400b30367002cc00e400b3065f002cc0e5c00b30383002cc08cc00b306a9025b4013e09fa004f830081402007b01ab001ec0b44007b0367001ec00e4007b065f001ec0e5c007b03c1001ec072c007b0383001ec0e1c007b040f001ec10a4007b0433001ec0b3c007b0323001ec0c94007b0443001ec15d4007b0407001ec10ec007b041f001ec1014007b02cb001ec1f7c007b06c1001ec1e0c007b003d0027c0c0c009f03cb0027c1704009f057f0027c0c04009f01510027c00ec009f01030027c10d4009f042d0027c0164009f051f0027c1474009f07950027c1c04009f00830027c013c01330409004cc174c01330789004cc1b640133071b004cc0fcc0133070f004cc1f740133027f004cc1e740133041d004cc153401330743004cc13f401330501004cc18040871004f81688013e06ce004f81678013e0646004f81928013e0886004f83c18013e0596004f83ef8013e0d82004f801c8013e0396004f81c18013e070e004f82078013e0852004f82198013e0aea004f82038013e007a004f81818013e0b82004f801d8013e0796004f81808013e086a004f82168013e00b2004f80418013e0afe004f80818013e0a3e004f820f8013e080a004f828e8013e0f2a004f83808013e0cbe004f81098013a010700390041c197c010701ab0041c072c010702d10041c0d9c010702cf0041c0c8c010703250041c110c0107041f0041c0d34010703830041c0a84010705410041c174c0811) (ReplayFast.packedGroup 4 0x2cc06ac00b302d1002cc0d9c00b30039002cc197c00b30397002cc0f0400b301cb002cc0b3c00b30323002cc0c9400b30443002cc107c00b30405002cc0b2c00b307df002cc1b0400b3034d002cc1e0c00b300b3002cc033c00b3027f002cc1a9400b3054d002cc0fbc00b301fb002cc096c00b30059004cc10b401330435004cc104c01330301004cc154c0133003b0034401660f060059801c8016605a2005981b380166059e0059819180166064a00598221801660596005983ef801660d82005981c180166070e0059820780166085200598219801660aea005982038016600be005983bb80166007a0059832f801660356005980e5801660afa00598226801660bda005982e9801660076005982e08016600d200598181801660836005981808016607760059837080166087200598387801660f3a005980f38016600b2009983a180266013200d5827e80356047200d58093815b2019f00b30067c00f4019f01ab0067c0b44019f03670067c00e4019f065f0067c0e5c019f01cb0067c0e0c019f03870067c103c019f04290067c10cc019f02cf0067c0c8c019f03250067c110c019f05750067c101c019f02cb0067c1f7c019f06c10067c15f4019f044d0067c1e0c019f03f30067c033c01ab042d006ac17b401ab05d3006ac00ec01ab05c1006ac0c0c01ab03bb006ac1b8401ab070f006ac1e7401ab02d5006ac124401ab))
def a5 : List (Nat × Nat) := [(30,0xd283fc0dc04f), (39,0xddc6c52d3058010006102f0140092020), (44,0x6941fe0cd058014009e011), (65,0xc441a508803fc162050), (85,0x188834a0ff06682c0062011), (101,0x31186942000ff057814009e041), (105,0xc441a507f830010006102f0140060011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b83608012e0f06004b802f8012e0e46004b80758012e085a004b821a8012e086e004b80728012e0602004b83a38012e0796004b80348012e0eea004b82498012e03ca004b80f18012e0606004b820d8012e02a2004b816a8012e0822004b82178012e0776004b81fe8012e07fe004b8025803be088200ef809b803be003e00ef8017803be0e4a00ef8231803be032e05888025c0f2c009703030025c0eec009702d10025c0d9c009702cf0025c0c8c009703250025c110c009707830025c0b2c009707df0025c1b04009701cb0025c00e4009700690025c00ec009707270025c1934009703830025c0e1c009704270025c02a40097008d0025c00f40097065f0025c06ac0097041f0025c1014009705750025c15f40097044d0025c0d64009702930025c10fc009705e30025c03bc0097061d0025c1034009700470025c012c01e7004d0079c090401e702450079c13bc01e7045d0079c112c01e7056f0079c0cac01e703450079c0d2401e701970079c17ec01e70037028b403be007600ef8030803be00d600ef8288803be000200ef81d3803be050a00ef8073803be006604548075c00f401d700390075c06ac01d703830075c0e1c01d7040f0075c10a401d704330075c0b4401d703670075c0b3c01d703230075c0c9401d704430075c15d401d704070075c10ec01d702cb0075c1f7c01d706c10075c15f401d7044d0075c1e0c01d705ed0075c1c4401d706e10075c1b6401d703030075c171c083900e5821a80396013200e581808039602a20068806dc0abc01b70059006dc00e401b7065f006dc023c01b7027f006dc02cc01b7028b006dc06ac01b702d1006dc0d9c01b70397006dc0f0401b701cb006dc0e0c01b70387006dc103c01b70429006dc10cc01b702cf006dc0c8c01b70325006dc110c01b70575006dc101c01b702cb006dc1f7c01b706c1006dc0d3401b70783006dc1e7401b701e7006dc18bc01b70743006dc017c01b70723006dc039401b703b3006dc036c01d704350075c026401d703010075c054400d100e580d58039605a200e581b380396007200e5832f80396072e00e5813f80396070600e583ce8039605aa00e583aa80396069a00e580f3803960ebe00e581c9803960e6a00e581ad80396039200e583bc803960b9a03fa806dc10b401b701ab006dc0b4401b70367006dc00e401b7065f006dc0e5c01b7027f006dc0e0c01b7079d006dc0b5401b70755006dc0d3401b701e7006dc1d7c01b7062f006dc0e4c01b703c1006dc0e1c01b7040f006dc127401b70365006dc0d8c01b7035f006dc036c01cb029d0072c12dc01cb05cd0072c06ec01cb01b10072c1d2401cb06cb0072c12c401cb07410072c0774093d00db81688036e069a00db801c8036e0cbe00db813f8036e035600db81b38036e03ce00db83af8036e06c200db81b18036e06ca00db81c98036e093a00db81ac8036e070600db81c38036e084a00db83178036e0f3a00db82d08036e081a00db814c8036e0e7e073c806ac175401ab0501006ac04dc01ab0131006ac0f3c01ab012302fc4032e035600cb81688032e06ce00cb801c8032e0cbe00cb81cb8032e059e00cb81918032e064a00cb82218032e059600cb83ef8032e0d8200cb81818032e083600cb81dd8032e09fa00cb82808032e0e3a00cb809b8032e0c9600cb809580f3a01330575004cc10d401330437004cc0c04013306d7004cc106c0795008f802c8023e0072008f832f8023e0396008f81688023e06ce008f81678023e0646008f81928023e0886008f82ba8023e0596008f83ef8023e0d82008f81a68023e0f06008f81f98023e0132008f82168023e086a008f80478032e086e00cb81808032e079600cb82c08032e00d200cb80a88032e007600cb80698032e019e00cb806580356059a00d5813e803560dae041a8069c0a2c01a7041f0069c101401a700850069c1b3401a704f30069c143c01a704030069c007c01a7000101e74033e007200cf80e58033e05a200cf81b38033e059e00cf81918033e064a00cf82218033e059600cf83ef8033e0e520726804cc0fcc01330059004cc00f4013302af004cc06ac013302d1004cc0d9c01330039004cc197c01330397004cc072c01330383004cc0e1c0133040f004cc10a401330433004cc0b3c01330323004cc0c9401330443004cc15d401330407004cc0b2c013307df004cc1b040133057d004cc113401330783004cc17b4013300990067c02cc019f07890067c00ec019f05c10067c0c0c019f06e10067c1c3c019f00cf0069c1e7401a703b50069c1d5405a900cf81688033e06ce00cf81678033e064600cf82be8033e089a00cf80d58033e0bda00cf801e8033e064a00cf82218033e0f0600cf81658033e0fbe00cf83608033e007200cf80e58033e070600cf81c38033e081e00cf82148033e086600cf82ba8033e080e00cf81f98033e0f1200cf801d8033e0b8200cf81818033e0dc200cf83878033e077600cf804c8033e0b7a00cf832f8033e072e00cf802f8033e083600cf83b48034a016701ab0059c0b44016703670059c00e40167065f0059c0e5c016703c10059c0d34016702b10059c0fb40f71009981f9802660b7a0099801c802660cbe009980e5802660706009981c380266081e00998214802660866009981688026606ce0099816780266064600998192802660886009982ba80266080e00998165802660fbe00998360802660f06009981668026604fa0099813c8026604ea0099802f802660eba0099817f8026608360099836e80266017e05c0802cc06ac00b302d1002cc0d9c00b30039002cc197c00b30397002cc0f0400b301cb002cc0e0c00b30387002cc103c00b30429002cc10cc00b302cf002cc0c8c00b30325002cc110c00b30575002cc101c00b302cb002cc1f7c00b306c1002cc0d3400b30783002cc0164013302b1004cc023c01330117004cc0fbc013303e3004cc10b4013302cd004cc09f40133027f004cc0bfc013300ab004cc106c013306dd004cc02fc0b81) (ReplayFast.packedGroup 3 0x25803580096002e00258012803ce003e00f3830e803ce080200f381d3803ce0bc600f38023803ce069600f380668113a01df00390077c072c01df02d10077c0d9c01df02cf0077c0c8c01df03250077c110c01df041f0077c101401df003b0077c154c01df02cb0077c1f7c01df06c10077c1e0c01df05110077c157401df004d0077c0e9c01df061d0077c0a1401df00e70077c018408a9004b806d8012e055e004b802c8012e0072004b832f8012e011e004b813f8012e0166004b81458012e0356004b81688012e06ce004b81cb8012e0782004b80e58012e0706004b81c38012e081e004b82148012e0866004b81678012e0646004b81928012e0886004b82ba8012e080e004b81658012e0fbe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4130012c0c04004b03cb0012c1604004b00690012c0c0c004b003b0012c1b84004b05530012c109c004b02dd0012c0b7c004b00250035c157400d700ef0035c00cc074d002581c180096070e00258213800960396002581688009606ce00258167800960646002581928009608860025820f80096080a00258165800960fbe0025836080096069a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3230012c0c94004b04430012c107c004b04050012c15d4004b02cb0012c1f7c004b06c10012c15f4004b044d0012c1e0c004b03870012c0e0c004b04350012c10dc004b) (ReplayFast.packedGroup 0 0x12c00f4004b00390012c06ac004b01cb0012c0b44004b03670012c0b3c004b))))))
def a6 : List (Nat × Nat) := [(18,0x32f86941fe0cc06402e816c0ae032014009e011), (37,0x34a0ff07002c009e011), (44,0x34a0ff06682c009e011), (71,0x34a0ff06002c009e011), (76,0x65f2d305801c00cc04001780a0020), (89,0xd284001fe0ce06602c00a2011), (101,0xdde1a50b004001fe0e006602f816008002f014009a040), (103,0xd284401fe0ae028010405c011), (105,0xb4c110042014009a041017808002200e), (106,0x1bb8d8a5a60b002000c205e028013c09a020), (109,0x34a0ff05802bc09e011), (114,0x32f96981c00cc04001780a004f01f008003e00e), (117,0x188834a0ff07002b809e011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf82218003e083e000f80128003e0812000f83f08003e0e22000f83708003e0606000f81e58003e0602000f83808003e02ce000f80b28003e08fe000f801c8003e0cbe000f81cb8003e0782000f81c18003e070e000f82078003e0852000f81a68003e006a000f821c8003e001e002b8218800ae0056004b83fe8012e0fba004b810d8012e0746004b80f48012e03aa004b81f18012e04ae004b82718012e0d3e068c8015c0b44005703670015c0c0c005703cb0015c0c04005707010015c0b3c005703230015c0c94005704430015c1e0c005702cb0015c1f7c005706c10015c00e4005701cb0015c0e0c005703870015c103c005704290015c10cc005705750015c101c005705c10015c040c005700e10015c03dc005701510015c15fc0057003d0015c10ec0057041f0015c10140057057d0015c10740057061b0015c012c005700ff0015c039c005700e30015c0e9c005706970015c17e40057002b002cc047c00b304fb002cc11a400b300f1002cc148400b3017d02854012e0876004b820e8012e0606004b81e58012e0602004b83808012e083e004b82028012e0a6e004b80648012e019a004b821e8012e074e004b83868012e09f6004b80948012e01ae004b81e78012e003204f48007c0e0c001f03870007c103c001f04290007c15f4001f044d0007c06ac001f042d0007c17b4001f003d0007c0b44001f03670007c0b3c001f03230007c0c94001f04430007c107c001f00250007c1024001f07e10007c1c44001f06e10007c0c0c001f03cb0007c0c04001f07010007c00d4001f04390007c1e0c001f02cb0007c1f7c001f06c10007c00e4001f01cb0007c10cc001f05750007c101c001f05c10007c040c001f01510007c15fc001f065f0007c10ec001f04050007c0d34001f000f0025c170c009700730025c0fcc009703af0025c09fc0097006d0025c1d7c0097021b0025c124c009701e30025c10740097061b0025c0b540097042b0025c0ffc0097004b002cc016400cb05370032c032400cb00cd0032c10f400cb05f90032c0e9c00cb070d0032c0a1400cb04550032c1a6400cb04fb0032c006400cb018f03cc401660afe0059820f80166080a0059807f8016601ce00598071801660802005981d3801660bf2005981a5801660aae0059808f80166000a0059827d80166026e03ce801ac0b44006b0367001ac0b3c006b0323001ac0c94006b0443001ac1e0c006b02cb001ac1f7c006b06c1001ac00e4006b01cb001ac0e0c006b0387001ac103c006b0429001ac10cc006b0575001ac101c006b0303001ac1704006b0151001ac15fc006b041f001ac0094006b0409001ac06ac006b065f001ac0e5c006b03c1001ac10ec006b034d001ac0fac006b0219001ac1074006b03ed001ac0b3401a9000f81688003e06ce000f81678003e0646000f81928003e0886000f83c18003e0596000f83ef8003e0d82000f801c8003e0396000f81c18003e070e000f82078003e0852000f82198003e0aea000f82038003e0afa000f82268003e0356000f82168003e0bda000f801e8003e0dc2000f81818003e0b82000f80818003e00ee000f807b8003e02a2000f82bf8003e02ce000f80b28003e08f6000f832f8003e072e000f821d8003e083e000f82028003e069a000f802c8003e0856000f8007800d60802003581d3800d6069600358014800d6008600358066800d60a520035829b800d60aae00358297800d600ce00358032800d6055a00358071800d6000a0035834b800d60bf2003581e7800d60cda00358345800d6006a006b8278801ae01ba006b827d801ae08d2006b820e801ae058a04e2801ac0ad4006b0137001ac1a04006b03b5020e4003e05a2000f81b38003e059e000f81918003e064a000f82218003e0f06000f81658003e0fbe000f83608003e0072000f80e58003e0706000f81c38003e081e000f82148003e0866000f82ba8003e080e000f82be8003e089a000f80d58003e0bda000f801e8003e0dc2000f81818003e0b82000f80818003e011a000f803b8003e01ee000f82bf8003e02ce000f80b28003e08fa000f823f8003e0cbe000f81e08003e01ce000f829b8003e0192000f821e8003e0bf2000f801a8003e0036000f82d08003e007e000f82948003e0616000f8007801ae00d6008f82208023e079e008f81ac8023e004e008f804b8023e09de008f822e8023e025a04ea8035c03dc00d702930035c04d400d704f90035c118c00d706990035c06440a35000f806c8003e001e006b827b801ae09ea006b81e7801ae0276051a800dc0a1400370055000dc006c08a9005981688016606ce0059816780166064600598192801660886005983c1801660596005983ef801660d820059801c801660396005981c180166070e0059820780166085200598219801660aea00598203801660afa00598226801660356005982f680166007a00598370801660606005982e08016600ee005982bf80166083e0059820280166069a005980258016600b2006b81d3801ae050a006b8073801ae00b6006b8294801ae08aa006b801f801ae003605a0802cc00f400b30167002cc00e400b301cb002cc0b2c00b307df002cc1b0400b30783002cc0a0400b30043002cc033400b30529002cc155c00b3000703234012e0afe004b820f8012e080a004b801b8012e005e004b80198012e0bf2004b81e78012e0802004b81d38012e0192004b81a58012e000a05568012c00f4004b02af0012c06ac004b02d10012c0d9c004b00390012c197c004b03970012c072c004b03830012c0e1c004b040f0012c10a4004b04330012c0b3c004b03230012c0c94004b04430012c15d4004b04070012c0b2c004b07df0012c1b04004b057d0012c1134004b07830012c0164004b008f0012c09fc004b00b30012c036c004b004b0012c1f74004b04930012c0794004b01e30012c0b54004b03ff0012c1e1c004b03370012c0854004b00250035c10b400d707110035c1c6c00d706e10035c174c00d703030035c00ec0b81) (ReplayFast.packedGroup 3 0xf83708003e0b0a000f81818003e0b82000f805f8003e001e002b8109800ae0e3e002b81f1800ae00da002b8166800ae0ade002b81f9800ae0b8606dc8007c15f4001f044d0007c06ac001f042d0007c17b4001f003d0007c0b44001f03670007c0b3c001f03230007c0c94001f04430007c107c001f00250007c1024001f07e10007c1c44001f06e10007c0c0c001f03cb0007c0c04001f00390007c197c001f03830007c0e1c001f040f0007c10a4001f04330007c15d4001f04070007c10ec001f034d0007c1c04001f000f0015c043c0057010d0015c1074005703eb021c4003e05a2000f81b38003e0afa000f82268003e0356000f82168003e0bda000f801e8003e059e000f81918003e064a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf81918003e064a000f82218003e083e000f80128003e0812000f83f08003e007a000f801c8003e0cbe000f81cb8003e0782000f80e58003e0706000f81c38003e081e000f82148003e0866000f82ba8003e080e000f821d8003e0596000f83ef8003e0d82000f82be8003e089a000f81a68003e0f06000f82168003e0bda000f83888003e088e) (ReplayFast.packedGroup 0 0xf80d58003e05a2000f81b38003e059e))))
def a7 : List (Nat × Nat) := [(7,0x65e0d283fc16004f), (13,0x8f813409402f016806801c00b), (18,0x1a507f82c009e011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b821d800ae0776002b8181800ae0796002b8180800ae086a002b8216800ae0bda002b8388800ae0b0a04468007c06ac001f03830007c0b44001f00390007c197c001f034d0007c0014001f05470007c1504001f003d0007c072c001f03870007c103c001f04290007c10cc001f03670007c0b3c001f03230007c0c94001f04430007c15d4001f04070007c0b2c001f07df0007c1b04001f057d0007c1134001f07830007c003c005700fd0015c00ac006b00bf001ac1704006b0069001ac1e94006b0303001ac0c04006b06e1001ac10d4006b042d02f6400ae05a2002b81b3800ae059e002b8191800ae064a002b8221800ae083e002b80d5800ae0706002b801c800ae0cbe002b81a6800ae000a002b82a0800ae0812002b8007800ae022a002b8088800ae0562002b8166800ae0a7a002b81f9800ae0a8e002b8150800ae007a002b81c3800ae081e002b8214800ae0afa002b8226800ae0f06002b8012800ae085a002b82f6800ae0e22002b8075800ae0dc2002b8181800ae0796002b8180800ae0e02002b821c800ae0fd2002b8152800ae0142002b83f5815b2004b02d10012c0d9c004b02cf0012c0c8c004b03250012c110c004b041f0012c06ac004b03830012c00e4004b065f0012c0d34004b00050012c1504004b04090012c0a84004b04350012c0204004b03cb01804003e0706000f81688003e069a000f80d58003e0072000f832f8003e000a000f829e8003e07e6000f81b38003e059e000f81918003e064a000f82218003e083e000f82a08003e0812000f82a38003e0542000f80e58003e0596000f83ef8003e0d82000f83c18003e0032000f82168003e086a000f81808003e00d2000f80078009600760025806981c9a003301ab000cc0e0c003302d1000cc00e40033065f000cc0d3400330005000cc151c0033003d000cc072c00330387000cc103c00330429000cc10cc00330367000cc0b3c00330323000cc0c9400330443000cc15d400330407000cc0b2c003307df000cc1b040033057d000cc113400330783000cc17b400330711000cc020c003306e1000cc00ec0033030302e04003e001e001981668006607060019816880066069a001980d58006600720019832f80066000a0019829e8006607e6001981b380066059e0019819180066064a0019822180066083e001982a08006608120019815080066039600198165800660fbe00198360800660f06001981e58006600d20019820d8006600760019805f800660ba60019835180066085a0019820980066086e0019810a800660fd200198152800660142001983f5815b2001f02cd0007c0e0c001f02d10007c0d34001f01ab0007c00e4001f065f0007c0014001f053d0007c0fcc001f03670007c0b3c001f03230007c0c94001f04430007c107c001f05410007c1024001f05470007c0a84001f03970007c0f04001f01cb0007c0e1c001f040f0007c10a4001f04330007c15d4001f04070007c1014001f02cb0007c1f7c001f06c10007c1e0c001f02b70007c050c001f01170007c171c001f07570007c0684001f00eb0007c0c0c001f042d0007c0eec001f04350007c15bc001f03010007c1db4001f003b0007c1a8c001f07270007c104c001f00d30007c08dc001f04370007c090c001f020d012e400160356000581688001606ce0005801c800160cbe000581cb800160782000580e580016059e0005819180016064a0005822180016083e00058202800160aea00058165800160fbe00058360800160f06000580128001608120005800780016086a00058180800160796000582c08001600d2000581818001602a20005807b8001601c2000580818001607760005801580016086e0005801a8001600b20005820d800160096000583b88001600ca0005810c800160826000580028006609f60019809480066023e001981e7800660bf600198071800660a6e001980668006601ae001981d380066003204f48002c10d4000b03010002c0f2c000b041b0002c10dc000b041f0002c1014000b05750002c17fc000b07150002c04dc000b00c90002c0f3c000b05370002c039c000b00f10002c0e9c000b000502844019600720065832f801960782006580d58019605a2006581b380196069a006581f18019600da006582b780196034203f2802cc06ac00b302d1002cc0d9c00b30039002cc197c00b30397002cc0f0400b3034d002cc0e0c00b303b5002cc1f7400b3021b002cc0e8c00b306bf002cc0f8c00b30257002cc196400b30801002cc138c00b30709002cc1a7c0d19004b821b8012e0aea004b821a8012e0602004b82c08012e0796004b80728012e021e041a801ac10dc006b0575001ac10d4006b0301001ac1604006b03cb001ac197c006b02cd001ac09f4006b00e5001ac043c0835002b8007800ae086a002b8180800ae0796002b8181800ae0776002b83c1800ae0596002b83ef800ae0d82002b8168800ae06ce002b8167800ae0646002b8192800ae0886002b80e5800ae0072002b8034800ae017e002b80a8800ae030e002b82ba800ae0b02002b80d5800ae083e002b8012800ae0812002b83f0800ae007a002b832f800ae072e002b81e0800ae069a002b81c1800ae0426002b838f800ae07c6002b8036800ae059a002b813e800ae07d2002b813c800ae0ade002b81f9800ae0836002b81fe800ae0ada002b83eb800ae01f6002b8015800d60e1e0035803c800d6029a00358095800d60242003581e7800d60832003582fd800d600620035805c800d60d3200358295800d603160035804a81912005700390015c0b4c005702d10015c0d9c005702cf0015c0c8c005703250015c110c005707830015c0b2c005707df0015c1b04005701cb0015c01a4005700bf0015c15d4005705910015c0544005707d70015c0fcc0057019b0015c061c005703cb0015c0c0c005705810015c00f4005701ab0015c15f40057044d0015c1b84005705c30015c0cdc005703350015c01e40057014d0015c04ac005705330015c02e4079d) (ReplayFast.packedGroup 3 0x2d1000cc0d9c003302cf000cc0c8c00330325000cc110c0033041f000cc06ac00330383000cc00e40033065f000cc0d3400330005000cc150400330409000cc14f400330547000cc0a840033003d000cc072c00330387000cc103c00330429000cc10cc00330575000cc101c003302cb000cc1f7c003306c1000cc15f40033044d000cc1e0c003305ed000cc109400330711000cc0064006b06e1001ac0c0c006b05c1001ac02fc006b06e7001ac187c006b05a1001ac1bdc0dd9002b80d5800ae0706002b8168800ae0072002b832f800ae069a002b8002800ae0a8e002b801e800ae070e002b8207800ae0852002b8219800ae06ce002b8167800ae0646002b8192800ae0886002b82ba800ae080e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x580e58001605a2000581b380016059e0005819180016064a0005822180016083e00058165800160fbe0005836080016069a000583c1800160706000580028003e0542000f82a08003e0a7a000f82048003e0056000f80078006600320025821680096086a002581808009600d20025801d80096017e002580128162a0033002b000cc003c0033) (ReplayFast.packedGroup 0 0x1600720005832f800160356))))
def a8 : List (Nat × Nat) := [(2,0x6941fe04f), (37,0xcbe5a6070033010004f01f008003e00e), (44,0x6942000ff0708330160091)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e30018c00bc0855002b82ba800ae0c7206e48007c0014001f00390007c197c001f03c10007c06ac001f01cb0007c0b44001f03670007c0b3c001f03230007c0c94001f04430007c107c001f04050007c15d4001f02cb0007c1f7c001f06c10007c0d34001f07830007c0e0c001f04350007c0c04001f04150007c0f2c001f03b70007c0c0c001f06d50007c0eec001f04090007c0094001f006b0007c003c005702cd0015c00d40057041b0015c18e4005706e50015c05440057003b0015c00ac006303f30018c1b6c0063053d0018c1d1c0063003d0018c0b54006306b50018c0794006302050018c0ff4006303ff0018c10dc006304130018c154c0063071b0018c1044006300730018c16240063013d0018c1744006301970018c04a40063011f0018c0f3c006305fb0018c0a4c0063001f0018c00c408c50073821b801ce02a2007382ba801ce086a00738180801ce07960073820d801ce0c7200738097801ce0e4a007380c1801ce0e2a0073809b801ce005a00738220801ce079e007381ac801ce0016045c801ac003c006b02cd001ac0014006b0435001ac1054006b0025001ac0c04006b03cb001ac0c0c006b03bb001ac0edc006b01ab001ac0b44006b0367001ac00e4006b065f001ac0e5c006b03c1001ac0b2c006b07df001ac0d34006b0383001ac1d4c006b0209001ac1f74006b059d001ac1fe4006b03f3001ac1fec006b056d001ac126c006b019f001ac1c24006b01df001ac15bc006b0613001ac0f8c006b057b001ac1364006b04c5001ac15c4006b0385001ac129c006b04e1001ac0d3c006b0687001ac1fd4006b067f001ac1ffc006b023d012e4003e00d6000f80028003e086a000f820a8003e004a000f81688003e06ce000f81678003e0646000f81928003e0886000f820f8003e069a000f801c8003e0cbe000f80d58003e076e000f836a8003e0812000f81808003e0796000f81818003e0776000f80e58003e080a000f82ba8003e0596000f83ef8003e0d82000f83c18003e006a000f83888003e0db2000f83168003e001e0073805e801ce0dca0073831c801ce083600738104801ce0b3a007383fc801ce07e600738298801ce0a5a007382b6801ce013a0073804f801ce0b420073805a80f3a00d700050035c10d400d704150035c009400d702d10035c0d9c00d702cf0035c0c8c00d703250035c110c00d7041f0035c0d3400d700390035c197c00d701ab0035c0edc00d706d50035c102400d703010035c0f2c00d703970035c0b2c00d707df0035c0ac400d7003d0035c019400d7041b0035c1ff400d707dd0035c1fe400d707fb0035c126c00d702d10035c06ac00d700390035c197c00d703c10035c0d9c00d703970035c0b3c00d703230035c0c9400d704430035c107c00d7034d0035c001400d704350035c105400d703b70035c1b5400d704090035c0c0400d703cb0035c019400d7041b0035c1ff400d700670035c0b2c00d707df0035c009400d702b10035c00f400d707f90035c1fec00d707dd0035c17ac00d707090035c077c00d706130035c15ac00d704d90035c131400d703850035c0d3c00d707f50035c104c00d707ff0035c046400d7025d0035c10dc00d703c50035c1e6c0cf1006781588019e06ce006781a68019e0d4a006781f68019e086e0067808c8104a00cb011b0032c047400cb04370032c1bec0825003d80d5800f605a2003d81b3800f60072003d832f800f6072e003d836d800f605aa07b0801ac10d4006b0301001ac0f2c006b0005001ac1054006b01ab001ac0b44006b0367001ac00e4006b065f001ac0e5c006b01cb001ac0b3c006b0323001ac0c94006b0443001ac15d4006b02cb001ac1f7c006b06c1001ac0d34006b0783001ac0e0c006b0035001ec0b54007b003d0032c00ac00cb03f30032c14f400cb07b10032c006400cb02090032c054400cb041b0032c18e40dc9003d81c1800f60072003d832f800f60356003d81fe800f607d2003d81ff800f6000a003d820a800f6004a003d8180800f60796003d8181800f60776003d8168800f606ce003d81cb800f6059e003d8191800f6064a003d8221800f60596003d83ef800f60d82003d83c1800f6029e003d805e800f60efe003d8104800f60b3a003d83c3800f607e6003d83fc800f60542003d83fd800f60ada003d8298800f6012a0410801ac0014006b0435001ac1054006b0025001ac0c04006b03cb001ac0c0c006b03bb001ac0edc006b01ab001ac0b44006b0367001ac00e4006b065f001ac0e5c006b03c1001ac072c006b02cf001ac0c8c006b0325001ac110c006b0575001ac0b2c006b07df001ac1b04006b034d001ac1e0c006b0383001ac1b6c006b03f3001ac00ac006b003b001ac02f4006b06e5001ac18e4006b041b001ac1ff4006b0209001ac1fe4006b07fb001ac15b4006b03fb001ac1044006b0709001ac0254006b0613001ac14c4006b02a1036f400ae000a002b821a800ae082a002b8012800ae05a2002b81b3800ae059e002b8191800ae064a002b8221800ae083e002b81a6800ae0072002b832f800ae0356002b81db800ae0daa002b8204800ae072e002b80e5800ae080a002b8067800ae01a6002b8042800ae086e002b82a9800ae0df604128012c00e4004b065f0012c06ac004b02d10012c0d9c004b034d0012c0e0c004b079d0012c1adc004b0491016a40066000a0019820a800660602001980d58006605a2001981b38006600720019832f80066072e001981678006606460019819280066088600198165800660fbe001983608006604fe0019836d8006605aa001981fe8006607fe001983c3800660412077e8007c02fc001f003b0007c0b44001f03670007c0b3c001f03230007c0c94001f04430007c107c001f034d0007c0014001f04350007c1054001f00390007c197c001f01ab0007c0edc001f06d50007c1024001f03970007c0f04001f01cb0007c1014001f07830007c0e0c001f058b0007c154c001f027f0007c14f4001f04130007c081407d9) (ReplayFast.packedGroup 4 0x318207800c6086200318166800c60ada003182cc800c60396003182ba800c60596003183ef800c60d8200318214800c60f0600318015800c6060200318380800c608720031801a800c607fa003181ff800c60b12003180d0800c607e6003180f1800c60856003183c6800c6001e003181c1800c6070e00318207800c605a2003181b3800c6059a003180d5800c60ada003182cc800c607fa003181ff800c60b12003180d0800c607e6003180f1800c60856003180cb800c6085a00318012800c60e220031801c800c6059e00318191800c6064a00318221800c6083e003181a6800c60cbe003181db800c60daa00318204800c60db200318202800c60c5a0031803a800c600e2003180e5800c6085200318219800c60aea00318203800c60596003183ef800c60d82003180a5800c60292003182e2800c606060031803f800c60062006b81e7801ae0016006b82b0801ae012e006b82d0801ae00a607d88018c007c006100358168800d606ce00358166800d60356003582cc800d6076e00358007800d600720035832f800d6072e003581c1800d6070e00358207800d605aa00358365800d60db6003580ed800d60e12003580ef800d607e60035812f800d604c2003580d0800d60716003582b7800d6047a0035834481352006302930018c003c006300390018c0b2c006307df0018c1b04006303830018c0e1c0063040f0018c0ff4006303ff0018c1624006301a10018c065c006303f30018c11940063))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x318191800c6064a00318221800c6083e003181a6800c60cbe003180d5800c6076e0031836a800c608120031836c800c6080a00318316800c60076003181c1800c6070e) (ReplayFast.packedGroup 0 0x318168800c606ce00318007800c6085a00318012800c60e220031801c800c6059e))))
def a9 : List (Nat × Nat) := [(7,0x197c34a0ff), (12,0x34e86942c00ff06082c0100050), (18,0xd283fc19e0af), (21,0x358969823c06101f008003e00e), (24,0x1d0434a0ff06783301900b604081e00c2050), (30,0x1a507f834019e0c1), (50,0x65f07883b81bc0cf05281840a2011), (51,0x197c2000f107703901c20b005281c00a2011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13832f8004e072e001381c18004e070e001382078004e0852001382198004e059e001381918004e064a001382218004e0aea001382038004e0876001382be8004e089a001381a68004e07be001380f28004e03d2001380ea8004e07e6001382158004e09a6001380d18004e033e0013820d8004e083a0013817f8004e0c2a0013838c8004e0d920013834b8004e0896001380098007e040a001f837d8007e0d8a001f81cf8007e07ee06f48009c0b44002703670009c003c0027042d0009c0094002707110009c0174002702cb0009c1f7c002706c10009c00dc0027041b0009c0f2c002703010009c0b3c002703230009c0c94002704430009c107c0027034d0009c00e40027065f0009c06ac002703b70009c1b54002704090009c1b64002701cb0009c1014002705750009c1e0c002702f30009c004c003f02f7000fc1d44003f078b000fc03a4003f0737000fc1594003f03a7000fc0a14003f0017022b4004e07e6001381688004e06ce001381678004e0646001381928004e08860013820f8004e069a0013801c8004e0cbe001380d58004e076e0013836a8004e0812001380128004e001e001382168004e072e001380e58004e080a001381008004e04860013826c8004e098a001383828004e055a001382008004e056a001381168004e0882001380098007e015e04668000c0edc000302cd0000c003c000301ab0000c0b44000303670000c00e40003065f0000c0e5c000303c10000c0e0c000303870000c103c0003034d0000c15b4000305990000c0004003f07f3000fc0794003f01e9000fc0754003f056f000fc10ac003f04d3000fc007c005f03f90017c00bc006306cf0018c0804006306b50018c1bac0063023f0018c0f14006302470018c1a7c006303d90018c12dc006306790018c150c006304bd0018c0d440063035501c2400be07e6002f80d0800be05e6002f820d800be0796002f8180800be0162002f8168800be06ce002f8167800be0646002f8192800be0886002f820f800be069a002f801c800be0cbe002f80d5800be076e002f836a800be0812002f8007800be085a002f8012800be0e22002f836c800be0396002f81c1800be070e002f8207800be0852002f8219800be0aea002f8203800be0596002f83ef800be0d82002f83c1800be05ee002f83a8800be0f16002f8038800be017a002f82a2800be0c12002f82d0800be00a6002f80b1800be00420524800fc0814003f06fb000fc08dc003f07ef012e4000605a2000181b380006059a000180d5800060ada000182cc80006059e0001819180006064a0001822180006083e000181a68000600720001832f80006076e0001836a8000608120001800780006085a00018012800060e22000181cb800060782000180e580006080a00018165800060fbe00018360800060706000181c380006081e0001821880006005e000181fb80006003e00018102800060d8a000181f680006046e0001801e8000604ba0001837a8000607e60001824d80006038e000181558000606a20001838480006096e0001820180006036e00018014800060086000183748000605660001811380006087e00018000800c6012604608017c0b44005f03670017c06ac005f05990017c0094005f03b70017c00e4005f065f0017c0e5c005f02cb0017c1f7c005f034d0017c1b3c005f02010017c00f4005f049b0017c1c24005f025f0017c0984005f038b0017c0f14005f06790017c14ec005f04d90017c0d440709001f81c18007e070e001f82078007e001e001f82188007e05a2001f81b38007e059a001f80d58007e0ada001f82cc8007e059e001f81918007e064a001f82218007e083e001f81a68007e0072001f832f8007e076e001f836a8007e0812001f82168007e004a001f83888007e0db2001f82f68007e072e001f80e58007e0852001f82198007e0aea001f82038007e0876001f82028007e0596001f83ef8007e0d82001f82be8007e089a001f83c18007e0e66001f83168007e0c32001f806f8007e0076001f80288007e00e2001f803a8007e0062001f820d8007e083a001f81798007e05ee001f82df8007e00fe001f800f800be05aa002f8365800be0db6002f80ed800be0e12002f80ef800be07e6002f812f800be04c2002f81c5800be0892002f821e800be0d12002f819f800be0672002f819e800be064e002f826a800be0ca6002f8282800be0582002f83d981682003f02d1000fc0d9c003f02cf000fc0c8c003f0325000fc110c003f041f000fc0d34003f0039000fc197c003f01ab000fc0edc003f06d5000fc1024003f000f000fc10b4003f0025000fc1c44003f06d9000fc1014003f062d000fc01d4003f007f000fc0b2c003f07df000fc1b04003f01cb000fc1e0c003f003b000fc0e0c003f0387000fc103c003f0429000fc10cc003f0575000fc101c003f05bf000fc01c4003f02cd000fc15b4003f0599000fc17b4003f0397000fc15f4003f044d000fc0ff4003f03ff000fc1624003f0195000fc065c003f0193000fc007c005f042b0017c078c005f07090017c0fcc005f05450017c097c005f02610017c0244005f04490017c10f4005f05a10017c0ce4005f033d0017c0c9c005f07b303894007e05a2001f81b38007e059e001f81918007e064a001f82218007e083e001f81a68007e0072001f832f8007e0356001f81db8007e0daa001f82048007e0596001f83ef8007e0d82001f80058007e079e001f81498007e003e002f801781192001702cb0005c1f7c001706c10005c072c001702d10005c0d9c001702cf0005c0c8c001703250005c110c001700390005c1e0c0017003b0005c0e0c001703870005c103c001704290005c10cc001705750005c101c001705bf0005c107c0017034d0005c197c001701ab0005c0edc001706d50005c10240017000f0005c10b4001700250005c1c44001704050005c002c006b0027001ac144c006b0333001ac00cc006b05f9001ac1004006b03a7001ac0cb4006b034b001ac010c08a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1ab0017c0edc005f06d50017c1024005f06d90017c1014005f062d0017c01d4005f00710017c00ec005f02cb0017c1f7c005f00130017c1e0c005f06190017c0b34005f02c70017c007c005f03830017c0e1c005f040f0017c10c4005f05ed0017c0e5c005f01cb0017c10a4005f04330017c15d4005f04070017c10ec005f06c10017c15f4005f044d0017c0fcc005f049b0017c1fdc005f01a30017c0284005f07090017c106c005f041d0017c0bcc005f007f0017c00bc006304490018c0dcc006302650018c112c0063043d0018c0d24006303430018c04940063002d0018c1cdc006305130018c00fc006303190018c1684006304410018c0f3c006307b30018c0d6408bd002f8168800be06ce002f8007800be085a002f8012800be0e22002f801c800be059e002f8191800be064a002f8221800be083e002f81a6800be0cbe002f80d5800be076e002f836a800be0812002f836c800be080a002f8316800be00a2002f80e5800be0f06002f819f800be0672002f8329800be0e6e002f803181682003f0025000fc0edc003f01ab000fc0b44003f0367000fc00e4003f065f000fc0e5c003f02cb000fc1f7c003f034d000fc0814003f06fb000fc1b14003f003d000fc1b0c003f03f7000fc126c003f0709000fc184c003f04c5000fc1bd4003f0385000fc08c4003f034f000fc123c003f036b03744004e076e001381668004e001e001382168004e0bda001380d58004e05a2001381b38004e0072) (ReplayFast.packedGroup 1 0x5f02d10017c0d9c005f000f0017c10b4005f00250017c1c44005f00390017c0b3c005f03230017c0c94005f04430017c107c005f034d0017c197c005f))))
def a10 : List (Nat × Nat) := [(0,0x1d0434a0ff070033c102078), (5,0x6ee0d284441fe0cf02480ec06e019), (9,0x6941fe0e006782dc102079), (15,0x6942000ff07c033c1920b6), (23,0x1a507f838019e0c005f82040f2050)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7110018c0ebc006304290018c10cc006300050018c0004006304170018c0f2c006303030018c0eec006307830018c0b2c006307df0018c1b04006302cf0018c0c8c006303250018c110c006301cb0018c0be40063002b0018c02a4006301510018c15d4006306390018c17b40063041f0018c10140063057d0018c113400630031001ac0bec006b0589001ac063c006b05d1001ac1e4c006b0129001ac047c006b0061001ac016c006b005d001ac10fc006b0419001ac1684006b03a7001ac112c006b0551001ac0134006b0373001ac155c006b00d10224400c6000a00318000800c600260031817a800c60f0600318165800c60fbe00318360800c605a2003181b3800c6059e00318191800c6064a00318221800c603960031801c800c605f2003181c1800c6070e00318207800c6085200318219800c6082e00318015800c6011a003180a8800c6079600318181800c60aea0031831c800c6001e00318216800c6083e00318202800c60afa00318226800c6069a00318097800c60e4a003180c1800c602f600318098800c60dfe0031834a800c6005a00318277800c608d200318023800c6068200318021800c60b42003181d3800c60a9e00318076800c60066001a8017c0e0c005f02d10017c0d34005f01ab0017c00e4005f065f0017c0fcc005f053d0017c0b34005f000f0017c10b4005f01cb0017c0d9c005f02cf0017c0c8c005f028b0017c174c005f071b0017c1b64005f074303c04004e0f06001381658004e0fbe001383608004e05a2001381b38004e059e001381918004e064a001382218004e03960013801c8004e000a001380008004e05f2001381c18004e070e001382078004e0852001382198004e082e001380158004e0076001381668004e001e001382168004e03560013832f8004e072e001381e08004e083e001381a68004e0026002f81f9800be0a7a002f81f7800be0e3e002f8158800be0812002f80558174a002700050009c0004002700130017c0bc4005f03830017c0e1c005f040f0017c10a4005f04330017c105c005f03cb0017c0c0c005f03bb0017c1e0c005f02cb0017c1f7c005f06c10017c0b44005f03670017c0b3c005f03230017c0c94005f04430017c072c005f00390017c0be4005f002b0017c02fc005f003b0017c0b34005f000f0017c10b4005f01ab0017c197c005f03970017c107c005f04050017c1da4005f07110017c170c005f002f0018c0ac4006302130018c18b40811002f8181800be0776002f8007800be085a002f80d5800be05a2002f81b3800be0072002f832f800be072e002f81e0800be059e002f8191800be064a002f8221800be083e002f81a6800be00fa002f81f7800be0812002f808e8020a002700050009c0004002702f90009c0b34002701ab0009c0b44002703670009c00e40027065f0009c0e5c002703c10009c0d34002703830009c15340027020d0009c14f4002703f30009c0684002707590009c0bf4002702370009c090c04b90001800780006085a000180d58000605a2000181b38000600720001832f80006072e000180e5800060706000181c380006081e000182148000608660001816780006064600018192800060886000182ba80006080e0001821d80006083e00018165800060fbe0001836080006069a000183c180006076e00018012800060daa000183888000608120001836c800060002001381dd8004e06060013820e8004e0796001382e28004e0602001382df8004e0076001382e98004e02360013808e8004e0e020013837d810e2000300250000c0edc000302cd0000c06ac000302d10000c0d9c000300390000c197c000303970000c0f04000302cb0000c1f7c0003034d0000c0004002702c70009c004c005f001f0017c00c4005f002f001ac0804006b06b5001ac00f4006b03f3001ac126c006b01a3001ac067c006b0709001ac0bfc006b07ff001ac090c04b9003181db800c600720031832f800c6035600318168800c606ce00318356800c60faa003181f9800c6033e056e8017c0b34005f02c70017c004c005f001f0017c0b44005f03670017c0d34005f00390017c197c005f01ab0017c0edc005f06d50017c1ccc005f000f0017c10b4005f00250017c1c44005f03970017c0f04005f02cf0017c0c8c005f03250017c110c005f041f0017c1014005f03830017c0e1c005f040f0017c00bc006306db0018c14f40063003d0018c078c006302d50018c10ac006303fd0018c0eb400630031001ac0e2c006b06c9001ac099c006b023d001ac184c006b048f001ac096c006b0717001ac0db4006b04c1001ac06f4006b01b3001ac0e14006b0401001ac0e64006b04c3001ac016c006b04b9001ac07f409a90031801c800c60cbe003180d5800c6059a00318163800c600260031800f800c605a2003181b3800c6069a003181db800c60daa00318399800c6005e0031836d800c605aa003181ff800c602fe003180c1800c6001e00318216800c6004a00318388800c6059e00318191800c6064a00318221800c6083e00318204800c60db200318202800c60c5a0031801d800c60aea003180e5800c60596003183ef800c60d82003181c1800c6070e00318207800c603c600318215800c60f1a003183c1800c60862003183b0800c601ea0031815d800c6006200358015800d6027e003580a0800d6029200358180800d60ece00358380800d600ba003581a3800d606860035839b800d609f200358021800d6002e03a68018c0aec006303730018c01c4006300510018c0e0c006303870018c103c0063000f0018c10c4006302d10018c0d9c006302cf0018c0c8c006303250018c110c0063041f0018c0d34006300390018c197c006301ab0018c0edc006306d50018c10240063042d0018c0094006307110018c1b64006305ed0018c10a4006304330018c15d4006304070018c10ec0063057d0018c11340063041b0018c1074006302f30018c16bc0063000b0018c112c006305a10018c191c006303cf0018c0d0c0c0d) (ReplayFast.packedGroup 3 0x358018800d60eca003581a6800d60cbe0035829e800d60e8e00358249800d605aa003581ff800d607fa003580f1800d60856003580f2800d60862003581d7800d60152003580a8800d60aea0035831c800d60afa00358226800d60592003580c7800d60ba2003581d6800d60f2600358094800d6023e00358029800d600b60035802e800d6087e0035820c800d60b42003581d3800d60896003582a8800d6000e003581b9800d60aae0035819e81122006303830018c0b440063034d0018c06ac006300390018c197c0063053d0018c1f84006307470018c124c006302d50018c0ffc006303fd0018c003c006303870018c103c006301e30018c10ac006301e50018c10c4006303670018c10b40063))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3581b3800d6059e00358191800d6064a00358221800d6083e00358202800d60f0600358165800d60fbe00358360800d603960035801c800d6000a00358000800d605f2003581c1800d6070e00358207800d6085200358219800d6082e00358015800d600ee00358007800d6085a003581e5800d60606003580d5800d60fc200358388800d60bda) (ReplayFast.packedGroup 0 0xd605a2))))
def a11 : List (Nat × Nat) := [(0,0x1a507f838019e081), (9,0x1a507f838019a081), (23,0x6942200ff0408140080011), (24,0x1a507f83801820910408140092031), (26,0x1a507f838018209104081f40a0049)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13819c8004e0ca60013839b8004e00c605a08003c1e0c000f03930003c00e4000f01cb0003c003c000f042d0003c0b44000f03670003c0b3c000f03230003c0c94000f04430003c107c000f00010003c0b34000f034d0003c06ac000f065f0003c0e5c000f03c10003c1a94000f00590003c1024000f07890003c02f4000f05bd0003c0e0c000f03870003c103c000f04290003c10cc000f00050003c105c000f03cb0003c0c0c000f03bb0003c15cc000f07f70003c0aa4000f02c70003c0bf4000f03e30003c0854000f02f10003c1014000f00750003c17b4000f07650003c15d4000f003b0003c0b2c000f07df0003c1b04000f06e50003c01c4000f057d0003c1134000f03730003c0de4000f02650003c112c000f025b0003c1064000f06910003c0d0c000f02450003c0494000f032d0003c0eac000f02d90003c05fc000f07b3038940006059a0001800780006085a000182f680006000a000180d58000605a2000181b38000600720001832f80006072e000180e580006059e0001819180006064a0001822180006083e00018202800060aea00018165800060fbe00018360800060706000181c380006081e00018214800060866000182be80006089a000183c18000600020007817c8001e082e000781e58001e0c72000780158001e06060007801d8001e00ee0007805f8001e0776000780098001e05ea000780188001e0ed2000780d18001e0342000783ac8001e0e220007817e8001e0b86000782c68001e0eca000781698001e006a000781588001e0106000783c48001e08120007810c8001e05e2000780038006e05da001b83698006e04d2001b800d8011e0892004781b98011e045e0047812f8011e0896004781a48011e0a520047814b8011e0112004780438011e096a004783cd8011e05560047820c8011e023e0468800dc0014003702fd000dc09a40037058d000dc0b54003702d1000dc0d9c003702cf000dc0c8c00370325000dc110c0037041f000dc101400370783000dc003c0037042d000dc0e0c00370387000dc103c00370429000dc10cc00370417000dc0f2c00370303000dc06ac003705ed000dc072c00370765000dc00e40037065f000dc0e5c003703c1000dc0aec0037033f000dc0e2c00370529000dc08f40037029b000dc096c003704d5000dc08e40037068f000dc12dc00370677000dc069c0b61000780028001e05e2000783c18001e0596000783ef8001e0d82000781688001e06ce000781678001e0646000781928001e0886000780e58001e0072000781c18001e070e000782078001e0852000782198001e082e000780158001e0076000780078001e085a000781e58001e017e0007801a8001e0562000780418001e0b1a0007816a8001e05a60007820f8001e080a0007803b8001e0606000780d58001e0bda000783b28001e01c2000782ba8001e0c720007832f8001e072e000781e08001e0afa000782268001e069a000781538001e07f6000781318001e0036000782008001e074e000781a58001e008e000781c58001e0892000783648001e04ce0007811e8001e067e0007819c8001e067a0007812d8001e0a520007811c8001e0536000780528001e0146000781e88001e09aa0007800380136055a004d833a801360a0a004d834a801360bfa06988023c1634008f02d50023c0e0c008f02a70023c0fec008f02630023c0e1c008f040f0023c10a4008f04330023c0014008f04170023c0f2c008f03030023c003c008f042d0023c17b4008f01ab0023c0b44008f03670023c00e4008f065f0023c0e5c008f03c10023c072c008f057d0023c1134008f07830023c0dcc008f022f0023c112c008f025b0023c0174008f02450023c14a4008f04b70023c0a5c008f053f0023c12d4008f036902434006e05a2001b81b38006e059e001b81918006e064a001b82218006e083e001b82028006e00ee001b83c18006e001e001b82168006e0706001b81c38006e081e001b82148006e0866001b80028006e082e001b81e58006e0606001b80d58006e0bda001b80e58006e0eca001b801c8006e0cbe001b81cb8006e0782001b81658006e0fbe001b83608006e0afa001b82268006e0066001b802d8006e0a52001b819f8006e0892001b81b98006e045e001b82258006e04b6001b81a38006e048a001b800d80b62006b0303001ac0eec006b000f001ac10b4006b0039001ac197c006b03c1001ac06ac006b02d1001ac0d9c006b02cf001ac0c8c006b0325001ac110c006b041f001ac0d34006b007d001ac0f8c006b0409001ac046c010500318009800c60f0600318165800c60fbe00318360800c605a2003181b3800c6059e00318191800c6064a00318221800c603960031801c800c6000a00318000800c605f2003181c1800c6070e00318207800c6085200318219800c6082e00318015800c6007600318166800c603560031832f800c6072e003181e0800c6083e003181a6800c607e60031829e800c6006200358036800d607da00358204800d60e66002e8018c0e0c006302d10018c0d34006301ab0018c00e40063065f0018c0fcc0063053d0018c0014006300010018c004c006302f50018c0e1c0063040f0018c10a4006304330018c105c006303cb0018c0c0c006303bb0018c1e0c006302cb0018c1f7c006306c10018c0d9c006302cf0018c0c8c006303250018c110c006301cb0018c0be40063002b0018c0234006300770018c00ec006301510018c15d4006306390018c003c0063042d0018c17b40063041f0018c10140063057d0018c1134006302b10018c00bc006304090018c1f84006302190018c1c44006307470018c0bc4006301e50018c124c006301e30018c10c4006302d50018c10ac006303fd0018c0ffc00630031001ac1d94006b00350023c1624008f012f0023c1c94008f01830023c05ec008f01310023c1bfc008f06950023c00b4008f04690023c13bc008f033d0023c0c1c008f003f0023c0e9c008f05a10023c00cc008f054f0023c0d1c0035) (ReplayFast.packedGroup 4 0x3c0a7c000f01cb0003c00e4000f000f0003c10b4000f02d10003c0d9c000f02cf0003c0c8c000f03250003c110c000f041f0003c0004000f02cd0003c0d34000f01ab0003c197c000f03970003c0f04000f06a50003c0164000f04090003c1e24000f00750003c00ec000f00f50003c16f4000f03930003c1f74000f03b50003c17b4000f00050003c1014000f05750003c0b2c000f07df0003c1b04000f03830003c0e1c000f040f0003c10a4000f04330003c15f4000f044d0003c1e0c000f04170003c0bd4000f02fd0003c0f2c000f06e50003c0c0c000f07650003c001c0027042b0009c126c002701d50009c1b24002707190009c112c002706950009c0174002703430009c00dc002707370009c1efc002705650009c005c074d000780028001e00020007801c8001e0cbe000781688001e06ce000780d58001e0782000781a68001e05fa000781f18001e042a000781788001e059e000781918001e064a000782218001e083e000782028001e0396000780078001e085a000781668001e072e000783528001e00b2000782048001e0f120007803a8001e0f06000782de8001e0bda000781c18001e070e000782078001e0852000782198001e082e000781e58001e0606000783b28001e07760007805e8001e00a2000781c98001e076a000782be8001e089a000783a78001e0e12000782188001e0ae6000783fb8001e000e001382248004e067e))
def a12 : List (Nat × Nat) := [(0,0xd283fc1c0081), (3,0x1a507f833816008103e014008202f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9838880026000e000981c98002600720009832f80026035600098000800260fba000981da80026059a000981cb80026078200098165800260fbe000981a68002607060009816a8002607fa00098004800b60ea6002d8104800b60ff2002d81f8800b60ff6002d81d6800b6003e002d824d800b604d2002d8384800b60ae2002d83ff800b6094e002d813880972001302d50004c00b4001303ff0004c003c0013042d0004c0b44001303670004c0084001307110004c001c001300830004c02f40013008b0004c01d40013003b0004c0b3c001303230004c0c94001304430004c107c001301ab0004c0e0c001300390004c197c0013034d0004c1504001304090004c170c001303930004c0004001303b50004c0b34001305ed0004c0014001303970004c072c001304050004c15d4001302cb0004c1f7c001306c10004c0e1c0013040f0004c10a4001304330004c15f40013044d0004c1e0c001304170004c1214001302fd0004c0f2c001306e50004c1634001303030004c0bec001307650004c1fdc001300a10004c05ec001302a90004c0024006702a70019c1d3c006702690019c1c24006704310019c184c006700310019c1cdc006704ed0019c13bc0067029b0019c0d24006700630019c12bc0067032f0019c00a40067044b0019c0b64006704750019c10640067023d0019c176c006702850019c19dc09a9003181c1800c6070e00318207800c6001e00318218800c6085200318219800c6000a0031820b800c6079600318181800c6085a003182f6800c6035600318168800c606ce00318167800c6064600318192800c608860031820f800c6080a00318165800c60fbe003182be800c6089a003181a6800c6052e0031819f800c600860031801f800c6089200318201800c605ae003182d0800c604ca003180db800c6016a00318261800c60882003181ac81232001302d50004c0ffc001300050004c00b4001302fd0004c1634001302fb0004c0604001300a10004c1e0c001303930004c00e40013000f0004c10b4001302d10004c0d9c001300210004c1c44001300070004c020c001300bd0004c170c001307f70004c0b3c001303230004c0c94001304430004c107c001304050004c01d4001301ab0004c17b4001301cb0004c0e0c001303870004c103c001304290004c10cc001304170004c0f2c001303030004c1d94001303fd0004c01440013065f0004c0d34001305410004c1024001300010004c1f74001302b70004c0b34001305750004c0b2c001307df0004c15f40013044d0004c10ac0013049b0004c177c0013074d0004c0754001302990004c1f6c0013028f0004c0024006307370018c12540063045f0018c0a5c0063028d0268400b607fe002d81fe800b6001e002d8216800b605a2002d81b3800b60042002d8388800b6000e002d8041800b6017a002d8053800b600ea002d801d800b6059e002d8191800b6064a002d8221800b6083e002d80d5800b60706002d801c800b60cbe002d81a6800b60a82002d8204800b60b86002d81c9800b60002002d83ee800b6059a002d82f6800b6000a002d81cb800b60396002d8202800b60aea002d8165800b60fbe002d8360800b6070e002d8207800b60852002d8219800b60afa002d8226800b60f06002d8164800b60176002d82a2800b6031e002d81d6800b6054a002d83fc800b6002e002d820b800b60856002d83c7800b60936002d81e5800b603aa002d8181800b60a72002d83b2800b60036002d839b800b60a2e002d82b3800b6067e002d8199800b60066002d816b800b60892002d834a800b60802002d82a1800b6069604868010c0004004303b50010c0b34004301ab0010c0b44004303670010c00e40043065f0010c0e5c004303830010c1e7400430755016a4001e03960007801c8001e001e000782168001e05a2000781b38001e059e000781918001e064a000782218001e083e000780008001e059a000781a68001e03560007832f8001e072e000781e08001e0d4a0007802c8001e0812000783c48001e017a000780388001e0b7a000781c98001e0fba000780028001e0596000783ef8001e0706000781c38001e081e000783c18001e053e000780098001e05ea00078003800860592002180cf800860176002182a28008605f60021815280086002e00218215800860936002180ea800860a720021800d800860ace002182d08008602c6002180108149200370039000dc197c003701ab000dc0b4400370367000dc0e5c003707dd000dc0754003704e3000dc0e0c00370387000dc103c00370429000dc10cc00370005000dc105c003703cb000dc0c0c003703b5000dc003c0037042d000dc17b4003702cf000dc0c8c00370325000dc110c0037041f000dc10140037057d000dc11340037034d000dc014c0037005b000dc0174003705a1000dc10040037044b000dc026c0037034b000dc0dcc0037066f000dc10fc00370489000dc087c0b91001781688005e06ce001781678005e0646001781928005e08860017820f8005e080a001780e58005e0072001780078005e085a001783c48005e00ea001783c18005e0356001782de8005e0bda001781c18005e070e001782078005e0852001782198005e000a0017820b8005e0796001781818005e0eca001781528005e0076001781c98005e0cbe001780008005e0fba001781da8005e059a001781cb8005e0aea001781658005e0fbe001783608005e0afa001782268005e0e12001780f48005e03be0017812f8005e04c2001782188005e08920017820c8005e0126001780488005e067e001780168005e079e0017821f8005e05ae0017839b8005e0a26001781498005e044a001781cc8005e07120017814d8005e0522001782678005e0772001782a48128a002700390009c197c002701ab0009c0004002707dd0009c0ed4002702cd0009c0b44002703670009c0e5c002703c10009c0b2c002707df0009c0d34002702090009c1fe4002706df0009c1fec002706130009c1c240935) (ReplayFast.packedGroup 4 0xc60706003181c3800c6081e00318007800c600720031832f800c6035600318000800c60fba003180f4800c6086200318168800c606ce003181cb800c6059a003181da800c60e1200318162800c60012003180ec800c603b6003180ef800c6059e00318191800c6064a00318221800c6083e00318202800c6085a00318010800c60e2200318003800c601060031803a800c60f06003182e1800c60bda003180e5800c6085200318219800c6000a003181c9800c6005a0031820b800c6079600318181800c60eca003182ba800c6007600318165800c60fbe00318360800c60dca003181a6800c60a8200318242800c6017a00318045800c60812003182be800c6089a0031817d800c60c26003183fb800c6033e00318050800c600620033817e800ce0e6e00338277800ce069200338031800ce065e00338014800ce08960033816c800ce0832003381d3800ce047a003382ed800ce050a0033833b81352005b00210016c00e4005b065f0016c06ac005b00010016c1f74005b03b50016c0b34005b02d10016c0d9c005b03970016c0f04005b02cb0016c1f7c005b034d0016c1d4c005b02090016c1fe4005b07fb0016c007c005b049b0016c1c24005b01df0016c184c005b07ff0016c1364005b025d0016c0df4005b038b0016c0994005b06830016c129c005b057102524002605a2000981b380026001e00098216800260042))
def a13 : List (Nat × Nat) := [(3,0x6941fe0b0040814008202f), (4,0x34a0ff05902040a0041), (9,0x6941fe0cf06002c015c081), (11,0xd283fc1f80f906702ec10205002080e405e011), (13,0xd283fc1f20e1067032016e04101d80e405e02b), (16,0xd283fc15e081), (22,0x34a0ff0678300162081), (24,0x6941fe0f805d82040a0041)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40f000bc005c005f042b0017c078c005f07090017c077c005f03f30017c004c005f002d0017c071c005f01c30017c0704005f002f0018c10540063025d0018c0ffc006303790018c0e2c006304d50018c00c4006705db0019c19f4006702fd0019c09840067019f017d400c600720031832f800c6059a00318003800c60562003180d5800c605a2003181b3800c6072e003181e0800c604ba00318000800c60fba003183a8800c6046e003182d6800c6094208008009c001c002700210009c0004002702cd0009c06ac002702d10009c0d9c002700390009c197c002703970009c0f040027034d0009c1a94002700130059400be0546002f8167800be0706002f8168800be0356002f81b3800be0532002f825b800be005e0031816a800c60a920031801c800c60cbe00318000800c60fba0031837c800c6001e003181c3800c6081e0031800b800c60856003180f1800c607e600318048800c603be00318003800c6056200318216800c6004200318388800c6059a00318002800c6072e003181e0800c60f0600318016800c6038e00318250800c604ba0031817e800c6057a003180cf800c60a8a0031817d800c601820031811b800c6001202f08017c00e4005f065f0017c06ac005f00010017c1f74005f000f0017c0e0c005f03870017c103c005f00170017c10ac005f01df0017c0b44005f03670017c0e5c005f02cd0017c0ed4005f07090017c0a8c005f00070017c0ac4005f03c10017c0b2c005f07df0017c0d34005f02cf0017c0ff4005f07870017c1524005f03f10017c071c005f01c30017c0704005f025d0017c128c005f03790017c0d7c005f038b0017c0e3409a9001781518005e000e001781588005e00420017801c8005e0cbe001780d58005e0002001783ee8005e05a2001781b38005e072e001781658005e0fbe001781538005e071e001783d88126a000f02d10003c0d9c000f000f0003c10b4000f00210003c1c44000f00390003c197c000f01ab0003c0004000f07dd0003c0adc000f02cd0003c17b4000f00050003c0e5c000f03c10003c072c000f02cf0003c0c8c000f03250003c110c000f041f0003c1014000f02cb0003c1f7c000f06c10003c0e0c000f03870003c103c000f04290003c10cc000f034d0003c1e0c000f057d0003c001c002f03f3000bc14f4002f03b1000bc0794002f0493000bc078c002f06a5000bc10c4002f02d5000bc10ac002f0059000bc0ff4002f03ff000bc1e1c002f0409000bc1eb4002f0215000bc00bc002f071b000bc1d84002f0417000bc0bc4002f0071000bc01d4002f03cb000bc0c0c002f03bb000bc005c006302c70018c139c006305890018c065c0063001b0018c16840063003f0018c0034006307370018c016c0063005d0018c1004006303a70018c12040063034b0018c00a40063033d02284006e0396001b81688006e06ce001b81678006e0646001b81928006e0886001b820f8006e080a001b802981f62002f0383000bc0e1c002f040f000bc10a4002f0433000bc0014002f01ab000bc0004002f0039000bc197c002f02d1000bc0d34002f0007000bc0fcc002f03b1000bc1f74002f0493000bc0b54002f03fd000bc1eb4002f0417000bc0f2c002f0303000bc0d9c002f02cf000bc0c8c002f0325000bc110c002f041f000bc14f4002f02cd000bc0e5c002f03c1000bc1a94002f0059000bc1024002f002f000bc01d4002f0071000bc0144002f0787000bc0854002f02f1000bc003c002f042d000bc1e0c002f01e3000bc072c002f042b000bc0794002f0431000bc0084002f0711000bc1d84002f071b000bc0ffc002f0405000bc0bec002f03ad000bc060c002f017f000bc0024002f02d7000bc1684002f0017000dc014c00370497000dc0aa40fb1001780008005e00720017832f8005e059a001781c18005e05a2001781a68005e03560017829e8005e06ce001781cb8005e0fba001782498005e05aa001783c38005e042a001780108005e076a001781e08005e0596001783ef8005e0376001783d180e720013003f0004c00340a69000781688001e06ce000780078001e085a000780108001e0e22000780008001e059a000780028001e00720007832f8001e0356000781678001e0646000781928001e0886000781c18001e070e000782078001e0f06000781c98001e0b86000780038002601060009805e800260012001780168005e002e001b82158006e0be6001b800d800c605f6003182d6800c60fee003180cf800c6055200318056800c6015e0031817e800c605b200318220800c60456073a800dc00e40037065f000dc06ac00370001000dc1f7400370009000dc0084003702cb000dc1f7c00370393000dc005c0037049b000dc0744003701d5000dc0ed4003702cd000dc0b4400370367000dc0e5c0037001b0018c1b24006307190018c0e2c0063021f0018c08bc0799001b801c8006e0cbe001b80d58006e0002001b83ee8006e0012001b80108006e0596001b83ef8006e0726001b800b8006e0936001b80e88006e03aa001b81668006e0a72001b81638006e0be6001b80078006e0706001b81c38006e081e001b82158006e05a2001b81b38006e085a001b83888006e000e001b80168006e0106001b805e8006e059e001b81918006e064a001b82218006e083e001b81a68006e0a82001b82048006e0b86001b80028006e0396001b83c18006e05fa001b830b8006e0a8a001b82a58006e0036003182b380f42002f0383000bc0e1c002f040f000bc10a4002f0433000bc0014002f0393000bc0b44002f0367000bc003c002f042d000bc0084002f0711000bc001c002f002d000bc105c002f03cb000bc0c0c002f03bb000bc0024002f0083000bc02f4002f02cf000bc0c8c002f0325000bc110c002f041f000bc06ac002f0039000bc197c002f034d000bc1504002f0409000bc170c002f0001000bc0ed4002f02cd000bc0e5c002f02cb000bc1e0c002f0709000bc00c4002f02c7000bc1564002f00170019c15140ae5) (ReplayFast.packedGroup 3 0x367000bc0a64002f04b7000bc001c002f02b1000bc0084002f0039000bc197c002f0001000bc1f74002f03b5000bc0b34002f000f000bc10b4002f0005000bc0e5c002f03c1000bc0e1c002f040f000bc0d34002f028b000bc005c005f04310017c07a4005f01d50017c0794005f04e30017c0fcc005f00130017c00b4005f01c70017c0714005f04150017c0974005f002f0018c0fe4006307510018c1c14006303bf03f8400be046e002f81cf800be05f6002f8133800be033e02fc800bc0b44002f01ab000bc0e0c002f0367000bc0a64002f04b7000bc001c002f02b1000bc00e4002f065f000bc0004002f07dd000bc0ed4002f02cd000bc003c002f0005000bc0e5c002f03c1000bc0e1c002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f0009c1024002700070009c0ac4002700010009c0b34002701ab0009c00e40027065f0009c0e5c002703c10009c0d34002706a50009c02cc0027059d0009400be0002002f8166800be0356002f8168800be06ce002f801c800be0cbe002f81cb800be0782002f81a6800be0706002f82a0800be0d4a0058800bc0b44002f01ab000bc0e0c002f) (ReplayFast.packedGroup 0 0x9c0b44002703670009c0b3c002703230009c0c94002704430009c107c0027))))
def a14 : List (Nat × Nat) := [(3,0xd283fc102050), (4,0x128034012407003701800bc052011), (9,0xd283fc160081), (11,0x34a0ff04080c0052011), (13,0x7030d284b82580ff03780f007603701800bc05a011), (23,0xd283fc122081)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c702594007e001e001f80d58007e05a2001f81b38007e0072001f832f8007e072e001f81658007e0fbe001f81c18007e070e001f82078007e0d96001f83ce8007e0f62049a800ec06ac003b0007000ec0fdc003b0039000ec197c003b07dd000ec0b44003b0367000ec0d34003b0383000ec0754003b001d000fc14f4003f01c7000fc0944003f0017000fc12dc003f01b7000fc131c003f04bf000fc088c0c25001d8003800760072001d832f800760356001d83ee800760ffa001d81688007606ce001d81cb800760782001d81a6800760706001d81f18007604aa001d81bc800761002001d81cd80076047204b6800bc0e0c002f0387000bc103c002f000f000bc10c4002f0015000bc001c002f0001000bc10b4002f0425000bc00e4002f065f000bc06ac002f02d1000bc0d9c002f02cf000bc0c8c002f0325000bc110c002f041f000bc0b2c002f07df000bc0d34002f0783000bc0a84002f0541000bc187c002f0409000bc1ee40c31001580038005600720015832f800560356001583ee800560ffa001581da8005605a2001581b380056072e001581e0800560596001583ef80056069a001581c180056004a001583a9800560412001582ce800560ff2001583fd8005609360015800f800560e12001580ef800560c260015836f80056098a0015826c800560ffe0015812e80056038e001581be8005609660015833f800560af600158343800560ae204a68003c00e4000f065f0003c06ac000f07dd0003c1ff4000f03b50003c0b44000f03670003c0e5c000f03c10003c0b2c000f07df0003c0d34000f03830003c0844000f06a50003c151c000f053d0003c001c002b0753000ac1fe4002b06fb000ac1e84002b07fb000ac126c002b0709000ac077c002b0571000ac1ffc002b0613000ac129c002b025d000ac07e409b1000781c18001e05a2000781a68001e03560007801c8001e0cbe000781b38001e0ffa000781cb8001e0782000783528001e0a7a000782a38001e0a82000781508001e0422000783ee8001e076a000780008001e070e000780078001e085a000782128001e000a000781678001e0646000781928001e0886000782078001e0f06000780038005601060015805e800560c3e0015836e8005608620015817e8005603aa001582708005604520015838c8005604860015810e81c12000f02cb0003c1f7c000f01ab0003c0e0c000f02d10003c00e4000f065f0003c0d34000f03670003c1ff4000f03970003c0f04000f06a50003c151c000f05410003c1214000f03870003c103c000f04290003c10cc000f00050003c105c000f053d0003c0fcc000f000f0003c10b4000f07110003c0b3c000f03230003c0c94000f04430003c107c000f04090003c0a84000f02110003c1f74000f03b50003c0004000f04250003c1014000f07830003c001c002b025d000ac0af4002b01bf000ac0f44002b0015000bc10c4002f049b000bc187c002f003f000bc0244002f0709000bc0304002f00c7000bc14d4002f02c5000bc0de4002f0653000bc0a0c002f0003000bc13bc002f0499000bc0bc4002f0403000bc0a34002f0237000bc184c0985001581688005606ce001581a6800560ffa001580d58005600720015832f80056072e001581e0800560d4a001581c18005604220015812e80056037e0015825b80056038a0015800780056085a001581e8800560a7a00158150800560fba001580008005603960015816780056064600158192800560886001582ba800560596001583ef800560d82001583c1800560546001580f48005603aa001583768005609c6001581fa80056017e0015800980056002a001781cf8005e0ce6001781fc80f22002b065f000ac0844002b0013000ac0ed4002b037f000ac188c002b04cb000ac144c002b03f9000ac07cc002b01f1000ac0a3409b5001383428004e0ce204ba8003c0e0c000f03870003c103c000f04290003c10cc000f00050003c105c000f03cb0003c0c0c000f02cb0003c1f7c000f01ab0003c0b44000f00390003c197c000f034d0003c0d9c000f07fd0003c0e5c000f03c10003c1a94000f05470003c1504000f04850003c14f4000f03f30003c003c000f042d0003c1c44000f02cf0003c0c8c000f03250003c110c000f041f0003c1024000f02a10003c0844000f07dd0003c0ed4000f00010003c17b4000f01cb0003c1014000f05750003c1b04000f057d0003c1134000f07830003c0b04000f01c70003c090c000f023f0003c0b64000f02fd0003c112c000f06e70003c1b74000f00b70003c015c000f07ed0003c0314000f00c30003c0674000f05a70003c18ac000f07650003c1494000f06950003c1294000f07d90003c0a1c000f00150003c0074000f04310003c1004000f04410003c07a4000f067b0003c0d7c000f0731026b40006001e0001821680006000a000180d58000605a2000181b38000600720001832f80006072e000181e080006059e0001819180006064a0001822180006083e00018165800060fbe000181a680006070600018166800060002000781da8001e0fba000780108001e000e001381588004e005e001382048004e0e360013800b8004e07a200138009800b60a7a002d8016800c60372003180d7800c6036a003181f9800c604ba00318018800ce04860033811f800ce078a0033817e800ce033e0033817d800ce04be00338255800ce0fd600338384800ce0a8600338385800ce0c2e0033824d800ce090e003382f9800ce06a604d08018c0e0c006302d10018c0d34006301ab0018c00e40063065f0018c004c0063053d0018c0fcc0063000f0018c10b4006303670018c0b3c006303230018c0c94006304430018c107c0063002f0018c1024006300010018c1f740063071b0018c005c006303d10018c06dc006301b90018c00b4006300070018c0ac4006303b50018c0014006303970018c0fdc006307b90018c131c006307c10018c12fc006302230018c0bec0063019f0018c0bf4006307190018c07540c25) (ReplayFast.packedGroup 3 0x380018008600920021838480086074e002182948008600b6042a800ec001c003b0039000ec197c003b01ab000ec1f74003b07fd000ec0ed4003b02d1000ec0d9c003b0397000ec0f04003b034d000ec0074004304e30010c1c240043037b0010c007c004300210016c0b54005b01d30016c00b4005f03e30017c0fb4005f069f0017c1fbc005f03d90017c1a34005f04a70017c0d740915002d81b3800b6072e002d8271800b606f6002d81c5800b6076a002d80e3800b604a2002d8259800b6096a002d838c800b604de002d81b48129a004300390010c197c004301ab0010c0b44004303670010c0e5c0043001d0010c138c0043037b0010c001c004307fd0010c0ff4004307870010c09b40043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x381678000e0646000381928000e08860003820f8000e0a82000382048000e0a7a000381508000e000a000380038000e002a0003817a8000e082a000383ee8000e076a000380008000e0396000382028000e070e000382078000e0f060003817e8000e0dba0003805e8000e018a000380418000e0ea2000380118000e046e000382868000e1002) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3832f8000e0356000381688000e06ce000381cb8000e0ffa000381e08000e003a0003812b8000e04ba000380df8000e07a2000381c18000e069a000382a38000e0e22) (ReplayFast.packedGroup 0 0xe001e000382168000e0072))))))
def a15 : List (Nat × Nat) := [(0,0x6941fe081), (1,0x1a507f83f01c20d0), (3,0xd283fc1c20cd), (9,0x3ec1d80e106b034019a08c), (10,0xd283fc1c20cf), (11,0x6941fe0e1064030016c0b1), (14,0x1a507f83b41c20d0), (15,0x34a0ff06802fc1740b6)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11822180046083e001181a680046000e0011801c800460cbe001180d580046076e0011836a8004608120011800780046085a001182e180046000600118000800460bda001181cb800460782001180e5800460706001181c380046081e00118214800460866001182ba80046080e0011821d80046080a001182be80046089a001183c180046083a001183b280046002a001182d08004607a20011800b80046071600118225800460466001181a4800460a52001183ec80046052e0011802180046016e001180378004608060011817f800460a1a001180f78004604ea001180088007609b2001d83838007604ba001d8179800760d0606f2800bc003c002f042d000bc001c002f0003000bc0e0c002f0387000bc103c002f0429000bc10cc002f02d1000bc0d9c002f02cf000bc0c8c002f0325000bc110c002f0575000bc101c002f043b000bc1074002f0015000bc1684002f041f000bc1014002f0783000bc06ac002f05c3000bc17b4002f01cb000bc1d94002f02cb000bc1f7c002f06c1000bc00e4002f041b000bc16fc002f034d000bc197c002f03b7000bc1b54002f0409000bc0e5c002f057d000bc1134002f0373000bc1124002f033b000bc0114002f0529000bc0a6c002f07b7000bc0154002f0513000bc13bc002f0401000bc0a44002f0333000bc024c002f01f7000bc1a5c002f03cf000bc1354002f0681000bc0a4c002f023f000bc08f40905001581688005606ce00158167800560646001581928005608860015820f80056080a001583c180056001e00158216800560356001582e1800560bda001580e5800560eca001581db8005600720015832f80056072e00158158800560bd6001581a6800560daa00158001800560596001583ef800560d82001582be80056089a001581c18005605320015801f8005601220015825b800560a520015814d800560692001582258005606e6001581208005609aa001582248005603fe001580fb8005603ea00158344800560676001581c2800560e660015827780056069e001580138005607ba00158110810fa001b03cb0006c00ac0835000780018001e000a0007801c8001e0396000781688001e06ce000781678001e0646000781928001e0886000781658001e0fbe000783608001e0706000781c38001e081e000782148001e0866000783c18001e05f2000780158105a000700010001c0e0c000703870001c003c0007042d0001c1094000700390001c197c000701ab0001c072c000702d10001c0d9c000702cf0001c0c8c000703250001c110c0007041f0001c103c000707830001c1f74000700030003c0ac4000f021b0003c1024000f071b0003c174c000f00bd0003c001c001b01e30006c07a4001b061f02184001e001e000782168001e05a2000781b38001e059e000781918001e00720007832f8001e0356000783ee8001e064a000782218001e083e000780018001e0436000782048001e0e36000781588001e0396000782e98001e00ea000780028001e002a0007810a8001e05e2000781c18001e070e000782078001e0852000782198001e082e000781e58001e0606000782f68001e080a000781658001e0fbe000783608001e0afa000782268001e069a000783c18001e08560007800b8001e0c5e000780f28001e0e22000782188001e0eca0007800380036001a001d801f800760e6e001d802d8007600ba001d820080076074e001d8225800760696001d80148007606e6001d822880076067a04488003c0b44000f03670003c0b3c000f03230003c0c94000f04430003c107c000f04050003c0e0c000f03870003c103c000f04290003c10cc000f00050003c0054000f04170003c0f2c000f03030003c1e0c000f000f0003c10b4000f00390003c197c000f01ab0003c1f74000f00030003c086c000f04090003c1c6c000f02b10003c072c000f05d30003c01d4000f05ed0003c005c000f062f0003c1c44000f07650003c0794000f04310003c0d34000f03b10003c0e4c000f042b0003c001c003b0071000ec1ff4003b0397000ec0f04003b02cb000ec1f7c003b06c1000ec1684003b03d1000ec1e7c003b001b000ec0e74003b02a9024b4005e001e001781c18005e070e001782078005e0856001782168005e05a2001781b38005e059e001781918005e00720017832f8005e0356001783ee8005e064a001782218005e083e001780018005e0436001782048005e0e36001781588005e0396001782e98005e017a001780008005e0f06001781f98005e0a5a0017837b8177a000f000f0003c10b4000f02d10003c0d9c000f02cf0003c0c8c000f00390003c197c000f01ab0003c1f74000f03250003c110c000f041f0003c000c000f021b0003c1024000f071b0003c0ac4000f01cb0003c174c000f00bd0003c0854000f00010003c0e0c000f03870003c103c000f034d0003c1e0c000f053d0003c005c000f03f30003c14b4000f01e90003c177c000f03f502154000e0706000381c38000e081e000382148000e0866000380028000e002a0003820b8000e0796000381818000e07760003801c8000e0cbe000380d58000e0fba000383fe8000e05a2000381b38000e072e000381e08000e0596000383ef8000e059e0003800e8000e04ae0003812e8000e037e0003825b8000e0386000380e08000e0006000781648001e000e001f80ea8007e04e6001f81bc8007e0ae6001f800f8008609520021825080086071600218163800860456002181d5800860a920021826a80086071a04a28003c000c000f000f0003c10b4000f00390003c197c000f01ab0003c0b44000f03670003c0e5c000f07fd0003c0f04000f001d0003c095c000f025d0003c06fc000f03d10003c0b3c000f03230003c0c94000f04430003c107c000f03830003c0d34000f05410003c1024000f053d0003c0a84000f00150003c001c004303b50010c0004004303870010c103c004307830010c1c24004306c90010c10ac0043039f0010c1bdc004307b90010c02f40105) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x41f0008c1014002302cb0008c1f7c002306c10008c15f40023044d0008c0d34002307830008c02fc002300bd0008c0314002300c30008c031c002300070008c0034002303b70008c0094002306ad0008c0c04002306d50008c1c44002303f30008c1024002305c30008c174c002302b10008c1bb4002306c30008c0fa4002303fd0008c0b4c002300170008c106c0023041d0008c0044003b05bf000ec1d94003b026b000ec19b4003b044b000ec1a5c003b0349000ec0ccc003b0529000ec021c0a25001781688005e06ce001781678005e0646001781928005e08860017820f8005e069a0017801c8005e0cbe001780d58005e076e0017836a8005e0812001781cb8005e0706001781c38005e081e001782148005e02360017808e8005e0e020017837d810e2002b0003000ac0004002b0383000ac0e1c002b000f000ac10b4002b0425000ac06ac002b02d1000ac0d9c002b0039000ac197c002b0397000ac072c002b02cf000ac0c8c002b0325000ac110c002b041f000ac0b2c002b07df000ac1b04002b040f000ac10a4002b034d000ac1e0c002b01eb000ac078c002b01e9000ac077c002b0711000ac0fcc002b0431000ac170c002b061f000ac02fc002b00bd000ac0314002b00c3000ac031c002b0007000ac0edc002b06d5000ac1024002b0619000ac0034002b0301000ac0044002b011b000ac0474002b0701000ac1bec0871001181588004605a2001181b380046059e0011819180046064a) (ReplayFast.packedGroup 2 0x2300150008c0a9c002300030008c003c0023042d0008c17b4002300390008c197c002301ab0008c072c002303830008c0e1c0023040f0008c10a4002304330008c0b44002303670008c0b3c002303230008c0c94002304430008c15d4002304070008c10ec0023))))
def a16 : List (Nat × Nat) := [(1,0x6941fe0e1), (3,0xd284781fe0ce), (6,0x358969823c0e001f008003e00e), (8,0xd285041fe0bb), (10,0xd283fc17e0bb), (11,0xd381a507f833c0c2051)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6d303c24007e003a001f80038007e0076001f800a8007e001e001f82168007e0356001f81688007e06ce001f801c8007e0cbe001f81cb8007e0782001f80e58007e059e001f81918007e064a001f82218007e083e001f81a68007e0706001f813f8007e0a7a001f83908007e0812001f82e98007e0166001f815880fba003b0011000ec0054003b02a7000ec0004003b0383000ec0e1c003b000f000ec10b4003b0425000ec06ac003b02d1000ec0d9c003b0039000ec197c003b0397000ec0b3c003b0323000ec0c94003b0443000ec103c003b0783000ec0edc003b0025000ec1ab4003b07d5000ec1c44003b03f3000ec170c003b061f000ec1b74003b0431000ec1784003b03df000ec0fa407f9) (ReplayFast.packedGroup 0 0x10c00e4004301cb0010c1bb40043))
def a17 : List (Nat × Nat) := [(14,0xd283fc19e0bb), (15,0x1a507f8304176030), (16,0x358974034a0ff067027810006102f0138074036)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1042 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1042 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1042 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1042 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1042 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1042 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1042 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1042 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1042 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1042 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1042 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1042 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1042 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1042 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1042 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1042 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1042 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1042 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1042 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1042 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1042 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1042 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1042 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1042 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1042 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1042 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1042 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1042 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1042 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1042 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1042 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1042 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1042 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1042 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1042 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1042 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1042 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1042 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1042 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1042 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1042 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1042 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1042 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1042 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1042 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1042 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1042 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1042 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1042 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1042 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1042 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1042 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1042 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1042 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1042 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1042 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1042 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1042 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1042 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 62, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1042 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3838) : outRef i%2≠0 → outRef i/2<1042 ∧ newAt (outRef i/2)=i := by
  by_cases he0_30 : i<1920
  · by_cases he0_15 : i<960
    · by_cases he0_7 : i<448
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
        · by_cases he3_5 : i<320
          · by_cases he3_4 : i<256
            · have h := routePg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
          · by_cases he5_6 : i<384
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := routePg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
      · by_cases he7_11 : i<704
        · by_cases he7_9 : i<576
          · by_cases he7_8 : i<512
            · have h := routePg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := routePg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
          · by_cases he9_10 : i<640
            · have h := routePg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := routePg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
        · by_cases he11_13 : i<832
          · by_cases he11_12 : i<768
            · have h := routePg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := routePg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
          · by_cases he13_14 : i<896
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := routePg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
    · by_cases he15_22 : i<1408
      · by_cases he15_18 : i<1152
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
      · by_cases he22_26 : i<1664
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
        · by_cases he26_28 : i<1792
          · by_cases he26_27 : i<1728
            · have h := routePg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := routePg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
          · by_cases he28_29 : i<1856
            · have h := routePg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := routePg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
  · by_cases he30_45 : i<2880
    · by_cases he30_37 : i<2368
      · by_cases he30_33 : i<2112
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
            · have h := routePg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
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
            · have h := routePg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
    · by_cases he45_52 : i<3328
      · by_cases he45_48 : i<3072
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
            · have h := routePg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
      · by_cases he52_56 : i<3584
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
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3838 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3838 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3838 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3838 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3838 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3838 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3838 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3838 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3838 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3838 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3838 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3838 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3838 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3838 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3838 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3838 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 18, newAt (1024+i.val)<3838 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1042) : newAt i<3838 → wantedMask (newAt i)=get4 s18 i := by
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
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
