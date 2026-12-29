import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3940e4238c0276393ce2f0500103161010216040ff1600e4038b852b01b452701b006b149450013fc2f50dd82c30ecc4140b743720eb8e2d09983400e680fb03e83960e540f80d08064018c33a0ce406201540f4098404f03bc13a04cc13204c40e103740dc036c0b102ac04000fc03e else (if page < 2 then 0x1cc0721d04e701cdce7739c4e673978e533914e3311984d313204ce13405a80ee05ae0ed462d169c5aa1a583b716a462939983a00e8839e0e7c6160e845850e005680de8627159437d198037c15986233994e510d205300d1061438f8610183c3100c085640c1c5a50c305c41680e5c else 0x22e05d017787d317687cf226c5db1f448b316c05b616cc7a122245b515a47761dcc7743a50e8f3a24e8139ace573924e3710c844310f84400ee87a00ef483d1e783880e107721dc03210c6876e0c747991dac31f1ee876d1e60e8039a8e4838d8e4738d414504281073918e3402e8075)) else (if page < 4 then 0x2850a131c0870721c070921c48e43a90ea33a84e9e3a60e8c3a14e7d39d8e6f3990e593934e3b2160ea23a74e8439b8e4c38e86ac1a7469e210c69f2114e913a0ce4b38e468419c867419d482e2230e9b3a54e6c3960e3817d460018147ea18087e522a86031f988a818107e7230c8a9 else (if page < 5 then 0x33acb553200cad31ecb543304cab3268c672b94ae42b80c982ab8c992ab4aab3254aaa3250a3728d8c6428d0c631458c453104c402d34b942d04b402f54b432fbcb472d18b902fb8bb42ddca2f28b8b6d28b4a692998b292a7cad72b54ad42a60a952a4ca9229d8a7029b8a6d285ca15 else 0x2ac4db12a10a3f28f8d9628f0d9228ecd91361cc181c8471c1c7471e1c8c7281c7cc2e1c9072630b4bfa3320bf4332cc0a3330bf934a4c02331cd4b3010cca3488cb42f5cd0832bccb13524bda32c0d063274cf93270c9b33d8b9d321cb98340cd202e6cc8533fcd2a31c4c6e33c461b))) else (if page < 9 then (if page < 7 then 0x34c0d3337a4e19343cd0e3840cda23ec8ff24189032424904242c90723f890524309082428cd1335cdd1385ccd63880cb732f0dc832e0dc53838e1e3228c8f36bcc8c382cc8d36b4e1430c0be02f7cdc42e90dab36a4dd42d80b5c36a0b5e36fcb5f3724da736f4d952cc8aeb3620ab5 else (if page < 8 then 0x19705550f9c2b01440ce1183094d251493124bc91f23208ac2234877217884d20e08301fd07db1e907861de87501ac06a01a1867618d060917a458c14d84ed11343c00ea43890d3c3280a2814904300bd01e0d7835ecd7c3804e033898d7d3808e2738a0d7237dcd543888d3d34c4de7 else 0x1eb07a91e9878d1e2c7891e207871d8475e1d6c7591d5c7551a4468f1a3468a1a24687196c6561948651192859716505931648551153454b15143e20f843e00f783db0f543d20f443cf0f383c90aa02a60a942a10a7c29e0a7429c0a602970a502930a3893a24a086820747b11e38765)) else (if page < 11 then (if page < 10 then 0x276c619244c58b1e14535144c8870ea03a50e9c7810e9883e1e0083c0d3834b0d3474c0d3082a20a08122044628184c61218443b904f03990e601370e080b302c833e0cf40af03f80f503cc0f0037c0da0198056014c050010c04100f40483aeceba3ad8866219086321847af1eb87ad else 0x315ce0f3830e163834e0a2df8d9a2e00de43664b7f3660de03148d093410c5033bcc4f33b4cec2b7cade2f58adc2ee0bb72b60b9e29e0a772e54b9329d4a722dbc9f42f649e52e689e42e38aaf2aa0aa22a84a9a2a5ca9028e4a3028a8a29286ca192858a1227d49ea27789dc28749dd) else (if page < 12 then 0x30487930960dcb3044c10307491c1058dcc37f09a926b09c4267c26309889ad00847f026807541cb0b1b3468aa319dccb915683111c2cc161cb409018b036315848213088c5b3560cdf1990bb21954c8618d8d0701dc6782954af22828d14129cd252308ca336e4ca131c8c753678d8c else 0x21b486e20147b51da065e15602ba35d4eab00b40cf33887671ed0d86362462b11603671bf09952690b0e2b2426a1d9892b2e0c9521c0426427f8d442e9c5ff1a4ca9e2fa48e836b05591574364015cd3722446693adc3e409ec5602388a0e344890d275426e194cebc3570bae08e8bf0)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x37b0c392f985213240ac02af4c372e1c09f1e407b333a0cc42a2cd1c2e24b8b283cbeb2800a0d2c80cc32830c931ff83560d5035a0d6c577148033813c8089022c0d400e403600d4911244889322103610eb036c0db47943ad46943ad06213acc620155c59c3ac859b3ac4eac38948e1 else (if page < 15 then 0x35b0b652da4baf2924a47317cc381bd0a5430cc028009c0bf2b20d810338a5e2c74a5f2ac0ac204ac60d2910af82c3cb092808a032cfca622b1cacd2b28ab8291857a15f057e2cf812e34d8c612c30c5c35bcd6b2bd0af62964c243094d3834e4d593748c262af0d6d3574d5a1b9cb33 else 0x4742160cb42481cf86c70938731085438c0e3838b067c192020c079026009a026409b06543291b006c31b184ac1f784bd12ac125048410e01f04a9254032f146c654024867935b8b162bd4af137fcaef2878c1c370cd2e287ca562da8b1c3638b1e0320a8f32440260314af32af8dfb)) else (if page < 18 then (if page < 17 then 0xba417b068c48101642e60f94208081c75305481830b102cf23d819a27280a40e6c3430df8bc902046e311b066c2b6c66a0fa4a0403d8c6f2c2c9d411a0b10288c5bf28ccd34305470e2bf8245025007b15cc38a1a9467a19f44690da068b11c847f17b84f1046c6a61aa02140898518 else 0x6d816c0b2c43c121cad3121845920109231f8c20e0818824073842e1fac27506507e11530d551fb049701084440750c080dc01a41120a651a8c1ec1fc440a07dc18e08349241ad832305fc5e1073419e1ad441506b443010d49c1270846f1aa818424dc92c175cb2b057466d05e00e7) else (if page < 19 then 0x30683ed0fb04850f5c3f1345463835086d3246ccac0e4483b2024a243594c9f3278c203590bc52f1c8473704dc236ccdd73764a8a2ec4ab236c0db42f34bce377cd4136d4ddb3778d5137747dc22ec7b9203880b131cce70958e12339464b10ec20f06c828606d03d816bc8bf3188d17 else 0x28444b42a6c1c719088761f24c4d06d494a32cc94b314c4c020940c0378cd5234bc7e21e744be3634d5e338c4512940da11d480c40a541cb18fc9b718f0640124864518f435c1ab45f4178c45c18944f02240d85072093d0ff4dfa092c08e1788d67116c2ea0f4073017cc3ea0f142cc))) else (if page < 23 then (if page < 21 then 0x228819127e44e00c543a4349c9e62ff845427c4b000ec42701be02ee1bf890f008864c1ed8bbf2b381a0198c2e12d5cea517340a1061806f1be82bb0b88ac1203c1121ac81180b9452c21747c4103cada0a4028f38acb4e076017e06fc1c210d04a1102cc0b09501eb2034b3d0890366 else (if page < 22 then 0x17bc2030f0894824885c230006992118872181c4b63164a0817f860622807ed0090ead21703b00d40d2406a00230d741551b5ca4a25cc86a05dc0e808d8237123085f0814da218a873912884bf128cd562a2069535182e40b9c46106e8013007001400440091fd400d09288a522988a3 else 0x1228ce007244b30174cd9368c24925880a32c548f826d487e12705ab2bf03620d7c8c00fdc400122c23e23e8bed07a83ff2e7c5f210a4895105c1cc19946671c349652e4417024004bb342cd0c2b0c6bc11dc6bb19889bd12809b21ec05ba0c50c540b681ac06c01ff11a81aa06f8202)) else (if page < 25 then (if page < 24 then 0x26609ba25f42b70ae0d28349893e2604984262098c371898a2aec9861d88dae32e8dcd381ccd22ae89832538e0513dcd2d1f54d6605e84e41de08391a847df09642381b306e51cb84eb259056f27bc0e626646dd1b706e024fc460208cbec2780aed17009a51220810305c66f0254181 else 0x1f7459d219464125c41850b54ab927fc9591354c5e25b09ae0508639344c99b257c79623b8cd03314d6925d497f3390ce6254463725f89ce25f09d9260827d09e82bc34589bf255c96309c444628f4b1f2668eb03ab83601e54769197c3ee0fc02b91edc75635849761eac93c253c9a6) else (if page < 26 then 0x25a871819184ee08602551b58763132c84e13244ca0ab842008885e014b496819b89921b683301bc041108b017407f022707f41fa18d449b341435e057038510e817d32a44243af4eb93ae0221078896f10107d4193870c17b436f0fe86c90bbc46208100011388d192eb49550f0ccfb else 0xec125c006101809aa06604a41fbc09725d051a1c64b492d8424c08f042117c04cd08a0428)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x2088257121c75c115c76c110838e01ec7251c8c722300c44a145046905880fc191cca91d6c11b18744d332089db1db829e0538a1211a0b46085406d118042d2b3c20d34fc3c812803753cc0200039c2011dbc6170c3876a259c001189096607ac062009085d06744440bc016c02703c7 else (if page < 2 then 0x283072909c8dbe1ae075a3cc0f3011584bb120c28e122c52f14881831accf30047c6ba132497100209da0ff866b249c7780a502920e0c9e12e0c9e20a80185130ca2206d88742db4f30127c8500bfc21a367cd2e0e547c01064760019409e097c9c00d0c4c008bc651087822d0be01c7 else 0x3cc0f303cc0f303cc0f303cc0f303cc04d23cc0f301c9c3f208b87333cc0a883cc0f302edcf303cc0f301df4504058cf3011f8f303cc0f301314f301c90a4b3cc0f302720f30189cf303cc03593cc0f303cc0f301418de63cc0f30256022c3cc040b01481ff041028131a46c51888074)) else (if page < 4 then 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f301458f301ac8f303cc06bd14dcf3015c41be24b4f301090c9c3cc0a493cc0f301f3cf303cc07b5061cba73cc0a483cc04a43cc0f303cc0f303cc0f303cc02b707a81bf3cc0f30321cf303cc01661294f303cc0f303cc0f30 else (if page < 5 then 0x45cf303cc0f303cc0f303cc0f30255c51728fcf300894f303cc0f303cc0f302148f303cc0f303cc0f303cc0f303cc014c3cc085a3cc018f231cf300960f300640c423cc09631898f303cc0f303cc0f303cc0f30284cc5b3cc0f301304f303cc0f3026a8f303cc0320080cf303cc0256 else 0x3cc0f302868f30230851514903703cc0f300664f30087c1a61070f303cc0de53cc0f303cc03453cc0f3013e8f301d989683cc0f303cc0f303cc0f303cc0f303cc0f303cc01593cc0f303cc0f303cc0f303cc0f301c08f303cc0f303cc0f303cc0f303cc0f303cc0a4c3cc0f3027a4f30))) else (if page < 9 then (if page < 7 then 0x3cc0f303cc08db0964f303cc0f303cc03293cc0f300c50f3009441b91850f303cc04d53cc0f303cc0f3014a81a73cc0f303cc0f303cc0b133cc04e7288c4e40390f303cc08171464a241310f30286cf3035f0c831308f303cc0f303cc0f303cc0f303cc0f303cc0f30110cf3008c4f30 else (if page < 8 then 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30108cf303cc0f30 else 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30)) else (if page < 11 then (if page < 10 then 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc04583cc0f303cc0f303cc0f303cc0f303cc0f30 else 0x3cc0f30202cf303cc0f303cc0f303cc0f303cc0f303cc0f3006e8f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30) else (if page < 12 then 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc09c63cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30 else 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30 else (if page < 15 then 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30 else 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30)) else (if page < 18 then (if page < 17 then 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30 else 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30) else (if page < 19 then 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30 else 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30))) else (if page < 23 then (if page < 21 then 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc09613cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30 else (if page < 22 then 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30 else 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30)) else (if page < 25 then (if page < 24 then 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30 else 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30) else (if page < 26 then 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30 else 0x3cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f30)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x25e12997847e5e111bc056027007cb42532d088fa02d0158037580bc05600bd603b01780afb01780ac017ac05e02d015de02d015802fb01780b40572908fca42239c06e02f013ee02f013801f380dc052027dc052027003de029013801f701780a404f9405a029012ea02d014809708104042011c2041010806708084032011c204101080770810404201f8202100f80460808403e0198202100f80763e111be01f00d803ef807c036017b603b00f806ed807c03600bec03e01b005db00f8074037d807c03a01bf807403600bae03700f805eb807c02e007dc03e017003d700f806402fb807c032017f806402e0079e02f007801e780bc01e00bbc03e011007cf008803c00f3c02200f005cd016807401b3405a011006cd00e804401b6807402200d9a02d006802e6804401a00bb402200d005f402200d005c9014806401324032011004c9008802400f48044012007c8044012007,0xaa60a900a7a0a640a370a210a0b09de09b009820955092708fa08cd08b708a108730846081807eb07be079107630736070806da06ac067e0650062205f405c605b005820554052604f804cb049d04700444041603e803bb038d03600334030602d802ab027d024f022101f301c50198016a013c010f00e300b500870059002c0000) else (if page < 2 then (0x15c092047003cf024811c00f5c09e049023d142679409a049022d042774109bd0425f41096d042534108fd0422340040010407c03c01c00c004182081020808704082031010e08104072021c102080f4043f407a035016fd02080f403bf408203d016c101e80b403bf408203d01ac101e80d405bf407a03b016fd02080f40770407a03b00ec101e80ec05b0407a03b01acec25fec07602b00dfb01d80cc037d80cc05601bf407602b00dfb01e80ec067e80ec06601bf4076033015f902080e4033e4082039014c101c80a4033e408203901ac101c80d4053e407203700cf902080e406f0407203700cc101c80dc0530407203701acdc25f37094f701b80cc02fdc06e033013ee033013805fb80e406e03399846ecc06e035019f603701a80cf88104062011e2031014804788104062029e203101680478810406202de203101780478810406202fe203101780b65e12d,0xa7d0a4f0a2109f309dd09af09990983096d09570941092b091508b108820853082407f507c70799076b073d070f06e106b306850657062905fb05e505b70589055c052f050104d404a70479044b041d03ef03c1039303650337030902db02c502af02810253022601f801e201b301860158012a00fc00ce00a00072004400160000) else (0x1e207103781b7881bc09e02ffe07103780bff81c40de04fe206f03380bf881bc0ce04ffe071037819f881bc0d602fe206f035813ff81c40de06be206d02680b7e81c40da02de206d03280b7881b40ca04dfa0710368197881b40d602de206902480a7c81c40d2049e20690328127881a40ce049b0853ec214db08526c2141b084bec2129b0847ec2111be05b027807ff81840be01fc205f02b807f0817c0b601fc205d0268077e81840ba04dc205d02d8077e81840ba05bc205d02d8137c81840b2019c20590248067c81840b2049c205902b8127881840a2011e20510248047881840a2049e20510268047881840a204de205102681278814409e011e2061028813f8814409e049e205102781369e141a784be9e11fa784469a11fa68446e813408a00db604f025802e7813409600ba4847e92111b20490238026b813c08e007,0xa0109d209a409760948091a08ec08be089008620834080607d807aa077c074e072006f206c4069606680652063c0626061005fa05e405ce05b8058a055c052e050004d204a404760448041a03ec03be039003620334030602d802aa027c024e022001f201c401960180016a0154013e0128011200e400b600880072005c002e0000))) else (if page < 4 then (0x54824411208799048822410f020710308106040f2071020c081f40e20618103f81c40830207f0388186040fe079038dfc2fb7f0bcdfc2e37f0b0dfc29f7f0a4dfc2837f09ddfc26f7f097dfc25b7f094dfc23f7f088ff03d81dc0bf7d0bcdf42c37d0a0df425f7d08fdf4223f40f605d01eff03d816c077fc0f606b01dff03d81ac0b7fc0fa07b01dff03e81ec0b7790a6de42837908fde4223e40ee05901cff03b815c06ffc0ee06701bff03c81dc06ffc0f207702bfd03c81d40cb710b0dc429f71097dc425371088dc010007103701b00d00500187881c40a2031f104081c4063e20810388147c40e2069018f881c40d2051f104081c40d3e207103680c7c40e206d028f881c40da069f103881bc063e20710378147c4102071037f881c40de069,0x91308e408b508860857082807f907ca079b0785076f07590743072d0717070106eb06d506bf06a90693067d066706390623060d05f705e105cb05b505870559052b04fd04cf04a1048b0475045f0449041b03ed03bf039103630335031f030902f302dd02c702630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0xbb05b82d4167e20c10588247c41820b1054f883041620adf105882b4153e20b10578247c41820b1057f882c415e0adef05f82bc1577e0af055829fb415a0ab046de82b415608dad055829411b7e0bb05782afac15e0ab045f582ec15e0abbb05782ac117760ad055822fac15e0ad055d782b415608bbb05782b4157ce0af053821edc15e0a7043f382bc1520a7af054829c10f6e0af054829f941520a5012f282d41520a5e505682a414b6a0ad0548297841820a1048f08304142099e10508264123820a104c8247841820a104ee0828413a091e1060828413fc20a104f82470414209f048f0828413e099c105f828413f7609f04e826f5c16e09f04beb827c12e087b704f825c10f6e09f04c825e7c132097043e8824411a0899104782341139e0af04f823f3c12208f045e682b412208dcd04e824411b5a09d04882373415a08d045d6827411a08bcd04882341175a091046822f24152099044e482a4122089c904c8244113520990488226a4132089043e48244112087,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x67833419608beb0678334197d20c906282279c19e0c7043eb833c18e087e706b833c18fae0c9063821f9c1ae0c9063e7832418e087e7067832418fca0cd0648316000c105f02f01700b00504041820a1020e082c4142041c105c8284083820bd05081070417a0b9020c041820bf020e082fc14204180830417e0a1c105f82e4083820bf05e81070417e0bd050ff82fc15e09fff05f82dc15f7e0b7057827ffc17e0bb057ff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16ffa0c105e82b70417a0ad04efe830417a0b5c105e82d415bfa0bd05d82b7f41820bd05de082f417609dc105e82ec15b820bd05d82d7ec1760b3055fd82fc1760b3bf05d82cc1577a0bb05982aefc17a0bb059fc8304172099f906082e4153820b90548267e41820b905afc83041720b7c105c82dc133820b905b82a7041720b705aff83dc17e0b7f705f82dc14f7e0b7059829efc1720b7059db82d4166033,0xbeb0bbc0b8d0b5e0b2f0b000ad10aa20a730a440a1509e6098f095f0930090108d208a308730844081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x3e41ee0d705bff83e41ee0b7ff07c83dc1affe0f907b839ff41ea0e505afc83d41ca0b5fd07c83d41cb0007883b81d80e806802c3c41a20b1038c041e20b1038c041e20d1038f883a41a20718083c41d2071f107683440e30107883b40e3e20ed07481c7c41de0b1038f883bc1a20718083c41de071f107783a40e3e20ef07681c7c41de0cf057ff83c41de0afff07883bc19ffe0f1077839fc41de0eb057ff83c41de0ebf1076833415bfa0f107682b7f41e20ed066f883b41ca0adf1076839419bfa0f10768397f41e20ed075f883a41920a9f907883a4153f20f10748327c41d20e5054fc83c41d20e5f1074839c153e20e90738327e41e20e9073f083741b20a1fd06e833413bc20dd0668277f41c20dd066fc83841b2099f90708364193c20d906b8326020f10708347c41c20d1048f88344192091f10708344193e20d10668247c41c20d1066f8834419e091f1070834419fe20d10678327c41a20cf066ef833c1960c7df068833c11fba0d106682377419a0cb062f5833c19608b,0xbee0bbf0b900b610b320b030ad40aa50a4e0a1f09ef09bf099009600931090108d208a308740844081507e607b707880759072a06fb06cc069d066e063f061005e105b205830554052504f604c704980469043a040b03dc03ad037e034f032002f102c2029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x5b021406d500850144f021403d2008500878830414a0710208097660b2d980ca02081ff03ffd81efe40f3ee077ef037f481a7940cbc2061df02fee8177640b3ae057d1028e7813f3409b9604bc9024e3811ef407b7603bb901cdb80ded406b62031af017d580ae9c04f420219f00fce80766c037320199700bc880463c01f1a00d8b005c480261c00f0107883841830107c83c41830107e83c41830107e83c41c30107e83e41c30107e83e41e30107f83c41830107f83c41c30107f83e41e30107f83f41e3fe0fb07b82fff41f60ed06eff83f41f60bbff07e83ec1d7f20f706c82e7fc1ee0d705bff83dc1ce0d7,0x76f074d072b070906e7069e06880672065c06470632061d060805f305de05c905b4059f058a05750560054b05360521050c04f704e204cd04b804a3048e04790464044f043a0425041003fb03e603d103bc03a70392037d03680353033e032902f902c9029902690239020901d901a901790149011a00eb00bc008d005e002f0000) else (0x6701cc09dc00ce030013b380aa04efe06601f8099f00cc03c0133801980600266601540999c0cc0270133f819007e0246401cc091c00c80300123200aa048ce0640138091980c80260123f817407e01d7c02e80f003ae005d01800757405501d6702e809c03ac805d0120075fc0b603f00db8016c06001b5b015406d9c0b602700dae816c03a01b7e02b00f802cac02a80b33815804e0166602b009802ca803980a2a00aa028ce0540138051740a801d00a3f813c07e00f7e02780f801ef804f01e003dc009e030007a780aa01ece04f013803d9809e026007b2013c04800f5d027807401eb604f00d803d5809e016007bf812007e0087c02400f0010900398043801200600084801540219c09002700433012004c008640240090010ba04800e80216c09001b0042b012002c0085402400500109e0480078021fc08503f7c02140f1c00850304281573810a04ecc04281332010a048,0xaaf0a8d0a5e0a3c0a0d09de09af098d095e092f090d08de08bc088d085e082f080007d107af07800751072206f306d106a206730644062205f305c405a205800551052204f304c4049504660444041503e603b703880359032a02fb02cc02aa027b0259022a01fb01cc019d016e013f011000e100bf009d007b0066004400220000))) else (if page < 11 then (if page < 10 then (0x87042f3019f5039fb03580afd81ac097dc0ce027d2065012f50348197d816c0376c09601bbe05b00ddf02d812ee816c037ec0ba05bba05b025df02e816fb815c02f5c08e017be05700bdf02b811ec815c02fdc0b2057be05902bd902ad702af501c80d7a80d4067e80d4067c80d40677407a01dba01d006dd00e806fd00e806fa01b006d901c8066c8064013c806401364032017e4032017c805c0132c03600b9600f005d600f005ec01e00bd8034017e00d005c700b801e3803c00f3803c00f7007801e7004801ee009003f802400f6007e2c703e046efd6069dfe07001f80c1f80e003e0183e01c00780307001cc0c1fc0ce03f013bf019c07c0277c03380f004e,0x81007fb07e707d307b207910770074f072e070d06ec06cb06aa0689066806470626060505e405c305a205810560053f052b051704f604d504b50495047404530432041203f303d203b10391037003500331031002ef02cf02b00291027302520231021101f201d201b301950184016c0154013c010d00de00af008d005e002f0000) else (0x1da0e5052fa83b41cbea0e9072f5839fac1cbce0e5d7063825fdc1ae0c7df06b825fdc1be0d7df06b831f641ae097d906b831f7c1b20d7f505a8297d417a0b5f505c82d6e416a0a5f505a82ced41660a5bd05a82cee416a0b3dd04e8236f413a08ddd05082768413a08ddd04e826ef413a09b9d04d823764172099d904c8226e4132089d90508266e4142099a104c82266412e089a104c825ed410b6a09d9d042da82666410b3a099cb055822eac13608bcb047822eac11e08bcb046822eac11a08b8f046822f1c14e087a704b821f1c11e087a7047821f1c112087a7044821e5c1120878f044821f1410b4a0858d042c482162c10f16085,0x7bd079b077907570742072d071806f606d406b20690066e064c062a060805e605c405a20580055e053c051a04f804d604b404920470044e042c040a03e803c603a403820360033e031c02fa02e502d002bb02a60291027c025a0238021601f401d201b0018e016c014a0128010600e400c200a0007e00690054003f002a00150000)) else (if page < 12 then (0x1fe0df04fd7f06601329c0cc06401b80bc05b028013c01dc20df067f0837c13fbe0cf04fc001c20de0668324141f80f507202d00e96a0138098020808403ffe0df067ff83841bf6809c04c0213041680a104f8213841820b40508213041680a10488212aa00bc02200faa801f008803f841680a104f8212aa002800dc00ce06601c40a3c20b40508244109e20d10488130091b30788304083dc0d0067832818c08ef807b83981ac0b6c105f027c134096048822ef008003c81d80d006102480e34a0e5056e202d014e08104062011fc07c02040e20418003fc1820bb05c02d41600a0d283040832803400c00520260120022f808003e81b00ca05c01e00d6d415fc038018b802000e206e032814009a030014d7f02ac001ee0e106b8340141e20e505c02d41600a90534001fa0f40760370179be0d705f02e016e0b2d980ec06f9609e04e026e000ff07a03a01c00b803c018006d0007c83d01e20d805c02a74a035d982ec16b4e03701780a004f025001ef008003c81a00aa038e805c02c01520a40445f028013e09a04b023b5816c09804b821ad415fc16b6004001840b60580280083660bb05bf4238b83a81cc07f03881bfec1d60abfb075832fb41d60abe7063829fdc1ce0a7f7073831fd41ca0c5,0xe850e630e3e0dcd0dab0d890d670d1d0ce10c950c730c510c220be60baa0b6e0b3c0b0a0ace0aa90a6d0a3109f509c5097c094008ea088608630843081407d80774075106fa0696066405f305db0591053b04f104a80485045603e5038e0378035502fe02b4026b022201e601c1016a014700ee00cc00aa00880066004400220000) else (0x70237683800c1bbc1c0060d620d602b01534e833809d97c190048c460b601b5d305400a2bf0240021b20d20302bf1556aa0218108006aa808a042002ae816c0b4059d7f0640122bf833809dc80c8062f2033018b6603b01ada60a0030010003e01b80c005a020b5057f06002b007a018c00205a028413e0910427f83c41c20c905a0244109dc0b705802bc15408eec06e03341940c4046554017807c01fb306402e816c048d983e01740b603c694138098d806803301920c604402137783c419a0c105001f00c005b020d54027804401f5fc10bf80fb07503741757c0bc05d82c815409aac05401c4082031afe0ba01d7703041760b00578238117fc0c005f82e816c09efe0700300102071e907283271102a0051a501680a6d300700314803401600a0049007801e000f907b03a01b00b8e8471707281a80cd7e03f81c40ae04f02080df771ac67810201eaa804f017803ee008003881b80d804d02480c0053ea0f103a81c7dc1900c70436230d982d74a0f1038f083741b20cd05a0212aa013c03e00fb602d015806dd00e070007e83e81e80ec05e7d02f81780bb059026a9c071030817809e046017803abf838414209f,0xd8f0d5d0d380d060ce10cbc0c970c720c4d0c2a0c120be00bae0b7f0b5a0b350b130af10acf0a5c0a1009fb09bf0969092008d708a50868082b080807b2073f070d06f506b906700634060f05b905700534051204ed04ca04a5044e040403c5036e035603340302029102620233020e01eb01a201700141012900df009600320000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x4001f20f607a03a01b1e80ec07403941880a4c005f82e816c0ae04f7302d81500a7043009be817c0bc05d82c8155d80bc05802b414808cbc05802b41540a40467602f01600ad0550293e01800b905b02d0131720a70480224011980ba05b02cc0999c0ba05b02cc09dfe0c105f82d0167fe0bf05a02cc15fd40ba05702ac115fc0f7073035816df00d906b0320131f00e006c8358131cc0d6067031c10dfc0e006f833813d900a804c022410dcc0d6064031c10d9c0ae04f024011f820bf05a02cc15fcc0b6057029c10d960ba05602aeb207202d01580a93302a00d00380188b815006801c00c5dc0a803400e0062f605401a00700316107501e80dc06c03581280557f07301d80dc068033811804d7f06b01d80bc05802b811802d4f05a01d007803801a80c80492904c016007002000c80580116104c016007002000c805801141045012805401a00700300174f043011804c016007002000f41043011804c016007002000f2f043011804c016007002000fda8e82072e86072e8471707503980d4066e2c6ed0720192d4027013001c00c5a82bf82700396a0afe09800c5a604c00632f8330099a70cbf88c17403acbc623bf60b401a6222fde222fc82d00697e8ba20a80145d305600b2fd174efd174415802cbf05d1b4c57fd203c348070,0xf030eb90e700e270dde0d950d4c0d030cba0c710c350bf90bbd0b810b450b090acd0a910a550a1909dd09a10965092908ed08b108820845080807cb078e075106ed0689062505c1055d04f90495043103cd03690344032c02e002ae026f023d020b01e601c101a90184016c0147012f00fd00cb00a6008e005c0044002c00160000) else (if page < 15 then (0x10007f83e81dc0de05f5f02e016e0b2053025bd817c0b805b82c812df40be05e02ec16409ad0058028012208e0446802c01400910460223d817c0b805b82c814de80bc05c02d41640a48002f81700b00500103a01700a90530290111d00b805802a414c0a48b015806c01800b801a2c05600f006002e00686013005801c006802bb01a00cd0650310119d80dc06803341940c4a501a80b404e025802b601a00c90630310111dc0de068033c18c08ee8068032418c0c40447703781a00cf063022fb01780b005682a81195809c048023411400c9901c807403601a00cec01400910470230111bc0be050027c13408eee05f02c015e0aa0477702c015e0aa053023b3815c090047822810d9c0ae04f023c114086f0070034419c0c80487403601a00c90620223701a00cd0650310119d80dc068033419408cec06e034019a0c40466802c01400910470233401600910470230111740ae05602ac11402aea05d02b015608a0157502e815c0ac05580ab801a20ce0660320121980ac04e023411400c8003e41e80e806c02e3d81dc0e8073831814ddc0be05802bc14c08eee05f02c015e0aa0534001fe0fa07b03b817d0007f83d81dc0de05f6f02f813e09a04b023b7817c0a004f825811dd00b805802a414c0888003841b80d80680282000e106f03601a00a08003e41ec0f406c02e2000f907b03d01d00b88003f41f40ec06e02f2000e106f03701b00d08003841bc0dc0680283701780a004e82681190007f83e81ec0de05f4001fa0fa07a03b01790007e83e81e80dc05e40017c0b80580274081800a104f0270130090,0x1255120b11c21179113010e7109e1055100c0fc20f790f300ee60e9c0e520e090dc00d760d2d0ce40c9b0c520c090bc00b760b2d0ae40a9b0a520a0909c00977092e08e5089c0853080a07c10778072f06e6069d0654060a05c10578052f04e5049b0452040903c00376032c02e20298024e020401ba0171012700dd009300490000) else (0x4b00d803c01800b405400c9701b807c030017809801d3601f00e006e032013005a9c06e02f014009e0460075380dc05e028013c094046bf02000fe07a03b01b807d4e03701780a004f025003a9806c02e014009a04a0224b80dc03e01780a804c00e9d01e807c03c01d80a80353a03d00f807803b019006a7407a01f00ec06402a00d4780bc03e010007c03400e8f00f804001f00d005801d1002800c0040011007002220030010004401c00c0045200b00500248118088008a401a00b0050024811001148034014009204602200229006802c01400920460044780bc03e010007c02c00e8f017807c02000f806802d7e04001fc0ec06e02f00fafc08003f81e80dc05e01f5f810007f03d01d80bc03eb002000c205e02e01400416004001840bc05c02c0142c008003081780b805801058010006102f01600a0020a601b00b805002681280194c036014009a04a022003220050018008002200e0064400a00300100044018008b002000c205c02c0140041dc0be05802bc14c0860424d80ec03e01c00dc04c0169b01d807c03801b80c804d7607b01e00ee06602b00da5006801c00c00520240045e010007903a01a00b0038ff07b03c41dc0e105f7f83c41c20cf05f023b6417c0a004f825811ddc0e1067831812208eff07d03d81e20ee070f883241520a0048823b0415209f048823010ffe0e106e03401820a0fd07883841bc0d8066ff83e81f20de06082df401600a0048823010f820b505682a414c088f606f03601ae0c604b77037819e0ca063023bb81bc0d0067832818ddc0de068033c19408e8d016807401c00d802b2815409a0470230117f40ee07603ac1940aa8b00d803c01800b801a3405a00f007003600ade050027c1340960477602c015a0aa0520232000ff07d03d81dc0de,0x1473141c13c5136e131712c01269121211bb1164110d10b6105f10080fb10f5a0f030eac0e550dfe0da70d500cf90ca20c4b0bf40b9d0b460aef0a980a4109ea0993093c08e5088f083807e1078a073306dc0693064a060105b8056f052604dd0494044b040203b90370032702de0295024c020201b90170012600dc0093004a0000))) else (if page < 18 then (if page < 17 then (0xce04802000fe071030813c07c02f0100046aa047c12006e02800f806002f010004401d9c08003701840bc05b028013c04001b0074001fc0dc06102f016c0a004d01f00ec0419c09003701780a004f018008002e011003d540b082b80dc05001f00c005e020008df02e41560a7050027c11c086042007a000fe06e030816c0a004f01f008001d0007f03701840ae05002780f804000e8003841bc0d005a028010804c0245a62aa04400a0030010006c02200eb4c5540880140092030010004401d550220090030813c06002d00c80463c05e02b80f806e02f010007c023e20b8054829814009f048821c0e355023c05e02d80f804001f00c803bc41da0ea068033c19a0af0538212aa04b80dc03e01800bc01c00d004df81fc0ba04001b80b603e00f806f48140060020007c037018008002f7804001e40ec06803080dc0330007e03841b00d0066028013910030813c06001900880380110006c82f81700b40580210081b30a0030016a03e01d00c00417804001e40ec06802c010406f7c0bc05d82c815409e04e0236fc07f03b01c40bc04f02080de000e1068030417c09f047007af816c0a004f826813008e0435300d805c028013401e00b8003e41e80e805b82cc14ffe0f105b82c015e0a60477c83841bc0d006082d01094006001f407c0380180083c41dc0c105b82bc15408eee06082dc1600af047021fb81820bb05782b411c02eee05f02dc1600af04f821e000f907b03c41c20c905c4001820bb05b82d41600a0f106082e81680b30388106000ff07702f814009f0475380bc050027812808c00e9401a007003001480980111002800c002200e00600227407a01f00f00760320154e807c03c01d80c805401abe02000fa07403601700797804001e40ec06802c00e2f008003c81d80e806801c50018008001f00e0060020ac03600c005902b01200317a07d01f00f606a02d00ea800c004000f807803001050018008001f00f0070020a0030010003e01e00e00612c03600f006002d01500925806c01e00c005a0240065f010007d03d01b00b803cbe02000fa07a03a01b00792e01f00c005e02a013003a5c06e01f00c005e02a0074b80dc03e01800bc054026,0x18fc187217e5175b16d1164715c7154a14cd145013df136c12f91286121511a5113210c2104f0fde0f6d0f090ea50e410ddd0d790d150cb20c4e0bea0b870b300ad90a830a2d09d60980092a08d4087e082707d0077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x2aa047816c05e01f00ec04001f0075a8088014009a030014808002200e9601b007603001680a803a011d6207f02f815003fac42e208003f81b80c205001f0082b01560a104802375885f82c008003f81b80c205001f0082d3050018008003f80dc06002d0106b102d01580a9d042020c103e01e33812007103081475885fc10006e03081500a004f010003b5882000fe06e03081500a004f01f008001dbb8d8a05a02b6b109782000fe06e02a00f804001f0075f810007f03e81b80b603e00fe70320120071028e702b803e00f8003f81d80dc05e01f008003e0160076702400e2055028e702a012007102880a2000fd07d03b01c20cd05e670330120071028eee362858010006102c014009e0209b01d807c03801b807c012007ddc6c5030817c03fbb8d8a5a608f017807c02000f803b4a0cf06082f813fbb8d8a55408f017809e03e010007c033bb8d8a55408f017807c02000f807401dbb8d8a07f02f807fa01c80d806483181117c04001f40d805f02d80f2aa04b80dc03701800bc05a01f00769d07003380e2051b002000fa06102d814004001fc004001b807c03701800bc05202000755409704a00d004101f00ec06e03001780a402200ed621600a702000dc06102a014009e02000774108083840f8078d6217e04f02000fe076037013c07dc00ce038814402369828011006002000a003e018008002200efe06701c40de02fd6217e08f02000fe06e02a00f804001f0074001fc0ec06e02f00f804001f00d003b5885f810007f03b01b80a804f01f5a8048010404201fb4c12f06002000bc03e018008003e00ed6205f02a013c03fbb8d8a05f027807e000f907083781a00b40500212000fd07083781a00b40500212d3050018008003c80f80760300105d02b00fa04101eda608801c4092030010004401dd041f807ce820f803c74238183900e206f03200bfdc16c0ae053823ed3047822005001f00dc06002000f804401ddac2f00e106c8324100076034010406f698aa811002800c005a020008803a400dc05001f00c005e02d010004401c00b,0x179e172b16b81654161515a2156614e614731441140213c6134612b91287120711a31167113810bb107f10360fdf0fa30f300ecc0e8d0e1a0ddd0d5d0cdd0c9e0c550bfe0b8b0b4c0ae80a6b09c4093708f80885084907bc078006f30676060305c40544050504c6046203fe038b034f02e902c4029f0246020a017d00fd008a0000)) else (if page < 19 then (0x8003fc1e20ee07083401820be05057f04f007b4a09e00f6b10a082000fe06e030814007c020b4c16008083c418209e04801780a001ec4409e00f5a605ae230d980d7f01f60ed06b82eb981035881cfb01d40d7066032c1780b0056d841ae07a02f01700b604a00d6ee362835c0b5ac41ae05a02a7703a81bc0d7067823810f0007f83d81dc0d605f6b83381960abd7066032c1570007d83841ac0d00504001fe0f107583781ac0bed6065826f7c1ac09bd602df083741ac0cdfd06e835819bba0d6065ef83741adf60dd06b6b82e813809b0456b82e813c09c04deb033419608bd60678334197be0d6065f003741ae0cc04e7e03741ae0cc04e7f83f41f60d6fe07d83a81ae0bafb06b032fec1be0d6ff07d83ac1adfe0fb06b02eff41f60eb06b58010006102f01540a197c1f80cc03881b75885380fe07b03b81b80d605e02a014009fa7419c07f02f81535883f80e406102f8153c0041fe0fd07d83dc1dc0e105f02d0167d08d625540a703940dc05e02a014009e00ec441a5072c001fe0f9077037817c0b4059e230d980e806dac40c205f02a007f58858029c0e004001b80a8050027808001dac4aa811e02f015007c037010007c01d5f812004f007eb12aa04780bc05401f00ec04001f007670278120071028807bf017404101e80b78b83e015c07803881bf1c16c0a8053fc03dc18e0b6,0xfa40f330f0e0eeb0e780df80dd30dbb0d960d5a0d460d2e0ccb0c670c350c030bad0b630b340b050abb0a640a420a200a0b09dc09ad098b09690947090b08cf08a00871084f081307d707a8076c074a072806f906ca069b065106120585054604fa04e5047503e803c3035f032d02ee026101e101af012f00e600aa005e002f0000) else (0x1be0d70530238110087cbe160070033019008002f01400417c0b605802ac1520a004f824411c08bd6211e02f01740b205401f008003e00ed983e00f003a01b5a60d283901820b1030eee36281840be04fff05f82cc15e0a5d625a808f01780a803e01d808003e00ed986941e20c105f02c01030007e83d01e20dc05e02b74a0fe070830417c0818003e41ca0d805c0297fc1dc0d706782000f805d01065f07003300ba0569704400e205a02b014009203e017808002200e0054001fe0fc07b03b81d40de06bc001fe0f60770378177b308003fc1f80ee07503781ae0b7c804801c40c2051d620e002e815809bfe0ee067832410007c02e8083941b00d0066832418db20d202fc17b7e0bd05b02d01678882800c004000f80760300148083c41d00ad0548298148088f107283701a00cd0650327c41c20de06803041680a00420130091680a803a01a00700360180057f82fc12003a01b004358969823c05e02a00f804001f0076cc0a203a01b4001c20d006482d013e084d9832009003a01b6cc1c006001d00db5896982c008003081780a805002680836608501d00db660ce02700e806d88818003400e0063a084001d807b02e80f6e007f03881b00d00500278104061c5c1fc07103780bebf0440120087028013406002f0105e010007903b01a00ca03801aca00d003801b80c005e02901274038a83940d4066cc064031758955023c0ba05b01780a803e010007c01db307f02e816c07ed625540b0835c0f405e02e015007c03b010007e000ff07e83d81dc0eb06f6b12aa05380dc05e02a014009e0490076b10b00520100068030817c0b00540280124040008e8471707281c40de02f8003fc1f40ee06e82fa800c004001c407c03b0168082aa05fc19c06e02f014009e0300100047901be0cf065830413c04100f5300d806102d814009a04a02274238185f82e00e404001fc0f207103701780a004d02480f8061c80b104f007b6614006002c413c03e010007bb81bc0cf04f014403c011,0x16d1168816151598151814db148f145014141394133d12e6129c125211ef11b0110b10a7105d0fec0fb00f710f0e0ec50e950e590de60d900d3a0cbd0c5b0c120b9f0b6f0b180adb0a9e0a1e09ee09b10972092608b508760803079f073b06fc06da064d06100576051f049f03f803ac036202fe027e021b01b700e900ba00560000)))) else (if page < 23 then (if page < 21 then (0x6082140d14f06082c010a06102f014009a0110077c8384192085c105782140c20218501880469806c02d814009a04400dff83f41e20ee06f02f816ffe0ee070837819c0b6059827c10bfe0bf05a02cc13f4006002000e203e01b80a4041fe0ee07083781ac0c806002f815e0858003fc1dc0e606f02f81680b304f823b4814c0a0030010006f02e014009a04a01f008003b60091042807c01fa506782f815e040e066220d283f819e0500188080023b20205a907f01f80e56807401b006801b2f06cc074036d600ce0277f03ec1ae0ab04dff83f41f40f106e033419408c8f01840bc04101f007c03400eddc6c50bf02000fe06e02f00f807603797010406002f015009803e011f107083701ae0c1048ec834bfc0f106881c40de048017e222aa03b01820b5058004401a00b004e222aa04401d80e806082d4160050018008002200ec440e805c02c014802f013801f4810005f02d4160040c440900086222e895501fc0f107603a01c00d106082d416006e02f815007c03601800bc0560270100047b01820b505802b415408cd620fe070017c0a9978c445d12aa03b01d00cc064030416a0b004801b80a004901f00d806002f015809c0400110065f81fc07303881b808203ed8a1600a603f81e20e003881bc0be05002680bc04001d0066222e8955025c0e806082d4160090037014007c03701800bc040011c44554074030416009904200dc05e027d8a0fe07003380bfac41c005f02a013f4a11e072833804001fcc056026c11ba50608140040010d2834419c0c10280080021a507fff83c41c80cf052824758969823c0e001f008003e00eb4c110042014009a041017808002200ed8a5a60a7838010005002780f804001f0076b12d3047809e03e010007c01db141c005f027807ec006102f01540a0020d6216004001840b8050010007f4a0c105f827f5885380f607703701780a8050027803b5886cc34a11e02f015004001f0076b107f03800e405f02a6941820bf05782425c07103700f805e02d015003b3018007d0308174068018,0x1767174516c71698165c163a15e3158d151d14e1147d1400138212dd12a1126411f111db11a9116e113c111710db107810140f940f300ee70ed10e7b0dfb0d540cee0ca40c7f0b560b000ac1098b093408730798071806d9069a0650062105e4058d0577052e04c8044803bb0355031602cc0266023601b6014300f700ba00560000) else (if page < 22 then (0x3fc1de0e106002d014208401f00e0061ac42820ae04f02400e406e028013c07c030010003a820ae04f02400dc05001f00c004001edde0ff0600210103fe0fd07c838416a0b303e01e3a11c5caa814107281b80a004f01f00c005fa407f82fc16809fcbc1a407f83841b00d005f814009a03bc461a4078828413c09c04202040b7dace820f105a0210102071030e082bc15a0a9018e5f0b003c41a20cf04001780a0020f107282e01600ad054829bc41cc0d006783281900af047021b041780ae05001c4082031ae05602a00e2031afe0fd07d03c41d80e106e034018208404001c40dc068cbe57e08003c41c00d006082c00e2051c44101077034018c0c1058029c03e00f0036222bfec507f03b81c00d006302380bf40040010407c03801800b404001dcbc140056020007c0380180080038018ff07883b819e0c105d82deaa04780bc04101d809c04001f0074780a804f01f00ec06802000f807003000e00362201a007003155022005001800a404001d008803a000c105a82c015e07e0207883841820b00488238111dc0e406082dc1600af0470213fc1e20ee070835819e0b504f0260122060b50554088027013005001800b40400110074400a0030016808002200e005e5e09703041780b805a82a80dc03e01d80bc01d1f070837c1ac0ce05a81b80ae04e02080f805e00eb001c40c205e02b8124082020d3a0df03881bc0c197cafc11007883841a2050018008001de20e506e03341940c9be02000fa07a0360194076035a20190098045b002000c20550280083fc19e0c904001f00ba020b002000c205c02b81400410007e83e81d80e106b02f330138090046822b2f02e80750007f83f41dc0ec05f02f0177698aa80c004001b80a003e01b80cc06002f0100046aa05040dc05001f00c005e020008d0018008001e00dc0660300106b104001c80dc06102a014009e03e010007c01d17005001a9600a00346c01400686802800d5006801c00c002800dc80d406603201680ac054fe07703501900b4054005001a9c0ce03901b80bc054027813409200eb0038010a068b003fc10a068ff070835810a068,0x183e17c1171a169c165d15fa156d153014b0143d13d7139b132812d21262120c11d0111c109c100f0ff70f910f200ea00e4a0dd70d3f0d0d0c9a0c430bed0b8a0b000a730a0f097508d0086c082d07ad0764070006d00686063005d905820546052104bd041603a3033f02a50282025f023c021901d1017c011a009c006c003c0000) else (0x35896a02c00b503881840bc0540280124082020df06b02f81780bb0596232aa04781fe0ee06f03040bc05401f008003e00ecbe160070034412208002f01400414808801a00a004902200c0040011003c001e20ee07283341920b0e807283601ac0d00670334193ac4aa814e03881b80bc05402781340960470077883341680b0050024411c084aa811e02f00f804001f00700340130007f83c41a00cf05f023bc41bc0cf065031811c071cf06082f816809f04274238181a80cc064d6216004001f40f206102f01500a0020d620c105f028013e09d04c024410c08404001fc0dc06c030815009a03e01d80b74810007f83b81680a004f823ad402d4038018b500f1064830412208e0448210038018e8471706f034019e08e04201fc0e206fd625a608f830010006102f014007c030010007f5896982c008003881840a8049020808003fac42c008003e81c40c205e02a0124082020e847170b8053829814807282000e206e02e01600a004f026812406000eff07083441820be04f81c7fc1dc0e106e833017c0a004feb12aa04781fe0c105f81780a802000f803b11955036611e02a013c07c02000fc001f20f60740384182099e846b10bf05c010007f03c81dc0e206e02f01500a004d02480f8061bbc2fc0f1066830414008003f81b80c005b02080f803fd08e8271707e03d416807f03d81d00cd6a016a041010807f5896a0aa811e04f027013008003f81b80a803e010007c01d97c1c00cc06082ec14009f04c824410808003f81c40dc054028013c09204101f00df58827c13209703f81c40c20540278124082037c105b02d0166071020f883241820b40488238109ec0be05c02dc16409f04cc400e2049014808002200ef807a83c41c80b4038e5f0b003f81e20e4067827c10808002a0083e41ec0f107083241820b58003f41f20f6074030416be20e505e02d41600ad0466b10bf03c41c20de068033c1820b404202000fe06e02f015007d88c36617e0a0030010007f037017807c0300106230bf04001e20ec07083341920c1050821010007f03701780a803ed6217e04001fc0dc05e02a00f8076037f1072034019e09f04265f0b003f81a20cf04001500a00208003fc1ee0ee07082dc1680b304f8213641a407703841a00cf048821009db30d204001c20c1057024010808003701b00d0031017570154062011cc062829711069415c05e028008003e011c461b30a0047818008002a00f806002000f803ba097e828011e07f83b81c20de06803001680b304001c407c03d01c80dc06602000f803b1186cc23e0c004001b807c03901800bc04000eff077830016809e04802100a003e01c80c004155023c06e02f014009e03e01800bc04001f00774235896980dc064028013c07c02000f803b2f03fc1de0c005a02400a003e01c80c004000e,0x1ffa1f601f171e701dfd1d7f1d281cc51c2b1bc81b551afe1aa81a5f1a2019a0189e183a180817881708166e15e11554146c141613b3132612b3125c118110cd104d100e0f4d0e3e0da40d5b0d050caf0c580c0f0b820b2c0ad50a7f09b10917083c07bc0773070006820611055f0530050e04a8040e02f2025801c10127009a0000))) else (if page < 25 then (if page < 24 then (0x6f02f816e0b404f8244109dc0d006782f816c09f0427703781a00cf0668238109a00b405802b41400910470043401920b4058028012208e0087f83c41c80e105f02de000ff07703901bc0be05bff83c41c80e105f02ec0fd3e09104782133c12208f04267827c11e084de05f028013e0960488213c41da0e6066e782bc11e084d006082bc14009104657827c11e084e806803241880b005002441100840247883a81d20c9f1076839815be20ef072033ffc1e20ef0727883bc1c80afd005802bc14009104657824411e0848a0430213a81cc0e4e405a02a014a0248003e41ec0e806c030416fd08e2e0e503881bc09f0007f83e81dc0d705f5a62aa04400e2050016808002200eb5009e0480184043820b004281c4093fc0d703f016af808003e81e80e206102680f2c010007f03f41f20f607883941ae08003081780a1d08e2e14e07281ec0ee06e02f014009e00ed620e503f81c40c205e028013c08203e017803ba084001e20b0050027c12208003f81c40dc05e0280102000ee05f02c015e0a0047010290068030815c0a0049023011311838018009e010f883401960c7060828012208e0427082140d2029c105b82a410bb00a003c01800bc05a0200088038017820be05d82dc13e09104240017c0b405802b414008402040017c0b405802a41400840204001f20be05a02c014008402074107f01fa800c004000d406603001062202ac001fe0f707702f816c0b4059828013fb308003fc1dc0c105f027c11c0858003fc1dc0c105f027c12208eae0177f83c419e0c105f0244109d08d6217e080830410007f03881840bc05401f00835884001d00e006b032017009803f81dc0a9fa0f106082f81700b505802831185f81e20c105f02d41600a004001fc0e206e02f015009e0379401e40e204101800a404c008b5055408802d40a0049018008002200e,0x153314dd1487143113ce136b132212cb12751246121711e811921163113410eb10bc103f10100fe10fb20f830f540f0b0edc0eba0e980e5c0e050db90d6f0cfc0cbd0c810c520bee0b490abc0a22096e090a08a6086707f707c80799071d06c7066305ff059b0576051f05070489041803b4039f034902a2021501b200e400800000) else (0x35885801c00d604001780ac050c440ac0164041e20c103f01834808103080e806ddc0c105d82dc1600af0470212aa05840dc05e028013c060020008803ad315502c205e02800c004001f008e802c014009f0488233110217c419e0c105a02bc12208c04262205a8270120041010c001ec0f107703a01a00cd06302c014d820bb05b82d013e08e0427702f81600af055027c109a701e20d106780b401b978366035cbc1b305ae5e0d204001fe0ee04f824410997834810007f83b813e09104702134e03300990007883b819e0cd06482c011c084038c001fe0f1072033c15f0007f83b81c80de05a02cc15ffe0fd07883901bc0beee072032c17c0b00578238109dc0e406f034019e08e0424001fe0ee072037817c0b4059ff83c41c80e105f02d0167ee0f107203781b00d0067832416c08804257f0d980d7c41c80de067833411c084ee06f034019e0cd0578213c41dc0de067832411c084f1077037819e0cd0648213c41a00cd06202c015a0a0048823c1099c090017803e4009e02f007e2204800432f06cc1740b6d284001c80c105f02c0140084ec06e034019a0b00500244118084d006683241600a004882381095c09000f803f380fe05f00ff2033c1960c7043c001fe0e406f034019e08eee070833c13e0910425d22d4dd02d3d7f04e0260038018d380cc02669c06401232f02d806d748b4e09e00f5d004f007aaa8240021ac019c04ecc06401300910007f83901bc0d006782fbb81c80de068033c1600af0470213c41c20cf05a02441080710277f83c41c80e105d82bc0fda00c805802ac1500910470218109dc0de0678324122084,0x12a2123c121711da119d113a10ba10470ffe0fe60f830f370eb90e630e0d0dc10d9c0d770d110c9e0c790bfb0bb10b4d0b040aa10a4b09e70991090708e2088c083607e0078a070d06de06af068a065805f40584052104f204c30487043003e703cf03b703780353032e030902d702b2028d0268023901e20172010f00b900490000)) else (if page < 26 then (0x6f02f81760b4050027c11c084c105f02e416e0b405902c014009f0488210083820bf04f80e806d8883660c1010d540a701b80bc05002780ac04e00ed6212f04001fc0dc05e02a014009e00ee8210007c83c41680b305802b414008403e0102000e106803341920c105a02c014009104201231100d00437e08083c41c00c103701800bd8881e0034010e2208000d0043a407883001680b0057828013e09104200431103841ba0d006702c014009d04881fc0e206e02700dc06002f00fd5409701c40dc03b01780a401dd08e2e6b008003041680b303881bc05f8881e20e505c02d4160037017809f5c17c0b805b82d01640a004f82381090007f037019c0bc050027812809203780030417c0b3058028013e0910424001820be05a02cc1600a004f8238108040cbc0b604001fc0fa079037017807002600b40016a0b0050010311010406802100fe5e2aa06cc25c071037010406002f016803b1104400a003401800b40400110076220d983000e205101800bc05a02000755409701c40dc03701800bc05a00ec0038814407602f016808001d978c441b308883000e203001780a404000ecbc0c001ae220670304162071030817809e020f905c82d711050014209f04001c408201c00c62204001840bc05002080ec06e030010007c02200e8003d01e20ce05c01840b204e00ce701840be05400fd5408803380dc05e028013c06002f010004401de20e505e02e816a0b005702b78019c0c105a82b814207102080d803fc53766c4cbc55409702f81780b805b82d410806e01800bc05200ed6212f04001840a8050010007c01ddc0c105b82c015e0ad047021358955010006e03081500a004f010007fa11c5c1820b70580244108071037813f8019c0c005082440e204101b69d31106cc1c00ce05a02841220840388106800c005a8284122080038810406c030d6216006002000c205e02a014006002000f8066d315501c00ce06002b810007102a014006002000fff5502c207103701780a004f0208080023a74c440ce06002400e206e03081780a004f01980c004197cafc1a407e03841a208003c81b80a0030010003b3813c090007e9016809e0480184043ee0f107483581920b6ff06b02f81780bb059026a000d606082f816e0b405802a814e09f047022c109fc0ce06082d014208404001c40dc058018008003da407e03e01ea0b4,0x1aef1a8c19f519b919871914189417fa1762173d16d916a7167515ea150f14a9142913b6133912bc124b11c0113310f610b7102a0fb70f370ec40e610dd40daf0d3c0d1a0ca70c000b8f0b530ab90a5609d909ce09c309b809040891082e07ae072e06cb063e05c00526047f047903f90345029e026f022501dc018600e1003d0000) else (0xd6265e31106c83480f107703381820bf05d02d815e0aa04f02400fe07102f015009c04101f00c003e011ee07202f81600af0568238109b203f81d80bc03c01c00a404c02000f805800f410340178070030014809804001f00b001ffc1e20c105b82bc13e09a04255409701c40dc041017806c02e00e8003f81e40e206e03081780ae050010700338190071028e901fc0e006f83381900c105d82e416c0b505802a013e08402b010406002f0047883901820b705802bc11c08497033817406e01800bc05a0268003041660b0050027c122084020f0827c123a5048eb12aa05fc10006e03081780a004f024803b4e95501c00ce05702000fe0710370178076033018003aaa02b810007f03701780b603c01d80c003fa70c4412c04e824411a07101e00ec06188819c0c101d00d804388819a09104681b80d803c01800bc05a00ed620f1070835c19a0c1050024410007f03e81b80d806002a010407801f,0xae4099409310899080e07ab073806bb067f057f051c04b804470425040f038202ce024101c1017500e80000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1685 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3777 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank) i else 0x200000000000000000000400000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004001000000000000000000000000000000000000000000002400000004002844084004001000080020000401040024001000080020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3778 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3778 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3778 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3778 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3778 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3778 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3778 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3778 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3778 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3778 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3778 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3778 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3778 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3778 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3778 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3778 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3778 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3778 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3778 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3778 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3778 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3778 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3778 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<3778 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<3778 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<3778 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 21, refAt (1664+i.val)<3778 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1685) : refAt i<3778 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_20 : i<1280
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
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := seedPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<3778, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1685) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3778, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1685
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33302d2c0cdc0b4b071502d2c119c0b4b061702d2c17c40b4b012302d2c0c9408e10589864a8162617a2058985c78162607560589833c816260d360589834b816260cc6058983368162614ae0589823d8162607be05898471816260ffa058982b1816260af60589833d816260ad60589818f816260c8a05898104816260a1a058983168162600b2066a82bdc0f640af701a902bdc25240af7048102bdc0c840e310563864a8158e11b60563868f82292092b0c95024ac0f3c092b03ef024ac1b64092b0243024ac0e84092b03e1024ac09f4092b0679024ac1a6c092b0697024ac1a4c092b068b024ac3084092b0433024ac295c092b061f024ac198c092b066d024ac11ec092b0cf1024ac30b4092b0533024ac14bc092b03c3024ac334c092b03ab024ac2f44092b0cef024ac2e3c092b0b3d024ac075c092b0b43024ac23bc092b0963055c40d36192a034d81e380d36016e034d825980d360902034d846d80d3607d20830816ac048405ab03d7016ac22b405ab0451016ac120405ab03a1016ac0c8405ab0831016ac1c3c05ab037f04a7409be05fe026f861e809be06ae026f85ec809be05d607628135c0e7c04d7083d0135c0c8404d7056302d24099e192a0267830f8099e0922026783048099e0d26026783458099e18420267856c8099e0cda026785cb8099e18de0267817f8099e0eae026785b48099e06a2026785f58099e1736026784ba8099e1686026780eb82cf204b708d3012dc17cc11bd01b984e3806e6062e01b981898303201eb05eb007ac0b0c01eb02db007ac1e8401eb0717007ac159c01eb0959007ac253c01eb0781007ac119401eb0321048040036001a00f5855e803d6031607fe8077c325401df08f90077c029c01df062b0077c1a0401df05c70077c187c01df04910077c16ac01df00cb0077c19bc01df02730077c019401df00e70077c03bc01eb01e3007ac2c7c01eb017f007ac05cc01eb016d007ac2d9401eb005504064019600920065845080196158a067c802ec101400bb0663002ec19b400bb0495002ec19ac00bb0037002ec0e9c00bb0611002ec16ac00bb066f002ec07d400bb0065002ec09cc00bb03c9002ec11ec00bb0c0f002ec23e400bb008d002ec0ef400bb0679002ec1a6c00bb0697002ec1a4c00bb068b002ec308400bb061f002ec0e9400bb0511002ec143400bb005d007ac31f401eb0733007ac032c01eb0589007ac0d3401eb00f500dcc1c9c0373004900dcc2284037302dd00dcc19f40373031b01b840196192a0065823d80196181e0065847c8019607de00658331801960cda006585c78019611ba006584548019619c6006580ee82c7a00bb0c95002ec184400bb05ab002ec19bc00bb0279002ec0e9400bb047b002ec303c00bb08f9002ec029c00bb01f5002ec023400bb03bd002ec187c00bb0491002ec11fc00bb06ab002ec019400bb0727002ec0f9c00bb0bd5002ec2c7c00bb03e3002ec075c00bb01d9002ec078400bb0827002ec017403730b6500dcc0704037307e900dcc1fb40373009b00dcc037c0fa90065864a801960c22006582d5801960cde0065813c80196074a0065805380196011a006581de801960cf20065834d801960d2e006581988019604de0065816d8019605ba0065816a801960372006581b2801960636006581108019608fa0065837a801960092006581fb8019601ea006583d980196019a006580648019600ca025b85658096e004e07d480dcc1ce40373026b01b8401de077a007781d6801de03ea0077823d801de181e0077847c801de0cf20077834d801de15420077834b801de0cc600778336801de080a007781f2801de06d20077839c801de0eee0077828f801de074a007785e7801de0cd2007780fe801de006e007780dc801de00ee025b863e8096e04b6026785fc8099e04ce057b85e6815ee0af60770803bc029c00ef008d003bc1a6c00ef0697003bc1a4c00ef068b003bc308400ef00cb003bc03d400ef0cd1003bc17bc00ef0053003bc341c00ef007703d9403d6192a00f58053803d601ce00f58075803d601da00f5807a8206e0faa081b84138206e0136082080dcc32540373036900dcc1ddc0373040500dcc1ce40373051f00dcc2f3c0373020100dcc119c0373066300dcc19b40373066900dcc0ea40373036100dcc0f94037300a700dcc0234037303bd00dcc0eb4037301f500dcc11ec03730c0f00dcc23e40373067900dcc1a6c03730aa100dcc1a5c0373069300dcc1a2c03730c2100dcc187c0373049100dcc18240373057900dcc0cb40373073300dcc120403730bf900dcc08640373026700dcc06ac03730b3f00dcc11c40373077100dcc048c0373061700dcc206c037301b500dcc06dc037301b904d7c07b4135f090f04d7c039c135f0b1f04d7c1f3c135f04ad04d7c05fc135f09af03e24291603fe0a4583bb8291606d2071a8198c3254066302b90198c19e40663069b0198c0afc06630c330198c297c066302c70198c121406630a490198c1a04066301f50198c0b5c066302dd0198c11ec066302c50198c10cc06630c0f0198c23e4066309d10198c114406630aa10198c09cc066306970198c1a4c0663068b0198c30840663061f0198c1244066304930198c11fc066306ab0198c198c0663066d0198c101406630c350198c228406630c8d0198c0244066308ff0198c0104066301d70198c2c7c066303e70198c0614066301730198c05b406630d290198c1f0406630cbb0198c1f8c066306230198c09b4066303a90198c19f4066300030198c00340663000f0198c31f4066304710198c096c066303130198c0d2406630bcd0198c1bd406630a450198c0dc4066303f70198c0cc41795000381d28000e0cd2000382ed8000e04c600038001834ae179a0d2b8316834ae0662071a8694c32541a5302b90694c19e41a53069b0694c0afc1a530c330694c297c1a530a490694c1a041a5306970694c30d41a5300910694c11ec1a5302c50694c10cc1a530c0f0694c0b1c1a5304850694c23e41a51) (ReplayFast.packedGroup 3 0x61852b8018608f6006181ef8018607ae00618525801860b66006184b1801860aca00608038c09f400e306790038c1a6c00e306970038c1a4c00e3068b0038c308400e304050038c2b1400e30b5b0038c2dbc00e304670038c048c08e10061864a801860cf20061834d8018619860061813e8018607720061834b8018614ae0061830f8018609220061823f801860d5600618331801860cda00618202801860332006180c880186032a006180c28018607ae006181df801861a12006186828018619ca006182f4801860b4a00618240801860356006183e98018603da006180ee80186134e00618401801860ffa0061802f8018600c2007182ed801c600e20b6482d2c0e840b4b0b4702d2c0a640b4b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5c785e88171e171e05c781d58171e0cf205c7834d8171e0d2e05c780cc8171e031605c780c28171e07ae05c782338171e024605c782388171e0b4a05c783ba8171e043205c78681831f20b4b050d02d2c087c0b4b0bcf02d2c14940b4b0c2f02d2c1cfc0b4b03410330401860bd600618242801860cf20061834d801861986006181d0801860772) (ReplayFast.packedGroup 0 0x171e080a))))
def a0 : List (Nat × Nat) := [(1,0x6222aa03c41c80b805802bc1560a60420044014009), (6,0x9604401e207101e00c005a02a010004401c00b), (46,0x3c41d00ce05582240fe071034013808203b01b80a403e00b), (48,0xf1070837c1ae0ce05a02440e205102700f0070035017808403e00e), (50,0xdde5a8078830416008e044010404201f), (56,0xf107083381820b4050024411c0710288138038018), (59,0x10007883a419c0bc05d02e01640b005782ac14009104701fc0e204e02080dc05201f), (119,0x74235896a01e20af047022010007f02a010407603701680a805201f), (122,0x4001fe0ee070834018e0c105f8130090041), (220,0xf107083781820b40500210098048), (301,0x8003841bc0ce05002400e2051), (307,0x6b131103c41bc0d0067833418c0c1050027013008b04001c40dc06002d810404000e), (309,0x3e41e20e106f03401920c105c02a414a084), (311,0x1e20de068033c19a0c9046022c108071), (362,0x78837819c0cd0648304170078038814406c011), (408,0x3c419c0c105f82bc12004e), (422,0x8003c41c20ce06482000fe06e02f0138082039010007c03200e), (586,0x1e20df068033819a0c9060827812208404001fc0dc04e), (689,0x55409702000fe07603881b80bc041017808003e00e), (701,0x4001c20df06803381920a003f81dc0ae04e), (708,0x8003841be0d006703301920a0048823c10808003f81c40dc04e02080c004001f), (722,0x3c41b80d006683201600a0048823c112084), (739,0x78837019c0c8058028012208f038814409c03c), (1314,0x1e20b805802a414c0a0048823810e071)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20185ee80806065e0201819d8080604c20201837c808060c5a0201822d80806040200ee81b0c325406c308e101b0c04e406c301bb01b0c036406c301ef040440c9e17a20327813e80c9e06a6032785ba80c9e0e4e032783a580c9e064e036185e280d860b1a036185ee80d86179a036181b880d8604aa036181a280d8612de0361831a82f3a064f027d0193c0d4c064f0b750193c0bec12bd01cb85c78072e11ba01ca817dc09f405f70bd1017dc345c05f70727017dc322405f70585017dc2f9c06e101cb864a8072e0cc601cb83368072e14ae01cb823d8072e077e01cb86588072e117a01cb803e8243a01430c950050c0e540143027d0050c19e40143069b0050c1a5c014306630050c19b401430a570050c11ec014304050050c0f7c01430c2d0050c0eac01430bd10050c2e3c014300a100e5c25240397067b00e5c24f40397093100e5c2ac403970bd700e5c011403970c7d00e5c072c05f70483017dc036405f70d03017dc1e6c05f70775017dc19ac05f70209017dc00b405f7062d017dc1f5c05f70059017dc01f40ff901cb81a28072e14a601cb83888072e07960d028050c10140143027d0050c30b401430bd10050c2e3c014303ab0050c0e54014306790050c1a6c014306970050c198c0143066d0050c295c0143047b0050c0f7c0143056d0050c15ac014309630050c1594014309d30050c2f5c014300450050c31f40143005b0050c120c014303450050c0dc401430bdd0050c0e1c014307230050c0b0c01430b4b0050c11440143007d045e4016e192a005b86168016e17a2005b85c78016e0756005b809c8016e01b2005b86818016e0f36005b83ba8016e0cd6005b81048016e0c5a005b802c8016e0ffa005b803e8016e0396005b85288016e09de08088022c30b4008b03490022c0864008b0c3b0022c0dc4008b02fb03ba4010e008600458202801160332004580ca80116030a004581eb801160bd6004581d08011604860045824280116008a005b82388016e00b600a18091802860b1204668022c3254008b00450050c14bc014305330050c17ac014304850050c090c014303e10050c09f4014300430050c0edc014306790050c1a6c014306970050c1a4c0143068b0050c308401430a570050c187c014306630050c19b40143047b0050c062c014301950050c0614014303d70050c0284064f09630193c190c064f0b430193c3404064f01d70193c0364064f0b3d0193c31f4064f03ab0193c08640e7100a1864a8028607ae00a180c280286032a00a1820280286076e00a182f580286090a00a1824a80286008a00a181e1802860a5e00a1829980286048600a181d08028604fa00a18021802860cf200a1834d802860d2e00a18331802860cda00a1852b8028608f600a180cc80286031600a181ef80286129200a1833d80286127a00a18498802860e3200a1836f80286197e00a1819180286090600a18193802860e7a00a183b080286043200a183308028618fa00a181ba80286066600a1805080d860e26036181f481f4a064f0c950193c090c064f03a10193c09f4064f06790193c1a6c064f06970193c198c064f066d0193c295c064f047b0193c1014064f01990193c062c064f01950193c0614064f03d70193c0d5c064f03610193c0d04064f03490193c1984064f0c7d0193c1cfc064f00a10193c0364064f020f0193c1f4c064f05c70193c2f3c064f03e90193c2b14064f05110193c144c18d1032381d080c8e0562032381a282a9201430c950050c0edc014306930050c1a2c01430c210050c075c014301db0050c2cf4014303ab0050c1ce4014303a90050c083c014306690050c12ac014304a90050c1ffc014307d50050c035c0143002905654016e192a005b813e8016e158a005b81d28016e07ae005b81218016e0e72005b80228016e0bd6005b82428016e0742005b80218016e0cf2005b834d8016e0d2e005b83318016e0cda005b852b8016e08f6005b82028016e0332005b80c88016e032a005b80c28016e07be005b82388016e0246005b82338016e0f4a005b81008016e0c5a005b85e78016e0cd6005b81068016e18fa005b802d80286129200a1833d802860e3200a182bd80286005a00a181ed802860fa600a1846d80286094206bc802dc325400b70533002dc090c00b703a1002dc09f400b70a57002dc11ec00b70a4b002dc16cc00b70963002dc24e400b70b2b002dc120400b700b5002dc0c8c00b70451002dc00ac00b701ab002dc016c014307b90050c0284104d0323833180c8e0cda0323814580c8e105e032385c380c8e08b60323815f80c8e01960d088022c090c008b027d0022c1014008b00450191c2cd406470b6f0191c119c06470123023840116192a004582f580116090a004581218011607420045813e8011600860045833c801160d360045834b801160cc6004583368011614ae0045823d80116080a004580cc801160316004580ca80116030a004581ef8011607ae004581d58011617a20045847180116171e004582b180116008a0323803080c8e08e2032382c480c8e024604668030c258c00c30a4b0030c090c00c303e10030c187c00c303270030c190c00c305e90030c340400c300db0030c0ec400c300d50565401160bd6004582428011614ae0045823d80116080a004581eb8011612a6004584a4801160cf60045838c801160af6004580d48011608ce004582e380116090200458091801160796004581918011608e2004582f480116042e070a8021c3254008706790021c1a6c008706970021c1a4c0087068b0021c308400870a570021c11ec008704050021c0644008701950021c0614008703df0021c0f5c008703b90021c3344008700490021c2cfc008700450021c010c00c308a10030c330c00c3047d0030c09f400c303a10030c038400c300df0030c01c400c305eb0030c0eac00c30bd10030c121400c30b8f0030c01840bdf094902f7c19ec0bdf071902f7c0f6c0bdf05c702f7c15ec0bdf032102f7c1f4c0bdf048102f7c07b41039) (ReplayFast.packedGroup 3 0x4050124c2f44049302010124c2cd404930c2d0124c18bc049302eb0124c0ddc049302b10124c0b8c049305af0124c181c049306fd0124c0f74049303ed0124c0924070f07d101c3c18b4070f01e901c3c078c070f07c901c3c0f6c070f0cb901c3c279c070f0b5d01c3c1204070f00b5056a40806080a0201813e8080617a202018616808060cf20201834d80806166a0201862f8080614be0201816d8080605ce0201819380806090a02018119808060d2e02018349808060d16020184b980806182a020186108080608fe020183558080614ae0201823d8080617aa0201868b808061a4e02018393808060e96020182288080618fa020181dd80806077a020181b0808060906020181a28080606e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x249813e809260492038785c780e1e11ba0387847180e1e19920387840180e1e0ffa0387822880e1e00d2038781dd80e1e0bb60387802c80e1e0c5a0387819d80e1e04120387814681c6a04930c950124c0e740493027d0124c012404930a570124c11ec049309130124c0d14049306790124c1a6c049306970124c1a4c0493068b0124c30840493) (ReplayFast.packedGroup 1 0x926192a02498024809260cf20249834d809260d2e02498331809260cda0249852b8092608f6))))
def a1 : List (Nat × Nat) := [(33,0x3c41c20df0670304122071028813808201f), (34,0x4001e20ee06803341920b00568280122084), (45,0x31115501a00cd06482c014009104202000fa06e03601840bc05b02080c005a01f), (48,0x6b131103c41c20d7066830416809104202000fe06e036015008201f), (80,0x3fc1e20df068033819a0c9060828012208003701b00c204e02080c004001f), (229,0x38019c0c105a82b8142071037017809c04101800b404001f), (256,0x3c41c80d006703341920c1057824410006e03601840b604e), (292,0x7e83c41a00ce066832418209104001fc0e206e03601840b604e02080c005a01f), (381,0x2000f707883b81c80d606803341920c105f02bc122084), (401,0x7e83e81e20e106b03341820b5), (403,0x4001fe0f106803341920c105f02bc122084), (432,0x10007f03e81b80d806102d810405a01f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd982b18036603ae00d981de8036607d200d983e880366157600d985958036607da00d9822d80366090200d9837b80366035600d9813f8114200b70c95002dc295c00b7061f002dc124400b70609002dc19e400b7069b002dc1a5c00b70663002dc19b400b7047b002dc101400b7027d002dc016c01b30b8f006cc080401b30c2d006cc0eac01b30bef006cc10cc01b3021f006cc31f401b30207006cc085c01b3020f006cc340c01b30669006cc0f2c01b300df006cc0364049300d30124c032c049300d70124c01a4049304830124c116c04930acb0124c280c049303450124c0e74049303b10124c238c049305e90124c2e6c049303890124c17040493055f03834081e192a0207813e8081e14ae0207830f8081e0922020783048081e0cf20207834d8081e0d2e020783318081e0cda0207823d8081e080a020783cd8081e0eea020783358081e074a02078103809260412024983168092600b2024983fe8092600fe024985c1809260b7a024984138092609020249802980926078e0249807080926014e0249805980926073e0249819b8092611c602498228809261596024985cd809260586024981da8092606fa02498174809260bd2024982b081c4a043f027d010fc30b4043f0349010fc0864043f079b010fc1dd4043f0bcf010fc081c043f0523010fc28e4043f0755010fc0acc0bd1020181218092200b7027d002dc0f3c00b70679002dc1a6c00b70697002dc1a4c00b7068b002dc101400b70bd1002dc2cd400b70c2d002dc25cc00b70233002dc090c00b702e1002dc305400b7047d002dc087c00b7005b0100c080405630c7d0158c0864164d021f823e8087e04fa021f833c8087e0d36021f834b8087e0d26021f83458087e14ae021f823d8087e080a021f84778087e12c6021f81ba8087e17a2021f859a8087e185a021f84b98087e0466021f816d8087e05ce021f81708087e182a021f81938087e0142021f84898087e043e02b1824280ac6090602b1863e80ac60562037781a480dde0432037781b880dde164e0bd481bac325406eb0a5701bac11ec06eb096301bac23bc06eb047d01bac09f406eb061f01bac124406eb060901bac19e406eb069b01bac1a5c06eb066301bac19b406eb040501bac2e3c06eb024901bac30b406eb037501bbc0eac06ef0bef01bbc120c06ef043301bbc0d1406ef094d01bbc012406ef0c2f01bbc083c06ef021901bbc19a406ef0c7d01bbc01a406ef0d0301bbc280c06ef03cb01bbc238c06ef0b9b01bbc24dc06ef039d038840926192a024985c78092608fa0249813e809260cf20249834d809260d2e02498331809260cda0249852b8092608f60249820280926077202498119809260bc602498170809260866024984898092611ba024986588092604920377848780dde18fa0377803e80dde06920377810c80dde0eaa037781de8200a06eb067901bac1a6c06eb069701bac198c06eb066d01bac295c06eb047b01bac101406eb0c2d01bac0eac06eb0bef01bac10cc06eb091301bac012406eb036101bac086406eb0c7d01bac03641a050361864a80d860f36036183ba80d860cd60361810480d86005a0361831680d860fae0361802c80d8600fa07fc810fc174c043f027d010fc0124043f0a57010fc11ec043f0913010fc19e4043f069b010fc1a5c043f0663010fc19b4043f0405010fc2f44043f0b35010fc30b4043f02db010fc0b9c043f02e1010fc0b8c043f0327010fc1214043f00a1010fc120c043f00d9010fc0ac4043f021f01b0c0d5c06c3034101b0c2f9c06c3072701b0c345c06c3025101b0c0eec06c3025501b0c114406c3062d01b0c19ac06c300a701b0c00bc06c301af069240ac60cf202b1834d80ac60d2e02b1820280ac606b202b1819b80ac6067602b1831780ac60e4e02b1824080ac60c5a02b1868b80ac6077602b1805a80ac619aa02b1801781142043f0c95010fc14bc043f03e1010fc0dc4043f0bd5010fc0bac043f0b73010fc0f6c043f06dd010fc0dd4043f06fd010fc1c4c043f03f7010fc0fa4043f07d3010fc07a4043f01db010fc1f24043f080b010fc0f74043f03a9039d40286068a00a184a6802860b5e00a183888028606ee00a184958028617aa00a185ee80dc200b70a57002dc187c00b70491002dc182400b70405002dc087c00b70b9b002dc0e5400b70327002dc295c00b7061f002dc124400b70609002dc087c00b70b9b002dc0e5400b7027d002dc012400b7047b002dc244c00b703e1002dc19e400b7069b002dc1a5c00b70663002dc19b400b70405002dc092400b700a1002dc016c05630345024140926080a024980e58178a043f0249010fc0d84090500a181f08028614ae00a1823d80286122600a18024802860b1200a1813e802860cf200a1834d802860d2e00a18331802860cda00a18202802860b6600a18158802860bc600a180508087e00b6021f82418087e18a2021f83178087e05d6021f85ef8087e0a1a021f810f81496179e0525829281d8a05630a570158c11ec056309130158c0124056305b30158c09f4056303e10158c19e40563069b0158c1a5c056306630158c19b4056304050158c072c056300a10158c016c056302b10241416ce11ba05b385c7816ce0cc605b38336816ce14ae05b3823d816ce058605b385a5816ce08a205b3803e822f2056302b102d9c0ba40b670c5102d9c157c0b67055d02d9c18bc0b6702eb037e4162604fa0589820281626166a058980e5830b2064f02c7019341256192a0495823e8125600920495852b8125608f6049584898125611d60495868d812560bb204958456812560cf20495834d812560d2e04958331812560cda04958202812560332049580c581256032a049580c2812560c22049581eb81256049204958337812561986049581f98125618be04958348812560d0e0495860f81256070e049585c78125617a20495813a8125617ee0495864f8125611e2049580758125603c6049583e9812560fa20495804f8125609de07d481c3c19341995) (ReplayFast.packedGroup 3 0x217834b8085e0cc6021783368085e080a021781de8085e041e0217822d8085e00da021780338085e0cd20217863e8085e0426021781a481d52041f0bf10107c0d04041f062f0107c0bac041f020f010bc1564042f055b037e4083e0c76020f84258083e0b5207628100c325404030a570100c187c040304910100c182404030b9b0100c19e40403069b0100c1a5c040306630100c19b4040304050100c200c040307fd0100c0ef4040303bb0100c2aec0403045b0100c2fc404030cdf0100c16c4040304510100c32a40c5900d9864a80366086600d9833c803660d3600d9834b803660d2600d9834580366184200d98331803660cda00d9852b8036608f600d9847c8036611c600d9859e803661006))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2458378809161966024581fb80916048a02b185fa80ac60c5a02b1822880ac6014e09a48124c3254049300f10124c0204049302e30124c0ee4049305bf0124c1a04049301990124c062c049301950124c032c049308fb0124c039c04930acb0124c02a4049300b7016a4085e14ae0217830f8085e0922021783048085e17360217833c8085e0d36) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7f82df801fe0d02007f80c8801fe14fe007f82f2801fe0786007f8170801fe05b6007f8172801fe0332007f80c2801fe077e007f8401801fe00fe024581248091618fa) (ReplayFast.packedGroup 0 0x7f864a801fe0bd6007f833c801fe0d36007f834b801fe08b6007f8121801fe083a))))))
def a2 : List (Nat × Nat) := [(45,0x3c41a00ce066832418209104001c40dc06c0340138082030), (63,0xff07883b01c20ce06683241820ba05502840a204e02080bc05400e), (80,0x4001fa0f106b034019a0c905e02d41600af), (108,0x1e20e106703241820be05e02e016a09e04e026010007f03881b809c04101800bc04000e), (256,0x9703c41c20ce06082f81780b805a82c00fc06e02700c005e00e), (259,0x3c41a00ce064830414009104602000e206e034013808203001780b403e00e), (263,0x1fe0f1070834019a0c905f02f01760b5055027813807e), (267,0x7883841a00ce066832417c0bc05a82c013c09c03f013805e02b), (271,0xf106803341920c10568280122084), (292,0x31104bc1e20de06703341920c1050814408203b01a00b4054011), (403,0x2000ff078834019a0c906082bc122084), (432,0x6222aa03401920b0050024411808403701780ae030017808003e00e), (451,0x1888aa81b306001c40a203001780b404001f), (586,0x7e83c41c00ce03f81c40b6051027010405a01f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a1003fc184c00ff0281003fc1ba400ff0121061a400360476000d850f800360d02000d80c88003614fe000d8120800360bd2000d81218003611a6000d81eb8003605ca000d816d8003605c2000d80da80036001a007f8192801fa036b0a1f00dac1a04036b05eb00dac0e4c036b077f00dac1c24036b035700dac0d3c036b035300dac2f5c036b02eb00dac062c036b070f00dac1d84036b073b00dac0c7c036b032100dac2554036b094100dac0ea4036b05cf00dac06d403930cb303a9406d604fe0c8680c5c0cac0317094f00c5c15c413a5007f8170801fe05b6007f811d801fe143e007f8340801fe0322007f853f801fe0482007f82f4801fe0486007f8469801fe046e007f81f7801fe07ae007f8006801fe0656007f84a3801fe00fe018b85f88062e041e018b81a08062e05d6018b84e98062e12ba018b83b18062e05e6018b847a8062e04260bce803fc003400ff0947003fc0b8400ff02db003fc0b9400ff023b003fc287c00ff0681003fc064400ff0a7f003fc090400ff05e9003fc090c00ff08d3003fc08dc00ff0393003fc0ee400ff03d7003fc01fc0317063d00c5c25bc031703bd00c5c15e40317057700c5c0d2c03170bf500c5c0dc40317033b00c5c235c0317018b00dac2e3c036b072500dac1d2c036b03bb00dac14540df1018b850f8062e0d02018b84698062e191a018b84848062e11b2018b80c28062e07de018b81eb8062e042e018b80908062e1822018b820b8062e0492018b803e8338a001b02e10006c0b6c001b02e50006c08ec001b0a1f0006c1a04001b01910006c29fc001b02410006c17a4001b02430006c234c001b02370006c17ac001b03930006c0fbc001b03d70006c1c3c001b031f0006c24b4001b09570006c24cc001b0bdd0006c2724001b0bd70006c2f34001b07af0006c0dc4001b05850006c0d24001b000d00c5c0ef40317072500c5c2e3c0317021700c5c04840317041700c5c019c0825000d816d8003605ca000d80068062e0e4a018b83dd8062e0a060732803fc251c00ff063d003fc25bc00ff058d003f40366036a00d980e480366110a00d984048036607ba070e8040c3254010306790040c1a6c010306970040c1a4c0103068b0040c3084010306630040c19b401030a570040c14bc010305330040c30a401030b3d0040c075c010307d30040c1f44010303e90040c070c01030b2b0040c23bc010301a9024040036192a000d811b800360486000d81eb800360b7e000d834080036030a000d80ca800360316000d80cc800360322000d853f800360772000d81728003605c2000d82f280036001a008186468020612120081846c802060476008181208020605c60081816d80206171e0081804080366100600d982f58036600fa00d9812480366024200d9806c8121201030c950040c08dc010302430040c0f5c010305bf0040c1a04010301850040c06540103018b0040c0664010301910040c29fc010303b90040c0b94010302e10040c17940103000d0040c3234010309090040c2364010303c30040c08ec010302410040c0b8c010302e70040c0b6c01030b8f0040c200c0103007d0040c0204048b02490122c0484048b02450158c0364056303490158c12140563007f0158c2f5c0563077f0158c0dc40563058d05ee40926192a0249851e80926083a0249820b809260d2e0249834d80926091e0249844e809261822090a8122c16fc048b06810122c0484048b06790122c116c048b04490122c1a6c048b069701244020607ae008182df802060d02008180c280206032a008180c5802060332008180c88020614fe008181dc8020605ca00818170802060486008182f280206046e00818006802060aee008181a080206196600818398801fa001b05f90006c30f4001b03550006c2f64001b0b8f0006c32cc001b000d0040c30ac0103097d0040c103c0103066d02f040036192a000d861e8003606aa000d85c78003606a2000d840180036001a008185508020608c6008182168020608ba0081834d8020611c6048e8006c3254001b0c3d0006c0d54001b0b8f0006c200c001b00810006c01ec001b02450006c123c001b069b0006c1a5c001b0ad90006c30d4001b0c7d0006c19b4001b00cb0006c0034056307ff0158c19a4056303a9013740916192a0245861e8091606aa024585c7809161006024580ee8091600fa024581a8809160c3e02458248809160c12024585cd80916048a02b1833680ac60b6a02b18453825f2048b0c950122c30f4048b03510122c187c048b04910122c1824048b0b9b0122c0d54048b0b8f0122c200c048b01dd0122c0204048b007b0122c01f4048b02450158c229c056304290158c103c056300cb0158c0034056307ff0158c19a4056303a9013740916083e0245822580916019602458006809160ffe02458334809160752026e803fc325400ff05bf003fc1a0400ff0191003fc29fc00ff05e5003fc090c00ff02e7003fc0b6c00ff02e5003fc0ee400ff0199003fc065400ff0185003fc0f5c00ff08d9003fc242400ff0c8d003fc01fc048b01210122c28f4048b06710122c108c048b0c110122c105c048b06970122c1654048b069b0122c123c048b089d0122c242c048b007d0122c075c048b08030122c2c84048b0b8f0122c2974048b03530122c17ac048b0b750122c1d2c048b03710122c1c94048b0bf30122c0cbc048b033b0122c0eec048b0515037c401fe192a007f8121801fe191a007f82df801fe0d02007f8484801fe11b2007f811d801fe0482007f8170801fe05ce007f81dc801fe032a007f80c2801fe0cc6007f852b801fe0cf2007f822d801fe0cda007f834d801fe0d2e007f8349801fe0d16007f8610801fe00fe024582428091611f20245859e8091603ae024583e88091607da024580de8091611aa0482803fc0b9c00ff02db003fc0b9400ff03d7003fc17ac00ff007f0122c2e3c048b03530122c2dd4048b074b0122c0dc4048b07250122c2fcc048b032f0122c0cec048b03bb0122c14540df1) (ReplayFast.packedGroup 3 0x21783048085e0a6a0217857c8085e0c26021781e18085e07ea0217832b8085e1032021784098085e019e021780668085e111e021785658085e016e0217857b822320393053500e4c14bc0393053300e4c0ee40393091f00e4c0d4403930c3f00e4c300403930beb0380401fe192a007f81dc801fe123e007f80cc801fe0c26007f856c801fe0cda007f862f801fe0d36007f8247801fe172e007f81fa801fe07e6007f8140801fe0b42007f832b801fe0242007f851e801fe046a007f84ba801fe0c1a007f844e801fe133e007f8075801fe109e007f82d58326a001b0a1f0006c1a04001b01910006c090c001b02410006c08ec001b0a7f0006c17a4001b000d003fc297c00ff03f3003fc0fd400ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x91f011bc27ac046f0347011bc0c94046f06f5011bc1a74046f0277011bc23f40c590217864a8085e143e021783378085e18be0217834d8085e091e0217830f8085e0922) (ReplayFast.packedGroup 0 0x23b864a808ee02fa0a9a811bc1f04046f03a9011bc1a4c046f068b011bc3084046f))))
def a3 : List (Nat × Nat) := [(6,0x7f83c41c20ce0648304142051), (63,0x1b3070830016a0a104001c40a204f), (64,0x78838419c0c906082d413c08003f81b80a804e01d808003e00e), (108,0x3b5847c2000e106f034019208003e81e80ec06c0340104078037), (197,0x7b83941c20dd06803341920a1), (218,0x1fe0fa07883841a00cd06482f81780b50580284138090), (228,0x3fc1bc0cf064830016a0a1), (267,0xa003fc1c20c005a80ec060020), (283,0x197cc4411008003f41e80e105e02b4148050018008002200e), (285,0x5540a081c40a004f01800bc040011), (292,0x11e06702e8120054010007c02000e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27f8624809fe18a6027f85c7809fe0da6027f8042809fe04fe02b1841880ac60f4e02b184ee80ac60f2e02b184ef80ac60b8602b184a180ac605e602b182c680ac60b1602b185e780ac60f1a02b181d480ac6042602b1814f80ac6102602b1807580ac601d202b183e080ac6083e02b181248103a053f0907014fc224c0899027f8144809fe071a027f81c0809fe0ae2027f8333809fe179a027f85f3809fe0eba027f814f809fe0606078a8122c17ac048b053f0122c0ee4048b091f0122c0e4c048b070f0122c14ec048b05370122c14ac048b01c90122c175c048b02310122c0874048b0a1f0122c19bc048b03f50122c1a04048b08df0122c234c048b079f0122c253c048b018b0122c3124048b0c530122c2e3c048b06d30122c091404ff0289013fc0e3404ff0381013fc15c404ff0667013fc2f3404ff0be7013fc1d7404ff029f013fc0c0c0f15024582f580916123e0245850f809160d0202458469809160f3e0245846f80916191a024583378091607ea024581c9809160f4e024584ee809160f2e024584ef809160cce024584a18091605e6024582c6809160b16024581e280916179e024584df809160f1a0245866380916042602458209809160242044880c5c253c031705eb00c5c0ee40317091f00c5c0e4c0317057700c5c062c13bd0231864a808c6043a023180e4808c60cae0231850f808c60d02023181dc808c6123e023181af808c606ba023181ab808c606b2023181a9808c617ae023185c7808c6010a02318118809160bae0245857f80916160e0245846f8091611a60245817580916046a024582f4809160a7e0245829d81d02046b054d011ac153c0e7502318298808c60a5a0231827f808c60a0202318282808c60a0e02318380808c60e8a0736810ec3254043b01c9010ec287c043b066f010ec0fcc043b04fd010ec1aac043b03f5010ec1a04043b03b9010ec247c043b0d11010ec1774043b0231010ec1804043b0a6f010ec19c4043b0509010ec1414043b0c6f010ec19b4043b0c49010ec29dc043b0697010ec1a6c043b048f010ec187c043b0491010ec124c043b0209010ec19e4043b0121010ec2f1c043b021d011ac0d7c046b0359011ac0d4c046b0b8f011ac21d4046b0af5011ac2a0c046b018f011ac2ea4046b0819011ac0ff4046b03c702cd40876143e021d834080876123e021d83378087607ea021d8537808761892021d8637808760d2e021d834d80876091e021d830f808760922021d82498087607e6021d827e808760d56021d833c80876178e021d8688808760ce2021d809080876121a021d82bb808760aea021d853b808760a16021d8282808760a02021d827f808760cae021d82f5808760726021d853480876122e021d83d7808760efe021d8538808760e8e021d820580876123a021d84ed8087603f2021d8647808761502021d8535808760db6021d81f281d6204130c950104c31bc041306970104c1a6c0413048f0104c187c041304910104c1824041304930104c247c04130a1f0104c19bc041303f50104c29bc04130c490104c15dc04130a770104c0fcc041304fd0104c1aac041306570104c1a04041305eb0104c0e4c041303510104c1eb4041309170104c1ebc0413077f0104c08740413040b0104c247404130b8f0104c07e40413088f0104c264c04130209011ac0f14046b09db011ac26d4046b0a81011ac033c046b0191011ac2a6c10250209864a80826171e020981d5808260a0a0209828480826123e020981ff808260dde0209844480826116e020981fe80826066a076c80e4c325403930a1f00e4c19bc039303f300e4c13f4039306ab00e4c0fd40393065700e4c1a04039305eb00e4c0ee40393091f00e4c14d403930c5f00e4c184c0393028100e4c155c0393069b00e4c2b640393048f00e4c19b40393061f00e4c12440393049300e4c08240393067900e4c0c3c0393035100e4c0724046b0677011ac08d4048b02170122c091404ff0c23013fc2ff404ff0b1d013fc30d404ff02d1013fc04ac04ff0b8f013fc264c1535024582f580916143e024583378091618be0245834d8091604120245833c809160392024581dc80916123e024581a880916061e024581fa8091607e602458140809160b420245829a809160a5e02458299809160726024581f0809160e02024585608091617da024585b5809160f52024585fd80916184a024583c8809160df60245817b809160ace0245830a809160aee024584ad8091604ea02458387809160f4e024584ef809160e92024581c58091612060245819a80dc2046b03b9011ac247c046b0351011ac0c3c046b0535011ac14bc046b0a1f011ac1a04046b05eb011ac0f84046b03c1011ac0214046b0089011ac0244046b0b8f011ac31f4046b0a3d011ac2f94046b0c09011ac3104046b02350122c1e44048b05770122c0d0c048b0969056040826192a0209829a80826143e020983378082618be0209834d80826091e0209830f8082615f2020983098082615b20209833680826172e020981fa808260aaa020982ac8082607e602098140808260b420209832b808260d02020981dc80826123e0209803f80826048a0209811a8082612ea0209830680826113a020984cf8082601d60209808a80826042e020981e080826030e0209804680826132e02098316808260cee02098104809fe0676059a8122c287c048b06810122c19bc048b05350122c317c048b069b0122c123c048b061f0122c2be4048b007f0122c184c048b0ad90122c19b4048b03f50122c155c048b052f0122c14cc048b06570122c0ee4048b091f0122c1c04048b0c350122c2434048b00910122c085c048b023b0122c2e3c048b03530122c2f8404810217864a8085e143e021783378085e042e084e8120c1a4c0483068b0120c308404830ad90120c19b4048305350120c14bc048305330120c287c048306810120c247c048300e90120c2afc048307c10120c31f4048303a90120c08ec04830b8f0120c0b44048302710120c2c9c1a4d) (ReplayFast.packedGroup 3 0x2b1833780ac607e602b1827e80ac60d5602b1834d80ac60d3a02b1824780ac60cf202b180be80ac615fa02b1840180ac6160602b1840980ac600f602b1860f80ac6056202e5847e81a3a05c70a1f0171c19bc05c706570171c1a0405c70af90171c07e405c7061f0171c11dc05c709f70171c123c05c7069b057840ac60ce202b184e180ac6019a06a2813fc323404ff00eb013fc03a404ff07c1013fc107c04ff024902074062e192a018b81228062e0bd6018b829f8062e0772018b848f8062e0726018b83878062e0a76018b829e8062e0a6e018b82958062e043a018b80e48062e0bae018b86468062e0462018b850f8062e0cde018b81fa8062e0cae018b83408062e0f3e018b84a78062e0316))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb981f9802e609fa00b9832e802e60d2a00b98172802e60d3600b98247802e60cf200b980be802e615fa00b98409802e6130600b9805c80ac205cb06570172c021405cb06970172c2b6405cb0c350172c2b2c05cb062d0172c331405cb066d056440ac6192a02b1834580ac6184202b1832b80ac6143e02b1834080ac6171e02b1804280ac6191a) (ReplayFast.packedGroup 1 0xb9864a802e60cae00b9850f802e60d0200b98337802e607ea00b98372802e6171e00b98042802e6076200b98295802e6191a))))
def a4 : List (Nat × Nat) := [(92,0xff06703301800bf05a02c415009e04c824010006402800ec06c020), (197,0x1fe0e1068033819a0c90600284132084), (228,0xff070830016a0a1), (260,0x15501fe0e1067830016809f04c0214040011), (267,0x5001fe0e106002d4060020), (270,0xff070830014209f), (280,0x1fe0ef07083381800a1), (282,0x1d80d0066831014209d), (288,0xc4414107f83b81780b504f82380a004f018008002200e), (290,0xff070834019c0c00508264108051), (319,0x14106702e813c09002800c004000c), (335,0xfc05d02b008203d), (369,0x7f83e01c20d806803301800bf04202040a0036), (370,0x32f06cc1800a804801c40a0034017808003000e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90500a3c3094028f0c4700a3c0dec028f037900a3c252c028f079300a3c145c0da9009b864a8026e171e009b80748026e0f82009b80788026e01d6009b857d8026e1536009b83fe8026e0cda009b804d8051e0d460147825e81f9200170c950005c03c4001700eb0005c06dc001706570005c287c001706810005c0244001701c90005c19bc001703f30005c0fd4001700950005c1a540017068b0005c3084001703c50005c199c0017053f0005c08fc001703b10005c14b40017052b0005c0874001704fd0005c17ac001703b90005c247c001703930005c0f84001703eb0005c07e4001700ab0005c2bfc001709dd0005c051c001703e90005c24040017030f0005c1d5c001707930005c1d6c0017070f0005c2f3c0017094b0005c0eac00170be50005c0f64001703810005c2e3c0017000b0158c0614056301910158c26040563012b0158c1ff40563084d0158c16740563009b0158c205c056307e50158c1f5c056304eb03654002e192a000b80798002e01d2000b827e8002e0d56000b83e08002e0fc6000b800580ac60d2e02b1834d80ac6091e02b1830f80ac6092202b1824980ac6056202e3833680b8e135202e3854d80b8e0d3a02e384c980b8e05fa0bcc8158c32540563069b0158c123c0563061f0158c1244056304930158c03c4056300eb0158c13f4056306ab0158c1a8c0563097d0158c0054056304bd0158c1a74056307e50158c0bf40563009b0158c2f340563099303fe4051e0cae014780558051e01e6014780748051e0bd6014781dc8051e123e014781c98051e03920147850f8051e0cde014781fa8051e078a014783338051e13ba014781f48051e0d02014780488051e07e60147804a8051e0d2a014783458051e18420147811f8051e0762014782958051e043a014786468051e028e02b181eb80ac6062602b183e080ac60fc602b1800580ac60d2e02b1855980ac60d3a02b1800a81a8a00170c950005c2b64001709750005c2b2c0017066d0005c233c0017000b02ed4051e192a0147810e8051e047e014786468051e0cae014780558051e01e6014780748051e0bd6014781dc8051e123e014781c98051e03920147850f8051e0cde014781fa8051e078a014783338051e13ba014781f48051e0d02014780488051e07e60147804a8051e0d2a014783458051e0762014782968051e09fa014783558051e07de014781228051e016a014780a380ac60f8202b183f180ac6031602b185c780ac6180a02b1815880b8e0d2e02e3856c80b8e12ea02e3856580b8e0cda02e3846780b8e001605da8158c0244056300e90158c1f8c056300ab0158c0464056301b70158c1a6c056306770158c123c056308910158c05740563061f0158c30540563084d0158c1674056304910158c040c0563089d0158c124c05630bc703fc4051e192a014782968051e016a014781228051e043a0147811f8051e191a014781188051e03920147850f8051e0cde0147832b8051e0d02014781dc8051e010a014780c58051e02fa014780a380ac6147a02b1860880ac6083e02b1820c80ac6081e02b1834b80ac6169202b1834d80ac6022a02b1824780ac6113a099680c5c325403170a1f00c5c19bc031703f300c5c0fd40317009500c5c1a5403170c8d00c5c1a04031705eb00c5c198c03170a5700c5c19e40317043300c5c10740317046700c5c19b40317061f00c5c1a6c0317049100c5c2be40317069700c5c18240317069100c5c1a1c03170c1f00c5c21a40317004100c5c03a40317081300c5c2c2c1031014786558051e192a0147850f8051e0d02014780be8051e0cde014781f98051e07ea0147804a8051e0a5a0147805a8051e048a014782f58051e0a7e014781dc8051e123e014781c98051e0e1e0147810e8051e047e014786468051e0462014781d88051e0a56014780e48051e0316014780a380ac615f202b1830e80ac615de02b1844d80ac615b202b1856580ac60cda02b1843e82312028f0c9500a3c287c028f068100a3c05f4028f066f00a3c0fcc028f03f500a3c0254028f069500a3c1a2c028f0c2100a3c02e4028f066d00a3c2b64028f06a300a3c25f4028f003500a3c051c056307e70158c03ac05630b09040c4062e191a018b81588062e031602e3805c80b8e129e02e3833680b8e07b202e382da80b8e15b202e3847780b8e0d2e02e3824781a6a05630cab0158c325405630a1f0158c1a040563017d0158c19bc056303f30158c13f405630af90158c18740563061f0158c2594056308e50158c226c0563048f0158c253c056304cf0158c219405630c590158c30640563011505434062e192a018b850f8062e0cde018b81f98062e07ea018b804a8062e0d2a018b83458062e1842018b832b8062e0d02018b80428062e0172018b83368062e0b6a018b856c8062e0d46018b82fe8062e12fa018b800a8062e0f82018b80208062e01d20b0c805cc325401730cab005cc287c01730681005cc05f40173066f005cc0fcc017303f5005cc025401730695005cc1a2c01730657005cc0214017305eb005cc21f401730a9d005cc08ec01730c15005cc204c01730819005cc2c2c01730b05005cc182401730491044d402d6048a00b582f5802d60a7e00b581dc802d6123e00b581c9802d60e1e00b5829d802d60a7a00b580e4802d60bae00b58118802d6043a00b580c5802d60c8a00b5805a802e60ae200b982c1802e6128e00b983bf802e6051200b982e7802e6191200b98395802e60e8200b982c08197a016b0c95005ac1914016b05eb005ac247c016b0393005ac1c3c016b052b005ac287c016b066f005ac0fd4016b0657005ac1a04016b0721005ac20c4016b07a7005ac2774016b06e5005ac251c016b0667005ac2e3c016b0939005ac0bc4016b03c5005ac0a14016b0085005ac0e2c016b0999005ac2f34016b0bdd005ac0f8c016b0741005ac0dc4016b0b11005ac1db4016b02e3005ac02e4016b09b3005ac18dc016b0417005ac1184016b043f005ac19b4016b023b005ac02d41031) (ReplayFast.packedGroup 4 0x14786568051e192a014786558051e090e014783558051e0cfe014784458051e02e2014780bb8051e0cfa0147830f8051e091e0147834d8051e0d2e014786308051e19de0147862f8051e078a014784dc8051e07ea014781ef8051e0926014780bf8051e030e014780c18051e07ce014785f98051e19c2014781448051e05060147832b8051e0f02014780678051e07da014784098051e039a0147845f8051e100e014784b28051e0c2e014780d38051e125e014782448051e0b4e0147819681aa201370975004dc305401370971004dc1a540d150095864a80256123e0095800080256096200958003802560bb60095825380256001e009583f280256085e0095861e810c2001706570005c287c001706810005c0244001700e90005c0ee4001707e30005c0e94001703ad0005c026c0017021d0005c07240017066f0005c0fd4001703f30005c1c040017052d0005c14fc0017000b004a4026e0772009b848f8026e06a20230804ac0254013700eb004dc03a4013701b7004dc1a5c0137069b004dc123c0137061f004dc124401370609004dc223401370493004dc1a540137068b004dc3084013703c5004dc199c013704fd004dc1aac01370a1f004dc1a04013705eb004dc247c01370393004dc277401370917004dc1b9401370b8f004dc026c028f017d00a3c19e4028f030f00a3c051c0e1d01b7864a806de12ea01b78348806de110e01b783438307a028f0b8f00a3c287c028f068100a3c264c028f))
def a5 : List (Nat × Nat) := [(5,0x2820ff070830014209c02800dc02200e), (74,0x55408f03b81bc0cf04f0210040019008803801a009), (77,0x5a70d982d013c01e), (90,0xff070834019c0c90600284132084), (92,0x55407f83b81c20d006002d013c090040014009e037017808002200e), (163,0x1b308003fc1e20e407002dc0fa07103781800be02f), (197,0x7f83b81c20d006703201800b404f024010805002700dc060020), (219,0x31104782200b404f014006e034018008002200e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ed017ac2e6c05eb09ab017ac05cc05eb016d017ac2e3c05eb0623017ac2f9405eb0273017ac2b0c05eb0675017ac00bc05eb067b017ac23bc05eb056b017ac00ec05eb05d1017ac1a6405eb02b9062740bce192a02f382fe80bce123e02f380bf80bce030a02f380a580bce0fce02f383eb80bce02aa02f3856c80bce0d2e02f3834d80bce091e02f384b580bce0d5602f3831f80bce0b6a02f3830480bce092602f381f380bce061a02f381b780bce0cca02f3817980bd60bda02f5818380bd6173602f584d580bd602e602f580b680bd6171e02f585b280bd60c4602f5807b80bd6158602f5853a80bd60cea02f58017823ba05e70c950179c247c05e7030d0179c199405e7036f0179c0c4405e705fd0179c0f5405e7014b0179c1f5c05e701490179c2b6405e706970179c1a6c05e7048f0179c18fc05e705b50179c182405e703e70179c0bd405e70b8f0179c2f9405e702f3017bc304405ef090f017bc242c05ef0415017bc31dc0d3102f382fe80bce123e02f380c380bce030a02f3830880bce15b202f382da80bce0f8202f383f180bce002a02f3800780bce096202f3824c80bce151a02f381e180bce12e202f381798297a05eb0c95017ac247c05eb0181017ac05fc05eb0187017ac061405eb014b017ac1f9c05eb0155017ac054c05eb0149017ac2b6405eb0697017ac1a6c05eb048f017ac25ac05eb06ab017ac16d405eb0493017ac0f9c05eb0177017ac05c405eb09ab017ac2d9405eb0b7b017ac03dc05eb0c11017ac1fc405eb0a75017ac2ddc05eb04af017ac2a4c0ebd02f3864a80bce0d0602f3834080bce030e02f380c280bce0fc602f381d280bce0f8202f3800780bce002e02f3800a80bce075202f3818680bce061e02f380bf80bce030602f3817580bce0cda02f382da80bce15b202f3833280bce0d2e02f3859880bce000a02f3800380bce0d3602f3854680bce0b7202f3824780bce184202f3830f80bce0ce602f3834680bce0cfa02f3865380bce122602f384fe80bce029602f380a880bce039e02f380f480bce0fae02f3817980bd6111e02f5809e80bd601aa02f5807380bd6099a081e8179c1a0c05e7030f0179c187c05e7067d0179c244c05e706810179c0dbc05e703690179c0d9405e7036b0179c060405e70a7f0179c061c05e701830179c0f9c05e702b50179c1d5405e706f50179c0ef405e702470179c0bcc05eb0707017ac2cbc05eb0297017ac1c6c05eb03bb017ac293405eb0b8f017ac09b41a4d02f382c680bce179a02f3817880bce05ea02f384b481e5205e30c950178c0fb405e3067b0178c24dc05e304df0178c1f3c173502eb864a80bae0d0602eb834080bae030e02eb80c280bae0fc602eb83e080bae061602eb81b280bae06d602eb818680bae061e02eb80c180bae05e202eb833b80bae08d602eb860c80bae181a02eb823480bae0d2e02eb824780bae002e02eb800780bae18fa02eb830f80bae0bb602eb824880bae093202eb824980bae0c1202eb817580bce12ea02f3848980bce0fae02f380a580bce03ae02f383e680bce0f8e02f381ee80bce026e02f3809e80bce13ae02f3826a80bce12c602f3844780bce056a02f3838880bce07da02f3849b80bce0f9e0b9a8178c325405e306810178c1a0c05e301850178c061c05e307c10178c0ea405e307e30178c0c2c05e3036f0178c0d9405e3036b0178c0c3c05e301810178c29fc05e301830178c0f9c05e300050178c176c05e3066b0178c2af405e3000f0178c129c05e304730178c11d405e30c590178c1a7405e304470178c123c05e306970178c187c05e304910178c124c05e306090178c0bac05e309750178c244c05e30a510178c052c05e307cd0178c2d4c05e30ab70178c0f7405e3088f0178c31fc05e302b50178c1c4405e309610178c16340ea902eb834180bae0d0202eb80c080bae14fe02eb85b380bae058a02eb857980bae13560b8e8173c317c05cf06130173c19dc05cf06930173c2b6405cf0c350173c1a2c05cf066d0173c3084170102e384ba80b8e0c26009a8158c224405630a190158c10bc05630c3d021840a26143e028981ca80a260cde028981fa80a260d02028981b380a2606c6028981b580a2606da028985f280a26034e0289862080a26187e028983ad80a260f22028984d080a2605060289837280a2613e2028982ad81bf2050707270141c1d2c0507051b0141c14a4179d023f8656808fe0cfa023f830f808fe091e023f834d808fe090e023f8355808fe0cfe023f8249808fe0812023f8308808fe07ce023f82ba808fe0aee023f85e3808fe1326023f82c7808fe14ae023f85c7808fe091a023f85f2808fe187e023f80fc808fe06da023f81ca808fe06d6023f8337808fe0eb6023f83c8808fe07ea023f862f808fe0dca023f8393808fe0e96023f828d808fe0a520bce80fcc184403f301f9011fc08c4047f02c7011fc0b2c047f0c330337408c616d6023183bf808c60e42023181b7808c6061602318393808c60e9602318118808fe0ae2023f84ad81e52046309330118c1e540463051b036a407e6059e01f985b5807e60efe01f98390807e606de01f981c1807e60e4e01f98499807e604a601f9830a81e52028f0cab00a3c19f4028f08c300a3c1234028f061f00a3c284c028f0a5700a3c0f7c028f040900a3c1844028f03e700a3c069c028f0b8f00a3c051c03f3066f00fcc0b0c03f3039505f94069e17ca01a7862a8069e06d60c4c80a3c3254028f0cab00a3c19f4028f061f00a3c123c028f069b00a3c1a5c028f0c6100a3c317c028f069100a3c1a1c028f0c1f00a3c33bc028f03c500a3c26e4028f08c300a3c1234028f0a1300a3c295c028f03df00a3c2b64028f066d00a3c1024028f017f00a3c061c028f018500a3c060c028f03e700a3c1934028f014700d3c0e54034f036b00d3c0e44034f065700d3c3134034f048900d3c033c034f0bed00d3c2254034f042100d3c03ac034f00e900d3c0734034f086b00d3c22fc034f07e500d3c136c11c9) (ReplayFast.packedGroup 3 0x2f7815580bde182202f7848581a6205eb0c95017ac1f9c05eb07d7017ac2b6405eb0697017ac1a6c05eb048f017ac25ac05eb06ab017ac18fc05eb05b5017ac247c05eb0493017ac0f9c05eb02f5017bc0bdc06070b8f0181c26ac060709930181c0e5406070b7b0181c313406070c0b0181c2fb4060702c30181c0af406070c110181c19d4060706990181c21940607003b047740bde15b202f7834b80bde0d3602f7824780bde12d602f7835580bde0c7e02f7830480bde092602f781f380bde17ca02f7813980bde0eb602f783c880bde16b202f7814180bde058e0b9a817ac2b6405eb0697017ac1a6c05eb048f017ac25ac05eb06ab017ac18fc05eb05b5017ac182405eb0493017ac0f9c05eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10d834d80436091e010d830f80436061e010d833e8043606ca010d81b5804360622010d80c080436030e010d80c2804360306010d83eb8043603d2010d80a9804360292010d82da804360c12010d82fe8043605e6010d81ee80436026e010d809e8043613c6010d84b180436111e010d826e80436175e010d817880436021a02f7838880bde0f82) (ReplayFast.packedGroup 1 0x10d80a580436123e010d817a804360616010d864a80436123e010d80a58043605ea010d8186804360cca010d856c804360d2e))))
def a6 : List (Nat × Nat) := [(134,0x1c0cafe16106783040e206f02f008003e00e), (163,0x1e20e407002dc0fa07103781800be01f), (211,0xff07883b81c80de06782bc108071), (252,0x32f04001fe0f107703981bc0cf06402bc11c071), (280,0x8003fc1e20ee073037819e0c805f02bc11c071), (287,0x3c41ca0e006f01c40de060), (321,0x77032c18e0be05802bc11c084), (324,0x8083fc1e20ee06f033c15e084), (344,0x5a608803c41dc0de0678278108071028010406002f010007802200e), (369,0x2d386cc13c01e), (371,0x1b3088032016a09002800c004000e), (373,0xaa81a408803781a20cf06082d011c06f020808002200e), (378,0x38195fc23c0d006783040e206f02f008003e00e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb81f68036e017a00db80e282052019f05ed0067c2754019f0c3d050040336192a00cd80c38033605e600cd8308803360cde00cd81f980336030600cd807580336173200cd840c80336102600cd80c280336029600cd855580336020e00cd8088803360c3e00cd8248803360c1200cd81f080336030200cd81f380336122600cd851b80336182600cd84ba80336130600cd8171803360d2e00cd8309803360d2a00cd80678033611de00cd82748033609c200cd82c980336097600cd831480336019a00db806b8036e14ce00db806d806c6122a01b18214806c60d3a01b18447806c614da01b18055806c6068e01b18185806c6071e01b18347806c6111a01b1819c80dc2019f06970067c0f84019f0aab0067c28dc019f04d30067c2a9c019f04c50067c18a4019f00a90067c12dc019f09150067c2654019f00cf00d8c2aa40ced0099864a8026609760099830f802660922009983048026607ce009981ec8026612c60099809c802660276009982728026613ca00998362802661736009980b9802660f9e009981f480266013201b180d881ed205e703e10179c2eb405e7004904ba40b3e0c3e02cf824880b3e0c1202cf855580b3e0f9a02cf84b180b3e07ba02cf809c80b3e0e22088e8165c123c0597061f0165c1244059706090165c0614059701830165c0f7c05970ab50165c262c059709290165c0124059709630165c1f34059708b90165c0f740597071104474073e15b201cf834b8073e0d3601cf82478073e0c3e01cf82488073e0c1201cf82498073e12d601cf83558073e0c7e01cf81f38073e01aa01cf85cd8073e135601cf80bc8073e02e601cf80b68073e171e01cf833c8073e0c4601cf85f28073e057201cf81398073e0c6a01cf83938073e0e9601cf85e78073e04c201cf812a82f3201ab02ab006ac0e2401ab02bd006ac2f1401ab0991006ac1c1401ab0723006ac2a7c01ab077f006ac15f401ab033d006ac2df401ab0bcd006ac156c01ab03790597400e6192a0039848f800e60c220039856c800e60d2e0039834d800e6091e0039830f800e6092200398304800e60d0a0039860f800e60cae00398337800e610260039840c800e6188a00398309800e60d2a00398345800e618420039801c80356122a00d5853680356015600d58054803560d1e00d58446803560b7200d5832c80356067200d5813b80356098a00d5806d80356141e00d58447803560cfa00d581cc80356068e0370801cc32540073091f001cc18440073066f001cc311400730ad9001cc184c00730695001cc1a2c00730c21001cc206400730813001cc195c00730697001cc1a6c0073048f001cc187c00730491001cc182400730685001cc307c007305b5001cc263c007300cf001cc033400730689001cc223c007305b9001cc0d1c00730c99001cc02dc007300b3001cc19f4007308b1001cc22340073068f001cc0ce40073027701b8400b6192a002d8337800b6188a002d856c800b60c26002d834a800b60d16002d8610800b61032002d8409800b60cae002d842c800b60966002d848a800b6019a05b88014c32540053091f0014c184400530ad90014c1a5c0053069b0014c16d4005307d70014c1f9c005300290016c00ec005b00350016c00e4005b00d50016c19e4005b02cb0016c19bc005b0c450016c2454005b002b0016c009c15190029864a800a60fce002983eb800a6123e00298308800a615b20029834b800a60d3600298247800a60b6a00298477800a6005e00298016800a6005201cf80e780b3e0cf202cf816580b3e0cde02cf862280b3e122a02cf801b80b3e00660a8c8165c247c059701850165c060c05970ad90165c1a5c0597069b0165c123c0597061f0165c1244059702f50165c043415d101cf864a8073e15b201cf83eb8073e0b6a01cf834b8073e0d3601cf82478073e11de01cf80178073e0cea01cf80148073e09ba01cf80168073e12c601cf83f38073e123e01cf80c38073e030a01cf80c18073e0c2201cf830f8073e092201cf83048073e092601cf84b58073e0d5601cf81f38073e02f201cf80be8073e178e01cf85cd8073e171e01cf81678073e05e201cf80a48073e02a201cf80ab8073e105201cf82578073e0bb601cf80e780b2e006602cb856680b2e12e202cb852f80b2e0cde02cb806480b2e072a02cb807380b2e12be02cb805880b2e06fa088c80e7c05f4039f0b8f00e7c2b64039f067500e7c247c039f018700e7c0614039f061100e7c1a5c039f069b00e7c123c039f061f00e7c1244039f049300e7c25ac039f06ab00e7c18fc039f0a5b00e7c2454039f07c100e7c19bc039f0c1100e7c09cc194100d5864a80356123e00d580c180356030a00d580bc8035615b200d5834b803560d3600d58247803560c3e00d5824880356092600d584b5803560d5600d585e3803560b6a00d5844e8035602fa00d585c7803560fae00d583f38035605e200d580e78035602ae00d580a880356029200d5830480356173600d580bf80356030e00d583088035607ce00d584a880356007600d5801a80356007200d582778035609da00d582738035607b200d5834c80356105200d5816580356094600d582ed80356152a00d581798035610b200d5801380356072a00d5854680356178a00d584b880356071200d5852f80356111e00d5806a8202205e70ad90179c1a5c05e7069b0179c123c05e7061f0179c124405e704930179c25ac05e706ab0179c2f1c05e701790179c182405e70b9b0179c05f405e70b8f0179c1a6405e70c050179c19f405e701870179c184405e7063f0179c19d405e707690179c245405e704b10179c19bc05e708530179c09cc05e70ca1060840bc615b202f1834b80bc60d3602f1824780bc60c3e02f1824880bc60c1202f185cd80bc60b6a02f1848f80bc605e202f3847780bce007602f3827380bce0d3202f3850780bce180a067c8178c1a5c05e3069b0178c123c05e3061f0178c247c05e3002f0178c135c05e306750178c1f1c05e302cf0178c2fd40cf9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc950061c078c018700eb0061c0614018701830061c1f1c018707cd0061c2aac018701810061c0f8401870a850061c18440187066f0061c0fcc018704fd0061c1aac018703e70061c26c4018706290061c1b1c018706970061c1a6c0187048f0061c187c018704910061c124c018706090061c027c018703d90061c2adc018704d50061c135c018709510061c19dc018700cf0061c2e6c018701730061c05b4018707cf0061c188c01870b2d0061c0b8c018709f90061c1f54018704a90061c030c138900cd81f680336017a00cd80e282052013f0c95004fc1a6c013f048f004fc187c013f0491004fc1824013f0493004fc078c013f00eb004fc0614013f0183004fc1f1c013f07cd004fc2aac013f0181004fc0f84013f0a85004fc0fcc013f04fd004fc1aac013f03e7004fc19ec013f08ef004fc04e4013f04e5004fc139c013f09e5004fc2e6c013f0173004fc05b4013f07cf004fc188c013f0b2d004fc0b8c013f09f9004fc1f54013f049d004fc027c0ed10099864a802660c3e00998248802660c12009981798026607c200998308802660cde009981f9802660302009980c380266030a009980c18026607ce009980a58026601d6009980eb80266150a009985558026610260099840c80266173200998066802660f9a009983e380266098a0099804c8036e097600db84d88036e12a200db833d8036e0d8600db834b8036e156e00db826a8036e0cee00db80678036e173600db80b68036e0f9e) (ReplayFast.packedGroup 0 0x187))))
def a7 : List (Nat × Nat) := [(20,0x2bf84780e206f02f008003e00e), (22,0x2bf86902800c004000c0040017), (28,0x57f0b005001dc0d006002000e205e02800c004001f), (76,0xd6211f078833c18009e03881bc0c2041), (79,0x197cb4e1b30b0050422c0f106781c40de06102f0158040018), (97,0x2c0141078833c18007103781840bc04101a0080038018), (102,0x5e80f606a02e816807a033), (106,0x8003fc1fa0f10770304176071), (231,0x2bf84001fa0f106082ec0e206f), (357,0x69d0b004001f40f107603901be0d7067832c1820bc04f01c40de041), (359,0x35885802000fa076035c17808003081780a0020), (376,0x2bf85801c80af04001f80bc050010007c036017), (377,0xc004f0184082021)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71700a5c1c340297060f00a5c0f740297048f00a5c187c0297049100a5c18240297089700a5c223c0297065300a5c19e402970ad900a5c19b40297060d00a5c2e5c0297089d00a5c04740297066f00a5c0fcc02970af900a5c1a040297096b00a5c1aac0297069300a5c1a2c02970c2100a5c052c067300eb019cc0464067301cd019cc2854067309ef019cc243c06730c1f019cc2964067309bb019cc1a1c06730927019cc265c06730691019cc05bc06730175019cc1324067305bb05b240cde192a0337833c80cde15b20337833680cde0c1a0337824780cde172e0337844e80cde143e0337834180cde07260337808e80cde0cde0337863780cde0c3e0337857c80cde0cae0337834080cde0d260337834580cde18420337845080cde186a033780a580cde01220337807580cde01d2033783f180cde16da07c08197c19e4065f0a1f0197c19bc065f03f50197c1a04065f0c6f0197c123c065f061f0197c2be4065f0ad90197c19b4065f091f0197c0c84065f032f019bc0e4c066f021d019bc3444066f014b019bc0474066f032d019bc30d4066f023b019bc0d4c171d032f848f80cbe143e032f833780cbe0642032f81fa80cbe14de032f82ff80cbe0cf2032f81f980cbe0d02032f863780cbe091e032f830f80cbe15f2032f824880cbe0c12032f824980cbe12d6032f835580cbe172e032f832b80cbe0cfa032f845d80cbe1452032f80ce80cbe065e0337861a80cde1922033781f380cde178e033780be80cde18960337862880cde171e033781c880cde06da0337844780cde17c20337844680cde1a4e033785b180cde18fa033780a480cde02a20337818f83332065f03f50197c31bc065f0c9d0197c2ffc065f0bef0197c33fc0ccd019d833c806760cde019d83408067615b2019d83368067618de019d832b806760c36019d832080676121a019d85c780676193a019d813a8339a02970c9500a5c247c02970a1f00a5c0fcc0297031f00a5c1a440297068700a5c052c033b0c1300cec0c84033b081900cec0fd4033b0a6f00cec17fc033b067900cec1a04033b048f00cec187c033b049100cec124c033b0c1f00cec2b64033b0c6f00cec13f4033b06ab00cec0e4c033b021d00cec3444033b0c4900cec0474033b090d00cec30d4033b0bc700cec22ac033b010f00cec0414033b011300cec0674065f032d0197c0d74065f0b010197c26f4065f070d0197c1c5c065f06770197c0f74065f060f0197c0f6c065f0b51034e40cb60726032d853780cb60f5e032d858c82e52065706790195c123c0657061f0195c2e5c0657067d0195c22ec06570a290195c1f1c065707cd0195c12ec065704c504d840c860d020321863780c860cae032181e080c86010a0321804880c86171e0321851e80c861a220321864e8339a02970c9500a5c19e402970a1f00a5c1a040297048f00a5c0fcc0297031f00a5c1a440297068700a5c307c02970ad900a5c19b40297065700a5c0fd40297060d00a5c0c1c02970a1500a5c052c064301150190c04740643032b0190c0214064303210196c1b94171d032b864a80cae091e032b856c80cae0cda032b830680cae07e6032b818f80cae0d22032b834380cae183e032b850a80cae022a032b802080cae0296032b85cb80cae113a032b850f80cae0d02032b830f80cae0922032b824980cae09fa032b835580cae07ea032b85ab80cae0656032d81f380cb6156a032d85e380cb602fa032d862982e3a023b0679008ec287c023b0681008ec31bc023b03d7008ec0484023b011b008ec0474065b08bb0196c28f4065b05eb0196c175c10d9032b864a80cae143e032b834080cae15b2032b833680cae172e032b863780cae123e032b845580cae1222032b83f980cae132e032b83fc80cae147a032b82f580cae0bae032b85b880cae0636086c8190c2b640643066d0190c183406430b970190c227406430a1f0190c1a04064303f30190c13f4064306ab0190c0fd40643091f0190c061c064301990190c246c06430c49048840c7e192a031f826380c7e099208108183c3254060f06790183c2b64060f066d0183c1834060f048f0183c2e5c060f089d0183c287c060f06810183c187c060f04910183c1824060f06930183c1a2c060f0c210183c0fcc060f091f0183c0e44060f038f0183c0e4c060f088d0183c223c060f067d0183c22ec060f0b630183c328c060f014b0183c061c060f0a150183c27bc060f0b990183c307c060f084f0183c1a440d0d0303864a80c0e0d2e0303834d80c0e0cf20303824780c0e0cae030380f480c0e02ae030380a880c0e123e030380bc80c0e05ee0303845780c0e0fa20303859180c0e03320303804880c0e083e0a0a817bc248c05ef0c29021a409b6192a026d832b809b607ea026d8309809b60aae026d82ac809b60aaa026d8378809b604da02f783b580bde0c5a02f7804680bde139a084e806bc325401af01e9006bc054401af091f006bc1a6401af0675006bc06f401af00ab006bc06ac01af07f5006bc061c01cd00b7864a802de0cae00b7827e802de123e00b781f8802de172e00b7863e802de131e00b78044802de173200b78409802de103200b783a8802de01ae00b78483802de0d9200b781cb802de016e088c817ac325405eb0657017ac184c05eb0c7d017ac263c05eb0089042740b7614be02dd816e819ba03c70c9500f1c1a5c03c70aa100f1c263c18f901d781dc8075e0e720bc080e2c04e4038b0be500e2c06c4038b05d100e2c24fc038b02fd00e2c0bfc038b056d00e2c2f34038b0bcf00e2c09540e5101b1809c806c6061201b182b5806c60ec201b18498806c60cc201b18176806c605de01b185e6806c6179e01b1813181e2a02730be506264044607f60111821b8044617ca011182fc83022020f02d10083c24dc020f05ff03bf4015600aa080a806dc112401b70441006dc0154101500cf85f28033e019e00db82fa8036e087600db84c28036e086200db821c8036e085e00db81cb8315a019f0c3f0067c310c08c9) (ReplayFast.packedGroup 3 0x66d008ec04740297014b00e8c25d403a30a6f00e8c0c8403a3032f00e8c087403a30c4900e8c33a403a3032d00e8c2f1c03a304c700e8c132403a3035300e8c203c03a30af505c74052e143e014b83378052e07e6014b86378052e091e014b830f8052e15f2014b82f58052e0d06014b81c98052e0d02014b82488052e0c12014b819b8052e0ca6014b82eb8052e0636014b844b8052e1132014b83868052e0e2e014b84478052e111a014b81ee8052e0c1e014b81ed8052e029601d1867480746198601d1826380746099201d18265807460cee01d1849380746103e01d180ae8074603a207b080a5c3254029705eb00a5c31bc0297033700a5c175c02970a1f00a5c1a0c0297039300a5c0c6c0297))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14b861a8052e04b6014b80488052e042e014b80748052e0476014b85598052e05ce014b85c78052e0e1a014b82f98052e06a6014b816882d32023b0c95008ec287c023b066f008ec0fd4023b03f3008ec31bc023b048f008ec187c023b0af9008ec1a0c023b0393008ec19e4023b0681008ec1244023b0493008ec25ac023b06ab008ec2b64023b) (ReplayFast.packedGroup 1 0x52e0786014b86778052e0392014b850f8052e0cde014b862f8052e0cae014b82f58052e0d06014b81c98052e0d02014b856c8052e0cda014b86888052e121a))))
def a8 : List (Nat × Nat) := [(42,0x9601b00ca03c01800b405200c), (91,0x1d04c4414008083001740ac03880d8066020), (103,0x7883b81c80cf05782100f8078038813009001e), (107,0x31185841740b604001fc0fa0790388104078020), (109,0x2580ce05602a00d806502700f006000c), (131,0x4001fe0fd077035815e09f), (136,0xee072034019e0b005782780c001e), (142,0x1a74c440ff07083381800b4), (156,0x3b81c80de068033c15e084), (165,0x31103fc1c20ce06002d413e04f), (206,0xd3a6220d203c41c00ce06002d013e00f), (216,0x1dc0ec07203701a00cf066831c15e084), (226,0x1dc0ec07403901b80d0067833415e084), (235,0x2d4034016009e04702300c2021), (241,0x32f05001800ba05602000e2020), (310,0x1b30a003b01d00c005f82d41600af05682000e2020), (366,0xd906902020bf), (378,0xd985001800b505602000e2020), (379,0x69d06702780fe05f), (385,0x31186cc2c20ce060027812008003f81c404000e), (387,0x1a74c441b30a004041fe0ce060020004001f), (399,0x2800c004000d4066020), (405,0x34e98882c00e0067030010007101e80e4068020), (406,0xff07883b81c20b4059828013e084), (407,0x34e98881fe0ce06002d013e020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb01abc26ac06af035701acc16d406b30aab01acc107c06b3066d043a40d5e192a0357834d80d5e091e0357830f80d5e0cfa035781eb80d5e09220357830480d5e17360357847b80d5e12d60357835580d5e0a5e0357858d80d5e140e035780f480d5e0fa2035783e980d5e168a035781f480d5e111a0357859480d5e197e0357844780d5e1712035780dd8258a069f052f01a7c14cc069f0c6b01a7c1a5c069f069b01a7c123c069f061f01a7c19f4069f004f01a7c012c069f005101a7c30740ce100e383418038e1a1e00e385068038e11920742804ec19dc013b0697004ec027401c706830071c247c01c705a3067540276192a009d82358027608de009d80f98027608da009d860c80276091e009d8234802761242009d833b802760d2e009d8332802760cda009d8355802760802009d81eb8027606ba009d81b780276069e009d81dc8027619de009d80728027619f2009d81e18027603ce009d852f8027600a2009d851e802760622009d82ea80276062a009d85f78027608ce009d80bc802761146009d804e8038e077e00e381628038e062600e386328038e0a0600e3828f8038e0a4e00e3812c8038e04be00e383a78038e0b3200e3863e8038e08b200e3829c8038e02d600e385b0817a2013b0c95004ec079c013b0179004ec1f44013b0cf9004ec297c013b00e3004ec037c013b00e1004ec068c013b0117004ec33bc013b03c3004ec123c013b061f004ec1244013b0b8f004ec186c013b0803004ec1ff4013b04f9004ec13d4013b0b65004ec0594013b09ad004ec13cc013b04f1004ec1aec013b0d0b004ec02741a09034f864a80d3e06de034f81ae80d3e08de034f80f980d3e0cca034f833680d3e1832034f824780d3e0802034f823480d3e07ae034f819e80d3e0cf2034f818880d3e0616034f820c80d3e0696034f85c780d3e010e034f852380d3e10ea034f82f080d3e11e6034f80ea80d3e03ba034f83e080d3e10ba07e281a5c17d406970beb01a5c0b1406970c6501a5c1c9c0697034101a5c2f3c0697051901a5c146c0697071f01a5c1e540697095b04aa40d060bea0341828180d060a520341829380d060f2a0341838f80d060b0e034182b981b52067b0c95019ec0dbc067b035d019ec07cc067b066d019ec0f5c067b0179019ec239c067b03ab019ec186c067b090d019ec2e3c067b0315019ec08cc067b02c5019ec0cec067b0c65019ec1c9c067b0313019ec140c067b051f019ec149c067b074f019ec1664067b0539019ec15bc067b0597019ec09340dad031385c780c4e058a0313839380c4e04660313819d80c4e179e0313828880c4e0a32031383a780c4e0b32031382a380c4e144a031384a980c4e106a09448072c19dc01cb06970072c1a4c01cb068b0072c308401cb0c190072c123c01cb061f0072c124401cb06090072c199401cb066d0072c100401cb04690072c0f5c01cb03b90072c33bc01cb05a30072c330c01cb0c610072c1a0c01cb0a5f0072c0d7401cb036f0072c03940627030f0189c0c6c06270313019ec119c067b090d019ec2284067b0975019ec17dc067b033b019ec2e3c067b017d019ec0424067b0923019ec2e6c059302c905a740cee17c2033b816280cee0e3a033b863280cee0e4e033b83a680cee0a32033b829382f3a01cb0cab0072c19dc01cb06970072c33bc01cb0cc30072c318401cb0a5f0072c038c01cb00df0072c0394067705a3019dc1a0c0677036f019dc0d740677036b019dc0f0c067703b9019dc30640677048f019dc187c06770491019dc182406770665019dc19b406770401019dc0f5c0677067d019dc014406770049019dc28f406770975019dc0c44067705d5019dc0c5406770c5d019dc2fbc06770d13019dc119c06770b9b019dc28ac06770179019dc04240677061b019dc2e3c067702c5019dc319406770727019dc0cec067b0c17019ec20dc067b0bff019ec0934067b0cfd019ec3374067b0bcf019ec254c067b051f019ec1664067b074f019ec08940dad033b864a80cee0cca033b833680cee0c36033b85c780cee0802033b833b80cee1986033b816280cee18ca033b81de80cee17de033b839380cee02f2033b834b80cee1832033b824780cee08da033b835580cee08d2033b81e280cee0676033d80ed80cf603c2033d802980cf618fa033d841a80cf604b2033d822c80cf60cd2033d804980cf6095208208029c0ef400a70bef0029c05ac00a707ff0029c203400a704a50029c014c067b0669019ec27ec0c59033b864a80cee0c3e033b824880cee0926033b845180cee0fa2033b858f80cee035a033b849280cee1542033b831180cee0c6a033b813080cee179e033b812a82f3206730c95019cc079c06730157019cc05e4067301f304794023e0122008f804780ce60cae03398575818b2066f008b055e404260ff2010983f9804260bf601098080804260bb60109808480cde08e60337860d80cde08ca033784cb8123a020300fd0080c0404066f0469019bc3064066f08ef0247401f600fa0337808a808ea06430a1f0190c1a0c064303930190c0d4c064302c704bf408ee192a023b80be808ee1006023b867b81ff203a30c9500e8c287c03a3068300e8c0e4c03a3068100e8c066403a3097f00e8c0b1c03a30b8f00e8c05f416090199864a80666143e019983418066607ce019981a980666160a0b8e801ac3254006b03c3001ac33bc006b07e7001ac1a4c006b068b001ac3084006b0ad9001ac19b4006b0861001ac00d416b9014b864a8052e0fc6014b85b681f02023b0c95008ec19e4023b0a1f008ec1a04023b0683008ec123c023b0ad9008ec19b4023b0b97008ec31bc023b0657008ec19bc023b03f3008ec0fd4023b011d00a5c0f0c02970c5f00a5c16840297028100a5c072402970cef00a5c052c0333097500ccc22740333060d00ccc267c033300eb00ccc04540333021700ccc061c0333019900e8c021403a3008d00e8c024403a3099700e8c2e3c03a3062d00e8c28f403a3067700e8c2f440f49) (ReplayFast.packedGroup 3 0x15852180056020a0015808780056029200158349800560d160015861080056172e001581e18005603f6001581ac80056091e0015862c80056027e001581af800560302001580bd8005602ee001580b8800561356001585cd800561346001583538005601ee001580038005615960015800a828c2000f000701b1c04cc0fb9035f864a80d7e15b2035f833680d7e186a035f82f080d7e07ae035f852180d7e00f6035f85cb80d7e12e6035f860f80d7e145e035f840180d7e147607fc809fc1f1c027f07cd009fc04cc027f013f056540d6612d60359850382dfa06af0c9501abc0d3c06af0b8f01abc021406af03d701abc1a6c06af069d01abc123c06af061f01abc124406af067d01abc124c06af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x697000bc2b64002f0c35000bc19b4002f05e1000bc290c002f007b000bc0054002f048d000bc11d4002f017b000bc28bc002f0803000bc1ff4002f0a35000bc0ef4002f03a9000bc005c06bf0a39063e40056195e00158656800561956001581b48005606ca001581b780056069e0015856c800560cda0015861a800560bc2001580428005607ae) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x30b000bc0d2c002f0b8f000bc0c44002f0369000bc0d94002f036b000bc1844002f03d7000bc2d9c002f0973000bc28fc002f0c1f000bc0214002f034f000bc0d5c002f) (ReplayFast.packedGroup 0 0x2f0c95000bc0274002f00e3000bc0dbc002f0bbf000bc0d74002f))))))
def a9 : List (Nat × Nat) := [(3,0xa401a00c20500248110032011), (10,0xc440fe07883801a20cc06082d4120071030812408202f), (11,0xfe070034419e0c806082f813e071), (26,0x188823c0b502f016c03e00e), (41,0xc4455409602f816c0b0055828013e09104201c409a03c01a80c005a00f), (62,0x55408f81c40bc05002780c005e00e), (71,0xc440af05681c4062011), (78,0x7f03801a20c8060827c0e2048), (113,0x1e00e0068832018209f), (114,0x29c0d106401c4090021), (128,0xc802d013c08e007), (132,0x5540a7033019006e02f014009e00e), (142,0xd3a62207f838419c0c0), (159,0xc4416004001840bc0500268124068020), (165,0xaa811e08801780a0030010007c02200e), (204,0x155023c0ff07781780a004f018008003e00e), (232,0xaa811e07f83841a00c105001780a004f018008003e00e), (285,0xaa814e09701c40bc05002780c005e00e), (356,0x1fe0e1068830413e071), (393,0x1dc0cc06082c013e091047022810802e), (400,0x1fe0e1068030415e0a0), (411,0x8801c40a002d010004401c00b), (412,0x358853c0fe071030814009e020), (413,0x7703781820b0057828013e084), (414,0xd6257e07883441900c104f82100fe071030815009e020), (416,0xee067832017c0ab053827c11c08b), (421,0xee06783301900c105802bc13e084), (423,0xe005a8240082021), (427,0x32f84001fc0e8070034419e0cc064030416a0ae04801c4092041), (428,0x6b12d405801fc0e005a81c40c20540280124082020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb10070c014401c30c110070c0c5401c3069d0070c0c4c01c30a870070c097c01c301e70070c03dc0d3100798655801e60cea0079800a801e60d2e0079834d801e60cf200798247801e60c3e00798248801e60c12007985cd801e602f20079833e801e603e6007984b5801e614560079804e801e601c6007981b7801e6177e007981b5801e6076e007981eb801e600f200e1834c80386057600e180708041603d2010580f380416002e01058494804160cda010580828053e11d2014f83018053e0fe6014f85438053e0772014f807d8053e0bfa014f84778053e062a014f82718053e1822014f83e58053e00a2014f80988053e19a6014f85ce82232020b0c950082c0f5c020b069b0082c123c020b061f0082c19f4020b01f30082c24a4020b02bb0082c05e4020b04910082c1824020b036f0082c2efc020b036b0082c0eac020b0c370082c0c54020b02330082c2ecc020b0d130082c2de4020b0b3b0082c013c020b004b0082c3074020b05330082c0aa4020b022d0082c33fc020b05990082c15bc16f900e1864a80386057600e1833a8038602f200e1834b803860d3600e18247803860c3e00e1833e8038603e600e18248803860c1200e180718038606de00e185df8038606d600e181eb803860fa200e181f68038601c20105830d80416186e0105833680416062a0105811980416176601058689804160b6a0105859d80416170a010582f4804160552010581168181201c301790070c07cc01c3036f0070c0dac01c303d70070c0384020b05b50082c19b4012500e1864a803860d2e00e1834d80386091e00e1830f80386092200e18304803860cea00e180f98038602f200e183e980386035600e18446803860fa200e181f680386035e00e1867a8038611de00e1847380386037600e181dc80386111e00e185c280386173a00e1815580386166e00e18042803860dee00e181de8200a012703bf0049c0f5c012705b50049c24a40127014f0049c055c012701090049c08ec012703150049c2c4c0ce100798655801e60d360079833c801e6091e0079830f801e6092200798304801e61736007980bc801e60cfa007980f9801e61456007981eb801e60b560079852f801e6010a0079803c8024e01ee009382da8024e1252009383368024e029e0093830d80d8a00f3069b003cc123c00f3061f003cc19f400f30679003cc0f5c00f301e9003cc077c00f301e1003cc079c00f30929003cc005c00f300790049c2de401270c390459401e6192a007982d5801e614be0079834d801e6091e007984b5801e60cf200798028801e6009e00798025801e601c20079806f801e618220079818a801e60d3a00798543801e6004600798010801e615220079854a801e6151a00798049801e6020a0079803c80d2e0ff6034b83db80d2e09be07668082c3254020b08210082c208c020b04ef03c34005e0c360d0c800ac3254002b009d000ac038c002b036f000ac2efc002b0369000ac0d74002b036b000ac0c44002b030b000ac0d2c002b0b8f000ac005c002b02bb000ac0b04002b00150082c1a5c020b06990082c19d4020b069b0082c1a74020b05ab0082c123c020b0a5f0082c187c020b00850082c0d5c020b04910082c19f4020b04930082c0de4020b09ab0082c041406eb005101bac013c06eb004b01bac038406eb00df01bac19c406eb041f01bac304406eb05b901bac03dc06eb0c2101bac077406eb01df01bac078406eb068b01bac0d8c06eb069501bac024c06eb010f01bac176c06eb04ab01bac12a41041010f864a8043e093e010f824e81fea020b069b0082c123c020b061f0082c19f4020b03d70082c018c020b01490082c07a4020b00f70082c16d4020b0367020f403de192a00f7830f803de092200f78304803de173600f784b5803de140e0b1e8031c0f5c00c70aab058d40056002e001581608005605760015804e8005601c6001581b780056177e001581ae800560616001581a580056171e001582fa800560622001585f58005606d2001581eb8005615b2001585cb80056186a0015804380056045e001581b68005606f20015800a8018e0d3a0063858d8018e02920366800ac32bc002b0c95000ac32b4002b0cab000ac0f5c002b036f000ac2efc002b0311000ac0c2c002b0ad9000ac30d4002b036d000ac0dd4002b066d000ac1784002b0087000ac0da4002b035d000ac1844002b0aa1000ac305c002b0c33000ac0ddc002b0a5f000ac05fc002b0181000ac05ec002b0177000ac05c4002b09ab000ac0b5c002b00150031c0bac00c70b9b0031c11e400c704930031c043c00c701050031c018c01ef09a3007bc124401ef08b5007bc1a9c01ef062d007bc03dc0703000f01c0c0014070307dd01c0c1f6c0703012f01c0c0f34070308e501c0c1e54070303d104c44003e192a000f82f08003e0bb6000f83358003e00da000f800780e06100a038183e180e060776038181e880e060e360381828981e5206f301f301bcc07ec06f3099d052f40dde1542037781b18305a06eb0c9501bac021c06eb014f01bac01ec06eb01dd01bac0d9c06eb0c1b01bac11e406eb048f01bac07cc06eb017b047940db619f2036d80288297a045f0cab0117c3254045f0ad90117c19b4045f0c350117c1784045f00870117c08bc06db02c101b6c0aec06db0bbf01b6c19f406db048d01b6c11d406db045f01b6c115406db017b01b6c16ac06db0a5f01b6c0b5c06db01f501b6c0d8c06db007b01b6c028c06db00c701b6c077406db0a4f01b6c0d9c06db0cef01b6c038406db00df01b6c024c06db01d301b6c0eec06db005f01b6c015c06db05db01b6c18b406db000f01b6c1c6c06db03a504124074e192a01d383fd8074e0f6e01d381d78074e03a6036d83c280db6076607ea81b3c19b406cf05e101b3c26a406cf07e301b3c00140cd50363864a80d8e1006036383fe80d8e00da0363802f8176a06bf0c9501afc2b6406bf066d01afc30d406bf05e101afc25cc06bf034f01afc307c06bf0a4301afc01ec145d) (ReplayFast.packedGroup 3 0xe100a7c3434029f07d300a7c1f44029f01af00a7c06b4029f010500a7c16d4029f092900a7c055c029f01a500a7c0424029f07f300a7c2edc029f031500a7c13dc029f0d2700a7c19c4029f0b6500a7c112c029f015b00a7c022c029f016700cd404160d2e0105834d80416091e0105830f80416092201058304804161736010582498041612d6010583558041601ee01058477804160d32010580df804160c6a0105813080416179e0105812a81aa201c30cab0070c325401c30b8f0070c0b1401c30c650070c2f8401c306970070c1a6c01c3048f0070c187c01c304910070c182401c30b9b0070c19f401c3096b0070c19e401c30a2b0070c0f5c01c3066d0070c16d401c308e70070c0ee401c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcab0070c325401c300e30070c0dbc01c3009d0070c2efc01c300790070c2e3c01c30be10070c0d7401c302c50070c1c9c01c30c650070c19d401c300150070c1a5c01c3069b0070c19e401c3048f0070c187c01c304910070c182401c30b9b0070c05e401c3067d0070c07cc01c304930070c25ac01c306ab0070c28ac01c3036b0070c0f5c01c3) (ReplayFast.packedGroup 0 0x1c3))))
def a10 : List (Nat × Nat) := [(7,0x5540a604b81dc0e806f033c1700b0054823810806c028013408803b01800bc022006), (10,0x7f03801a20cf064030413e071), (11,0x1ac4aa817f04001b80c205e028013c09202f), (49,0x32f85801fc0d106782000c2020), (60,0xc460fe07003441900c105b027c0e202f), (73,0x554078834419008003881b80c205e02a813c05e00e), (112,0xc460fe07003441900c105b027c0e200e), (123,0x6b10bf03f81c00800370150076037), (130,0x188c2fc0fe07703801820b005782ac14e08e04202000f606e03301580a8037), (135,0x26c03801b80c801e007), (233,0x27413606f028013e08e03f817c07803b01c00dc064026), (279,0x62207f03a01c00de066030417e0b004f824011c071030014009202f), (431,0xc440ec07403801820b505802400dc05002080dc06002f), (433,0x2aa04b80dc03b01b80c005e00e), (435,0x15f8220090042014009a04901800bc040011), (438,0x6220608184042011), (443,0x65e2aa04b81740b603700c005e00e), (444,0x1fc0ba05b02040e2061)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe180af803860bb600e1833d803860fa600e1807e80386092e00e180978038603ca07d8803cc16d400f30929003cc107c00f3066d003cc014419250023864a8008e0582002380bc8008e0c3e0023833e8008e03e6002381db8008e11ce002381dc8008e00a2002381a78008e10e6002386088008e105a002380b18008e1a1a07d28010c1a6c0043048f0010c187c0043067d0010c19e4004300e30010c0dbc004303650010c0dac004301030010c00840047072f0011c30e400f10021864a8008601c60021834d800860cf200218247800860c3e0021833e800860206002182da8008601c20021816080086078a002180bc8008603e6002181b780086177e002181b48008606d6002181db8008607ae0021818a80086046600218689800860d3a0021809d8008600460021801080596152a016580a78059602c6016583e98059603d2016585bc80596009e0165802580596151a016583c48059607860165866e805960cf6016580978059601f606bc80b1c0fa402c70b3300b1c1dec02c7022b05c44053e0466014f81608053e05160cfc809dc325402770085009dc05e4027701f3009dc187c02770491009dc18240277096b009dc1aac02770bb5009dc33d402770a87009dc1ff4027701a3009dc079c027703bb009dc1f4c02770987009dc0fa40277088d009dc0a440ee50103864a8040e010a010380bc8040e03e60103834d8040e091e010384b58040e0d560103830f8040e0922010381eb8040e0cda0103830d8040e002e010380498040e132e010383e98040e0fa20103867a8040e11ce010380d18040e0ffa010384018040e00a20103827a8040e09f2010383388040e16ca0103818a8040e02b60103834e8040e02ca09ac8070c325401c3061f0070c19f401c301f30070c038c01c3036f0070c2efc01c303650070c0dac01c303ab0070c2fbc01c3072f0070c01e401c306710070c014410fd0079864a801e6010a007980bc801e603e60079830f801e6092200798304801e612d600798355801e607ae007982da801e619ea00798473801e60ffa00798401801e600a200798027801e60096007981de801e61822007982dc801e61a1a0079811d801e61842007983e9801e60fa2007980d1801e609ea007981f6801e609f2007985b2801e602b6007984d6801e602ce007980b1801e60d1a00798447801e6056a007983aa801e6060a07108026c3254009b02c10026c0f14009b06970026c1a6c009b06790026c05e4009b048f0026c187c009b067d0026c07cc009b0a5f0026c28fc009b03f30026c0fd4009b09710026c2454009b05e70026c2e84009b0cd90026c335c009b06950026c2e7c009b076f0026c0eac009b0be10026c1a2c009b0ae10026c0a3c009b0b8f0026c3084009b0d0b0026c19b4009b0c110026c1a84009b004d043f4006e1956001b834b8006e0d36001b82478006e0c3e001b82488006e0c12001b85cd8006e0cfa001b800a8006e0cf2001b85158006e013a001b80718006e06de001b85df8006e06ba001b81b58006e0c22001b81eb8006e0cea001b803c8006e171e001b85f08006e058a001b86328006e0e4e001b80708006e029e001b83368006e0b6a001b80d28006e0e5e001b86088006e07a6001b800e8006e0036010380698040e147e010382f382ec201a70c950069c2a3c01a706970069c1a6c01a7048f0069c187c01a704910069c182401a70b9b0069c05e401a7067d0069c07cc01a70bbf0069c014401a700910069c25e401a703390069c076401a701e90069c075401a707c70069c1f3401a70ab70069c04cc01a708ef0069c138c01a7013b0069c1fdc01a70a8d0069c040c01a700a50069c1efc01a700e70069c034c0ec901d9864a807660d2e01d9834d80766091e01d9830f80766092201d9830480766173601d980bc807660cfa01d980f9807660fa601d983e8807660c4201d980d680412029b0c9500a6c053403b301d904794053e1956014f80708053e01c6014f81b78053e013a014f85df8053e00f2014f85c78053e17c2014f81ae8053e058a014f83938053e18ca014f833a8053e002a014f834b8053e0d36014f833c8053e091e014f830f8053e0922014f83048053e1736014f80bc8053e0cfa014f80f98053e1456014f81b48053e06ca014f81b58053e0c22014f81eb8053e0c82014f80a780786034a01e1839780786037e01e1833480786179e01e1825680786049e01e1828c80786082201e180af8078603c201ed819d807b6176201ed82cc807b60f5601ed8053807b612a601ed80ef807b612ba01ed82b6807b6111a01ed8312807b60dfe01ed8149807b6053201ed82f4807b60a9601ed82a3807b60c9e01ed82c08198203c30c9500f0c057c03c3069700f0c1a6c03c3048f00f0c187c03c3049100f0c182403c30b9b00f0c19f403c301f300f0c05e403c30cdb00f0c2efc03c30be100f0c0b1403c3072700f0c0eec03c30c6500f0c0ee403c305e700f0c0ce403c30a3f00f0c1fdc03c3008d00f0c029c03c300fb00f0c078403db010503e84078603d201e180ec807860f8e01e180818209a03bf0c9500efc06ac03bf05cb00efc07b40fa501bf833a806fe0d2e01bf834d806fe091e01bf830f806fe092201bf8304806fe173601bf80bc806fe0cfa01bf80f9806fe074e01bf8281806fe04be01bf8293806fe0bb601bf834c806fe0b5601bf807b806fe14be01bf80f4806fe03ce01bf82cf806fe037e01df81dc8077e0f9a01df855b8077e09c608ee80dfc1664037f0b39042240696171e01a581b780696177e01a581ae80696058a01a586328069617c201a580bc8069603e601a5830f80696092201a583048069606d601a581eb80696062a01a5811980696176601a58189806960a0601a58293806960b3201a5859c82112029f0b8f00a7c0dbc029f0bbf00a7c0d74029f02c500a7c3194029f0be100a7c0f5c029f04d100a7c24a4029f041f00a7c054c029f031500a7c08cc029f031300a7c0e9c029f09fb00a7c176c029f044300a7c057c0c4d) (ReplayFast.packedGroup 3 0x67d0065c07cc019701790065c0534019708f70065c25e4019700790065c18e4019703bb0065c15d4019704910065c1824019704930065c25ac019706ab0065c104401970c110065c104c0197015f0065c176c019700cb0070c26b401c300fd0070c125c01c300e70070c05a401c301610070c2e0c01c303c70070c223c01c306230070c223401c303730070c210401c301630070c1afc0fa50051864a80146177e005185f080146106e0051841c8014618ee00518160801460e4e0051830f801460cfa005180f98014602f20051803c801460046005185e780146074e0051812680146076e005181dc8014600a200e181a780386067600e1843980386082200e1860880386105a00e182d68038602c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb9b000ec05e4003b067d000ec07cc003b0079000ec008c003b0051000ec0ce4003b00cb000ec007401c300e1009dc07a4027707d3009dc1f4402770925009dc070c151100e1830f80386092200e1830480386173600e180f9803860f8e00e185a980386156e00e1809880386111e00e1833d80386111a00e181bf82ee201970c950065c187c0197) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbbf000ec2f84003b0837000ec2f3c003b03a7000ec0b04003b0727000ec0934003b0d17000ec0f8c003b0c77000ec3294003b0839000ec187c003b0491000ec1824003b) (ReplayFast.packedGroup 0 0xec3254003b))))))
def a11 : List (Nat × Nat) := [(13,0x62307f03801a20c806082d813e071), (14,0x6b108003f81e20ee07403801900c105b82c015e09f04801c40bc050027812408203b), (16,0xcbe0e006883381900c105b827c0fe07102f012408202f), (38,0xc461a4080038019c0c105b82c013e08403f81c40bc040), (60,0x12008003881b80c205e02a814009e041), (105,0xc460fe07703801820b005782ac14e08e03881780a8050027813009204101b8044014006), (129,0x65f2bf03c41a20c803f81c40c205e027812408202f), (166,0x35884a410007f03701840a0020), (167,0xc105c82dc1640b004f8244108041), (177,0x6b108003a01c00c805f02e016e0b204f81fc0ee054), (223,0x6232aa03f81c00be05b02bc15609f047022c0e205e02a014009e049), (236,0xc4617e07f03b81c00c105802bc1560a704702100e205e02a013c082037), (239,0x10007f03c81b80d006102f0124070037)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13b0335401a619560069864a801a6090a00698607801a61456006983e9801a601ee006981f4801a6035e0069822d801a60c4a0069833d801a60576006982b481eaa00af016b002bc07cc00af0ad9002bc19b400af03c7002bc037c00af0481002bc0a5c00af062d002bc057c00af00570034c186400d3006900aec068402bb019f00aec176c02bb0cc900aec125c104d00df80f98037e02ba01de8036c32ac00db00e30036c0c4400db06790036c1a6c00db04850036c007400db0c170036c11f400db01f30036c28ac00db001b0036c027400db05d30036c0dbc00db03690036c0d9400db035d0036c184400db006d006fc012c01bf0163006fc319401bf03c7006fc058401bf0b8f006fc120401bf08a9006fc057403bd006d864a801b60cf2006d834d801b6182e006d823e801b6090a006d80f9801b6181e006d856c801b60cda006d85cb801b60466006d815d801b6058a006d84e8801b608b6006d85c7801b615c6006d8454801b601ee006d80ee801b606ee006d80368037e074e00df81068037e0bb600df83aa8037e093e00df81de8200200db0c950036c2b6400db066d0036c2f3c00db06690036c037c00db006d04004058e01c6016381888058e0cf20163834d8058e090a0163800e8058e182e0163823e8058e03e60163818a8058e08e2016386078058e0036016385cb8058e0466016381b78058e06ba016381b58058e0096016381748058e18ca016381e58058e054e0163815a8058e171e0163822d8058e0906016384548058e01ee016380de8058e03de0bba80b0c038c02c3036f00b0c0d9402c302d700b0c0b7c02c30cbf00b0c0a6402c3004b00b0c17a402c3021503aa401a6192a006980348058602d6016184008058603420618809dc07cc02770233009dc0eec02770057009dc18b402770863009dc0a5c027703c7009dc12040277015d00ef4042e1956010b864a8042e0036010b856c8042e0cda010b80718042e0622010b84548042e1456010b804e8042e010a010b81198042e062a010b81b78042e06d2010b81b28042e06d6010b81eb8042e0c36010b80978042e022e010b83fe8042e1006010b81de8042e00da010b80348042e18fa010b806f8042e19f6010b80298042e009e010b800e8042e18ce0462806fc0eec01bf0ad9006fc19b401bf0057006fc28b401bf062d006fc1e8c01bf01ff006fc085401bf079902f44014e08aa0053860b8014e020604568027c0abc009f02e90027c15740de1004b86558012e192a004b80718012e06d6004b81ae8012e1722004b800d8012e15b2004b83368012e172e004b81b78012e013a004b85df8012e0622004b85158012e0466004b818a8012e06ca004b81eb8012e077a004b807f8012e179e004b81898012e077e004b84548012e010a004b80858012e0e9e004b809d8012e0446004b81148012e0096004f830d8013e025e004f808b8200a00970cab0025c3254009700850025c22a4009703bd0025c1a4c0097068b0025c308400970ad90025c19b400970b970025c2efc00970a2b0025c08cc00970c0f0025c12140097047d0025c11c4009704510025c19ec009701f30025c06bc009707d30025c07a4009701dd0025c076c00970ab70025c200c00970cef0025c037c0097004f0025c012c00a7005300b0c1a9402c30215063e404ee1956013b864a804ee1152013b81de804ee1456013b85f4804ee0b32013b84a9804ee14aa013b8512804ee0a8e013b84ff804ee04d2013b849d804ee0776013b8388804ee1002013b808b804ee03ba013b8097804ee181e013b8242804ee08fa013b8241804ee12c6013b80f9804ee037607d08097c186c0211010b800d8042e18de010b80718042e06de010b85f78042e0466010b807f8042e179e010b85c78042e010a010b81b28042e06d6010b83088042e074a010b80ff8042e0a1e010b80fe8042e0442010b85f48042e0b32010b84a98042e07b2010b8085804be0a66012f84a2804be054a012f868c80ba2021703bd0085c17a40217022d0085c1524021707350085c1b8c021706f50085c15dc021703f705e5403fe0a0600ff8293803fe0a3e00ff8422803fe0b3200ff829c81d3a01f70cab007dc1fe401f707f3007dc03ec01ff00fd007fc176c01ff010b047240386196a00e1803d803860226023a8065c05e40197017b0065c05cc0197016d0065c11fc01970c0f0065c2e3c019706ab0065c187c01970d170065c124401970623024940146181e005181ac811f2009b082f06334008e05d2002383b98008e0aae082c800ec32ac003b0c95000ec0b04003b01f5000ec006c003b0ad9000ec19b4003b0015000ec28ac003b009d000ec038c003b036f000ec2efc003b0369000ec0d74003b036b000ec0f5c003b0315000ec2fbc003b0233000ec344c003b0ba3000ec053c003b001d0011c22a4004700850011c008c009b0a570026c186c009b01090026c045c009b01e70026c0084009b07d30026c0fa40ee50023864a8008e05820023856c8008e0cda002385cb8008e0c3e002380b18008e0cfa002383e98008e03ba002380108008e0efa002381d78008e044e002381158008e0cd60023833d8008e025e0023807f81af200430c950010c0b04004302e90010c2b640043066d0010c0eec004308010010c1ff400430d150010c0ef4004304ab0010c31f4004306690010c0abc00430cdd0642400760466001d85f7800760582001d85c7800760626001d841b800761072001d8393800760a4e001d828f800760b9a001d8126800760e9e001d811281b5a00370cab000dc005400370a2b000dc0274003700e3000dc0dbc00370bbf000dc0da40037035d000dc0dac00370611000dc0f5c00370697000dc1a6c0037048f000dc19e40037061f000dc124400370609000dc2e6c0037001b000ec0b04003b004d000ec0084003b0b8f000ec2f84003b0837000ec20e4003b0c77000ec1c9c003b0bcf000ec1a64003b024d000ec149c003b051f000ec0074004702330011c17340047074f0011c08940dad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x69835981fe200af001b002bc027400af0bef002bc08cc00af00e3002bc0c5400af0311002bc0dbc00af0369002bc0d7400af036b002bc0f5c00af0679002bc121400af0471002bc01b400af069b002bc007400af0c7d002bc305c00af0089002bc015c00d30b8f0034c0c4c00d302c50034c03fc18c9005786558015e192a005780b58015e08fa005782428015e03e6005785cb8015e1456005785f78015e0466005784548015e00ae00698035801a60fa600698034804ee035604808035c325400d70c0f0035c187c00d704910035c07cc00d7047f0035c1aac00d70ad90035c19b400d701dd0035c07ac00d70cc90035c066c00d7015b0035c056400d70b650035c01ac02770801009dc127c0277) (ReplayFast.packedGroup 2 0xd30c950034c184400d306570034c09cc00d302c50034c28fc00d3061f0034c124400d306090034c297c00d30bb10034c0ee400d305e70034c101c00d3063f0034c29fc00d30b930034c243400d3018f0034c060400d308e705cd4001607aa000581d3800160a06000582ed80016000a0069843b801a601fa))))
def a12 : List (Nat × Nat) := [(2,0x554048022c0dc05e028013c092030013008002200e), (13,0x31183f81c00d1064030413e071), (14,0x3f81c00d1064030416e09f04881fc0e2041), (16,0xc4412e08003381820ba05c02dc1640b0053828013e08e04201b806002f), (17,0x10007b03c41820be05d02e016e0b005302800e2041), (37,0x7003441900c105f02d815609f04882380e2041), (38,0x10006082ec16e0b0050027c11c084), (39,0x100076030417c0b505802b41540a0), (40,0x5a80b003f81c00ce05a81c40a80500270124082020), (41,0xafc0fe07883801a20c805b01c40bc04f024810406c02f), (43,0x3f81c00d1064030413e09104201c409c041), (52,0x6b108003c41dc0af04f824011c071030814009e040), (101,0x1e20ce06082dc16008e04201fc0e206f), (111,0x7f03c81c40dc06102f0124070037), (112,0x2aa03380e206e02f014009e030017808002200e), (125,0x6ee2aa05380dc05e028013c09200e), (127,0xbe05b02c01560a004f824411c08b), (133,0x3f81c00d1064030413e091047021c108071027810405e00b), (151,0x5540a7033019006e02f014009e02f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ad80fd806b6023e01ad848f806b603ce01ad8089806b60c3e01ad8247806b6035a01af80d2806be173601af8310806be10e208e480d2c16fc034b068100d2c247c034b036900d2c0d94034b035d00d2c0dac034b011f00d2c0f54034b0cc100d2c2b64034b066d00d2c31bc034b0c5d00d2c0694035f0c3500d7c1714148501ad8089806b606d201ad81b7806b606ca01ad81ae806b606d601ad8308806b60d2e01ad856c806b60cda01ad8637806b607ae01ad80c3806b602f201ad80be806b6173601ad85c7806b6035a01af84ba806be18ba01af82ff806be186a01af8486806be067601af81b6806be148605e680cfc0f84033f011300cfc0da4033f036f00cfc0d94033f035d00cfc0dac033f061100cfc1a5c033f0ad900cfc19b4033f0c6f00cfc0f5c033f019f00d7c06b4035f097500d7c3174035f01a500d7c30d4035f090d00d7c0d3c035f05c50521406b6022a01ad80ab806b606ba01ad81b5806b60d2e01ad856c806b60cda01ad81eb806b6009201ad8306806b6034201ad83e6806b6031a01ad8550806b6147a01ad806a806b6062a01ad8447806b6027a0c5880d2c0f54034b069700d2c2b64034b066d00d2c31bc034b05e700d2c3174034b0b5f00d2c30d4034b090d00d2c2f84034b036d00d2c1714034b00e105c740686192a01a18024806860c1a08fe80cfc3254033f049300cfc079c033f01a300cfc305c033f069700cfc31bc033f0b9b00cfc28cc033f07d100cfc2124033f06ab00cfc0fb4033f03e900cfc06b4033f062500cfc1bfc033f02d700cfc0b7c033f029700cfc0a64033f0cbf00cfc185c033f0b4100cfc18b4033f05e900cfc2cdc033f071100cfc0234033f032900cfc152c033f0c5900cfc1de4033f05b700cfc2a84033f01c105b24066e192a019b834b8066e15b2019b83368066e123e019b80f38066e022a019b80ab8066e0922019b833e8066e0c12019b80fd8066e0f9a019b83e38066e07ba019b81ed8066e0262019b809e8066e111a019b84478066e032e019b847f8066e1542019b806a8066e0556019b85cd8066e0e22019b80bc8066e07da07d080cbc3254032f0bc900cbc0fa4032f037d00cbc2e6c032f017903e94064e056e0193815580ba2031b011300c6c0454031b05c500a5405ce192a0173808a805ce02ae0173830f805ce121e01738485805ce0cfa0173863c805ce0f9a017384fc81f1a02db0a5f00b6c0fd402db016d00b9c25b402e703d700b9c247c02e7011300b9c045402e7069b00b9c1a5c02e70c6100b9c2b6402e7097500b9c1a4402e7066d00b9c183402e7068700b9c058c02e70c1f00b9c124402e7060900b9c1ab402e7017300c6c0c74031b031700c6c0c6c031b05e500c6c3064031b0c3500c6c022c031b086900c6c0f04031b019700c6c066c031b068100c6c2f0c031b018700c6c06340327019300cfc021c033f0c7d00cfc023c1629019b85878066e0da20c3080cbc30d4032f091f00cbc065c0337068100cdc287c033709e900cdc2814161d01738655805ce192a01738248805ce0c120173856c805ce0cda01738306805ce07aa017381fa805ce123e0173808a805ce0cfa0173850b805ce15da01738340805ce144601738513805ce161e017384fa805ce0da209ec80b6c325402db0cab00b6c297c02db096d00b6c0f5c02db091f00b6c044c02db011500b6c055c02db016d00b9c123c02e70a5700b9c1a6c02e7030f00b9c0c3402e7031100b9c0c2c02e7069700b9c318402e70c1900b9c30d402e70c5900b9c2b6402e7097500b9c1a4402e7066d00b9c1a1c02e705df00b9c307c02e7014b00b9c232c02e7049100b9c19f402e7060900b9c04fc02e706ad00b9c2bb402e7068100b9c287c14c1016d864a805b614be016d84b6805b607ae016d848f805b6022a016d80ab805b60c3e016d8248805b60c12016d8356805b602da0173833c805ce0cc601738219805ce08f60173834d805ce0cda0173834b805ce18c201738348805ce0d0e0173860f805ce1382017381d5805ce0bbe01738646805ce14420173859a805ce06360173818a805ce0d020173860c805ce0cfa01738238805ce15da013e80b6c325402db061f00b6c297c02db03d700b6c247c02db011500b6c055c02db030f00b6c0c3402db031100b6c0c2c02db067d00b6c284402db016d00b9c1a5c02e70c6100b9c2b6402e70c3500b9c25d402e7069100b9c19b402e7068700b9c177c02e70c1f04e0405b602ae016d830f805b60cfa016d8508805b612da016d8248805b60c12016d8356805b614be016d81fa805b6123e016d808a805b60d3a016d84fe805b602ca016d8576805b60d02016d8504805b61856016d83688298a02cf065700b3c0ee402cf05e700b3c323402cf008b00b3c1a5c02cf069b00b3c1a7402cf048f00b3c19e402cf0c9500b3c25b402cf06ad00b3c297c02cf011500b3c055c02cf016300b3c19f402cf0a1100b3c059402cf0a0900b3c2a5c02cf0aed03404059614220165804d805960c3a09b68045c044c011701150045c2b6401170c350045c25d4011709190045c19b4011706810045c052c011700870045c022c02cb0b8f00b2c023c18f90163864a8058e19560163830f8058e091e0163834d8058e0d2e016386308058e15b2016384ba8058e0cda016384638058e118a0aca80b0c0e9402c306ed00b0c1c0c02c3076f00b0c14ec0bd1015d82c3805760ad606da809dc1434027705170036403f612da00fd8356803f60cae00fd8139803f603e600fd856382bb201c703b90071c334c1915006d8304801b60926006d852f801b607ea006d84b6801b60d56006d832b801b602f2006d85e3801b61736006d8563801b618a6006d8460801b6058e006d8428801b60aca006d82a2801b612be006d81c281b7200d7061f0035c19f400d706570035c09cc00d700690035c0eac00d70be10035c101c00d7063f0035c29fc00d70a790035c0fe400d704030035c28a400d7066d0035c063c00d701930035c060400d70a7d0035c31d41165) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1383368004e0232001380898004e186a001383e08004e199a001384338004e002601a5805282b4a033f0c1700cfc16fc033f068100cfc047c033f03d500cfc3304033f01e700cfc044c033f01ad00cfc0694033f019f00d7c2e6c035f088d00d7c06ac109101ad8340806b6123e01ad81b4806b606ca01ad81ae806b606d601ad856c806b60cda01ad8637806b6030e01ad80bc806b602fa01ad85cd806b6171e01ad862e806b60bfe01ad819d806b6186a01ad85218179a033f01ad00cfc1244033f05bf00cfc1a04033f01fb00cfc055c033f011f00cfc1f1c033f03db00cfc247c033f011300cfc067c035f01a500d7c123c035f033905cd406b6192a01ad8655806b6182e01ad82df806b60d02) (ReplayFast.packedGroup 2 0x33f0caf00cfc05f4033f0b8f00cfc0b14033f069700cfc31bc033f0be100cfc0f9c033f03d500cfc3304033f074b00cfc0f14033f016f00cfc05d4033f091f00cfc061c033f03e100cfc067c034b09a300d2c349c034b001300d2c0c6400950013864a8004e0d2e0013863e8004e03f60013808f8004e15b2))))
def a13 : List (Nat × Nat) := [(9,0x32f053c158090038818409e04101b80c004000e), (53,0x6b108003c41dc0e006602bc13e090038814009e040), (54,0x1c0c2000ee07403801920c605802bc11008403881bc09e040), (69,0x6220a7839413c09002f014004000e), (113,0xd2040016009e0480184080021), (126,0x74108003c415e08404081c40c2040), (157,0x1c0c2000ee07403801920b0057823c10e08403881bc09e040), (174,0xdf067031c14e086), (176,0x10005f02d01600a70480224108040), (177,0x37706cc23c09e02f013c04000e), (178,0x1ac436616005a02780c205e028013404001e), (179,0x1d0429e0f1072838019c0cc05a028412008403701780a0040), (182,0xd3814f068830416809e0420178080020), (185,0x1ac4aa81a40a783800bc054028008003e00e), (198,0xaa814f06081780a0041010007c02200e), (201,0x8003f41820bb05c02dc1600a0), (203,0x3a085f82000f907403601820b704001c40bc04f), (205,0x1bbccbc14f08003b81d80e807003040e205e028013c09a049020808003e00e), (207,0xcbc14f068830413e07103781840bc04f02080dc04000e), (208,0x55408f02d80c205e027810407601f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f85c78057e0c9a015f83f28057e0082015f84488057e147a015f81068057e040a015f81888057e043607368099c0974026702770099c0944026703550099c2f9402670bdb0099c1d2c026707550099c1bc4026702a10099c1484026702470099c1e2c179900ed864a803b6123e00ed813b803b612ea00ed856c803b60cda00ed85cb803b61a3600ed864b803b604a200ed85ed803b60eaa00ed8106803b6191a00ed861a803b60fca00ed8020822aa00230c950008c00ac002306570008c029c0023008d0008c057c00230d23053640026192a00098687800260cde0009861980026182e000986378002617a20009848f8002604ea0009862f8002616de0009862c80026198600098348800260d0e0009860f8002607ea0009832b8002615b200098336800260d02000983a5800260e4e000981518002604be0009812b80026053a000981dd80026179e000983348002618fa0009828880026049e00098044800260022000983bb800260e9e000983168002606d6000981b28002606320009818d800260e5a0009805380026183200098295800260aa6000980af800260d3e0009838880026001200ed8013803b6104e00ed8076804ce0d720133841d804ce0266048a80abc09d402af03ad00abc1a5c02af0c6f00abc03fc02af066f00abc317c02af06550673403fe17a200ff813a803fe077e00ff8119803fe058a00ff83a5803fe0e4e00ff80ab803fe01fe016f80d2805be062a031280abc09d402af0bd100abc0b1402af072700abc1d2c02af023300abc20dc02af024d00abc2f3c02af052700abc147c02af05cd00abc31c402af074f00abc089402af0319036b4047e0c3e011f848f8047e07ce011f81aa8047e14ae011f848680452022f03b7008bc09cc022f03a1008bc17dc022f0847008bc0d7406750115864a804561956011584388045610de08e48057c0d4c015f039504154004e192a001386558004e002600af80fd802be023e00af848f802be0c2200af834b802be0d2600af8345802be184200af856c802be0cda00af85cb802be18de00af81f0802be07aa00af80f3802be022e00af808a802be02ae00af8509802be0fae00af83f3802be02e600af83e6802be0f8e00af826b802be1a3e00af843d802be098200af8247802be07b600af825a802be171e00af8472802be16ba00af8565802be092200af8661802be0c1200af8139802be031a00af851e802be17a200af82f1802be1a2e00af859a802be16de00af860c802be18b200af8098802be027a00af8446802be11da00af81998065a00270cab0009c3254002701fb0009c047c002706970009c2b640027066d0009c31bc0027091f0009c0f84002701190009c044c002701150009c055c002703e70009c061c002701790009c05d40027017d0009c05bc00270b8f0009c004c015f0c170057c02ac015f09750057c284c015f014b0057c1f5c015f07e70057c1f34015f07c70057c28f4015f04d70057c139c015f04c10057c12d4015f02750057c2f44015f08e50057c2b2c015f04910057c330c015f04930057c0afc015f0ca50057c3284015f07270057c2b4c015f06ab0057c0934015f00af0222402ae195e00ab860b802ae0d2e00ab8637802ae123e00ab85f0802ae059a00ab8017802ae04e600ab8561802ae107200ab8419802ae134600ab85e7802ae173600ab829383482005f0c950017c305c005f02cd0017c1a5c005f0c6f0017c2f84005f091f0017c1844005f066f0017c2064005f0a590017c1644005f03c70017c2734005f01e30017c18b4005f02710017c349c005f024d05734004e19560013864a8004e02fa001385c78004e02f20013848f8004e030e001381f38004e03f6001383088004e0d2e001381f08004e0232001380178004e0922001383048004e1736001380cf8004e07be001385098004e12ea001381688004e002600ab8337802ae103200ab81fa802ae18be00ab805580686111a01a181c88245a00270cab0009c05e40027002f0009c1244002706090009c2e6c0027017d0009c2e3c002706970009c0f840027019f0009c284c002709750009c0b4400270c6f0009c2f84002703df0009c247c002701870009c0f9c0027011f0009c1844002701130009c09cc002703950009c0cec00270c5b0009c179c002702e10009c30d40027001300d0c1f0403430d2700d0c0ea4164d019f80bc8067e005e019f82488067e0c12019f85cd8067e02fa019f85c78067e123e019f80c38067e07ce019f80fd8067e023e019f83088067e0d2e019f86378067e07aa019f808c8067e0226019f80ab8067e0f9a019f80d68067e1982019f81ca8067e058e019f80cf8068612ea01a185f08068618b601a1841580686186a01a18009806860bce01a18170806860f8201a186938068607520b2680cfc3254033f011900cfc07ec033f091f00cfc061c033f015700cfc047c033f07cd00cfc06b4033f03c500cfc05f4033f0b8f00cfc0f9c033f069700cfc2b64033f066d00cfc31bc033f011300cfc0454033f01a100cfc052c033f07d700cfc1f9c033f0aa100cfc28f4033f002700cfc1304033f0bd100cfc2b2c033f083500cfc029415a5002f864a800be1956002f848f800be030e002f80fd800be023e002f834b800be0232002f808a800be02ae002f84f9800be0f9a002f80d6800be033e002f84ba800be0fae002f83f3800be005e01af827382392035b0c9500d6c1a5c035b0cc300d6c204c035b081900d6c1314035b00a905654067e1956019f86578067e0d2e019f86378067e02fa019f85c78067e17c2019f80ab8067e023e019f80fd8067e13e6019f83e68067e11a2019f81e28067e02de019f80ba8067e02f2019f848f8067e030e019f81f38067e07aa019f808c8067e0226019f86608067e058a019f83a58067e0e4e019f80cf806b6034a01ad861a806b6002601ad83e0806b60fc601ad8693806b6098601ad825c806b6134601ad865e806b6173601ad82ff80cea034b023300d2c03fc034b077700d2c1444179d) (ReplayFast.packedGroup 3 0xbb0039c18a400e700a90039c02cc00e704bb0039c1d4400e7062d0039c189c00e707df0039c025c00e700f90039c094400e7024d0039c062400e701810039c056c00e701590039c2ab400e7078f0039c2b9400e706670039c2d9400e701370039c13bc00e704ed0039c0c0400e701330039c1b0400e707c50039c01cc18f900ed864a803b6182e00ed84ba803b618de00ed856c803b60cda00ed8335803b6005600ed85e7803b6123e00ed8308803b60cde00ed8619803b618be00ed8661803b60d2200ed8343803b6183e00ed81fa803b607e600ed832b803b60cb600ed840c803b6153200ed863e803b6015200ed81e5803b604ee00ed812e803b6159600ed834f803b6097e00ed80768057e0266))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4910039c247c00e706110039c19bc00e703f30039c13f400e706ab0039c0fd400e706570039c0c7c00e708190039c204c00e706910039c0f2c00e706870039c307c00e70b550039c2d5c00e701530039c055400e70c730039c286c00e70a3d0039c0eac00e7064d0039c125c00e704a10039c127400e703110039c2e3c00e707d50039c12fc00e7) (ReplayFast.packedGroup 1 0xe70c950039c187c00e7067d0039c04a400e70c6f0039c2b6400e7066d0039c19ac00e70bcf0039c0e9c00e70b970039c244c00e7))))
def a14 : List (Nat × Nat) := [(4,0x34e1978c440ee06002f816c0af050024404001f), (8,0x30010007102f012406e029013008003e007), (9,0xcbc14f05b81c40c204f020808003e00e), (23,0x19782800ee06002bc13e08003880d8060020), (57,0x35898882800e006783201800b4053821810007102480c004001f), (85,0x65e0a003b815e09f04001f80e206a03300d8060020), (87,0x7f83c41820be057828013e08e), (118,0x32f18882800e0064030016c0a9053827810c0800388124060020), (127,0x3c41dc0c1057827c122084), (138,0x6ee04001fc0dc061028013c04000e), (139,0x1e20e106082f815e0a004f8238108071), (143,0xddc57e07782bc12008003f81840a0020), (153,0x3c419e0bc05d82cc15e0ad054829c116084), (171,0x19783480f107702bc13e091), (214,0x65e0a0030010005d02080dc060020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d85cd800f6143e003d8340800f6010a003d80fd800f6007a008783378021e07e60087805d8021e0182008784098021e01e20804801ec32ac007b0c95001ec0f84007b00eb001ec2334007b0491001ec1824007b0b9b001ec287c007b0681001ec07ec007b0085001ec0ec4007b03bf001ec1a5c007b0ad9001ec19b4007b0c6f001ec00dc007b0669001ec00f4010f091f0043c2e5c010f0cb70043c0d44010f09130043c123c010f03c90043c0f7c010f03950043c0004010f03bd0043c019c010f00c50043c0304010f00bf0043c31f4010f02790043c021c015305e90054c0abc01530cb30054c028c01530c170054c02a401e700e70079c03cc0ff500a3816182fca010f091f0043c09e4010f0a1f0043c1a04010f01fb0043c0214010f03510043c2b64010f0c6f0043c0acc010f02110043c1d54010f06f30043c0d94010f0bdb0043c0d1c010f03490043c0d0c010f07570043c0bb4010f088f0043c3164010f0a1d0043c3064010f09d90043c2eec010f0c350043c071c06cd00018655800060d2e0001856c800060cda0001801b800060bb60001801980006007a0001801f8000607c20001807580006119a00018248800060c12000185cd80006143e0001834080006123e000181ca80006172e0001865b8000607be00018063800061596000180008021e12da0087852f8021e0d56008781fa8021e18be008780438028e0d2200a383438307a00030c950000c287c000306810000c247c000306970000c31bc000300850000c07ec000308050000c01ec000300a30000c03c4000301290000c305c000302c30000c2e3400030c350000c04b40003000103f1404a6192a01298054804a60ff60129805d8039a018f0c950063c287c018f06810063c3184018f0a5f0063c0214018f01fb0063c0324018f08050063c031c025300f10094c039c025300a50094c02c4025304c70094c305c0253088d0094c208c025303ed03ce403e6057a00f9849681dfa01d70cab0075c051401d7067d04614021e19560087864a8021e007a008782758021e007e0087856c8021e0cda008785cb8021e18de0087848f8021e01d6008784898021e119a008782488021e0926008783048021e19c2008785cd8021e0fde008783738021e00f6008785c68021e186a008780968021e010e086a8075c32b401d70cab0075c325401d70ad90075c19b401d70c6f0075c19a401d705030075c176c01d7067d0075c19fc01d7048d0075c187c01d708e50075c124c01d706e70075c338401d704d90075c2e3401d707ef0075c1abc01d70001061a402ce192a00b38078802ce01d600b383f3802ce159e00b3806082012004b0c950012c1a5c004b0c6f0012c2fb4004b091f0012c0c44004b06930012c1a2c004b0c210012c2b64004b066d0012c03ac004b03550012c09d4004b00f90012c0e9c004b05db0012c02cc004b0c170012c1944004b025f0012c14a4004b051f0012c2a84004b07910012c1cdc004b07390012c0f7c004b053b0012c1f9c004b07d70012c00cc004b00250094c1a9402530acb0094c08e4198500b3864a802ce0d2e00b3856c802ce0cda00b3807c802ce074e00b382ed802ce123e00b3813a802ce06aa00b38637802ce17da00b38188802ce01d600b38687802ce005600b38059804a60fae0129852f804a60cde012981ef804a60eae012983c8804a617560129816d80a0a01f3091f007cc09d401f30355007cc1a5c01f30c6f007cc2fb401f30ad9007cc19b401f300eb007cc2f3c01f30669007cc03e4025303c50094c009c025307490094c04a40e4d0027864a8009e123e0027813a8009e06aa0027834b8009e18de002785f68009e0622002783498009e0d16002786108009e0a220027828d8009e0eee0027839b8009e0eb6002782a68009e07be002783f38009e0fae002780188009e004e01378352804de15960137811e8330a02530c950094c32ac0253091f0094c0d54025306970094c31bc02530bed0094c0c44025303d50094c2b640253066d0094c343c025302650094c30cc02530aa10094c297c0253066f0094c2c5c025308ff0094c0b1c025302db0094c0f7c02530ad70094c2eac0f2100f9864a803e6195600f9834b803e615b200f98336803e618de00f98334803e6179e00f9848f803e604ea00f981aa803e617da00f98188803e607aa00f98075803e61a1e00f98340803e6182e00f9841b803e604a600f98328803e60cde00f9841f803e6077a00f9862f803e614b200f98603803e6006e00f983f3803e607be00f9856b803e60f2200f98289803e607a200f9839b803e6075206b48059c3254016705030059c247c016702750059c0d54016703110059c03ac016703c50059c00ac01670c330059c1f5c0167025f0059c0f7c016707490059c1d5c016707910059c0eec016703cd0059c1484016706b10059c0e940e6d00a782ef8224201230be50048c0d54012303110048c09d401230c03032840236192a008d832b802361032008d8046802460c5a009184e680246014e0a588039c325400e7091f0039c184400e7066f0039c0fcc00e7031f0039c1a4400e706870039c307c00e706570039c0fd400e70c6f0039c2f3c00e700890039c206400e70ad90039c19b400e70b970039c0eec00e7061f0039c01cc0123067d0048c19dc012300910059c2e3c0167008d0059c18b4016709cd0059c029c14b10091864a802461226009181db802460cae0091848f802460c9a009184e080246113e0091804c81ff2011b0c950046c204c011b03cb0046c31bc011b03f50046c247c011b024d0046c305c011b0c330046c196c011b0133063e4022618de008981e080226011a0089804880226010a00898044802ce0c5a00b3851e802ce171e00b3863e802ce04a200b38126802ce17a200b381aa802ce04b200b385ed802ce041a00b38333802ce0e9600b3814d81d52012f0c95004bc04a4012f0913004bc0544012f00eb004bc283c012f0ab7004bc1f1c012f08ef004bc27e4012f04e7004bc12740fa9) (ReplayFast.packedGroup 3 0xc17005dc2234017702c3005dc0df40e4100a9864a802a6123e00a9813c802a615b200a98336802a618de00a98334802a6143e00a98340802a6172e00a98074802a601e200a980e6802a60ffa00a980c2802a602fe00a980bb802a6010e00a98054802ee056a00bb8447802ee100e00bb8557802ee09f60a8a8054c325401530ad90054c19b401530c6f0054c19a401530a1f0054c1a040153091f0054c0d44015306f30054c1d540153057f0054c2874015303650054c2f6c01530c350054c1d5c015302ed0054c27841831008781d48021e041a008783e0830d2000306570000c297c000300010043c030407e5003d8655800f6192a003d801f800f607c2003d8075800f6119a003d8248800f60c12))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6090000c2e6c00030a1f0000c1a040003091f0000c1a5c00030b970000c32dc000303510000c244c0003048f0000c0504000301430000c0f7c00030001001ec0214007b01fb001ec00f400df0acb0037c330c00df00c70037c032400df03950037c0ef400df00670037c01bc014b00c50052c31f4014b00a90052c039c014b00a50058c02c40177) (ReplayFast.packedGroup 1 0xc32ac00030c950000c00cc000300370000c00fc000303e10000c03ac000308cd0000c12440003))))
def a15 : List (Nat × Nat) := [(0,0x65e030817c07602f013008003e01b), (18,0x32f050419e0af048808003e00e), (19,0x32f047819e0af053824410e037010007c01c00b), (57,0xd626220a0038019e0c806002d014e08604001c404001f), (67,0x62208802b411a08b02800c004000e), (68,0xc440f106782d01660a704581c4082031), (70,0x65e3111698366140067830015e0a70458200060020), (72,0xf1067832016e0af054024410c084), (75,0x1ac428208003881840a8049020808003e007), (81,0x4001fe0ee07203781820b7), (83,0x5a62aa04400e2049018008003e011), (89,0x155028205e02080ec066030017808003e00e), (117,0x7001fc0be01f), (124,0x4001fe0ee06f03581820bb), (148,0xa004d810004101d80dc060026010006c032016)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83821a8020e12ea008384be8020e0c3a008382168020e087a008382198020e0136008383408020e0d2e008383368020e0242008380bc8020e0d36008382478020e12460083830f8020e11ce008384c68020e09220083821b8020e0fa2008383e98020e0c12008380de8020e03860083805e8020e14160083821d8020e11de008380898020e0232008381cd8020e09aa008380d48020e1106008384098020e19060083821c8020e0852008381398020e105a0cf2803dc32ac00f70c29003dc121400f70b9b003dc226c00f7060902484017e192a005f83f18017e0296005f83eb8017e0fce005f83368017e0932005f82538017e097a005f82da8017e188a0a8c8023c3254008f08df0023c28f4008f04190023c107c008f0c110023c106c008f04270023c1074008f04250023c1a5c008f01f50023c30a4008f01790023c1a6c008f01090023c123c008f01a30023c079c008f0b450457401060a3a0aa2800fc14b4003f0203000fc2f3c003f020b000fc0814003f0067000fc14bc003f05c9000fc1a0c003f0277000fc091c003f0335000fc0d0c003f0575000fc007c00830b8f0020c09640083024d0020c1e0c008303a90020c1474008302130020c2684008306fd0020c0104008f09cf0023c0fd413a10041865580106192a004182a0801060a860041829d80106074a00418296801060a5e00418295801060d0200418341801060e96004181f38010606b6004181ae8010606aa004181a98010617420041846f80106191a0041802380106104a004180208017e01d2005f80ea8017e00be007b8153801ee056a007b8640801ee10aa007b8312801ee1456007b81f4801ee0dc2007b83f3801ee00ea007b83e9801ee10b60bbc803ac07ec00eb01f502464017e192a005f82a18017e0a76005f81e58017e0a5e005f82958017e0d02005f83378017e1026005f81fa8017e0c62005f83338017e055a0854800fc3254003f052d000fc080c003f0bcf000fc082c003f053b000fc0814003f03a5000fc0f2c003f0067000fc0eec003f05c9000fc1a0c003f0277000fc091c003f0343000fc1a04003f0575000fc0efc003f001f002fc1b3c00bf0075002fc01ec00bf0805002fc1ff400bf03bd002fc061400bf0183002fc1e0c00bf03a9002fc017c010708250041c195c010700e90041c011c1025007b864a801ee003e007b8296801ee0a5e007b8340801ee0d06007b803d8020e01e2008380ee8020e0106008583f180216032a0085809580216024e008580968021611be008584098021608d6008582fc806e20107052d0041c14bc010706810041c1a0c010700470041c322c010706570041c2e84010703a10041c31ec010700eb0041c05ec19d900758142801d607ea09d08037c103c00df042f0037c04ac1049006782e48019e0d060067813b8019e006e006782a082b9a00bf03bf002fc083400bf0c2b002fc148400bf0213002fc147400bf0503002fc154400bf03a9002fc141c00bf05c9002fc1a0c00bf0277002fc091c00bf0335002fc0d0c00bf0681002fc15d400bf02af002fc0ad400bf05e9002fc0a5400bf0ae7002fc166c00bf06cf002fc0e9400bf020b002fc150c00bf09a1002fc1bf400bf0c81002fc0e7c00bf0625002fc0fa400bf037d002fc185400bf0287002fc058400bf0085002fc017c00cf007b0033c077400cf00670037c109c00df004703f04019e192a006783408019e0d06006780fa8019e02f6006783e98019e07be006785b4830a200bf0c95002fc32bc00bf03bf002fc15d400bf05c9002fc1a0c00bf0277002fc2b9c00bf0247002fc0cd400bf059b002fc144400bf06cf002fc0eec00bf0343002fc1a0400bf0805002fc1ff400bf03bd002fc05ec00bf0177002fc05c400bf0783002fc268c00bf0213002fc2e6c00bf09a1002fc0e5400bf06fd002fc320400bf037d0312401660de20059837a801660a3e06e2801bc0cd4006f024704e5400c619560031864a800c60d2e0031856c800c60cda003181ef800c6123e003185cb800c6196e003181f0800c601d600318466800c6092200318304800c6173600318019800c6171e00318326800c6143e00318340800c606a200318637800c601060031801f800c6072a0031802c800c6006e003180188017e1542005f84ee8017e15a2005f806a8017e057a005f807c8017e07d2005f860b8017e111e005f85c68017e06f6005f80fb8017e02d2005f861a8017e111a005f80968017e174a005f819b8017e1102005f806e8017e0366005f80c08017e10ae0aca802cc32ac00b308cd002cc0f8400b300eb002cc124400b30609002cc2e6c00b303df002cc247c00b30697002cc2e5c00b30cb7002cc00cc00b30b8f002cc2b6400b3066d002cc193400b3003f002cc287c00b30681002cc020c00b30351002cc244c00b3048f002cc31bc00b30669002cc176c00b3006f002cc2a8400b30001002cc019c00b3005f002cc126c00b30059003ac305c00eb062d003ac0b0c00eb0335003ac09ec00eb028d003ac2e3400eb0a73003ac290400eb0c35003ac223c00eb024b003ac04b400eb07e3003ac05a400eb00d1003ac01d41019006f848f801be072a006f850f801be0d02006f81a8801be18de006f84ee801be01aa006f815e801be01f2006f8447801be171a006f81bd801be0ae2006f80fb801be186a006f8446801be0eae006f8096801be061a006f8185801be18c6006f860c801be18b2006f83e0801be0262006f809e801be029207bc801fc3254007f0a1f001fc1a04007f0083001fc1244007f0493001fc1a5c007f0ad9001fc19b4007f0c6f001fc195c007f066f001fc330c007f0af9001fc0fcc007f0c5f001fc13f4007f0691001fc1aac007f0687001fc264c007f0c1f001fc333c007f00f1001fc263c007f065b052c400f604f2003d834b800f60776003d802f800f600b2003d860b800f60c5a003d814682b9a00670a1f0019c1a04006703510019c1a5c00670c6f0019c2f94006701a70019c0a2400670c3f0019c15d403f1) (ReplayFast.packedGroup 3 0x1790052c247c014b05d30052c07d4014b08490052c1f44014b0b230052c046414150083864a8020e07560083804180296080e00a58298802960a5a00a5831f8029618de00a5820280296081a00a58323802960cda00a5834b802960d0200a5834d80296024200a580bc80296091e00a5849180296131a00a58042802960cae00a580fa802960fa200a583e980296164600a5808c8282a010b0c950042c31bc010b06970042c1a6c010b048f0042c187c010b052d0042c14c4010b06470042c1a04010b01790042c101c010b091f0042c2e9c010b0a7f0042c0ff4010b018f0042c2ea4010b08e7033e4020e192a008381fa8020e07e6008381408020e0b220083848f8020e0756008385f08020e12f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa9831f802a618de00a98202802a607fe00a98206802a60c8e00a98336802a60d2e00a98340802a60d3600a98090802a602f200a98247802a6124600a984c6802a6014a00a9832b802a604e600a9853f802a6177e00a980c7802a60cee00a98473802a60fa600a98204802a6035600a9853d8102a014b0c950052c1a5c014b069b0052c123c014b) (ReplayFast.packedGroup 0 0x2a6192a00a9848f802a6080e00a98298802a60a5a))))
def a16 : List (Nat × Nat) := [(15,0x1ca0bd05682a413c09904480c003e011), (24,0x32f03940c205f016808003e01b), (25,0xcbc0ff078837819e0af), (27,0x1e20e505682a414c088), (30,0x32f03c41ca0c105680bc04e007), (31,0x6ef32f03fc1ca0c001780b404000e), (32,0xcc04e024011e08d), (35,0xe840fe07c03381980c804f02400e2041018007c02000e), (44,0x7603a81780ba05802b815a0a4), (47,0xd9847822005e02800c004001f00c004401c00d), (51,0xe505682a414c099), (55,0x2200c804f02400e203000f0038018008), (58,0xfe07002040e2041), (61,0x7f03380be01f), (65,0x3660fe06702dc15e08f018008003c011), (66,0x6082dc10a07f028013c04000e), (82,0xc461b30bf01fc0e205e02a014009e04101b80c004000e), (84,0x3660fe06702d815e085018008002200e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xc270073c0c2401cf0bab0073c254401cf0bdb0073c0ee401cf02430073c0b6c01cf05e30073c0b6401cf096d0073c297c01cf0ac70073c317c01cf06130073c0dc401cf06ab0073c192c01cf00eb0073c1a6c01cf069d0073c2e5c01cf03330073c048c01cf048f0073c23bc01cf06490073c187c01cf01f10073c124401cf067d0073c124c01cf0b59068e40376192a00dd834e803760d3600dd8247803760c3e00dd8248803760c1200dd8687803760d0600dd81aa80376062200dd813a803760d0200dd81db8037607b200dd84ad803760ca200dd83a4803760e9600dd806880376058e00dd806480376173600dd852f8037607ea00dd82d5803760cba00dd833a8037608a600dd83058037619de00dd847c80376038600dd806e8039e0bf200e7833e8039e13c600e781bc8039e024a00e784cd8283a01bb0c95006ec1a6c01bb048f006ec187c01bb0491006ec182401bb0b9b006ec124c01bb096b006ec1aac01bb0d0f006ec1a0c01bb0311006ec1a0401bb075b006ec30fc01bb0b59006ec2eac01bb0677006ec090c01bb0123006ec19f401bb0379043c403460d0600d181aa803460cde00d183198034607ea00d184f8803460bda00d18372803460ab600d1809c803460eb600d1861f80346051200d182bb80346120600d182b880346134200d184ef80346066a00d1819f81bf201930d0f0064c1a0c019302750064c0b6c019307770064c2f8c019305110064c1484179d00c7815c8031e07b200c785028031e0d0200c780628031e009200c7834b8031e0cea00c7834d8031e0d3a00c782478031e0c3e00c7833e8031e13c600c782d58031e06f200c7852f8031e024a00c7801d8031e0b6a00c7820f8031e0cda05de8024c2b6400930c350024c19b40bbd003b830f800ee12c6003b8248800ee0cfa003b8304800ee0092003b8507800ee1736003b80e1800ee007609668062c18dc018b04170062c19b40bbd00c181aa80306073a00c183a5803060e4e00c1805f803060a3600c1814180306120600c182c380306179e00c1857280306158600c181318030617ba00c1819f80dc2017f05d1005fc1d6c017f095b049e402f60da200bd8393802f6049a00bd8127802f60cce00bd831a82f3a01770273005dc09f4185500b1864a802c60bf20b248054c0644015301850054c0f5c01530ad90054c1a5c0153069b0054c18fc015306630054c22ec0153011b0054c17f4015303250054c0d1415bd005f864a8017e0f82005f83f18017e0fae005f82588017a01070c950041c247c010703ad0041c0eac010700830054c02a401630be10058c10ac0163097b0058c10d4016309750058c25f40163061d0058c10f4016304330058c0b8c016305ab0058c1a04016306970058c184c0163066d0058c1a64016309090058c05e40163069b0058c123c016309230058c239c0163098d0058c31d4016304370058c0294016307d30058c195c016301ab0058c09cc016302b90058c25dc016305e50058c2e740871) (ReplayFast.packedGroup 4 0x1981e8800660d0200198378800660d120019801580066127a0019800c802b601ba044e8015c0d54005701390015c1d6c00570c3f0015c240c005709a10015c0cd40df90019864a8006607b2001980b5800660c2600198349800660d160019861080066133a00198619800660d360019824780066172e0019847c8006615b200198336800660c3e001981e18006619de001982978006607ea001982ad800660aaa001982fc800660ada001982b2800660cfa001984eb8006606f200198092800660f9a001980aa8006603d2001983e2800661086001985c5800660032002b82ed800ae0e2a002b85ae800ae005600ad824b802b60c9200ad809a802b6015a06b68074c325401d3069b0074c123c01d3061f0074c124401d306090074c124c01d30b970074c23e401d30ad90074c1a0c01d303550074c1a0401d303ab0074c2fec01d302ff0074c24fc01d302fd0074c217c01d305f90074c0c2401d30bcf0074c24d401d309630074c19f401d303a30074c095401d303790074c2b6c01d3058f0074c2b7401d307070074c0b3c01d3088f0074c07a411c100e7815c8039e1a1e00e783418039e062200e7813a8039e0d9a00e78073803a6043200e981a4803a617a600e98636803a605a600e9816d803a60dea00e9852f803a60ab203f48073c14a401cf0bcf0073c0ae401cf06cd0073c0afc01cf0d0f0073c1a0c01cf03550073c0c4401cf02750073c1a0401cf00bf0073c256c01cf02f90073c0bbc01cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1983a480066133a00198619800660ab6001982ab800660c26001981e18006619de00198074800660dd60019856c800660cda001983498006612e60019860f800660ab2) (ReplayFast.packedGroup 0 0x661a1e001983418006604ea00198532800660622001981aa800660756))))
def a17 : List (Nat × Nat) := [(12,0x3a106cc1fc0ec067832c1820ba05b02d41660af055024403e00f), (29,0x6b107f03801ae08002f01700a8050025010407601f), (36,0x311024003e00f), (47,0x36611e08801780a0030010007c02200e), (65,0x1b307f033815e08f018008003c011), (84,0x57f07e83e81e20ce06082000e2051), (88,0xd6217e07883841a00cf06082d010808003f81b80bc054), (93,0xf106082c403e00f), (94,0xee06082d01660b005782a411c084), (95,0x3b81a00cf066031815608e), (96,0x7e83c41a00cf066030417c0b005782a011c084), (98,0xba04800e803e00f), (99,0xfe070035c1980c105f82d815e09002f012803e00f), (100,0x1a00cb06082fc15e0a70488238108041), (104,0x3480d7068033c1980c005f82e816c0af053827811c084), (115,0x19e0cb06082fc15e0ab048823810801f), (116,0xe8465f31106901fc0f4068033c19a0cb06082f01740b605802bc14e08403f808003e00f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1686 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1686 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1686 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1686 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1686 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1686 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1686 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1686 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1686 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1686 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1686 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1686 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1686 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1686 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1686 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1686 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1686 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1686 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1686 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1686 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1686 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1686 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1686 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1686 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1686 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1686 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1686 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1686 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1686 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1686 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1686 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1686 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1686 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1686 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1686 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1686 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1686 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1686 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1686 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1686 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1686 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1686 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1686 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1686 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1686 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1686 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1686 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1686 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1686 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1686 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1686 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1686 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1686 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1686 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1686 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1686 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1686 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1686 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1686 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1686 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 48, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1686 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3888) : outRef i%2≠0 → outRef i/2<1686 ∧ newAt (outRef i/2)=i := by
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
    · by_cases he45_53 : i<3392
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
            · have h := routePg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
      · by_cases he53_57 : i<3648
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
            · have h := routePg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3888 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3888 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3888 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3888 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3888 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3888 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3888 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3888 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3888 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3888 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3888 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3888 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3888 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3888 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3888 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3888 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3888 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3888 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3888 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3888 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<3888 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<3888 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<3888 → wantedMask (newAt (1408+i.val))=get4 s18 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<3888 → wantedMask (newAt (1472+i.val))=get4 s18 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<3888 → wantedMask (newAt (1536+i.val))=get4 s18 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<3888 → wantedMask (newAt (1600+i.val))=get4 s18 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 22, newAt (1664+i.val)<3888 → wantedMask (newAt (1664+i.val))=get4 s18 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1686) : newAt i<3888 → wantedMask (newAt i)=get4 s18 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
