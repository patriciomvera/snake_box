import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x4f8518145810217040ff16f40fd16f00fc16ecf7e165c0b414440b3144050801c054801b806d150006c14fc4ad0bb83710b082c10edc2c90b2036f0db83b50ed0f7d102033603e839d03dc39503d40650cec062018433004e813404c00e303840dd02b00aa02a40a80120045010c042 else 0x1f3cfbe3e1482c203c108041c106202c80a3ef4f841ff00b701d40741f2c0731f287c93f20fbc3ec4fa33e54f8312a04aa1c144a70ef46011c8c3bc17f4fbb3e503a11c2037b16746e80ddc59b3ee8f933e042f80bf8304164459017b45ec3eb8fa03e48f8015145433dfc14004fc519) else (if page < 3 then 0x27046f51be0fea3f90fda3f04fb619b466f19b864e193c606181460b18108381828837251c5a116805a62018803167c5a520148043fb8fe93f8cfd93f00f993e1c87910cc8ec0f1483523803840dfc802232c7ff0c443140c3c3170c583101fec7fa0c4c82b1fdcfd83efcf983e1884f else (if page < 4 then 0x33e4cfb395ccfe3814e5a3a00cc537a4e813730e323954c81396ce2e3658e2a35c4b7735c0d6b36b8d682c10d66358052d2f44bd5315cc5d2accc50313cab030ccb212c7caf81e4c799243c7941e689101e7c9123fe8ff73f70fc31d088ee25749c31cb0ff93fd8fdb3f0870f237094a else 0x3dccf4e3dd0f6f3a54e973dace603988f2e398cf313d8498a26209872618e1a37b0df03c2cf0a3d9cdbe3bc4dbc3bc0f5c34a0cc93334f37322ceee3bb4c893bb0f19310cc3d30f0eea3100c3f3c0cee63b94c423104f0c3ba0ee73c00eff2f98f043c08ef43bacee92b10ac32b08ec3))) else (if page < 7 then (if page < 6 then 0x17605ce173058115ec5650aac2aa0aa42a50a8829d0a542923878d5e141ca0027cc9e727749db271c96a2578957253094324748fe23cc8dd2248872205c7db1d0c72f1c406fb1a1066618385c916a8553131c4470f183ac0e1434b0c8027d052410b02f0eb13accf4d3ad0eb73d30eb9 else 0x20585c7205495425405511f647d8149452914a034923387d623288bb1f048b722d44df04ec3b80ed81390e5837002b80ad0cc410303e40f003880e0036c044406901940509de242090722f88bd2114844210c83e207c81a20648181fb47e71f9471c1c607141b806d91b4462a18a461c) else (if page < 8 then 0x96d01b28bcd0537c8d043408f0f3d14a4a2934e3b09186da29380262904d4734b8d4b36a0d4d37b87b30d7c8c41bb4d4c04986b51bf8a862804e480c0cdd43bf4f6a3becf683b7cede3d74d7e35f4f5e3194f29353ccc62dd0b723270c7b2bf8c5431d4b2c2c80aad2a9ca9129dca9c else (if page < 9 then 0x183c6a1161900d179100c402090d24388a7212c84c1fd46e61a8c5e60af02bd22cd00500c00ce2700f753680e1f3b08ec70d904061e2ca372970e3925c496f2920e3a2d30b5f095897434eccca2818e772308ad1162058b0d806fd4058b6125ec26c0a04d4918dca5228a8a6126b0a6d else 0x3c50d1c2d50cd13ab0da33774cf4388cdfc3940c7218d4c732a2ccb62a2034d004434f0d4853614e05340ca4115044c1140458087022008b035c0d0034403800d89af26b89b0248491f24e89cf000092713704db0ec83b30da836b40708c9405c7f620a1012404c6e51c850111c81010)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x1ed81f50e2019b020407a1ed009906444931264492123c122047410e12403250c90f493c1cc4c3b3cb1b3700b9002f8f443a7ccb332c4df12fccbf82d7850b2b88b432d681282a3c09f3694bf92b94b622d80d2c2fdc12c2fe8e663618dda3118c4a2b70c492b40d1e346ce6539a4e8e else 0x23149c8348cd4628c09e5275c5591160bd2039c08d05c808614c41f00a900331f78a132880c4d2860379296ca1a283860925f009b0c08a3c3378ce014a8a492998a6c24284682d54d6729187851de8a672d08e64025407c11a446d11e06681cd046607cc21214c011c07dc22d08ac231) else (if page < 13 then 0x3394c0c18f85ad30c4e4e2ba0bd8271077b3d3c20908202a112e855e1cc07311df8c18158028d15a87792228eae0a2cd4038d899b0ff8665240c1f80884186216c4b5081c20212c8e9e24e085717c4f7812d09c212d84b3080c654085c43029749b90850a5e306845307bc85512dc4b9 else (if page < 14 then 0x27e4c35082858f09fc168113cc0535d42ca2f305ef157455617c85f017cc5f617d08a533688c62e34e3008882011a0c1852238ba32ee064124c8baa183425519f4c363abc563341c62219f021909805710984e8b19c098b05f8c0b30b44910118c0d0f1c1f2163820505a820e17ac4af else 0x33a44c227d095b09f0254082c1fa1284b8b0700d1d08e0d0a3d682f40d0480e09b888c07f46ec15509171f486cb2b3c6c706d8ce8075c916381c9683400438159056b2e88ce30ae427b38e087138205e80b80c0906b027917d4596185c920077467b119096911c8f502e94d443934cf6))) else (if page < 17 then (if page < 16 then 0x1170e4c3d0c22e22a8a2331fc1e50b6cd390fc097d086063d1948a6225c030725b8931253496d34408911e1cd3d0c2c97228cc86f1830e75169cfff0e308ac39f4caa3264ef73c7cf053be0f203254b142c64b1a3bcccb53c98e733be85a91e608731338b8c27d89252fc426d3a601fc else 0x3310f593a649942930a5607781640cf016f223463607549780ff01b206544871250979214cf21231c6321324f2a3a1ce5e208cf5835f014a06904da0ae86bc25dcbdc25fca050a4cd3a304064d133c86e29506ce2f7496b11c0e350c201881b08b8633d4cdf1218a43300c35a1330a25) else (if page < 18 then 0x2c084c112541d0073c14b05e82270c6847419c4e143a9018106f076405ccc0f15888751854ce42fc8b503360d841298ce6087076808fc17d33a8ce1056c29f21441bd0a5c47b1260483088c26f1180d01218c21f05dca590b9878d34d0d382eac9fa3364ce739b09fb05b01af27f49ff else (if page < 19 then 0x1e489eb24544750a182e80bac48a35082dc33f483f061c2da0ba422527a818233acd0330201d10830f7a18e8c37155c88f30182832b9012530442f50bb431e187c14e06502ea0c6cce23ac02fa0bf05a80a3c2870a8014c0a2485a08f063f3340d15083ce110d8cb9226b43ad23e44c3 else 0x101f)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3e703e01458b8c0748f9c14ec44a3e70f9c3e702323e70ccb2300f9c3e70f9c3b28f9c3e706141138e1f092815911f41cb085857e0b7cbc306c8f9c376cf9c1288f9c3e70f9c2650f9c3e7027338906243e70f9c1714e8a2654000319c1a63660a84388c23105e4ef308d423405d82da else 0x3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70ddc3e70f9c3e70f9c3e70f9c3e70f9c2c00f9c0718f9c09943de0f885be11ac183072092d3e7060d3e701cc0f70f9c0860de30880c87) else (if page < 3 then 0x3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e707623e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c else (if page < 4 then 0x3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c else 0x3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c))) else (if page < 7 then (if page < 6 then 0x3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c else 0x3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c) else (if page < 8 then 0x3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c else (if page < 9 then 0x3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c else 0x3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c else 0x3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c) else (if page < 13 then 0x3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c else (if page < 14 then 0x3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c else 0x3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c))) else (if page < 17 then (if page < 16 then 0x3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c else 0x3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c) else (if page < 18 then 0x3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c else (if page < 19 then 0x3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c3e70f9c else 0x3e70f9c)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0xc405a025006fa0310168097d01680ac04bac07602b005eb01d80bc057d80bc05600bd603b01680afb01680ac017ac05e02d015de02d015802fb01780b405729088c101c80c4053c80a404a009d2031014809710148094013c80c4052025c4052027012e701b809c00f9c06e02f013ee02f013801f7014809c00f9c05e029013de029013801f701780a404f02061020808708104042011c20410108067080840320118202100c80470810404201dc202100e80460808403a011c202100f80660808403e019c202100f80760808403e01d8f84470817c04201f8403e01b00bdb01d806c0176c07601f00df601f00d802ed807c03a01bf807403600bae03700b801eb80dc03e017dc03e017003ee01900b801eb807c0320179a02d00e8036680b402200db403a011006cd01680340173403a00d005da011006802e8812402200992029008802648064022009a4032011004c9014802400f24032009003c9008802400f48044012007,0xb380b0b0ade0ab10a830a550a2809fa09cd099f09720945092f090108d408a60879084c081f07f107c307960769073b070e06e106b206840656062805fa05cc059e05700542051404e604b804a204740447041903eb03be039003640336030802db02ae02800252022401f701c9019b016e0140011200e400b70089005b002d0000) else (0x17c09e04b023d3425f4d088e102e814409bac0b604f025eb026812c0176c09a04b005cf026812c017ac09e04d025db027813409749097d24223840b2051024c902381140139c092047003d7024811c00f9c0ae049023cf024811c00f9c09e049023d7027812408f4109bd0425f41096d042534108fd042230204101c80860408203d010c0810407a0398203d01c8087e810407a01dfa04101e80b7e810407a03b8203d01d8076080f407602d9d84be7611fec06602b00dc081e4082039f204101c8067c8104072029f204101c80de080e406e0198203901b80a66e12f9b847e6e111820310148046080c405a011820310178047880c405e0298203101780a7880c405e02d8203101780b65e12d9784a65e11f978447780bc056027c405e02b013cb4223b405a025006fa02d0128037680c405a025,0x9a10973095d0947091908eb08bd088f08610833080507ef07d907ab077d074f072106f306c5069706690653063d0627061105fb05e505b605870558052a04fc04ce04a004720444042e041803eb03bc038e03600332030402d602c002aa029402660238020a01dc01ae01800152013c0126011000fa00cc009f0089005b002e0000)) else (if page < 3 then (0x10207903b81d7b819c0ae037f207703380dee214db88526e2141b884bee212db803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030de06702780bf781ac09e02ffa06d02680b7881b409a02dfa07103680b7681ac09a02dfa06d0358137881b40d602de206d0358136040f2071034f90348124053c40d2049014f903881a4053e40e2069024f10348194093a40ce049014f9034819c053e40d2067024f1034819c093610a7d8429b610a4d8428361097d8423f61088e102e81640a3840be04f00fc081f40c205dfa06102e8077e81840ba04dfa06102e816fc81840b2019c20590248067c81840b2049f206102c815f081640ae049c205102480470814409a011a204d02480478814409e011c205102780468813c092011e205102781270814409e049a204f02680478814409e04da204f02681269e141a784be9e11fa784470817c0a204f,0xaa50a760a480a1a0a0409ee09d809c209ac094808e408800852082407f607c8079a076c073e071006e206b306850657062905fb05cd059f05710543051504ff04e904d304bd04a70491047b044d041f03f003c2039403660338030a02dc02ae02800252022401f601c8019a016c013e011000e200b400860070005a0044002e0000) else (if page < 4 then (0x7f82fc16e09fff05f82ec13ffe0bf05d82dffc1820bf04fff830417e0afff06082fc16ffe0c105f82eff41820bd04efe830417a0adff07d82fc1777e0bb05982afec17a0bb059fc83041720b7c105c82dc133fe0f705f82dfdc17e0b7059df82dc1660a7bf05c82dc167da0b10568296c415a0a5046de82c415a0a5b105682ac14be20e905882a7a41620a9052d882a414a089b905882a414b620a90538297941520a5012df827c12e08fbf04f826c11f7e09f04d825f5c16e09f04beb827c12e087d704f826412f6e09f04c825e7c132097043f88344162091ad04e82341179a091046822ec4152091044c081e40c20418103c81c4083020790388186040fa061020c081f40e20418103e81c40c30207d03c8106040fa079030df42e37d0b0df42837d097c081f40ea03d8103e81d40bb0207d03a81b6040fa07b03afd03d81ac077790b8de42c3790a0de425f0207903a80e6040f207502cc081e40ea069,0xaf70ac80a990a6a0a3b0a0c09dd09ae097f0950092108f208c3089408650836080707d807a9077a074b071c06ed06be068f06600631060205d305a405750546051704e804b9048a045b042c03fd03ce039f03700341031202e302b4028502560227021101fb01e501cf01a001710142011300e500cf00b900a3008d005e002f0000) else (0x10107f83e41e30107f83f41c30107f83f41e3fe0fb07b83bff41ea0dd05efe83ec1ea0bdff07e83ec1d7fe0f706b82dffc1ee0e705bff83dc1ce0d7ff07c83dc16ffe0f907b835ffc1f20f7073c001e20ee07603a01a00708003c41dc0ec07402c00e10007883b81d80d005801c2000f107703a01a00b00387883b41d20b1f1076833415bfa0f107682b7f41e20ed066f883b41d60cdfd07883b41d7f20f107482a7e41e20e9064f883a41ce0a9f1074839c193f20f1074839f841ba0d9050fe837419a09dfd070837413b0107c83841b3f20e106c8267e41c20d9064fc83641ae0c9e106c835c133c20d906b8326020f10708347c41c20d1048f88344192091e10688324123e20e10688327c41a20cd048f0834419a091f1070834419be20d10668327841a20cd064f8834419e091e1068833c123e20e1068833fc41a20cf064f0834419e0c9f1068833c19bc20d106783373c1960c7047f883b41a20cde106e834419bd60cf066832fc41d20d1064f083641a20c9e7067831c10fae0cf063821f9c1920c7043e883341920c5,0xc650c350c050bd50ba60b770b480b190aea0abb0a8c0a5d0a2e09ff09a8095108fa08a308740845081607e707b80789075a072b06fc06cd069e066f0640061105e105b205830554052504f604c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 7 then (if page < 6 then (0xe00560180059740ac01d00b2d81580360167f02a00fc028e005401800515c0a801700a3f812007e0087e02400f8010f804801e0021c00900300042400aa010ce04801380216c09001b0042b812002e0086cc165a505269404901040ff81fff40fbf607bf903cfb81dfbc0dfda06deb035f481a79c0cfc2061df02fee8177640b3a2051cf027e5812f1c08f7a03dbb01ddc80e6dc06f62031af017d680b6ac05752029a7013d080867c03f3a01d9b00dcc80665c02f220118f007c680362c017120098083c41c20c18083f41c20c18083f41f20e18083fc1c20c18083fc1e20c18083fc1e20e18083fc1f20c1,0x7600731070206d306a406750646061705e805b9058a05680539050a04db04c504af04990483046e04590444042f041a040503f003db03c603b1039c03870372035d03480333031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150012000f000c00090006000300000) else (0x3d81ac097bc0d602bde06b025fb03781af781b40d7bc0ce027de067023e9033811f2811404bd40ca025da065012df02b805fb817c0af7c0ae047be05902bf502ad5022dd02ad902aca023f403a00dba02100efa02100ec201d006c201d00df202100cc2019004e402e009840320179602b005d601b005d600f005d600d005ec01a00bf006802ee009003f16381f02377eb034eff03f00fc07cfe07001f80c1f80e003e0183f80fc055fc03e0157f819c07e0277e03380f804ef806701e009dc00ce030013bf819807e0267003300c004ccc02a81333819804e0267f03200fc048e00640180091900550247f02e80fc03ae005d01800759c0ba02700ebf816c07e01b7002d80c0036ce05b013806df80ae03e00bbe015c0780176702b809c02e,0x8fa08d908b80897087608550834081307f207d107b0078f076e074d072c070b06f706e306cf06bb06a80688066706470627060705e705c705a80588056705470527050704e804ca04ab0493047b04630434040503d603b4039203630334030502d602a702780256022701f801c901a701780149011a00eb00bc008d005e002f0000)) else (if page < 8 then (0x554027807c01fd00e079e0a204f823c109fe0df04fecc1be0cf06002fc15dc20df04fef833c13ffe0df067ff83841bf6809c04c0213041680a104f8213f01f00f507202d2aa00bc02200fd282d80d406601b7082d014209f042554005001b841680a10488213c41d40e9064828bc41da0e6056828bfc1de0e4067828b4a0ad054ff83c41de0e40516941ca0add283040836a0afe01c00c57f02aecc076037ea07303901454c06601b00aa05000669406b7804001e40d005501c6b02d813009704351022810c084d282d6e00f004001c40dc06c03080b4023f60eb055fd83ac197f60ef075f683ac197f60ed075f7839c18fd20e7063fb83a41cfda0e5052f4839414bd60e7d7063825fdc1b20d7a5051ee82f413b7a09d046d0827411b7a09d04dec828413342099044ec826412f3a0999b047822e6c11a08bc7047821e5c11e0878f044821e9410b16087,0xa570a250a0d09d109af09650943092108ff08dd08ae08720836080407c7078b0766072a06ee06b206760653061705f405d1059f05870564053504eb04d5048b044f0420040a0399037703550333031102ef02cd02ab0289026702450230020e01ec01d701b501930171014f012d010b00e900d400b20090006e004c002a00150000) else (if page < 9 then (0x2fc82d015c0340176222fc82d00697e8ba20a80145fa2e9dfa2e882b00597e0ba3698affc08dda0e00306ef07001835883580ac054d6069b067013b4e833809d97c190048c460b601b62005a00d2fc02b00595a8aaa09000857e0480043621a6c0a95f8aab55010c0840035540450210015b20d281d3641a507a57f0d282b0151740b605a02cf901900c5e40660316d415fc1800ac01e8062d415fc08202100fe00102d014209f0488212000f507203841bc0d005a02801090107f83d41c80e105a4001e20ee072034019a0b005102100e10007883b81a00c90580288108070ff07883841920b40488212020ff07a83c41c80b4d005482941400910470233b01b80cd065031011955005e01f007ff83f41e20e406802c01440840384001fe0ee072037817c0b70514001c20de06c034013bb00d0066032418c0880427e03ec1d40dd05d6941580a802afc83841700a004c8258111888150028d280b4053698038018e847030bc02000f207603781a80c204901c6ee358fe83b01c20d006683101190007883b81d00e606082b4144070aa804f017803f0015006802100f0070030010f1076839819a0a2afe0ae0174001c20d006082f816809f04251027c12208f0426941e20e906482b0144084d283c40e3c20dd06c8334168084,0xed20e930e610e2f0e170de50dcd0db50d830d5e0d2c0cfa0cd50cb00c8b0c660c410c0f0bea0bc50bad0b7b0b490b260b030ad10aa20a800a5e0a1209d309be0982091108c7084907d80782073806e20699066705f70593054904f304b704870431040c03e903c40337031f02c90258022601c40188016300ff00c3006c00490000) else (0x2000e106f03701b00d08003841bc0dc0680283701780a004e8268119800bf05d02d815c09e8083f81f80f80780303e01800b905b02d0151f80f007683a81c80acc105f82d016609fff06082fc1680b3ff05f82d01660aff807b83981ac0b6f806c8358190098ba05b02cc15c02ef80700364190098e606b032018e086fc070037419809ce605b02b814e086e406a03301900a80340110070031c80d4066032008801400686815006801c00c4940a803400e00629e0e603b01b80d0067023009ae20e603b01b80d0067023009a5e0e603b01b80d0067023009a3e0d603b01780b0057023005a8209c02e00f004001d00d00322209c02e00f004001d00d00323e09c02e00f004001d00d0032c209c02e00f004001d00d00322209802c00e004001900b00223e09802c00e004001900b0022c209802c00e004001900b00229e08a02500a803400e006002e2208a02500a803400e006002e3e08a02500a803400e006002e5e086023009802c00e004001e3e086023009802c00e004001fb51d040e5da0e7e072e86072e8470307503900d4064e8470307303900cc064e80717073019bb483f81f007e03c76b07f01fb8b1bb41c8064ba45a9051008ae8169c144022b5057f04e0072d302700396a0afe09800c5a604c00639f1c5f771b141ac056dd86c5d3867306401232f8330099a70cbfa68ce7978c420b601b62305d00eb2f188f2f188417403ace4621,0x104e10040fba0f710f280ede0e950e4c0e100dd40d980d5c0d200ce40ca80c6c0c300bf40b850b300af30ab60a5209ee098a092608c2085e07fa0796073206ce066a060605a2053e04da04760451042c041403c8037c034a030b02e602b402820250021e01f901c701a2018a01580140010e00e900d100b900870062004a00180000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x29806c02e014009a04a0224b80dc03e01780a804c00e9d01e807c03c01d80a80351e02f00f804001f00d003a20050018008002200e0044400600200088038018008a401a00b005002481180894803401600a004902300223c05e01f008003e01600758010006102f01700a0020b002000c205e02e01600416004001840bc0580280082c006102f01700b00500105300d805c028013409400ca601700a004d02501100191002800c00400110070032c008003081700b00500104d80ec03e01c00dc04c0169b01d807c037019009802dfe0fa07b03c41dc0e1fd07883841bc0d8066fb03781b00d7063025bb81bc0d0067832818d940aa04d023811808bfa07703b01d60ca0556f028013e09a04b023a1804c00e004001a00a8003fc1f40f6077037bfc1f40f6077037817df80c005e82e816809cfc05e82e81680ac04e7f030017e0ba05b02bb001620ae05602a0121e00d10670330190090ec06803341940c40464900c803401600a004bd00d00648318188088ee06f034019e0c6045f602f01600ad0550232b013809004682280198c0a604b0238110087c805402601200890047c03a41cc0e406402a3c01c00d10670320121d00d80680324188088ec06e034019a0ca0467603701a00cd0620233901680ac0540294145c00d10670330190090cc056027012008d0067803801a20ce0660242000f907a03a01b00b8f607703a01ce0c60537e03b41d40e406602b37817c0a004f826812dec0be05c02dc14c096e805c02c01520a60447b02f816e0b2053025b601700a004c82581110007083781b80d80504001c20de06c0340141f20f607a03a01b00b88003e41ec0f407402e2000fd07d03b01b80bc,0x135212fb12a4124d11f6119f114810f1109a10430fec0f950f3e0ee70e900e390de20d8b0d340cdd0c940c4b0c020bb90b700b270ade0a940a4a0a0109b8096f092608dd0894084b080107b8076f072606dd0694064b060205b90570052704de0495044c040303ba0370032702de0295024c020301ba0171012700dd0094004a0000) else (0x2d30157a086942000ff07d83b81c80e106782fc16e07c03c6942000ff07d83b81c80e1067832416e0a1ff07d83b81c80e106c834019e0c90516941fe0fa07b83901c20d9067828411e084e820fc03e74107c01e34a07203501980c802c0146942800fc06002d810003e01800b4041740a104f026c11f2006e02800f806002f016808002200e005d5404581b80bc04f026812406e02600f80230012005002680f8076038016808002200ec004c02000b003c01c00c004001900b0022aa03a80f406c035813c09a03e01780a804d4e06701c80dc05e02a013c09a049011003b4a10007f83dc1dc09003e01e00c0010dc04601f00c005e02600b00380100078003841bc0d005a028010804c0247203401680b0052828012208e0426941e20e405f02d015e0a20470212000ff07e83d81dc0de06c031812da506f02f81440a004f82381097804001e40ec06803080dc0330007083781a00c905a0280109fe0e105b82d014409f0470213fc16e0b4051027c12208e04274238182d014a084035019805b0007883b819a0c905802880e14803c81a00ae05002781240117007802000e206e02680b4023a507082f814409f0488212000ff077039016e0a204fc001fe0ee07202ec14409ff505b02d01660a503a80978417c0b404f826812c084f107202d01620af0528213e41c20de0680304168084ff078838419e0a00470182800c003e80f80700300107e83341820a004e8268119ec0ee07383181620a9052f883901680b105282441090007f83e41780b70500102000be05e02a414a0a00207883901820b40588294109fe0ee07603ac19a0bb045c001f20f607883841920b89401a007003001480980111002800c002200e0060022800c004000f807003001050018008001f00f0060020a0030010003e01e00e004140060020007c03c01c00c2f808003e81e80d805c01e50018003e01e00e00600209700f806002f015009801d2e03700f806002f015003a5c06e01f00c005e02a0134b00d803c01800b405400c9701b807c030017809801d4e03701780a004f023003a9c06e028013c0940460075380dc05e028013c09400e,0x185e1846179f17141697160c15e715c2156b14ed14b11427139a1310128611f9116e10f0107410030f930f220eb10e4d0de90d850d220cbf0c590bf50b910b2d0ad60a7f0a2809d2097c092608d0087a082307cd0777072106ca0673061d05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)) else (if page < 13 then (0x6942000e106f03441920c105e82dc15209fd283fc1c20c104f8247110694082031017cbc1d408103e81e80ea06e035816c07c03b0156941c80c10588247f81ee0c705b7403901b00c90630223fc1e00e4070830415009f047e941fe0fd07a83041780bb05c82a813e0758002f81700ad0528280081b30d283e01ea0e4d9869425c0e403700f806002f014803b4a12e07202e80dc03e01800bc05200ed285801f80f804f024010006102800432f96982f014c0a404001c20de068828010007903a01b00d0054028013c088021ba21a501600a2f808003e81b00aa03cbe02000fa06c02f816c0790007f83041760b00568280081a508003841bc0c90500247110694058028d282400580280085c01f00f004001f40e206e02800c0051fe0fd06082ec1520a505001034e838019c071028e941fe0e4070834019e0c1b5009e04801840420108003fc1f20e406782f8145a508003fc1c80cf06082cfc01800ae04781c6c008003e81840b6050010007fc01800ae04781c405fd0434a10007f83901c209f03e01e00c155029c067028013c05e02b013803aaa053825c06e035814009e03e01800bc01d55025c128034010407c03b01b80c005e029008803b5881840be054027da82aa8240082021e847032aa04b81c806e03200f806002f014803aaa06cc25c0ac03700f806002f01600a401d74034a08f02080874a0ff07e83e41dc0e406f02fba01c5c0d4066d284001c20de04881c40a204fe0617007802000f2071037014006002dd906941fa0f9d28380120041010f4107a81f00f0075b4c09002080874a09e0480104043c0caa812f07803900e206e028013c09a04901c00c005e02900774038b81bc09e02fe065540d284b810807103700f806002f016803b58817c0a804f00fc001f20e106f03401680a00426940e75502580ce03701b00d6050027813409203e01e00c005e02d0074001fa0e106f03401680a00424001fa0e106f0334140091c465a60a003fc1800bf057020006002e01680831184b81fe0bf037019006002f016808801d0007083781680a004201c40a204fd2838013c041010dd00d28278082021,0x185317c8177e173f16a7166a163b15f2158f150414ad147013f2137412f611f411c21178112110bd106610340ff70f790f160ed70e800e340ddd0d860d4a0ce60c9d0c1d0baa0b1d0a760a3709f8095e08d10892082e07fc0798071806e806ab066c063a05fd052f04f00456041703b3039d02cf026b0214017a00ed007c003f0000) else (if page < 14 then (0x3c01c80e106802fc13e081d283901a00cf0608246e884b81e00e406082fc0dc03001780a401dfc0f0072034419c0c004882040fc03e01800bc053a506702b813c00fb501100280134060029010004401dda434a14007f030010007e01f00c0052020fe07803841a00cd064830015209f048f203781a00cf05782965806c01d80c005a02a00e8047c0180091047ec82e00f0068824410006e030014006002dd28394058028d282b805c02c01474038b85c01e008003c81b80a0030016e9c0b803c01a209104001b80c005001800b72f85c01e00e106f028010007c037014006002de061b20b803c010006e02800c005bc5c2e00fe078034412208003f01b80a0030016eb102d01580a9a506f033c17c0a004feee36281680ada507203401820910476c834a0ba059f4038b869429c12e037014009e03e01800bc01de00e006882b8122080037018007c0280077802b8120031d284001bc0a003e81c40dc06d034814009e02f014004401dac01e00ce04801474a0e105f027c11da5077039017c0b0057823b1103c015c031017e220d28197b81c80de068033c14a08ee060f007503900da02dce017807c01f7441e0041018e941c80e10678304123a507e83841bc0d0060dc01f80f8078033010006e02800c005a028d284001820be05982c01520a0d282b80b40560177802b8082031e806ed0d284b81c806e01f00c005e02d00756a057024003e00fcbc1a505d010407a028ad40ce048007c01f0007e83e81d80e106682f38185c01e00c805602000f206e02800c3c00e188834a11002800c00400110076941bc0be04f82474a0ff07202f815e091b001f40c205e02c01400413603b00f807003700f802400fa507f830413e091bc058010007e03c81c80c205f02a014009c04901c00a404001ee807170d284b82500e405d012407c03b01c00c005e029013003ba01c5c34a12e07202e809e03e01800bc053d00e2e1b30d284b81c804f01f00c005e0290075a60880140060029010004401dd00e2e55409704b009a03e01e00dc06002f01680a801dd00e2e554097013c07c03001780b6d30184082021,0x181e17c8177e16f1164d1610159d15101493144a13e613b7132c12fc12bf123f11b2111810a5100b0fd90f8f0f5d0f130ee30e490dbf0d900cd10c920c550bfe0bbf0b9a0b440af80ac90a970a4d0a030978091408d708a8081b07dc0790075106fa067a066505ff05c20578052104bd048003b402e6025901bf015900a500320000) else (0x3661a507f83e41c80c1056827ed302400c2021f0072030415009104065f07e03300e206dc441a5057013c01fe0061017807c01f88c34a12e072030417e06e01800bc05200ea783c010006e02800f806002f01600a001de0020ee06f033c19a0a5048823b11955036611e02f015007c02000f803b4a0ff07c83841a00a0e846b12aa05381ca06e02f01500a004f0076942000f906082f81660b00506220d2839650068024810406e0300148098023a5057013c096047017005fa11ac42000ff07e83d81dc0e405f01900a804f025d6a067024005e00fff0780338182090028f41311869425c10007f83901c20c105b02a413e06e01f00c005e0280076942000ff07203841bc0be05e82d81580a004e00ec06fa503300ec06e02f01580a3a083fc1e00e4060827c102061e8470335883fc1f20f7072037c0c8054027811f1186cc0740368003c01d00e407083781b00d1067031814009004474131186942000ff07203841820be05480e806dac434a14e08f01b80a805002780f804001f0076cc34a10007f83e41c80c1056827f58997c34a14e067033019006e02a007c01dd041fe0f00720304122081030e941fe0e4067830415fe00e406702b80dfa507f833c18209fd6206102f815003fb20b803c015c080037014006002e0147170b804041fe0f006082000dc05001800a34a0ff06082f813e08eff07803901c20c105f02a013ffe0f0072038419c0c105f02dc1580a904f8240021a507f830415c04f007c041fe0f507203041697441e00e4037813f4a0ff07203841820afe0612e07801b407c03701800bc05b888aa81a5088014006002f01000474a0ff05d827c123ac4aa811e02f015007c037010007c01d5a815c090027803f8185c01fe0f007703901bc0be04001b80a0030016f030b804041fe0f007202000dc05001800a74a0ff07a839015c091030012005df80f007203200f806a03481934a0cc06002b8150090040014007c03001700b004000ef004801040637e0b4c1a50a0030010003e01b80c00417441e00e405701befc06942800c005d02d810003e0180083661a507e03d41c9a507f83f41dc0e4070833c13e08eff07e83ec1c80cf063828be01ee0c705b6942000ff077039016609f,0x196218fe18cc18831844180517c9173c16b1169c164615c6157c14ef148b146613f5139e12f712b8126f118710d5107e10180f7e0f4c0ea70e0d0d730d020c750c0f0bc50b890b4c0b0d0a8f0a0209b8095508b10867081d07de0794072106ae067105f105b2050b047e040d03aa02f802c90249020a018a014d00dc008600570000)))) else (if page < 17 then (if page < 16 then (0x15f8220090043814009a03001780832f18843660ba05b4001fe0fd07b03b81d60ded625540a701b80bc054028013c09200ed620ee06f034019e0cc064828811e08403c81840b2054f1077037819e0c905102381090007f83e41d00d7054826758850410006e03081500a004f010003ba11c5caa80e5037014009203e01800bc05a020008ff83c41c80e105f02d01660a2d2827803dfe0f107403901c20d005802880e1d08e0655409702d014a08403700f806002f016803ae88694082031017f42381974434a0e404201bc09e02fd283c41c80cf05f02bc1440848003c41c80cf06682c01440840385d10d280c405e0118003d41e20ee07203401820b40528288108070ba21a5032f42381974434a0e707202100d50007f83c41ce0e406802f81600af0528288108070fd07083781b00cd06082834e86941ea0f0072037818209e028e942000ff07c03d01e20e9073039017c0b005101034a0ff078839019e0c105f028ae88694082031008c001e20ee072038419a0b005102100e1e20ee06783341920c7051023c109a6c1fc0ae05401f80de04ffc06601c40da02dfc07d83b41ae0baf0072024410006e014dfb0d2c7c1ae07a02f01700b604a00d6b106b81680a9b307f83e01dc0e606f035817c0bbd6065826f5813e09d04df5835819e0cbfd07083741adc20dd06b0337741ac0cbfb06e835be81bc0dc06b0328135ae0ba04e026c115d40d7066032c115d40d7067032c115ac0cf066832ff01ba0d70660273fc1fa0fb06b7e03ec1d40d705d7d8358197e00e407002a0100029f0072038015c06f020d8010006102f01540a155029c09e03701780aa0500278134092022ff072038419e0a5048823bc01820a80405d107803901c20c10378193c01c009e04869415c09e04800bc01fa507f83901c20cf06082fb4a12e03700f807603701800bc05000e,0x152d14ba147b142413a412f0128d123611b6110f10ac108910190f720f330ec00e5c0deb0dac0d140cef0c890be40b8e0b1b0a760a1209d3095508e5088c0850081407cb07b3074f071d06ac068a065b062c05fd05ce05ac058a0541050504c9048d045e042203f303b70395034c030302b9022c01d601a7014e011f00d5007e0000) else (0x4001fa0f4076038417809dba21a5072e220d986942000ff070830417dd041f80f804081c7661a508003e41c80e106082f817a0a9050027c109b30d284001f20e807203841b20c105f02f41700b704f82134a10107f038412007e037013c05e0200076220d2814007c02f01500980400110076b12d415fc0c205d026807c02f10028013405e02d010004401dc00cc06402400a3a507282b805dd08d625540a701b80c8054028013c03e00e8003c41dc0ec07003381980b004801c2aa06942c20e403701900bc055028013c04001faa811e02f012c08e03e010007c01dac4aa81a50a701b80c805e02a014009e01c00c003b2f96a0afe16006602000c205e0280134041a70b4c1a50b0033019008003081780a00208003c41dc0e406682c014a0910386942000ee07202440c2051027ff83f41ec0f107703781ad97c1c00cc02e815b1102b814402ec440ae05100b80450007f83f01ec0ee07503781af0007f83d81dc0de05decc2000ff07e03b81d40de06b82df4e033014404cd906941cbe20ee06f033c19a0c9052d8012008003701840a003e010007c02000ed6208003901b80c2054028013c07c022010007c01d5ac1680a20116220510240021a502880e806dfa0f807b03d41e20e1068033c1900c005b82d01640a504781c2000f907b03c41da0e4067833416e0b405902c414a0a1047c001f60f907883b81d80e406803341880b405882940e1ee0f107203781b00d0067832416c0a20440213fc17e09001d00d8021fe0f707a83c41da0e406682d0145a507883901a009f048f4238183900de06402780bf8b83f81c80b405702880e406f032013c045c5c1fc0ae03f01c80de04f8003d41c80e106802d013e0848003fc1e20eb07483901c20d006782c415a0a5051023c10207d02080da000ff07e03c41dc0eb07483901c20cf06382c415a0a5047c001fe0f107203781a00cf06302c014408403f01c311169834a14006002000fa03e01800834a0ff078839019e0c1059e220d280c405e011d9869425c0e403700f805e029008803b660fe03f00e806da507883901a009f048823b4a0cf06082cc13f0007f83c41c80b7051027f5896982c008003081780a80500268083c41c80de06782941440910426802d01600a9051027c12388818003400e00631115fc1440340117883901bc0cf066828811c084,0x1aa31a4c1a2719c1198218dd181e1793171316ad1649160d15dd155014d2143813c5131e129112041193112f10d9109a106810290fc50f7b0f0a0ed80eb50e5f0dd40d2d0cfb0cc90c990bce0b0f0a5d09c6097d090d08c3086a07dd07840720063a057b04d6045603ff03c00342030502ae0271021a019a013700e100a200630000)) else (if page < 18 then (0x2000f907b03a0132089d28278120061010e5f0b003801980c804001780a0020d621a508f02e80bc054010007c01dac434a11e05b01780a802000f803b4a11e05d02d812005e010007c02000ed284400a80500268124060020008803b1106941900c0048023810207903a814009a04901d80dc01da741e20e4052827c11c06102880474a14006002e816c08003a80c00417443641a50b803c010006e02800c3641a508003c41dc0d00586c834a0ff07883b81c20bed9069413c08003081780a0041010004401dac423c05e02e81640a803e010007c01da501fda62aa04400a0041016808002200ed283c41c80cd04f82472f85c01f00f00708378158080037014006002d0146cc34a10107f83c019c0c105702400c2050d906942000ff05f024008002ed284001fe0f9074030417c0bd05d82c815209fd906942000ff070830417c0bd05b027c121fa0bc05b828013e09d04b823c119b20d284001fe0c105f02f416e0a9050027f641a508003fc1f20c105f02f41700b70536941c00b602080d8043b30d284001fe0fa074030417c0bd05c02a413fac4aa81a50a701b80c2054028013c05a00edda1b30d284001f00e005f02c415009f0300102d3069419c0c105882b8150090030803ad306942200e502800c00400110076942000c105f02cc1600ae04fc001fe0f107202ec14409fd626230d283fc1c80c105f81780a004f017808003e0110076b10d284001fe0f107202b812007d030813c02197c2000f107703901600a503801840a204fd626232aa06942000ff07e83c41dc0e405782000c205e02a00f804001f0076b10d284001e20ee072030013c090037018409e03e0086b12aa069423c0ce04f02400bc054028813c07c020b002000c205e02a80834a16007f83e01ea0ce06602d814009f04702000c20500270124041c0cc445540d284b81c806e03200f806002f0076b031106941e209f017803f1106941820be04f81f80c202f0106941fe0f1072030413fbb8d8a06102f813f4a12e07202e80dc03e01d80dc06002f0076220d282e80dc05001f00ec06e02f010004401da508003901820be0580288140084d986941f80f805a028813c08003c818409e0410100047e01c00ce04081380830007f83c41c80cf057828a000ff07703901bc0be05a02cc145e20ee072038419e0a50476941fe0f807a837817c0b80548280103a508003fc1f00f506f02f81700a9050027f4a10007f83d41820be05b02c415a09fd284001fe0f5077037817c0b9d283fc1e20c105f02c015c081cbe5a808803c41a2030014808002200ed625a808f01780a803e01d808003e00ed986941e20c105f02c0103a5070830417c081,0x1e521e081dcb1d581ce51c721bf41b761ab51a4219d1195e190718b0182517a5178f171c16d2162b15a0153c14a4141913a9131e1293124911b11124108a100a0f970f330edc0e1b0d810cf40bff0b4b0aa40a5a098108e7088e081b07d107920707066d05fc054a050104aa043903e3036502da025c01f8019401140094003d0000) else (if page < 19 then (0x3a086941fe0f5078839015c09f04081d40c2041d2839417e09f03f69417c09f04701f80c388c3661a50a003fc1dc0ec07403781800be05802b01500300106942800c004802000fa030010004358969834a14006002b812007d030814009e020008f41311974434a14007f839018009f04001f4040011d625a60b002000fa061028013c041fe0fd07883901bc0be0517032d3155034a17c09704b01da0e4066830010007d03c81bc0c806102880c005e02d01000474a10007f83c41d00e4068033417c09fd283fc1e20e406702f815c09f040818409d69834a11107f030012007e030814009a03c01800bc0520110076220d283f81a20cf06001f80de061028013409202f0140080023d00c441b30d282b80dc05001000478b869429c12e07f02b80fc05002780c005e00ed282bc13e07ed284401ca050020808002200ed284001fe0e5070830415c09fd283fc1e20e5070834013fa507f82cc13e091d621b30d284780bc054010007c01db30d284b81c806e02080bc05200ed906941fda5072038019c0cc06402b80dc06403001780a804f01800bf4a0f1072033c182091aa81a50a701b80c805e02a014009e02f01600a32f83c01c80e004f82440a3a5072038419e0a904f82472f069428012c06002e810006c030015006002f014008403c010e8070835c1a00c906202229806c02f816c0a004d0066941e20e4070827c123b20d283c418008002f00b8052011d606220d284bc1c80ce06603201740b6037014006002f01080474a0ce06603200a2011e006702b81200510174400a203001780b4056028012808002e01100769425c06e032014406002f016805c01dc0cc441a507f02b80a0020008eb00d283c41c809f0308144023e20e4068033c14a09fd906941e20ee0680306aa069425c0f004001b80a003001780b4023c0c3641a507802000dc06101780b4023e00e405702000dc029d906941e009004001b8058010d2853c1e20ae04f024009e04001000434a12e058827812004f00869425c09003700c005e01000769429e0f1066030417e0bc058027812006e027812406e02f01480840219cc1980c8048014409fa7034a14e06603200dc05e02a013c01dfc0ac04801f806202fd284001fa0f107703b41d00e106f03201820bf05802b815209ed284001c20cf06682825c07103700f805e02d015003b641a5057e603000fa06102e80d0031ec0de06c031814009f04e825811dc5c1fc0f0072033815009104001f80e5a503e01d40c205902480736283f81c00ce039017f4a0fe07003000fc021,0x1d021c681c2b1be11b131aa219fb195418e1188b176216e41659158b14bd144a13b01380131c12b81261122411b11140111d105e10140f7a0f210eca0dfc0da60d4f0d050c940bc60b7c0b330a9b0a1d09b70951090808be083107b1076807040686062f05cb04e50499041903d0030402ba0256023301dd016d00ed0096004a0000) else (0x1dace826b134e988c34a0f107202fc14a09f04802380fc06102800c0040011,0xf50000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1217 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4127 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank) i else 0x8000000000200000000000000000000000000000000000200002000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000002001000000000800000208001400040000002000100000001000100020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4128 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4128 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4128 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4128 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4128 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4128 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4128 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4128 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4128 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4128 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4128 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4128 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4128 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4128 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4128 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4128 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4128 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4128 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4128 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 1, refAt (1216+i.val)<4128 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1217) : refAt i<4128 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he15_17 : i<1088
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · have h := seedPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
      · by_cases he17_18 : i<1152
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4128, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1217) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4128, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1217
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd0040c02040287083b00a1c20440287080900a1c0afc0287046900a1c10440287082903f84020605be008181ac80206078a0081817080206073e008184018020608b2008183b78020611de07228031c257c00c7097b0031c25f400c7076f0031c0ccc00c704170031c0cd400c703fd0031c184400c704b50031c129c00c701f90031c110c00c701ff0031c0ef400c701fd0031c113400c702e30031c114400c704530031c25fc00c703610031c0fe400c702c70031c0b8400c7039f0031c0e0c00c704850031c119400c704870031c260400c700630040c23b40103013d0040c0204028702e500a1c23740287081100a1c20240287023100a1c0afc0287046900a1c18dc11f5008184bd802060c220081819980206082e0081819a8020607fa0081825a80206094e008180fe8020603f2008184af8020612fa008183b7802060886008180ff80206077a008182268020605c6008182288020608a6008184bf80206090a0081823280206090e008184c08020600c6008184768020601aa0081809e8020605be008181b68020606c20081817080206073e008181ea8020607f2008181c180206033a0081815f8020602860081846e80206101200818040808160c6e046880a1c25ec0287061100a1c0ccc0287041700a1c0cd4028703fd00a1c12d4028704a700a1c07fc0287046500a1c07e40287044300a1c25f4028703f900a1c1dbc028702e100a1c0e7c028703d500a1c0ef4028701fd00a1c1134028702e300a1c11440287045300a1c257c0287097f00a1c12140287048700a1c26040287006300a1c23b4028702df00a1c0db4028700d500a1c0674028702bf00a1c050c040b00a90102c013c040b00d10102c04f4040b01890102c0d84040b04350102c0a84040b03590102c1ef4040b04790102c128c040b04b10102c20f4040b03830102c1174040b045f0102c11cc040b04a10102c0a74040b08290102c11a4040b08010102c1fd4040b048f0102c0204040b04670102c1a3c040b02ef0102c1884040b06250102c04b4040b055f0102c0b04040b03630102c049c040b046d0102c126c040b02690102c06f4040b084d0102c1554040b03a50102c081405af04ad016bc115c05af014b016bc001c0b3d029d830880a760962029d816f80a7606b2029d817080a76073e029d81de80a76107a029d81c180a7611c2029d82c380a760b16029d83ad80a760682029d803b80a760fea029d81f080a760fae029d823380a76000e029d825680a760296059e80cec1844033b04b100cec0b7c033b035900cec0b84033b039f00cec0ef4033b083d00cec2384033b06bd00cec2044033b02e900cec1d6c033b082904504050e01a60143806a8050e027a014380c48050e05be014381b68050e06c2014381998050e082e0143819a8050e0ede014383088050e0962014381ac8050e05c2014381cf8050e077a0143841e8050e0706014380a18067611ba019d84008067605d2019d83ad80676105207f080a1c0d840287044300a1c0ccc0287041700a1c0cd40287076f00a1c0b7c0287035900a1c0b840287039f00a1c1ef40287047900a1c128c028703bd00a1c20f40287038300a1c123c0287008100a1c18dc0287046900a1c2024028707f500a1c11740287045f00a1c19540287046700a1c02ec0287006b00a1c04fc0287014300cec1624033b001500cec006c033b03e100cec127c033b03cf00cec007c033b038f00cec049c033b000500cec02ac0bc9014381fe8050e0c22014382588050e05c2014381c18050e077a014380b28050e02be014383108050e0b92014380568050e02f60418809fc1844027f04b1009fc0b84027f0383009fc2384027f03bd009fc1f9c027f058b009fc015c027f0059009fc0f84027f05c9009fc0cec027f015f02c440206091e008183b780206058e0081816f8020606b20081817080206073e008183de8020608f2008182518020610ba0081847d8020608ba008181188204200c7076f0031c0ccc00c704170031c0cd400c703fd0031c110c00c704510031c114c00c7097f0031c0b7c00c7036d0031c0d8400c703bd0031c10d400c702e10031c0e7c00c703d50031c0fe400c706110031c12c400c703830031c0d6400c702af0031c23a400c702bf0031c018c010307e50040c0264010300950040c1284010306550040c11cc010308dd0040c2024010304590040c123c010304690040c18dc010308290040c202c0103014304a54018e077a006383b78018e08a20063821a8018e05c2006381cf8018e07aa006381578018e11d20063815f8018e06660063820b8018e066a006381fe8018e0886006382298018e12fe006381b08018e07f2006381638018e07060063816f8018e06b2006384708018e078a0063823f8018e05ca0063823a8018e08820063846e8018e1012006381188018e0942006382478018e08d2006382338018e0c6e006384058018e03160063809e8018e027e006380408018e0152006380318067600c2019d82cb80676017e019d805e806760bea019d831080676093a019d820d80676120a019d8312806760ba2019d81c7806760ae2019d81698067609ca019d8260806760572019d814c824220103019d0040c05040103013d0040c0b840103039f0040c0b7c010303590040c0ef4010303c50040c11fc010304750040c1284010304530040c1144010304430040c1dbc010302c70040c2384010306e50040c0bd4010300bb0040c01fc01030081014ec165c053b00ad014ec02ac053b05f3014ec1884053b041b014ec1264053b090b014ec1894053b0251014ec0a7c053b0593014ec1594053b07f3014ec1384053b04c7014ec0b5c053b02bb014ec0a740f4d098184bd826060c220981819982606082e0981819a8260607fa0981825a82606094e098180fc826060886098184af8260613020983804e8260e013e0983805081b92130302e104c0c25ec1303097d04c0c1dbc130308ef04c0c0a5c1303061104c0c0ccc1303041704c0c0cd4130303fd04c0c26040969) (ReplayFast.packedGroup 4 0x103048d0040c12140103067b0040c0f440103019b0040c03540103013d0040c0ef4010303c50040c118c010304810040c1dbc010308110040c08c4010304910040c0afc010302e10040c0e7c010308dd0040c211c010302210040c0e0c010305ab0040c11040103048b0040c0b7c010303590040c11f4010304750040c1284010305ff0040c116c010308030040c1164010306bf0040c0b1c010306110040c216c010309030040c07fc010301fd0040c0f54010304890040c1ff4010304830040c1144010304350040c0204024f046b0093c22b4024f06250093c0c94024f00bf0093c04b4024f055f0093c0d8c024f012700a1c11b4028706d900a1c106c0287049900a1c09a4028701bd00a1c19740287029f00a1c21340287054900a1c1534028702cf00a1c05940287054500a1c0ee4028707a500a1c0e2c028705330230402060c22008182588020611c2008182088020611460081845080206105203348031c1dbc00c7097b0031c25f400c7095f0031c184400c704b10031c0b8400c7039f0031c0e0c00c702df0031c0d6400c708e10031c0f1400c703bd0031c0ccc00c704170031c0cd400c703fd0031c12d400c704a70031c0fe400c701ff0031c07f400c701f90031c113400c704430031c0b8c00c704510031c114c00c703610031c0db400c7097f0031c018c0103047d0040c200c0103084f0040c19ec0103070b0040c11640103))
def a0 : List (Nat × Nat) := [(49,0x1a7434a09f04701f80c2020), (64,0xd381a50a083901bc0bf04f824411c080030810405e020), (159,0x7032aa069425c12c037013407803701800bc05a02a)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4850063c121c018f04590063c114c018f047f0063c1234018f03610063c1f94018f03330063c1364018f04d70063c105c018f03350063c031c0287069d00a1c25240287079300a1c2494028708eb00a1c14e40287017300a1c05c40287061700a1c02ec0287006b00a1c1c940287013f00a1c16240287033b02a54031e091a00c781998031e082e00c7819a8031e0c2200c782588031e05c200c781cf8031e070600c784708031e102200c784048031e057e00c781188031e08d200c782338031e082200c783f18031e0c6e00c784508031e020e07f88040c0ef4010301f90040c13c4010302e304a84018e12f6006384be8018e077a006383b78018e00c60081822180206114a008182788020605c609508031c0b7c00c703590031c0f1400c702e10031c0e7c00c700630040c1234010304850040c200c010304590040c257c0103084f0040c0204018f045d0063c0f9c018f08170063c1844018f06bf0063c25ec018f097d0063c0ef4018f04630063c1204018f048b0063c11f4018f04750063c1284018f05ff0063c116c018f04930063c1294018f04970063c12cc018f076f0063c0e0c018f08e10063c0f44018f01430063c2544018f04a70063c12d4018f03fd0063c0cd4018f04170063c24bc018f07230063c258c018f00690063c0234018f00cd0063c0b44018f08270063c0c9c018f03f70063c24b4018f08010063c1fd4018f08470063c1244018f09650063c1bcc018f09670063c06bc018f00c700cec12a4033b019d00dec0ad4037b081300dec013c037b087100dec1d84037b037d00dec052c0c55019d8168806760c22019d825380676096a019d84a88067605c6019d8170806760706019d8470806760a82019d8188806760d1a019d80f08067603be019d81ba8067600a2019d82558067608ae019d812480676040e051680a1c0f44028702df00a1c0d64028703c500a1c0b840287039f00a1c018c0287048d00a1c12140287080300a1c11640287095f00a1c213c0287008100a1c1174028703e700a1c205c028706bf00a1c25ec0287097d00a1c0ef40287046300a1c12040287048b00a1c11f40287047500a1c1284028705ff00a1c116c0287049300a1c12940287076f00a1c0e0c028708e100a1c0fe4028701ff00a1c07f4028703d500a1c1224028707fd00a1c120c0287045100a1c114c0287012700a1c1c8c0287010900a1c01a40287008700a1c0234028700cd00a1c2004028707f500a1c1c2c0287084700a1c12440287097f00a1c050c033b004f00cec02a40d19014381de8050e078a014382318050e09060143816f8050e06b2014381708050e073e014382428050e10060143822c8050e11c20143832b8050e0d4a0143803581a12024f03bd0093c1dbc024f048d0093c0f14024f04630093c1ff4024f04510093c10d4024f04530093c120c024f04890093c0b84024f039f0093c0f54024f03d10093c0b7c024f03590093c1214024f08030093c1164024f084f0093c0f9c024f08170093c11f4024f04030093c1204024f03830093c2384024f02bf0093c0474024f011f0093c24bc024f08e90093c211c024f04910093c105c024f03350093c0ff4024f097f0093c23b4024f00d50093c0344024f012700a1c0994028701db00a1c10340287082d00a1c14840287046100a1c16b40287006b00a1c080c0287058f00a1c015c08ad012781f38049e0596012780e98049e0c72041e8084c07fc021303bd0084c0f14021304630084c07f4021307fd0084c114c021304510084c120c021304890084c0f44021302df0084c0d64021302e10084c0e7c021304850084c200c021304590084c257c0213084f0084c0f9c021308170084c1afc0213097d0084c12040213048b0084c11f4021304750084c1284021305ff0084c116c021304930084c12940213076f0084c0b1c021308e10084c1c8c0213089f0084c03340213070b0084c06a40213097f0084c1864024d0081803180206091a00818242802060d7e008184bd8020612fa008181de80206078a00818231802060902008182458020605c2008181cf8020605be008181ac8020608fa0081823a802060942008182ff8020608b60081824980206094a008184018020608b2008184af80206109e008183b780206058e008184708020611ba008184088020604620081811080206021200818221802060cf6008180408050e025a014380ff8050e03fa014382448050e0e16014383fe8050e0906014380d78050e0352014382288050e08a6014380938050e0c42014382088050e07fa0143830c8050e066a014384508050e1146014380838245a025b02e10096c0e7c025b02df0096c0d64025b048d0096c1214025b084f0096c19ec025b06bf0096c0ef4025b03c50096c118c025b04810096c122c025b047d0096c11d4025b04a10096c17fc025b045b0096c124c025b04a50096c200c025b04590096c2384025b06110096c2544025b04a70096c0c9c025b09030096c2094025b04b50096c1044025b09170096c041c025b09530096c1aa40cad010981de804260d22010982788042605c609508040c04f40103076f0040c25ec0103097d0040c2044010302bf0040c0884010302310040c2374010302e10040c0e7c010302df0040c0d64010303bd0040c0f14010300630040c1234010304850040c11f4010304750040c12840103095f0040c213c010301090040c216c010302c500404042605c2010981cf8042612be0109816f8042606b20109824280426109e0109833d804260212012d806a804b60d7e012d84be804b6077a012d81e2804b608c6012d8240804b60916012d823e804b608ea012d8250804b60bfe012d822d804b60926012d8252804b61006012d822c804b6058e012d8470804b60352012d8093804b60822012d84b0804b603fe012d80fe804b60912012d83fe804b60906012d8450804b608a2012d8229804b612fe06188093c0ef4024f03c50093c118c024f03270093c2264024f03250093c07fc024f01fd0093c1ff40c49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1170025c11a4024d0049816f80126077a004982268012605c6004982298012606da00498228801260ede004981e8801260c22004982588012611c2004982428012608ca0049824380126091a004981998012608d20049820b80126066a004981fe801261052004984bf8012611420049806a823b2008702c70021c257c008702df0021c0d64008702e10021c0e7c008707bd0021c11e4008704a30021c0e0c008708e10021c0f14008703bd0021c25ec0087097d0021c018c008700810021c110c008709010021c188c0087004d0021c1a04008700490021c010c0097004b0063c0fe4018f01ff0063c07f4018f09570063c1284018f08050063c0f3c018f08cb0063c0b8c018f04750063c1f64018f) (ReplayFast.packedGroup 2 0x13605be004d81de80136089a004d81718013608a6004d81b680136078a004d8231801360902004d82458013606c2004d822d801360926004d82528013608a2004d83b78013607a2004d847080136011a004d8066801360206004d84768013612fe004d830c81b3a0097))))
def a1 : List (Nat × Nat) := [(33,0x1a504f82380fc061), (36,0x188c34a0ff07203381740b6057027c0c204101800bc04000e), (37,0x1a507f839019c0ba05b02b813e0610288104040011), (38,0xd284441fe0e405d02d815c09f030814009e04101800bc04000e), (64,0xd2830417e09f), (132,0x32f06941fe0ce05f827c0fc0610280104040011), (150,0x1a7034a0fe072038019c0cc06402b80fc041)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5181de8014612de005180288018e090a006382468018e0666006382348018e082e0063819a8018e07fa006382fa8018e00c6008b80458025609420095823a802560fc6047e8045c06a4011701170045c0b1c011706230045c0f44011709710045c04f412e9006380d48018e090a006382468018e06660063820b8018e066a006381fe8018e022e006381638018e0c46006381e88018e05c2006381cf8018e05be006381ac8018e00c6008b82508022e12e6008b809e8022e0fe2008b81ad8022e06ba055e8031c06a400c701170031c0b1c00c706230031c0f4400c705ff0031c1fc412e90051817080146073e0051816380146070600518203801460c46005183b78014607f2005184b78014607f60051814a80146077a005181e28014608c6005182408014609160051816f8014606b20051835f8014608fa005184278014608ea00518250801460bfe0051822d801460926005182528014600c6005184b48014608d20051816f8014606b2005181e28014605c2005181cf8014610060051822c801460cf60051816380146070600518203801460c460051847080146077a0051823e8014608ea005182508014607a2005181fd801460ede005181fc8014612de0051814a801460d7e0051823180146090200518245801460bfe0051822d801460926005182528014600c60051819280146103600518066801460e460051808f80146023a0051815f80146108e005182488014600a2008b82288022e086a008b81f48022e049e096a8028c0ef400a303c50028c118c00a304810028c0b7c00a303590028c0b8400a3039f0028c200c00a304590028c19ec00a308e10028c11f400a304750028c128400a303d10028c1dbc00a3096f0028c0a5400a306bf0028c122c00a305ff0028c116c00a304930028c129400a300630028c0c9400a3081b0028c033400a307230028c047c00a304910028c047400a308470028c035400a3046b0028c105c00a303350028c22ac00a300d10028c0f5400a306110028c12c400a303830028c0b8c00a308950028c09fc00a303230028c025400a300af0028c031c00a302b50028c113400a300010028c163c00a302a50028c0dd400a300510045c12b4011704570045c092c0117026f0045c0e240a2d000180458000606fa0001803a80006095e000181f080006074a000180008034e095a00d380a48167a018f076f0063c0b84018f03bd0063c0e7c018f02a70063c1484018f025b0063c0f54018f02e30063c2254018f027f0063c0c8c018f00d50063c0624018f03c50063c118c018f04810063c122c018f046b0063c105c018f03350063c25bc018f03250063c17fc018f06110063c12c4018f03830063c2384018f030d0063c20e4018f004f0063c163c018f037d0063c12bc018f03a50063c168c018f04ad0063c1edc018f04550063c05ec018f01490063c1ee4018f033f0063c0d0c018f05d10063c04ac018f041b0063c0a7c018f00c302664025605c2009581cf8025605be009581ac80256078a009584018025608b20095833d8025611c2009581de8025608fa0095823a802560942009581e880256103600958066802560e460095808e80256108e0095824680256057e0095835f8025601aa009584558025603360095806b8025601a6009583b78025607aa009584b7802560c22009582588025607060095832b802560182009584b680256012a00c7815a8031e107200c780568031e013200c780458031e06fa00c7849a8031e0b9200c780bd8157201330611004cc12c4013302e1004cc0e0c013308e1004cc0ef40133058f004cc0dd401330057004cc1724013303e1004cc0ddc0133001102c4402560c220095825880256077a009581e28025608c6009581708025607060095847080256089a009582418025600d6009582c78025606ea009582e480256095a009581668025606ee009581bc8025604de009582c4802560b26009582a380256052600958161802560f32009583cb8149200c702e10031c0e7c00c702df0031c0d6400c703bd0031c0f1400c7047d0031c11d400c704a10031c19ec00c703d10031c238400c701170031c1a6c00c7008d0031c033400c701030031c013400c705f50031c06a41035004d8470801360c3206ce8025c0ef4009703c50025c118c009704810025c122c009702e10025c0e7c009702df0025c0d64009706110025c2544009704a70025c0cac009702f30025c0c9c009704b50025c116c009701170025c0ff4009704930025c0cd4009704170025c0ccc0097048d0025c1214009707630025c1afc009709630025c209c0949004981638012605c2004981c180126073e0049802180126080e004983118012607f6004984af80126077a004981e28012608c6004982408012609160049816f8012606b2004983088012612fa004980248012e12a2004b82538012e0656004b81798012e064e004b825a8012e08b6004b808b8012e07fa004b82498012e066a004b820b8012e0666004b82468012e090a004b835f8012e12c6004b8413812920093097d0024c0b1c009302e10024c0e0c0093039f0024c010c009304070024c188c0093076f0024c0f44009303fb0024c0a540093095f0024c0b7c009303590024c0f14009303bd0024c07fc009301fd0024c1134009302e30024c1144009304530024c0d84009300490025c21440097047f0025c102c009702e50025c24dc009703010025c1214009704750025c11640097048d0025c1284009703330025c105c009706370025c0cd4009703fd0025c25fc0097093d0025c1b940097009f0025c1824009700cd046f4012605c2004981c180126073e0049802180126080e004980248012e013a004b804c8012e012a06548024c07f4009301ff0024c25f4009302c70024c0b84009303830024c0e7c009300430024c101c009306230024c0fec009302950024c257c009302df0024c0d64009303c50024c0124009708030025c20ec0097004b0026c0424009b048d0026c11a4009b004d0031c11640e45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6381998018e10fa006383f28018e082e006384b78018e066a006381788018e0fc6006380d48018e12ee0063806a8247200a303f90028c0b1c00a302e10028c0e0c00a3039f0028c101c00a306230028c0f4400a303fb0028c0a5400a306110028c12c400a302df0028c014400c707630031c211400c703d30031c072400c703a90031c0e9c00c708690031c121400c7044f0031c108c00c7053f0031c027400c7048d0031c116400c703330031c11a400c706370031c045c00c7095d0031c033400c701030031c25e400c702d103b34014607f2005181638014605c2005181c180146073e00518203801460c46005183b78014607f60051814a801460c22005182588014605be005181ac80146078a) (ReplayFast.packedGroup 2 0x498170801260706004981cf801260086004982038012607f60049814a80126058e004984af801260c22004982588012605be004981ac8012607a200498311801260ede00498024801460096005181fc8014600a20063841d8018e08ba006381748018e05ca006382428018e08e6006382468018e0942))))
def a2 : List (Nat × Nat) := [(0,0x1d08e0655409403900f206f03200ec07003001780ac052011), (36,0x1a504f81f80c2041), (37,0xd283f819c0ae04801f80c2020), (38,0xe807170d2853825c05002780c005e00e), (76,0xe065540d284b825806f01e00dc06002f01680a802200e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5210017c1c4c005f00e90017c01a4005f00cd0017c16c4005f05910017c18fc005f03050017c0adc005f00bd0017c0604005f01830017c0964005f049d0017c106c005f07610017c1714005f05710017c0e3c005f02430017c13ec005f04c50017c0154005f06ad0017c1404005f02930017c06d4005f03e10017c09cc005f04af0017c1d7c005f002f0038c01e409790025817080096073e0025816f8009606b2002581de80096078a0025823f8009608ea002582508009608160025822c800960796002582298009606c20025820b8009608de002581418009608860025814b800960706002581f180096066a002581fe800960c22002582588009611c20025817a800960dca0025804f8009611be0025800c800960bce0025805d80096010e0025805180096019a0025815980096015a00258055800960b320025831f8009606060025820d800960932002580c980096032a0025812880096053e00258376800960842002583f9800960996002580388009600e60025847f8009608da0025805a8009607c2002582e48009605a6002580128025600b6055a8024c022c00930049004ac21a400a1008b832281a72009304430024c0a5c0093048d0024c0ccc009304170024c0cd4009303370024c1844009304b10024c0b840093039f0024c0b7c009303590024c23840093009d0024c0124011704030045c0a0c011700510045c2114011703d30045c0724011703a90045c0e9c0117087d0045c25640117044f0045c14fc011704a10045c18bc0117022d0045c1164011702630045c2304011704670045c0b440117008d0045c1fbc0117063103734014605c2005181cf80146077a005181ea801460fda005181718239a00930641034e4011e05be004781ac8011e05c2004781cf8011e077a0047841e8011e052e0047838e8011e057a004782428011e091a004781998011e082e004782378011e07ea004781c18011e07c6004781e88011e050e004780408011e12b6004782048011e1102004784528011e0e7a004783388011e124a004782d38011e009200478023801460942005183308014600c60051833f8014600a2008b829e8022e041e05088031c0b8400c703830031c0ef400c703e30031c0a1c00c700810031c0f4400c705a70031c0f5c00c7039f0031c227400c702af0031c229400c708810031c0fd400c704850031c123400c703330031c105c00c703350031c0ff400c708e10031c1d5c00c708d30031c05cc00c70877046d4014605c2005181c180146077a005181f1801460102005181cf80146050e0051844e80146039a005180e88014607a2005182d38014607ae00518452801460d3a00518157801461102005181fa80146090a00518470801460562005184678014610ea005183a68014611b6005180358014602e6090e8024c0b84009303830024c0ef4009303e30024c0a1c0093095b0024c02040093039f0024c2274009301cd0024c0744009301cf0024c072c009303d10024c169c009308a50024c1024009303f50024c235c009302e30024c21dc009308c90024c1c04009301e90024c09e4009303b50024c139c009305110024c0f240093067f0024c06ec009301c10024c0ebc009304e903a54011e08e60047822c8011e0bfe004781708011e0706004781de8011e090a004782468011e06660047820b8011e08de004781f18011e050e004780408011e07a2004782d38011e114a004783b78011e0d3a004781cf8011e113a004781578011e1102004782048011e07ea0047819a8011e07fa004784708011e0c220047816f8011e0086004783b88011e008e004980c68012602f2004980bb8012602e6004982c3801260b1a0049831d801260eae0049831e80126119e0049833f801260be20049843b8012608ce004980a68012606de004981b68012606d600498331817ca008f02e10023c0e0c008f03bd0023c0f8c008f02870023c0204008f03d10023c169c008f03d70023c2294008f069d0023c0e7c008f089d0023c0abc008f08810023c1024008f03f50023c0ff4008f016d0023c05ac008f06c90023c18fc008f05f50023c1a7c008f06510023c07c4008f067f0023c0bf4008f0755017d4010e0d3a004384948010e02e6004380b68010e02c206de8020c0b840083039f0020c0e0c008300430020c0fec008300510020c011c008304850020c1234008303330020c11a4008304170020c045c00830041019a4011e0092004782218011e0102004781708011e0706004781cf8011e0086004782038011e12be0047816f8011e06b2004781e28011e077a0047823e8011e109e0047823a8011e114e0047825081df2008300510020c0124008304430020c0204008302e10020c0e0c0083039f0020c010c008304070020c0fec008302950020c257c008302df0020c0d64008306110020c0ff4008304b50020c129c008300410023c2114008f01c90023c21f4008f02e30023c1284008f077d0023c230c008f076f0023c0a14117d004181fc8010607fa00418221801060102004181de8010605c2004181c18010607d60041816f8010606b2004181cf801060f7a0041823c801060946004181e280106114a0041834e801060ede00418365801060e7a004183a8801060efa00418023801060082006383c58018e124a006382508018e079e006383308018e08ea0063822c8018e08fe006384948018e124e006380b98018e05c60063846c8018e0776006380b58018e0e36006383578018e0b4e0063835d8018e0596006380e68018e076a08c88028c012400a304430028c0b8400a303830028c0e7c00a300430028c101c00a303fb0028c0a5400a3095f0028c0b7c00a303590028c0ef400a3083d0028c0bac00a3083b0028c0bcc00a3045d0028c0ba400a3045f0028c0b9400a304850028c11cc00a3048d0028c128400a303330028c1f6400a3087d0028c105c00a306370028c229400a303350028c1d6400a306cb0028c1ca400a303fd0028c247400a307510028c041c00a309250028c231c1295) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2970017c1c74005f06110017c1214005f048d0017c0ccc005f04170017c0cd4005f03fd0017c12d4005f04a70017c0104005f046f0017c1ef4005f04790017c128c005f04b10017c0e0c005f08e10017c011c005f04430017c022c005f02830017c0124005f097d0017c0714005f01c70017c07fc005f01fd0017c1194005f04870017c0f2c005f04510017c114c005f08230017c0d84005f036d0017c089c005f022d0017c123c005f04670017c00bc00e7009d0039c20a400e708a10039c023400e700910039c024c00e701070039c23cc00e7062f0039c18d400e700450039c00fc00e700710039c198400e700190039c02ec00e7006b0039c167400e705890039c000c00e7015f0039c0f8400e705c90039c03c400e700db02c1401c6013a0071816f801c6079600718229801c606da007181b0801c606b200718470801c60c22007181e2801c6009e007183b0801c602aa007180a5801c60c7e0071826e801c6059a0071803b801c602ba007180c78178a005f008b0017c105c005f046f0017c0ef4005f02e10017c0e0c005f02830017c0f2c005f04510017c208c005f02270017c0b7c005f04530017c0db4005f04430017c0d64005f039f0017c20f4005f02970017c1c74005f03e30017c0cd4005f03fd0017c1844005f04b10017c2384005f03c50017c11fc005f040b0017c11d4005f04590017c1284005f062f0017c0094005f02a70017c1074005f00a10017c1a1c005f000d0017c02a4005f) (ReplayFast.packedGroup 0 0x17c0b7c005f03590017c0b84005f039f0017c0ef4005f083d0017c257c005f))))
def a3 : List (Nat × Nat) := [(18,0x1ac434a0ff07883901800ae04f82580c005002680ec06e02e014008002200e), (23,0x311869413e08f03f014009e011), (32,0xd2827c0fc061), (33,0xcbe5540d283c01c20de05002000dc05001800bc05a011), (40,0x34a0ff07883901c20be), (49,0x31186941fe0e4070830416c0a904f82400dc05001780b405000e), (56,0x7412aa069425010007f83901c209f030013c09a04902080ec06e02f0148070030011), (69,0x78030015c08f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6110022c0ccc008b04170022c0cd4008b03fd0022c12d4008b04a70022c0104008b046f0022c257c008b04b10022c0b84008b039f0022c0e0c008b02df0022c0d64008b08e10022c0f14008b03bd0022c110c008b008b0022c1aac008b06c50022c1734008b097d0022c07f4008b04650022c1cf4008b04870022c0f2c008b04510022c10f4008b003f0022c2494008b00450023c1b94008f07370023c11fc008f040b0023c0b94008f00bb0023c05e4008f01750023c067c008f01710023c11d4008f04590023c1c5c008f02290023c1654008f04a10023c123c008f034d0023c02b4008f01630023c106c008f063f0023c0d54008f03510023c1594008f05930023c1624008f037f0023c0d14008f00ed0023c1724008f03e10023c1ab4008f02c90023c0514008f00db0023c016c008f017d026940116091a0045819980116082e0045823780116066a004581fe801160d3a0045822180116077a004581e58011608a20045821e80116007e004582298011606c2004583b78011607ea00458170801160706004581f1801160542004581cf8011605be004581ac80116078a00458023801160c7e0045816c80116017e0045802480116094200458475801160cc2004580228015602e2005580358015602c2005581a6801560b12005581a88103a0093076f0024c1a74009308e10024c11cc0093061f0024c1164009302290024c1044009307790024c22840093017300b64011e0796004782218011e0ede0047834e8011e05c2004781cf8011e05be004781ac8011e11c2004780568011e008a004782508011e08e60047830f8011e08b20047832c8011e0822004782338011e1142004780a78011e02e6016a8022c110c008b08e10022c23ac008b06610022c05d4008b00bb02ca400fe034e003f80d6818fa005f00250017c1844005f04850017c1234005f03330017c105c005f03350017c0ff4005f04b50017c129c005f00410017c11bc005f03f50017c0b84005f03830017c0ef4005f03e30017c257c005f02df0017c0d64005f039f0017c1ef4005f04790017c128c005f073b0017c0fec005f06d70017c110c005f05b30017c1734005f097d0017c07f4005f069d0017c1dbc005f06ab0017c1194005f03d90017c1c1c005f078d0017c121c005f06350017c187c005f06bd0017c0bc4005f02e50017c0f2c005f04a10017c0854005f01a70017c02fc005f070d0017c123c005f08eb0017c248c005f01730017c05c4005f006b009f400960c220025824280096091a0025819980096082e0025819a8009607fa0025825a80096094e002580208009608de002581fa8009605c2002581c180096077a002581f18009612be0025816f8009606b2002581cf800960f7a0025823c800960946002581e280096052e00258012800be08d2002f839d800be07f6002f836b800be0886002f82d9800be12fa002f834e800be0ede002f8388800be07b2002f8383800be0c6a002f830f800be0d7a002f82fa800be0942002f815f800be034e002f823a800be0e1a002f8492800be08fe002f802181982004b06110012c1214004b048d0012c0ccc004b04170012c0cd4004b03fd0012c12d4004b04a70012c0104004b046f0012c0fd4004b02e10012c0e0c004b03bd0012c0f8c004b00250017c0afc005f01190017c043c005f01150017c1a74005f028302ed4009605be002581ac8009605c2002581cf80096077a0025841e8009612be0025814b800960e3a0025815e800960c220025824280096091a0025819980096082e0025819a8009607fa0025825a80096094e002580208009608de002581c18009611c2002581e280096005e00258362800960b9a002584be800960102002580fe8009608ca0025822180096090e002581e58009608a20025821e80096004a003f834e800fe0ede003f8388800fe0e7a003f830f800fe0942003f823a800fe08fe003f8450800fe02e6003f8475800fe034e003f80d6818fa004b048d0012c0ccc004b04170012c11bc004b03bd0012c0f2c004b04510012c10f4004b03f50012c0b84004b03830012c0f8c004b043f0012c114c004b06c50012c0204004b04430012c07f4004b02df0012c0d64004b039f0012c20f4004b02970012c1c74004b03350012c0ff4004b08e10012c0f14004b02270012c08b4004b048f0012c119c004b003f0012c11fc004b040b0012c11d4004b04590012c1284004b061f0012c0094008b02a70022c1074008b00a10022c1a1c008b000d0022c02a4008b07130022c03a4008b00690022c0334008b05b10022c1644008b063f0022c02f4008b01550022c060c008b049d0022c106c008b07610022c15c4008b038f0022c1314008b02a50022c0154008b02b90022c14b4008b02990022c14bc08ad0025820b8009608de002583628009601020025822180096052e0025817080096073e0025816f8009606b2002581de80096078a0025823f8009608ea00258250800960c3e002582058009608b2002581e58009608a20025821e8009607ea002581c18009607c60025821f80096044e0025822980096066a002581fe8009611c20025817a800960dca002580128011607ae0045804f8011611be0045800c801160bce0045805d8011603860045807d80116010e0045806680116015a00458055801160b320045831f8011608360045824c801160326004580ca80116053e00458376801160372004582b2801160a3a0045815480116077e0045815d81542007f02df001fc0f2c007f0453001fc0db4007f0361001fc0ef4007f0451001fc10f4007f0297001fc0ff4007f0359001fc0b84007f039f001fc1ef4007f0479001fc128c007f0611001fc12c4007f0383001fc2384007f009d001fc20a4007f08a1001fc0234007f0091001fc024c007f0107001fc23cc007f0635001fc0114007f003f0023c187c008f00710023c1284008f06610023c0064008f00bb0023c01ac008f059d0023c1624008f00030023c057c008f03e10023c1724008f00f10023c036c0b05) (ReplayFast.packedGroup 3 0x4782ca8011e069a004780568011e081e0047831f8011e06a2004780b281622008b002f0022c0094008b06110022c1214008b048d0022c0ccc008b04170022c0cd4008b03fd0022c12d4008b04a70022c0104008b046f0022c0fd4008b02e10022c0e0c008b03bd0022c0f8c008b095f0022c0e7c008b00470022c022c008b00450024c1b14009305cd0024c25f4009301fd0024c1194009304870024c0f2c009304510024c10f4087d004782428011e091a004782348011e050e0047833e8011e0e5a004780408011e12b6004781728011e1102004783988011e0e7a004784928011e07ae004783978011e00c606548022c1dbc008b069d0022c1214008b048d0022c00bc008b04690022c0094008b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2e10024c0e7c009302df0024c0d640093045d0024c11cc009304a10024c1f94009303cb0024c114c009302eb0024c0a84009308e10024c0f14009308ed0024c011c009306550024c013c009300a90024c1654009303530024c02fc0093040f0024c18fc0093034b0024c05540b3d004782218011e0542004784708011e078a0047805d8011e00d6) (ReplayFast.packedGroup 0 0x24c110c0093))))
def a4 : List (Nat × Nat) := [(18,0x6230d2827c0fc011), (23,0xc461a5067827c0fc050), (31,0x1d0434a10007f83901c209f04081c40c0041), (34,0xc461a5078027c0fc050), (35,0x7410d2850025810007f83901c20c004f82000c005402680ec06e03001780b4042010), (36,0xe821a50a004b025010007f83901c20c005d02d813e090040018009a04901d80dc05e010)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45b0012c124c004b04590012c1afc004b07630012c1844004b04b10012c2384004b04710012c0c84004b082904554007e077a001f81e28007e08c6001f82408007e0916001f81708007e073e001f816f8007e06b2001f800d8007e08fa001f823a8007e0942001f82ff8007e08b6001f82498007e1006001f822c8007e12be001f84278007e0d7e001f83b18007e0082001f81c18007e11c2001f81f98007e07f6001f800f80096057e00258012800be0e76002f81ec800be0886002f833d800be005e005582378015608e20055820b8015607fa0055802a8018e1012006384008018e0436006384548018e05da0063830f8018e063a0063818a8018e0d36006380438018e011a006380668018e11560063802d8018e05ba006383808018e0b7e006382de8018e05c6006381848018e061e006382288018e08a6006384788018e0c42006380cb8018e0b62006380548018e0cae006380358026200b7046f002dc105c00b70333002dc123400b702e1002dc0e7c00b702df002dc0d6400b703bd002dc0f1400b7047d002dc11d400b704a1002dc1d8c00b70463002dc238400b7081b002dc1c3c00b7032d002dc122400b7027b04064015605c2005583b180156073e0055816f8015606b2005581de80156078a0055823e8015608ea00558250801560706005581fd801560e760055822180156005e0055823780156082e0055819980156091a0055823180156090200558245801560bfe0055822d801560926005582388015607fa00558427801560cf6005581ec80156057e005581f98015610060055822c801560d3a005583b7801560f2600558311801560b96005584ab801560e42005583b68015611960055817180156061e0055818e8015608a20055822980156009200558492801560cae005583528015600d60055802281b82009301a70024c06b40c41004580b98011602e2013e8017c1e34005f021d0017c187c0edd0025800f8009605c2002581cf8009605be002581ac80096077a002581e28009600360025823e8009608ea00258250800960082002584a880096065e0025817180096043a0025810f80096101e002583b7800960c3e0442800fc0b84003f0383000fc0e7c003f03fb000fc0fcc003f02df000fc0d64003f03bd000fc0f14003f001b000fc11f4003f0475000fc1284003f0763000fc0104003f095f000fc24b4003f06bd000fc1dbc003f02d1000fc0f64003f02a3000fc0cbc003f06d7000fc0204003f06ff000fc110c003f0925000fc187c003f0947017c4006e0082001b84af8006e05c2001b81cf8006e0706001b83088006e090a001b82468006e0666001b820b8006e066a001b82378006e07fa001b81fa8006e096a001b82538006e003e001b800d80096057e00258012800be08d2002f81fd800be07b206bc8012c0fd4004b02e10012c0e0c004b03bd0012c0f8c004b039f0012c0094005f069d0017c1814005f043d0017c0a1c005f04510017c022c005f02e30017c1b14005f05cd0017c07f408990025815f8009607ea00258170800960706002581de8009607c6002581e28009608c6002582408009605060025849f800960b9e002582838009609fa00258200824620037001f000dc009400370611000dc12140037048d000dc0ccc00370417000dc0cd4003703fd000dc12d4003704a7000dc01040037095f000dc00bc00370045000dc22940035001f80128007e0082001f82428007e091a001f81998007e082e001f82378007e05c2001f81cf8007e0706001f816f8007e07a6001f80e48007e12fa001f82278007e0b82045c800dc110c00370485000dc123400370333000dc105c0037046f000dc0a0c00370469000dc0fd4003702e1000dc0e0c003703bd000dc0f8c00370335000dc0ff400370611000dc12c4003702df000dc0d640037039f000dc20f4003708e1000dc24fc003708bd000dc2034003702eb000dc11740037045f000dc0b940037075b000dc121c00370465000dc11cc003703cb000dc128400370451000dc114c003707e5000dc1f8c0037043f000dc228400370227000dc08b4003700fd000dc024400370093000dc029c003700b9000dc035400370107000dc123c00370467000dc178400370049000dc015400370655000dc02ec0037006b000dc006c003f0165000fc057c003f063f000fc1f5c003f05c9000fc05fc003f0181000fc036c003f005902684006e0126001b816f8006e06b2001b81708006e073e001b83de8006e08f2001b82518006e0c22001b82588006e0706001b84708006e077a001b83078006e0b12001b82e48006e0036001f800a8007e01b6001f802c8007e079e001f822a8007e07c2001f80028007e0702001f800f812e200ab0443002ac0b8400ab039f002ac0b7c00ab0359002ac11cc00ab04a1002ac1f9400ab07d9002ac0f2c00ab0453002ac0f5400ab0417002ac11bc00ab0283002ac203400ab08bd002ac0fd400ab0383002ac0ef400ab03e3002ac0cd400ab03fd002ac184400ab04b1002ac238400ab02a7002ac013c00ab00a9002ac148400ab0055002dc18fc00b705f3002dc0b6400b705b1002dc02fc00b70193002dc064400b70195002dc016c00c7034b0031c0d1c00c7059f0031c157400c7014b0031c0b4c00c703670031c12b400c705490031c11b400c703a503cc4016e05c2005b81cf8016e05be005b81ac8016e08e6005b82508016e0fb2005b820b8016e066a005b83de8016e08f2005b82518016e0c22005b82588016e0706005b84708016e079e005b824d8016e069e005b81a88016e047e005b82bd8016e1282005b82b28016e0a12005b81548016e00ee005b83dc8016e0576005b83d48016e0fae005b82578016e07b6054e802ac110c00ab00a9002ac0a9c00ab02df002ac0d6400ab02e1002ac0e7c00ab07bd002ac11e400ab04a3002ac238400ab03bd002ac0b5400ab017f002ac060400ab04f5002ac157400ab059f002ac0a6400ab0349002ac0da400ab028f002ac126c00ab046d002ac08e40a15) (ReplayFast.packedGroup 3 0x69b0017c0234005f00250017c0334005f00870017c01a4005f03d10017c1164005f06bf0017c1d8c005f06110017c12c4005f08e10017c0ff4005f09310017c20a4005f08bd0017c2034005f07010017c0c64005f030d0017c0c1c005f02e30017c114c005f002f002ac18fc00ab00ad002ac060400ab05e7002ac18e40cad002f81e8800be102e002f816f800be06b2002f81e2800be05c2002f81cf800be1006002f822c800be11c2002f80cb800be0b62002f8054800be0cae002f803580262004b02df0012c0d64004b03c50012c0b84004b039f0012c200c004b045d0012c205c004b03bd0012c20f4004b075b0012c118c004b04810012c122c004b047d0012c11d4004b04a10012c17fc004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x55823a8015609420055830f801560d36005580468015600d2005581e88015608b20055847080156015a005580c0801560bce0055831c8195a005f02d10017c0b74005f02e10017c0e7c005f02df0017c0d64005f084f0017c0f14005f08030017c1174005f08170017c0ef4005f083d0017c1d6c005f047d0017c11d4005f04a10017c187c005f) (ReplayFast.packedGroup 1 0x55816f8015606b2005581e28015605c2005581cf8015610060055822e80156102e005581de8015608fa))))
def a5 : List (Nat × Nat) := [(13,0x311869413e07e), (15,0xd2833c13e07e), (18,0x311069425c0e006702400c002f), (23,0xe066220d283c419c0cc057027c12008103781800a0041), (34,0x381955034a171037013407803701800bc05a02a), (36,0xe820f504081d40e2041), (42,0x6220d2824010207903a814009a04101d80dc05e00e), (45,0x31106942800ff078838018009f0400180060020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63800f8018e0ec60063839e8018e057e0063835f8018e077a006381e28018e08c6006382408018e09160063823e8018e08ea006382508018e0bfe0063822d8018e0926006382528018e10060063822c8018e0082006384708018e065e006382388018e0642006381fe8018e0eee006384558018e02e600638031801ce0a3600738294801ce0c3e00738100801ce08860073803c801ce00e6008b80438022e05ba008b838c81cd2010f04430043c0204010f03bd0043c0f14010f04630043c1204010f048b0043c0b84010f039f0043c0b7c010f03590043c11f4010f04750043c1284010f05ff0043c116c010f04930043c11c4010f076f0043c0a8c010f07630043c0e0c010f089d0043c021c011705210045c1dfc1189008782218021e0102008783b18021e077a008781fc8021e05c2008781cf8021e05c60087844a8021e0706008783b78021e05460087844e8021e07fa0087834e8021e054e008782d38021e03a2008780e68021e0cae008784648021e04f2008781da8021e0a060087835d8021e0be6008780b68021e02ae016e8039c0b8c00e704430039c020400e702e10039c0e7c00e703bd0039c1c2400e7066b0039c1cac00e700730043c1d94010f05210043c169c010f01d10043c0734010f02750464401e6088600798040801e60ede00798151801e60ec600798170801e6073e007981de801e605be00798228801e608a600798395801e600e600798290801e6054e007982d3801e600e200798467816ea00e702e10039c0e0c00e704430039c020400e7039f0039c0ef400e7072b0039c227400e707330039c0fe400e7066d0039c223400e701db0039c076400e701d70039c222c00e701e50039c079c00e703ed0039c0fa400e702450039c16bc00e705010039c10c400e7038d0039c1ecc00e703b503d0401c605c2007181c1801c60886007183b7801c60546007183b1801c60102007181cf801c6077a00718228801c60e560071844e801c60e66007181fc801c6078a00718231801c6090200718245801c605be007181ac801c608fa0071823a801c60942007182ff801c608b600718249801c608e20071817b801c60cae007181eb801c60b4e007180e7801c603a2007180e6801c60dba00718467801c611220071846a801c60c4a007182a1801c6071e007181cb801c60a26007181c3801c60782007181d1801c6047606728031c1a7400c708e10031c1a4400c709570031c110c00c702e30031c114400c704530031c012400c709250366400be057e002f800f800be077a002f81e2800be08c6002f8240800be0916002f8170800be073e002f816f800be06b2002f800d800be08fa002f823a800be0942002f82ff800be08b6002f8249800be1006002f822c800be12be002f8427800be0d7e002f83b1800be0082002f8308800be0962002f81c1800be11c2002f8026800be0886002f833d800be005e006382208018e080e006381198018e0462006381158018e036e006381978018e08de006382388018e06420063818a8018e063a006381ea8018e0b96006384ab8018e0e42006383bb8018e1052006384a78018e0612006381718018e1156006382288018e014e006380838018e086a00638031801c6095e007181d2801c6095a0071806d801c600b2007182c1801c601da00718078801c60daa0071822a801c607c2007181b3801c606d2007181c0801c609720071802a801c60aba0071826f801c6051e00718032801c6059600718159801c60a1e02f68031c0fe400c702e10031c0e7c00c703830031c0b3400c700ef0031c0f2400c705830031c0ae400c703650031c037400c704950031c115c00c7026d0031c0e0400c701bf0031c213400c705d50031c153400c706250031c139400c7038f03d24015605920055806d8015600b204d08026c006c009b07630026c0104009b02e10026c0e7c009b03830026c0ef4009b03eb0026c0204009b05a50026c2294009b089d0026c0a34065d002f800d800be05c2002f81cf800be12be002f816f800be06b2002f8427800be078a002f8401800be08ba002f840b800be077a002f841e800be003e002f83ad800be057e002f835f800be0ec6002f8231800be0902002f8245800be08fa002f823a800be0942002f82ff800be08b6002f8249800be094a002f8020800be07a2002f830f800be0d36002f8046800be019a002f8081800be004a002f8113800be005e004d811a80136009a005584068015612c203268026c2384009b02e10026c0e7c009b02df0026c0d64009b03bd0026c0f14009b001b0026c11f4009b04750026c1284009b070f0026c1d8c009b030b0026c22f40e15002f816f800be06b2002f81e2800be05c2002f81cf800be0036002f8401800be08ba002f84af800be109e002f840b800be077a002f841e800be003e002f83ad800be08fa002f823a800be0942002f830f800be0d36002f8081800be011a002f835f800be0ec6002f8231800be0902002f8245800be0bfe002f822d800be0926002f8252800be08b2002f8470800be05ba002f8017801361156004d82c3801360b1a004d819a80136082e004d81998013608d6004d82468013612c2004d831d801360c7a004d845e80136101a004d8333801360906004d83c080f92005f02dd0017c0104005f001b0017c0b84005f039f0017c257c005f02df0017c0d64005f084f0017c007c005f03c50017c200c005f045d0017c205c005f03bd0017c20f4005f075b0017c11f4005f04750017c1284005f061f0017c1a6c005f008d0017c0094005f01030017c0334005f00870017c0f44005f06bf0017c1d8c005f04630017c1204005f048b0017c17fc005f045b0017c124c005f04a50017c2384005f002f0026c0cd4009b04170026c0ccc009b046b0026c1234009b08470026c2584009b004d002ac05a400ab0167002ac22f400ab080d002ac1ff400ab0483002ac0f9400ab0453002ac015400c7063f0031c064c00c705b10031c02a400c700ab0031c195c00c707530031c1bb40835) (ReplayFast.packedGroup 3 0x7981c8801e60b72007981c6801e60f6a00798298810c200e700630039c0fd400e7002f0039c1dbc00e702a30039c006c00e702e10039c0e7c00e7095f0039c0b7c00e703590039c213c00e706c10039c007c00e707630039c1cf400e7069d0039c0afc00e703bd0039c0f1400e7047d0039c11d400e704a10039c200c00e704590039c08bc00e702230039c082400e7045d0039c187c00e704430039c020400e708810039c249400e7078b0039c195c00e709290039c05cc00e7016d0039c170c00e707c30039c0c7c00e7028b0039c21ec00e705090039c169c00e7027702284018e005e006383b78018e05460063800d8018e05c2006381cf8018e12be0063816f8018e06b2006384278018e0d82))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7981c1801e608ba007983ad801e60c3e0079829e801e6088600798107801e60102007982e9801e6110200798492801e60f160079832b801e607ae00798494801e6011a007980b9801e602da007980b5801e6059e007980b0801e602b600798042801e60e2a007982ce801e60516007983e9801e60696007982d3801e60932007980f8801e60472) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x79816f801e606b200798427801e60d820079839e801e60d3a0079815f801e6077a007981e2801e608fa0079823a801e6094200798401801e608b20079835f801e6107a) (ReplayFast.packedGroup 0 0x1e60ec600798225801e607ea007983b7801e6054600798170801e6073e))))))
def a6 : List (Nat × Nat) := [(23,0x1a5078834413e07e), (38,0x1a5078830413e07e), (42,0x12f03b01b80d0067027812406e02f), (49,0x1a5070034413e07e), (56,0x31106c834a17007f83c01c00c9059027c0dc0600280100060028), (57,0x1a5068832413e07e), (60,0xc441a507803841a20ce06402b813e090), (67,0x18883661a50b804001fe0f4078038013e06e0300140080030)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8030023c1164008f084f0023c195c008f00730023c011c010b07690042c00fc010b08230042c1834010b04510042c0b8c010b09570042c1c04010b045d0042c0f54010b08170042c1a74010b0879004e401ce00360073820f801ce07ae0073832b801ce005e0073800f801ce0d7e007383b1801ce077a007381e2801ce08c600738240801ce091600738170801ce073e0073816f801ce06b20073823e801ce08ea00738250801ce0bfe0073822d801ce092600738252801ce10060073822c801ce12be00738427801ce11c200738308801ce094e00738193801ce096a00738341801ce055e007384038245200c703bd0031c0f1400c704630031c120400c7048b0031c0b8400c7039f0031c0b7c00c703590031c11f400c704750031c128400c705ff0031c116c00c704930031c200c00c704590031c213c00c706bf0031c1d8c00c706110031c12c400c703830031c238400c704710031c0c8400c700250031c1ddc00c708290031c110400c704070031c176400c702af04554011e07f2004781708011e073e0047816f8011e06b2004781de8011e078a0047823e8011e08ea004782508011e10060047822c8011e0ec6004781c18011e07c60047801f8011e1046004782e78011e0a0e0047827e8011e08a2004782008011e05c6004784ab8011e0e020047822e8011e05a2004781ea8011e102e0047849c824a2007f03bd001fc0a0c007f0287001fc10f4007f076f001fc110c007f0451001fc187c007f09570171400be003e002f800d800be0d7e002f83b1800be077a002f81e2800be08c6002f8240800be0916002f8170800be073e002f816f800be06b2002f823e800be08ea002f8250800be0bfe002f822d800be0926002f8252800be1006002f822c800be12be002f8427800be0c22002f8017800fe0e7a003f8360800fe00c6003f8039800fe00f2003f801f8011e05ba004784928011e0cae004780428011e02e60047804e8011e096a004782538011e12ae0047821e8011e05c60450801fc018c007f03f5001fc257c007f001b001fc007c007f002f001fc01cc007f0079001fc1a64007f0081001fc110c007f0229001fc0b84007f0383001fc0e7c007f0407001fc0a5c007f02df001fc0d64007f084f001fc1b04007f0763001fc1cf4007f076f001fc1a74007f06bf001fc0ef4007f03c5001fc118c007f0481001fc122c007f047d001fc11d4007f04a1001fc17fc007f045b001fc124c007f04a5001fc200c007f0459001fc0104007f08e1001fc1844007f008b001fc05cc007f0175001fc05c4007f0095001fc195c007f009d001fc12d4007f04a7001fc1734007f0721001fc00fc008f0047004fc0ccc013f0469004fc105c013f0777004fc22ac0669004781de8011e078a004782318011e05c2004781cf8011e091a004784238011e0912004780238120a011700630045c0fd40117095f0045c006c0117001f0045c00bc011700730045c01e4011706990045c0204011704430045c0b840117039f0045c0b7c011703590045c213c011706c10045c1a74011706bf0045c1d8c011703bd0045c0f14011704630045c12040117048b0045c11f4011704750045c1284011705ff0045c116c011704930045c1294011708030045c1164011700410045c18440117008b004fc0254013f0657004fc0214013f01a7004fc06b4013f009d004fc12d4013f063f025340276077a009d81e28027608c6009d8240802760916009d84708027607fa009d834180276066a009d820b811aa012b0063004ac0fd4012b095f004ac006c012b001f004ac00bc012b0073004ac01e4012b0699004ac0204012b0443004ac0b84012b039f004ac0b7c012b0359004ac213c012b06c1004ac1d8c012b073d004ac1a74012b06bf004ac0ef4012b03c5004ac118c012b0481004ac122c012b047d004ac11d4012b04a1004ac17fc012b045b004ac124c012b04a5004ac0104012b08e1004ac1efc012b06f9004ac1c84012b003f004ac0ff4012b068b004ac0cd4012b041702354022e00c6008b81fa8022e12be008b800d8022e003e008b80178022e00e6008b803c8022e0d32008b80408022e0886008b81148022e05c2008b81c18022e073e008b82038022e05be008b81ac8022e109e008b83608022e0ec6008b839e8022e0ede008b834e8022e057e008b835f8022e077a008b81e28022e08c6008b82408022e0916008b823e8022e08ea008b82508022e0bfe008b822d8022e0926008b82528022e1006008b822c8022e0082008b84708022e0122008b80498022e020e008b8045802560cae009583df802560df200958065802560b9a0095801f8025607fa0095819a80256082e009581998025608d60095824680256108e00958248802560eee009582448025602a6009580278025602de009582cf8025602b200958003802560c56009581f08025601b6009580788160a011700630045c0fd40117095f0045c006c0117001f0045c00bc011700730045c01e4011706990045c0204011704430045c08a40117076f0045c1a74011702bf0045c1d8c011700410045c1844011700850045c069c011701ad0045c03240117008b004ac12d4012b063f02534022e05c2008b81cf8022e05be008b81ac8022e109e008b83608022e0ec6008b839e8022e0d3a008b835f8022e077a008b81e28022e08c6008b82408022e0916008b823e8022e08ea008b82508022e0bfe008b822d8022e0926008b82528022e1006008b822c8022e11c2008b81fe8022e066a008b820b8022e0666008b82358022e108e008b82488022e0eee008b80b18022e0c1e008b80b78022e028a062a8042c257c010b001b0042c007c010b002f0042c018c010b00730042c01e4010b02e10042c0e7c010b02df0042c0d64010b084f0042c1b04010b07630042c1cf4010b02bf0042c1afc010b03bd0042c0f14010b04630042c1204010b048b0042c11f4010b04750042c1284010b05ff0042c116c010b04930042c1294010b00410042c1ba4010b06db0042c255c05c5) (ReplayFast.packedGroup 3 0x84f0023c200c008f00410023c2384008f06110023c018c008f00470039c0a9c00e700730042c2544010b04a70042c0c9c010b07c50042c12d4010b07770042c1a24010b08150042c1b04010b082b041d401ce05be007381ac801ce05c2007381cf801ce077a0073841e801ce070600738470801ce007e00738411801ce08a200738171801ce12ae00738380801ce08ba007383ad801ce05a208148023c257c008f00410023c006c008f001f0023c00bc008f00630023c0fd4008f02e10023c0e0c008f03bd0023c0f8c008f06bf0023c1d8c008f03c50023c118c008f04810023c122c008f039f0023c0b7c008f03590023c11f4008f04750023c1284008f05ff0023c116c008f04930023c1294008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x738170801ce0706007381de801ce0c1a00738283801ce09fa00738309801ce0c520073820081ac2008f002f0023c007c008f001b0023c1afc008f07630023c0ef4008f03c50023c118c008f04810023c122c008f02e10023c0e7c008f02df0023c0d64008f047d0023c11d4008f04a10023c17fc008f045b0023c124c008f04a50023c257c008f) (ReplayFast.packedGroup 0 0x1ce0d3a))))
def a7 : List (Nat × Nat) := [(23,0xd2834413e07e), (31,0x169834a10107f83901c209f), (35,0xd284b813e07e), (49,0x6220d284b81c00d006702b813e060), (57,0x6942e010007803841bc0d0050024410006e02780c005a028), (78,0x74038b955034a12e06700c005e02d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x498229801260092005b84928016e128a005b832b8016e0d4a005b80b08016e0b2a005b805681882009b00410026c006c009b002f0026c0214009b003f0026c11bc009b04170026c0ccc009b048d0026c257c009b001f0026c0c84009b07770026c0ef4009b03c50026c118c009b04810026c122c009b02e10026c0e7c009b02df0026c0d64009b047d0026c11d4009b04a10026c17fc009b045b0026c124c009b04710026c0ff4009b00470026c0354009b00930026c0244009b008d0026c213c009b08030026c1d8c009b03830026c2384009b045d0026c205c009b00710026c100c009b004d002dc0f5400b70443002dc187c00b7069b002dc016c010f010f0043c0b74010f031d0043c22f4010f080d0043c10ec010f030f0043c0c24010f07fd0043c1144010f04530043c021c0117041f0045c195c011706a50045c07440117006b0045c1644011702650045c02ac011702cf0045c1bb40835008782218021e009e008780548021e0b22008782d88021e017a008783108021e0836008780c08021e0012059e8038c0b7c00e303590038c0f1400e302e10038c0e7c00e308030038c117400e308170038c184400e304b10038c1d8c00e3003f0038c0c8400e306bf0038c0ef400e304630038c120400e3048b0038c11f400e304750038c128400e305ff0038c116c00e304930038c11c400e308290038c11bc00e304170038c05cc00e304a50038c1dbc00e306c70038c187c00e304430038c01c4010f02dd0043c1c640e6900718221801c60102007183b7801c605460071834e801c6102e00718308801c60962007183b1801c6007e00718190801c60d7e007181de801c6078a00718231801c6090200718245801c605c2007181cf801c605be007181ac801c608fa0071823a801c60942007182ff801c608b600718249801c608e200718414801c607fa00718237801c6082e007180b9801c60122007181c1801c6113a00718043801c608a200718229801c6011600718196801c607d20071804a801c60a420071817f801c6054e007180e5801c603a2007180e6801c60b4e007180b0801c6119a007180b7801c60b76007180388027e11aa009f82258027e062a009f849d8027e0a86009f80a28027e0736009f81ce8027e095a009f82918027e074a04f2804ac110c012b0081004ac0b84012b01d7004ac16a41119008b82298022e08a2008b81708022e0706008b82218022e0ede008b81518022e0ec6008b80408022e073e008b844e8022e07f2008b82e98022e0d3a008b816f8022e06b2008b81de8022e078a008b823e8022e08ea008b82508022e05b2008b83128022e0c42008b8045802560a420095820f802560f2a009580ec8025603aa009580eb802560cda009584468025602a2009580c2802560cde009580f2802560da2009581f68025609320095846880256001200958289802560b3e009583d980256054a0095813881432011703f90045c0b84011701cd04474021e05c2008781c18021e0886008783b78021e0546008783b18021e0102008781cf8021e113a008781de8021e010e008b83848022e0cd6008b83a28022e0a42008b80e88022e039a008b82d38022e04ea08c8801fc0b84007f039f001fc0b7c007f0359001fc0ef4007f03c5001fc11f4007f0475001fc1284007f0763001fc0e0c007f003f0045c208c011704510045c0b8c011709570045c1c04011703d50045c1dbc0117061f0045c110c01170081043d40216008e0085804680216005e0085800f8021600360085835f802160ec6008581de80216078a00858231802160902008582458021605c2008581cf8021605be008581ac8021608fa0085823a802160942008582ff8021608b60085824980216094a008584af80216109e00858401802160082008581c1802160c220085819780216064e008581f18021607ea008583bb80216104e008580428022e08ba008b840b8022e0116009580268025608860095830f802560d360095843980256021e0095808a8176a0117001b0045c0b840117039f0045c257c011702df0045c0d640117084f0045c0f14011708030045c02140117045d0045c205c011706110045c129c011704b50045c0ff4011703350045c105c011703bd0045c1afc011707630045c118c011704810045c122c0117047d0045c11d4011704a10045c17fc0117045b0045c124c011704a50045c007c011703270045c209c011700410045c0cbc011703f50045c011c011701730045c00bc011703830045c1a740117076f0045c1b1c0117061f0045c110c011700810045c1acc011705b50045c2204011703310045c24940ca5008581de802160c220085816f8021606b20085817080216073e0085800d802160d7e008583b180216078a00858231802160902008582458021608fa0085823a802160942008582ff8021608b60085824980216094a008584af80216003e0085819380216104e0085802080216065e008581fa802160706008581f180216094e0085825a80216008e008580b980216005e0085824b8021609660085842780216080e008583698021610220085834c802160d3a00858360802160dfe0085849280216120e0085832b8021600e6008580428022e0512008b82548022e0dc6008b80868022e0226008b818f8022e0de203168042c00bc010b00470042c05cc010b00410042c0cbc010b001f0042c0c9c010b02e10042c0e0c010b03bd0042c0f8c010b03f50042c1844010b02df0042c0d64010b039f0042c006c010b06bf0042c1d8c010b03c50042c118c010b04810042c122c010b047d0042c11d4010b04a10042c17fc010b045b0042c124c010b04a50042c257c010b08270042c101c010b08110042c213c010b06c10042c1a64010b06ff0042c2494010b06570042c01cc010b05d90042c241c010b01cd0042c0744010b01b10042c1a74010b06d30042c2544010b02e30042c13dc010b03310042c1c24010b02410042c1414010b01610042c0784010b016d0042c19d4010b01130042c19cc062d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x107001fc024c007f087d001fc1234007f02e1001fc1e34007f0469001fc1ca4007f02df001fc0d64007f039f001fc1ef4007f0479001fc128c007f0445001fc1164007f03ff001fc1adc007f069d001fc0ccc007f0417001fc0cd4007f07d9001fc0fbc007f02a3001fc1844007f04b1001fc0e0c007f08e1001fc0ef4007f047b001fc1984007f003f0020c219c0083001f0020c0b74008301a70020c0324008306590020c0ca4008303130020c182c0083031b0020c058c0083060f0020c05bc0083014502e4400fe091a003f8199800fe082e003f819a800fe07fa003f81f7800fe05c2003f81c1800fe077a003f815f800fe0c0a003f8086800fe0866003f813e800fe091e003f8149800fe0366003f82fa800fe08aa003f80b0800fe0182003f803681622003f069d000fc05b4003f0161036f4006e077a001b81e28006e08c6001b82408006e0916001b83088006e0962001b81708006e073e001b81c18006e05be001b81ac8006e11c2001b81508006e12be001b80208006e0036001f83b18007e0d7e001f823e8007e109e001f823a8007e0942001f82ff8007e08b6001f82498007e003e003f8017800fe008e003f8049800fe01aa003f8042800fe007e004982378012608e20049819080126082e004981fe8012610520049819980126091a0049802680126052e00498203801260da600498408801260b96004983908012608860049834e801260ede00498360801260612004983fe8012608a2) (ReplayFast.packedGroup 0 0x1fc05cc007f))))
def a8 : List (Nat × Nat) := [(13,0x69413e07e), (15,0x197c2e00f00708378140080037014006002d), (31,0xcbe5d10d284bc1fe0f0070824411c04101780a004201f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39f0043c21f4010f03d50043c0144010f03830043c2024010f02e70043c078c010f05490043c20bc010f02b50043c1af4010f03bd0043c0f14010f04750043c11f4010f04850043c1234010f03330043c105c010f03350043c0ff4010f04030043c110c010f02b30043c021c013f02ef004fc17f4013f02d9004fc25dc013f008b004fc0254013f0261004fc0994013f01d3004fc0924013f0521004fc20840791009581cf802560762009581e4802560a2a009581248025603b6025e8045c0b84011706bd0045c100c0117039f0045c0e0c011703bd0045c2444011707df0045c210c0117044b0045c20cc0117025d0045c20d4011705030045c1c240da1008782218021e11c2008780578021e01660087832a8021e017605988024c0b7c009303590024c0b840093039f0024c1ef4009304790024c128c009308e10024c22140093071f041c400ee0fd6003b8217800ee020e003b8047800ee077a003b81e2800ee08ea003b823e800ee090a003b8246800ee0666003b801b800ee11c2003b815e800ee0076004980248021e05d60087830a8021e116207468024c00dc009307eb0024c10bc0093003b0024c0354009304430024c1f94009303bd0024c0f14009304750024c11f4009304850024c1234009303330024c105c009303350024c0ff40093087d0024c1dbc009308e10024c0124010f004d0043c11bc010f00650043c0afc010f010f0043c0454010f048f0043c119c010f00710043c0acc010f00850043c17cc010f00ad0043c02bc010f00b30043c20e4010f06610043c02ec0b310085817080216073e008581ea802160806008581de80216049e0085811e802160b420085813280216105a05188038c0fbc00e3076f0038c164400e305b10038c0adc00e305f50038c155c00e302570038c1a8400e3023703cd4019601aa00658046801960886006583f280196077a006581e28019608ea0065823e80196090a006582468019606660065820b80196066a006581fe801960ede0065817080196073e0065843e8019607aa006582018019605be006581ac801960f7a0065823c80196094600658470801960aee006582b08019600b600658032801c60b22007182d8801c6056e00718041801c60bea00718330801c608ee0071812c801c6110e0071837a801c6001a00718132801c6091e00718233801c607ba0071813981a8200cb07e50032c15dc00cb03bd0032c0f1400cb04750032c11f400cb04850032c123400cb03330032c105c00cb03350032c0ff400cb076f0032c0b8400cb039f0032c21f400cb03d50032c100c00cb08e10032c1ef400cb02df0032c0acc00cb00b30032c019400e305f30038c11ec00e306610038c094400e305eb0038c21b400e303e10038c123c00e300030038c089c00e304670038c099400e305a10038c099c0819005b84708016e05be005b82cc8016e0b36005b80418016e00ca06608026c04cc009b0117001f40126077a004981e28012608ea0049823e80126090a004982468012606660049820b80126066a004981fe8012610fa0049801b801260ede004982218012605c2004981cf8012605ba0049814180126086a0049813f8012604f6004982378012608a20049844d817ca0077008f001dc04ec007703bd001dc0f1400770475001dc11f400770485001dc123400770333001dc105c0077076f001dc0b840077039f001dc21f4007703d5001dc100c007707eb001dc0e0c007708e1001dc16ac0077003b0024c11bc009301330024c00fc009308b70024c0b74009304350024c22bc0093076b0228400fe020e003f8047800fe0b0a003f8430816020077087d001dc0ef4007702e1001dc0e0c007705ab001dc0af400770107001dc03ac007700fd001dc0f1400770475001dc11f400770485001dc123400770333001dc0e7c007703d5001dc100c007707eb001dc0b7c00770359001dc0fbc00770283001dc0f7c00770233001dc10dc007707e9001dc1f2400770261001dc141c007704fd001dc119c007702cb001dc123c00770743001dc0b3c007702c1001dc0b0c0077010b001dc1e3c0077035f001dc15cc007700ff02bf400de0886003783f5800de05be003781ac800de05c2003781cf800de0f7a0037823c800de094600378308800de0962003781c1800de078a003781de800de054600378222800de0c0600378300800de0c3a0037801d800de006e003f822c800fe07de003f823a800fe10fa003f8402800fe090a003f8246800fe0666003f820b800fe066a003f81fe800fe0082003f823f800fe0fca003f8217800fe007e00498201801261012004981ea8012605060049811980126086e004982d58012608d2004983b4801260c1a004983f4801260f9200498130801260fc6004982f9801260bea0049816580126059e004980d180126008e004980c380126020e004980cc801260e860049832f80126018a03c28023c21f4008f07d90023c1844008f04b10023c0b84008f03830023c2384008f03bd0023c1f9c008f06330330400fe077a003f823a800fe078a003f843e800fe0082003f823f800fe0886003f801d800fe006e003f8402800fe090a003f8375800fa008303bd0020c2434008306970020c13b405c5003f843e800fe091a003f8170800fe0f1a003f8234800fe0e52003f816f800fe06b2003f81cf800fe0f7a003f823c800fe0946003f8222800fe08b2003f81ff800fe0d6e003f8199800fe082e003f819a800fe0fb2003f8308800fe0962003f81c1800fe11c2003f81de800fe007e004183f3801060c660660801fc21f4007f048d001fc0b84007f078d001fc11a4007f0729001fc0b7c007f0359001fc0e7c007f07bd001fc11e4007f04a3001fc1114007f0459001fc0ffc007f06b7001fc1a74007f0333001fc105c007f0335001fc0ff4007f07d9001fc0fbc007f02a3001fc1844007f04b1001fc041c007f003f0020c1efc008302dd0020c069c008300cb0020c1964008306290020c17d4008304670020c219c0083060b0020c186c0635) (ReplayFast.packedGroup 3 0x7af004fc0a6c013f026d004fc111c013f03db004fc0f5c013f052b01324021e0ede008781418021e10fa008780288021e05c2008781cf8021e07aa008781f88021e0d7a008781c18021e10120087822e8021e077a008781e28021e08ea0087823e8021e090a008782468021e06660087820b8021e066a008781fe8021e0806008782218021e05be008781ac8021e0f7a0087823c8021e0946008784708021e105e008781738021e056a008780f18021e0a92008780438027e0b22009f82d88027e056e009f805d8027e017a009f81788027e0bfa009f823b8027e093e009f83068027e05aa009f812c8027e10fe009f82fd8027e0cd6009f8368820da010f076f0043c0a0c010f03f10043c0b84010f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2e1004fc0e7c013f03d5004fc0fc4013f06bd004fc0e0c013f0809004fc1174013f0403004fc110c013f02df004fc0d64013f07bd004fc11e4013f04a3004fc2384013f03bd004fc0b54013f00ad004fc1c0c013f0591004fc16c4013f0535004fc0bc4013f03bf004fc1834013f0385004fc17dc013f0429004fc13fc013f0831004fc0fb4013f) (ReplayFast.packedGroup 0 0x4fc0ac4013f076f004fc0a0c013f))))
def a9 : List (Nat × Nat) := [(27,0x1a507f830013c021), (29,0xba25540d284bc1fe0c004f01b809e02f), (31,0xaa812f03701780a004f01f008003e00e), (32,0x1a507f839015e091), (35,0x7032e8955034a12e03700c005e00e), (36,0xd625540d284780bc054028808003e00e), (38,0xaa812f037018409e03e010007c02200e), (45,0x5d10d28500180080018008001a009), (50,0x1744aa81a509784001fe0e106002400dc050017808002200e), (56,0x3a085002000ff07083341920c001f00e0060020), (66,0x6942000ff07c83c41c80e106803341920b8), (67,0x2e886942800ff070834019e0c001b00c0040010), (69,0x1a508003f01f60f907b03c41dc0e407083781a00cf06682e81700b7), (74,0x8003f01f60f907883b81da0e4068033014a070), (79,0x6942800ff07d03dc1c80e1068033c18007901b80c0040010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8930032c09fc00cb06490032c0fc400cb03830032c0ef400cb01fb0032c07b400cb084b0032c099c00cb02690032c17dc00cb03c90032c10a400cb07b10032c0fb400cb05530032c0e4c00cb03890032c20c409c5003b806a800ee077a003b81e2800ee08ea003b823e800ee090a003b8246800ee0666003b820b800ee066a003b81fe800ee006e003b83b7800ee05c2003b81cf800ee10fa003b81ea800ee0fd6003b81c1800ee085e003b801d8019608d2006581f88019610120065805080196016a006582f98019604fe006583248019600b60065823780196043a006584498019600ca00c583b480316018200c580fd8031603da00c584258031604ce00c58134803160bee00c581e480316085200c583d88031607da00c582a980316072600c581c480316106204e28060c00dc0183076f0060c0874018307690060c0b840183039f0060c21f40183027f0060c1924018303f10060c110c018307e50060c0ab4018303bd0060c0f14018304750060c11f4018304850060c1234018303330060c105c018303350060c0ff4018303d50060c2384018304f90060c09ac018300bd0060c1524018305f50060c17ec018305b10060c119c018302b30060c046c0183008b02474016e05c2005b81cf8016e10fa005b801b8016e0ede005b813f8016e0c92005b806a8016e0886005b83f28016e055a005b81de8016e078a005b823a8016e08fa005b82428016e091a005b81998016e082e005b819a8016e07fa005b84708016e00b600c1827c80306090e00c1805e803060bea00c180d480306017e0598805ec09fc017b03f1005ec0b84017b039f005ec0f54017b026b005ec1524017b0649005ec1fec017b0705005ec1894017b03c9005ec0b8c017b0249005ec077c0a2d005b81708016e073e005b843e8016e0ede005b813f8016e0c92005b81f88016e01aa005b80468016e077a005b81e28016e08ea005b823e8016e090a005b82468016e0666005b820b8016e066a005b81fe8016e07aa005b82218016e03da005b84258016e04ce005b81348016e0792005b83d88016e017a005b82bb8016e0ac2005b802d80306035200c182fa803060c4a00c181298030605c600c180f58153a017b039f005ec0e0c017b02bf005ec0474017b011f005ec1af4017b0553005ec123c017b07c70233402d6014200b583f5802d6085e00b5806a802d6011a00b58221802d60fca00b581de802d6078a00b5823a802d608fa00b58242802d6091a00b58199802d6082e00b5801b802d611c200b5816f802d6016a00bd8237802f6035e00bd82cc802f60b3600bd8056802f6015e00bd8330802f6010600bd805d802f610720560805ac0b54016b00a1005ac0b84016b039f005ac0e0c016b03bd005ac0f14016b0475005ac11f4016b0485005ac1234016b003b005ac11a4016b03f1005ac00dc016b076f005ac21f4016b0809005ac1fac016b042f005ac0354016b008d005ac110c016b07e5005ac0f54016b021d005ac0144016b0283005ac0194016b00a9005ac20e4016b0465005ac0ad4016b01e3005ac1524016b000f005ac17ec0b9d000f83b78003e043a000f81de8003e078a000f823a8003e08fa000f82428003e10fa000f82258003e08ce000f8007802d6023600b582ba802d6091e00b58149802d6122200b58055802d6048e00b581ca802d60a4600b58274802d604ae07c08055c13fc015705570055c1eb4015704250055c1f04015703b7029d402a605c200a9801b802a60ede00a981cf802a610fa00a981ea802a6112600a98141802a600a200a9810e802a605aa00a981f8802a6088600a983f2802a6055a00a981de802a6078a00a9823a802a608fa00a98242802a6091a00a98199802a6082e00a9819a802a607fa00a981c1802a611c200a98158802a6015a00a9827c802a60b6200a980f6802a6109600a982fa802a60e0600a98306802a60a6a00a982fb802a6077e00a982ab802a6070a00a98247802a6084e00a9808d8119a014302e10050c0e7c014303830050c0ef4014303c50050c11d40143047d0050c12140143048d0050c00ec014304690050c0fc4014300370050c1dbc0143087d0050c2024014307eb0050c10bc014300d50050c04ec014304430050c1f94014302ad0050c0ccc014304170050c0cd4014303fd0050c0f54014308e10050c0284015300a30054c17cc015300a90055c11bc0157021d0055c0144015700870055c0ac4015704f90055c07b40157009f0055c0a0c109500a980d782102014702e10051c0e7c014703830051c0fc4014700370051c1dbc0147087d0051c2024014702eb0051c1fac0147042f0051c03540147008f0051c0ef4014703c50051c11d40147047d0051c12140147048d0051c0ccc014704170051c0b7c014703590051c1ef4014704790051c128c014708e10051c09fc014706490051c028c0153046f0054c1ce4015308850054c1c7c105d00a381708028e073e00a3843e8028e006e00a383b78028e04fe00a383248028e07e200a382218028e0fca00a381568028e07aa00a381c18028e077a00a3810e8028e112600a380438028e0ed200a381588028e09f200a380f68028e109600a381338028e04d200a382fb8028e079200a382148028e0f6200a381f68028e0aa600a381c98028e071200a384188138a014302e10050c0e7c014303830050c0fc4014300370050c1dbc0143087d0050c2024014302eb0050c1174014307eb0050c10bc014300d50050c023c014304430050c1f94014302ad0050c0ef4014303c50050c11d40143047d0050c12140143048d0050c0ccc014304170050c0f54014302df0050c0d64014307bd0050c11e4014304a30050c2384014302bf0050c1af4014300490050c1ce40143046f0050c0144014302830050c021c014302b10050c13e4014301ed0050c212c0143009f0050c0bbc014305df0050c1da4014302670050c09a4014305b10050c17dc014303c90050c02ac014307b10050c126c014305530050c0e4c014303890050c20c409c5) (ReplayFast.packedGroup 3 0x4a3005ac112c016b0467005ac003c016b08f3005ac15dc016b0561005ac123c016b000b005ac0a4c016b0911005ac02ac016b0395024d40286055a00a1817080286073e00a181c18028607e200a1801b802860ede00a1843e80286101200a183c28028601aa00a1804680286088600a183f280286077a00a181e28028608ea00a1823e80286090a00a1824680286066600a1820b80286066a00a181fe8028607aa00a184708028604fe00a1802d802860c9200a1823780286043a00a183b48028600ca00a1827c80286018200a1813580286017a00a182a4802860bea00a182fd802860b6200a1823380286056600a18479802860116048e8032c087400cb07690032c0b8400cb039f0032c0f5400cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb58246802d6066600b5820b802d607aa00b583f5802d611f200b5839c802d608de00b5810e802d600a200b58141802d609f200b580f1802d60a9200b5805a803160bf605ce805ac1dbc016b021d005ac0f34016b03bd005ac0f14016b0475005ac11f4016b0485005ac21f4016b02df005ac0d64016b02e1005ac0e7c016b07bd005ac11e4016b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb581c1802d607e200b5801b802d60ede00b5843e802d6101200b583c2802d6011a00b58047802d6088600b583f2802d6077a00b581e2802d608ea00b5823e802d6090a) (ReplayFast.packedGroup 0 0x2d6079a00b58050802d6055a00b58170802d6073e))))))
def a10 : List (Nat × Nat) := [(7,0x2e8869422010007d83e01c20de0678320174051018008002200e), (29,0x5d12aa069425e0ff06002780dc02f), (45,0x2e8869425e0ff07c833c18009e03080bc02200e), (50,0xd283fc1f20f1072038419e0bb), (80,0x174434a12f07f83e419e0c004f015005e011), (81,0x1744aa81a509783fc1f20cf060027805e010), (84,0x5d10d285001fe0e1067830013c07902880dc05e011), (85,0x4001f60f107083781b00d0066831017408c), (90,0x1744afe1a509783fc19e0c005d027805e011), (94,0xd283fc1fa0f9078839019e0b7), (96,0x5d10d285001fe0f9070833c1800ba04f014405e011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b81f7800ee0806003b8221800ee0706003b8470800ee0ab2003b80f1800ee08ca003b8381800ee015a003b82a9800ee0a6a003b840e800ee0b62003b80e8800ee0bea003b8132800ee0c1a003b8129800ee04ae003b82fb800ee0f46003b83d5813fa002f02e1000bc00dc002f076f000bc0e7c002f087d000bc0f54002f0893000bc0874002f0283000bc0fbc002f0403000bc0e0c002f03bd000bc173c002f0843000bc10e4002f0449000bc005c007702ab001dc148400770405001dc073c00770537001dc149c00770943001dc004400770213001dc091c007705f9001dc17b40f4d001783b78005e05c2001781cf8005e10fa001781ea8005e05060017810e8005e0706001782018005e0872001781f78005e077a001782e78005e019a001780348005e1126001780288005e0886001783f28005e078a0017823a8005e08fa001782428005e091a001781998005e082e0017819a8005e07fa001783ec8005e0c22001782588005e11c2001783de8005e0cc20017823b8005e015e001780ed8005e0b62001781328005e0bea001781658005e0496001781ee8005e095a001781398005e0ff6001780298005e03c6001782fb8005e0b3e00178147820c2001703bd0005c0f14001704750005c11f4001704850005c1dbc001702df0005c0d64001702e10005c0e7c001707bd0005c11e4001704a30005c1584001700030005c119c001708430005c123c001700190005c1bd40cc1000382b08000e0aee0003816f8000e06b2000381708000e073e000383de8000e08f2000382518000e0006000b80058005e001a0017822c8005e079e0017800b81982002302e10008c0e7c002303d50008c0a0c002303ef0008c212c002300510008c07b4002301fb0008c224c0023021d0008c0e0c002303bd0008c173c002305f70418400260886000983f280026055a000981de80026078a0009823a8002608fa0009824280026091a0009819980026082e0009819a8002607fa0009801b800260ede0009817080026073e0009843e8002607aa00098308800260962000981c180026011a0009806a800260076000983f18002608d2000981f880026101200098050800260f0a000980048004608ba0011802d8004608de0011810e8004600a200118141800460022008782328021e09f2008780328021e1096008782f98021e0e06008780548021e0a6a008780018021e077e008782338021e0ffe008784218123a002300370008c1dbc002303bd0008c0f14002304750008c11f4002304850008c1234002303330008c105c0023005b0008c11bc002302830008c21f4002300510008c0b84002303830008c1844002304b10008c0cd40023003b0008c1f8c002304690008c08740023039f0008c0fc4002308090008c00240023045d0008c0ab4002307850008c0284002300d50008c0234002304430008c1f94002303d50008c07ec002301e30008c1524002300830008c119c002300030008c0304001d000382bb8000e0ac20003800180046001a001181f080046002206608041c0fc4010702e10041c0e0c010703bd0041c17ec0b9d005b81708016e073e005b81c18016e077a005b81e28016e08ea005b823e8016e090a005b82468016e0c22005b82588016e10fa005b81998016e082e005b819a8016e0076005b83f18016e08d2005b81f88016e006e005b83b78016e1012005b80048016e08ba005b81568016e0f0a005b806a8016e011a005b82218016e0fca005b81fe8016e11c2005b816f8016e00b6008382f98020e035e008382cc8020e0b36008380568020e015e008383308020e01060087805d8021e107205608004c0ab4001302e10004c0e7c001303830004c0ef4001303c50004c11d40013047d0004c12140013048d0004c1844001304b10004c21f4001303330004c105c001303350004c00ec001307e30004c11a4001303f10004c00dc0013076f0004c2024001307850004c02840013008f0004c0f54001307eb0004c2384001303cd0004c0024010f046f0043c1ce4010f08f70043c1dac010f08f90043c1144010f01fb0043c10d40855000981de80026078a0009823a8002608fa0009824280026091a00098170800260706000983088002609620009843e8002606660009820b80026066a0009801d800260fc600098234800260142000981f88002601aa00098221800260fca000981568002607fa0009801b800260ede000981cf8002607aa0009810e8002600a200098141800260012008780518021e010e00b582f9802d6056200b5827c802d603da00b5804f8212a00770107001dc023c007702ad001dc0ef4007703c5001dc11d40077047d001dc12140077048d001dc0ccc00770037001dc1fac007702df001dc0d64007702e1001dc0e7c007707bd001dc11e4007704a3001dc23840077003b005ac1164016b03cd005ac0284016b0469005ac1bdc016b0615005ac1d1c016b0885005ac23dc016b02b1041c4028608b200a181e68028601aa00a1804780286088600a183f280286055a00a181de80286078a00a1823a8028608fa00a1824280286091a00a1819980286082e00a1819a8028607fa00a1843e80286006e00a183b7802860fd600a1816f8028606b200a1817080286073e00a1841e80286070600a184708028607e200a184048028608be00a183c280286014200b582f9802d6016a00c5815a80316001200c5823780316035e00c5839c803160b3600c584aa80316015a00c5841c82392001300b50004c0ef4001303c50004c11d40013047d0004c12140013048d0004c0ccc001304170004c0cd4001303fd0004c0f34001300a10004c17cc001302ad0004c0b840013039f0004c0e0c001303f10004c00dc0013076f0004c21f4001308090004c1e14001300d50004c0234001304430004c1f94001302df0004c0d64001307bd0004c11e4001304a30004c2384001300510004c07ec001304650004c02b4001300a90004c1644001305770004c1584001300830004c0d5c001306610004c0024079d) (ReplayFast.packedGroup 4 0x5e077a001781e28005e08ea0017823e8005e090a001782468005e06660017820b8005e066a001781fe8005e0be60017800d8005e006e001783b78005e043a001781418005e10fa001780288005e07de001782218005e0fca001781708005e073e001781ea8005e0806001781c18005e11c2001783de8005e00d2001780668005e002e003b8225800ee08ce003b8029800ee00b6003b82d8800ee0bea003b8216800ee0076008783308021e08ee008781538021e001a008780aa8021e03b2008780ed8021e0b3e0087820a8021e04ca008780278021e0a56008782328021e074a008781378021e075a0087842a8021e0aa60087829a81e8a007708e1001dc006c00770037001dc0ef4007703c5001dc11d40077047d001dc12140077048d001dc0ccc00770417001dc0cd4007703fd001dc17cc00770053001dc1dbc0077087d001dc014400770443001dc0b840077039f001dc0aac007700bb001dc148400770487001dc07b40075005b81de8016e078a005b823a8016e08fa005b80568016e015e005b82328016e0cc2005b80fd8016e017604868029c110c00a705990029c02cc0b21003b81de800ee078a003b823a800ee08fa003b8242800ee091a003b8199800ee082e003b819a800ee07fa003b82f9800ee05c2003b800d800ee006e003b83b7800ee073e003b843e800ee07aa003b8449800ee043a003b8141800ee00a2))
def a11 : List (Nat × Nat) := [(1,0x5d10d284400a0049018008002200e), (4,0x174434a12f07f830013c02f), (5,0x174434a110077037819e050018008002200e), (8,0x1a507f83c41c80e10678324176088), (11,0x174434a11107f83e01c20cf06001f805e011), (41,0x50018007901f00f0060020), (65,0x6942000ff07d83b81c80e1068033c1920b7)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27843e8009e0fb20027816d8009e0036002783088009e0962002781708009e07060027816f8009e06b2002784708009e05c6002782768009e09de0027823f8009e0dee002782218009e0012002783f18009e0fca002783348009e0c0e06608007c0fbc001f01e30007c0eac001f04eb0007c0e84001f04290007c1e7409fd000d802d8003607de000d843e8003605b6000d800d8003605c2000d81cf800360706000d81ec800360076000d80068003e0806000f80288003e043a000f84498003e112e000f83268003e09f2000f84258003e0e06000f82a98003e0a6a000f840e8003e077e000f81c28003e0022000f80078009e0026002781328009e03b6002781d98009e0a2a002782068009e04da079e8009c074c002703ab02954003e001a000f843e8003e00b6000f801d8003e05c2000f81cf8003e112e000f816d8003e0036000f80288003e043a000f83268003e09f2000f81ec8003e1126000f81c18003e07de000f84258003e0e06000f829a8003e077e000f81c28003e0022000f816f8003e06b2000f81de8003e107a000f84048003e08ea000f81e28003e08fe000f83f58003e0d4e000f80078004e08be0013822a8004e0aa60013801b8004e0886001383f28004e03da0013823e8004e08ca001382428004e091a001381998004e082e0013819a8004e07fa001382f98004e013e0013822e8004e0806001383de8004e08f2001382518004e0c1a001382fb8004e08520013827f8004e0aae001381f68004e093e001381618004e0f5e001382478004e0536001380098009e004e00698136801a60f4600698266801a6076600698223801a604ca006981eb814aa001b03bd0006c0f14001b04750006c11f4001b087d0006c016c001b003b0006c1194001b02e10006c0e7c001b03d90006c0fbc001b04850006c1234001b03330006c105c001b03350006c0ff4001b05f30006c1f64001b02db0006c006c001b07eb0006c0b7c001b03590006c1ef4001b04790006c128c001b06110006c12c4001b083d0006c0e0c001b08e10006c1a74001b076f0006c0a8c001b00370006c2444001b06b50006c1cfc001b06470006c1934001b07890006c1e0c001b048f0006c1a9c001b06cb0006c11fc001b02e30006c0afc001b02190006c07cc001b04510006c114c001b04670006c121c001b03e90006c0d84001b014f0006c2284001b00fd0006c0244001b00a70006c05cc001b016f0006c23ac001b02cf0006c058c001b01590006c0614001b017f0006c1984001b04770006c1f5c001b04af0006c013c001b01ef0006c12b4001b02730006c1fec001b059f0006c1344001b05010006c13ac001b06930006c003400d300e50034c0b0c00d302430034c1ee400d3045d0034c117c00d3049f0034c0f8400d303510034c03cc0ac5005b816d8016e0036005b81418016e050e005b801b81dba007702e1001dc0e7c007703d9001dc0fbc007702db001dc006c00770383001dc0ef40077042b001dc07d4007701e3001dc00dc00770549001dc1dbc0077021d001dc016c00770083001dc24440077044b001dc00ec00d305570034c095c00d303950034c105400d3039901f6400ee05c2003b81cf800ee0706003b816d800ee0036003b81f7800ee07b2003b8215800ee03ea003b801b800ee0ede003b8201800ee00b6003b83ef800ee1222003b80f1800ee0a92003b810e800ee0106003b80fd800ee077a003b81f4800ee08a2003b801d801a604ca0069812a801a60f8200698212801a609fe006981ca813a200b702e1002dc0e7c00b703d5002dc087400b70283002dc0fbc00b70051002dc078c00b70549002dc020c00b701fb002dc224c00b70403002dc0e0c00b70065002dc016c00d3081d0034c1fa400d302610034c0e2400d303ad0034c1f0409c5006581418019607de006581ea801960a920065810e8019610aa006583fd801960e0a006582a9801960a6a07a2802dc0b8400b7039f002dc0f5400b7021d002dc0a0c00b703ef002dc014400b701e3002dc152400b70083002dc100c00b703bd002dc0fa400b70451002dc00ec00b70265002dc076c00b703b1028a400ee043a003b8141800ee07de003b80e9800ee0a56003b81d2800ee075a003b8424800ee0f2e0552800bc0b84002f0037000bc1dbc002f039f000bc0f54002f0893000bc0874002f0283000bc0144002f03ef000bc100c002f03bd000bc1da4002f0065000bc13e4002f01e3000bc02f4002f0549000bc020c002f044b000bc005c00770095001dc099400770261001dc074c00770249001dc1484007703c9001dc207c007703b702a94003e05c2000f800d8003e006e000f83b78003e073e000f843e8003e07aa000f84498003e043a000f81418003e00a2000f81f78003e0886000f83f28003e055a000f81de8003e078a000f823a8003e08fa000f82428003e091a000f81998003e082e000f819a8003e07fa000f82018003e11c2000f8007800ee0ed2003b8032800ee090e003b827c800ee0562003b80f1800ee017a003b82a4800ee0bea003b8041800ee017e003b8225800ee08ce003b800b800ee091e003b804a800ee0236003b8132800ee04c2003b8005800ee03a6003b8124800ee019a003b8290800ee0792003b841081662002f02e1000bc224c002f021d000bc100c002f039f000bc0e0c002f03bd000bc1f7c002f008b000bc20cc002f01dd041a4003e05c2000f800d8003e006e000f83b78003e073e000f843e8003e07aa000f84498003e043a000f81418003e00a2000f81f78003e0886000f83f28003e055a000f81de8003e078a000f823a8003e08fa000f82428003e0706000f800b8003e0016000f8007800ee09f2003b8425800ee0e06003b82a9800ee0a6a003b81df800ee070a003b8008800ee08ce003b808d800ee091e003b8106800ee0f3e003b813680f22001f076f0007c0b84001f039f0007c21f4001f03d50007c0fbc001f000b0007c0874001f02830007c0144001f01fb0007c078c001f05490007c020c001d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3330045c105c011703350045c21f4011707d90045c0b6c0117001b0045c1fac011706110045c12c4011702e10045c0e7c011703830045c2384011704030045c0f54011700510045c009c011704510045c114c0117090d0045c0fa4011703610045c11fc011706f70045c1854011707e30045c01a4011702bf0045c08cc011702270045c08b4011704670045c1d0c011701050045c040c011701070045c020c011700870045c07d4011701f30045c1194011708f70045c121c011708a10045c1f740117008b0048c0aac0123006b0048c14840123057d0048c0164012304ad0048c09340123091301314022e05c2008b81c18022e0c22008b82588022e10fa008b81de8022e078a008b823a8022e08fa008b82428022e091a008b81998022e082e008b819a8022e0fc6008b83de8022e0cc2008b823b8022e03de091a8043c0b6c010f001b0043c110c010f00370043c1f94010f0003048e4020e10fa0083816d8020e0036008381708020e0706008381de8020e055e008382d28020e123e0083801b8000a00d303bd0034c11d400d303c50034c243400d3047f0034c21f400d302e10034c0e7c00d303d50034c11f400d307d90034c0b6c00d3001b0034c0b7c00d303590034c238400d3092b0034c23a400d302af0034c002400d306070034c161c00d306610034c013c00d306670034c07ec08c9002781de8009e078a0027823a8009e08fa002782428009e091a002782348009e06660027820b8009e066a) (ReplayFast.packedGroup 1 0x11703bd0045c0f14011704750045c11f4011704850045c12340117000d0045c11a40117005b0045c0fbc0117))))
def a12 : List (Nat × Nat) := [(6,0xba21a507f83e01c20cf), (7,0x2000ff07e03e01ee0e907083401980bf), (9,0x3e01ee0f107483901900b1), (11,0x1a507f83e41c80e1067830015c09e), (19,0xba21b30d283fc19c0bf), (29,0xd284001fe0f8072038419e0b7), (45,0xd284041fe0e1), (50,0xff07e83d81e20e4070833c1980a2), (52,0xba21b20d284001fe0f106802fc0dc00e), (65,0x2e8869425c11007f83c4162090028013c09200e), (67,0x2e8869425c11007f830012006e028012405e00e), (69,0xba21a507f83e01e20e1)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1330004c0ab4001306f70004c0aac0013039f0004c01bc001303d50004c100c001303fd0004c17cc001302bf0004c0444001304670004c101400130009003dc169400f70285012f400260fb20009816d800260036000983f58002611c20009816f800260012007b82c6801ee1266007b803d8025e0ade009780678014a002b02ab000ac0ab4002b087d000ac0b84002b039f000ac01bc002b03d5000ac0ef4002b03c5000ac11d4002b047d000ac1214002b048d000ac0ccc002b0417000ac0034002b046f000ac0cd4002b03fd000ac17cc002b02db000ac006c002b07eb000ac0b7c002b0359000ac20f4002b0383000ac0fc4002b0809000ac23f4002b06a7000ac0054012f0097004dc1af40137009b0051c028c015300a90056c0bac015b011d0056c047c015b048f0056c210c08cd00a98221802a6035e00a98246802a6066600a9816f802a606b200a98170802a6073e00a983de802a608f200a98251802a6077a00a9841e802a611c200a9839c802a6014e00a98247802a6108600a98233802a6023e00a9822e802a608be00a98024802a6019e00a982cd802a600a600a980588111a014f07390053c0b7c014f03590053c0b84014f039f0053c0ef4014f083d0053c0474014f00f90053c117c014f056b0053c04e4009100a382468028e066600a381cf8028e070600a381ad8028e01ce00a382338028e108607f6804dc0ef4013703c5004dc11d40137047d004dc12140137048d004dc0ccc01370417004dc11bc01370443004dc06bc013702e1004dc0e7c01370383004dc21f401370809004dc026c014700a10051c0d74014707390051c15a4014701250051c048c014704670051c210c10a500a182b6802860abe00a181ad81ce2013f048d004fc0ccc013f0417004fc11bc013f0467004fc04940115009b82218026e05be009b81ac8026e05c2009b81cf8026e0f7a009b823c8026e0946009b84708026e026e009b809e8026e0016009b82cd8026e00a6009b822e8026e01620446804bc0ef4012f03c5004bc11d4012f047d004bc1214012f048d004bc0ccc012f0417004bc11bc012f0443004bc06bc012f02e1004bc0e7c012f0383004bc21f4012f0809004bc0b7c012f0359004bc1ef4012f0479004bc128c012f08e1004bc0afc012f021b004bc085c012f0467004bc0494012f008b004bc04dc012f013d004bc002c012f059b004bc014c012f045d004bc02c4088d008b82468022e0666008b820b8022e08de008b847d8022e0abe008b81ae81ce2002b02db000ac006c002b07eb000ac0b7c002b0359000ac0b84002b039f000ac0ef4002b083d000ac0ab4002b0383000ac0fc4002b006f000ac21f4002b0809000ac1a9c002b03c5000ac11d4002b047d000ac1214002b048d000ac0ccc002b0417000ac0034002b046f000ac23f4002b03d5000ac100c002b0335000ac1844002b04b1000ac2384002b07cd000ac1694002b0285000ac2064002b01f5000ac07cc002b07df000ac0b8c002b0465000ac121c002b048f000ac114c002b092b000ac01ac002b0361000ac0afc002b0739000ac23dc002b0035000ac023c002b000b000ac1634002b058f000ac117c002b0375000ac015c002b05c9000ac0f84002b037b000ac0a44002b002b000ac00540975006f81de801be078a006f823a801be08fa006f8242801be091a006f8199801be082e006f8006801be08de006f819a801be07fa006f82f9801be10fa006f816d801be0036006f83f5801be05be006f81ac801be05c2006f81cf801be0f7a006f823c801be0946006f834e801be0ede006f83c3801be0356006f801e801be0072006f801b801be0ef6006f8020801be079e006f8153801be08fe006f8386801be08b2006f8330801be0eea006f8048801be008e006f80b9801be0c4e006f815f801be0dfa064e8006c0ef4001b03c50006c11d4001b047d0006c1214001b048d0006c0ccc001b04170006c0cd4001b03fd0006c17cc001b087d0006c0b6c001b001b0006c0b84001b03830006c1ef4001b03ef0006c016c001b000d0037c11a400df008b0037c1a7400df076f0037c1ca400df02a30037c00dc00df06050037c1c9c00df047f0037c1cb400df00910037c025c00df047b0037c198400df006d0037c05cc00df009b0037c007c00df060d043c401b6077a006d823a801b6078a006d843e801b60e4e006d823f801b600b6006d823e801b6090a006d8246801b60666006d820b801b6066a006d81fe801b60fb2006d816f801b606b2006d8470801b60c22006d82c6801b60c0e006d82c3801b600d6006d8036801be00de009f83a48027e00b2009f802b8136a0137069d004dc0ef401370475004dc0f140137087d004dc0b6c0137001b004dc1dbc01370037004dc1c9c0137047f004dc0244013702e1004dc0e0c013703ef004dc016c0137047d004dc12140137048d004dc11a4013702a3004dc181401370729004dc0ccc01370417004dc0cd401370611004dc12c401370173004dc007c01370881004dc055c01370027004dc07d40137016f004dc114c01370465004dc058c0137015b004dc05fc0137048f004dc172401370223004dc015408cd009780458025e0d3a009781de8025e08ea009781e28025e10fa0097816d8025e0036009783b78025e006e009783938025e08fe009780488025e08fa009782428025e091a009780068025e08d2009783968025e05c2009781c18025e07de0097802d8025e0546009783028025e0e52009781998025e082e0097819a8025e07fa009782f98025e0fb2009783f58025e05be009781ac8025e073e009783de8025e08f2009782518025e0c22009782588025e11c2009784928025e11020097843c8025e004e009780fa8025e0df6009782298025e08ca009780538025e020e009781b08025e030a009780bf8025e009e009784338025e0c2a009782ae8025e08b2009782c08025e068e009780118025e0936009782368025e0db20097811c8025e01da009783e98123a012300970048c026c0cc1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9b80f98026e0c0e009b82298026e090e009b80478026e06c20884804bc04cc012f03bd004bc0f14012f0475004bc11f4012f0485004bc1234012f0333004bc21f4012f07d9004bc0b7c012f0359004bc2384012f0611004bc20fc012f03cd004bc1e44012f04590431401ee00de007b8142801ee077a007b8170801ee0706007b843e801ee0b4a007b81e8801ee073e007b81ea801ee0806007b83ed801ee1256007b812f801ee004e007b812681f3a001302e10004c0e0c001306110004c12c40013087d0004c0ef4001303c50004c11d40013047d0004c12140013048d0004c0ccc001304170004c0cd4001300150004c11a4001307e30004c00340013046f0004c0b6c0013001b0004c1fac0013) (ReplayFast.packedGroup 2 0x9b81708026e0706009b83088026e0962009b843e8026e077a009b81e28026e08ea009b823e8026e090a009b82468026e0666009b820b8026e066a009b82348026e0fc6009b816d8026e0036009b81568026e0dee009b83ec8026e0fd6009b816f8026e06b2009b81cf8026e0f7a009b823c8026e0946009b84708026e0b4a009b84448026e004e))))
def a13 : List (Nat × Nat) := [(4,0x5d10d283fc1f005101800bc05a020), (6,0x5d10d283fc1f00e1), (10,0x2e886941fe0f806780c005e02d), (54,0x174434a12e07f83841820a903700c005a00e), (55,0x5d10d283fc1f00f0), (61,0x2e886941fe0f806803381820a9), (69,0xcbe160070033019008002c014004001f), (72,0x5d10d281c406202f), (75,0xba21a504001b80c2050027808003e00e), (77,0x2e886941fe0f1067030410205e01800bc05a020), (79,0xcbe160070033019008003c814004001f), (80,0x358858010006102e014004001f), (83,0x358869412008003081600a8051026808003e00e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b70056c0b8c015b08fd0056c13b4015b06c30056c1f84015b02950056c11a4015b01330056c02a4015b00ad0057c0afc015f08b70057c045c015f042d0057c0a14015f02eb0057c17d4015f09550057c033c12ed00ad81de802b6078a00ad823a802b608fa00ad8242802b6091a00ad8199802b6082e00ad819a802b607fa00ad82f9802b6001a00ad8237802b600de00ad8004802b608fe00ad8486802b610fa00ad8170802b6070600ad82db802b605c600ad8276802b6015200ad816d802b6003600ad83f5802b6073e00ad83f0802b608d200ad8099802b607aa00ad8361802b6052a00ad8020802b611fa00ad8201802b6002a00ad809c802b6013600ad82b4802b60ada00ad8092802b6024600ad8233802b610a600ad836c802b6044a00ad8321802b6085a05f48054c06bc0153088302214026e06b6009b81ae8159a002b08e1000ac15bc002b0579000ac2554002b035b000ac0d74002b03cd000ac0bac002b0567000ac1164002b0137000ac1584002b0577000ac0cf4002b033901f04002610fa0009817080026073e000980378002607aa000981de80026078a0009823a8002608fa0009824280026091a0009819980026082e000980068002608de0009819a8002607fa000982f98002605b60009800d800260fd6000984708002600120015833080056002a009b82218026e006e009b80d78026e015e009b82cd8026e0312009b809e8026e019e009b80518026e013600a98050802a606ba00a9839c802a611c60568804dc0ef4013703c5004dc11d40137047d004dc12140137048d004dc0ccc0137087d004dc0b840137009b00464028e055a00a3816d8028e003600a383f58028e05be00a381ac8028e05c200a381cf8028e077a00a3841e8028e070600a383538028e0d7200a381f8820220137048d004dc0ccc0137039f004dc0e0c013702c5004dc040401370739004dc11a4013703cd004dc0f0c01370809004dc117401370155004dc047401370467004dc210c091d008d816f8023606b2008d817080236073e008d83de8023608f2008d82518023611c2008d84578023611ee008d84428023605620838800ac21f4002b02e1000ac0e7c002b006f000ac0f54002b0403000ac0ef4002b03c5000ac11d4002b047d000ac1214002b048d000ac0ccc002b0417000ac0034002b046f000ac0b6c002b001b000ac1fac002b0383000ac1694002b0285000ac00cc002b004f000ac0054011b02bf0046c22dc011b04390046c10ec011b04690046c253410d5004f81568013e05be004f81ac8013e05c2004f81cf8013e077a004f841e8013e0d4e004f84a681ae20067006f0019c0ef4006703c50019c11d40067047d0019c12140067048d0019c0ccc006704170019c00340067046f0019c21f4006702db0019c006c006707eb0019c04cc006707390019c11a4006703610019c2064006702e3022940056002a00338037800ce050a003381de800ce05c2003381c1800ce10fa003382d2800ce001200338330800ce054e003383de800ce08ee003381cf800ce07aa00338201800ce078a0033823a800ce08fa00338242800ce091a00338199800ce082e0033819a800ce05b60033800d800ce0fd600338308800ce096200338470800ce0066004f83f18013e08d2004f83e68013e1032004f80fa8013e05c6004f82328013e08a2004f82298013e1256004f80278023607d2008d81b0802360436008d812c8023611ee008d813180236011e008d8295802360b1e008d81be81f5a006700150019c01bc006702850019c0ef4006702e10019c0e0c0067087d0019c1694006700090019c1984006704030019c0f14006704750019c11f4006704850019c1234006702db0019c006c006707eb0019c0b7c006703590019c0e7c006707bd0019c11e4006704a30019c00cc011b04690046c1f34011b094d0046c1f7c011b01f50046c07cc011b07730046c123c011b008f0046c0234013706f5047a400ce002a003381de800ce05c2003381c1800ce10fa00338037800ce0b4a00338004800ce0cc200338156800ce078a0033823a800ce08fa00338242800ce091a00338199800ce082e00338006800ce08de0033816d800ce0036003383f5800ce057a0033804b800ce111200338013800ce03ea003383b9800ce08a600338047800ce06c208f6800ac01bc002b0285000ac0ef4002b02e1000ac0e0c002b087d000ac1694002b03d1000ac1ef4002b0009000ac11dc002b0661000ac0ab4002b039f000ac0f54002b0403000ac0f14002b0475000ac11f4002b0485000ac1234002b0333000ac105c002b000d000ac11bc002b0335000ac1f64002b02db000ac006c002b07eb000ac0b7c002b0359000ac11e4002b04a3000ac1844002b04b1000ac2384002b02a3000ac00f4002b0039000ac23f4002b0033000ac196c002b089d000ac0f3c002b094d000ac009c002b0459000ac11a4002b06f7000ac114c002b07e3000ac22dc002b0667000ac0d84002b0107042f40026055a0009843e8002605c2000981cf8002600de000981ea800260806000981de80026078a0009823a8002608fa0009824280026091a0009819980026082e000980068002608de0009819a8002605b60009800d800260fd60009816f8002606b2000983de8002608f200098251800260c220009825880026070600098155800260a420009800a8002608d20009837b800260266000983f1800260012009b801e8026e0072009b801b8026e11fa009b81e78026e0b4a009b81428026e00f6009b842c8026e0462009b822c8026e10ae009b82478026e08ce009b80238026e020e009b83c781d0a001302e10004c0e0c001306110004c12c40013087d0004c0ef4001303c50004c11d40013047d0004c12140013048d0004c0ccc001304170004c0cd4001300150004c11a4001307e30004c00340013046f0004c0b6c0013001b0004c1fac001301330004c0ab4001306f70004c01bc001303fd0004c17cc00130009004dc025c0137009b0051c06bc0885) (ReplayFast.packedGroup 3 0xb1000ec007400cf04c30033c165c00cf00610033c01f40cc100298221800a6019e002980d0800a6077a002981e2800a608ea0029823e800a6090a00298246800a606660029816f800a606b200298170800a6073e002983de800a608f200298251800a611c20029809a800a6025200298091800a6079e0029836c800a6053e00298061800a60052006782cb8019e099200678033802b600fe06608004c21f4001302e10004c0e7c0013006f0004c0f54001304030004c0ef4001303c50004c11d40013047d0004c12140013048d0004c0ccc001304170004c00340013046f0004c0cd4001303fd0004c17cc001302db0004c006c001307eb0004c0e0c001300090056c11fc015b090d0056c0104015b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x383000ec0024003b02af000ec0afc003b042d000ec17d4003b01a1000ec04e4003b08af000ec033c003b03d5000ec0b6c003b001b000ec1fac003b02df000ec0d64003b07bd000ec11e4003b04a3000ec2384003b08b7000ec045c003b0285000ec1174003b0443000ec00a4003b056b000ec04ac003b012f000ec1b64003b03cf000ec0a6c003b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x475000ec11f4003b0485000ec1234003b0333000ec105c003b000d000ec11bc003b0335000ec0ff4003b05f3000ec01bc003b02e1000ec0e7c003b087d000ec100c003b) (ReplayFast.packedGroup 0 0x3b03bd000ec0f14003b))))))
def a14 : List (Nat × Nat) := [(4,0x5d10d283fc1f0030), (10,0x35886cc34a11e04801840bc050018008003e00e), (14,0xba21a508f83fc1f009002f014409e020), (25,0xba21a507f83e018205f), (39,0x6941e20e406080bc03e00f), (70,0x1ac434a16008f02000c205e028808003e00e), (77,0x2c006102f01540a0020), (81,0x34a0ff078839005e00f), (84,0xd986941e20be05802040f2061)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2db000ec006c003b02e1000ec0e7c003b0383000ec21f4003b03f1000ec2024003b08fd000ec007400bb0009002ec1fac00bb02df002ec0d6400bb07bd002ec11e400bb04a3002ec184400bb04b1002ec20f400bb08e1002ec019c00bb0443002ec1cfc00bb0285002ec191c00bb07cd002ec11fc00bb02e3002ec07d400bb01f3002ec1f7400bb0453002ec119400bb08f5002ec121c00bb045f002ec117400bb0139002ec029400bb085d002ec159c00bb0185002ec05fc00bb086f002ec157400bb0089002ec017400ff0059003fc015c00ff0661003fc0f8400ff007f0054c1724015302910054c00ac015300f5025d4017e003a005f80048017e055e005f843e8017e05c2005f81cf8017e00de005f81ea8017e0806005f81de8017e078a005f823a8017e08fa005f82428017e091a005f81998017e082e005f80068017e08de005f819a8017e07fa005f82f98017e0fb2005f816d8017e0036005f83f58017e05be005f81ac8017e0f7a005f823c8017e0946005f83088017e0962005f81c18017e057a005f802f802a6054600a9801e802a6007200a9801b802a611fa00a981e7802a6050a00a98020802a608b200a9842c802a6113a00a9823f802a60dee00a98247802a6004e00a980fa802a603e600a983f1802a608a600a98495802a608ca00a98243802a606c200a98118802a610ce00a98233802a600ee00a983eb802a609ba00a9806d802a600b200a980a3802a602f604d4803dc060400f7017f026a401de020e00778170801de070600778308801de09620077843e801de077a007781e2801de08ea0077823e801de090a00778246801de06660077820b801de066a007783f1801de11c20077816f801de01de0077803b801ee0afa007b802e801ee00ae007b8330801ee07c2007b803f801ee0522007b8015812fa00bf03bd002fc0f1400bf0475002fc11f400bf0485002fc123400bf0333002fc105c00bf000d002fc11bc00bf02db002fc006c00bf07eb002fc04cc00bf02bd002fc007400bf0009002fc0abc00bf087d002fc0b8400bf039f002fc01bc00bf03d5002fc100c00bf0335002fc0ff400bf05f3002fc0b7c00bf0359002fc1ef400bf0479002fc128c00bf0611002fc12c400bf0383002fc238400bf005f003dc010400f7047f003dc1bdc00f707e5003dc1f8c00f70443003dc025c00f70285003dc068400f70889003dc216400f705f5003dc009c00f701f3003dc10b400f70453003dc121c00f70231003dc0d8400f70885003dc04140e85005f81de8017e078a005f823a8017e08fa005f82428017e091a005f81998017e082e005f80068017e08de005f816d8017e0036005f83f58017e0266005f815e8017e003a005f80048017e00de005f819a8017e10fa005f83ec8017e0c22005f82588017e05be005f81ac8017e05c2005f81cf8017e107a005f81c18017e0d46005f80338017e00be007b823f801ee0fba007b83f1801ee05d6007b822f801ee12420866802fc01bc00bf03bd002fc0f1400bf0475002fc11f400bf0485002fc123400bf0333002fc105c00bf000d002fc11bc00bf02db002fc006c00bf07eb002fc04cc00bf02df002fc0d6400bf02e1002fc0e7c00bf083d002fc0af400bf06a3002fc019c00bf0443002fc0a1400bf001d002fc002400bf02af002fc21f400bf03d5002fc100c00bf0335002fc0ff400bf05f3002fc0e0c00bf07bd002fc243400bf01f7002fc19ac00bf00a9002fc025c00bf007d002fc062c00bf0139002fc050400bf0955002fc02b400bf007b002fc10ec00bf0211002fc098c00bf02cb002fc1f3c00bf03c3002fc093400bf005f023d401ee03ee007b8037801ee050a007b8004801ee055e007b843e801ee05c2007b81cf801ee07aa007b8201801ee001a007b81c1801ee077a007b8432801ee0a3e007b803d802be0faa00af81ed81482015b035f0056c0d74015b02af0056c100c015b03bd0056c0f14015b04750056c11f4015b04850056c1234015b03330056c105c015b03350056c21f4015b06110056c12c4015b02e10056c0e7c015b03830056c1ef4015b02df0056c10e4015b05c70056c082c015b048f0056c2194015b02cf0056c0f1c015b057f0056c01fc015b037b0056c11dc015b07d70209401f6091a007d8199801f6082e007d8237801f60142007d82b4801f6024a007d8091801f608ce007d82e38214a00cf001d0033c002400cf087d0033c0b8400cf039f0033c01bc00cf03d50033c0ef400cf03c50033c11d400cf047d0033c121400cf048d0033c0ccc00cf04170033c003400cf046f0033c0cd400cf03fd0033c17cc00cf02db0033c006c00cf07eb0033c0b7c00cf03590033c20f400cf08e10033c1f9400cf01af0033c1f2c00cf047f0033c0bac00cf045f0033c243400cf09550033c04e400cf06650033c09ec1169001d800480076055e001d843e8007605c2001d81cf8007600de001d81ea800760806001d81de80076078a001d823a8007608fa001d824280076091a001d819980076082e001d80068007608de001d816d800760036001d83f58007605be001d81ac800760f7a001d823c800760946001d815f800760052001d823480076116e001d808b80076050a001d8221800760fca001d823f800760082001d8325800760266001d81de80076078a001d823a8007608fa001d824280076091a001d819980076082e001d80068007608de001d815f800760052001d823480076022e001d843e800760012001d80378007605c2001d815780076073e001d81ea800760806001d845b80076050a001d8221800760fca001d823f800760082001d81758007605b6001d800d800760fd6001d816f8007606b2001d841e800760d46001d81c180076085a001d81f48007608a2001d800e82552005303bd0014c21f40053006f0014c0b840053039f0014c100c005303830014c0024005302af0014c10b4005303e90014c1144005302e30014c11d4005303c50014c0fc4005308190014c1bbc005304430014c1f9408fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x47d0004c12140013048d0004c0ccc001304170004c21f4001302db0004c006c001307eb0004c0b840013039f0004c0e0c0013000d0004c11bc0013006f0004c0024003b005f000ec11a4003b03f1000ec2024003b0029000ec0074006707390019c00cc00bb02eb002ec1f2c08850029816d800a60036002983f5800a605be002981ac800a605c2002981cf800a6077a0029841e800a607060029814a800a60d4e002982eb800a6121a0029827680b8a003b03bd000ec0f14003b0475000ec11f4003b0485000ec1234003b0333000ec105c003b000d000ec11bc003b0335000ec0ff4003b05f3000ec01bc003b005f000ec11a4003b0029000ec086c003b0467000ec0494003b0217000ec123c003b) (ReplayFast.packedGroup 2 0x36077a000d817080036073e000d80048003610fa000d813f800360c92000d827780036112e000d81ec8003607e2000d816d800360036000d805e8003609f2000d80f68003603d6000d84258003604ce000d8134800360792000d8129800360f62054e8004c0ef4001303c50004c11d40013))))
def a15 : List (Nat × Nat) := [(4,0x2e886941fe0f8), (6,0x174434a0ff07e83c419e0b3), (20,0x34a0ff078839012000f), (59,0x5d12aa069429e06b027813407603701880bc03e00e), (61,0x14f07302040f2075037019c08c026), (62,0x197c2c010007883b81c00b005102000f207002f014004001f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x780fa8001e03e6000782288001e08a6000782328001e090e000783108001e1142000780838001e02e6000782c28001e0b02000784758001e0326000780b78001e06e2000782568001e0fae000780778001e01ee000782478001e0db2000781118001e01b204668002c0024000b02d50002c0ef4000b03c50002c11d4000b047d0002c1214000b048d0002c0ccc000b04170002c0cd4000b03fd0002c21f4000b07d90002c0b6c000b001b0002c1fac000b02df0002c0d64000b02e10002c0e7c000b07bd0002c11e4000b04a30002c1844000b04b10002c20f4000b03830002c2384000b03f10002c001c000b069d0002c1dbc000b02a30002c00dc000b073f0002c0a04000b047f0002c1c34000b06490002c191c000b00910002c07d4000b01f30002c0b8c000b04650002c121c000b04510002c114c000b08a10002c1f44000b03610002c1884000b00930002c02e4000b01730002c23ac000b01a50002c065c000b01930002c0644000b046f0002c05bc000b06b50002c1934000b09110002c0864000b048f0002c119c000b01450002c054c000b04ad0002c1984000b07530002c0e94000b07d70002c15ec000b05890002c19e4000b034f0002c00c4000b002b0002c0064000b06d90002c117c000b045d0002c0f84000b03cf0002c0014001b00570006c03840bb90007843e8001e05c2000781cf8001e07b2000781f88001e0012000781de8001e078a0007823a8001e08fa000782428001e091a000781998001e082e0007819a8001e07fa0007816d8001e0036000783f58001e0706000784708001e0f7a000782018001e04fe000784048001e0c920007844b8001e08fe000780068001e003a000782378001e11fa0007839c8001e000e00218221800860fca002180108008e005a002384258008e03f600238011800ce04ce0033847b800ce08ce003381e4800ce019e00338127800ce087200338132800ce03b600338129800ce08ee003382fa800ce035205ee8016c0ef4005b04750016c0f14005b087d0016c0b84005b039f0016c0024005b027f0016c225c005b047f0016c001c005b04430016c1f94005b000d0016c11f4005b04850016c1234005b03330016c0b6c005b001b0016c1fac005b04170016c0074005b046f0016c1ce4005b03830016c0fc4005b08090016c23f4005b06490016c0cd4005b03fd0016c2384005b04870016c13e4005b08f90016c02f4005b00cf0016c17d4005b01a90016c02fc0b31002380068008e077a002381e28008e08ea0023823e8008e090a002382468008e06660023816d8008e0036002383f58008e082e0023800e8008e08de0023839c8008e05c2002381cf8008e0706002381f88008e10fa002384048008e11fa002380048008e04fe002383248008e07b20023819a8008e0fb2002383088008e0962002384258008e03f6002381698008e04ce002381348008e08ca0023847b8008e095a002382368008e01be002380908008e004604ce8010c0034004303bd0010c0f14004304750010c11f4004304850010c1234004303330010c0b6c0043001b0010c1fac004304170010c00740043046f0010c1ce4004302e10010c0e7c004303830010c0fc40043087d0010c2024004308fd0010c00240043027f0010c1924004303d90010c0cd4004307d90010c1844004304b10010c086c004304670010c0084005b084b0016c07ec005b02d30016c099c005b02690016c23dc005b04ad0016c11b4005b00df0016c0484005b04cf0016c008c08c90021810b8008604360021815f80086000e0021822180086001a002181de80086078a0021823a8008608fa0021824280086091a002181998008605b60021800d800860fd60021820b80086003a00218237800860e720021817080086073e002181c18008607e20021843e8008610120021847e8008600120021813f80086112e0021832480086066a002181fe8008609f20021847c80086017a0021809c800860bea002180d4823ea000f000d0003c0ef4000f03c50003c11d4000f047d0003c1214000f048d0003c0ccc000f02db0003c006c000f07eb0003c105c000f001d0003c11bc000f07390003c0b84000f039f0003c0e0c000f03f10003c21f4000f08090003c23f4000f00090003c09fc000f08970003c11fc000f06490003c100c000f03d90003c0b54000f03350003c0ff4000f07d90003c1844000f04b10003c0b7c000f03590003c20f4000f08e10003c1694000f06470003c07d4000f01f30003c1f7c000f02e30003c1194000f08f70003c121c000f048f0003c1144000f04530003c24ac000f06250003c04e4000f00b70003c1884000f02bf0003c086c000f08fb0003c04c4000f06950003c119c000f01970003c0644000f01210003c11b4000f06d90003c09a4000f002d0003c1eec000f084d0003c15ec000f03450003c0e94000f006b0003c12b4000f06610003c0164000f00070010c1f74004300610010c117c004304550010c0f84004303810010c0084006700e3025b4001e00b2000780478001e006a0007816f8001e06b2000781708001e073e000781de8001e107a000781c18001e11c2000784798001e11420007822f8001e06e60007822a8001e07c2000781c08001e000e00338010812da003b087d000ec0b84003b039f000ec0024003b027f000ec225c003b02db000ec006c003b0017000ec08740c99000d81de8003608ea000d81e28003610fa000d817080036073e000d80048003604fe000d844b8003608fe000d8324800360706000d81f8800361012000d81ec8003608fa000d824280036091a000d819980036082e000d819a8003607fa000d816d800360036000d83f58003606ba000d81b08003605d6000d8229800360fba000d81718003609de000d822180036006e000d800b8003608de000d8006800760bea001d80d480076003a0033808e800ce023e00338247800ce10860466800ec0ef4003b03c5000ec11d4003b047d000ec1214003b048d000ec0ccc003b000b000ec04dc0141) (ReplayFast.packedGroup 4 0xf03bd0003c0f14000f04750003c11f4000f04850003c1234000f00050003c11a4000f00090003c0ccc000f04170003c0cd4000f03fd0003c21f4000f07d90003c0b6c000f001b0003c0b84000f039f0003c0e0c000f02df0003c0d64000f069d0003c1dbc000f07290003c0a8c000f00370003c0a04000f00070006c11bc001b07870006c193c001b07410006c0104001b06770006c1efc001b047f0006c2274001b06610006c0244001b00270006c181c001b0173036e4001e05b60007800d8001e0ede0007801b8001e000a000780068001e1102000780138001e000e001981b08114a001b069d0006c0ef4001b04750006c0f14001b087d0006c0b6c001b001b0006c1dbc001b00370006c1c9c001b047f0006c0244001b02e10006c0e0c001b03ef0006c0024001b02810006c0a8c001b047d0006c1214001b048d0006c0014001b04690006c1814001b07290006c1e2c001b09250006c1984001b006d0006c05cc003d0007816d8001e0036000783f58001e077a000781e28001e08ea0007823e8001e090a000782468001e0666000780028001e08d20007830a8001e0d3a0007843e8001e0ede0007801b8001e0e4e0007823f8001e0122000781518001e0012000783b48001e05c2000781c18001e07de000781408001e0c0a000783948001e05aa0007820b8001e066a000781fe8001e0fb2000783088001e0962000784708001e004e))
def a16 : List (Nat × Nat) := [(2,0x5d10d283fc19e00e), (3,0x5d10d283fc1e000e), (14,0xba21a507f83c41c20cf)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3330006c105c001b03350006c0ff4001b087d0006c0b6c001b001b0006c1fac001b06110006c12c4001b02e10006c0e0c001b02df0006c0d64001b08e10006c009c001b04510006c114c001b090d0006c0d84001b06210006c11fc001b07e30006c01a4001b02bf0006c003400330443000cc00dc003301a9041f400360012000d80038003604fe000d800280036004e000d8170800360706000d81de80036078a000d823a8003608fa000d824280036091a000d8234800360c22000d82588003610fa000d819980036082e000d819a80036121a000d823f800360fc6000d803480036057e000d816a8003608a2000d81fe8003608a6000d83108003606c2000d816d800360036000d83f5800360266000d81cf8003607aa000d8201800360b4a000d80fa8003603e6000d823280036090e000d80068006611ee0019845d80066020a0019845c8006610b20019811881d0a001b02e10006c0e0c001b03bd0006c0f14001b04750006c11f4001b04850006c1234001b04690006c1844001b04b10006c21f4001b03330006c105c001b03350006c1f8c001b07eb0006c04cc001b04030006c1f64001b02df0006c0d64001b039f0006c1ef4001b04790006c128c001b08e10006c23f4001b003d0006c00e4001b08590006c08c4001b03cf0006c123c001b04670006c1d0c001b04590006c041c001b00470006c01dc001b04dd0006c0164001b057d0006c01ac001b00750006c1984001b04550006c01840bd1) (ReplayFast.packedGroup 3 0x4690010c0b7c004303590010c20f4004304590010c0f34004300190010c215c00430117022f4006605b60019800d80066006e0019822180066001a001981de80066078a0019823a8006608fa0019824280066091a001980028006608d2001983f58006602660019800480066000e0019813f8006610fa0019817080066073e001981ea8006606660019820b80066066a001981fe800660fb2001983088006609620019816f8006606b20019847080066107e001980d4800660bea00198312800660c5a001984aa80066020a001982c2800660b02001983a781d72001b00090006c001c001b027f0006c0ef4001b03c50006c11d4001b047d0006c1214001b048d0006c0014001b04690006c0b54001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d5000cc1f6400330021000cc008c003300190015c218c0135002381de8008e078a0023823a8008e08fa002382428008e091a002381998008e10fa002384708008e10ae0023808b822ca004300090010c001c0043027f0010c21f4004302e10010c0e7c004303d50010c0ef4004303c50010c11d40043047d0010c12140043048d0010c00140043) (ReplayFast.packedGroup 1 0x330475000cc11f400330485000cc123400330005000cc11a4003307eb000cc04cc00330009000cc001c0033027f000cc21f4003302e1000cc0e7c0033))))
def a17 : List (Nat × Nat) := [(6,0xba21a507f82fc0c200e), (12,0x174434a0ff06002d013c06e03080d004000e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1218 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1218 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1218 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1218 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1218 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1218 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1218 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1218 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1218 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1218 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1218 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1218 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1218 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1218 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1218 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1218 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1218 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1218 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1218 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1218 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1218 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1218 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1218 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1218 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1218 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1218 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1218 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1218 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1218 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1218 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1218 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1218 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1218 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1218 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1218 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1218 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1218 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1218 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1218 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1218 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1218 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1218 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1218 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1218 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1218 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1218 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1218 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1218 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1218 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1218 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1218 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1218 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1218 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1218 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1218 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1218 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1218 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1218 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1218 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1218 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1218 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1218 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 28, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1218 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3996) : outRef i%2≠0 → outRef i/2<1218 ∧ newAt (outRef i/2)=i := by
  by_cases he0_31 : i<1984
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
    · by_cases he15_23 : i<1472
      · by_cases he15_19 : i<1216
        · by_cases he15_17 : i<1088
          · by_cases he15_16 : i<1024
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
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
      · by_cases he23_27 : i<1728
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
            · have h := routePg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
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
  · by_cases he31_47 : i<3008
    · by_cases he31_39 : i<2496
      · by_cases he31_35 : i<2240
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
            · have h := routePg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
        · by_cases he35_37 : i<2368
          · by_cases he35_36 : i<2304
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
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
            · have h := routePg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
    · by_cases he47_55 : i<3520
      · by_cases he47_51 : i<3264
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
            · have h := routePg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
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
            · have h := routePg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3996 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3996 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3996 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3996 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3996 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3996 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3996 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3996 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3996 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3996 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3996 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3996 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3996 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3996 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3996 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3996 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3996 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3996 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3996 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 2, newAt (1216+i.val)<3996 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1218) : newAt i<3996 → wantedMask (newAt i)=get4 s18 i := by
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
    · by_cases he15_17 : i<1088
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · have h := newPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
      · by_cases he17_18 : i<1152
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
