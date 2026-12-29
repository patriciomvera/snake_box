import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x7072e0d205bf0cf10464028fea0828212083900907481d707c901e3f84fc3062c51606cc1b2144050f06c5008057417c106c17705d817810601753f08111044813b04e8fc1006c41a3fa01520734157055823908e023704b41a907a81e906741983ef800405cc17205c4120047c11e else 0x40407cf141c50640f047313e47c613d894f13dc7c426844f81f1494e110c912423441010804241cd441f10784210d7c3500d248630d2834c218108c416d0494034223088105a412100c076c1df07781f840ecfc606387db06f47d906f07d806ec7d71cc417e3f1411405141440504fc4) else (if page < 3 then 0x2a503552b3901408a424a29eca79092cab92adcb222c78a772ad10914139013078508640f81c707181c22ab0aab404816429f014829a4a68421506c40f50254080fe33f2109f424105f41350111a686a8241ca3824209b51a2c8eb1a209a4284068a23a89a217085c5283c5c6427905e else (if page < 4 then 0x1cf110a43c90db42c108a41bd0424090fd043e10ce42950954195052405c6a31a846a01a44b262ca4b2b44210d93f38aca172c5ce1728ad717345c91730ba142510514058508441d0d812984ad129c4fd13eca9a424d05010b90ef43890d742bd08741b903f409d0233f303590d60353 else 0x2860ba830e911243b1056406c9b026bc9ae26e89bc26f512c44390df3f54c9a25a09a826a8b8c26acb8e309d12b44350de3f5091e255112443e9098415501a23c0b342cdc8ef2ce112944310dd410cacb21b086b21bc86e21b509741510191f4112843707901de47ca2a847cc4259053))) else (if page < 8 then (if page < 6 then 0x34b0d7407881e307901e507981940594166059c1683560a48292ca4d293913b44e913844c1127434d0ca42ad09b41ad0584074ff62ee0a3428cca3128c0a2f28e8a3c28eca3d28f913944dd12643f109a415d01c2880a1f2878a1d2ed0bb6310912d447d10f43810453f589cd2854a17 else (if page < 7 then 0x395ce583b0ce593b10ede2884eb83ad8eef2834a0938a4e9c3b74e9d2514e9a3b08e9923788db236885721647d33aacd873a9cea61ed87b734f8e9134f47281ca472a3724dcb38986741a0c67a19e0e15142850b38f4d7f35f84e6139c4e910c4e1734d4d34383ce0e10504151058dbe else 0x3354cc73e24cae32b0ee33b94ee63de8fa731ccc7231c0c6f3b20c3d3d38ea03a90ea23cc8fa12fe0bf62fd0e5b3970f552eacbae2eb0bad3d24b9e2e48e3238b8f2f38c0f732d4cddb3d4cf4336c8b192cfcb4b2cf8b472d28b493cf0e62295ca5f2950a612954a5a2974a5b2978a60)) else (if page < 9 then 0x12e44a0114c0f910243ae0e08a442c74f13299cf072908cdf332ccb932c4c9c3254c763130c4330ecc3130a0c1a2ff4bc22edcba92e70b8f2df4b592b74aa22904a1926f895524508f721c07e31d407371c786ad1a5c5cf148c5011120427102835e09401ca061c14f0414f0f3c44f12 else (if page < 10 then 0xe5036b0da0ccf321ccbf329cc5a31900fe2fa40d72fbcbd603f4a0027e80b928149e627508cd231c8d42290099221484a211083e213c83920848021fe07f21fac7a81e287171c6c6fe1b1066a1990073197866f189c61b184060717d85ab16945b0166458415b055914ec52f137c4e4 else 0x1778644176063b177462817545d217404bf13704bc1278498123048711d44a211a8461118045d1164c9e320cc5b0fd0cc23048be30f9c3e60facb7527ec3d227b89e70f44a0627749d50f409c9262c8c80ee83b922943b6221839d1dd07130fa46650e483910e403960e383950e30389)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x1c04cc32fe4b641c009fc1ba09e81b9c9d61b9898c1b7c97025688c922986cc221c6b61dd465c195c650193c6681924642190063f191863e199c63918e063718f064518d8625189062318a862218a462118646161854604180c60a17fc5fe17f45fc17a45e617945e419985db197c5d9 else (if page < 13 then 0x27889fe276c9f727a89da27489d127409d8273c9fd27209e9275c9c6260096a2634971258c958255c95625708c022e88b3232c8ab22888a1228089f22a08ca22608a722588832204889220088821e48761e207871e1878d1ddc7711da875f1d70c9f1c34c841c54be51bf0bd82f406fb else 0x49bd26d49a9266498525c4734bbe494524c491924046b4aa748d923148b1228464c9b348791822415214483d20a45906a7456450e4801150105d14608d5145079cc7b3138ca13218c042f6cbd42f34bcb2f9cbc52f68b703214c5d2da4b772f98b612f64bd12d80bc92d949f227b09e3)) else (if page < 15 then 0x2e7d1bc4a7129b2e111bb46e929a2d6d2984a5d1af4a592952b351a74a512932a4928f4a391944a3528c283928b4a2899f4a25288253517b4a1d28623951784a15284217d1714a0d2821ef916745992801abd15e49f927d1a1515b49ed27a16f115549dc4ef453036449cc0213385270 else (if page < 16 then 0x2a7418304640202a78a992a4c6d61af06b00dd43660d941c106e01b6068014704f813c049012101ec042008c1b906c01270090cdd4ab8cca47c52ad32c11ea47a4c7847952a947912a84a9cc7547692a647652a54a90c3347551d44a8d2a2474d1d22ff91cf4a8129f2ff11c24a7929d else 0x3c98e7939dce7639d4df037a4de834d8d2d34accff33dccf433c8deb360ccfe33d8cf333c4c8131e8c791f7c7e22af8c361d3ca831d34c22302cc021ab870c30e4704308c703148851f2e884472a004452e1c4262dbcb5f0d8c3f90f90ba72e203e22db8b5c2b60ab32ac41910618185))) else (if page < 20 then (if page < 18 then 0x3e70f9b21a0a1232e095347e11f747c91eb47e4ce30014f663648e3444fd2924a40fba3ee0eb13ec0e973a54fa23e68f983e58e7439ecf973914f853cf4f83388cf223884f743c80e073dacf69379cdf53e28f7537ccf6a3d30f3a3cc0f1733b8d123438f6c3424f4d3d20d083cc4f2c else (if page < 19 then 0x19fc1d837c8c6506988f218d4cf00654851065c1cf39ccb3a3d5cdc733a8b400890cd70098ed3238024e382ce7033bce7a33a0e662fdcce933ac60639a0bf23b48ce63c0424d2fb8ce5014c8dc339067939780d200f88d31a886a4001ca7f21681550844c671954c6631a0c6936e0011 else 0x3ef114b1c84d1a345c67119c0d0521502043334c772e00d192cc068c33d4200145c3510d74d13342c3272cec73b1ed4b983460c1d3790c63339cd6e37748d239c8ced31acb2f336c34333b0a5237e067337ecc8c1cbcdf9086c19a1a04c6d268c9021b5467c19f435b08085c43094dae)) else (if page < 21 then 0x33f4ac13820d0c1eccd07343401334508522c5c23c345462034089412190d16293cb1100001991ed0017006823b0034d0a3300cbe0ce05143400d012df034b04d43362e045b147451d047111c3306d19546c11be46f51b1455d14a458119645cd18d45f518a2dfd1a846a517a4a651e8 else (if page < 22 then 0x60345170c5c00cfcd11333020f0814cce2c40cfb0d3c7c7214c4fa20405c820c833933f0a392cf035a1fb0cf90d1833e1a70cfa343cb321e587b233e0d060d38d04003c2271c70a3f089822828ac210085c2153828c1937183293070a3234404e5282c69e086823a0d481e00cec213 else 0x4abc5c12cb05be13c42c613c03412900342340ccd02fc02180d002010864cde214022109e833a0cf4b200ad83280b1c7542c58216080c2be)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x106036c0af80cd0246018c18e807d01ea050c138803505de0cc403880410076016c0cc8029003204040c58051006e008c03c82f901ce04940968117001e083403f80ff028e019419980a3001600cc18c80f705e6011c01c8211027e024c025813700ae038400f808d02c2037406f80e301a6017c0ee8015 else (if page < 2 then 0x1f604740438231018e03ac06781e9014a004406c80fd05620b4404c8027052a03a409a803f005a032418a809d02ae05b408381930342079c062830500b2024404082fb017e005c00080090186000c0038005019600840bd80ef05ea00ac03d8131012e0c841838055020a043408981090222043c030800d else 0x2e905aa039417582e704a60a0c13f81b9027a009414082ed03ee08ac0e780d50382047c06081d90152034402181390036078c00980b5020605fc07680f9))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x74038013402502840a1028403102840a102840a1028401a00e804100080a100b805f002c048028402802840a100340a100480a1022403001b00a100bc011009c03400580a1028406b013802c01c0096009805200240a1021c02b01680000214076007c040005c05801540540158059 else 0x7007401fc080005003702840a1014008101e806e008c09e001000a001400600f80750284090000c08a01e403c014c06a01ec061015c08d016c0a102840a1028408402840a102840a1028408b028407700600a102840680284071012c0a1003805e028400802840a101f40a100fc05d) else (if page < 3 then 0x2080a101440a102840a102840a1028406602840a102840a1028400700f40a102840a1019c0a102840a102840a102840a1006c0a100d80a1003c0970284088003006d028404c028402102840a1028402200ec0a1023807e02840a100800a10114043010804602840440194047020c02a else (if page < 4 then 0x2840a102840a1024c0a102840a102840a1028407801880a102180a10284001028408c02840a102840a102440a102840a102840a1028408f02840a1028409802840a102840a102840a102840a102840a1028406302840a1028402d02840a101900a102840a100a40a102840a102840a1 else 0x2640a102840a102840a1028403502840a102840a102840a102840a102840a102840a102840a1026c0a102840a102840a102840a102840a102840a102840a102840a1028407c02840a102480a102840a102840a102840a102840a102840a10284010028401e02840a102840a102840a1))) else (if page < 8 then (if page < 6 then 0x2840a10170024028404f004c0a100cc09402740a002700a102840a102840a102840a1028409f028407202840a102840a102840a102840a102840a102840a102840a1028407302840a102840a102840a102840a102840a102840a1028406f02840a102840a102840a102840a10268095 else (if page < 7 then 0x2840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a1006403202840a102840a102840a1028404a02840390284015028406902840a102840a102840a1012406002840a1 else 0x2840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a1)) else (if page < 9 then 0x2840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a1 else (if page < 10 then 0x2840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a1 else 0x2840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a1)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x2840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a1 else (if page < 13 then 0x2840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a1 else 0x2840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a1)) else (if page < 15 then 0x2840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a1 else (if page < 16 then 0x2840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a1 else 0x2840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a1))) else (if page < 20 then (if page < 18 then 0x2840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a1 else (if page < 19 then 0x2840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a1 else 0x2840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a1)) else (if page < 21 then 0x2840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a1 else (if page < 22 then 0x2840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a1 else 0xa102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a102840a1)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x49014806401a00a004a0220026a02d014809708104042011c204101080760808403a0118f84763e1118f842e3c05e01f008003e01a00b003a3c09e02f00f804001f00d003a3c09e02f00f804001f00b003a3a1118e027007802000e806802800c8e02700b803c010007403400cba01d00d8036361158d8426361038d02680b403a00f006c02400ab603b00f806ed807403600bec03a01b005db00f8074037d807c03a01bf807403600b8c84463009802c00e004001900b0022c80e4032009b203900c8056c806402a009e4032015004f201900b8027900c805c02b900b805401317081c5812c03600f006002e01200345812c05601b006002e0120035700f805c00fb807c02e0078a840e2809402a00d00300150090013500e806402b11085c40120030010004401c00c004440120050018008002200e006440120050018008002200e004440120050018008002200c00451027804401f3c05e011007cf00f804401f3c02200f003cf008803c0173403a011006da01d0088037a011006802e1408a02500a803400e006002e1210384022009002800c002400c00492029008802648064022009a4032011004c9008802400f48044012007c8044012007,0xde30d7f0d520d240cf60cc80cb20c9c0c860c220bbe0b5a0b440ae00a7c0a4e0a380a220a0c09a8097a094c091f08f108c408980882081e07f007c207940767073a070d06e106cb0667060305d505a80592052e050104eb0487042303bf035b032d02ff02d102a302750247021a01ee018a0174011000e200b400870059002c0000) else (0x13b088ce817407a01f00f00760320154e817407a01f00f007603200d4e817407a01f00f007602a00d4e42373805c01e007203601a00a0031e408203900cf902080e40530407202900cf902080e406b0407203500cc101c80d4053e408203901bc101c80dc03304072037014c101c80dc06bdc07203700bf701c80dc06735096cd016807401e00d406402400a7501a809402bd407203500af501c80d404bc80d404a015d406602500af20350198056640b203900d8068033011004b881040620118203101480478810406202d820310168046080c405e0118203101780b65e12d97847e5e11d9784465c0ae03700f806002f015003a5c0ae03700f806002f013003a5a11f9684765a1119602b007803001680a804800c9602b00d803c01800b405400c9602b00d803c01800b404800cda03101680365611b95840e540aa03500e805c02b011002b580ec05e02bd602d015802f580ec05a02bec05a02b005eb01780b4057780b405600bec05e02d015e901c80a404bc80a404a00993840e4c0a601b00b8050027011001b380bc04e007dc05e027003de029013801e4a103,0xce50ccf0c6b0c070ba30b8d0b290afb0acd0a9f0a710a430a1509e709b9098b095d092f090108eb08870859082b07fd07d007a30776071206e406b60688065a062c05fe05e805d205bc05a6054204de04c804b2049c043803d403700342032c031602b202840256022801fb01cd01a00173014501180102009e0070004300160000)) else (if page < 3 then (0xc205102781268813c09a011c205102781369e111a701b80bc050027812808c00ecf027811c01f9e06f027811f3c0be04f023e7813c09600fcf037813c0979e05f027812f3c0de051027e7817c0a204fcf028813c08f9e051027812e9a12da684769a111a603300d805c028013409400ca584ae9611bd604f025802ed813c09600b9e04d025802f5813c09a04bb604f026812e92111a403200d0058028012408c008cf063813c08f3c092047003e7027812408f5c09e049023d1425745092d142374508bd1422b45084d1420741097d0425b4108fd0423b41088d0010004101f00f0070030010608104062021c102080f40638208102080ff0408203f018e0810407e039fe04101f807ff810407e02f8203f017807ff810407e037fe04101f80ee080fc07601f8203f01d80be080fc0760378203d0168076080f406a01dfa04101e80ee080f407601d9d84be7611f,0xa700a420a1409e609d0096c093d090e08df08b008810852082307f407c507960780076a075406f006da06c406960668063a060c05de05c805640535050704d904ab0495047f04690453043d0427041103fb03e503cf03b903a3033f031002e102b202830254022601f801ca019c016e0140011200e400b60088005a002c00160000) else (if page < 4 then (0xb303980ec06e034019c08c026b1854ec614bb18516c6133b184aec6125b1846ec6115b1840ec214db08506c212fb084b6c211fb08476c2111b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020fe05f027807ff817c0ae04ffe05f02d813ff81840be04fae854eba145ae840eb80dc03e01800ba05a02a0133e817409a01dfa06102e80770817409a01dfa06102e8137e81740b601dba05b0268077081740b601dfa06102e816eb612dad8476b6111ad03680f405e02e016c09401aac854eb2145ac03600c005902b0150090018ac03600f006002c81580a8018ac03600f005902b0150090018f20590248066c815c092019c205902b8126ae12dab8476ac0d603b01780b0057023005aa614ba9851ea6145a984cea612ba98496a611ba9845ea6115a9840f8814409e011c205102780468813c092011,0xa3c09d809c209ac09960980096a0954093e0928091208fc08e608d008ba08a4088e0878081407b0074c071e06f006c20694067e0668065205ee05c0059205640536050804da04ac047e04680452043c03d803c203ac034802e402800252022401f601e001ca01660150013a0124010e00f800e200cc00b600a0008a005c002e0000) else (0x7f03e81ec077fc0fa07b02dff03e81ec0d7790abde42937908ede42237807c02000f207603a01600717807c02000f207603401600717807c02000f20740340160071e40ee05901cf903b81a4073e40ee07501cddc2c7770a9ddc28b77081c081fc0f2077bb03d80f007703901980ac036fe07702b80dff81dc0ce037fe077033815ff81e40ee037fe07903b815ff81e40ee067ba858eea153ba8516ea103ba03d00f007503901900a8034fa07903a80d6e2161b88536e212db88476e2111fe06f02780bff81bc0ce04ffe06f035813f881bc09e02ffe071037813eda163b6854eda145b6846ed80ec03e01c00da06a0320133e81b409a02de206d02680b7e81c40da02dfa06d03580b7881b40d602db584b6d611db58446d40ea03d01b80d806b02500aad2163b48516d00e803c01c00d206603200a2d00e803801a40cc06402400a3c81a4092029f20710348127c81a40ce029b384b6ce11d,0xac70a990a6b0a3d0a270a1109fb09e50981091d08b9088b085d082f0819080307ed07d707a80744071606e806ba068c065e0630061a060405ee05d8057405460530051a050404ee04d804aa047c044e042003f203dc03c603b0039a0336030802da02ac027e0250023a0224020e01aa0194017e011a00b60088005a002c00160000)))) else (if page < 8 then (if page < 6 then (0x19e09f047821f3c13e08f045d6027012008d04502100199809c04802341140840066602b012008d0450210019980ac04e02341140840066602b01380900468210019940aa04d023811808b0056402601200890430210011900a8048022410c0840046402a01300890430210011900a804c02401120840046482a41320898103f81840830207f0388106040fe079020c081fc0fa041bf85f6fe179bf85c6fe167bf8586fe141bf84eefe12fbf84b6fe11fbf8476fe111bf842efc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafc0fe03f81e80ec06e02f00fbf81dc0be03ffe07703780fff81ec0be03ffe07b03780fff81ec0ee03fbe85e6fa171be8586fa14dbe84b6fa11dbe8446f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3e81ec0da05dfa07b03a8177e81ec0ea06dbd858ef615dbd854ef6145bd846ef6103bd03e80f807b03901a80b403afe07b02d80eff81ec0d603b,0xcf90cca0c9b0c450bef0b990b430aed0a970a4109eb0995093f091008e108b208830854083e0828081207fc07e607d007ba07a4078e07780762074c073606d2066e060a05a6054204de04b004820454042603f803e203cc03b603a0038a0374035e02fa0296023201ce01a001720144012e0118010200ec00d600c0005c002e0000) else (if page < 7 then (0xc105f82bc13f820bf05b827f0417e0b7057e082fc17609fc105f82ec15f820bf05d82dff017a0ba05a02b013803cfd06082f415b820bd05a82b7f41820bd05dfd02f81780bb05902a8075f40be05e02ec15409a01d6082e4152099c105c82d4153f20c105c82df041720b7054fa02e016a0b20520250069e20c105882a7c41820b1057e082c415e0a9ee05f02c015e0aa04700bbb817c0b0057829811c02eee05f02bc1540a604700baf01600ad055029011802cec05e02c015a0a404600b3a81740ac055828811402aeb05d82bc157760af055822fac15e0ad055dd82bc15a0abb805802a414c0a404400a3a01600a90530290110028e7057829c10fce0b7057829edc15e0a7043f202b01500a50510210049c80b405402941440840127202d01580a50510210049820a104c82470414209f048e0828413e099be050027c134096047007b7817c0a004f826812c01ede05f028013e09a047007b7817c0a004f825811c01edf04f826c12fb409e04e026c12408a00d6d02e813809b0490228035b60bb04f826f6c13e09b045dd827c13608bb8050026412c09404400636014009904b0250110018d805c028013209404400635816c09804b824810c016d705b827c12fae09f04b821edc13e097043eb827c132097b704f826412fa809c04c025412408400a6a02d01300950490210029a80b404e025412408400a6782bc13e08f,0x10040fd50fa60f770f480f190eea0e940e650e360e070db10d5b0d2c0cfd0cce0c9f0c490c1a0beb0bbc0b660b100aba0a640a0e09b80989095a092b08fc08a60850082107f207c3076d071706c106920663063405de0588053204dc04ad0457040103d203a30374031e02c80272021c01ed01be018f0160013100db0085002f0000) else (0x10007f83d81dc0de05f01fa000fd07d03d01b80bc03e7f83ec1d60db8003e41ec0f407402e00f10007c83d81d00d805c01e3fc1ee0d705bff83dc1ce0b7ff07c83dc16ffe0f907b835ffc1f20f7073c001e20ee07603a01a00708003c41dc0ec07402c00e10007883b81d80d005801c2000f107703a01a00b00387883bc19e0affc07683a81c80cc05601b3c41da0eb066f883a41920a9f907883a4153e20e907382a7c41d20e7064fc83c41d20e78003841bc0dc06c02800c10007083781b80d00500182000e106e03601a00a00306f836c19e09fe106f833c13fc20df06b833f801ba0da06a033013805cfc07003741b40d404e0173f01ba0da06a033013805cfc07003741a80cc04e0173841ba0db066fd03781b80db06502680b5f00d906b035019009802c7c83841b2099e106c8324133f20e106c8327841b20d704cfc83841b20d7f007003441980c80480143c41a20cf048f883841a20cfe1068833c19bdc0de068033c1940c60477703781a00cf065023809dde0cf047813fbc1be0cf027e7832c11e04fdf067832c09fde0d1067813f7c1a20cf027f5836c19e0cb80030417c0bc05c02c01410106082840830106082e4083820b90508106020c105e81070417a0a1020e082f4162041c105e82e4083820bf05881070417e0b9020e082fc17a041,0xf290ed20e7b0e4c0df50d9e0d6f0d400d110ce20cb30c5c0c050bae0b570b280ad20aa30a740a450a1609e709b80961090a08b308840855082607d0077a072406ce069f064905f305c4059505660537050804b204830454042503cf0379034a031b02ec02bd028e025f023001d901a90179014a011a00eb00bc008d005e002f0000))) else (if page < 9 then (0x3801300850300062e813008501d00627013008500e0063f012607c002f9821402758085016004e7010a01c009e7832c18204f02581079e04ee3831b8e046e0830382040ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05ddb02dec81675c0afaa055d1028e68137240937e03fbb01ddc80e6d406b66033af017d680b6ac0574e027a5012d1808e840433e01f9d00ecd806e640332e0179500ac9804e440231e00f8b005c480261c00f0a0058083fc1e20c18083fc1f20c18083fc1fa0c1,0x69a065e062205e605b705950566053704ee04d804c204ac04960480046b04560441042c0417040203ed03d803c303ae03990384036f035a03450330031b030602f102dc02c702b2029d02880273025e02490234021f020a01f501e001cb01b601a1018c01770162014d01380123010e00f900e400cf00ba00a50090006000300000) else (if page < 10 then (0xa304f00780277409801d00600273c09800f0060027fc0f304281fbf810a07e039fe03cc10a07cf807982140f1f80f004281f00e1e60f004281c3f01ca07c002ff038010a07e0307e03800f8060002f9838010a060e004281cc0c1f80d503e0017f817408503f00ebf017408503e00ebf017407c01d0017cc17408501d7802e810a07001d7002e810a06001d7f02b810a07e0177e02b810a07c0177982b810a02ee005702140c002ee0057018005c005ba057021407402efe05602140fc02cfc05602140f802cf805602140f002cf305602140595808503980b38015808503000b2e815808501d00b2d815808501b00b2d015808501a00b2b815808501700b3f015008503e00a38015008503000a3f810a07e011f98214047c0085030008eb010a02c011ff027810a07e00f7e027810a07c00f7e02780f801e002fc027810a07800f79827810a01eba04f021407401eb604f021406c01eb404f021406801eae04f021405c01eac04f021405801efe04e02140fc01cfc04e02140f801cf304e0214039380850398073801380850300072e813808501d0072b813808501700727010a02300e4f027010a01e00e7f026010a07e00c79826010a018,0xdc80d990d5d0d210cf20cc30c940c650c290bfa0bcb0b8f0b530b240af50ac60a8a0a4e0a1209e309a7096b092f08f308c40888084c081007d40798075c072d06fe06c20686064a060e05d20596055a052b050904da04ab046f043303f703bb038c0350031402d8029c0260022401e801b9018a014e011200d600a7006b002f0000) else (0xe504f008c03dc00a304f018003dc009e030008c03d4609e02a807b5413c02300f5d028c13c03a00f5d027807402300f57027805c02300f54027805002300f7e02600f806500c7e035413007c00c70035413006000c7802e813007001d0063f016c09803e00d8031f80ae04c01f005c018ba057026007402e00c5d02a013003a0140062e814609801d0062e813003a0118063f013c09803e0078031f009e04c01e003c018ba04f026007401e00c4f026004601e00c7e03e012607c03c7e024c0f8073fc078024c0f8070fc07801f00e0013fc072824c0f9f809303e0197f01c009303e0183f01c007c030004fc01c0070030004f941c0060009fe024c0f8055fc05d024c0f803afc05d01f0074013ba04981cc075e00ba04981c0075e00ba03800e8027ca0ba04980eae812606501d7002e812606001d7002e80c003a009dd024c0aa03afc05b024c0f8036fc057024c0f802efc05701f005c013f805701e005c013e0057024c0c002ee0057018005c013ba057024c07402ee00540180050013ba054024c074028fc04981f0047c00a3030004ff013c09303e007bf013c07c00f004fe013c07800f004fc013c07000f004f9413c01e009f002780c001e009ea827803c013ba04f00e803c013ae04f00b803c013,0xe980e690e2d0df10dc20d930d570d1b0cdf0ca30c670c2b0bef0ba60b5d0b140acb0a820a460a0a09c10978092f08f308b70888084c081007e107b20776073a06fe06cf06a00664062805f905bd05810552052304e704ab047c0440040403c8038c0350031402d8029c02600231020201c6018a014e011200e300a70078003c0000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x3941c0060011fe035414607ce006a828c0c1c00a30300157801aa060011fe02e814607c01d7e02e80f803a011f802e814607001d7802e80e003a011f002e814606001d7002e80c003a011fe02d814607c01b7e02d80f8036011f002d814606001b5d02d814603a01b7e02b814607c0177002b81460600177002b80c002e011dd02b814603a0177002a00c0028011dd02a014603a0147e03e013c07c03c007bf013c07c039807bf01e009e03e01c003df00f004f01e00e001efc07282780f801efc04f01f00ca01efc07002780f806000f7002780e606000f78038013c070030007b941c009e030007b8013c065030007bf01aa09e03e007bf013c07c02a807be013c07802a807bc013c07002a807b9413c05500f70035413c06000f7002780c005500f7e02e813c07c01d007be017409e03c00e803de00ba04f01c007401ee505d027807401ee005d02780c003a00f6a82e813c03a00f5d02780aa03a00f7e02d813c07c01b007b8016c09e03000d803d740b604f00e806c01efc05702780f802e00f7c02b813c078017007b9415c09e017007b8015c09e03000b803d5c09e02a80b803d740ae04f00e805c01eb6057027806c02e00f7e02a013c07c014007b8015009e03000a003d5009e02a80a003d740a804f00e805001efc05182780f801efc04f01f004601ef805182780f001ef004f01c004601e,0xfb60f870f580f290efa0ecb0e8f0e530e170ddb0d9f0d630d270ceb0caf0c730c370bfb0bbf0b830b470b0b0ac20a860a3d09f409b8097c093308f708ae0872083607fa07be07820746071706db069f0656060d05c40588053f050304c7047e043503ec03a3035a031e02d502990250020701be0175013900f000b40078003c0000) else (if page < 13 then (0x3c017407303800ebf01ca0ba03e00ebf017407c03280ebe01ca0ba03c00ebc01ca0ba03800ebc017407003280ebf01c00ba03e0180075c00ba0398180075e00e005d01c00c003ae507002e80c003ae005d01940c003afc06a82e80f803afc05d01f00aa03af006a82e80e003ae006a82e80c003ae005d01800aa03afc05b01f00e6036e005b01940c0036fc06a82d80f8036e006a82d80c0036e005b01800aa036fc05d02d80f803a01b7c02e816c07801d00dbc01740b603800e806dca0ba05b00e806df80f805701f00f002efc05701f00e602efc07802b80f80700177e039415c07c0177e02b80f80650177e038015c07c03000bbe01c00ae03c018005dc00ae039818005de00e005701c00c002ee507002b80c002efc06a82b80f802efc05701f00aa02ee006a82b80c002ee005701800aa02efc05d02b80f803a0177802e815c07001d00bb941740ae01d00bb801740ae03000e805daa0ba05700e805df80b605701f006c02ee005b02b80c00360177e038015007c03000a38015007303000a3c01c00a80380180051c00d50540180051ca0ba05400e8051c00ba0540180074028ba05b02a00740360147e02b815007c01700a38015c0a803000b8051f80f805181f00f1f80f803e01e0047f80a303e01cff01ca07c011fe038014607c0307e03800f8060011f0028c0e6060f0070028c0e0060f007001c00c0023,0xfea0fae0f720f360efa0ebe0e820e390dfd0db40d780d3c0d000cc40c880c4c0c100bd40b980b5c0b200ae40a9b0a520a0909cd0984094808ff08c30887083e07f507b90770073406f806bc0680064405fb05b20576052d04f104a8045f041603da03910355031902d00287023e01f501b9017d014e011f00e300a70078003c0000) else (0x13a89af35898730895f2b893726890f2188e71c88ba25f9781bc05e8b844989043586842184040d8183f7125c940ca0257ec3e3f8879fe70eefba1d3f4c39111cc700b801c72037ddf06ce2318c0160030d986a7a90cff3e195e54315110c400a00106282ff10dc3409a00d5fc2ebba85aa215850128014b5057e20f83811c00eaf841b060230019f80f803e01e00e7f80f003e01cc0e1f80f807281f00f1f80e503e01cff01e007c0380197f01f00e003e01e00c1f80e003e01cc0c1f80f007001f00e0060f007001cc0e0060fc07283800f8060fc07001f00ca060e507001cc0c1f80f803e01e00abf80d503e01cff01e00d503e01c3f01e007c0380157f01ca07c02afe03801aa07c0307e03800f806002af003540e6060f007003540e0060f007001c00c0055e006a81940c1ca0e00300157f01f00ba03e01e0075f80ba03e01cc075f00f005d01e00e003a,0xa690a510a390a210a0909f109d909b409900978096009480930090b08e708d008b908a2088b08670843082c080807e407cd07b6079f077b07570733070f06f806d406b0068c06680651062d05f105b50579054a050e04c504890440040403c8038c035d032102f202b6027a024b020f01d301a40168012c00fd00ce008500490000))) else (if page < 15 then (0x4b40da02d6da362895f6d1b1f6c1b165606b015b631ac44abb10d5e255d886b19501a8054d6069dd5c69bd38687126e9c344e9a343c980cc02668833989274419d74319ce4806401232f192f2e19272518d4477928c6f920c6b1d02e80758d8c478d0c431b02d806d888c1f880c1b1a02d0069838bf222fc1c5fbc185f98b815c02ebf45e5116dfa2f3df82f2c580ac0165e62e888a6f3174ef217462805400a2e916f4447740b76223ba05bd888144022b785a710fdbc2d4dba2d3c3c09e00f5a82c98876d41656d3164e1c04e0072ca15fc433648aff0c02600315f8ad2213848124012ad0555810108004a002000809fc4eb,0x79b07770752073a072206fe06d906b4069c0678066006480623060b05f305cf05aa0592057a0556053e0526050104e904d104ad0495047d045904410429040503e003c803b0038c0367034f0337031302ee02d602be029a027502500238021401ef01d701bf019b0176015e0146012200fd00e500c1009c00780060003c00180000) else (if page < 16 then (0x3481640932408e009a303180cc056024011c00d44032015009804800265024d5024cd024e6023ac0472808f6013b804ea0139602b005cb00d802eb00d802f600d005c7013801e3805c00f3805c00f3802400f7004801e5002d400b20058c0173005d801ec00b3f03f80fde48eff3e03f00f9df8ed2279efc76b9e01f0078ed4755139f683a989ce7207901cbab1d044e3d58e87d50e7e271ea8741ea473f9c01e0070e8472d135f42397f4039589afa01cb79f1cae6a07501ab971c644cfcb0e2e267e58719e54717e30703132f163808996640720193811bb44c3c08ddfc00ddb3003800c1bb8db225bddc6dbdd86d9,0x77e075d073c06e5069b06870673065f064c063906260614060205f005cf05ae058e056f054e052d050d04ed04ce04bb04a904980485047304620451042d041503f103cc03b40390036b0346032202fd02e502c002a80290026c0247022f020a01f201da01b60191016c0154013c011700f200ce00a9009100790055003000180000) else (0x668326cc147560a3a7051d2828ecc1272e09395049d3825c10f4e08f043cb823c10f4a08595042c682162410b46093a3045d182164c10b1608587042fb039f7039f5039eb02580afd81ac057b40d604bf606d035f7033809fb819c08fa40ce027ee069033f5032ed032d880e406a0330190045cc047cc0d79c047ac0cf94047ec0b601bb604b00dfb02e816fb815c02fdc0ae047b205700bf702c815ea8057a8156e8156a407202d01580a8012e6013b6013e605bb6057aa013e6055ae055da05d026ed026812ee81340974a06501a80b404c025802b4812401364092009,0x6ef06da06c506b0069b06860671065c06470625060305e105cc05b705a2058d05780563054e05390524050f04fb04e704d304b204910470044f042e040d03ec03cb03b703a3035903450331031d030902f502d402b3029202710250022f020e01fa01e601d2018801740160014c01380124011000fc00db00ba0099004200210000)))) else (if page < 20 then (if page < 18 then (0x6c4072e9c3398396e00f004001f40e206e028010405b7c07e02000fe07d03a017008203be5a0f207501fc0fa07bbe03f010007d03d01e40d804101af9313ff7f13ef6b13cf57139cff140d102481140860424080440120050018009f80f807a83c81c80d4ec05802b41540a40467d02f81760b2055026b9c1c6ce865fce465dfb079fa83cfec1d60abfb07783afdc1ce0a7e9073829fdc1d20e7f5072f68397a41cbe40ea0730390145ca0a3eb072ee836c137f60dd06dee836c197be0dd06dfb835c12fee0d7063ec835c12fee0d906bec835c18faa095dd06aec8357c81b40d606a024b6c127e60dbdb06bea824f6c1abda0dd066ee8334197d20d9064ec832418fc80d40660320109ca085d5042f283573410bca0cdd5066e4821794193aa0c9,0x90b08f308ce085d07ec07a0072f071706ff06e706cf06b7067b063105e8059f055605400528051004fb04e604c404a20480045e043c0427041203fd03c103ac0397037503530331030f02ed02cb02a9028702650250023b022601ea01d501c001ab01960181015f013d011b00f900bd00a80093007e00690054003f002a00150000) else (if page < 19 then (0x33c1820af050027c12601e8e02700b804101d808003e01d0067883bc1c80cf049fc83c41dc0eb07203401820b004981c2f014008203e01800b403e01a00880380173509980de04f017e8833c14009f049813c03de20e406a034419e0848a02e012807802a00e806802800e006002f041780bb05782b410a02cae04501b809403e01800bc05401a00700300178209e04e02040bc05c020808003e01d00d0038019fe0f2077839019e0a29a84cc07f037813f8e0d7067ef833c11ffe0e407083701a80cf06082801090007f83cc19e0be027cb815c06e035810407c02f016803a000ff079837817c07ef002c001e20ee07403401610007883ac1a00be05802bc11c02ede04f007fb02f81700b7059025bc81de0e406782bc145c80e106a034419e084fe07e03e01e40f0072028f901a80d106782441090007083541a00a08003841bc0d50500182000e4070835c1a80cf05002641090007203841bc0dc06a033c140084ee06f02f81600af051028013e08e04200b803d0007083781b00d00504001c20de06d834019a0a00304001e20ec0740340161b60cf065832010c084ff07983b81bc0bebe04f007c001c80e106f03701a80cf05002100c1d60cf065832014408604247008203b0100074034005c105b82bc1540a904700ba8813e09d04d8218109c20cf06082f813e096047007b7c1ae09fe406a03301680ac005e004001840bc05c02800c0040011002f703ac1820be05782a4144092047021005d6004001840bc0580280082c008003081780b805001055400500180099c0ae0478b01d60bc058029011802c88024009e03001000440180088002f010407c03c01c00c004001f00d003bc01ca0bf05001c3c01ca0a0038007bc01ca0a004d01c3c01ca0d605001c3c01ca0e005001c39419e09f049023e5c0ae03901b80c803e01d80dc06002f011004801c004,0x154614f0147f144313c6133d12ff12a9126011d6118010e910450ffc0fbe0f9b0f790f090ebf0e4e0e040df30da90d380d170cce0c850c3c0be60b9d0b600b160aa50a34099d095308ef08a5085c082007ff0781072b06d4067e063505d205b0056804eb0461040a03b303810360030802a4021a01de01a20166012a00ee00b20000) else (0x6c7079ec7109554011ec4042ec633982170603e01ee0f2077037819e0be05802bc14008500f5d004f021403de80bc05c02d410b1607042020ff04280b22005002080c005a01d008803a000ff07d037817c08503f70307f02140fc072ddc6c502d015b4d02177817c09f740b6042810407e01faf05682a81200858f02780fe04f020807c0340110077f02e813808503f007c0377007802000fe071036013c082011f305782b4154085008fe03c01da0ea042f9833810b200850084e010007f83dc1e40ee075833c1820b005782140fc070027f302000fe06e034019c0bc05701f009a2807b839c1600850144300b805002140f206102ce75042f4238c81a80cde40e106f835019e0929c02000f907883b81d60e406a03401600840386782bc1440920478213c81bc0d405f02dc14009f0490238117e40df06a033c13e092f207703901820be05782a4144092047021005de40f1077839019e0a28003c41dc0e8072035019e0b00424e010007d83dc1e40ee07203401600a20384b4256030817c09fc107f83e81ec0ee06f01fa20050027813406002d010007c023580a8052821304162093020eaf13389941277c0a0049823803db1c127abc126073c400bc05c024c05a029012eee357824ff01700a8050024c12007c01f00c004001f0074700b604d02080f003a011006002f3c17c0a0049807a000f107703a019a0b00385f81fc08003f81b80ae04f01f00dee008003881b80ca0309702b80dc03e01800bc0473c09300f5f027812601e9304900510278047f012008003e81e809e04d01e00c005a02000e804401de008003e81e80e206e03581700a00410180077f81bc0cf00078839019e0be05802bc12608e,0x136b1353133b1323130b12e6123f120d11d11186112210cb108c105a104210210fd80f9c0f2b0ed50e640e1b0ddf0dbd0d9b0cdb0c5e0c130bbb0ba30b710b280a8f0a4609c9098008e908a0082f07a30765070e069d066e063f060d05d105b90594053b0516047f040e03d2037b030a02c002690247021801da0129009200710000))) else (if page < 21 then (0x67028010b9c085025ef02f814009f04d025a4d06702162807402e01600850145f821739833810bb1caa811e04f017807c02000f807401c004e383a810b1602f01740b005702140599cc10a04eae042813c02200fe383cc10b6c0b404f021407201efd07882b410be608501a79833c10a031016f0010b820850408107f810a07e02779038010a06002742811404a01d80b403400e006002e2807c83c41820b004280a2aa013c02200f002554088014009e04101800b403a01100255411708401820a0042813c02200faa8110048014006002000e806402200e0026b033810bc707e02140f9f80ce04281f2760cf04f013c08203e01800b404001f00e8068023e00ba04f02140e001d00dde02c015a0aa042f502e815c0ab042c28156e007f03e81c409e04101680462005002080c005a01d008801e3805c02080b403a014008ec702d015ae8027010a01ce00261dde261dd825bdb625bd34065c6e23bd1224ddb0257d8e257d3424db24219ad0211b7421fc9023bbc8229c68237c1822fc40235d34055cea249d0c249bf022ddd86afd8e272,0xc8f0c6d0c4b0c020bde0b930b7e0b590acc0aa90a510a2c09f009cd09840955093308f708e108b20883084707d6077e073f06bf064c05bf059d056d053e04990443040703cb03b6035202ee0297027202400228021001f801e001c801b0019801800168015001380120010800f000d800c000a80090007800600048003000180000) else (if page < 22 then (0x155009e01f007801339955022008501800b4040011fc07903c01de0a0042813805a01dfe050027c10a07d030813c06002d00ed801f80ba042817809e03a00e80478410b0007f83c817608503f6ee08f027810a05e01f008003e01d00c803a140fa071037014006002d00e804401d0007f83f41e408503f4001e40cf04281f809df60ba04d8217cc13c08503f80c0023f00b604280e4053e40ce05e0214059f00b604280e40337808502700b3f017408501e8077f01e00bc04281c00591c04e017007802d01000740340119d042e4805d02d808203ffd079833c10a07e027f002140a204f008e0c05e02ec10a02e0166c02e0140099042d801c008003081780b804f0100047f010a07f03e81e40c205e02780ec06a01d008fc038010007903a01a00c205e02c0140070020d805e826410bf00e006c835810bfc0e0042817c09ffe0a004b82140e0028ff06782e015209704280a2000ff07903ac19e097042fe03c01da0bc042dc010007f03881a009e030008d88216aa04400a0030014808003a01100700126a133050410007f037017807c030017803b398214047fc0ba04f02140fc03f9a84cc17e09702000fe06e02f00f806002f0074d426612d095822208003f814009e03e0075f810007f039813c07d3c08003081780ae05001f008003e01900747813c05e01f00ec04001f00e803a140bc03c01d80e006002000f807401dec0be05c02dc14c09685032e8833c11fe20cf05782140219cc10a06a0335f810007f039817807dbe085ba00980428063cc17c0bc05d8268075b182c010104281840bc04f0105f81fc0f204f02140c205e028013c07c02000f003a7810a04f008803f4e02140c205102380465806501e00c005a00cb002000fa06102f013c04001d008dd008f027810a05e01f008003400e,0x148d144e13e8137812fb128a1275122b119e112110d7108d105e10150fd90f9d0f610f320ef60ead0e3c0e270de80d9f0d630d170cdb0c6a0bd30b3c0b0d0ad10a950a4c09f6099f096308ff08ea086a07de07b9077006d7064b06010577050604890440042b040903cd039b0351033c030a02c1025b01b6017a012e00e400730000) else (0x11c08003c81c0085027010405a01d008f9021409e03001680767810a06102f813ef01740b804f026010a07a030013c078030010007777058010a06102f014004001d00cc281840a204f01700426a13303f817009e04281f809e03e01e00c004001d00cd801f80b805002140c205e02780740230007f83c819e0aa04f021407f6007f02140fc04f00e8047fc1e40ef0578216b483f810a07ead20850304782000f205002140c004f01f00e404001d0075801f809804281840bc04f00e8046c011e07e02e813c085030813c07c01f00e804401dbb8d8a21e08f027809e03e01d808003a00ef204281feb482b010a02c9701fc09e03e01800bc05400e8501880b40380108003c810a03100e0047c814009f04281840bc04f01880b003a011ce6085030814409fe4085030013c06202c008500214021e4085038018009e02e0085f8079028410a02c01469d079021409d7409e04c02140fe04f01f00f0070030010007c03a00ebd05a02140c205e02780f806002d00e804401d1603f019e0bc05d0214058010,0xc1d0b9f0b560b1a0a760a0309ba09070889082507ce07920760073b06a30632058d050004de04ac0448040c03c2033802f902a30281022b01df01ad00fc00650000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1440 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4783 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x100000010004000100000000000000000000002000000000000040020000200020020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4784 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4784 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4784 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4784 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4784 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4784 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4784 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4784 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4784 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4784 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4784 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4784 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4784 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4784 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4784 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4784 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4784 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4784 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4784 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4784 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4784 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<4784 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 32, refAt (1408+i.val)<4784 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1440) : refAt i<4784 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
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
    · by_cases he17_20 : i<1280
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4784, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1440) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4784, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1440
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34e8080c2cec02030add0080c2974020304670080c01dc02030ab50080c11a402030a5b0080c2a0c02030af70080c2c84020304c70080c0144020301010118c28fc04630429007c404c602220131858e804c6074a01318549804c614ea013184f5804c615e601318574804c608c201318576804c615ea01318568804c6072e0131855a804c614ba01318234804c608ce0131852d804c610d201318432804c610ba0131842d804c610ae01318448804c614fe013184b3804c607fe01318098808c6021a0231820f808c614f602318194808c6082e0231855d808c6116e02318180808c6153602318462808c6147a02318227808c607e602318466808c607da0231856a808c60626023184aa808c61586023183ab808c6158a0231846d808c606a20231856d808c6152e02318263808c6096e0231811880dbe038a09848086c29d4021b0b1d0086c2a4c021b085d0086c2244021b09670086c0ffc021b0af30086c27ac021b0a5d0086c119c021b0b2f0086c2354021b08c50086c0fcc021b09e10086c127c021b010d024e404c614ea0131858e804c6074a01318549804c610ba01318448804c614fe013184b3804c607fe01318088804c613d601318579804c615d201318576804c615ba0131852e804c608ce0131803b804c6072e0131857a804c6156a0131854e804c608d20131852d804c6080e01318434804c610ca0131842d804c610ae013181b7804c6083e0131853d804c606520131820b804c615760131845b804c606020131854d804c6118a0131851e804c607e601318466804c607da01318189804c612aa01318561804c613aa01318562804c6159a01318471804c615b601318219804c609560131823a804c609820131825e804c6096e0131825d804c6046201318093804c60262090081b7c2b7406df0af501b7c2b4406df0a5d01b7c119c06df007701b7c104406df0ab501b7c11a406df0a5b01b7c29d406df0b3b01b7c0ebc06df01e301b7c07a406df01df01b7c049c06df002501b7c10cc06df039501b7c0f0406df049701b7c0dbc07e30a6501f8c126c07e303f101fdc03b4094503c1821980f0610ce03c1843180f0600d603c1855180f06082e03c1802080f060632047c81d7c2cec075f0add01d7c2974075f046701d7c01dc075f046901d7c296c075f0a8301d7c2bdc075f0b3101d7c129c075f0433055040446163a011181d28044615e6011185768044615260111853a8044613d6011181cb8044615ea0111855a8044611220111854e804460f1e011184f2804460ed6011185018044614ba011182348044608ce011184348044610ca0111842e8044609ca011183c380446097e011183da80446145a011183c68044611da011183c1804460f26011183bd804460f2e011184fb804460f420111846d804460f66011183ab804460ea2011183a5804460e8a0111839e80446140a0111808880ebe071603af857180ebe069e03af848980ebe14da03af84b380ebe157203af846280ebe085a03af81ff80ebe08b203af846880ebe136603af854d80d5202230af50088c1e1c02230a2d0088c1e0c0223077b0088c27dc022308db0088c1d5c022307510088c1d2c022307450088c2c74022303a50088c2bcc022304d70088c2ad402230a930088c2974022304670088c29d40223085d0088c224402230a7f0088c259c022303ff0088c0ebc02230ad50088c04440783010f01e0c0fc4078309f5026740ebe14ea03af858e80ebe074a03af854980ebe10ba03af844880ebe14fe03af84b380ebe07fe03af857a80ebe095a03af839180ebe0f0e03af851680ebe0f0603af83bd80ebe13ee03af846d80ebe0eae03af83a880ebe0e9603af83a280ebe0e7a03af839a80ebe0e5a03af839380ebe142e03af850980ebe164e03af838380ebe15e603af826b80ebe13d603af857480ebe15da03af856e80ebe15a203af852e80ebe08ce03af803b80ebe156a03af823480ebe14b603af84fc80ebe080e03af81d780f06163e03c1859280f0614f603c1809380f06157603c1809480f06118a03c185598272a075f0a7f01d7c2c9c075f070701d7c2974075f046701d7c01dc075f041101d7c2bd4075f046901d7c296c075f040701d7c219c075f086301d7c01cc075f012d01d7c2acc075f0a4b01d7c049c075f04b301d7c11fc075f043301d7c2af4063103a5857a80e9615a203a5852e80e9608ce03a5803b80e96082203a5844780e96147603a583b780e96080e03a5844280e96111603a5827b80e9613d203a5859480e96165a03a583c580e960e0e03a580ef80e960f0603a5852880e96004a03a583bd80e96004e03a583ba80e96002e03a5800980e960eda03a583b180e96122e03a583b480e96000a03a5850381d6a072f0b1d01cbc2a4c072f0a5d01cbc11a4072f046701cbc29d4072f0b3d01cbc11bc072f0a5901cbc237c072f046d01cbc29bc072f039701d2c2c34074b039301d2c2bac074b09eb01d2c2924074b08d301d2c22d407fd0397859e80e5e08de0397846f80e5e14de0397823580e5e14ba0397823380e5e15ea0397852b80e5e00f20397858380e5e163a0397852c80e5e15260397823480e5e110a0397842d80e5e111e0397844580e5e08220397800a80e5e150e039781e080e5e00d2039780af80e5e13da0397801180e5e081e039783fe80e5e0eb60397850380e5e0ed2039783b180e5e0386039781fd80e5e07260397820080e5e080a0397853f80e5e075e0397857d80e5e12c6039781d280e5e072e08a681fdc2c7407f70a5901fdc222c07f70aeb01fdc2bb407f70a7d01fdc291407f7022300ad40f0608de03c1846f80f0614de03c1852e80f0608ce03c1857a80f0614ae03c1803c80f06163a03c1852c80f06021603c1856b80f06152603c1823480f0610b603c1844780f06111603c1859f80f06072603c1820080f0614fe03c1852380f0612c603c180e280f06114e03c181e080fee15b203fb822280fee07f60b4181cb82d06083603bc859fc2974167f0467059fc2bd4167d) (ReplayFast.packedGroup 3 0x71d0118c2c8c046307150118c077c0463070f0118c292c0463070b03834040615c60101855a8040614ea010184348040610ca0101842e8040611220101853680406122601018216804060602010184628040611a203548031c2b7400c70a5d0031c119c00c700770031c2ad400c704690031c296c00c708690031c219400c70b3b0031c018c020304970080c129c0203034f0080c071402030a830080c1154020302a9014d4018e16760063856e8018e15ea006385688018e14ba006382338018e00ee006382088018e156a006382348018e14b6006384348018e10ca006380808018e03c6006380ef8018e0552006380368018e1546006380138018e00c60231825e808c609be0231814d808c608aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xad10118c01dc046304110118c271c046308dd0118c1d64046307530118c1d34046307470118c1cfc046304070118c0cbc046301010118c2814046307390118c1cf40463072d0118c1d1404630a910118c1d2c046307510118c1d5c046308db0118c27dc04630aaf0118c1dec046309fd0118c287c046307230118c28a4046307270118c26c40463) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa930118c2174046308910118c0e5c04630a5d0118c119c046304690118c04c40463038b0118c2b8c046309670118c0ffc046301110118c2bcc04630aed0118c2bd40463) (ReplayFast.packedGroup 0 0x118c29d404630b1d0118c0e940463))))))
def a0 : List (Nat × Nat) := [(49,0x1f80bc05d027810a07a030813c07c030016007402200e), (128,0x22c07b83c81dc0bc05d027c10a02c), (134,0x4001fe0f2067827810a03f), (136,0x10007902140c004f018007402200e), (152,0x100079028010a04f018007402200e), (280,0x100079027c10a04f018007402200e), (459,0xf204280c005a01d), (466,0x3f810a07e02780c003a011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d846280276021a009d84e58027607e6009d81f68027615ca0126803dc2b5c00f70063003dc28c400f7072d003dc1cd400f7073d003dc1d1400f7074b003dc1d4400f70757003dc236c00f7085b003dc11cc00f70709003dc1c4c00f709c7003dc237400f70759003dc1d4c00f7074d003dc1d1c00f7073f003dc1cdc00f7072f003dc217400f70487003dc1c8c00f70729003dc1c7c00f70719003dc1c3c00f7070b003dc1c1c00f70739003dc2c7400f70495003dc2bd400f7048d003dc297400f70469003dc119c00f70b0d003dc01ec013b009d005ac27bc016b0401005ac2bf4016b0493005ac077c0209009d856b8027615ea009d803180276091a009d852e8027608ce009d85868027600f6009d82088027608d2009d842d8027608e6009d8384802760e26009d84e38027611ba009d83ac802760ea6009d83a6802760e8e009d839f802760e6e009d83978027610ba009d8243802760e46009d8394802760e3e009d838c802760e1e009d8385802760e0e009d8518802760e5a009d839a802760e82009d839e802760e8a009d83a5802760ea2009d83ab8027611b6009d8535802761432009d852680276091e009d83da8027611da009d83d8802761122009d854e802760f1e009d84fb802760ef6009d83c1802760f16009d83c9802760f2e009d83d3802760f4a009d83cd802761622009d853980276163a009d824a802761526009d853a8027613d6009d85768027615e6009d8574802760926009d824580276020a009d80ef8027603ce009d801280276004e009d808880276083e009d853d802760652009d855d802760602009d83ce802760912009d804e802d6021e00b584ba802d202230b0d0088c2b5c02230b1d0088c125402230aed0088c124c022301050088c078c02230af50088c123402230a5d0088c119c0223007b0088c11a40223085b0088c11cc022307090088c1c4c022309c70088c2374022307590088c1d4c0223074d0088c1d1c0223073f0088c1cdc0223072f0088c2174022304870088c1c8c022307290088c1c7c022307190088c1c3c0223070b0088c1c1c02230a310088c1cb4022307350088c1d040223073d0088c1d140223074b0088c1d44022307570088c236c02230a6b0088c286402230a4d0088c27dc02230a1f0088c1dec02230a290088c26c402230a730088c101c022304850088c04340223006b0088c01b4022307d50088c1f7c122d0105856b8041615ea010582468041614ba010582338041600f601058518804160e5a0105839a804160e7a010583a2804160e96010583a8804160eae0105846d8041614d6010584fb80416143e010583bd804161452010584d8804161622010582348041614b601058442804161116010585658041603b6010580e0804160372010583b180416146601058511804160342010583b081d6a00c70b1d0031c297400c704690031c119c00c703970031c018c020b0adf0082c0e2c020b038d0082c2bac14fd006381cb8018e163a0063857a8018e1526006384e38018e11ba006383ac8018e0ea6006383a68018e0e8e0063839f8018e14ba006382348018e08ce0063852d8018e14ea006382038018e10ba006380318041613a201058586804160842010581c580416071e010581c9804160662010581998041615c6010580828044613d6011185768044615e6011180868044608c20111856e8044616020111859c80446140a0111839c8044616760111839e804460e5a011183a28044613e601118548804460e96011183a8804460eae0111846d8044613ee01118557804461622011184fe804460e4601118393804460e3a0111838a804460e1e01118385804460e0e0111857f8044614e2011185528044603c60111851980446037601dc8082c2974020b04690082c018c020b09d10082c2c34020b03330082c0cc4020b04670082c0e3c020b038b0082c1084020b03970082c2c74020b0af50082c2ad4020b09e50082c1dac020b0a030082c1e24020b08910082c2a74020b078f0082c1e44020b07950082c101c020b07c50082c13dc020b09e90082c2b04020b0b290082c1324020b04a90082c120c020b08f30082c1ed4020b078b0082c1c1c020b0a3f0082c1f0c020b07830082c2bfc020b04290082c1ef4020b077b0082c1ee4020b09f70082c1eb4020b08db0082c1e84020b07a30082c1d5c020b07990082c1d44020b074b0082c1d14020b01050088c2b3c0223096d0088c045c022309750088c2bc4022300bb005a4041614ba0105823380416155a0105827080416020a0b328031c0e5c00c70b1d0031c2ad400c70a930031c297400c704690031c119c00c70a750031c101c00c7085d0031c224400c703a50031c018c0223040f0088c2a2402230a510088c007402230a690088c007c022307070088c2cac022303570088c2c6c022303550088c0d14022303470088c2314022308d10088c0ffc022309af0088c0e4c02230ae901944018e163a006381d28018e15ea006385688018e14ba006382338018e00ee006381cb8018e156a006384e38018e11ba006383ac8018e0ea6006383a68018e0e8e0063839f8018e08d20063852d8018e080e006384348018e10ca0063842e8018e111e006384488018e00c6011181c6804460722011181c98044613de0111820080446080a0111820180446140a0111839c80446157201118472804460e7a01118396804461426011181a78044613e2011183a280446097e011182558044616360111826380446098a0111825c804460e9601118391804460e0e011180e28044601da01118121804460ea201118393804460eae0111838e8044611b60111838a8044613ee0111850d804460ef60111850f804461392011185148044603b2011184d88044603be0111856380446156601118228829da00c70b1d0031c0e9400c703970031c2a4c00c70a5d0031c11a400c704670031c29d400c709eb0031c2bb400c70af30031c118400c701110031c04c400c7038b0031c2b8c00c702310031c043400c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x467002cc296c00b30a75002cc101c00b3085d002cc216c00b30891002cc018c00b3048d002cc28c400b30495002cc1c4c00b30473002cc121c00b3072d002cc1c2400b30723002cc1cd400b30729002cc1cf400b3071f002cc1d1400b30719002cc1d2c00b3070f002cc1d4400b3070b002cc1d5c00b30707002cc236c00b309f7002cc29ac00b30a73002cc2c4400b3077b002cc287c00b30967002cc28a400b309b1002cc01ec00b30421002cc0e4c00b30aed002cc2bcc00b303ff002cc124c00b3048b002cc041c00b3009d002cc274400b30331002cc0ccc00b30485002cc043400b3047b002cc2bfc00b30aa5002cc28cc00b30777002cc0164016b03ef005ac0fd4016b0ae104874027600c6009d856b80276163a009d824a8027614ba009d82338027608d2009d803d802760726009d8576802760926009d8579802760916009d80838027614ea009d85498027610ba009d8448802761462009d8396802760e6a009d839e802760e8a009d83a5802760ea2009d83ab8027611b6009d85398027612ce009d81ff802760716009d82108027610b6009d8239802760e12009d838980276138e009d846e802760eb2009d83a9802760e9a009d83a3802760e7e009d839b802760e5e009d8243802760e46009d8394802760e3e009d838c802760e1e009d8385802760e0e009d839c802760e62009d855a8027614b6009d84348027610ca009d80828027603d2009d80ef8027615fa009d8489802760202) (ReplayFast.packedGroup 1 0x2cc2c7400b30af5002cc2b5c00b30a93002cc271c00b308dd002cc1d6400b30753002cc1d3400b30747002cc1cfc00b30737002cc1cbc00b30a5d002cc11a400b3))))
def a1 : List (Nat × Nat) := [(44,0x3c810a030)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6383938018e0e3a0063838a8018e0e1e006383858018e0e0e006385288018e15ea006385688018e15820063856b8018e09220063852e8018e08ce006382738018e00f2006385308018e08620063846b8018e11b2006382348018e14b6006385278018e15f2006380ef8018e09ea006385658018e088e006381fe8018e1606006381b68018e022604da802cc2b5c00b309c7002cc237400b30759002cc1d4c00b3074d002cc1d1c00b3073f002cc297400b30469002cc119c00b30b1d002cc016400c700630032c28c400cb04950032c1cb400cb07350032c1ce400cb073d0032c1d1400cb074b0032c1d4400cb07570032c236c00cb0a730032c019400f70b0d003dc2c5c00f7038b003dc0e4c00f70aed003dc2bcc16010065856b80196163a0065803180196092a0065802c8019614ba006582338019601920065806180196013a0b148031c2c7400c70a930031c297400c704690031c119c00c70a750031c018c00cb0065003dc11bc00f708df003dc11b400f70a6f003dc01ec014b0b0d0052c0e4c014b0aeb0052c27ac014b0a490052c234c014b08b501ff401ee00ca007b8535801ee11b6007b83ab801ee0ea2007b83a5801ee0e8a007b839e801ee00c6007b802c801ee163a007b852e801ee08ce007b8064801ee018e007b8061801ee013a007b8584801ee15d60a7e8032c018c00cb0a5d0032c119c00cb04690032c016400cb011f0032c049400cb0b1d0032c2bd400cb09c70032c237400cb07590032c1d4c00cb074d0032c1d1c00cb073f0032c296c00cb04070032c217400cb007b0032c274400cb0b0d0032c0cc400cb03330032c0e2c00cb03930032c2bb400cb0af30032c0194014b0b0f0052c2b8c014b0b3b0052c2c04014b0a050052c1ce4014b073d0052c1cb4014b07450052c27cc014b0a910052c1d2c014b07510052c1d54014b07570052c1d3c014b08db0052c27dc014b0aaf0052c2c44014b09fd0052c1c8c014b07270052c1c74014b07150052c1c3c014b070b0052c1c1c014b0aff0052c2a8c014b0aa50052c078c014b0a330052c06ec03b90065803180196163a006585498019614ea0065852e8019608ce006582348019600f600658586801960726006584f58019608c2006585798019615da006584e88019606620065802c801960246006580928019615ae0065855a8019614b60065842e8019611160065844880196018a0065805f8019616160065859d80196166a0065805a80196038a0065848c8019603c2006581548019605360065822a80196044600658052801960ec6006580328040614f20101852080406075a010184b380f9a016b0a45005ac13c4016b0a990269401ee00c6007b802c801ee163a007b855a801ee1122007b854e801ee0f1e007b8549801ee138e007b846e801ee0eb2007b83a9801ee0e9a007b83a3801ee14ba007b8234801ee08ce007b853a801ee10ba007b8064801ee018e007b8060801ee0186007b804e801ee13d6007b803d802d6071600b58584802d615c600b5839e802d60e8200b584b3802d60e8a00b5839d802d607fe00b583a5802d60ea200b583ab802d611b600b584fb802d60ef600b58500802d60f0600b58476802d60f1600b583c9802d60f2e00b583d0802d60f6600b584d9802d6139e00b5854d802d6118a00b5846880d52013b0a5d004ec11a4013b0467004ec0e34013b0401004ec101415b5007b8031801ee10ba007b8448801ee14fe007b84b3801ee00b2007b852e801ee08ce007b8064801ee018e007b855f801ee0186007b8060801ee0822007b8234801ee023e007b8092801ee163a007b855a801ee1526007b84e3801ee11ba007b83ac801ee0ea6007b83a6801ee0e8e007b839f801ee0e6e007b853a801ee13d6007b8576801ee15e6007b81ff801ee15d2007b853d801ee1512007b803d802761676009d804e802d603c600b58154802d6016a010185518040613e60101824b804060932010183988040613be010181a380406139608c4805ac29d4016b0b1d005ac018c016b0a93005ac0ffc016b007b005ac27ac016b0461005ac2bcc016b0aed005ac0164016b0a5d005ac119c016b00c3005ac0304016b00c9005ac1044016b0469005ac048c016b0ab5005ac296c016b085d005ac2244016b04bd005ac137c016b04d9005ac132c016b01c5005ac277c016b0347005ac0a6c016b08c5005ac1154016b08cd01f44027614ba009d82348027608ce009d852d802761646009d8598802761506009d81b3812d200f70059003dc297400f70467003dc030c00f700c1003dc031c00f70411003dc2bd400f70ab5003dc21a400f70863003dc217400f70891003dc12fc00f704b3003dc133c00f709df003dc0d1c00f708c5003dc234400f708cd01a04018e14ba006382338018e08d20063802c8018e023e006380928018e163a0063857a8018e111e0063851d8018e0ede006382038018e110a0063842e8018e11160063852c8018e09d6006382588018e09ee006384f48018e1582006385948018e0e46006383c58018e0e0e006383c18018e0ef6006384fb8018e0eea0063846d8018e0eda006383ab8018e0ea2006383a58018e0e8a0063839e8018e0e6a006383968018e0e4e0063838e8018e142e0063838a8018e143600638031801ee13a2007b8586801ee0662007b8199801ee0e36007b8386801ee15fe007b8578801ee03c6007b859b801ee02fe007b80bd801ee0eb6007b83b1801ee0ed20a068031c2c7400c704f70031c27a400c7078b0031c1e0c00c7077b0031c27dc00c708db0031c1d5c00c707510031c1d2c00c707450031c1cf400c707350031c1cb400c70a050031c2ca400c707070031c2bd400c70a590031c2b0400c704eb0031c297400c704670031c11a400c700590031c047c00c701250031c2b5c00c704070031c104400c70ad10031c294400c700c70031c030400c700c30031c2cb400c70b090031c135400c707330031c078c00c702d50031c2c4c00c709df0031c0d1400c70a8b0031c276c1501) (ReplayFast.packedGroup 3 0x9f70009c236c002707570009c1d440027074b0009c1d140027073d0009c1cd40027072d0009c1c9c0027071d0009c1c540027070f0009c1c2c002707070009c294400270af50009c2b44002704110009c223c00270a3b0009c1dbc002707750009c1db400270ad70009c124400270a5d0009c119c002704e70009c01e4002708850009c222c002700250009c009c002700170009c004c00cb07630032c245c00cb07690032c001400cb0a0703ad4018e00b20063827c8018e15ce006382038018e14ce0063846f8018e08de0063842d8018e08ee006383848018e10ba006382578018e0e46006384ff8018e13ee0063846d8018e0eae006383a88018e0e96006383a28018e0e7a0063839a8018e0e5a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1782488005e14ba001782338005e09ce0017803c8005e11ae0017846c8005e08d20017852d8005e0026001780ef8005e1596001785418005e088e0017827a8005e07fa001781b88005e0716001780318130a002704070009c016400270a670009c237c0027046f0009c216c002704770009c1c240027085d0009c12bc002707230009c27fc0027) (ReplayFast.packedGroup 0 0x5e15ea0017802c8005e14ce0017846f8005e08de001785608005e15ae))))
def a2 : List (Nat × Nat) := [(9,0x880214060011), (11,0x10007f0214060011), (44,0x1e4085)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1783a68005e0e8e0017839f8005e0e6e001783978005e002e00b582ad802d60aba00b5838b802d60e4600b5839481c7a00f70063003dc00fc00f7006b003dc16b400f7035d02c4401e605be00798085801e600ee0079800a801e608220079821e801e602fa007980c0801e602d2007984a2801e600f2007b813f801ee057a007b8165801ee05a6007b8163801ee0592007b8166801ee05ba007b8551801ee024e007b8488801ee150a007b84c5801ee0f9e007b84e1801ee07a2007b8223801ee146a007b847c801ee0fce007b8410801ee082a007b8021801ee01aa007b83fc801ee026e002e803cc016400f308dd003cc1d6400f3043d003cc251400f30169003cc060400f3017d003cc061400f302df003cc042c00f30077003cc005400f30411003cc1d3c00f30755003cc1d2c00f30745003cc1cf400f30735003cc1cb400f30a13003cc01ec00f303d1003cc01e4016b0447005ac1c1c016b09fb005ac0294016b0395005ac10cc016b0127005ac04a4016b012b005ac04bc016b02d3005ac2444016b0a35005ac2a14016b0aa7005ac0aec016b02bd005ac1f3c016b07e7005ac2084016b027b005ac09f4016b07f9005ac07e4016b0195005ac20ec016b081b005ac113c016b0847005ac2104139900a580098029607a200a5849d802960e9e00a5850a802960eae00a5846d802960eba00a583b2802960ed600a58501802960f1200a584a280296135200a5801380296013a00a58031802960e5600a581ae8029606b200a5833b802960f5200a5833a802960cfe00a58317802960f1e00a583da802960f2200a58476802960f2a00a583d9802960f4200a583d1802960f3200a5855880296024e00a58079802960d0200a581da80296076200a5844980296127208a6804ec1c34013b055d004ec286c013b0723004ec1c54013b0727038e401ee0e9e007b850a801ee0eae007b846d801ee0eba007b83b2801ee0ed6007b84e1801ee12c2007b84ce801ee1342007b84d4801ee0a62007b829a801ee0a5e007b83c5801ee0f6a007b81ca801ee0f1e007b84c0801ee11da007b8219801ee0f26007b84d3801ee0a36007b83d8801ee024e007b83cb801ee0f4e0ab0803cc1d3c00f30059003cc237400f30759003cc1d5400f3074b003cc1d1400f3073d003cc1cd400f30a13003cc1cb400f3043d003cc251400f30169003cc060400f3017d003cc061400f302df003cc042c00f30077003cc005400f3041d003cc104400f3093b003cc0f4400f30447003cc019400f30395003cc10cc00f30127003cc04b400f30129003cc04ac00f3012f003cc0b4c00f30911003cc28d400f30ad9003cc2a1400f30aa7003cc0aec00f302bd003cc1f3c00f307e7003cc208400f3082f003cc09ec00f307f9003cc07e400f30195003cc206c00f30255003cc20a400f3083b003cc01ac0ae500658392801960e3e0065838b801960e9e0065850a801960eae0065846d8019613520065801380196002e00658031801960e56006581ae801960be200658299801960bde00658384801960e4600658385801960e4e00658387801960e3a07148031c104400c700070031c03bc00c700290031c04a4024d005983af8016614120059851182622004f03b70013c1d6c004f00250013c1d84004f08890013c288c0ec5002580098009612820025845380096077e0892800bc1c34002f04fd000bc1c44002f070b03844004e14ba0013853a8004e08ce001382348004e00b20013846c8004e11ae001384ff8004e13a6001385338004e13ee0013846f8004e11b6001382378004e0eae001383a88004e0e96001383a28004e0e7a001385028004e004e001380098005e161a001780128005e0716001781c98005e12ba0017800b8018e14be006385808018e08c603fc8009c216c002700590009c11dc002707090009c2174002704af0009c1c8c002709ff0009c27dc002708db0009c1d5c002707510009c1d2c002707450009c1cf4002707350009c1cb4002707270009c1c74002707150009c1c3c0027070b0009c1c1c00270a050009c299c002708df0009c11bc00270ad70009c1244002709d30009c2bd400270a930009c2974002704690009c29d4002704070009c2b4400270a510009c004c00c704650031c256400c709330031c2b4c00c709ef0031c101400c704570031c13d400c70a5f0031c2bbc09dd0027802c8009e11460027857a8009e15ae002784478009e11160027822380f1a004b0b0d0012c2974004b04690012c2744004b03310012c0094004f04670013c0e2c004f00590013c29d4004f043505474009600b2002584518009615ae0025842d8009610b20025820d80c8a002f0059000bc2984002f0a5d000bc119c002f0469000bc004c002f0b0d000bc2744002f0333000bc1204002f00eb000bc101c002f085b000bc11dc002f0709000bc2174002f04af000bc1c8c002f09ff000bc27dc002f08db000bc1d5c002f0751000bc1d2c002f0745000bc1cf4002f0735000bc1cb4002f0727000bc1c74002f0715000bc1c3c002f070b000bc1c1c002f0a67000bc237c002f046f000bc0cc4002f04a1000bc2bfc002f04f9000bc046c002f038b000bc2bd4002f0ac1000bc2b5c002f0491000bc139c002f0079000bc0424002f0a5b000bc29d4002f0aa1000bc243c002f0b05000bc106c151d0013857a8004e00b2001385338004e11be001382378004e15820013856b8004e09220013852e8004e08ce001382738004e00f2001384ff8004e004a001380098005e002e002780ef82a32004b0af50012c0164004b0a670012c237c004b046f0012c2b04004b04f90012c27fc004b09f70012c236c004b07570012c1d44004b074b0012c1d14004b073d0012c1cd4004b0a130012c2b5c004b04910012c139c004b0a610012c274c004b0ab50012c2974004b04690012c119c004b0a5f0012c0324004b00c70012c0304004b04c30012c13bc004b04d10012c298c004b0a530012c275c004b04f50012c13cc004b03450012c2b2409b5) (ReplayFast.packedGroup 4 0x1e600260079816f801e602160079803b801e6002a0079803c801ee13da007b8039801ee0252007b8034801ee015a007b805b801ee0472007b8150801ee058e007b8093801ee150a007b851c801ee154e007b8219801ee072a007b84d4801ee0182007b84a1801ee00f600c3813f8030e154600c3815e8030e057e00c3811a8030e046600c380418030e107600c381268030e017e00c382238030e125e00c381e88030e0756090a805fc0b7c017f0a35005fc23e4017f0821005fc116c017f00d5005fc099c0489008382158020e0fde008383f6802aa00f70013003dc26a400f700c1003dc250c00f7007b0041c252c010703ab033b401ee1352007b8060801ee017e007b8383801ee1286007b8085801ee00ee007b800a801ee083a007b849d801ee07a2007b805a801ee088e007b851a801ee15b2007b83e8801ee00f6008382aa8020e0ace008380278020e06ba008381ad8020e122e008382af8020e0ac2008380418030e046e00b28060c270c0183039904a2402fe002600bf84a1802fe017e00c184978030607a200c181d5819da017f0013005fc26a4017f010b005fc01dc017f0015005fc1074017f0447005fc28d4017f0ad9005fc106c017f007b005fc005c017f00b5005fc24ec017f094b005fc0eac121100b584d4802d6077200b581d9802d6016a00bf81db80092016b0907005ac19e4016b035d005ac03c40c35001783a78005e144a))
def a3 : List (Nat × Nat) := [(9,0x85), (11,0xad20ba04c0248074018), (18,0x4001e40e407083741a80cf0640280132092), (19,0x67308003c81c20dd06c835019e0a004c8248098048), (44,0x33a814409e011), (49,0x20008203e01e00c005202000c804401c00c), (50,0x1740ad222808003c81c20dd06c835019e0c105d02c4140080038013009004101f00f0074030010004401c00c), (60,0x8003f81f80f2070833c1820be05e02e814009e03f81f40c005e027810407c030016807402200e), (65,0x25803c01800b404600c), (78,0xba00ba04c00e8044018), (82,0xba022808003c81c20de068033c1820ba058828010007f03801b80c005e026012008203e01e00e8060022010004401c00c), (90,0x8003c81c20dd06c835019e0c105d02c41400990380104074039), (95,0xbe05d02380fc03f81f40ee072032017008203b01c80b403a011), (96,0x8003c81c20df067828012404f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b0087c0b7c021f010b0087c01dc021f00150087c043c022f0073008bc04a4022f0069008bc02b4022f02a1008bc0b1c022f0aa3008bc049c022f0a85008bc020c022f0aa7008bc0af4022f02bf008bc2634022f0235008bc08cc022f00c1008bc20ec022f0943008bc0934022f00bf008bc111c022f092f008bc0f44022f03ab04854043e0822010f803b8043e0216010f816f8043e04fe010f84c38043e002a010f84f68043e1222010f821e8043e0302010f80b48043e0f9e010f815e8043e0596010f81698043e0592010f81668043e05ba010f85518043e024e010f85428043e131a010f80608043e07a2010f82238043e11f2010f851a8043e103e010f806a8043e0fce010f820a8043e0086010f83fc8043e026e002e8063c01e4018f04370063c0b7c018f074f0063c2854018f07570063c236c018f075d0063c1d94018f076b0063c280c018f00c70087c19b4021f06630087c1e1c021f06610087c19ac021f06710087c1e3c021f0a2d0087c1e34021f076f0087c1ed4021f07830087c1e4c021f07730087c23b4021f077b0087c1df4021f07970087c1de4021f07b10087c1dd4021f07a70087c1e14021f07a50087c1db4021f079b0087c1d9c021f07690087c1d84021f09890087c2aa413d900c7803c8031e070a00c7803d8031e05be00c780858031e002a00c780638043e015a010f81638043e150a010f80878045e022e011f844f8047e01820942808bc004c022f0437008bc0444022f094b008bc0eac12190111800980446154e011183da8044611da011183d8804460e9e0111850a804460eae0111846d804460eba011183b2804460ed6011181e880446079e011184e1804460742011184ce804460a620111829a80446136a011181f3804460f16011183c780446112e011183c980446134e01118449804460f2e011181ef804460f4e0111847b8044612ca02bc8087c004c021f00690087c10dc021f010b0087c01dc021f00150087c1074021f08ab0087c111c021f0a350087c0404021f01070087c252c021f03ab04864041e1156010780848041e020e010f80868043e0182093a8086c004c021b08830086c0edc021b08970086c159c021b055d0086c26dc13690109822380426115601098452804260a620109829a8042612f6010981e180426113603e68083c22ac020f01050083c2434020f002502b340416020a010784638041e119209368082c004c020b08ab0082c0094020b08930082c1574020b089b0082c26dc07cd01018009804060252010180938040600e6010180318040601e60101801f8040600d6010182ba804060b56010182d6804060b5e010182c480406136e010181ed826d201df02df0077c2a9c01df00150077c042c01df00830077c2a1401df00770077c10ac01df041d0077c10f401df017d0077c060401df01690077c251401df02bd0077c0aec01df027b0077c09f401df00c30077c28d401df00670077c111c01df081d0077c0a5c01df07eb0077c0f4401df00a70077c270c01df07d30077c263401df07f90077c01ac01df01950077c20a4103500c383e88030a018f074f0063c2854018f07570063c236c018f075d0063c0e14018f03830063c10dc018f007b0063c0b7c018f010b0063c01dc018f00150063c1044018f09ed0063c2444018f043d0063c05f4018f01810063c05a4018f00590063c1f3c018f09450063c2374018f07590063c1d54018f074b0063c2844018f07450063c1cf4018f0a0f0063c1cd4018f072d0063c0314018f01270063c031c01df03d10077c270c01df09a30077c14a401df076f0077c1dd401df076d0077c1d9c01df07690077c1d84131100c784a28031e081600c783a78031e142a00c783ab8031e11b600c781c18031e088e00c78063803be013a00ef8064803be018200ef8013824ea019308710064c21cc063100c783e78031e086e00c780858031e00ee00c7800a8031e01ca00c780208031e008600c780008031e0e9200c7851a8031e06f600c7803a8031e017200c780578031e0e7600c780358031e150a00c780418031e163200c782d28031e0a0600c783fc8031e012600c780998239a013b055b004e40316128a00c5816f80316021600c5803b80316002a00c5821580316083a00c5809580316025e00c5816980316150a00c5804180316154e00c5815e80316057600c5813d8031604fa00c5806180316146a00c5803380316088e00c5840e80316052e00c583f58031607a200c583fc80316014e00c584e180316074200c580fc80316032a00c5829880316133e00c5841d80316103600c5828b80316108e00c5829a80316002600c584da8031608a200c581ec82732018707e70061c2084018707f90061c07e4018701950061c20ec0187081b0061c113c018708470061c210413990079816f801e602160079803b801e6018600798089801e604fe0079803c80316018a00c781ca8031e086600c780938031e025200c781698031e13da00c780b480af2018b027f0062c044c018b007b0062c0b7c018b00770062c0314018f02bd0063c08dc018f01690063c27b4018f00730063c2a8c018f05c50063c0d6c0b2d00c5816580316059e00c58551803160b8a00c581ad803160b2e00c5804882c62018700130061c01ec018700c30062c0464018b01150062c046c018b05930062c167c018b098b0062c15d4018b05a70062c16ac018b05ad0062c16a4018b09bf0062c2534018b035b0062c252c018b03550062c254c018b033d04624030e0e9e00c3850a8030e0eae00c3846d8030e0eba00c383b28030e0ed600c385018030e05be00c3803c8030e0cda00c383318030e0f0e00c383308030e0cd600c383388030e0f1e00c385168030e0f1a00c383b78030e0f6a00c383c18030e0f2600c383b98030e11da00c383bd8030e0efa00c383cb8030e0ef200c383d88030e0eea00c383d38030e0f0a00c383d28030e0eda00c383cd8030e0ece00c383b48030e0ec200c384c48030e155209ec803dc061400f70a39003dc08e413d9) (ReplayFast.packedGroup 4 0xc783c78031e0f6a00c783ab8031e127600c781e88031e0f7200c7846d8031e088e00c783d68031e0eba00c783d08031e0eca00c783cb8031e0ed600c783c98031e140600c783b98031e0f1600c783c48031e0ef200c783c18031e0f2200c783c28031e0ef600c783be8031e0f2a00c783cc8031e0eea00c783d18031e0eda00c783b38031e0ed200c783b08031e131200c784f68031e155200c784b48031e05c200c780298031e0d0a00c783bf8031e076a00c781df8224a00f30013003cc042c00f30077003cc005400f302df003cc01ec00f300790063c10dc018f03850063c031c023f027f008fc043c023f0117008fc01cc023f00ad008fc0a84023f02c7008fc2a8c023f0a85008fc020c023f0aa7008fc0af4023f02bf008fc16cc023f05c3008fc16d4023f0507008fc1714023f0457008fc08dc023f0235008fc08cc023f0971008fc0f9c023f0597008fc20ec023f0455008fc0dec023f01fd008fc0a6c023f05a1008fc06fc023f0259040d4045e08220117803b8045e02160117816f8045e04fe011784c38045e00f60117800a8045e0856011784f68045e12220117821e8045e0302011780b48045e0f9e0117815e8045e0596011781698045e059a0117816e8045e1546011780938045e150a011780418045e0b66011782e18045e0afa011782e28045e0ff2011784db8045e07ce0117809e8045e08aa0117814f8045e014e011780698045e084a01178046801fa021f00130087c09fc021f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc7800a8031e083a00c783348031e0cce00c783a78031e0b6200c783398031e0a7600c7833e8031e0d0600c7833d8031e0ede00c7850a8031e023600c780608031e1296) (ReplayFast.packedGroup 0 0x31e002600c783e08031e11e200c783de8031e00ee))))
def a4 : List (Nat × Nat) := [(60,0x10007f03f01e40cf06082f01740a004f01fc0fa06002f013c082030016807402200e), (61,0xfe07d038813c082030016807402200e), (78,0x5d005d0260074018), (97,0x10007f03b81c80dc06a03201780b404c02400f8044015), (98,0xc4014108003f81e40e1068033c1780ba05c02c014007f03e81c00dc06002f013c09804802080f80740300168074022004), (99,0x8003f01e40cf06082e814009e03f81f00c005e0278104074030016807402200e), (100,0x1700a004c824c110018), (119,0xbf04b023c11c08003f81e40e1067828013c07f03e81800bc051027810407c030016807402200e), (128,0x222100079035019e0ba058027810007002f010407c03c01d00c004001900a804401c00c), (130,0x4001e40f107083741a00cf06402e81600a004901c0074018), (131,0x8003f01e40e106e834019e0bf05d02c014009c038013c074018), (132,0x4001f80dd068033c1740b004e024c0e003a), (134,0x8003c81c20d906a033c1920ba05801c0074018), (135,0x10007f03f01e40e1067828013c07f03e81800bc04f02080f8076030016807402200e), (136,0x2fc10007f03c81c20dc06a034019e0ba058028010007f03e81c00c806002f013c07c03a), (139,0x22010007f03f01e40e006782c013c07f03e81800bc04f02080f8076030016807402200e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x690062c2b64018b041b0062c29ec018b03290062c0bf4018b086b0062c0c04018b05db0474402d6083e00b584cb802d60e9600b58508802d60e8a00b583a4802d6141e00b5839d802d6060200b58194802d6137a00b5820d802d6117e03208016c1d3c005b0a150016c1d5c005b08db0016c1d74005b07650016c1dac005b0a030016c01ec005b02df0016c0144005b010b0016c01dc005b00150016c00b4016b0129005ac01a4016b00ad005ac0b1c016b0127005ac2a14016b0aa7005ac1ed4016b08ed005ac1ec4016b07a5005ac01e4016b066d005ac198c016b0787005ac1984016b078f005ac28b4016b078d005ac1dbc016b0783005ac1e4c016b0773005ac1dec016b077d005ac1e5c016b079b005ac1de4016b0775005ac1e9c016b0785005ac1db4016b0aa9005ac1d9c016b0769005ac1d84131100798219801e6083e00798085801e600ee0079800a801e6083a007981e5801e6128600798052801e607a200798223801e615b20079820d801e600ca007981ca801e606fa00788052c004c014b094b0052c0eac121500798009801e6127600798083801e600c600798079801e601ca0079830b801e60c9e00798328801e60ca6007982f1801e6076a007981ed801e6136e007984ca8224a00cb00130032c0f2c00cb041f0032c0e1400cb09a90032c29ec00cb03290032c0bf400cb086b0032c2a6c00cb08e90032c24ec00cb05f10032c02d400cb035d0032c157400cb006302eb400b60e9e002d850a800b60eae002d846d800b60eba002d84f6800b6005a00658331801960f0e0065833080196145a006583b7801960f06006583bd801960eea006583b6801960ece006583b4801960ec209888016c1d3c005b09ed0016c0164005b08dd0016c1d64005b07550016c1d2c005b07450016c1cf4005b07350016c284c005b072d0016c2834005b0a110016c01dc005b04110016c0054005b09110016c1f3c005b01690016c0604005b017d0016c10f4005b0a150016c1d5c005b08db0016c01ec005b02df0016c0144005b010b0016c1074005b03cb0016c2514005b093b0016c0f44005b04470016c0194005b01090016c009c005b009d0016c018c005b072b0016c00b400f30395003cc031400f3037d003cc049c00f300e503a4400b60216002d803b800b60866002d81b2800b6024e002d83a1800b60256002d8016828d200cb03d10032c24ec00cb09450032c019400f300a5003cc1c1c13f5005180098014600ee0051803c80146018e0051808980146023e005181708014605c600518028805ee00e6017b8551805ee0b9a017b8288805ee0b7e017b82e4805ee0baa017b84a5805ee0182017b849d805ee07a2017b81d8805ee076a017b8453805ee077e08928028c004c00a307c10028c23c400a307bd0028c042c00a300770028c005400a304110028c27b400a309110028c10f400a3017d0028c060400a307cf0028c05ec00a306090028c1a8c00a306930028c1a4400a306a10028c1aa400a307870028c172400a306a70028c1aac00a3078f0028c1fe400a307b50028c28bc00a3005100bfc048c02ff09b700bfc073402ff07b900bfc1e4402ff0a4300bfc111c02ff01c900bfc1eb402ff079500bfc20ac02ff079f00bfc1e8c02ff00f900bfc1ebc02ff009900bfc024402ff079d00bfc190c02ff035b04e0405ee0026017b84a2805ee02f6017f81e8805fe1386017f81d0805fe10c2017f82a6805fe1352017f82a4805fe0aa2017f84da805fe12f2017f81ea8231202f7007700bdc111c02f7012500bdc048c02f709a900bdc175402f705d100bdc030402f7035d00bdc24ec02f7058f00bdc0ee402f7000702ac4047e0226011f803b8047e002a011f82088047e0262011f84f68047e1222011f808f805ee02fa017b80c0805ee02d2017b83e7805ee0d22017b8350805ee0b92017b83fc805ee1546017b8091805ee039a017b8165805ee088e017b80e4805ee105602bc8098c044c026307c10098c23c4026307bd0098c042c026300770098c0054026300730098c02b4026302c70098c2a8c02630a850098c020c02630aa70098c1734026305bd0098c16fc026305870098c1c6c026307b50098c1e3c0263076f0098c1c8c02630a170098c1ee4026307270098c1eb40263072d0098c1e84026307350098c1e5c0263073d0098c1e4c026307450098c1e2c0263074b0098c1e0c026307510098c1dec026307570098c1dd4026308db0098c1db40263075d0098c1d9c026307690098c1d94026307610098c1dac026309890098c280c026307730098c1e24026307790098c1df4026307910098c1e14026307950098c1e64026307a305544047e0026011f80898047e00ee011f800a8047e0822011f84f68047e1222011f821e8047e030a011f82058047e128a011f808f804c60706013181c2804c6024a013181e8804c6079e013184e1804c60742013181e4804c60886013182a6804c60a22013182a4804c61336013184da804c607b6013181ee804c607760131820c80322024b00130092c2514024b04470092c048c024b05cd0092c1444024b05870092c1744024b00c10092c26dc024b093b0092c0f9c024b09b50092c226c024b089704494047e087a011f84a28047e0226011f80858047e00ee011f808f8049607a2012584e1804961352012584cb80496072a01258028804960866090e808fc004c023f0169008fc0604023f017d008fc0614023f043d008fc044c023f0077008fc0054023f042b008fc111c023f0123008fc1734023f0587008fc172c023f05d1008fc26dc023f011f0092c0d6c024b05110092c0f9c024b042d0092c26fc024b04550092c226c024b095301f04048e083a012384be8048e00ea0aa2808fc044c023f0077008fc0054023f041d008fc047c02470aa70091c0af4024702bb0091c0a04024702830091c048c024b097d0092c28d4024b058500614048e00ea0123805c8048e1546012382ce8048e01220b18808fc0b2c023f02cf008fc2a8c023f059d008fc02441631) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10b0083c0b7c020f027f0083c261c020f01130083c0054020f09ed0083c2444020f01810083c05a4020f07cf0083c0af4020f02d30083c0b24020f02cd0083c0b74020f01270083c28d4020f0a850083c23e4020f07e70083c2084020f04150083c010c020f00d50083c1fe4020f01370017400b60026002d803d800b600a2002d820f800b6005a0107821b8041e02320107808a8041e132e010780628041e0cc6010783378041e0bda010783158041e1376010781f18041e06b601078180824f2018b00130062c107c018b09970062c1d3c018b010b0062c01dc018b041d0062c0f2c018b09430062c0294018b03d10062c111c018b00b50062c1d54018b07590062c2374018b00590062c27b4018b) (ReplayFast.packedGroup 2 0x107813f8041e02260107816f8041e02160107803b8041e002a010780838047e0252011f80348047e015a011f81508047e058e011f80938047e150a011f80418047e0536011f85538047e057a011f815f8047e043a011f811a8047e017e011f8126820ea020f04110083c01dc020f))))
def a5 : List (Nat × Nat) := [(22,0x10007f03f01e40cf06082f01740a003f81f40c005e0278104074030016807402200e), (40,0x8003f81f80f206783041780ba05002780fe06002f013c082030016807402200e), (50,0x8003c81c20dd06a033c1820ba058828013e09a04001c008203e01e00e8072030010004401c00c), (60,0x8e04001f80f2070833c1820bc05d028013e080038018009e04101f00e8072030016807402200e), (82,0x3841a80d106782800e001e), (90,0x63407903781ba0d406782f81740a004f827006c02e), (98,0x8003c81c20cf05f02e814009f038018009e04101d00d806002e016807402200e), (131,0x3f81f80cf03f81f40bc05c0278104076030016807402200e), (145,0x2780bc05c02080f807602000f807401c00c), (146,0x10007e03c81c20dd068033c1600a004f01f00e005e027810407c03b010007401c00c), (152,0x8883f01e409e04001fc0f805e0278104076030016807402200e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64c8048c107c012300e50048c106c012308bf0048c229c012303210048c22cc012302fd04924015600ee0055820880156002a00558488801560f9e005584f6801560302005580be801560226005580858015608560055820e801560122005580bd8015601720055805e8015602060055851a8015615b20055854280156010600558054801560156005583f38015610420055820a8015600aa00cf822a8033e0ff200cf80998033e026e00cf81148033e11ce00cf81128033e000200cf84248033e005e00cf8067803f201cb00130072c0f2c01cb041f0072c29ec01cb03290072c240c01cb02fd0072c21ac01cb01b90072c184411d100e1822380386079600e1808980386021600e1803b80386083a00e1807080396025200e5803480396016e00e5809380396146a00e5856c8039602f600e5821980396082a00e5820d80396038200e581ca8039606fa00e581bf803960c4e00e58323803960a4a00e580728077601c601dd82b1807760c2a01dd80128077605ce01dd81db80c520383001300e0c107c0383038500e0c26a403830a7b00e0c0ca4038302fd00e0c21ac0383030100e0c178411d100e1822380386079600e1808980386021600e1803b80386002a00e182088038613da00e1848880386087a00e180c28038602fa00e180c08038602d200e183e780386127600e180e08038601c201dd855380776057601dd815e80776050201dd81418077603ba01e385428078e025e01e3805e8078e024e01e380bd8078e086601e383228078e06fe039480eec111c03bb011300eec042c03bb007700eec077403c701e300f4c05ec03d3012700f4c10cc03d3039500f4c0dfc03d3063700f4c149403d3052300f4403860f9e00e1808980386021600e1803b80386002a00e1816980386059e00e1816480386059a00e180938038602f600e1851a80386150a00e18219803860fce00e1841080386082a00e1802180386072a00e183fc8038606fa00e181bf80386026e00e183138038601c2002e80e0c111c038303cb00e0c044c0383010b00e0c00540383038500e0c26a4038301c10118c2a9c046302bb0118c0af4046302810118c0a0c046302310189c2a14062706ad0189c02f40627035b0189c05ec0c89023184d4808c6088e02318089808c603ba023180bd808c603ce023180f4808c60d2e023181ad818da03d3001300f4c1fe403d301f900f4c065403d3081b00f4c110403d3025100f4c095403d308a700f4c20ec03d303bf00f4c183c03d3060b00f4c0ed4112501e782a58079e06b6052280f1c042c03c7001500f1c04ac03c7012f00f1c28d403c70083006140776021601dd800a80776017201dd805e80776146a01dd80418030a0383001300e0c044c0383041f00e0c042c0383007700e0c1074038302cf00e0c0b240383017b00e0c2b640383041b00e0c29ec0383032900e0c0bf40383086b00e0c0c04038305e10474402d6002600b583e0802d611e200b583de802d6083a00b58334802d60cce00b583a7802d60ce600b5829d802d60cfa00b58341802d60cf600b583b7802d6142a00b581e5802d6129600b583c7802d60f6a00b583ab802d6125e00b5849d802d60f7200b5846d802d60f5a00b583ae802d60f4200b583b2802d60f2e00b583b5802d60f2600b58501802d60ee600b583c5802d60f1200b583bc802d60f0600b583c8802d60f0a00b583bd802d60efa00b583ca802d60f3200b583ba802d60f4600b583b6802d60ece00b583b4802d60ebe00b583b0802d611ba00b584c4802d60eb200b584f6802d60eaa00b580dc802d60d0a00b58170802d6155200b5821b802d6023200b5808a802d20373001300dcc0ec4037303b500dcc229c037303bf0449400b600a2002d8085800b600ee002d8208800b605be002d803d800b6005a01b98089806e604fe01b984c3806e6020e01b98223806e6103a01b980df806e6023e01b983c3806e6145a01b9804b806e6111a01b9844e806e6110e01b98440806e60d1e01b98344806e60f1e01b983bf806e60ec601b983da806e6145601b983c2806e611da01b983c6806e60ef201b983d8806e60f2601b983b8806e60f4a01b983cb806e60f3601b983b6806e60f4e01b983b4806e612ca01b98503806e6057a01b983ad806e6058e01b980c0827b2012f0013004bc1e1c012f0a2f004bc044c012f010b004bc01dc012f0015004bc06e4012f0129004bc00ac012f00ad004bc02dc012f014b004bc0b1c012f0127004bc2a14012f0083004bc05ec012f0aa7004bc0af4012f02bf004bc05fc012f07b5004bc115c012f0235004bc08cc012f016d004bc05cc012f0169004bc26a4012f08ed004bc20ec012f09bb004bc07b4012f01f9004bc07f4012f009700e0c07640383035b00e0c070403bb063b04b840766120a01d983d4807660f1e01d983d9807660f2201d983d0807660f2a01d983cc807660f46096480e0c2a140383042b00e0c0d6c0383035d00e0c13340383051d00e0c184c038307f900e0c206c0383043900e0c208c0383014900e0c11440383008f00e0c0fac038304550053406e6022601b98085806e600ee01b9800a806e6082201b984f6806e6122201b980c0806e602d201b980b1806e60f9e01b9815e806e605a601b98167806e6058a01b98166806e6024e01b98542806e60ff201b98099806e6032a01b980bd806e602fe01b984d4806e61376009680bfc004c02ff043300bfc0e5402ff037d00bfc0dfc02ff062500bfc18f402ff05df00bfc18ec02ff00e700bfc038c02ff09b700bfc190402ff061300bfc0f6c1369009780418025e0f9e0097820f8025e070a009784d48025e012e017f8352805fe0a82017f831e805fe1036017f8180805fe06b2017f8220805fe0652017f830f805fe114e017f820d805fe0006017f818e805fe14aa08e6804bc020c012f07cf004bc10ac012f035b004bc0d74012f051d004bc184c012f0003004bc0234012f08e7004bc025c0155017b804882c62023f041f008fc0f2c023f03d1008fc250c0149) (ReplayFast.packedGroup 3 0xe1850e80386140e00e184c48038613da00e1805b80386155200e180bd8038605c600e18321803860d4e00e181bf80386060200e181f18038606b6093c8067c004c019f00510067c00b4019f00b50067c044c019f010b0067c01dc019f03cb0067c250c019f00cf0070c047c01c3092f0070c0b8c01c3022f0070c061401c308c70070c232c01c309ed0070c04a401c302390070c0b1c01c301270070c2adc01c302bb0070c10cc01c302690070c117401c303f903584033e079600cf80898033e083e00cf820e8033e088e00cf80708033e05c200cf81718033e014a00cf849d8033e012200cf80bd8033e016e00548048c107c012300910067c25fc0a49009180488033e06fe00cf83238033e0372))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcf84788033e0f7a00cf805a8033e022600cf8067803860c1200e18351803860d2600e18350803860d5200e183c3803860a8a00e183c7803860f6a00e1851780386137600e183c8803860f7200e183ca803860f5a00e183d1803860f4200e183cb803860f3200e183c9803860f1a00e183c080386140600e1851580386144200e183b5803860eca) (ReplayFast.packedGroup 0 0xb60026002d8028800b6083e002d80168033e0f82))))
def a6 : List (Nat × Nat) := [(22,0x4001fc0fc079033c1820bc05d02800fe06002f013c082030016807402200e), (42,0x44017407f03e01c00b804f02080ec06002f016807402200e), (72,0x3f01e40e106e83641a80cf06082e814009f04e01f00f002e), (75,0x4001fc0f2070035019e0c105e028013e08003f81e80e006002f01680a804f0260104076030016807402200e), (90,0x2000fc079033c1740a004f81fc0f80600278104074030016807402200e), (143,0x8003841b80cf050027c0e0060), (189,0x12e03f813c07c03b01800bc05a00e), (191,0x4001e40e006a033c1820bc058028013e070030010407202e), (220,0x7c83c81c80e106e83641a8092), (224,0x3f01bc0cf06082c414009f04d01f008202e), (236,0xeac701078038014007f03801bc0c804f), (243,0x3f01820b103e01c005c013)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73d001fc1cd4007f072d001fc0274007f0041001fc010c007f006b001fc01d414690017808d8005e088e0017803d8005e05ce0017816f8005e02160017803b8005e002a0017801f8005e0206001780348005e146a001780808005e002e010580868041607660105801280416020a09068173c004c05cf094b0173c0eac0ced012d8208804b60596012d8163804b600d6012d8036804b61222012d8027804b60f9e012d83ea8245a0207011b0081c111c0207074f0081c2854020707570081c236c020702df0081c042c020700770081c0054020704110081c27b4020709110081c05f4020701810081c009c020700170081c03bc020701270081c010c020700410081c28d4020700750035403be025a00ef8095803be025e00ee801fc042c007f0077001fc0054007f0411001fc0b2c007f02d3001fc0b1c007f02c9001fc01ac007f0127001fc2444007f0a35001fc105c007f003f0081c102c020704150081c0c64002d002d8085800b600ee002d8215800b6083a002d80168040e081e010384ab8040e12a2010385288040e003a0103800f8040e0e0e0103808180b9e0f8202e7847880b9e0f7a02e780f480b9e03c602e7830480b9e0d4602e7835080b9e0a8602e7835480b9e0f0e02e782a280b9e0c0e02e7839180b9e0f1e02e7838480b9e0f6a02e7838580b9e0f7202e7838780b9e0f5a02e7838a80b9e0f4202e7838e80b9e0f2e02e7839380b9e0f2602e7839680b9e0f1a02e7839a80b9e140602e7839e80b9e0ed602e783a280b9e0eca02e783a580b9e0eba02e783a880b9e11b6075680f1c004c03c701e30173c044c05cf03cb0173c250c05cf02e7018ec0f44063b092f018ec0f4c063b0973018ec0e6c063b08c1018ec230c063b0647018ec0dfc063b0925018ec0ca4063b08b3018ec229c063b031d0190c23a40643086f0190c0d4c0643042901a640b9e079602e7818980b9e127602e7804880b9e05c202e68189c004c062704470189c0f2c0627094b0189c0ea4062706470189c0f0c0627037f0189c22fc065102e7804880b9e046202e7812980b9e132e00ce8129c0df404a7037f0313408c601ce02318129808c6024e0231816980aea03d307c100f4c23c403d307bd00f4c263403d3071b00f4c173403d305bd00f4c16fc03d3058700f4c172c03d3058500f4c143c03d305d300f4c1c2403d3078f00f4c1dbc03d3072300f4c1ed403d3070b00f4c1ee403d3070f00f4c1eb403d3071500f4c1e8403d3072100f4c1e5c03d3072900f4c1e4c03d3072f00f4c1e2c03d3073700f4c1e0c03d3073f00f4c1dec03d3074700f4c1dd403d3074d00f4c1db403d3075300f4c1d9c03d3075900f4c1d7c11b901e380098078e0cd201e382d88078e0ce601e3829d8078e0cfa01e383188078e137601e384a58078e06fe01e384978078e019e093a8081c00b40207001f0081c00640207001b0081c0074020709510081c255c0207040f0081c042c020700770081c0054020704110081c0b7c020700e10081c044c0207027f0081c0af4020702d30081c0b1c020702c90081c0b34020702d10081c0b64020702dd0081c049c020709110081c2a14020700830081c28e4020704330081c102c020700e50081c111c0207081d0081c071c0207010300f1c047c03c701dd00f1c106c03c707eb00f1c239c03c7013300f1c1fe403c7000900f1c05fc03c7099700f1c0ca403c709bb00f1c22a403c708ad00f1c0c540ad1017f81c2805fe06fe017f831a805fa03bb041d00eec019c03bb00fb00eec1f9c03bb041500eec010c03bb00cd00eec239c03bb003100174040e0026010382198040e0106010385428040e0856010384c68040e01fa010382e18040e0b8e010382da8040e0afa010382838040e0b8a010382cb8040e11ce010384db8040e06b6010384b88040e048e010381f38040e072a0103822a8040e06f6010380538040e053e010382d08040e08b6010380698040e01ce0244807ec030401fb03d1007ec250c014900e5816f80396146a00e5847c803960fce00e5841080396082a00e580218039601aa00e58473803960062002e8070c004c01c302df0070c255c01c30a510070c1c1c01c3001f0070c008401c300190070c006c01c3001d0070c254401c3040f0070c042c01c300770070c005401c3042b0070c107401c304110070c014401c300e10072c19b401cb06630072c14b401cb052b0072c17ac01cb05ed0072c198401cb062b0072c26ec01cb08e70072c0dfc01cb094d0072c24f401cb09b90072c00c401cb03290072c0d6c01cb06190072c106c01cb066f0072c23ec01cb021f0072c08e401cb023b0072c08f401cb00a70072c244401cb00670072c01f401cb00070072c1054005d00e1800980386003a00e184ab8038614a200e183838038600a200e1800f80386081e00e1808580386002a00e1821580386079600e184a18038601c200e5808f8039607a200e584978039607a600e5851c80396043e00e584b980396073600e58461803960c5a00e5811e80396015200e581bf80396085200e5849280396065200e581a980396116600e5843780396114e00e5818e823a201c3001d0070c255c01c30a510070c1c1c01c300510070c0b7c01c3001f0070c006401c3040f0070c042c01c300770070c005401c3042b0070c107401c304470070c038401cb0a390072c087c01cb023b0072c0aac01cb023d0072c0a6c01cb00a90072c28d401cb0ad90072c020c01cb027b0072c09f401cb04290072c1f9c01cb041b0072c016c01cb00a3004f40386079600e1805280386127600e1807080396132e00ce8070c004c01c303850070c0dfc01c3062f0070c176c01c3062d0070c26dc01c303e70070c26d401c3089b0070c225c112500cf81e58033e124a00cf81948033e116600cf845f8229a00a3074f0028c289400a3074d0028c1d1c00a3073f0028c1cdc00a3072f0028c263400a3071b0028c15d400a305730028c140c00a307230028c1c2400a307290028c1c2c00a307210028c1c540e1d) (ReplayFast.packedGroup 3 0x41d000bc0424002f00170013c15d4004f05ab0013c16b4004f09b70013c26d4004f03e70013c225c004f089b04494005e088e0017803d8005e05be001780858005e00ee0017800a8005e02360017800b8009e0e0e002780968009e154e00278013800fe00e6003f8034800fe00d6003f8036800fe146a003f83f4800fe009e003f8029800fe0fa2003f8410800fe082a003f8080800fe122e003f8017800fe006a003f80c48206a004f011b0013c111c004f074f0013c2854004f07570013c236c004f02df0013c042c004f00770013c0054004f04110013c27b4004f09110013c05f4004f01810013c0164004f00ef0013c009c007f08dd001fc049c007f0759001fc1d54007f074b001fc1d14007f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x27829b8009e0212002784c08009e133a002781f38009e0f1e002784da8009e0236002783da8009e0222002781e78009e0a36002783c58009e112e002784768009e059e0027811b8009e0f26002784498009e0f62002784ad8009e138a002781ef8009e089e08c4800bc01ec002f02e7000bc24ec002f03d1000bc004c002f007b000bc0b9c002f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17850a8005e0eae0017846d8005e0eba001783b28005e0ed6001781738005e002e002784e18009e0742002784b08009e10c2002782988009e0a6a002784c58009e0a5e) (ReplayFast.packedGroup 0 0x5e00260017803d8005e05be0017820e8005e0e9e))))))
def a7 : List (Nat × Nat) := [(11,0x2000fe07e03c81c20d406782f81740b8058028013c07f03e81800bc04f02080e8068030016807402200e), (22,0x2000fe07e03c819e0c105e02e814007f030017809e04101800b403a011), (40,0x56905d027807401e), (103,0xf207083741b20d4067830417c0a004f824811c01e), (112,0x2000fc079033c1820ba05001fc0fa0600278104074030016807402200f), (114,0x17c08e03f00fe07d02e0104076039016808803a011005002400c004), (126,0x4001e40e106e033c140092038018009e01e), (191,0x2000f2070033c1820bf05e028013e070030010407202e), (238,0x27411c05d01e80a803e01e00ec072022010007403400c005002400c004), (241,0x10007f03f01e40e106783041740ac050027c13808e03f81f00dc06002f013c08203c01800b804001e), (244,0xad20fc07902780f801e), (280,0x7f02000fe079037017808203e01e00dc060020), (297,0x3f01820bf04f81f006c02e), (371,0x3841a80d106782e80e003a), (393,0x1f80e106e83501a20cf060828013e09c04701f005c01e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40f0063c255c018f09510063c2944018f001d0063c007c018f09a50063c1c1c018f00c70070c07a401c301e30070c182401c306a30070c1a4c01c306430070c26ec01c3094d049e4031e005a00c781c08031e002e00c7800e8031e081e00c784d28031e003e00c7800c8031e003600c784a88031e12ae00c781c38031e021600c7803b8031e002a00c782088031e05be00c780708031e022600c7813f8031e057a00c781698031e058e00c781648031e059a00c781688031e05b200c7816e8031e024e00c784888031e150a00c780418031e147200c780728031e081600c782238031e103a00c780e38031e01fa00c780ee8031e083600c783f58031e11ce00c780998031e0ff200c780048031e001600c7801f8031e065200c784dd8031e115200c784568031e062a0568801fc004c007f0597001fc170c007f057d001fc1634007f094d04dc4005e0026001780168005e0702001781c48005e002e003f820f800fe132e003f801f8031e0f8200c7805a8031e11e200c780898031e0f7a00c78063803e60c1200f98351803e60d2600f98350803e60d5200f983c3803e60f1e00f984dd803e60f6a00f98517803e60f7200f983c8803e60f5a00f983ca803e60f4200f983d1803e60f2e00f983cc803e60f2600f983c6803e60f0200f98501803e6145600f98510803e60ed600f983b2803e6143a00f98503803e6131200f984f6803e6155200f9805b803e605c600f980bd803e60d4e00f98321803e6020600f984db824f2018f00130063c005c018f003f0063c02d4018f01130063c00b4018f03810063c107c018f09970063c042c018f00770063c10ac018f041d0063c0264018f022f0063c0614018f09ed0063c02dc018f017b0063c078c018f02fd0063c0bfc018f03010063c178411d100998009802660796009984a180266016a0099808980266083e009984cb80266023e0099805280266088e0099849d80266019e0099817e8026605fe009981808026611d2009982f08026602f60099805b80152007f002d001fc0e04007f0017001fc107c007f0997001fc10ac007f041d001fc042c007f0373001fc10c4007f0389001fc01dc007f0411001fc0b7c007f007b001fc00fc013300c7004cc044c0133027f004cc041c01330987004cc2074013300ef004cc040c01330099007cc106c01f30329007cc26ec01f30399007cc0e8401f3088d007cc17ec01f3068d007cc18d401f30355007cc0f9401f30953007cc233c1189009980898026602160099803b80266002a0099820e80266020a009980948026600d2009980568026601fe0099816380266024e0099803380266150a009980418026601f20099807d80266154e0099815e80266057e009983f3802660132010d821780436046a010d806e804361076010d80fb8032a020b010b0082c01dc020b00150082c1074020b04110082c27b4020b09110082c0604020b01690082c1f3c020b02bd0082c0b4c020b02c90082c0b34020b01270082c019c020b0a850082c0404020b013703fc4040e00260103817e8040e05fe010381808040e0bbe08e88080c1f3c020307e70080c1054020300430017403be046e00ef80bd803be059e02bc8063c004c018f07870063c28b4018f07830063c1dec018f010b0063c0054018f042b0063c1d3c018f066d0063c198c018f05ed0063c1984018f066b0063c19c4018f066f0063c2854018f076f0063c1e3c018f07b50063c26dc018f09710063c0f9c018f07570063c1dd4018f08ed0063c1154018f08db0063c1db4018f07b10063c1d74018f07670063c1da4018f07a50063c1d94018f07610063c1dac018f09890063c280c018f07730063c27b4018f078d0063c1de4018f077d0063c02b4018f07930063c1e14018f00a90063c1e5c018f079b0063c10a4018f07a70063c2aa4018f01190063c18ac018f030101ab400fe0026003f803d800fe005a003f81c0800fe002e003f820f800fe132e003f8215800fe083a003f8085800fe06e6003f8218800fe0712003f81c3800fe0796003f808f800fe1286003f8223800fe014a003f8083800fe1276003f8067800fe1206003f817e800fe05fe003f81d1800fe0372003f8474800fe11ca003f843b800fe10fa003f82f8800fe06be003f84da800fe082a003f844b800fe004a0306800bc004c002f042b000bc1074002f010b000bc00b4002f0373000bc10c4002f0381000bc0e24002f0387000bc01dc002f0015000bc005c007f00c7001fc044c007f00ef001fc00fc020306090080c1a8c020306930080c1724020305450080c1a9c02030aa30080c26dc020309710080c02c4020300bb0080c0f9c0203017b0080c1154020306430080c02a4020309bf0080c10a406ad003f801f80406113e010180608250a007f00ef001fc044c007f0077001fc0054007f003f0080c265c020300a50080c049401f900ef8171803be030a00ef8098827b2007f0113001fc01dc007f0015001fc2a8c007f0123001fc01cc007f00bb001fc111c007f09ed001fc05ec007f043d001fc0614007f03d1001fc270c007f0961001fc1534007f0549001fc26040a49001780098005e00ee0017816f8005e00f60017800b800fe004e003f8089800fe04fe003f808b800fe00e6003f805b800fe058e003f8551800fe02f6003f815e800fe132e003f82e1800fe0b6a003f82be800fe0b8a003f82cb800fe08ae003f84b8800fe136a003f84df800fe12a6003f81aa800fe119e08c48013c1e1c004f0a2d0013c1e0c004f077b0013c1d3c004f05a90013c19b4004f06630013c1984004f066b0013c19c4004f0a150013c046c004f078f0013c1dbc004f07b50013c1d5c004f07750013c23b4004f08db0013c1db4004f07b10013c1d74004f07670013c1da4004f07a50013c1d94004f07610013c1dac004f09890013c280c004f07730013c27b4004f078d0013c1de4004f077d0013c1e4c004f07850013c1e5c004f079b0013c1e9c1551001780138005e002e003f844f800fe018209428013c044c021d) (ReplayFast.packedGroup 3 0xd384db8034e12e200d380938034e058200d382cb8034e049600d381ad8034e07ce00d3822a8034e053e00d380538034e08b600d381338034e01a602448063c2634018f02df0063c28cc018f010b0063c01dc018f041d0063c03f4018f09430063c111c018f0ad90063c28d4018f07eb0063c2084018f076f0063c1dd4018f076d0063c1d9c018f075f0063c2374018f07590063c00b4018f01130063c09fc018f01270063c2a9c018f02c10063c206c018f024b005f400b60e36002d850b800b60e9e002d82ba800b60eaa002d8391800b60e96002d8393800b60e8a002d8396800b60e7a0734800bc004c002f010b000bc01dc002f042b000bc1074002f002d000bc0e24002f0381000bc005c018f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x27800a8009e0216002780b38009e13da002780568009e0106002785428009e058e002781508009e016e002780348009e0252002780ea8009e03a6002780eb8009e13c6002782248009e00ee002782158009e018e002780138034e0b6600d382e18034e0b8e00d382da8034e0afa00d382838034e0b8a00d380898034e04fe00d380bd8034e1036) (ReplayFast.packedGroup 0 0x9e00260027800b8009e12620027803d8009e05be))))
def a8 : List (Nat × Nat) := [(11,0x10007f03f01e40cf06082e814007f030017809e04101800b403a011), (19,0x2000fe07e03c819e0c105d028013c07f03e818009e04101800b403a011), (22,0xc940ba04f00e804401e), (31,0x79038019e0c105f027812408e03000b805001e), (76,0x10007e03c81c20cf06082f81740a004f81fc0f8070030013c082030016807402200e), (119,0x7f02000fe07a02f013c07c03b01800bc05a00e), (128,0x22805401c80d002a009), (129,0x38019e09f049023c0c002e), (130,0x4401fc0cf04001fc0f405e02a013c09804101f00d006002d00e806802200e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ed003cc04a400f30069003cc02b400f300b7003cc03fc00f301df003cc08e400f302c7003cc04c400f30127003cc2a1400f30083003cc05ec00f30acb003cc076c00f3081d003cc070c00f301bb003cc024400f300790066c0e64019b03a1005ac02d4019b037f0066c18e4019b052504dd402d612c200b5820f802d6132e00b584dd802d6111a00b58443802d60d3200b5831c802d606b600b581f3802d612a600b5822a80f8201230aa70048c11640123022f0048c276401230ab70048c0aec0123021b0048c2104012307ff0048c208c0123083b0048c2484012301f903fc401e600260079820f801e600f20091820d80246018e0091804c8024603820091831c802460c8e009182f0802460c920091812980246136e009184da8024601ce00918071802460c9a009181ed8185200f30113003cc0b9400f30aa7003cc042c00f30083003cc2a1400f3042b003cc107400f3092b003cc019c00f307e7003cc105400f30047003cc019400f3081b003cc062400f3022b003cc00bc00f300cd003cc034400f300fb003cc029c00f30281003cc11540449006585538019603a2006580d0801961046006583fc801960576006580fc80196046a00658119820ea00a300130028c1f0400a308f10028c1ef400a306690028c199c00a3074f0028c17cc00a304dd0028c14ec00a3067d0028c17d400a306830028c14e400a3067b0028c1dbc00a30a150028c1c2400a3078f0028c1c8c00a307b50028c1d5c00a307b90028c236c00a307ad0028c1d7400a307a10028c1d9400a307970028c1dac00a307930028c280c00a307730028c1e2c00a307890028c1de400a307830028c1e4400a307850028c1dec00a3077d0028c1e5400a307990028c1dd400a307a30028c1db400a307670028c1d7c00a308dd0028c1d6400a307550028c1d2c00a307450028c1cf400a307350028c1cb400a307270028c1c7400a307150028c1c3c00a3070b0028c1c1c00a30a510028c293c00a30aa90028c10dc00a301190028c045400a3011b0028c18c400a306550028c16c400a303010028c26ec00a303270028c26f400a3030d04744009e002e002780e88009e0306002781728009e0896002780858009e00ee0027800a8009e083a002780e28009e15060027848f8009e03be0027816a8009e03c2002780f28009e0482002781548009e13da0027851b8009e149e0027856c8009e01060027851c8009e081e002784a88009e003a0027800c8009e003e002783838009e0fd6002784738009e00ba002780138014602260051813f80af2004f07eb0013c106c004f00510013c016c004f027d0013c0af4004f029b0013c10dc004f04550013c265c004f03290013c26ec004f03990013c0e84004f06650013c18a4004f035b01f34005e00260017800b8009e0892002784988009e03ae002780e98009e03aa002780b38009e13da002780948009e00d20027805b8009e0472002781638009e004e00658032801e6016a00798089801e602f60079803c802460c1200918351802460d52009182a2802460c86009180818024606fe0091806380246129a0091849e802460836009181ad80246019600918353802460442009181718276200f30065003cc107400f30943003cc01e4012302e10048c0b8c0123011f0048c029401230091049d401e60026007984a1801e600ca0079805a801e6022600798085801e600ee0079820e801e6024e00798553801e600f200d3822c8034e13b200d381108034e019600d3820d8034e018e00d3804c8034e0c8e00d381298034e129600d384978034e01ce00d38048824ea0197010b0065c01dc019700150065c107401970ad90065c019c019707e70062c2074018b04470062c0724018b01cf040d402660026009984cb80266018e00998194802660bc20099817e8026605fe08e8803cc250c00f3041d003cc026400f3011f003cc029400f30253003cc24ec00f300e70048401960026006580858019600ee006582d880196131a00658252801960b9a006582de801960b7e006582e4801960a1e006582e9801960226006584a580196125e0065840d80196127600658223801960372006580c480196146a006582ea80196082a0065817080196024e006580798019601da002e8013c0054004f010b0013c005c004f09310013c059c004f09ed0013c02b4004f00830013c2a14004f02c70013c0a84004f00ff0013c02dc004f00690013c04a4004f01d50013c074c004f01d70013c278c004f04490013c01dc004f02df0013c01ec004f00270032c019400f30113003cc09fc00f3017b003cc049c00f30aa7003cc0b0400f300790062c111c018b081d0062c047c018b00c50065c106c019700c70065c147c019701030065c0ca40197038100bf4031e06fe00c7818080ca2018b041d0062c019c018b00fb0062c1f9c018b042f0062c0334018b00dd0062c206c018b01930065401e602160079803b801e6083a0079856c801e6146a0079805f801e60fd600798410801e60496081a8032c1d3c00cb0a150032c1d5c00cb08db0032c1d7400cb07650032c1dac00cb0065003cc1e1c00f30663003cc198400f30a2d003cc1dbc00f309e703b9401960e9e0065850a801960eae0065846d801960eba006583b2801960ed60065851980196023e006584a18019605ce006582238019612760065851a801961042006583b7801960eea006583b9801960eda006584f38019611fa006583c5801960f1e006583c9801960f2e006583d0801960f5a00658032801e6086e0079808c801e6022a00c48032c1d3c00cb0a150032c1d5c00cb08db0032c28cc00cb011f0032c111c00cb0a350032c208400cb076f0032c1dd400cb076d0032c23f400cb04150032c1f4400cb041d0032c01dc00cb010b0032c2b6400cb07eb0032c106c00cb02e70032c005400cb042b0032c049c00cb0aa70032c019400f300790063c1ed4018f081b0063c0424018f03730063c1ee4018f01890063c06e4018f04310063c23bc018f07bb0063c03cc005d) (ReplayFast.packedGroup 3 0x1830070c0b9401c3044b0070c042c01c300770070c005401c3012b0070c0b2401c300af0070c078401c301270070c0aec01c30a850070c2b2c01c301db0070c207401c301c30070c110c01c308010070c012401c3026b0070c208c01c307f90070c06b4034d00dd854280376010600dd84738037603da00dd80c380376107600dd812a8206a01a701830069c112c01a7010b0069c01dc01a700150069c0b3401a702d50069c2a1401a700830069c2b2c01a701db0069c239c01a7081d0069c070c01a708010069c04cc0ff100cd820e803360fce00cd83f58019a00f30017003cc0b9400f30183003cc009c00f30051003cc044c00f301d1003cc112c00f3010b003cc01dc00f30015003cc10ac00f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaa70071c0aec01c702bd0071c0a0401c702830071c038c01cb081d0072c037401cb012f0072c079401cb01270072c076c01cb04430072c200401cb00490072c09ac01cb08230072c206c01cb01af00d34038e002a00e3803b8038e021600e380668038e03a200e381728038e089600e385658038e146a00e380f28038e104200dc8070c074401c3) (ReplayFast.packedGroup 1 0x71c044c01c701d10071c060c01c702e50071c112c01c7010b0071c01dc01c700150071c038401c700cd0071c034c01c7))))
def a9 : List (Nat × Nat) := [(11,0x8003f81f80f206783041740a003f818009e04101800b403a011), (19,0x8003f81f80f206783041740a003f81f409e04101800b403a011), (40,0x7e03c819e0ba05002000fe07c028013c08203a01800b403a011), (50,0x2fc0fe04001fc0c806102c815c0a804f02600f8044004), (60,0x8003f81f80f206783041740a003f813c082030016807402200e), (72,0x5f82e00fe04001fc0e206402f01680b2054027813008203e01800b4044011), (76,0x3f01bc0cf06082f814009f04d01f005c01e), (90,0x2000fc07903b81be0d006783041580a004f81f00e002e), (98,0x3e01c80c005d02d0158098012), (99,0x6f033c1820af050027c13401e), (101,0x8e01f00e406002d01580980410168074034011), (102,0x23803c010007402600c), (105,0x5fc10006102f013c0820300168074024011005002400c004), (110,0x4b00fe07703901a80b405401e00c005a012006002800c004), (112,0x23a0fe03f81b80c204f02080f806002d00e8044012004), (113,0x3f80fe06e030813c08203b01800b403a011005002400c004)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2df0190c2a9c064300770190c03340643042b0190c1074064302bb0190c0af40643027b0190c0a5c064300a90190c029c064307d30190c0bcc064303030190c0c14064300670190c05dc0643031d0190c11c4064307e50190c20ec064308050190c095406430199040d40c1e01860307817d80c1e05be0307855380c1e002a0307803b80c1e02160307806680c1e083a0307856c80c1e146a0307819080c1e057a0307813e80c1a064300830190c2a140643042b0190c08dc064302350190c08cc0643083b0190c07d40643031d0190c02ac064304290190c1f84013d031d80f980c7603de031d820a80c760fa2031d821280c7601a2031d803f80c7600c6002e818cc01ac0633004f018cc00d411cd030783e880c1e02160307804180c1e150a0307816f80c1e154e0307821580c1e05760307815e80c1e04f60307818380c6606060319811180c66014e0319814c80c6601a20319822d80c6604ce02448181c106c0607010b0181c020c06070a850181c0bcc06070303018cc0c140633041f018cc05dc06330471018cc1f8c06330805018cc055c00b50307812680c1e04960307841d80c1e04aa081a8181c106c0607010b0181c020c06070a850181c0bcc060703030183c0c14060f01770183c11c4060f07e30183c2014060f0157002d40c160282030580a180c161036030580fe820ea0607010b0181c01ac0607004f0181c20a4060700dd0181c206c060707db0181c0664060701770181c11c4100900c3800a8030e021600c380418030e150a00c3817d8030e05be00c385538030e00ee00c380668030e085600c380be8030e030200c380b48030e057600c3815e8030e04f600c3813e8030e05e600c3806180c0e0fa60303851a80c0e052e00a6817bc0bec05ef0017017bc009c05ef02df017bc01dc05ef0015017bc104405ef09ed017bc244405ef0169017bc0aec05ef02bd017bc118405ef027b017bc09f405ed02fb841080bee103a0a34817bc1f3c05ef0181017bc05f405ef043d017bc0b7c05ef0027017bc2a9c05ef0015017bc01dc05ef010b017bc033405ef007b017bc10d405ef02f3017bc02c405ef012f017bc02f405ef02a5017bc049c05ef0023017bc111c05ef02f7017dc1e1c05f70a2d017dc062c05f702f9017dc107c05f70379017dc265c05f702fb0181c289c060706890181c1dac0607076f0181c26ec060707730181c1de4060707850181c1dfc0607031f0181c0ef40607039f019440bee083e02fb84cb80bee0ff202fb80fc80bee032a02fb840d80bee088202fb812a80bee107602fb83f780bee0bee02fb858c80bee137602fb845380bee020602fb818f80ca205f307cf017cc060405f3017d017cc01ac05f305c1017cc15ec05f307f9017cc04cc00f1018b820b8062e0faa018b80208062e1052018b806f8062e1036018b80c5800da05ef0945017bc047c05ef03d1017bc270c05ef0873017bc263405ef006b017bc1f5405ef0041017bc20a405ef00df017bc206c05ef018b001b4008e05be002380858008e004602f7841e80bde107e02988179c2a1405e700830179c1fe405e701f90179c065405e7083b0179c095410350027800a8009e00ee002780858009e019a0027803d8009e05be0027821a8009e0822002781658009e05a6002781638009e059e002781668009e05ba002780938009e13da002784888009e150a002780418009e087a002780be8009e0302002780b48009e0f9e002780118009e088e0027840e8009e037e002783fc8009e02660027809a8009e026e0027801380bce0f0e02f3851680bce00f202f3820f80bce06f202f384cb80bce05e602f781e680bde137602f783bf80bde110e02f7844080bde0f0a02f783b180bde0eb602f783bc80bde140e02f783b880bde0eda07688179c107c05e709970179c0bcc05ef0409017bc1f5c05ef02f5017bc040c05ef0329017bc0c6c05ef00d5017bc21e405ef087b017bc180c05ef05df017bc0f8c06a502f58216802ca05e7041f0179c265c05e7040b0179c1f3c05e7010b0179c033405e7041d0179c239c05e702ef0179c040c05e703290179c106c05e700670179c105405e700430179c00bc05e700e9000640bbe01260b188009c004c137102ed8009826fa05d7001304da40ba6002609708173c004c135502d580098252a05a30013049e40a0e0026095e8140c004c128d027f80098250204a70013049f408ae0026092c80fbc004c126901e3800982472039f00130493407060026092e80d0c004c060d0193800980c12025b0013017640496002602ea808bc004c05dd0113800980bd202230013017c4043e002602fa8086c004c05e50109800980bda020f00130181403fe00260704807dc004c067100f9800980cda01db0013019a4039e002602e88072c004c112500d58009823a200f30787003cc28b400f30783003cc1dec00f30051003cc1c6c00f305b5003cc15f400f30a17003cc1dbc00f30723003cc1c9c00f30775003cc1cb400f3076d003cc1cd400f30767003cc1cf400f30745003cc1d2c00f30751003cc1d5c00f308db003cc1d7400f30761003cc1da41311005183e78014600d60051803680146009e005183ea8239a004f07cf0013c2514004f011f0013c0f44004f09c30013c2634004f006b0013c01b4004f004f0013c1f5411cd002382058008e0f9e0023800a8008e00ee002380858008e019a0023816f8008e083a0023856c8008e146a0023820d8008e10420023820a8008e0086002383fc8008e026a0023809b8008e0276002380178008e01d20023806a8008e001a0023814e8008e0f92002383ea8008e04fa0023802d8008e083e006a800bc042c002f0077000bc0054002f0411000bc005c0047044b0011c0b94004701830011c0744004700270011c0144004701130011c01e4004709570011c25440047001b0011c0064004700e30011c008c01cb00690072c02b401cb01df0072c0b1c01cb00cd0072c2b2c01cb0aa70072c0aec01cb02bd0072c207401cb01bb0072c0a0401b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8f80e38023e0642008f822b8023e046e008f811a8023e0466008f80b98023e1076008f80f78023e03ea008f80fc8023e03fa008f81088023e1036008f82208023e0646008f822a8023e052e008f815f8023e1052008f84118023e04a2008f81068023e0ff2008f804780cc600160331800480cc608160331800280cc601ba0331819880cce00ce0333803780cce082a0333819780cce06f20333808f80cce132e0333808180cce062a033384dd80cce114e0333818f80ca2062b08a9018ac0c540ad10331811b80cc608ae0331820d80cc6009e0331819780cc606f20331808f80cc6132e033183c380cc602060331851780cc60652033180ec80cc60732033184dd80cc607ce0331831a80cc606b2061c8197c2634065f00fd0197c170c065f057d0197c165c065f058d0197c0ddc065f02ed0009408360106020d8215808360f8e020d83e9808360156020d82148027a011f00150047c042c011f00830047c2a14011f02fb0047c01dc011f00cd0047c10ac011f041d0047c1fe4011f04390047c0524011f04510047c0834011f00630047c03a4011f008f0197c02ac065f04290197c027c065f07e10197c019c065f0415001740c8e03ea0323800a80c8e02160323804180c8e150a0323817d80c8e00ee0323806680c8e08560323820e80c8e01520323805380c8e08520323818e80c8e013e032383f08019a064301c70190c06fc064300c30190c00540643010b0190c020c06430a850190c0bec0643) (ReplayFast.packedGroup 2 0x9e00f60027816f8009e002e0027821a8009e02160027803b8009e002a0027820e8009e019a002780138023e154e008f83da8023e11da008f817d8023e05ee008f80398023e0252008f80568023e0296008f80bc8023e0542008f80938023e150a008f80418023e0866008f80618023e060e008f82238023e037e))))
def a10 : List (Nat × Nat) := [(9,0x3c81dc0e406082f815e0a9051024811c02e), (11,0x4001fc0fc079033c1820ba05001fc09e04101800b403a011), (17,0x5f023c11c07e01fc0fa05e02e013009004101f00e807202d00e804401c009), (19,0x8e04001fc0fc079033c1820a003f81f40c005e027810407c030016807402200e), (40,0x8f040813c05e01f008804001f00e804801c009), (60,0x11e081038013c06002f01500a204f01f008804001d009004401c009), (97,0xbf04b02380fe06781fc0fa05e028813c08203e01800b403a011), (106,0x510248114086), (114,0x7203501980c8), (115,0x1900a804c0240112008), (118,0x1c80b40560294144024), (124,0x1c80b40540294144024), (125,0x1c80ac0540294144024), (127,0x408004), (131,0x1a80b404e0254124014), (132,0x1980ac048023411400c), (134,0x1980ac04e024011a00c), (135,0x15809c048023411400c), (136,0x19809c048023411400c), (137,0x1980ac04e023411400c), (139,0x190098048022410c008), (146,0x1900a804c022410c008), (150,0x1900a8048022410c008), (197,0x3b81c80b405401c805c024009), (201,0x1a80b404c0254124014), (208,0x1a809c04c0254124014), (224,0x10007203841bc0dc06a033c140060), (231,0xa204f8274136086), (241,0x1dc0eb06082f815e0a9051024811c02e), (251,0xdb067832c190086), (262,0x25812a03500f007403001700b4018005), (277,0x1d60cf0658320144086), (297,0x8003901c20de06e035019e0a0), (319,0x8003901c20d706a033c140099), (320,0xe406a034419e091), (321,0x7f83901c20dc06a033c1820a0), (360,0x3b81bc0be05802bc1440a004f823805c01e), (362,0xe407083501a20cf), (371,0x2b01500a5), (372,0xf107203501a20cf), (373,0x8003c41dc0e8072035019e0b0), (374,0xcf057828812408f), (375,0x12e03f813c07c03001780b401c00b), (377,0x4b00fe07703901a80b405402601200780300168048018004), (378,0x4b80dc03e01800bc04c00e), (380,0x8f038013c06002f01500a204f01f008003a016009004401c009), (381,0x23805502080b403a011), (385,0xa704b023c0cf06081fc0ee07203701a80bc05a02a014009e04c02080f8074030016808003a01b0090038018004), (386,0xe406a03201680a804f024811c044012), (387,0xbf05f029c12c08f04701fc0fc06783040fe07d02f017009e04101f00e8072030016807402200e), (394,0x7003541700a004a02200c0018), (396,0x23c10204f01780ae03e011008003e01d00d804801c004), (398,0x16304001900a804101f00f00720300128088040015009004401c00c), (400,0x5f829c12c08f04701fc0cf06081fc0fa06e02f017409e04101f00e8072030016807402200e), (407,0x4001e40ee06e033c1820bb05002780e006002780b805001e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9970075c26ec01d708a70075c0c7c065100e982e1803a60afa00e982e2803a60b2e00e98462803a605da00e981ad8254a011b04610046c1034011b02730046c05e4011b09970046c10ac011b041b0046c1f8c011b07e10046c05dc011b00a90046c10f4011b04550046c0a4c011b000f0046c010c011b01030046c0ca4011b032d0046c26ec011b05fb0046c1964011b030d006a4010e128a00f08007c009c001f000f0021c15f4008705c50021c165c008709b70021c0d6c07cd000f80608003e01fa000f84a28003e1276000f84538003e0886000f81df8003e1176000f80dc8003e001e004381388010e0b06004381768166a004f08c70013c242c004f05990013c0f8c07d5000f82218003e01ca000f80dc8003e112a000f81388003e0b9e000f82c18003e136e03a68006c0b7c001b00170006c10d4001b010b0006c01dc001b00150006c10ac001b04110006c009c001b040f0006c255c001b09510006c0074001b001b0006c0064001b00210006c007c001b016f0006c010c001b012b0006c01a4001b02c90006c02bc001b015f0006c08ec001b01270006c2444001b0aa70006c0aec001b02bd0006c2a14001b00830006c28e4001b040b0006c09ec001b027d0006c036c001b00e90006c2044001b07f50006c239c001b000f0006c0204001b00a10006c0104001b00ab0006c1094001b008d0006c01fc001b00eb0006403a6086a00e9806e803a6011e005e806dc10ec01b701c7006dc088c02b5008f82098023e0872008f80058023e0012008f80478036e06f200db806c8036e0a3a00db82898036e0a7e00db828c8036e129a0012806cc047c01b303cb006cc22ac01b300cf006cc02941275008f82098023e0a0e008f82848023e0a0a008f827d8023e004a00fc802fc2a1400bf005f03fc401860876006181118056a00bf040b002fc020c00bf0a85002fc10ac00bf0135002fc04f400bf013f002fc010400bf00ab002fc109400bf008d002fc01fc00bf00eb00064010e003e0043800c8010e00360043800e8010e12a2004384ab8010e05be0043821a8010e02160043803b8010e002a004382088010e019a0043817d8010e011e004385538010e05760043815e8010e04f60043813e8010e01ba004380978010e015a0043811e8010e01b6004380938010e12220043851c8010e08660043802f8010e088e004380e38010e052a004380308010e0fda004383f88010e1062004380218036600b600d980c680366027600d9807b80366103600d983fc80366132600d9812880366001600d980048036601ea00d9821880362008708310021c108c0087001f0021c006c0087001d0021c255c0087040f0021c010c01d300df0074c10e401d3000b0074c027c01d303790074c047c01d309970074c180401d305ff0074c177401d305d90074c26dc002500df80218037e081600df83fc8037e026a00df809b8037e001a00df80748040200c3040b0030c0bec00c300150030c01dc00c3010b0030c033400c308e70030c07b400c3000f0030c00c400c3005d0030c061c00c3005b0030c206c00c300430030c040400c302550030c03a400c3083b0030c1fdc0019005f82058017e0866005f817d8017e002a005f803b8017e0216005f80668017e0032005f800d8017e003a005f84ab8017e081e005f821a8017e083a005f856c8017e146a005f820d8017e0076005f820a8017e0086005f802e8017e00be006180308037e005e00df84738037e01d200df80068037e087200df804f8037e06f200df81948037e132e00df81e58037e062a09ba804fc15ec013f098d004fc15fc013f0577004fc154c013f0025007e4023e05f6008f800a8023e00ee008f80858023e019a008f82158023e0822008f81698023e058e008f81668023e024e008f84888023e0106008f84738023e0062008f802e8023e0142008f802d8023e0202008f80688023e014e008f80558023e043a008f82148027a00b70015002dc01dc00b7010b002dc033400b7041d002dc28d400b70067002dc06fc00b7041b002d401060852009e801dc106c00b50027816f8009e002e0027821a8009e02160027803b8009e002a002782088009e00f600278013800ee00ea003b8095800ee00d2003b805c800ee0592003b8057800ee0546003b8093800ee13da003b8488800ee154e003b8542800ee0106003b821e800ee02fa003b80c0800ee02d2003b83e7800ee0f6a003b815d800ee057a003b8476800ee08c2003b813d800ee04fa003b83d8800ee00de003b840e800ee087e003b8408800ee101a003b840f800ee0532003b822a800ee0422003b8078800ee011e003b820d800ee006e003b82db800ee0b72003b82bc800ee136e003b81f3800ee070a003b81c4800ee06b6003b81b4800ee0b2a003b821482c62006f006b001bc0144006f0417001bc1f54006f0041001bc037c006f003b001b408461416021183b5808461406021183d2808460f0e02118345808460d0e021182fc808460f1a021184db8084607ce021183c7808460f26021181ad808460f2e021183cd808460c66021183d382aaa01e3041f0078c0de401e309970078c26ec01e304350078c047c01e3093b0078c033c01e309030078c0bf401e302ff0078c0e8c01e301b90078c035401e3087b0078c21f401e309490078c0dac01e3038901f34023e087e008f84ee8023e131a008f82d98023e0b6e008f82dc8023e0af2008f807e8023e0182008f849d8023e136e008f81f38023e0372008f81ae8023e0b76008f80788162a00df00830037c2a1400df07f90037c0bcc00df01f90037c1fac00df04130037c1fa400df083b0037c01bc011f044f0047c211c011f024f0047c0bd4011f008f0108c0de4042301730108c040c0423051d0108c1504042305130108c14fc0423035b0108c254c118901738209805ce07960173808f805ce128a0173849d805ce019e01738481805ce0602017380dc81482011f04130047c141c011f05090047c1414011f050d0047c03f4011f00c10047c06e41275) (ReplayFast.packedGroup 3 0x8d81578023604fa008c809ac10dc026b0997009ac115c026b0235009ac0ac4026b083b009ac2144026b029d009ac111c026b00fd009ac1a94026b063f009ac171c026b0605009ac1a3c026b0301009ac0d6c026b09bb0168403de10a602f2807ac005401eb017d007ac054401b5008d842a8023602f2008d800a802360216008d804180236150a008d817d8023600ee008d806680236132e008d821580236083a008d80fc80236032a008d841d802361036008d822780236122a008d822080236011a00f5856c803d6088e00f5814b803d601fa00f58054803d60fca00f580bb803d6087a00f58074803d6020600f58075803d6111a00f582fd803d60d1a00f5831a803d6118a00f581ad8254a01d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7b0046c0034011b011b0046c0464011b02df0046c03d4011b07f90046c07e4011b01350046c0234042302c30108c03dc042304450108c06fc042300570108c054c0361008d80858023605be008d8006802360232008d808d8023600f6008d800a80236150a008d8041802360542008d80fc80236026a008d808a80236023a008d821b80236002e) (ReplayFast.packedGroup 1 0x46c0b1c011b02a10046c06cc011b015d0046c0054011b010b0046c020c011b0a850046c0bec011b00770046c0334011b))))
def a11 : List (Nat × Nat) := [(6,0x2000fe07e03c819e0c105001fc0fa06002f013c08203e01800b403a011), (7,0xbc04001e40ec06b034019e0c1050027812408003b01d00e006002780e005c01e), (19,0x2000ec072834019e0a004f01c005c01e), (27,0x23c09e03b81780ac03e01c808804001f00e804801c009), (29,0x4680b403a00f006c02400a), (32,0x4a80d403a01700ac04400a), (33,0x10007f03f01f40f207603841a00cf06082ec14009f038018009e041), (45,0x47023407d02080e805a01e00e805002200a), (47,0x12c035015009804802080f007403901800b805a00c005002400c004), (48,0xa601f40b8050026812805a00c), (55,0x4b825811e08003c81a00cf06082ec14007f03b81c80e006e03501800bc05a02a013c09804801f00f006002d0100038018004), (70,0x12c08e04442000fe07e03c819e0c105001fc0fa06a030017809e04802080c005a01d0088038016004), (71,0x8003c819e0c105d828011c070030013c09202e00f004c022009), (79,0x8003c819e0c805002780e0060027808c03c018), (108,0x100079038419e0c105f028013e09204701c00c001e), (109,0xa601f40a004d02500b403a00c), (111,0xc8054026012008203900a802400c004), (116,0x2000f207303801a00cf06082f813c092038018005c01e), (117,0x1e40d606a033c17c0bb050027c11c01e), (120,0x2000fe07e03e81e40ec07083501a00cf06082ec14009f038018009e041), (122,0xa601f409e04d016807402200b), (123,0x25807f03b81a80b405402601200780300168048018004), (154,0x2f816208003f01e40cf060828010007f03e81c00de06a032018009e03f01e00b804401e), (185,0x4001e40e1068033c1820be050027c0f007003000b803c013)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c500b6c0d6c12a50157800a8055e0216015780418055e150a0157817d8055e132e0157803b8055e08560157820e8055e15b20157851a8055e053a015783f08055e06620157822d8055e10a2015780558055e01820157841d8055e084a0157806b8055e1276015781228055e00fe015782218055e08be01578102809ba0287010b00a1c01dc0287041d00a1c06fc02870057056c404d6002a01358085804d6010601358542804d605f60135803b804d6019a01358006804d602360135821b804d6132e0135808a804d602320135808e804d605be0135800b804d6086a0135842a804d6055e0135813e804d604220135841d804d6103601358227804d608820135809a8050e088e0143807e8050e01d2014380818050e01d6014384468050e0bf6014383468050e0c6a014384628050e06b60952809ac1104026b07c9009ac1184026b0015009ac01dc026b010b009ac0334026b0997009ac10ac026b041d009ac2b64026b0a35009ac1f84026b0331009ac02a4026b00c1009ac2514026b0455009ac0a4c026b093b009ac03c4026b0443009ac003c026b0279009ac066c026b0417009ac00f40071008d800a802360216008d804180236150a008d817d8023600ee008d80668023600f6008d8006802360236008d821b80236132e008d808a802360232008d808e8023605be008d800b80236086a008d8215802360056008d80bc802360366008d8139802360542008d816380236011a013580ab804d602860135822b804d6056a0135809a805b603da016d80f7805b603e2016d80f9805b603ea016d80fe805b6049a016d80b680cd611ce0335802d80cd600820335820480cd601520335805580cd608aa0335819a80cde10a20337814e80cde088e0337807e80cde052a0337835280cde0c7e0337830280cde0d1e0337808180cde06b6033784dd80b42066b0457019ac265c066b07b5019ac23b4066b0333019ac0a74066b0447019ac06fc066b00fd019ac206c066b0787019ac0a54066b0441019ac28bc066b0103019ac0764066b00eb019ac17ec066b0635019ac0354066b035b019ac0d2406ad0333821280cce082a0333822d80cce01ae0333812280cce00fe0333801780cce08be033380d280cce0412026e80b6c05b4066702b50199c115c066702fb0199c01ec0667011b0199c10dc066709970199c0454066701190199c0474066702df0199c042c066700770199c00540667040d0199c07ec066704470199c03f4066703310199c0044066704290199c0ccc066b06a5019ac18fc066b05c7019ac0c04066b035b01ab40cce0662033383c380cce145e033380b680cce08ae0333854280cce0f6a0333819180cce11da01d88198c1034066309970198c10ac0663041b0198c1f84066300a90198c1154066302950198c040c066302b10198c0cb4066305fb0198c19640663030d006a40c8e081a0323806680c8e132e0323820e80c8e00ce0323800880c8e08520323817b80c8e08aa0323814a80c8e02060323815880c8e0c6a032381ad80d5a05ef0415017bc020c05ef0a85017bc10ac05ef00a7017bc0a7c05ef0425017bc035c05ef045b017bc091405ef007f017bc00bc05ef045f017bc069405ef02090137407ee002a01fb8085807ee010601fb8542807ee05f601fb803b807ee019a01fb8215807ee083a01fb856c807ee146a01fb814e807ee0fc201fb820a807ee08b601fb8428807ee015601fb8212807ee01ae01fb8122807ee00fe01fb8017807ee08be01fb80d2807ee0412026e80a1c06040287001500a1c042c0287008300a1c2a14028702fb00a1c01dc028700cd00a1c01ec028702df00a1c1074028702c300a1c214c028702f700a1c0664028701bf00a1c2b640287082d00a1c05dc0287014300fdc051403f7083b00fdc07b411cd01998429806660fe6019981828066602ee0199823880666100a019980fd8066603320323841d80c8e04aa081a817bc060405ef0015017bc042c05ef0083017bc2a1405ef02fb017bc01dc05ef00cd017bc0afc05ef0177017bc0c1405ef0445017bc06fc05ef005700d840afe081a02bf84cb80afe021602bf803b80afe002a02bf821580afe083a02bf83f180afe0fca02bf856c80afe015202bf822380afe08aa02bf807e80afe052a02bf808180afe056202bf844680afe0bf602bf834680afe0cb202bf831a80afe01aa02bf84db80afe06b602bf819d80d52056309970158c26ec056300eb0158c0c9c0563030f0158c0c44056305e5006a40a560b86029582da80a560afa029582e280a560b2e0295817480a56136e029581ad80f9a02b3085300acc07e402b3019500acc20ec02b30255040d4055e0302015783f98055e002a015780858055e0106015785428055e05f60157803b8055e019a0157808d8055e0232015782158055e083a0157842a8055e05620157813e8055e060a015780bb8055e08e2015781388055e100a015780ab8056602b20295801d80a5600820295856c80a56052e00a88138c042c04e300770138c005404e3042b0138c107404e307e30138c1f9404e30ad90138c0a5c0151008d8163802360542008d800a802360216008d804180236150a008d817d8023600ee008d80668023600f6008d8006802360236008d808c8023605be008d800b80236086a008d8215802360822008d8046809c60422027184c3809c60ff2027180fc809c602760271809f809c600b602718020809c601560271813880a56026a02c28138c2a1404e307f90138c092404e301f90138c020c04e308530138c03dc04e301bf0138c20ec04e3029d0138c093c04e3045b0138c035c04890211800a8084602160211804180846150a0211817d8084600ee021180668084602360211808c8084608560211820e8084604fa02118108809c60ff2027180e3809c604460271856c809c601520271801d809c6014600408108c00540423010b0108c020c042300770108c03340423042b0108c10740423013b0108c04fc0423003b0108c010404230ad90108c0a5c0151) (ReplayFast.packedGroup 3 0x15784888055e13da0157821e8055e0302015780b28055e05f6015780858055e150a015780be8055e0ff2015780fc8055e032a0157809c8055e026a015781248055e027a015780b18055e02d2015780418055e019a015780068055e02360157821b8055e132e0157808a8055e02320157808e8055e05be0157800b8055e081a015780a18055e01ee015781618055e058a0157816d8055e05ba015780ab806ce088e01b3807e806ce066201b38008806ce085201b380b6806ce0d4a01b3831f806ce0b8e01b3834f806ce0c0a01b384db806ce060201b381ad80d5a02db099700b6c20ec02db081b00b6c113c02db044100b6c03a402db010300b6c03ac02db088d00b6c17ec02db068d00b6c18d402db))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ef814e807be083601ef801d807be05ba01ef840a807be088a01ef8161807be107601ef8127807be036601ef814a807be020601ef8194807be065a01ef84dd807be0cb201ef8184815a20367099700d9c03040367094500d9c24ec036708a700d9c0ecc036703b100d9c22cc0367032b02ab4055e00f60157803b8055e08220157800a8055e011a) (ReplayFast.packedGroup 0 0x1ef800a807be00ee01ef8085807be019a01ef84cb807be05be01ef820e807be15b2))))
def a12 : List (Nat × Nat) := [(70,0x4b023811108003f81f80f2067830414007f03e81a80c005e027810406002d00e804401c004), (154,0x2c4152096047022c10007f03f01e40d0067830414007f03e81ec0e006a030017809e048023010406002d00e8044012004), (161,0x8e01f40b6041016807402200b), (171,0x4b023810007f03f01e40cf06082800fe07d03501800bc04f02080c005a01d0088038016004), (172,0x14503f81dc0d406402d0150044012), (182,0x2c415208003c81c00d0067830417c0bb05001c80e006a03201800b4054017008803c012), (204,0x53819e0c103f81dc0dc06a03201780b4054028013c092041011004801c00a), (217,0x10007903841b40d006782f814009a03c013c03c018), (247,0xb1047023410007f03f01e40ec068033c1820be05001fc0fa07a03a01c00dc06a03201800bc05c027810407403601700b404401e00e806002200a), (253,0x2f81780ba04b024811c08a03f010007d03d01d80b804902080e006002d00e8044016004), (264,0x9604700fe07d03d81a809004101f80e806002d00e8044014004), (312,0x4b023807d03d812c082030016807402200b), (330,0x4001e40ec070033c18209e038018005c01e), (344,0xf2070035019e0be05d828013e08e045018006c01e), (351,0x25811c08003c819e0c105f02ec140070030013c09604101b00c005c02d00f007402200b), (379,0x5f02f017409604902280fc04001f40f407603901b00a804901e00e006002d00a8048018004), (401,0x5f02f0174096049023811408504001f80f207883b81c00cf06082f81760a004001f40f407603901c00c0054025012407803801b00c005c02d010007803a01a0070030016004), (408,0x9604001e40e0067830417c0bb05001c00c003c01b00c005c02d00f006c01800b), (409,0x1780ba049022808003b01d40e406402a01240700250110054024004)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e1009ac1094026b0369009ac2384026b013500cfc0e1c033f038900cfc21f4033f06c300cfc1c8c033f00d500cfc1b04033f072700cfc1af4033f073100cfc1aec033f072b00cfc21b40685000f822a8003e0526000e809ac1034026b011d009ac10dc026b0435009ac25bc026b06c5009ac10a4026b06c7009ac0da4026b06cb009ac0e1c026b0389009ac1b34026b06d9009ac1b4c026b06cf009ac1b6c026b06d1009ac1b5c0da9008d803d80236001a008d808d80236086e008d84cb80236022a008d808c8023605be008d800b802360216008d803b80236002a008d820880236019a008d817d80236011a01358056804d6036e01358166804d6033e01358152804d60432013584f6804d612220135821e804d602fa013580c0804d602d2013580b2804d602c6013583e7804d6026a01ad809e806b60ff201ad8099806b6032a01ad809b806b6027601ad8130806b6040a01ad8473806b6035a020b80018082e08a6020b841b8082e043a020b813d8082e0426020b814d8082e0852020b82238082e037e020b807e8082e1036020b80d58082e0882020b80818082e01d6020b832c8082e0c6a020b849481872040b04350102c016c040b04150102c1f3c040b02fb0102c0054040b00770102c042c040b00cd0102c265c040b02df0102c1074040b04230102c20d4040b08390102c07cc040b08130102c1114040b01bf0102c09f4040b01b10102c0a74040b02c30102c106c040b045d0102c096c040b02430102c00bc040b00070102c08140417057b0105c1804041705ff0105c1774041705d90105c040c041709b70009408160846020584cb8081601820205807e80816128a0205849d8081607860205845380816111202058459808160656020582c0808160ae2020582b780816136e020581768004a03e7083900f9c0bec03e7001500f9c01dc03e7010b00f9c033403e7099700f9c10d403e7041d00f9c00ec03e7081b00f9c2b6403e7044100f9c111c03e700fd00f9c15ec03e705f700f9c040c01d501ad817d806b60f9e01ad8085806b605be01ad821b806b6023201ad808a806b6023601ad809e806b60ff201ad8099806b603f201ad800a806b600ee01ad8066806b6132e01ad8473806b6000201ad80d6807ce058601f38429807ce02b201f3841d807ce088a01f380df807ce049e01f380d8807ce053601f3820d807ce08aa01f380d9807ce052a01f38081807ce065201f38196807ce137601f3832c807ce0612056880d6c046c035b011900d6c10dc035b085500d6c09f40359013d84cb804f6107a013d841f804f6027a01f3814c807ce088e01f3807e807ce0b8201f38344807ce0cba01f38081807ce137609bc80d6c0bec035b001500d6c01dc035b010b00d6c0334035b099700d6c10d4035b041d00d6c1fe4035b01f900d6c0654035b013b00d6c05b4035b003b00d6c03f4035b0447056c404d605be01358085804d60f92013583e6804d6081a013580a1804d6027a0135809a806b608a601ad810e806b604f601ad804d8084a026b02fb009ac1f3c026b07f9009ac0054026b0077009ac042c026b00cd009ac0564026b02c3009ac21540269013d84cb804f6107a013d841f804f60532013d8223804f601fa013d82e0804f60d12013d808180ac2026b07cf009ac0bec026b0015009ac01dc026b010b009ac0334026b0997009ac1fe4026b01f9009ac0654026b0139009ac05b4026b081b009ac0304026b00fd009ac1104026b093b009ac111c026b0443009ac28d4026b019b009ac105c026b003d001c40236001a008d808d802360232008d800b80236086a008d808580236002a008d821580236011a013583e3804d60fa2013583e9804d600b601358053804d601460135810e80832011b00150046c042c011b00830046c0bec011b00770046c0334011b02df0046c10ac011b008d009ac20dc026b0233009ac0874026b027b009ac02a4026b009b009ac213c026b0135009ec0604027b09ed009ec05e4027b02a1009ec05dc027b029b009ec0504027b0145009ec06fc027b08e7009ec061c103501358046804d602160135800a804d608560135810e804d601520135804d804d6085201358208804d600ee0135816f804d604f6013584c3804d6014e01358119804d6106e01358041804d6150a0135817d804d6019a0135803d804d6001a0135808d804d6022a0135808c804d6023a0135821b804d6002e0135821a804d60ff201358099804d6032a0135809d804d6027a013580d6804d6041e01358124804d604c201358473804d600b60135809a807ce005201f38150807ce058e01f3814d807ce053e01f38161807ce037e01f3822d807ce01ae01f3840d807ce04a20244809ac10d4026b005b009ac1094026b027b009ac0874026b0233009ac20cc026b02fb009ac0054026b0077009ac042c026b00cd009ac265c026b02df009ac1074026b0003009ac0004026b007f009ac035c026b029f009ac0b74026b02ad009ac0b0c026b013500f9c055c03e7044100f9c204c03e7003b00f9c2b6403e7044700f9c03f403e701ab00f9c040c03e700eb00f9c196403e7063500f9c24a40c3901ab82e1806ae0afa01ab82e2806ae136e032e80abc117402af083300abc20dc02af025b00abc117c02af026d00abc110c0355013582288082a011b00150046c042c011b00830046c2a14011b02fb0046c01dc011b00cd0046c01ec011b000d0046c046c011b04370046c265c011b01150046c0464011b00170046c10d4011b042b0046c1044011b008d009ac27b4026b0911009ac10f4026b017d009ac0604026b0169009ac0594026b07f9009ac07e4026b0133009ac0654026b0137009ac04e4026b013b009ac04fc026b013500abc055c03e708e700f9c016c03e7004100f9c000c03e7000100f9c105403e700a900f9c02ac03e7002f00f9c115403e700d700f9c07bc03e7044700f9c06fc03e700fd00f9c05b403e7029500f9c1a9403e7063f00f9c1a7c03e7060500f9c188403e7010300f9c26dc0025) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8d001cc01a4007309ed001cc0164007308dd001cc1d6400730753001cc1d3400730747001cc1cfc00730737001cc058c00730165001cc06040073017d001cc10f400730077001cc104400730015001cc2444007302a3001cc09d40073019d001cc02bc0073007b001cc00340073011b001cc10dc00730997001cc045400730119001cc0b7c00730017001cc042c00730461001cc0abc0073027d001cc00e40273081d009cc10fc0273081f009cc0a6402730455009cc04d402730043009cc040c0561013582db804d60b72013582bc804d60b2a013584db804d606b603e6801cc215400730461001cc00540073042b001cc107400730411001cc10340073010f001cc1adc007306b9001cc1f2c007307c9001cc102c007307cf001cc042c00730083001cc2a1400730437001cc265c0073011d001cc1c0c007308eb001cc1c04007306ff001cc1bf4007306fb001cc1be4007306f7001cc1bd400730435001cc01dc007306c9001cc1fe4007301f9001cc065400730139001cc05b40073081b001cc0304007300fd001cc251400730441001cc1bc40073093b001cc111c007308a7001cc1bcc00730443001cc22fc007308bb001cc1bbc0073019b001cc1b94007306ed001cc105c007306eb001cc0cac00730039009ac1ba4026b071b009ac1064026b0007009ac00f4026b06e7009ac285c026b01a1009ac1b8c026b06bf009ac1b84026b06df009ac1b74026b000f009ac02a4026b00a7009ac10a4026b) (ReplayFast.packedGroup 0 0x1cc10340073))))
def a13 : List (Nat × Nat) := [(7,0x17808003c81ac0d0067830414009e04902000fa07b03b01c00da06002780e005c01e), (28,0x10007f03f01e40cf06082800fe07d03d81a80c005e027810406002d00e804401c00b), (70,0x4702000fe07e03c819e0c105001fc0fa06002f013c082030016807402200e), (154,0x4001e40ec068033c18209e038015405c01e), (158,0x2f810007e03c819e0be05d828010007d03801940c004f01e00d805c01e), (171,0x5e02ec15804001dc0e806b03401800ac05402400e006c018), (213,0x4001e40e006e033c1820bb05002780e006002780b805001e), (249,0x15208e04682000f206782f81760a003801800b404f02080b805a02300f007402200a), (258,0xbf05f02ec15a0a9047023411408003f81f80f2068033c1820be05d82800fe07d03801b80c005e027812808203601700b404601e00e8044014009)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x150044c042c01130a850044c00e4011309570044c0b7c011300210044c05bc0113000f0044c057c011302fb0044c020c0113001b0044c0064011300770044c0334011308e70044c04cc011307f90044c10e4011300170044c10d40113000d0044c046c0113005d0044c016c011304150044c091c011300a10044c0204011300310044c07b4011301750044c25440113040f0044c0454011301190044c0474011304370044c10ac011300410044c02ac011304250044c02240337081500cdc20ec0337019b00cec035c033b016d00cec00bc033b007f00cec117c033b01a500cec0824033b024f00cec0024033b026f00cec09dc0291019b80068066e086e019b808c8066e0236019b801c8066e081e019b80858066e002a019b82158066e002e019b821a8066e0106019b800d8066e12ae019b800c8066e00ee019b80668066e11ce019b80508066e0082019b80548066e08aa019b820e8066e05be019b808a8066e12a2019b80ba8066e001e019b85428066e0042019b80b78066e02be019b817d8066e0266019b83fc8066e0112019b80df8066e15b2019b820d8066e02e6019b802e8066e03da019b82088066e053a019b80f78066e0542019b80048244202e7039900b9c058c02e70329014a405b608b6016d806b80912011300150044c042c011300830044c01dc011300cd0044c239c0113005d0044c0bec01130a850044c265c011304350044c1074011304110044c00ec01130ad90044c111c011300fd0044c0584011302c30044c0b1c011302d70044c24440113000b0044c022402db06a500b6c18fc02db069f00b6c181402db062100b6c26dc0025016184298037202bf01c700afc088c02bf00db00afc0a9c0535000f801c8003e02de000f80ba8003e0042000f800c8003e0036000f84a88003e12ae000f82078003e001a000f808d8003e086e000f84cb8003e022a000f808c8003e05be000f800b8003e0216000f803b8003e002a000f82088003e10aa000f81578003e04f6000f813e8003e001e015f80568057e015e015f81528057e047a015f81018057e02c2015f84888057e05f6015f851c8057e01b6015f809e8057e0116015f83fc8057e0872015f80058057e0012015f80448057e013e015f82118057e01b2015f83008057e0bfe015f82ee8057e0bb2015f84db8004a011700150045c01dc0117010b0045c0334011701330045c06540117013b0045c07cc11cd000f813e8003e04f6000f80068003e055e000f842a8003e0072000f80b78003e02ea000f80108003e0032000f800d8003e12a2000f84ab8003e081e000f808d8003e022a000f808c8003e002e000f821a8003e0216000f803b8003e002a000f82088003e150a000f80418003e011a000f80348003e02be000f81008003e0476000f813a8003e0546000f84888003e01b6000f851c8003e0112000f80078022e02da008b81cc8022e087e008b80b18022e0d16008b834380ba20113008f0044c002c011308030044c239c011301ed0044c022c0113083b0044c113c011301ff0044c109c0111016d8041805b6150a016d808d805b60232016d821b805b6001e016d83fc805b60732016d81cd805b60266016d8473805b602c6016d828e805b60a0e016d82a0805b60a26016d81ad80b4202c70943005240236002a008d8085802360106008d803b802360856008d820e80236019a008d84738023600ba008d8050802360076008d80208023615b2008d814b802a20073000d001cc046c00730437001cc265c00730115001cc0464007302df001cc005c00730435001cc042c00730077001cc005400730411001cc01ec0073008d001cc01a4007301b5001cc0b24007300af001cc085c00730275001cc0a8c007309ed001cc244400730a85001cc020c0073043d001cc05f400730181001cc05a400730163001cc1f3c0073003900b6c003c02db02c300b6c04e402db085300b6c1fe402db013300b6c065402db016500b6c114c02db021d00b6c084c02db029b00b6c10a402db044700b6c06fc02db00fd00b6c05b402e7051d00b9c141c02e7054100b9c144c02e7053f00b9c0c0402e7094d00b9c0d6c06ad016d84cb805b601fa016d83e7805b611ce016d840d805b60006016d8220805b60356016d8081805b601d6016d8446805b60bf6016d8346805b60c6a016d830e805b6136e001280b2c04fc02cb013300b2c07e402cb085300b2c1f3c02cb001500b2c020c02cb0a8500b2c265c02cb042b00b2c20ec02cb004100b2c113c02cb024f00b2c02a402cb045500b2c059402db015900b6c239c02db044500b6c06fc02db000100b6c06c402db041b00b6c06cc02db00e900b6c040c02db032900b6c0cb402db09bb00b6c196402db030902b44059602ca016d80b9805b60a3a016d82a0805b60a26016d829f805b6129a016d81ad80f9a001f011b0007c10dc001f09970007c0454001f01190007c0474001f02df0007c1184001f02af0007c09ec001f027d0007c003c02db081d00b6c10fc02db081f00b6c0a6402db045500b6c04d402db004300b6c040c02db09bb00b6c195c02db09bd01584003e08c2000f80418003e150a000f821a8003e0856000f83fc8003e03f2000f80ca8003e027e000f80208003e0152000f822a8003e001e016d80b2805b60086016d828e805b60a82016d8289805b60a7e016d84a6805b606b603e680b2c142c02cb04ff00b2c142402cb050100b2c26dc02cb035b01f34003e08aa000f842a8003e08c2000f84cb8003e02da000f840d8003e0086000f82208003a0073008d001cc01a4007309ed001cc058c00730169001cc085c0073003900b2c114c02cb021d00b2c09ec02cb009b0109400e60f960039803b800e608220039800a800e6011a00398034800e61222003983e7800e613da003980b1800e602d2003980c0800e602fa00398151800e6015e00398164800e6036a0039816f800e602160039801c8059605860165809c8059601ee0165822280596037e0165802b806c20273081d009cc207c0539) (ReplayFast.packedGroup 3 0x4b80448012e106e004b84198012e043a004b80538012e084a004b8025801361026004d80df801360536004d81508013605ba004d8156801361222004d8161801360016004d8400801361006004d822e8013600fe004d812d8013601ae004d822f809b20097042b0025c00540097010b0025c029c009704350025c016c009704150025c0bec009700770025c03340097041d0025c10440097003b0025c206c00970ad90025c1104009704470025c05d40097000b0025c01f4009709110025c00bc0097004d0025c09cc009702a10025c1064009701a30025c0bdc009708290025405d6132e0175807e805d6035601758075805d6111a017582fd805d60d1a0175831a805d60c3a017584db8004a0113))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b80108012e02de004b80078012e02be004b817d8012e0106004b800d8012e0032004b803b8012e019a004b84738012e0266004b83fc8012e002e004b821a8012e001a004b808d8012e00ba004b802d8012e04be004b81238012e030e004b80408012e0062004b84a88012e081e004b808a8012e0232004b808e8012e086e004b82158012e0822) (ReplayFast.packedGroup 0 0x4b800a8012e0216004b85428012e0072004b84ab8012e05be))))
def a14 : List (Nat × Nat) := [(7,0x2000fe07e03c819e0c105001fc0fa07b030017809e04101800b403a011), (28,0x2000fe07e03c819e0c105001fc0fa06002f013c082030016807402200e), (37,0x9604702000fe07e03c819e0c105001fc0fa070030017809e04101800b403a011), (69,0x14508e04001e40cf05f02ec140070030016809e04101700b403c01d008802800c004), (70,0x12c08e01f40f606a02d010407403001700b403c01d008802800c004), (156,0x5f01f808003e81e80aa03c), (175,0x3f010007d03d014009a04a01e00b403a00c), (176,0x25807f03b81a80b405401e00c005a012006002800c004), (177,0x10007083781a20cf05001c00c001e), (178,0xad0514258100079034019e0c105f02800fe07d03d01dc0e006a03001780a804f02500f007403601800b805a01e00e8044014009), (182,0xba01e00ea072032015004a015), (185,0x4001e40ec068833c1820be050026811c070030013c05c01e), (186,0x8003c81b80d6067830417c0bb05002380e006002780b805001e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5840d8001603fa000580c380016031a000580ca80016035e0005812580016001e0005802d8001611ce000583fc80016000a00478023801fe1076007f810e801fe014e007f814f801fe04ce016c8023c10e4008f024f0023c2104008f004700a4400ae085a002b808c800ae12b6002b8059800ae154e002b8160800ae1036002b8423800ae03fa083a8005c005c001704350005c0034001709310005c278c001701d70005c074c001701d50005c059c001709ed0005c04a4001700690005c02b4001700b70005c012c001700150005c05ac0017015d0005c036c0017010b0005c020c00170a850005c0bec001700770005c0334001702c70005c0a84001702730005c08540017002b0005c01ec001701710005c0b7c0017041d0005c1f1c0017040d0005c01340017081b0005c07f4001701890005c063c001701950005c06bc0017024b0005c1fe40017007d0005c20ec0017000b003fc10dc00ff011d003fc046400ff0115003fc0adc00ff0997003fc07ec00ff0447003fc03f400ff0787003fc0cc400ff0a2d003fc019c00ff09e7003fc0bdc00ff08ff003fc115400ff0295003fc040c00ff02b1003fc17ec00ff068d003fc26dc0645000b83e38002e13da000b81638002e0296000b805b8002e015a000b80348002e0252000b80858002e00ee000b80938002e0582000b81778002e0072000b82238002e04ae000b8005801fe06f2007f81ba801fe06ee0590803ec114c00fb021d003ec026c0425000b84cb8002e01fa000b82198002e0872000b82068002e05f6000b80858002e00ee000b800a8002e083a000b812b8002e049e000b84208002e0662000b80338002e082a000b80238002e0292000b82058002e0016007d8004801f6062a007d80d5801f6020602b08023c110c008f004700d44013605be004d842880136154e004d814f80136053a004d821b801360232004d808a8013608aa004d822380136132e004d807e80136052a004d834780136020602b08025c00540097010b0025c020c00970a850025c0bec009700770025c0334009702df0025c10ac0097041d0025c2154009702b30025c09ec0097081b0025c049c009701fd0025c061c009701890025c06340097018f0025c06440097083b0025c003c0097004b0026c239c009b003b0026c2b64009b02970026c02a4009b00410026c10b4009b008700594012e002a004b80858012e0106004b85428012e05f6004b803b8012e019a004b82158012e083a004b801c8012e052e004b80548012e014e004b83f08012e084a004b80338012e082a004b80688012e005e004b8031801fa00730015001cc042c00730083001cc2a14007302fb001cc01dc007300cd001cc10ac0073041d001cc2b6400730a35001cc1f8400730415001cc02ac00730425001cc03440073002f001cc018c00fd000f83e38003e0fa2005a8006c0b7c001b00170006c042c001b00770006c0054001b04110006c0034001f04370007c0464001f01150007c046c001f09970007c00e4001f040f0007c255c001f09510007c006c001f00190007c0084001f016f0007c003c0097015f0025c012c009b00ad0026c06dc009b02cd0026c02bc009b02a50026c08f4009b09110026c0b0c009b02fb0026c28e4009b013d0026c013400fb07f9003ec10e400fb000b003ec002400fb007d0040c108c0103009f0040c0364010306010040c17fc010305dd0040c1764010309b70009401f60216007d816f801f6027a007d8429801f608ba007d817d801f6002a007d803b801f6019a007d821a801f611ce007d80f6801f60062007d802e801f6030e007d812f801f600b6007d820a801f6005e007d803e8020610760081810e8020605360081847a80206088e0081812d8020608820174803ec214c00fb0997003ec095400fb024f003ec206c00fb0445003ec06fc00fb01b1003ec0a6c00fb041b003ec115400fb0173003ec06cc00fb003f003ec0ca400fb0923003ec26ec00fb08ab00ba40136002a004d803b801360216004d80668013605be004d809980136032a004d809b801360276004d8130801360116004d847380136040a004d822280136037e004d80d8801360536004d820d8013608aa01728025c00540097010b0025c0b7c009700390025c00840097016f0025c003c0097015f0025c00640097001b0025c2544009709570025c103c0097000d0025c046c009701150025c0464009704370025c005c009704350025c01dc009704110025c2a14009700830025c012c009b00690026c06d4009b02c90026c085c009b023b0026c0a8c009b09110026c0b0c009b0a390026c04e4009b08530026c013400fb07f9003ec023c00fb000b003ec002400fb08e7003ec061c00fb007d0040c08740103029b0040c111c010301bf0040c05d401030441040d401f60106007d8473801f60142007d80f6801f610a6007d8542801f6132e007d821a801f60856007d8020801f601ba007d841d801f60152007d8222801f6037e007d8127801f608aa007d80d8801f60836007d80b9801f60366007d801f801f60652007d8491801f61376007d8455805d2009b01390026c0054009b00830026c265c009b01330026c239c009b004d003ec114c00fb021d003ec084c00fb029b003ec10a400fb0447003ec03f400fb051d003ec150400fb0513003ec14fc00fb094d003ec0d6c06ad004d809f80136002a004d8041801360856004d80208013602ca004d8054801360732004d81cd8013608aa004d80b180136052a004d828e801360a82004d82898013606b602d08025c00540097010b0025c020c00970a850025c0b7c009700390025c00840097016f0025c003c0097015f0025c00640097001b0025c255c0097000d0025c046c009700170025c10d4009700770025c10ac009704110025c0334009702fb0025c239c0097005d0025c0204009701330025c016c009707f90025c012c009b0a390026c087c009b02390026c0aac009b00a70026c2444009b029f0026c1094009b000b0026c035c00fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x584988001613c6000580eb8001603a6000580ea8001602e2000580b58001602ce0005803d8001613da000580948001600d20005805680016016e000580a58001602ba000581398001605420005816380016019a0005817d80016150a000580418001601b6000580258001600160005801580016000a0047821b8011e023a0047808a8011e056e004784cb8011e008e004d803f801360ff2004d80408013610a2004d80268021e053a0087842f8021e088e0087807e8021e0d4a0087831f8021e0b8e0087834f8021e136e008781808021e06b602d08040c10d40103007f0040c265c010300150040c042c010300830040c0bec010300770040c03340103041d0040c206c010301870040c06240103018d0040c063c0103024b0040c239c0103005b0040c00ec010304090040c0bdc01030ad90040c1154010304470040c03f4010302950040c040c010303290040c0c6c010300d50040c17ec0561007f800a801fe0216007f8041801fe0856007f83e9801fe001e007f8053801fe0156007f8051801fe043a00408023c265c008f02fb0023c0054008f00770023c042c008f00cd0023c0b7c008f04350023c1074008f01950023c04ec008f081b0023c00ec008f08510023c0134008f0ad90023c0a7c008f04470023c1154008f00fd0023c0a54008f01030023c0c6c06510005800a8001602160005804180016150a0005817d8001600ee000580668001605be0005821580016024e00058553800160582) (ReplayFast.packedGroup 0 0x5800b80016086a000580858001600ee0005800a8001605be00058006800160892))))
def a15 : List (Nat × Nat) := [(2,0x8003f81f80f2067830414007f03e818009e04101800b403a011), (7,0x23811a03e810407402d00f0074022005), (21,0x5f825c0fe04001fc0f406e03201680ac054027810406002f016808802400e), (28,0x960490238114040017008203e01c80c005a01d0088038016004), (62,0xb501f40f406e035812805a00b), (63,0x12c08e01f408203a01800b805a01e00e8044014005)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179009bc0ae4026f0177009bc0af4026f0259009bc0b8c057d0029800b800a6000a00298206800a6009a0029800a800a6021600298542800a6008e0029804f800a60032002983e4800a6086a00298005800a601060029817d800a600ee00298066800a60052013783fc804de02fa013784f6804de058e0137809b804f6086e013d8090804f60232013d808a804f6027e013d809e805261036014980fe80526032e0149808e80526006a0149816180526028e0149842281fea027b0997009ec0014027b0441009ec04f40293008900a4c08bc01f9013f84cb804fe0d26013f82e4804fe020602b0809ec0064027b017d009ec27b4027b02c7009ec00d4027b08270161404de00320137800a804de021601378542804de000a01378026804de05f60137800b804de081a01378023804de013e01378014804de0ff2013780be804de13da01378163804de0f920137821a804de001601378041804de00ee01378066804de026e013d840d804f603fa013d80cb804f6023a013d815c804f6006a013d80a3804f6108a07fa809bc005c026f0005009bc0064026f017d009bc27b4026f00b7009bc0bbc026f008b009bc265c026f0441009bc0224026f0137009ec08bc027b00fd009ec1a4c027b05c9009ec040c01d50137800c804de02fa013784f6804de058e0137815c804de104e0034804fc1aa4013f05d3004fc1abc013f060d004fc1a6c013f054f004fc0304013f02d5004fc0de4013f01c1004fc0354013f093b004fc0bfc019d002980ca800a603f20029800c800a6002e0029821a800a6000a00298026800a600160029800a800a6021600298041800a6150a0029817d800a600ee00298066800a61036002980148027e13da009f80bc8027e058e009f808e8027e013e01378090804de0586013780ac804de104e013780aa805da023b0235008ec08cc1075009f815c8027e02b2009f84138027e02aa01768044c265c011308ab0044c229c011308b90044c22fc011308bb0044c0264011305cd0044c161c011305c90044c1674011302d50044c0efc011302ed0044c25340113093b0044c03940113089501d3400a6088200298114800a6039a00298099800a6000a00298026800a6002a00298085800a6150a00298023800a605f60029800b800a600ee00298215800a6083a0029821e800a6030a002980be800a601a20029856c800a60836002983f0800a601520029822a800a6044a00298229800a600520089821b8022602320089808a80226132e008981988022601820089807e8022612860089804c80226114e008982e6802260b0e008982e880226077e0089846280226136e008981f58022607ae00e48014c042c005300150014c10ac0053041d0014c01dc00530ad90014c1f84005300a90014c1154005301690014c06140053043d0014c1104005300190014c1034005300170014c10d4005300050014c01340053000b0014c1044005300890014c00a4013f00b7004fc0b1c013f02ef004fc0af4013f02b9004fc022c013f02e1004fc0964013f0997004fc027c023b00fd019840346088e01c88044c05a40113017d0044c06140113043d0044c11040113040d0044c1f24011300170044c10d4011300050044c01340113000b0044c00540113010b0044c020c01130a850044c0bec011300770044c03340113042b0044c107401130ad90044c28d40113041b0044c1f84011300df0044c02a4011304550044c021c011302e10044c022401a302b90068c096401a300a70068c265c01a3009f0068c03f401a306090068c1a4c01a305c90068c0ac401a302ff006a4029e06f200a781ba8168a013f08ab004fc265c013f08a7004fc22e4013f08bd004fc023c013f0043004fc03ac013f0609004fc0bfc01a9008f84558023e0b9a008f82e48023e0baa008f80dc824ea011301850044c10f4011300190044c0b2c011302cf0044c0bbc0113008b0044c265c011300890047c03f4011f00790047c1a4c011f09bb004c4022e06f2008b81bb81672011308ab0044c265c011308a70044c22e4011300990044c1734011305c90044c1754011301b9049d4021e024e0087816980af2008f00190023c0bec008f010b0023c01dc008f041d0023c046c008f004f0023c2b64008f09770023c111c008f017d0023c0604008f01c90023c07340ff1000b800a8002e0216000b80418002e150a000b817d8002e00ee000b80668002e083a000b82308002e10aa000b80068002e0016004780408011e050a004780238021e0522008781438021e051a008781448021e051e0087841d8021e11ce0087840d8021e0076008784c18021e122a0087800d8021e15b2008782238021e0392008780be8021e100e008784f68021e02f201768040c042c010300770040c10740103082f0040c20ac15b10047800c8011e002a004780858011e001a0047842a8011e08c2004780418011e150a0047817d8011e00ee004780668011e083a004781428011e0522004781468011e0516004781478011e10760047840d8011e13060047848a8011e006a004783fc8011e0302004784f68011e02f2004780bb8011e0fc60047856c8011e088e01c8801ac0064006b017d001ac0544006b09ed001ac05e402ed000b800a8002e0216000b80068002e10aa000b82308002e0106000b85428002e05f6000b803b8002e019a000b820f8002e0236000b800e8002e008e000b8005800d6050a00358143800d6051a00358145800d611ce0035840d800d6006a008180258020600d6008180c08020600e609ec8026c1f44009b04e30026c11e4009b04ed0026c13a4009b0a350026c0304009b044700e04012e003a004b820f8012e11ce004b83fc8012e006a004b80be8012e135a004b8039801aa008f010b0023c01dc008f041d0023c014c008f082b056c400360856000d842480036109a00a88005c0074001702fb0005c042c001700770005c1074001707c70005c013c00170ad90005c25dc001704470005c20ac0017017d0005c0604001701c90005c07340ff1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8f80628023e0196008f840d8023e0836008f83f08023e03fa008f80548023e023a008f822a8023e0572008f815e8023e04ba008f81718023e011e013d807e804f60d4e013d8304804f60d46013d8349804f60c86013d84db804f605d2013d81ad80f9a011f09970047c22ac011f00890047c2284011f03c50047c0304011f01630047c0264011d01378002804de009a0137800a804de021601378542804de008e0137800b804de003201378014804de0302013784f6804de016e01378177804de0116013784cb804de086a01378005804de0882013780a0804de01120137809b804f6045e013d807e804f60d26013d82e4804f6020600ea809bc0064026f09ed009bc02dc026f02ef009bc0b1c026f) (ReplayFast.packedGroup 2 0x8f800c8023e0052008f80c08023e13da008f81638023e016e008f83f98023e002e008f80028023e081a008f80268023e002a008f80858023e150a008f80238023e013e008f821a8023e0016008f80418023e05f6008f803b8023e019a008f82158023e083a008f81778023e0116008f84cb8023e026e))))
def a16 : List (Nat × Nat) := [(5,0x4b023807f03e01ec0c005e02781040740300168074022004), (6,0x4b00f606b01e00c005a00c), (20,0x12c08e04001fc0fc079033c1820a003f81800bc05a0278120082030016807402200b), (26,0x1b80bc04f0268118082030016807402200b), (35,0x8e01fc0f806403001780b404f02080c005a01f00e8044016004), (37,0x28810203201780ae054027812007c030016808804001f0090044014004), (38,0x23810007e03c819e0a003e018009e0410168074022005), (64,0x4700f605b02080b403a011), (67,0x7f02000fe07a037017808203e01e00e0060020), (68,0x10007e03c81ba0d6067830417c0a003e018005c01e), (69,0x3f01820bf05d81f005c01e), (71,0x12c08e04001fc0fc079033c1820a003f81800bc05a027810407c030016807402200b), (79,0x10007e03c819e0c105d828011407c039818009e01e), (83,0x3f01820bf05d81f006c01e), (104,0x5700f806002e81680a804c), (142,0x5880fe072037819009e022), (159,0xfc079038019e0be05d828011407c03000d805c01e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44100a0c0f140283081b00a0c0304028305d300a0c031c0c95013f800a804fe00ee013f8085804fe019a013f802e804fe11ce013f800d804fe0276013f80f8804fe05f6013f8216804fe0052013f83fc804fe02fa013f84f6804fe016e013f8163804fe12b6013f8059804fe0572013f8423804fe10a6083a8001c0044000700170001c10d4000700050001c01340007000b0001c042c000700770001c024c0007013f0001c000c0283037500a0c0ddc0283063900a0c190c0283064700a0c14940283062700a0c0304028301c100a0c04f40283064d00a0c0b840461013f800e804fe002a013f8085804fe0106013f8542804fe009a013f817d804fe00ee013f8066804fe02d2013f84f6804fe00e6013f8163804fe0066013f8354804fe0d5e013f82a7804fe152a013f8060804fe05c2013f835a804fe027a013f834d80702027b08ab009ec0b54027b01b9049d400ce083e00338036800ce023a003380f6800ce03fa0033818c8206a000700050001c0134000700170001c10d40007000b0001c0044000700930001c00740007041f0001c00540007010b0001c020c000702fb0001c01dc000700cd0001c04dc000700030019c023c006709ed0019c01cc006701790019c0b1c0067006b0019c01b4006702b90019c0af40067045d0019c214c0067025d0019c20a4006703030019c206c006708330019c061c006702630019c096c0067003304734023e087a008f80c28023e011e013d809e804fe0d4e013f8304804fe0d46013f82a2804fe0c86013f81a4804fe0696013f84db804fe06b6013f8176804fe118a013f806a804fe067e0354809bc0074026f041f009bc020c026f042b009bc05f4026f09ad009bc01cc026f0179009bc0b1c026f006b009bc0ae4026f0853009bc20a4026f081b009bc061c026f0191009bc239c026f07db009bc05dc026f014f009bc2024026f004100544000e083a0003803b8000e0216000382238000e15b2000380028000e009a0003800b8000e086a000380058000e0022000380498000e003a0003820f8000e002a000380418000e150a0003817d8000e019a00038001804de13da01378039804de02f201378163804de00d60137815c804de057a0137822e804de10a60137812e804de105201378181804de103601378419804de030e01378131804de04b6013780198239a0007043d0001c0614000701810001c1fe4000701330001c0654000708e70001c102400070003009bc206c026f06af009bc1834026f054f009bc1acc026f064b009bc2534026f00d5009bc0bb4026f035b009bc0d2406ad000384738000e08120003820d8000e003a0003820f8000e002a000382158000e083a000382088000e08820003818c8000e00e6000381658000e12220003815c8000e057a00038001804de08ba0137812e804de04b2013780a0804de026e013f8353804fe0c12013f8351804fe0c86013f8311804fe136e013f81768004a026f013f009b4050610e60141843a805060aa2014182938050606c6094e809fc22ac027f08a7009fc0304027f08bb009fc0efc027f093b009fc0434027f013f00a0c0354028302ed00a0c0d2405e1013f8455804fe1186013f80dc81842026f08ab009bc191c026f0525009bc1924026f0627009bc1934026f0615009bc0d8c026f01b9009bc0f6c07ed0093800e8024e083e0093800a8024e0216009380418024e150a0093817d8024e00ee009380668024e08220093811b8024e00520093802b8024e13da009384888024e02fa009383fc8024e0266009384738024e00a2009383eb8024e017602f4802bc10b400af041f002bc01cc00af00b7002bc0b1c00af006b002bc256c00af00b3002bc0ae400af07d900b0400a6046e00298216800a605f60029800a800a600ee00298085800a6019a002980c0800a613da0029805b800a602f200298163800a612b6002980cc80ae2002300050008c005c0023010b0008c01dc0023041d0008c1034002300290008c015c00230ad90008c111c002300110049c10dc012701190049c04540127011b0049c265c0127013f0049c0304012701370049c0f44012709430049c0704012703d30049c2a6c012705cd0049c22cc12490011820e8004600ee001180858004600520011802b8004615b2001182238004602a60011800a8004613320011840a8004600320011820680046002e0011821a80046000a001180268004600160011804180046150a0011817d800460022009380a08024e06ee009380458024e046e00938049825aa0283000500a0c0504028f023700a3c08bc01350141800c80506000a0141800a8050600e20141804d8050605c6014180c280506057a01418163827b201370997004dc03f4013706a7004dc1824013706a3004dc1a4c01370643004dc172401370103004dc26dc0137035b004dc26ec05a100718206801c6085a00718049825aa002300190008c10340023041f0008c2774002309770008c01c4002300bb0008c0b2c0023043d0008c0614002301810008c05a400230011004dc0bbc013707f9004dc0ae401370429004dc026c028301f900a0c20ec0283025700a0c04f40283037500a0c0ddc0c4d013d8047804f60d4e013d8304804f60d46013d82a2804f60c86013d84db804f606b6013d817680d5a011f03d10047c2584011f00c10047c1534011f09a90047c1524011f09810292400a6003200298206800a6002a00298085800a6010600298542800a6000a00298026800a605f60029803b800a6019a0029800b800a6008e0029804f800a60052008f821c8023e0fe6008f80c08023e13da008f80bc8023e011e013d821b804f60232013d808a804f6132e013d809f804f60182013d84a1804f6026e013d8220804f60196013d840d804f60836013d83f1804f603fa013d804c804f6023a013d82e6804f60b0e013d82ce804f602ee013d80e0804f601ca013d816a804f605da013d84a6804f6028e013d844c80e9a026f0943009bc265c026f0089009bc0704026f05cd009bc240c01d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14984738052604420149840180526026607f8804ac002c012b0015004ac042c012b0083004ac2a14012b02fb004ac01dc012b00cd004ac10ac012b041d004ac10b4012b001f004ac00a4012b013f004ac00ec012b0ad9004ac051c012b017d004ac201c012b080b004ac27b4012b00a9004ac02dc012b0179004ac0b1c012b009500a4c02cc0293017700a4c0ae4029307dd00b04051e0ff2014780e6807220283000300a0c00440283001700a0c10d40283000500a0c01340283000b00a0c00540283010b00a0c020c02830a8500a0c0bec0283007700a0c03340283041d00a0c22ac0283044700a0c2b640283041b00a0c00ec0283018d00a0c04fc0283008b00a0c265c0283008900a0c22840283) (ReplayFast.packedGroup 2 0x25600060095800880256002e0095821a80256000a009580268025600160095800a8025602160095804180256150a0095817d8025600ee00958066802560822009580a080256012a01498045805260136014980478052608b20149817180526057a014981638052605b20149851b805261222014984ec80526156e))))
def a17 : List (Nat × Nat) := [(1,0x12c08e04001fc0fc079033c1820a003f81800bc05a027810407c030016807c03a011), (8,0x4b023810007f03f01e40cf06082800fe06002f013c082030016807402200b), (20,0x11c07f033c18207f03d01900bc05a027812408203e01800bc05a02200e804401c00a), (25,0x11e03f81c80de06402f01680a804f01f008804001f00e804801c004), (43,0x25811107f01fc0f406e02f01680a804101f00f006002f016808003e0120070030014004), (56,0xdc04a01f00c005e02d00d003801800b), (71,0x8003f01e40dc067830417c0bb05001f00c0051027810405c011), (73,0x9604701fc0cf06081fc0f405e02d013c08203e01800bc05a01f00e8044014004), (74,0x12c08e04001fc0fc079033c1820a003f81b80c005e02d013c08203e01800b403a011), (77,0x2000fc079037019e0c105f02800f8070030013c05c01e), (155,0x4b01fc07f03d01b80bc05a02a013c09a03e01e00e806002e016808003e0120088030014004), (158,0x2000f907903901c20de06e833c140092), (159,0x23811b07f033c18207f03d01b80c805e02d013c08203e01800bc05a02200e8044014004), (163,0x1b807c03201800ba05a02a0130090004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f800f8013e05de004f80598013e131e004f84f68013e0fae004f84738013e087a004f80be8013e0302004f848b8013e00ba004f80998013e0e0e004f801d8013e0ff2004f80f48013e088a004f82a38013e0d42004f81bc8013e1376004f853d8013e114e004f8459824ea007b008b004a4004600ee0011820880046002a0011848880046009a0011817d8004602160011806680046083e0011808d80046003a001180358004600da001184f680046009e0011821e8004602fa001180c0800460022003d800d800f600a2003d8099800f60ff2003d82a3800f60d42003d806080f4200370607000dc1454003700c101e8400460faa001180268004605f60011800a8004600ee0011808580046019a0011822380046146a0011801e800460022001b83fc8006e01be001b80998006e024e001b84738006e05c2001b83078006e0c0e001b83058006e0a2a001b8060804f2002308ab0008c1134002305470008c1a840023056d0008c03040023093b0008c0edc0049000380028000e009a0003817d8000e002a0003803b8000e0216000380668000e002e0003821a8000e150a000380418000e0016000380088000e0006001b821b8006e0242001b808c8006e022a001b808d8006e132e001b804a8006e0282001b804d8006e0152001b81178006e08b2001b84cb8006e05f6001b800a8006e00ee001b80858006e019a001b800d804ee1026013b840a804ee088a013b8453804ee02760145821d80516029a014580de805160442014580ad80516047e09d8809dc265c02770077009dc005402770411009dc028c027709ed009dc28dc02770911009dc293c0277040f009dc239c02770707009dc04cc027701e9009dc1fe4027709bb009dc002402770327009dc0c440277030b02b24028e08b200a3811c8028e058e00a3855b8028e13b200a381618028e043600a3822e8028e108200a3841d8028e03f200a381328028e0ff200a381038096a00370459000dc0bec00370015000dc01dc0037010b000dc033400370435000dc107400370145000dc276400370221000dc086c003700a3000dc2b640037003b000dc01740037013b000dc239c003707f9000dc006c02930a3700a4c05e4029302c700a4c066405850145811c8051605b2014584f680516146e01458527805160586014582078051611ce014583838051610a6014580c38051603d20145840d80516088200ea8054c22a4015306930054c030407a500a3822c8028e039200a380a38028e039600a384738028e003600a3851b8028e028a00a380bc8028e047200a381638028e02ee00a384ec8028e058600a3842580662012b0089004ac22840291000380088000e002a000380858000e0106000385428000e000a0003800b8000e086a0003803b8000e08560003820e8000e00060095840a80256088a0095804a8028e046e00a381178028e046600a3808e8028e03ea00a381168028e008200a380548028e08aa00a381128028e037a00a3856c8028e00a600a380458028e0292009a804ac000c012b0445004ac0044012b0017004ac10d4012b0005004ac0134012b000b004ac0054012b010b004ac020c012b0a85004ac0bec012b0077004ac0334012b0411004ac0254014700a300a5c022c0297014900a5c05040297009b00a5c1164029702e300a5c0af4029702c700a5c0b6402970a3700a5c244402970ab700a5c2764029708e700a5c200c0297022100a5c04cc0ff1014984cb8052602160149803b80526083a0149845580526088e014981e180526078a014980448052615b2014984448052607520149844c8052601820149820d8052612760149804c80526115e014982c3805260b3a0149817680526129a03a68051c005c014700050051c00540147010b0051c2a14014700830051c0044014700030051c0254014708150051c204c014704350051c01340147000b0051c0bec014700770051c03340147042d0051c007c014700a300a4c0504029309ed00a4c02dc029302c700a4c256c029300b300a4c0ae4029302bd00a4c211c0293045d00a4c09740293083b00a4c07b40293026500a4c239c02930085012d40506030a014180be805060302014183fc805060266014184738050608120141805d8050606f2014182e4805060a2200fc805dc265c017700fd005dc182401770693005dc1724017700d5005dc0bf40177031b005dc26ec065100a3800f8028e085a00a3840a8028e0f6a00a382228028e002a00a3803b8028e021600a380668028e002e00a3820e8028e115600a382238028e078600a381e28028e15b200a384448028e10fe00a381d48028e083600a384168028e0f1e00a38051802ee0ed600bb83b2802ee143a00bb8503802ee131200bb83ad802ee13da00bb805b802ee02f200bb8163802ee12b600bb8059802ee02ee00bb815c802ee108e00bb80a2802ee107600bb80f68239a014707c10051c23c4014707bd0051c1ee4014707ad0051c1e84014707970051c1e4c0147078b0051c22ac01470a030051c2674014707890051c229c014700c10051c0094014707910051c24ec0147013d0051c1e54014708b30051c1e7c014707ab0051c1edc014707bf0051c1eec014702e10051c08c4014700870051c029c014700f30051c0cac0ab1009580268025605f60095800a8025600ee0095808580256019a0095820e8025608220095820f80256003a009580298025615b2009584ee80256088e009580de8025600e60095805d8025613da0095848880256087a009580c0802560ff2009580998025611ce009583eb8025605ea009580478025606ee00958321802560a4a0095806080f42000700110001c00540007010b0001c020c00070a850001c01dc000700cd0001c0014000700170001c10d40007042b0001c107400070003004ac0254014702370051c08bc014702330051c022c0147009b0051c0224014708ab0051c111c014708a10051c2b64014703c30051c00ec0147043b0051c226c014702270051c028c0283022500a0c01040151) (ReplayFast.packedGroup 3 0x23d000dc0b34003700bd000dc0134003702fb000dc005400370077000dc042c003700cd000dc005c0037004f000dc04ec0037001b00a2c27b4028b0a4f00a2c103c028b095100a2c007c028b070700a2c022c028b01e900a2c265c028b009b00a2c02a4028b045900a2c0b8c028b09bb00a2c03ac028b09d900a2c0af4028b0aa700a2c0264028b044100a2c0884028b008100a2c106c0195001b821e8006e030a001b800d805160282014582a38051601fa06a0809dc0064027702ef009dc27b40277008b00474013e00ee004f82088013e002a004f84888013e009a004f817d8013e0216004f80668013e086a004f820e8013e1156004f82238013e15b2004f820d8013e007a004f82168013e046e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f804a8013e0152004f804d8013e011e004f822c8013e045e004f84c88013e156e004f84f68013e146e004f85278013e13b2004f84018013e081e004f800c8013e0e0e004f81108013e0ff2004f80f48013e0266004f84dd8013e01d6004f84738013e064e004f81888179a00370005000dc000c003700b1000dc04bc003700ad000dc00440037) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x380668000e05f6000380268000e00060011805880046025e0011805680046047a00118488800460022001b800d8013e086e004f80908013e0232004f808a8013e132e) (ReplayFast.packedGroup 0 0x380028000e002e000380858000e00ee0003800a8000e0822))))))
def a18 : List (Nat × Nat) := [(1,0x11c08003f81f80f2067830414007f030017809e04101800b403a011), (30,0x23810007e03c81ba0cf06082ec14007c030013c08202e016807803a011), (74,0x23810007e03c81ba0cf06082f814007c030013c08202e016807803a011), (81,0x11107f02000fe07a03901c40dc06402f01580a804f026010406c0300168088022004), (84,0x4001f80f206e035419e0a004901f00c004f), (93,0x2000fc079037019e0be05d828010c07c038018009e01e), (157,0x25c11008003f01e40dc06783041760a003f81f00c004f02080f806002d00f007402200b), (160,0x8003f01e40dc06783041760a003e01900c0054028813c04401e0090044014004)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3813e8000e00120003814e8000e0536000380178000e043a0003806b8000e008200aa8000c005c0003010b0000c01dc000300150000c1074000300050000c0004000704490001c24c4000709e30001c075c000701d30001c0754000701670001c27b4000701290001c01a4000700ad0001c02dc000702390001c0b1c000700cd0001c000c000f04370003c0484000f01190003c0254000f009b0003c0044000f04590003c0264000f09d90003c106c000f031b0003c0884000f0ad90003c027c01890003800a8000e0216000380418000e009a0003817d8000e00ee000380668000e086a000380018001e000e001b80088006e06f2001b800d800f608b2003d8171800f613b2003d8553800f60442003d840d800f60196003d80c6800ea002305bf00084008605c60021855b80086154e00218421800861036002180fe820ea00370997000dc02ec003700fd000dc1024003706a9000dc239c00370187040d400460b9a001180e081722000f004d0003c0bec000f00150003c01dc000f010b0003c0334000f040d0003c0bbc000f009f0003c022c000f081b0003c026c000f01890003c063c000f04590003c0b8c000f09d90003c049c000f02210003c03140071000380268000e05f60003800a8000e00ee000380858000e019a0003821a8000e083a000382238000e007a0003856c8000e085a000381778000e01660003820d8000e00760003802e8000e031a000384738000e1036000380428000e0ba60003804f8000e014e0003817e80ca2000300050000c005c000304350000c01dc000300150000c1044000300030000c01d4000300690000c0b24000300af0000c2444000307cf0000c00440003001b0000c10dc000301190000c0454000309970000c0004000f008f0003c02a4000f09ed0003c293c000f040f0003c1c1c000f01e90003c26ec000f00990003c0c9c000f00eb0003c0c6c000f03110003c0c3c000f05e9006a40006132e0001803b8000608220001800a800061222000183e780006083a0001845580006088e00018044800061142000181e280006078600018060800061112000181d48000604fe0001849d80006000e0001800080086030a002184f680086149e00218207800860e0e00218067807a2000309970000c1f3c0003006f0000c0004004309170010c1c1c004301e90010c0364004302fd0010c0bfc004303010010c178401a9000780448001e132e000784558001e083a000782238001e1142000781e28001e0182000781e18001e07520007849d8001e1162000784598001e11120007813f8001e00ee000782088001e002a000784888001e081a0007800c8001e13da000780c28001e00de00078003800860042004f806c8013e05fe004f81808013e0bc200d48010c161c0043059d0010c168c0043058f0010c03540043033b0010c0d84153d001b800b8006e086a001b80028006e0006001b803a8006e00d2001b81648006e015e001b80088006e00ee001b82088006e002a001b84888006e0f9e001b80858006e0106001b85428006e0476001b805c8006e0256001b800d800860276002180108013e13da004f851b8013e149e004f82078013e12a2004f800f8013e0e0e004f80458013e03d2004f84cb8013e0136004f80548013e1376004f822c8013e05c6004f855b8013e01d6004f81938013e13b2004f80938013e0576004f82288013e1006004f84598013e116e004f81108013e0436004f82198013e04d2004f81fb8013e0d3a005e8010c0614004300210027c047c009f0511007e400860d22002182a18050200370017000dc10d400370005000dc000c00370075000dc01a4003702c9000dc02bc00370011000dc01dc00370411000dc005400370911000dc1f3c003700b9000dc042c0037041d000dc22ac00370447000dc006c004300210027c27b4009f0a4f0027c103c009f001f0027c1c1c009f008b0027c07a4009f09970027c0224009f09bb0027c0c9c009f08a10027c22cc009f03c50027c0c4c127500218223800861156002183e780086087a002180c28008602fa002180c0800860042004f80b48013e009e00b18045802c6132e00b18044802c6114200b181e2802c6018200b1849d802c6076600b18037802c6000200b1848b802c60e0e00b180f4802c601b200b1817e802c605fe00b18180802c60bc200d48037c265c00df05590037c158c00df0301006c4013e1156004f83e78013e0106004f85428013e086a004f82168013e12b6004f80598013e0fae004f848b8013e0e0e004f80f48013e06f2004f84cb8013e1376004f8027801be11ce006f840b801be1032006f8408801be0ff2006f8037802c6051600b1815c802c608c202848027c07b4009f01330027c1fe4009f080f0027c1a54009f06910027c20ec009f013d0027c211c009f069d0027c0b840575001b82238006e1156001b800b8006e086a001b80028006e0006001b803a8006e00d2001b81648006e015e001b80088006e002a001b80858006e150a001b805c8006e0256001b83e08006e11e2001b803b8006e083a001b82068006e0032001b81778006e013e001b84f68006e0116001b83da8006e087a001b80c28006e0302001b80b48006e132e001b80448006e1142001b81e28006e0786001b80608006e1276001b84448006e10fe001b844d8006e027a001b81d98006e0f1e001b83ad8006e140e001b83b28006e0ed6001b85018006e0f12001b83c88006e0f2a001b83cf8006e0f56001b83db8006e0f7e001b83dd8006e05c2001b815e8006e024e001b82308006e01e6001b807881562002300770008c1044002300150008c2444002307cf0008c042c002300830008c2a140023041f0008c046c0023001d0008c01ac0023006d0008c27b4002307e90008c014c0023043d0008c05f4002301810008c05a4002300510008c04cc002302870008c1fe40023080f0008c1a54002306910008c14f4002300c10008c0f440023013d0008c1a74002302e10008c0af4002304610008c00340509) (ReplayFast.packedGroup 3 0x1d0002c27b4000b00730002c01a4000b00ad0002c077c000b02c70002c01ac000b006d0002c0334000b02fb0002c2a14000b00830002c076c000b0aa70002c014c000b08250002c206c000b01fd0002c0a34000b011d0002c0af4000b04610002c00340509000380e88000e0306000381728000e0896000380858000e00ee0003800a8000e08560003820e8000e0822000380e28000e15060003848f8000e03be000380f08000e03ca000380f58000e0552000384888000e13da0003851b8000e019a0003817d8000e15b20003851a8000e150a000380418000e003a0003800c8000e003e000380b78000e11ce0003820a8000e01b6000380188000e00ba000380508000e02660003801d8000e0ff2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x780858001e01060007803b8001e019a000780e88001e0306000781728001e0822000784888001e13da0007851b8001e0f9e000784a88001e0032000784738001e01a6000781438001e154e0007815e8001e08c2000780068001e010202848002c0744000b01830002c0b94000b044b0002c042c000b00770002c0054000b041f0002c046c000b) (ReplayFast.packedGroup 0 0x1e002a))))
def a19 : List (Nat × Nat) := [(0,0x4001fc0fc079033c1820a003f818009e04101800b403a011), (1,0x7e033c0fe07d030813c08203a01800b403a011), (2,0x7f01fc0f80610278104074030016807c03a011), (3,0x4b023811007f01fc0f8061027810407c03a01800b403a011), (8,0x2000fc06f037019e0a004f01f00c001e), (16,0x17e0b801fc0e206a03201680ac054027810407c0300138088024011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5d000fc2a14003f0435000fc000c003f0a51000fc1c1c003f01e9000fc103c003f02fb000fc0744003f02e5000fc10ac003f041d000fc00ec003f0ad9000fc070c003f07f9000fc2004003f0803000fc246c003f0241000fc2adc003f001d000fc0e64003f03a1005a40076132e001d804c80076064e001d818d80076063e001d800d80076114e001d8220800760622001d832f8206a003705fd000dc196c0037030d006a4002603060009803b80026002a00098208800260012001b80348006e1222001b84f68006e0f9e001b84a880382001301d10004c060c001302e50004c112c0013010b0004c01dc001300150004c1044001300cd0004c0bec00130009000dc04bc003700ad000dc0b34003701e5000dc049c00370911000dc27b400370aa7000dc2b2c003701db000dc200400370049000dc2544003701bb000dc110c003702bb000dc09ac00370823000dc206c003701af00d34002605f60009800a8002600ee0009808580026019a0009821a800260006000980028002603a2000980c18002605ca0009822580026083a00098542800260106000980038002603be00098163800261596000980ed80026154e000980e1800260376000980048006e1036001b80328006e1046001b83e88006e09c6001b823c8006e094a001b815d8006e00ce001b84dd8006e06f2001b811b8006e083600988004c2a9c001300830004c2a14001301fd0004c0a340013011d0004c0af4001304610004c00340509) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f818b815aa003f0187000fc0654003f08e7000fc20c40ff1001984cb8006601320019819680066073a001984dd80066110e0019831c8006600360019808680066069202f0800ac060c002b09ed000ac0064002b0015000fc01dc003f010b000fc0334003f0a37000fc1044003f0911000fc1f3c003f0083000fc239c003f0187000fc04cc003f) (ReplayFast.packedGroup 1 0x15800a8007603ca001d80ed800760886001d840080076008a001d800f80076003a002f84dd800be064a))))
def a20 : List (Nat × Nat) := [(4,0x7f03f01e40cf06082ec14007f030813c08203e01800b403a011), (10,0x23811008003f01e40e0067830417c0bb050027c136094049023811008003f81f00c205e02d01500a004f026010406c03001700b404001e00e8054024011005002400c004), (12,0x7e03c819e0c105f02ec1580a004f827013409004701f009e036017007801800a), (13,0x7e035413e09704902280f8036), (15,0xa98150098048009002800c004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)/2<1441 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)/2<1441 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 33, outRef (128+i.val)/2<1441 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<161) : outRef i/2<1441 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<161 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<161 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<161 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<161 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<161 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<161 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<161 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<161 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<161 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<161 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<161 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<161 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<161 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<161 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<161 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<161 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<161 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<161 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<161 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<161 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<161 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<161 → wantedMask (newAt (1344+i.val))=get4 s21 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 33, newAt (1408+i.val)<161 → wantedMask (newAt (1408+i.val))=get4 s21 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1441) : newAt i<161 → wantedMask (newAt i)=get4 s21 i := by
  by_cases he0_11 : i<704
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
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
    · by_cases he17_20 : i<1280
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
