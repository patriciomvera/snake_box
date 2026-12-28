import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2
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


namespace C6NextFresh
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x747890d683490d3835445051264414218087c21b1191104076c43407801f807ec19015341bb06e8549151c54606dd1030578161058017b05f817d1100466118446004ed0bc006c01c1108156075415b0568171092c24a092013106bc1ad07d01f3068c00405e017705d8124048c122 else 0x1b689761b5ca481b60aba1b64975291460523a860127b060323a060423a519a456453d14f055214bc84114b09ea14b483f14b88404560452115845511ad12910d843a10e444744690c20dfc380268836a0d8c3640d9d15608c422e096910707941e907a01c2215477f059c1661e7d0bf) else (if page < 3 then 0x2fccbf123bc8ee23ccb9523c4cff211884b212120747610cb472d16044486f81b846dd2f806de2f946e845a8b8318211d4431c3750dbc371472115d097825f0980bdc2f641eb44e111b43790c346f91b646c119b4631178456914844b110c1bb46fd1bf89971bfc9981c009992968ace else 0x1168f0c3c10f033ad123948e123647411c646f51a745991182b80adf48d522347e51cf47151964595152445cacb2b24ac82b00ac23198ac12b0cd0448d11ce46ed17e45911162958a542948a4e3130a4f27bd1cd470d1a4465117d458d15044c5115264098e263497c2fbcbf225ec983)) else (if page < 6 then (if page < 5 then 0x2c58b0a2c48acc3d0cfaf3d00fd23d04fad3f9cf423eb8fd12adcab43ccca573c84f943c78fd03c7cf923f54f203e4cfcf3c4cf0f27809e1267896f25a496523688dc3e80fa23e74f9c20c48343e08f873df8f7d3b08f1c3cfcf1a3d2cf3d1b185f317d05423cc8f303cb051e1484f07 else 0x1ba460e156853711c837e09901074005002400d00436a0da73674d9c366cff44220d863fb0fee3fc10833fbd0823f890794290d4034fcfc0341cfb5429ccf43e68f98330ccc032f90763d28f493d2107e3178f273c9506d304904b3aa0bfd2fecbfc302501530150343d5cb0c2c50b09) else (if page < 7 then 0x169c59f1660592161c57b15c85661458510142051b14084fa13ac4d213284c312f44b01294499123447d10ac43010683f60f403b50e8c3922f6100b2c7cfff2bd0db03680d8d3598d463458d0d3414cfb33c8cc531e0c693170c4f3060ad62b10a6527c09a626148f4218884c1eb8702 else 0x28d8a2028649f4275c9d2272c9c326e49ad269c956254095e24f090023d88cc23188bf234c8ba22cc8a1220887821c486a208881c2054829201c7de1f507ce1f1c7b61dc87671dd87611d007361c686b31ab46a61ae86a01a6066a1978653192863818ac61c17a45e317705ee17585cf))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x4c8cacd4a3931e29612834c649a149f527c265930f4c3930a4c252674c193051e1925f4c0d2634c086fc4c012ff4bf52fc493524f4be843f4be52434be01f1490016d3638d7535bcd583650d7b34acd263480d333468caf32a0cb73264c912f0caaa2a90a9d2abca962a38a3128aca25 else 0x4ab4b864a94b4b4e3538c4a4938b4e28ab84a253894e20a424a193874e189e849e53854e1097049d93834e088e249bd3814e0083949952641c1125c4df137b1b452594de537817ed2534dd452749283844dc4db24db936d4dad2e0344d3634d7935931fcc154cb529c4ca0ae54a5d296) else (if page < 11 then 0x3544d4a2cf0ce91c0c55911c4b380e0c207081818b2c940211cb07061c143e20e5838606f012504e812b36bd3ac4ead2e835212e34e9d2e24e992d84e912d74e8d3a233f52d34b493a14e80ce84b452d033192cd4e7939d33112c04e70c5f4ae939a4e64c444ae4c1a4ac13964e54bd5 else 0x3f2c2622c68f652c64f5d09849681e548dd05641d60878adb10c8cf123acabc3630bec27b52f64bd52e94bdc005418123d4e4138e3f390b542ccfa642a0f8d3e2d09c3da50ab428109d3cf0f3a41fcf183c5906e3b7108441cd06f3818e0237e8df93784dcb3714dc33780dca3710dc2)) else (if page < 14 then (if page < 13 then 0x4a212a749e09914e5d0b737a40163840e0d1aecdf1083c3390840da1351cc3f383cdfd2fac36b3790c6b0880dc80828dd61538c900db43512108cb53760dfe0cdc0201e5c9873838ed50054a473d9c3522b48bd629181e12fd01ac2358023235082817c0f683d98bf6413d0003fdcfa9 else 0x382c36c34c8dea27708e73830b0342d8af62f2cba637b020e20c0dd32300f5f0cecdf810ecf5923387f8006001a05884aa37cc16e374400d37f0b0634c4cb63654d930d28dd9152cde637b8def37547ad30ec3650d3c1390d20deb31005ef41692ce4b052ae4aed25e4a512714a2d27b) else (if page < 15 then 0x3bfcce13af0dc637c0adc0d74ddf3794ce41058de225fce05147420937307b01c1c51c08482292fd40120ddc20c082caf1093436e0d7037a0884e0137781980df0984078cb7a08c0efd3a981e237fc1d920b4e0417f4df738000132b5035b1b88e091b948d52f4024f0d3078a381cde3 else (if page < 16 then 0x31086ab32987da14389d018c06d20d586eb2bc08040d7cdd4380cdcf20b0bed35e8ce52014dd71f90877374080d0d8882a0d84df61ed47b423c036926507bd37b4cb8003c84a08e463e2bbcaee3ca8b3908d02382ffcada092421c16d867908902280858af225e000e088c2373738a43 else 0x4eb400137706b91ae0e0a37748cd2fe0df50ce037621ac8080d801133768df22b54dd22b606d52110ddb)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := 0x61005401b058c1930004041037c01f00ac029002c10706ec00700b401700fc07903ac1df02e4035000c04b00f415d01640db006401100dc02505a40ed016c051003408700c402100e40e7001400f007405f013c009015401300cc02f008c1870714027
  (v >>> (14*(i%64))) &&& 16383
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xe403900e402600e403900e403900e403900e403900e403900e40380028039005401d00e400700e40140024039008003900e403900e4032009c01f00e400f00640220014011001002900bc02e0000018000c01000c000b00d801b00a0037001801a003001300b400800a800d0084033 else 0xe403900e403900e403900e403900e40160094039003803900e403900c4039007003900e403900e403900e403900e403900e403900e403900e403900e402300e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039004803900e4039) else (if page < 3 then 0xe403900e403900e403900e403900e403900e401700e403900d403900e401e00e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900b003900e4039 else 0xe403900e403900e403900e403900e403900e403900e403900e4039009003900e403900e403900e403900e403900e403900e400100e403900e403900ac03900e403900e403900e403900e403900e403900e403900e403900e403900e403900d003900e403900e4039000803900e4039)) else (if page < 6 then (if page < 5 then 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039 else 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039) else (if page < 7 then 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039 else 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039 else 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039) else (if page < 11 then 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039 else 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039)) else (if page < 14 then (if page < 13 then 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039 else 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039) else (if page < 15 then 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039 else (if page < 16 then 0xe403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039 else 0x3900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4039)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x2480a403200d00500250110013501680a404b84082021008c101080640230404201d008c1010807c0231f08ec7c2331f088c7813c03e010007c03401600747813c05e01f008003e01a00747813c05e01f008003e0160077e01f00d805e3a1118e027007802000e806802800c8e02700b803c01000740340148e02700b803c010007403400cf403a015006fa01d00d80363409a02d00e803c01b009002ad80ec03e01bb601f00d802fb00f806c0176c07601d00ddb00f8074037d807c03a01bf807403600b8c84463009801c008003201600a00223009802c00e004001900b00223009802c00e004001900a0023900c805401364032017004f201900b8027900c805c02b5c06e01f00bd700f806402fb807c032017f806402e0078a840e2809402a00d003001500900122809402a00d00380150090013500e806402b1004800c004001100700300111004801400600200088038019100480140060020008803801110048014006002000880300118804401a0099e02f008803e7807c02200fbc03e011007cf008803c00f3c02200f005fc02200f005cd00e804401b6807402200de804401a00b84022009002800c002400c00492029008802648064022009a4032011004c9008802400f48044012007c8044012007,0xea20e3e0e110de30db50d870d590d430d2d0d170cb30c4f0beb0bbe0ba80b440ae00a7c0a4f0a2209be099009620935090708d908ac0880086a080607a2073e071106e306b60689065b062d060005d405be055a04f604c904650401039d0339030c02de02b002830255022701fb01cd01a00174011000e200b400870059002c0000) else (0x3f810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01ffe04101f80ee080fc07601f8203f01d80be080fc076037fa04101e8077e810407a02d8203d0168077e810407a0358203d01a8076080f406a02d8203d01d8076080f407602d9d84be7611f9d02e80f403e01e00ec06401a9d02e80f403e01e00ec05401af603b015806fc8104072019f204101c80a6080e4052019f204101c80d6080e406a0198203901a80a6080e406e0198203901b80a66e11f9b02d807c03801b80c804c0169b02d80ec03e01c00dc0640169b02d80ec03e01c00dc04c016e406e03300bcd42333405a00f007003501900900293405a01d007803801a80c80293405a01d007803801a8090029c80d404a015998456661039902c80e403601a00cc0440129902c80e403a01a00cc044012ec06e035019f102080c402304062029008c101880b40230406202f008cbc23f2e05701b807c03001780a801d2e05701b807c030017809801dbc05e02b007cb42232c05600f006002d01500900192c05601b007803001680a80192c05601b00780300168090019d80b405600bec05e02d015ca015006801c00c00520260124a015006801c00c00520260044a015006801c00c00520240046e02f014809e4a103,0xe6e0e400e120de40db60d880d5a0d2c0cfe0cd00ca20c740c460c180bea0bbc0b8e0b600b4a0b340ad00a6c0a3e0a1009e209b409860958092a08fc08ce08b8085407f0078c075f074906e50681061d05f005da05c4056004fc04cf04a10473044504170401039d0339030b02f50291022d01c9019c016f010b00a7004300160000)) else (if page < 3 then (0x3f81c40de04fe206f035813fe81b409a02de206d02680b7e81c40da02dfa0710368137881b40d602dfa07103681af881a4092029f207103480a7881a40ce029b1854ec6145b1840ec2141b0847ec2111b0038010006102f01700a0020fe05f027807ef815c09e01ffe05f02b813ef816c09e01ffe05f02d813ff81840be01fae8496b80dc03e01800ba05a02a0133e817409a01da98516a6103e205102780468813c092011a204f02680469e141a7847f3c09e047007e7813c09600fcf028813c01f9e06f028813f3c0be051027d3019806c02e014009a04a0065142374508ad1421345081d042774109bd0426b41097d0425b41094d0423f4108ed0423341088d0010004101f00f0070030010608104062021c102080e40438204101c80c70408203d010e0810407a031c102080fc0438204101f80c70408203f01ce0810407e03d,0xa0e09e009b209840956092808fa08cc089e08700842081407fe07e807d207bc07a60790072c06fe06d006a20674064606180602059e0570055a0544051604e804ba04a4048e045f0430040103d203a3033f0329031302fd02e702d102bb02a5028f02790263024d02370221020b01a701780149011a00eb00bc008d005e002f0000) else (0x35816c09804b824810c016d705b827c12fae09f04c825edc13e09904be782bc13e08fbf85f6fe179bf85c6fe141bf84eefe137bf84befe11fbf8446fc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa171be8586fa14dbe8506fa13bbe84b6fa11fbe8476fa111be03f010007d03d01d00d803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfe07b02d80eff81ec0d603bfe07b035816fe81ec0d603bfe07d03d80eff81f40f606bbc85c6f2141bc84def2129bc847ef2111bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e010007903a01a00b0038fe07703380dff81dc0ce057fe07903b80dfe81e40ea035b88506e213bb884bee212db884a6e211fb88476e2119b88446e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3f81bc09e02ffe06f033813ff81bc0d604fe206f02780bff81c40de02f,0xae60a900a610a320a0309d409be09a80992097c09660950093a0924090e08aa08460830081a080407ee07d807c207ac07960780071c06b80654062605f805ca059c056e0540052a051404fe04e804d204bc045803f4039003620334030602d802c202ac02960280026a0254023e0228021201ae014a00e600b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0x10106082f4083820bd05081070417a0b9020fe02f41740b40560270079fa0c105e8277f41820bd056e082f415a09dfd06082f416b820bd05a82770417a0b5056fe830417a0bbc105e82ec13b820bd05d82b70417a0bb05afd02f81780bb05902a8075f40be05e02ec16409a01d5d82cc15609bf805c82d81680a804c00e3e41820b904cfc83041720a9c105c82a4133f20c105c82d7041720b504ce082e416a0a9f906082e416f820b905b8267041720b7054e082e416e0b5f705c82dc12f720b7053825fd01700b50590290128034f405e02d41640a404a00d3c816c0b40598288124032ee05f02c015e0aa05300bbb817c0b005782a811c02eee05f02c015e0a604700baf01600ad055029011802cec05e02c015a0a404600b3b417a0ad055f582ec15e0abeb05782b4157760af05682aee01600a90530290110028e805c02c01520a404400a3a41ce0a9053f382dc15e0a7e705782a414f6e0af054829f841820a1048f08304142099e1060828413b820a104e8267841820a104fe0828413e09dde05f028013e09a047007b7017809d04d025011801cdc05e028013a09404600736817409c04d824811401adb05d827c137b60bb04e826eec13e09d04ddc028013209604a0220031b00b8050026412808800c6c82e4132097,0xecd0e9d0e6e0e3f0de90dba0d8b0d5c0d2d0cfe0ccf0ca00c710c420c130bbd0b670b380ae20ab30a840a550a2609f709c80999096a093b090c08dd08ae0858080207ac0756070006aa065405fe05cf05a00571054204ec049604670438040903da03ab037c034d031e02ef02c0026a021401be01680139010a00db0085002f0000) else (0x13e01f9d00ecd806e640332e01791008c7803e1400b0107883841830107c83841830107e83841830107f83841830007f83e81dc0de05f01fa000ff07b03b81bc0be03f4001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f3f41da0dd05efe83d41da0ddfc07d83c81d40da05d01ebec1d60db05dff83ec1b60bbff07d83ac177fe0fb075836ff41f60eb05dfe83ec1d60dbf90748364173f20f50748367e41ee0f5074c001e20ee07603401600708003c41dc0e806802c00e1e20ef06782bff01da0ea072033015806cf107683ac15bfa0f107683afe01d20e60720320150068f907883a4153e20e907382a6000e106f03701b00d00304001c20de06e03601400608003841bc0dc06802800c10107083741b3fa0e106e8277f41ba0db04ef083741b609dfd07083741b7f40de06e036c19409a02d7c83841b2099e106c835c133f20e106c835fc01c00d10660320120050f1070834419fdc0de068033c1940c604777833c11e04fcf063823c09f9e0cb047813fbc1a20cf027f7834419e0c7d1067832c09fd60db067832e000c105f02f01700b00504041820a1020c041820b9020e082e4142041,0xd990d840d6f0d5a0d450d300d1b0d060cf10cc10c910c610c310bda0b830b2c0ad50a7e0a4f0a2009ca099b096c093d090e08df08b008810852082307cc0775074606f006c10692063c060d05de0587053004d904a9047a044b041c03ed039703680339030a02b40285022f020001d101a201730144011500e6008f005f002f0000)) else (if page < 7 then (0xba04e021407401cb604e021406c01cb404e021406801cae04e021405c01cac04e021405801ca804e021405001c9c042808c0393c09c0428078039fc09804281f8031f809804281f0031f009804281e0031e609804280626010a07300c78026010a07000c70026010a06000c5d026010a03a00c5b026010a03600c5a026010a03400c57026010a02e00c56026010a02c00c54026010a02800c4c02140460189e04c021403c0189c04c0214038018fe04281f8027e6085009f802140e0013ba04280e802758085016004e7810a01e009ce0214038013980428060027cf02771c18dc7023704181c10207f81fff40fbf607bf503af881c7bc0dfda06deb035f481a79c0cfc2061dd02eed816f640b3ae057d1028de80f6ec07772039b501ad980cebc05f5a02dab015d480a69c04f42021,0x97c0940090408c8088c0850081407e507a9076d073106f506c60697065b061f05e305a7056b052f04f304b70488044c041003e103bf039003610332030302d402a5028f02790263024d02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x1e60b604280dad810a07301b7802d810a07001b5d02d810a03a01b7f02d010a07e01a7e02d010a07c01a7c02d010a07801a7802d010a07001a7002d010a06001a5d02d010a03a01a5b02d010a03601a7f02b810a07e0177e02b810a07c0177982b810a02ef005702140e002eb6057021406c02eb4057021406802efe05602140fc02cfc05602140f802cf805602140f002cf305602140595808503980b3c015808503800b38015808503000b2e815808501d00b2d815808501b00b2d015808501a00b2b815808501700b3f815008503f00a3f015008503e00a3e015008503c00a3cc1500850147802a010a0700145d02a010a03a0145b02a010a0360145a02a010a0340145702a010a02e0145602a010a02c0147f02140fc023f804281e0047e6085011f802140e0023ba04280e80476c08501b008eb010a02c011ff027810a07e00f7e027810a07c00f7c027810a07800f79827810a01e9e04281cc03de009e04281c003d7409e04280e803d6c09e04280d803d6809e04280d003d5c09e04280b803d5809e04280b003d5009e04280a003d3c085011807bf813808503f0073f013808503e0073e013808503c0073cc13808500e4e02140e601cf004e02140e001c,0xe090dda0dab0d6f0d330cf70cbb0c7f0c430c070bcb0b8f0b530b170ae80aac0a700a3409f809bc09800951092208e608aa086e083207f607ba077e0742070606d7069b065f062305e705ab056f0540051104ef04c004910462043303f703bb037f0350032102e502a9026d023101f501b9017d014e011200d6009a006b003c0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x1da0e863c05e00f3a01c588e79e1c5c700b801c714375119f143778c8164032dd86c2231dd06be2318c0160030d8069baf0d2f4c19ce94337ce0646225ce064b9b0c8e24052009324187888724188e44221c8861f100280041880bf70e17ddf82e9be85cf740b4c42b730856e6169c2809400a5a42bfaf841b5f0aae0c0460032aa104c100880047f03f010a07e03e7f03e010a07e03c7e03e010a07c03c7f02140fc073fc07982140f9f00f304281e3f81e008503f01c3f01e008503e01c3e01e008503c01c3cc1e00850387802140e6070fe07002140fc060fc07002140f8060f307002140c1c00850398183c01c00850380183e019c08503c013bf817408503f00ebf017408503e00ebe017408503c00ebcc17408501d5d02140e603af005d02140e003afe05b02140fc036fc05b02140f8036f805b02140f0036,0x9dd09c609a2097e09670943091f090808e408c0089c08780861084a0833081c07f807e107ca07a60782076b0754073d0719070206eb06d406bd06990682066b064706300619060205de05c705a30567052b04ef04c004910462042603ea03ae037f0350031402d802a9027a023e020201c6018a014e011f00f000b40078003c0000) else (0x1a70d0e24d93019804cd10673124c900c802465e325e5c324e4a31a88ef2518df2418d63a05d00eb1b188446f8d8c478d0c431b02d806d888c1a235c4460fc4060d8d0168034c1c5f9117e0e2fde0c2fcc5c0ae0175fa2f288b6fd179efc17962c05600b2f31744453798ba7790ba31402a0051748b7a223ba05bb111c440a20115bc2d3887ede16a6dd169e1e04f007ad4164c43b6a0b2b698b270e0270039650afe219b2457f860130018afc569109c240920095682aad001000404fe275cea26bcd6261cc225689be6e07701ba5612664c12164211c65e06f017a500680143de1e5f943b511ff943b78f817c03eed874223ded073e23d,0x7bd07980774074f072b071306fb06d606be06a60682065d0645062d060905e405cc05b40590056b0553053b051704f204da04c2049e0479046104490425040003db03b70392037a0362033e0319030102e902c502a002880264023f021b020301df01c701af01970172014e0136011e010600e200be00a70083006c004800240000)) else (if page < 11 then (0x7b039f7039f7033811f781a40cf6203901a80cc0640117b02d806fb815c02fdc0ae047a901c80b405602a004b6813401b7409a00dd2049004d9024811e8806402a0130090004cc0473808e5011e6013d804ee013ac03600bb802400f3003d801e7e07f01fbc91dffbf1dafb51d544e73903c80e5d58e82271eac743ea873f138f543a0f4239689afa11cbfa01cac4d7d00e5bcf8e573503a80d5cb8e32267e58717133f2c38cf2a38bccc0e603371838189978b1c044cb3203900c9c08dda261e046efe006ed9801c0060ddc6d912deee36dcb40da02d6da362895f6d1b1f6c1b165606b015b631ac44ab2a03500a9ac0d3624fd6069dd5c69b93819c04e,0x7ef07db07c707a60785073b071a06f906d8068e066d064c062b060a05c005ad059a05870574056205500530051104ff04ee04ca04b2049a04750451042c041403ef03d703b2039a0375035d0345032102fc02d702bf02a70283025e0239021501f001d801c0019c0177015f013b011600fe00e600c2009d00790054003c00240000) else (0x2000f107703a01a00b0de04f007cc21ef897c4a20cf037013c094046f2077839019e0af0514c21ef834419e06e02f013c0940468003841bc0d80680282f813c01fdc0e706082f815e0a904700ba6c07601f00e006e0320134580eb05e02c014808c01644012004f018008002200c0044400a0030010004401c00c8002f010407c03c01c00c004001f00d003afc0fe04001fc0f407602780fa5a12b004e560e3833c0cf7007802000fa071037014008202dbe03f010007f03e81d00b804101df2d07903a80fe07d03dcb425603f817c09f7807c02000fa07903b0160082035f2627fefe27deae2739fe28181008802400a0030013f01f00f507903901a9ce0e367432fe7232ef982cfec1e7ea0f3ed07582afec1da0ebf7073829fa41ce0a7f7074839fc81d40e6072028bcc1d7e60e7eb073fd836c137ba0db04dfd83741b7ee0d704bec835c12fee0d906bf903681ac0d404979836fcc1afb60d7e5042ea82173410b92085a5042ca82163410b12085a3042c982162c10b0e085,0xbd20b880b670af40aab0a3809ee09cd096a091308bb085708000776071206ee06bd064c05db058f055104e004c804b004980480043603ed03d703bf03a70392037d036803460324030202e002be0282026d02580243022101ff01dd01bb01990177013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000))) else (if page < 14 then (if page < 13 then (0x31008d7430926fc08b74e05c01e00cc06402000fa07903881b80a0030dd86afd8e0f39c01e40f1075838419e0ad042f4238c955045c12e05701b808203e01800b401c004d88085d8c673042dd004f021403de80bc05c02d410bf80f005d02b810a06e028010406002f01680a803a0110076782c01400850084400a004101800b403a0110074001fe0fa06f02f810a07ee060fe04281f80e5bb8d8a05a02b69a042f9039c19c085de05f027f802b010a04101880479816c0a80538216000fc07d83dc1e40de06e834014008502e5c41fc0b8050027812008504001f80a004101f00f006001f00d003abc15a0aa04802163c09e03f813c08201f00d004401d7409e04e026c10bfc0ba04e02140fc01f00dc001e00de06e03401400850380182e00f004001fc0e206c0278104023f80f2078036817409e04e02140d806a02780f003c011f304281040720298003cc1bc0dc068028010a060fc06e8368138085f306702164010a010aa812e037013c07c03b01800bc05a004e604001fc0dc06803381780ae03e0134f826a0b804001fe0fb06f036c19e0be03881b80a0041018675042c001f60f707903c41c20de06a033c140092aa826a13308b825c0ee05f02c00dc04101f00c005e02d00700126a13309684ac17e07f02000fe04f01f00dfc81e20ef072033c14510028013c09a030016808003e011e085f81fc07f03b01b80bc03d9381ce04ebf03f810007f037015c09e03e01bc7013805c02080ec04001f00e80326a13301c40de04fbc05002080f806002d00f806802200e005c580fd07583041600850166d833810a004c105e02ec15e0ad04280b22807402c014c0850146d82f014009d0428073fc1e40ef072033c1450007f83b81c80de06b82f81760a29a84cc07f037813f8e0d7067c041fe0dd06d03501980c18003fc1d60de06d833c17de00ed07503901980ac,0x155a1542152a151214781460144813e3133c132412ff12cd129111d31197113310dc109d106b1053102410030fba0f7e0ef30e1a0dde0d6d0d310cdb0c6a0bf90b480b0c0aa80a6c0a4a0a2809a8092b086b085307c806fa066e062505b40550052c04bb044a040c0383032b02fc02a6025b021201c90158011a00f700a000490000) else (0xe383cc10bfc08503f81e80e206c02f013c07c011e820f207802140e1fa0f10568217cc10a034f3067821406202de002170410a081020eee36283ce000fd07903981c20d6067830410a0700238107f810a07e02779038010a0600274001fa0f907903c41c20cf05802165811004281f00e004f02080f006a03001680a403a0110074500f9078830410a028f906c0304140099042fe83e01e20c104281e00590007883841b80d70507883841820850084001fa0f807903c41d60d0067830410b3403980f007003500a4001e20e106c035c19e0a0fe07e83c418208503f00b3e41e20e006082140c0028aa804f008803c009550220050027810406002d00e80440091802b80e006a02000e80640113607883b81c00cf06082e013e08503f81800ae03e01c00d4052018fd07c830416a085850320130058025011004802200a004fc03641ac098042d5408802400a0030010007403201100700135819c0858003f41e40f1070835819e0c10428106000fc07c83c41dc0e7068030410a0708003f01f20e106f035c1a00c104281838e0fc04281f3f019c08503e4ec19e09e027810407c030016808003e01d00d0046f01740a004f027410be00ba04f02140e001d00dde02c015a0aa042de02e016a0b2042f902e816c0b3042de028013a09a042f802d815c0a804281c004f0a055b801fc0fa071027810405a0119a84cc17e088033c10007f03d013c08203e01800b403a01188014008203001680740220078e017008202d00e8050023fa0f207883ac1a00cf05802176381680ad74013808500e6c7132871c1e40cfdde261db625bd1224dd8e257b7421fc9023bbc8229c68237c1822f,0x130c12e9126c122d11fe11dc11a0118a115b1136109e106f10330fc20f030eb80e6f0e190dcf0d930d150ccb0c740c1e0bc80b890b090aa509cc0990091308d7084a082807aa072c06ae067e064f05aa0561050b04cf04930457041b03c503b0034c028c022801d1016e0149011700d800c000a80090007800600048003000180000)) else (if page < 15 then (0xf605f02e016e0a604b4281974419e08ff1070835c1a00cf04f823810b780bb05b82d410b7e04001fc0f407602b80fae802f01760850108046ec16e0b50508217b819e0af05682a810b9cc10a06a0337582140cc013f905802a414c0859cc25c0f907803ac19e0ae04281c009e02fdf042ec035814009e04c821403110028010405202000c804401db00a004c825810b7441e40b8058024010a02e01600a2e016008501b00b8050023ba00980428062aa053c13c08503f81780a004f018007c02200ee325d02aa05381fc0ea07303681ac09e04281fc0bc050027808001dc641d40e603f81bc09f55029c06e02f015c0a004f00f806c02e00e00269c042814409e011bf04b82200fe07902f016009c04281fc0bc056028013c07c01f00d804401d2e08802f016008503f81580a004f01f007c03a01b008803bf81e40ee058027811c08501fcf021409e011007e9c04281840a2047008f0027810a021008ce017007802140fe07d035813c02374023c09e042817807c02000d003a000ff079039c1bc0d7067821738140085ce0428138015c00ce04281440230007b037810a07103780be5806c01800b404600cce042812fc015c08003881b80d805001f00c005e02a0076f02f814009f04d025b7817c0a004f825811df808503e81b00b803e01c00d406002d010007401926833810b2c08803b81600af04281b00a003c016806402200c8a01d00b80580214051f80e006e836810b7408501f00f007603801900c005401f00edf821739833810bb1caa811e04f017807c02000f807401c004ba05a027010a03d9e04e0214042011fe042817c09e01fe383a810bb1c0be04f00fc580bc05d02c015c085016673042813ab810a04f008803f8e0f206782d015808501f00e005a02a014808003a011e383c819e0b404280b4052025e383c81ce085c705b02a014e085,0x153414eb14d614b41451141513be1372133612ed12bb128c125011c411af115910f510b910460ff00fbe0f240e490dfd0d630d240c310b720b0f0ad30a870a4b09d90966090208e008b10875081e07d407b2071b06d2068905e505c1051c04d10495040b03f603d10344030802cc0290026d023b01e301be018200d0006c003c0000) else (if page < 16 then (0x9cc1f80ba04281fc0f6056fc05d027810a07f03d807bf01c00ba04281fc0f6060b803f01e40d605d02e01680a004281fc0f60390147e02e813008503f81ec031f80ba05a02140fe07b01a5c02d014008501c80a403d4008f02e01680a004281fc0bc04f01e00c005202000fe782e81680ac04281fc0be04f01e00c0052020008fe02e816808503f81f009e03c01800a4041740b604281fc07fe40d6054828012e08503800a3f81e40f007302b810a070034016809e026008ec02f4132085f807003641ac085d605c82a412e0858083841520850147f038010a05f027f5507c03c810a078d8e265035019bc81d40a004b82140e0028ea067832c136085ee06782a014c08503f80fc051e20ed05b02140f80360164001fe0f2075833c12e085b8028012e08503880a2e00fe04281f80e202d0140047e01e00b805482140517007f03b017008503f01c4058028008fe03c01da0bc042dc01e40bc05c028010a07f03880b005170079028010a07f03881a0058028b804001e40db05002140e206e034013805b7004001fc0e206802780c00239cc2e008503f81c40d0030f2057828012e08503f81c40da06901680a2c410b740ad20e00428182aa04400a0030014808003a01100700133982140e206d03480a66a13309684ac17104001fc0a004f01f003b6815c09704280d805c01eba05702140fe03ffe05d027810a07e01ff5836c17c0bc05d82a8135cb01cc08502d011e6a13305f825c08003f81b80bc03e01800bc01d3509984b425608882000fe05002780f801d1c07be25106f033c1940c6027df810007f039813c07da00cf042813803e011007df823c0f204f02140fe06a02f016804001f00e806401de00ae04e02140de04f00e7802b813c085037813c03d1e04f017807c03b010007c03a00e8f02e815009e04e02140bc028010003ae00fc07802e815c09c04281c40dc05001800b402200eba057027810a03fba04f021407e02faa811002800c005a02000c804401c0048502f00f0076038018008003e01d0074d426612d095825e08003f81b80bc05002780f801d5e0a004f825810b7807c02000fe0790340160070037,0x1874181c17c6177016cb1675161f15c91517147313e913ad134a12b312841248120c11cf11931154112210cc1090102d0fd70f800f360ed20e890e0b0dcf0d510ce00c550bf10b980b0e0af90aba0a3a09ee0962090c08d00887083107f2075906cd0667061d05c7051504bf046903f8037a02c8028c025001d0015300ad00710000) else (0x50027410a0300104e821409e020fb06d828013a085f207082f413e09d042807a000e106b828013e09a042807a000ff07e83ec1e4085fb06d82f013a0858083f01c20bc04281f8059e60e106782140fc04f8003fc1e40d706782ec10b3a0850087002140a204f008e0c05e02ec10a02e0164041c208503800a38419e085038014409e02c01400476810a07202d015802400a0037e03801b40bc05d027813a085fc07902f01740b905a8217b01780ba05a021407bb00b8050026410b7e07903c010a07f03d017809e03e9b03e016c0ac04c02140fe03801900b003ff00b404280e4053c20db050027c13a085,0x757071b06ec06b0065a05f605ac0570051904d004790457041b03cf0392032202bf025c020601bd01810110008500490000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1048 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5037 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank) i else 0x12000002000000000000000000001000100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5038 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5038 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5038 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5038 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5038 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5038 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5038 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5038 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5038 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5038 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5038 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5038 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5038 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5038 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5038 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5038 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 24, refAt (1024+i.val)<5038 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1048) : refAt i<5038 ∧ rawSeed i=rootMask (refAt i) := by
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

theorem seedOk (f : Nat → Bool) (h : ∀ j<5038, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1048) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5038, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1048
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d8254800f606aa003d81a0800f606ce003d83fb800f606c2003d8263800f6097e003d8252800f60a8e003d8267800f60986003d82e8800f609ae003d826d800f60976003d82a1800f609be003d8259800f60a76003d8273800f6095a003d8277800f6094e003d827a800f60946003d82e2800f60d9e003d8336800f60a22003d8345800f60a2e003d8347800f60bb2003d828f800f60a4e003d8296800f60a62003d829e800f60c12003d80f1800f603d2003d80f6800f601ae003d8183800f6007a0055835680d62007b0301001ec1cec007b06f3001ec0ce4007b0337001ec0444007b0107001ec1edc007b071d001ec0bc4007b0587001ec165c007b0671001ec18d4007b05f9001ec07dc0475001b814f8006e03f6075e800ac206c002b07b7000ac1bcc002b0339000ac0cdc002b058f000ac162c002b082d000ac0cfc002b070b000ac1724002b05c5000ac1c44002b04f5000ac13bc002b04e7000ac137c002b04d7000ac19ec002b0015000dc0284003705ed000dc09cc09990015841680056067e001582e4800560e220015837f800560eca001583798005606720015819b800560e3a001584178005604fa0015814280056042a0015810d80056002a001b83758006e0cc2001b84118006e104a001b81698203a002b082d000ac0cfc002b05c9000ac1bfc002b06f3000ac0ce4002b082f000ac086c002b06e9000ac1c2c002b05c5000ac13d4002b04ef000ac139c002b04df000ac135c002b04cf000ac131c002b0215000ac19ac002b067b000ac1c44002b07b7000ac162c002b058f000ac0cdc002b027d000ac17b4002b081b000ac1654002b06a3000ac1424002b065b000ac1614002b00ff000ac0544002b001b000ac167c002b0319000ac181c002b0737000ac1404002b0739000ac141c002b0015001ec1864007b050b001ec01540d2d001b806f8006e105a001b819f8006e0b92001b837f8006e0de6001b819c8006e105e001b810d8006e0dd2001b83858006e0b8a001b827a8006e09de001b82738006e09be001b826b8006e099e001b82638006e042a001b83358006e02a2001b819b8006e01fe001b810c8006e0eb2001b833d8006e0e22001b83db8006e0b16001b82c78006e04fa001b82f68006e0d02001b819d8006e1036001b817a8006e05fa001b82cb8006e0efa001b82918006e0de2001b82ca8006e0d46001b82848006e0e3a001b81788006e0b1a001b830a8006e0412001b83d38006e0d26001b81088006e0462001b82858006e063e001b81548006e09aa001b82828006e0d6e001b800d800f60e8a003d8075800f602ba003d80b0800f602c6003d80af800f600d2003d8089800f6007a0024806fc20b401bf033f006fc172401bf06ff006fc1bcc01bf0339006fc20bc01bf021b006fc1ba401bf070b006fc171401bf04f5006fc13bc01bf04e7006fc137c01bf04d7006fc133c01bf04c7006fc085401bf066b006fc054401bf0337006fc03fc01bf067b006fc1c4401bf07b7006fc162c01bf058f006fc09f401bf05ed006fc1a1c01bf081b006fc161401bf0595006fc13b401bf00df00eec167c03bb060700eec1cdc03bb073900eec005403bb0053030c4037e105a00df83858037e0b8a00df827a8037e09de00df82738037e09be00df826b8037e0cf600df819f8037e0b9200df83888037e0f6e00df82c58037e0b1e00df83798037e066e00df819c8037e105e00df813e8037e0bda00df83438037e09da00df806f807760dfe01dd810d807760dd201dd826780776098e01dd810a807760cd601dd80a88077601fe01dd810c807760eb201dd814280776050201dd833f807760e0601dd819d80776103601dd817a8077605fa01dd82cb807760efa01dd8291807760de201dd82ca807760d4601dd82848077605e201dd82c8807760b1a01dd82c980776063a01dd830a80776104601dd83d2807760d2601dd829b807760a1601dd829f807760a0a01dd83a28077603ba029b810880a6e05f6029b816380a6e0d6e029b816f80a6e0576029b814d817760f3605dd82f381776019605dd80698177609ba05dd836381f6a058f033f0163c1724058f033b0163c1bfc058f06e90163c1654058f06a30163c1424058f05970163c1df4058f05230163c1a4c058f050b0163c1414058f07450163c14fc058f070b0163c1714058f04f50163c13bc058f04e70163c137c058f04d70163c19ec058f07110163c1edc058f058b0163c163c058f05ed0163c1bcc058f03370163c1a1c058f04ed0163c037c058f01510163c03fc058f04cf0163c1a14058f06810163c19fc058f06830163c0bd4058f07650163c0ce4058f06f10163c1644058f05930163c06fc058f05dd0163c032c058f00c70163c034c058f00cf0163c1374058f04e50163c1f6c058f04c50163c1c8c058f06690163c1b8c058f07690163c0884058f02c7039ac0a6c0e6b06fb039ac13540e6b079b039ac05dc0e6b008b039ac1cd40e5d05dd8385817760b8a05dd827a817760d0e05dd82768177609de05dd82738177609be05dd834081776067e05dd82e481776067a05dd83db817760de605dd819c81776066e05dd8378817760e3a05dd8089817760bce05dd80938177605e605dd800d817760f3605dd806b8177609aa05dd814681776060e023a80eec206c03bb082d00eec0cfc03bb05c900eec0cec03bb06ff00eec1bcc03bb033900eec20bc03bb021b00eec1ba403bb059500eec1a8c03bb050900eec165c03bb077d00eec148c03bb02f100eec185403bb069300eec142c03bb050500eec1d1403bb070b00eec171403bb04f500eec13bc03bb04e700eec137c03bb04d700eec19ec03bb071100eec1edc03bb058b00eec163c03bb033700eec09f403bb05ed00eec037c03bb04cf00eec131c03bb021500eec19ac03bb015100eec03fc03bb021900eec1d6403bb028100eec19fc03bb06f100eec0c7c03bb02a900eec057403bb06b700eec058c03bb01dd02eec044c0bbb05dd0418c032c1063032f0418c19a409b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x55810780156055600558215801560d4e0055837980156066e0055840d8015600ea005581cf80156040e0055820580156037e005582d7801560b62005582cb801560efa00558291801560cde00558377801560a3e00558293801560ea60055818f801560e760055819c8015602220055808580156020e005583db801560de2005581788015603d2005580f88015603ea0055831a801560d42005580e58015609aa00558210801560652005581608015605320055817780b12007b0015001ec0c04007b058b001ec0bf4007b058d001ec083c007b02ab001ec183c007b06a7001ec1cec007b06f3001ec0cdc007b081b001ec01d4007b0079001ec0ce4007b0111001ec043c007b06f1001ec1614007b0595001ec167c007b003d002ac081c00ab0353002ac0e8c00ab029f002ac1b8400ab0809002ac0e8400ab0283002ac095c00ab0253002ac093400ab06d5002ac0e3c00ab0395002ac0e5c00ab039b002ac05b400ab01a3002ac069400ab07bd002ac06ec035d003d800a800f60602003d817e800f60c1e003d82ca800f60b0a003d82cf800f60d4e003d817d800f60b16003d82c6800f6041e003d8155800f6066a003d8379800f6066e003d840d800f600f2003d819c800f60216003d8083800f60f6e003d82cb800f60efa003d8291800f60c5e003d82e3800f609ee003d8278800f609d2003d8270800f609b2003d8268800f60992003d8378800f605e2003d82c3800f60d62003d800d800f60eb2) (ReplayFast.packedGroup 2 0x1560b0a0055801e80156069a00558252801560b0e005581d780156097e0055833a801560cda005582e28015609ea005582778015609ce0055826f8015609ae0055826780156098e0055826080156097200558258801560956005582538015609460055834080156002a00558180801560b160055817e801560b1a))))
def a0 : List (Nat × Nat) := [(10,0x27410a020), (13,0x1c20d7050027c132085), (30,0x3c81c20bc04e82140fe04f), (42,0xbf838417809d04281fc09e02d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75814c801d604b200758361817d200ab0015002ac203400ab0717002ac0c4400ab07b7002ac1cec00ab0665002ac1c5400ab0335002ac1bcc00ab0339002ac0cdc00ab06f1002ac00f400ab066b002ac0e6400ab07fd002ac131c00ab00f5002ac133c00ab0113002ac135c00ab01ef002ac137c00ab05e5002ac139c00ab04ef002ac13d400ab05c5002ac19b400ab0511002ac1a2c00ab0697002ac1a3c00ab05d9002ac069c00ab01e3002ac06140ed9003d800a800f6101a003d838b800f60622003d83db800f60e76003d8332800f60e8e003d838a800f60de6003d819c800f6066e003d8378800f602b6003d807f800f60bce003d8089800f60236003d808a800f60242003d80f7800f600d2003d801e801560ae60055801b801560072005583ba801560fee005581268015607f2005583c380df2007b06f3001ec0ce4007b0337001ec1bc4007b00ff001ec1e74007b0547001ec056c007b07b7001ec1cec007b0665001ec0cd4007b0015001ec1d34007b07ff001ec04d403c5001583b2800560de60015819c80056066e0015838e800560b1a001582c48005610360015800a800f60602003d803c800f600f6003d839d800f600aa003d801e801d600ea00a7820e8029e06c600a7820c8029e014e00eb813d803ae04fe00eb8134803ae04ee00eb8102803ae0cc200eb83e7803ae066200eb841580b62014f081b0053c1bcc014f03370053c0054014f007b0053c01d4014f04190053c0154014f003d0053c1074014f03010053c0bf4014f07650053c0ce4014f071d0053c1634014f058b0053c1654014f05930053c083c014f060f0053c1c84014f06050053c20940cc10075802a801d6007a0075800a801d606020075839d801d60de60075819b801d610360075803a8029e00f200a783b28029e067200a7838e8029e0b1a00a782c48029e103e00a78053803ae04f600eb813f803ae04d200eb813b803ae105200eb81d2803ae06a600eb8330803ae040a00eb8198803ae105600eb83e780b62014f00550053c00f4014f00150053c0c04014f073b0053c207c014f06f30053c0cdc014f081b0053c01d4014f02fd0053c0ce4014f05850053c1654014f060f0053c167c014f00a70075c1ac401d703a50075c0ba4103900a7802a8029e007a00a7800a8029e060200a7839d8029e103e00a782ca8029e0b0a00a7817e8029e0c1e00a782cf8029e0b1600a782c68029e041e00a781558029e063e00a783798029e066e00a7840d8029e00f200a783b28029e067200a7838e8029e0b0e00a782cb8029e003600a781b78029e0c1a00a781748029e05ca00a781738029e0b4a00a783288029e0ef6072a802ac005400ab0301002ac1cec00ab081b002ac1bcc00ab0337002ac01ec00ab0075002ac161400ab0595002ac0cfc00ab070b002ac172400ab05c5002ac1bfc00ab0607002ac13d400ab06e9002ac167c00ab04ef002ac200400ab04e7002ac19ac00ab04df002ac131c00ab04d70267400f6066a003d800a800f60602003d839d800f61036003d8379800f6066e003d803d800f600f2003d819c800f60222003d8087800f6020e003d82cb800f60efa003d8291800f60de2003d832d800f60a06003d833b800f60cde003d8287800f605e2003d82c6800f60b12003d82c3800f6007a005583a1801561032005583ee8015606c60055820c80156082e0055828d801560a8e00558348801560a42005582e8801560a2e0055828c801560a4e005582a1801560a2200558289801560a5a0055829d801560a7a00558336801560a6200558304801560b8a0055827a8015609de005582738015609be0055826b801560d0200558267801560cf600558263801560f6a00558251801560d9e005583d7801560f0a0055802a8029e04f600a781398029e04d200a781378029e04ee00a783f28029e040a00a781e88029e0ff600a781f78029e083600a780fd8029e0d4200a783388029e03c600a782868029e0fc600a7820a8029e0bf200a780f58029e0d9206d0802ac1bcc00ab0339002ac0cdc00ab0015002ac044400ab0107002ac0c0400ab081b002ac0bf400ab07b7002ac0bc400ab0585002ac165400ab060f002ac1dcc00ab059f002ac07ec00ab0783002ac19c40e19003d819a800f60de6003d819b800f61036003d800a800f600ea003d803c800f60672003d8087800f6020e003d8180800f60b2e003d83be800f60a46003d8378800f60cde003d82c6800f60b12003d801e8015604f6005581348015604ee0055802a8029e0b3600a782ce8029e0b5e00a782d88029e0dde00a7837b8029e073e00a782158029e06d200a782058029e01be00a7828f8029e0fca00a781028029e037e00a782938029e054200a7817b8029e03f200a783a98029e085200a781ff8029e03c600a78053803ae034a00eb80f5802fa00ab06f3002ac0ce400ab003d002ac09dc00ab026f002ac09a400ab0273002ac0cdc00ab027f002ac005400ab0301002ac1cec00ab081b002ac01ec00ab0075002ac01e400ab010b002ac1d9400ab06f1002ac161400ab0595002ac20a400ab0353002ac0e8c00ab0391002ac1ff400ab0395002ac1f9400ab029f002ac0a8400ab059f002ac0e8400ab02a7002ac068c00ab02af002ac0a6400ab039b002ac1a8400ab0177002ac077c0399003d819a800f60de6003d819b800f61036003d800a800f600ea003d819c800f60216003d8083800f60602003d817e800f60f6e003d82cb800f60efa003d8291800f60de2003d8337800f60b1e003d82c6800f60b16003d8107800f60d4e003d8307800f6063e003d8155800f6007a005582cd801560b5e005582d8801560cea0055837780156073e00558215801560cda0055828f80156040e005582e2801560a4e005582058015609ea005583a980156037e005582778015609ce0055826f8015609ae0055833d8015601be005580f18015603ea0055802a803ae039600eb8266803ae06520234806fc054c01bf0157006fc145401bf050d006fc1a3c0a25) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x73b0053c0cd4014f07b70053c1d94014f06f30053c0ce4014f03370053c1bc4014f01e30053c201c014f032b0053c0a64014f05ff0053c17d4014f02cb0361401ee0f6e007b839d801ee0cca007b8379801ee066e007b8051801ee002a007b838b801ee0672007b82bf801ee0fea007b82a3801ee0ffe007b803d8029e0fee00a7812b8029e078a00a780df80ef200f707b7003dc1cec00f70665003dc1bcc00f70337003dc028c00f700a5003dc0ce400f70105003dc0c4400f70015003dc1c5400f702f9003dc00dc00f70069003dc01c400f70073003dc01d400f701bf003dc0e2400f7002b003dc1b2c00f7004d003dc008400c50075839d801d60eca00758379801d6067200758203801d6077a) (ReplayFast.packedGroup 2 0x217015b0085c1edc0217073b0085c1994021707470085c0054021707150085c0d84021703510085c029c021701e703c9403ae02b600eb83db803ae0e7600eb8332803ae0e8e00eb800a803ae0e2a00eb8379803ae067200eb817c803ae00ea00eb8053803ae03ce00eb8034803ae0f2600eb83c8803ae006a00eb812580df2014f))))
def a1 : List (Nat × Nat) := [(10,0x13a085), (30,0x7e03c81780ba05c828013c08503f813c06001f), (42,0x7e03c81780ba05c828013c08503f816809e030), (58,0x4001c20d605d02e414009804281c0074028), (61,0x10007e03c81c20d605d02e41680a004f02140fe07b02f00c403e00e), (83,0x2fc10007903841ac0b9050026010a07f03d017809e03e), (111,0xd8a0da06b01fc0be04f), (117,0x10007903841ac0ba05c828013c08503f81e80e004f01f00a003e019), (133,0x8003c81c20d605d02e414009e04c02140fe07a02780f803e018)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1af811a80d6202c706f300b1c0ce402c7033700b1c0a0c02c7059700b1c165402c702ed00b1c172c02c7066900b1c0bbc02c707c500b1c202c02c707b700b1c1cec02c7066500b1c005402c706f100b1c057402c7016100b1c044c02c7011500b1c068402c701ef00b1c201c02c7013300b1c17cc02c7076100b1c17a402c7081500b1c1f7c02c707c300b1c004406e9016183798058606720161819b805860506016183f9805860196016183ef80ee202bb06f300aec0ce402bb033700aec0a0c02bb059700aec165402bb02ed00aec172c02bb066900aec0bbc02bb07c500aec202c02bb07b700aec1cec02bb066500aec1bc402bb057f00aec1fd402bb054700aec032c02bb07ff00aec044c02bb011700aec068402bb010f00aec205402bb07df00aec1f0c02bb06a101e2401d600f6007583db801d60e7600758332801d60de60075819c801d6066e0075838e801d60b0e007582cb801d6050e00758406801d602be00758053801d600ea015d807e805760fd6015d83d5805760bf2015d83c18057603ee015d8122808e2014f00150053c1bcc014f03370053c01e4014f007701a8401d602be0075800a801d60e2e00758188801d60b3200758379801d606720075819b801d60de200758089801d6022a007580f7801d60f3a007582a3801d600ea00a780ae8029a02bf02ff00afc1cec02bf032100afc1d9402bf071d00afc057c02c3077b00b0c1cac02c3021300b0c080402c305a901584057e0642015f83b28057e0e3a015f82fa8057e055e015f81008057e0b52072c8053c1bcc014f03390053c0cdc014f06f10053c1e74014f031d0053c1664014f07b70053c1cec014f06650053c0bd4014f00150053c1df4014f06a30053c0bc4014f00a700afc0d5402bf034100afc0d4402bf013300afc17cc02bf015700afc15bc02bf002500afc17a402bf014700afc052402bf001300afc003c02bf056500afc00140b99015d8379805760672015d819b805760de2015d8188805760226015d80f78057603b2015d808a80576063a015d82cc805760f6e015d839d805760cca015d817a80576002a015d82ca805760d46015d8284805760b22015d82c98057605f2015d8053805760266015d82f98057602ae015d8012805760bd2015d834b805760012015d82858057609f2015d8282805760cfa015d827f8057609fa015d82b6805760026015d82b58057603960388803ac1bcc00eb0339003ac0cdc00eb06f1003ac005400eb0717003ac0c4400eb0113003ac07bc00eb07ff003ac01d402bb07f700aec095c02bb024d00aec054402bb07ed01e240546066a015183798054606720151819b805460de2015180df80546037a015182768054607f201518343805460c3e0151827a80546030e015183b68171200eb06f3003ac0ce400eb0337003ac1bc400eb0015003ac1c5c00eb0311003ac044c00eb01ef003ac045c00eb07b7003ac1cec00eb0665003ac1d9400eb071d003ac0be400eb010f003ac01d402a301bf00a8c0f1402a3025900a8c1f8402a306c300a8c1cac02a3077b02fa401d6066a00758379801d606720075819b801d60de2007581de801d600ea015181258054602fe0151830f80fe2021f07f50087c0054021f07170087c1fb4021f00070087c06fc021f06cb01bf401ee063a007b82cc801ee0f6e007b839d801ee0cca007b819a801ee0642007b800a801ee0eca007b8379801ee0672007b819b801ee0e3a007b82c3801ee0b2e007b8324801ee00f6010f81758043e054a010f835e8043e050e010f81588043e055e010f81888043e062e010f81478043e0ef6010f81458043e0e92010f81518043e0662010f81668043e0b66010f80758043e0e2e010f808780546014a0151805180546013e015181df805460be203e28087c1d1c021f00150087c1c54021f02f50087c0cd4021f077d0087c1bcc021f03390087c0cdc021f06f10087c1a8c021f02f10087c044c021f01150087c0684021f01ef0087c0094021f05e90087c1e74021f08070087c1c4c021f01570087c0dc4021f03450087c0e6c021f056f0087c004c021f07bd0087c0524021f056902b2403ae0de600eb819c803ae04aa00eb812981b0a00f70599003dc1edc00f7073b003dc199400f706f3003dc0cdc00f7007b0075c03ac021f00a50087c028c102900eb8379803ae067200eb819b803ae050600eb82cb803ae0b2a00eb8176803ae0b9600eb8334803ae05de00eb83e2803ae101600eb83db803ae0e7600eb8332803ae0e8e00eb800a803ae0e2a00eb8378803ae0b1e00eb82c5803ae01d6010f81b88043e0732010f81ca8043e0736010f81d08043e01ea010f80a28043e019a010f80898043e022a010f83318043e046a03908075c1bcc01d703390075c0bbc01d703370075c0a0c01d707b70075c1cec01d706650075c1d1c01d700150075c1c5401d706f10075c163401d705890075c056c01d700ff0075c042c01d708070075c1fd401d700eb0087c1fdc021f02050087c0bdc021f00690087c046c021f01970087c044c021f00c903fc4042e02b6010b83798042e0672010b819b8042e0506010b83db8042e0e76010b83328042e0e8e010b800a8042e0e2a010b80f38042e03de010b83f88042e0fbe07908075c1bcc01d703370075c03fc01d703390075c1bc401d7057f0075c1fd401d705470075c032c01d707ff0075c044c01d700370075c046c00d1007b818e801ee0b32007b83db801ee0e76007b8332801ee0eca007b8379801ee0672007b819b801ee0e3a007b8143801ee101a007b802a801ee014a007b8051801ee00f600eb81cd803ae071e00eb814c803ae04b200eb812b803ae0d8605f4803dc1edc00f7073b003dc199400f706f3003dc0cdc00f700a3003dc029400f70339003dc041400f70747003dc005400f70715003dc1bc400f7015b003dc01ec01d700eb0085c042c021f07630087c096c021f02570087c0934021f031b0087c1e44021f03c50087c0f0c021f03b90087c0eec021f01b30087c06940bad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b380d9806ee037601df80ee8077e0bca01df84038077e02ae01df832e8077e0d2e01df828f8077e0cda01df82938077e0b8a01df82968077e09ea01df829b8077e09de01df829f8077e0d0601df83ed8077e034a04e480eec1bcc03bb033900eec0cdc03bb028300eec1bc403bb01ef00eec07c403bb011300eec1fcc03bb07cd040a406ee0de601bb819c806ee066e01bb8378806ee0afe01bb83fa806ee0a8e01bb83ff806ee037e01bb80a8806ee07f201bb8206806ee03e601bb80d28175a036707ed00d9c1f7c078901af83e2806be0f6e01af8379806be067201af819b806be0de201af82c7806be0b1601af81b6806be06ba01af81b5806be06ca01af8066806be022601af80d0806be0d42) (ReplayFast.packedGroup 2 0x1b38379806ce067201b3819b806ce00ea01b38141806ce0b2e01b382ca806ce05da01b382e5806ce0cd201b38177806ce0f8a01b38405806ce00f601b3817f806ce063a01b383db806ce0e7601b38332806ce066a01b383be806ce0a4601b38378806ce0cde01b382c6806ce0b1201b380b1806ce035e01b38101806ce040a01b3818d806ce03f2))))
def a2 : List (Nat × Nat) := [(58,0x8003f01e40e106d82f01740a004281fc09e030), (61,0x1e40e106d82f01740a004f02140fe04f), (83,0x4c0214042011), (117,0xd906b02e416a085), (133,0x17f08083841740b4050027810a07f02780f006001f), (135,0x4601f80ba05a02140fe07b02b813c0700300148080032011), (168,0x2fc0ba05b02140fe07d03d815c09e03e), (174,0x4041f80f207082f01740a004281fc0f604f01f00c0040019), (175,0x8003841b60b9050027c132085), (176,0x8083841680a004280e403c019), (177,0x4041f80f207082f01740a004281fc09e03e018008003c019), (215,0x3f01f00f005e02d013008503f813c07c03c0180080030011), (217,0xfc07903841b60bc05d028010a07f02780f8060020), (238,0xbf84041c20b4050025c10a03e01e00c004001e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x715002ec1c7400bb06f3002ec0ce400bb0055002ec0bac00bb0287002ec0c4400bb0595002ec161400bb0075002ec167c00bb0319002ec0bd400bb0335002ec18bc00bb05c7002ec13dc00bb04f1002ec13a400bb04e1002ec136400bb04d1002ec132400bb0337002ec1bc400bb02f1002ec161c00bb005d00b1c1c5c02c7011300b1c045402c701ef00b1c054c02c7037100b1c19ac02c704b700b1c0e3402c7034500b1c0e6402c704c700b1c12fc02c704a500b1c133c02c704c300b1c135c02c704bd00b1c137c02c704b100b1c139c02c704ab00b1c13bc02c704a700b1c13d402c704a300b1c171402c706c100b1c19b402c7013500b1c04cc02c7069700b1c071c03c5015383798054e06720153819b8054e0de2015380898054e03de015380908054e022a015383db8054e0e76015383328054e066a0153800a8054e02b6015382f38054e00f6015383a68054e026a01e2802ec041c00bb07b7002ec1cec00bb0665002ec1d1c00bb0015002ec1c5400bb071d002ec1bcc00bb0339002ec015400bb02eb002ec0a1c00bb0311002ec0cdc00bb030f002ec092400bb0251002ec054c00bb005d00b1c00b402c7015d00b1c056c02c7006900b1c00d402c703f900b1c038406f9015d800a805760de6015d819b8057606e2015d807080e6200bb0015002ec1bcc00bb0337002ec0ef400bb00e101ba400b600e2002d8037800b60f6e002d839d800b60cca002d83a3800b6002a002d838a800b605ea002d83be800b60eca002d8379800b6066e002d8351800b605e2002d82c6800b6000e002d83b0800b60052002d818b800b60282002d80a1800b60bea002d82b2800b60636002d8096800b6008a002d8021800b60ab2002d802e800b202a7058f00a9c0c3c02a7058d00a9c1bcc02a7033900a9c1c7402a707b700a9c015402a702eb00a9c0a1c02a7024900a9c1aa402a7024100a9c0cbc02a7025100a9c095402a7010700a9c1cec02a7066500a9c1d1c02a7001500a9c1c5402a7031100a9c165402a7058500a9c01d402a7059f00a9c0c6402a7033500a9c0cdc02a706f100a9c044c02a7011500a9c048402a701ef00a9c054c02bb015b00aec179c02bb007b00aec1d3402bb013500f14054e03720153808a8054e002a015383db8054e0e76015383328054e0e2a015383b28054e0de60153819c8054e066e015383788054e0742015381cb8054e071e015380d28054e0ec2015380d68054e062e0153818d817d200f706f3003dc0ce400f70337003dc1bc400f70113003dc07bc00f7079d003dc048400f70115003dc0cd400f70015003dc1edc00f7077d003dc1a8c00f702f1003dc056c00f705e7003dc156c00f7074d003dc15d400f7056f003dc050400f70143003dc05240ac9005582ca801560b0a0055803a801560b3e005583db801560e76005583328015606420055800a801560eca005583798015606720055819b801560e3a005582c7801560b160055831d8015600f60055814180156056200558157801560dba0055814f801560b46005583bd801560f8a00558053801560e560055802a8054e01420153811a8195200ab0107002ac005400ab080d002ac1c5c00ab0311002ac1bcc00ab0339002ac0cdc00ab06f1002ac015402a7011300a9c00f402a7015300aec07bc02bb07fd0403401ee0f6e007b839d801ee0cca007b8379801ee0672007b819b801ee0e3a007b8143801ee00f6015d80528057601460814803dc165400f70585003dc01d400f7059f003dc01ec02bb015d00b1c1fac02c707ab00b1c07f40f05015d803d8057605fe015d83db805760e76015d8332805760b2a015d82c28057600ea015d82cf805760216015d8053805760b2e015d8379805760672015d838e80576050e015d8176805760b96015d83348057605de015d83e2805761016015d80b1806ba00f70595003dc161400f70075003dc167c00f7010b003dc041c00f5010b82c68042e0b12010b817c8042e053e02028083c1bcc020f03370083c03d4020f00ff01cc401ee002a007b83db801ee0e76007b8332801ee0e2a007b82cb801ee0b2a007b8379801ee0672007b838e801ee050e007b8176801ee0b96007b8334801ee05de007b83e2801ee1016007b80d7801ee02ba007b80b1801ee02b6007b80858201a00eb073b003ac0c8400eb07b7003ac1d9400eb06f3003ac0ce400eb071d003ac161400eb0581003ac166400eb007b003ac01d4020f02eb0083c0a94020f02870083c0ac4020f02af0083c057c020f06c30083c1dec020f024f0083c1cac020f02f700ff401d600f60075817f801d60b32007583db801d60e7600758332801d60642007583b2801d60de60075819c801d6066e0075838e801d600ea010780528041e0146010780508041e102a010781438041e02be010780838064e0d86019381588064e0bea019382d48064e0ef602128083c2054020f07b70083c1bcc020f03390083c163c020f058b0083c161c020f05970083c0964020f03b50083c0efc020f02350083c0af4020f06270083c0a64020f06bb02d9401d600f6007583db801d60e7600758332801d6002a00758379801d606720075819b801d60de20075838e801d60b0e007582ca801d60b2e0075803a8041e0506010781768041e05de010782e58041e0cd2010780d98041e0206010780838064e01fa0193807a8064e0fd6019383d58064e06fe019381f68064e081a019382038064e0bf2019383c18064e03ee0193811c8064e05ee019380fc8064e0442019381b08064e077a019380158064e000e019380b68064e008e019380c981ef2036706f300d9c0ce40367033700d9c01d40367028300d9c165c0367059500d9c0bb4036705cb00d9c19a40367007b00d9c1edc0367073b00d9c19940367033500d9c0054036706f100d9c16340367058900d9c06cc0377007900ddc01dc037700a700ddc0e240377037b00ddc0dfc0377038700ddc080c0377020500ddc06fc0377031b00ddc07e40377037d00ddc0694037705e500ddc07cc0bad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x339002ec015400bb02eb002ec0a1c00bb0311002ec165400bb0585002ec01d400bb059f002ec0c6400bb073b002ec199400bb0015002ec0cdc00bb06f1002ec1c5400bb0747002ec041c00bb005d00b1c096c02c7025700b1c094c02c7029f00b1c1c5c02c706d500b1c044c02c7015300b1c0e6c02c701a100b1c0e8402c7038f00b1c05b40f79005d8083801760f6e005d839d801760cca005d83a380176002a005d838a801760e3a005d8379801760672005d802a8017605d6005d8143801760622005d82ca801760b0a005d803a801760b3e005d818c80176066e005d802e8058e06a6016381b08058e06a2016380708054a00bb0107002ec1edc00bb073b002ec199400bb0747002ec005400bb) (ReplayFast.packedGroup 2 0x377015b00ddc1d1c0377001500ddc1c54037707b700ddc1bcc0377033700ddc079c037701e500ddc07a40377064b00ddc01a40377074b00ddc00d406f901b381df806ce0df203b480c9c0bfc104d0163800a8058e0b0a016382c18058e05f6020c802ec1c7400bb07b7002ec1bcc00bb))))
def a3 : List (Nat × Nat) := [(22,0x23e100070828013c098042813c07a03801a00c0052019), (42,0xfc07903841780ba05002140fe04f), (46,0x1e40e105e02e814009e04281fc09e030), (58,0xf2070836c1780ba05002140fe04f), (61,0x3c817808503f81ec0ac04f01f00f0070030010007c02200e), (131,0xba04f02140fe03f), (133,0x1c20d705c0280132085), (169,0x1e40bc05002140fe05602780f8078038018008003e00e), (174,0xba04f021407a01e), (177,0x6d02e8136085), (201,0x4001c20d7050027c134085), (217,0x1fa0a804281c0058028), (221,0x17f05e02d813c08503f81580a004f01f007c032011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58b0016c161c005b05850016c0174005b002d00c3c0e0c030f069500c3c12bc030f034300c3c0dcc030f054700c3c131c030f04a500c3c12fc030f05d100c3c133c030f04c300c3c150c030f04d700c3c12ec030f053b00c3c137c030f04b500c3c139c030f04ab00c3c13bc030f04a700c3c13d4030f04a300c3c1714030f066d00c3c039c030f051100c3c1a2c030f051700c3c1a3c030f051f00c3c149c030f052d00c3c14c4030f053d00c3c1824030f07a100c3c1e14030f078900c3c0ddc030f023700c3c184c030f030700c3c026c06f1002d8379800b6066e002d807f800b60e3a002d83db800b60672002d8143800b60e76002d8332800b60e8e002d8317800b60b8e002d827b800b609e2002d8274800b60de2002d82c7800b60b16002d8072800b601d2002d80168061e09ba018781e58061e09c60187811a8061e046e018783098061e0df20187840b8061e0652018781838061e07e2018780c48061e028a072e8016c1bcc005b03370016c03a4005b00e50016c0be4005b015b0016c0c44005b07b70016c1cec005b06650016c0cd4005b03390016c0954005b02490016c0944005b00330016c079c005b002d00c3c0eec030f03c300c3c06cc030f01a500c3c05fc0c4500338379800ce066e0033807f800ce02b6003383a3800ce002a0033838a800ce0d4600338178800ce0c9600338034800ce0ab600338025800ce009e0033801b800ce00660187801a8061e07fa018781d48061e0ade018780a38173202a7071d00a9c1edc02a706f300a9c0ce402a7028700a9c1cec02a7066500a9c1d1c02a7001500a9c1c5402a7033500a9c165c02a7077d00a9c148c02a7062f00a9c171c02a704f700a9c13c402a704e900a9c138402a704d900a9c134402a704c900a9c0cdc02a706f100a9c0bc402a7058700a9c161402a7037100a9c19ac02a704b700a9c0e3402a7039d00a9c0d1402a704c700a9c12fc02a7054700a9c129402a704cf00a9c130c02a705d100a9c135c02a704bd00a9c150c02a704df00a9c12c402a7053b00a9c139c02a704ab00a9c13bc02a704a700a9c13d402a704a300a9c171402a7066d00a9c144402a7068b00a9c145c02a7068f00a9c147c02a7052700a9c14b402a7053100a9c14f402a700e700a9c054c030f035300c3c095c030f024d00c3c0e3c030f039700c3c1ecc030f00f900c3c07940c51015383db8054e0e76015383328054e0cd6015382638054e099e0153826b8054e09be015382738054e09de0153827a8054e0b8a015380738054e073a015382a38054e0ba2015382a18054e0b2e015383be8054e0a46015383368054e0a220153828b8054e0a3e015382938054e0a5a0153829e8054e0a76015382988054e0d1e015383458054e0b0a015381a28054e094a0153825b8054e0c5e015382e38054e09ee015382788054e09d2015382708054e09b2015382688054e0992015382c38054e071a0153825f8054e09860153825e8054e0962015382558054e094e015382518054e002a015381b88054e0e3a015383798054e0672015381438054e0622015383a38054e0e2a0153802a8054e05ea0153819a8054e0eca0153819b8054e0de2015381788054e05f2015383608054e0092015383d08054e01fa0153807c8054e0726015381cb8054e0bf2015383bb8054e0496015383a48054e072a015381c78054e0ef6015380158054e000e015382fa8054e063600428073c164401cf05930073c050401cf01430073c13f401cf04f90073c1a3409f50075838e801d60f6e00758379801d6067200758143801d600aa0075800a801d6066e0075803a8039e007200e780dd8039e04a600e781b68039e01da0350801cc1bcc00730337001cc03fc0073015b001cc0c44007307b7001cc1cec00730665001cc1d1c00730015001cc1c5400730335001cc0ce4007306f1001cc044c00730153001cc046c00730115001cc07bc00730069001cc00e401cf05730073c078401cf01890073c061c01cf01850073c04d401cf076d0073c17a401cf05c50073c13d401cf04ef0073c139c01cf06830073c137c01cf04e50073c205c01cf024d0073c004406a100758379801d6066e0075807f801d602b60075838e801d60f6e0075819c801d6050e00758188801d60e7600758332801d60e8e0075800a801d60e2a0075817c801d600ba00758073801d6037600758124801d604a20075803a80716005a01c5803480716006a01c582018071601da037c80ddc039c0377001500ddc1bcc0377033700ddc0dec037700ed01fa4039e002a00e783798039e066e00e78073806ee01ca0388803ac005400eb06f3003ac0cdc00eb03c5003ac03b406e9005d837980176066e005d807f8017602b6005d83db801760e76005d8332801760e8e005d800a801760e2a005d819c801760de2005d80898017602a6005d808d80176006e0068802ac1edc00ab073b002ac199400ab06f3002ac0ce400ab0337002ac161400ab0595002ac01d400ab059f002ac015400bb02eb002ec058c00bb0193002ec0174037700a500ddc0284037701bb00e2c0e6c038b06f901c8406ee00aa01bb83db806ee0e7601bb8332806ee0de601bb819b806ee0b2a01bb82c2806ee00ea01bb82cf806ee067201bb8175806ee02c601bb80c9806ee00ba01bb8052806ee014201bb80ef806ee0e3a01bb8143806ee014601bb80d9806ee04ae01bb8125806ee04b201bb8409806ee020e01bb83a3806ee002a01bb838a806ee063201bb80ad806ee038a01bb80f3806ee037601c783c980d42038b033500e2c1bcc038b033900e2c0cdc038b06f100e2c1e74038b054700e2c1744038b054300e2c0714038f05e500e3c201c038f06f900e3c1b7c038f01a501e6407160de601c5819c8071605d601c583db807160b2e01c583be807160a4601c58337807160b0e01c580e380716038a01e9832e807a60a3e01e98293807a60a5a01e9829b807a60a7a01e9837d807a60a6601e98313807a6053201e9815d80b1203bf040700efc1be4079d) (ReplayFast.packedGroup 3 0x4dd00e2c0f2c038b04e300e2c08d4038b023700e2c184c038b06f900e2c205c038b032900e2c0c1c038b03f100e2c0624038b014503974061e0f6e018783798061e06720187819b8061e0de2018782c78061e0b16018781ac8061e046a0187811b8061e0c260187837c8061e0652018781838061e06b6018781b28061e0312018780a281cba005b01530016c01d4005b06f30016c0cdc005b00ff0016c056c005b071d0016c1edc005b03390016c0a1c005b03110016c1cec005b06650016c1d1c005b00150016c1c54005b00550016c165c005b077d0016c148c005b062f0016c171c005b04f70016c13c4005b04e90016c1384005b04d90016c1344005b04c90016c1bc4005b02f10016c163c005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1c781a88071e04a601c781bd8071e01c601c781bb8071e046a01c7811b8071e0c2601c7837c8071e065201c781838071e06f201c783cb8071e070201c780a281cba038b07b700e2c18bc038b05c700e2c13dc038b04f100e2c13a4038b06f300e2c0ce4038b033700e2c1bc4038b058f00e2c162c038b00e500e2c03a4038b018700e2c094c038b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2d802a800b6002a002d8379800b60672002d819b800b60de2002d838e800b60b1e002d82c5800b6050e002d80a9800b601fe002d803a800b6005a01c7801c8071e038a) (ReplayFast.packedGroup 0 0x2d83db800b60e76002d8332800b60e8e))))))
def a4 : List (Nat × Nat) := [(22,0x2000f207082f014009e04281fc09e030), (25,0x23c0b604f02140fe04f00f8074032011), (28,0xf205e02ec1720a004f02140fe04f01e00c003e018), (42,0x7903841780ba05002140fe04f), (46,0x7902f014009e04281fc09e03c01c00c003e019), (115,0x673042814409e011), (195,0xfd05e02ec13008503f813c07c030016006002200e), (221,0x7e02d010a03d), (226,0x1fa0bc05d82e410a07f02780f807a03000e806002200e), (239,0x1fa0ba04281c007402c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23900b2c08ec02cb01ff00b2c122c02cb065300b2c097c02cb031900b2c122402cb032300b2c120402cb047900b2c11d402cb047100b2c158c02cb055d00b2c173402cb081100b2c0594038701c302bb402b6064200ad83b2802b60b0a00ad82ca802b60bea00ad8157802b6053a00ad81528167a015306f30054c0ce4015303370054c1bc4015300550054c01d40153071d0054c1edc015302870054c0c440153073b0054c1994015300790054c044c015301ef0054c1e740153047d0054c12140153046b0054c1144015304550054c1174015304630054c119c0153046d0054c1284015305cf0054c127c0153049d0054c126c0153002d0054c0bfc015303130054c1d94015302f10054c161c015305970054c0c3c015302490054c0944015302010054c0bcc015305fd0054c04e40153013b0054c17cc015300190054c1c240153001f0054c005c015302130054c17e4015302390054c08ec015307010054c08c40153025f0054c1f54015302970054c17dc0153048b0054c1224015304810054c11e4015304750054c11c4015305630054c1574015300a90056c02b40b990201838e808060f6e02018379808060672020181438080604a2020181248080604aa0201819b808060de20201802a8080600ea02018188808060e76020183328080600f20201808980806022a020180168080603da0201800a808060402020781048081e040e020d81c08083606ea020d80a281d82041301a10104c0454041306f30104c0cdc041307b70104c1cec041306650104c01e4041307650104c1c74041303170104c1dec041307610104c1cac041307cd01df4081e0e3a020783db8081e0de60207819c8081e050e020781288081e04920207812a8081e066e020783788081e06220207839d8081e0cca0207803c8081e0226020780d08081e02420207808c8081e022a0207817c8081e05fe020781908081e002a020783b28081e0b1e020782c58081e0bea020781578081e0d86020782d18081e063e020784138081e0f060207817d8081e00be0207810380826028a02098321808260ec20209819480826046a03b48103c0f8c040f06a50103c06240131020183798080606720201819b808060de202018089808060372020180908080602320201817f808060f6e0201839d808060cca0201819080806002a020183b2808060b0e020182cb808060c4e0201814c808060bfe0201835e808060bea0201815780806064a02018413808060ef20201818d80806063e0201817d8080603ee020180fd8080600be020181bc8080606fa020181ba808060312020180418026200bf0011002f407ee0df201fb8379807ee067201fb819b807ee0de201fb81e6807ee0f0206de80f6c1c7403db07b700f6c1bcc03db033900f6c0a1c03db073b00f6c0c8403db001500f6c1d9403db058500f6c160403db01e900f6c1dec03db02af00f6c017403db06b900f6c18ec03db024f00f6c082c03db025b00f6c1cb403db02f700ff407ae0de601eb819b807ae01fa01eb807c80f8203d302ff00f4c0c8403d3001500f4c1d9403d3071d00f4c161403d3059500f4c1cac03d3021300f4c082c03d3059f00f4c18ec03d305a30158407960e7601e583db807960e3a01e582c3807960b2e01e581fd8079607c601e582fc807960f0601e580fb80796048a023880e3c0454038f06f300e3c0cdc038f07b700e3c1cec038f066500e3c01e4038f071d00e3c0ce4038f028700e3c0c44038f058f00e3c162c038f01c700f2c051403cb066300f2c1d8403cb023501da4071e022e01c7808a8071e0de601c7819b8071e0f6e01c7839d8071e0cca01c7803c8071e05f201c783b28071e07e201c781df8071e005601c780038071e0ec201c780218071e062e01c7818d817d202a7071d00a9c1edc02a706f300a9c0ce402a7028700a9c1cec02a7076500a9c161c02a7059700a9c189c02a7029900a9c17fc02a705f500a9c0b2c00bb071d002ec1edc00bb06f3002ec0ce400bb0287002ec0c8400bb0015002ec1d9400bb05f5002ec0abc00bb005d031d401d60f6e0075839d801d60cca00758190801d6002a007582cb801d60efa00758291801d60eca00758379801d606720075819b801d60e3a007582c3801d6014a00758051801d6013e00758050801d6102a0075840b801d6050e0075826f801d609ce00758277801d609ea007582e2801d60cda00758288801d60a2e0075828f801d60a4e00758296801d60a6e0075837d801d60c4e0075814c801d60bfe007582fa801d6055e00758165801d600ba0075831d801d603660075836c801d6056a05b2802ec0c4c00bb06f3002ec0ce400bb071d002ec161c00bb0585002ec166400bb05a7002ec16a400bb00eb002ec1b0c00bb0261002ec093400bb030d011f400b60f6e002d839d800b60cca002d83a3800b6002a002d82cb800b60efa002d8291800b60c5e002d82e3800b609ee002d8278800b609d2002d8270800b609b2002d8379800b60672002d819b800b60b1e002d82c5800b6005a005d81778017605d6005d83e28017600ba007581b8801d60cd6007581ce801d60746007581cd801d6098e007582a3801d6028a00758267801d609a6007582e8801d609ae007582a1801d609be00758273801d609de0075827a801d60b8a00758336801d60a220075828b801d60a3e00758293801d60a5a0075829b801d60a7a007582a2801d600ea015380c88054e0cc60153811a80e4200eb07b7003ac1bcc00eb0337003ac163c00eb058b003ac1d0400eb06a1003ac17b40a65005d8379801760672005d80168017605d6005d819b801760506005d82cb801760b2a005d8176801760b96005d8334801760376005d8177801760f6e005d839d801760cca005d83a380176002a005d838a801760de2005d82c6801760b12005d80ad8017601fe005d802e801d6035e00758102801d605ee00758034801d60236007580cb801d6022600758401801d60f9a0814802ec1bcc00bb0337002ec017400eb00cb003ac034c07e5) (ReplayFast.packedGroup 3 0x5b30042c0c7c010b03250042c0bec010b02b50042c0064010b037b0042c0dd4010b03770042c001c010b007d0042400660de60019819b8006600f20019800a8006600c20019802f80066005603ca800bc1bcc002f0339000bc0cdc002f06f1000bc07bc002f079d000bc1c74002f0485000bc0be4002f04a1000bc173c002f049f000bc1274002f049b000bc0bfc002f07b7000bc1cec002f0665000bc0cd4002f077d000bc1d94002f02f1000bc1614002f0581000bc0964002f024f000bc1b9c002f00ad000bc0a3c002f077b000bc0824002f072b000bc084c002f05fd000bc04e4002f013b000bc17cc002f0019000bc1c24002f001f000bc005c02cb02f700b2c082c02cb05f700b2c078c02cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1983db80066067200198378800660b1e001982c58006600c20019802f8006600320165801580596046a016581f880596065206428042c0bfc010b07b70042c1cec010b06650042c0054010b06f30042c0ce4010b03370042c161c010b05970042c0cb4010b06270042c0a64010b06f90042c1af4010b06d90042c1b74010b02c30042c209c010b) (ReplayFast.packedGroup 0 0x19837980066066e0019803c80066002a))))
def a5 : List (Nat × Nat) := [(11,0x37511e85042000fd07c83c81c20bb05c828013e08503f813c07c019), (12,0x2e011c07802f016808503f817009e03c00e8068032011), (22,0xf207082f014009e04281fc09e030), (46,0x2000fc07c03c81c20d005e02ec140085), (47,0x11c04e017007802d0100074034011), (58,0x3c81c20bc05d828010a031), (66,0x9404702000fd07c03c81e20e105a028013e08501e00e0060019), (84,0x8003c81c20bc05a828010a07f02780f8078019), (86,0x8003f41f20f20708340140085), (169,0x10007e03c81e20e105e02ec140085), (227,0x5042000f007603841780b4054028010a04f018007403200e), (242,0xf207802e414009f04281c006c02e), (244,0x10007e03c81c20bb050027c11c085), (245,0xb605702140fe03f), (246,0x10007e03c81c20bc05d828013e085), (253,0x5e01fa0f807882d810a07f034016007002c), (260,0x14107803441500a004f821403200e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9838e802a60bea00a98157802a60d8600a9818f802a6104e00a982d1802a605f600a98395802a60f0600a98179802a603d600a981ef802a6049600a98015802a6076e00a98030802a600ca07608043c1bcc010f03370043c03e4010f00fd0043c0064010f01e50043c00a4010f07b70043c1cec010f06650043c01e4010f02f90043c0c44010f02f50043c0054010f03390043c1c74010f02590043c093c010f00ad0043c07ac010f03bb0043c0df4010f03eb0043c0a3c010f077b0043c1e0c010f023b0043c001c010f002b0043c0bdc010f022d0043c011c010f03cd0043c0124010f001102f5400a60de60029819b800a601f20029807e800a60622002983db800a60e7600298332800a6067200298378800a60e3a002982c3800a60b2e0029812a800a6049200298128800a603d6002981dd800a60802002982fc800a603ee0029811c800a6000e002980b6800a60606002983de800a603320086800cc1bcc00330337000cc03f400330339000cc0404003307b7000cc1cec00330665000cc01e4003302ff000cc0bd400330015000cc161c00330597000cc0cb400330627000cc0a64003306f9000cc1af4003306e7000cc1b64003306dd000cc0b0c00330779000cc209c003305b3000cc0c7c003305b7000cc0bcc003301f7000cc0bec003302b5000cc1f4c003303c9000cc0de400330007000cc00440033005f000cc019400510017802a8005e00ea001780168005e03da001783db8005e0e76001783328005e002a001783798005e066e0017800b80066003200a980548059601c6016580a28059607e20165807280e0201c700150071c1edc01c7062f0071c171c01c704f70071c13c401c704e90071c138401c706f30071c0ce401c703370071c1bc401c7058f0071c162c01c701650071c1a5401c703810071c0dec01c704c70071c05fc01c700e300dac133c036b037700dac136c036b023500dac08dc036b061300dac1354036b032900dac0c1c036b07090397405960f6e016583798059606720165819b805960de2016582c7805960b16016580748059601ca016580418059607e20165811a80596046e016583098059602fe0165819480596060e01658384805960e5e03de8054c1bcc015303370054c1edc0153073b0054c1994015300790054c1c74015303390054c0a1c015303350054c0054015306f10054c0954015302490054c0944015300a900b2c03a402cb038100b2c0e1c02cb037d00b2c0dd402cb014500b2c05fc02cb01a500b2c05b402cb07bd00b2c064402cb01f100b2c1d8402cb05f30311402a60e3a00a983db802a60de600a9819c802a6050e00a98128802a6049200a9812a802a6066e00a9839d802a60cca00a9803c802a605f200a9817f802a6066a00a98190802a60eca00a98378802a60b0a00a982c0802a602ca00a9818b802a60ef600a98395802a6042600a9817b802a603fe00a982d1802a6056200a98054806d607a601b581da806d607b201b581e6806d602fe01b580b6806d6034a01b583de806d6032201b580f8806d60ec201b582f98188a02cb071d00b2c1edc02cb06f300b2c0ce402cb028700b2c094402cb024900b2c095402cb033700b2c1cec02cb066500b2c01e402cb02f900b2c0c4402cb02ff00b2c0c8402cb076500b2c1bc402cb05f500b2c0abc02cb031b00b2c1b0c02cb05a300b2c209c02cb072b00b2c0bcc02cb00a900b2c0f4c02cb03b500b2c0f6402cb03cd00b2c051402cb016d00b2c1d8402cb01b103c0402a6061e00a983db802a60b1e00a982c6802a60b1600a9811a802a6046e00a9816d802a604be0240800cc005c00330055000cc01d40033002d000cc07b40033071d000cc1edc003306f3000cc0ce400330287000cc1cec00330665000cc005400330337000cc161c00330597000cc0cb400330627000cc0a64003302c5000cc1be4003306bd000cc1b9c003306d9000cc1b74003306d5000cc0b0c00330779000cc0b6c003305b3000cc0c6c00330325000cc07dc003302b5000cc0064015300830054c0dec015300e301bb4020e0de60083819b8020e01d20083807280f2a00330311000cc0054003306f3000cc0ce400330337000cc1bc40033058f000cc16340033030f000cc092400330241000cc0c34003300190041c03a4010703870041c0de40107037d0041c0dd4010701a50041c020c015307810054c06dc0bdd0019837c800660666001981da800660792001980fd800660fa20019800380066036a001980418021a002f07b7000bc0154002f0075000bc11ac002f06f3000bc0cdc002f073b000bc1994002f0079000bc1144002f0455000bc1174002f0463000bc119c002f046d000bc0be4002f002d000bc07b4002f071d000bc0ce4002f0287000bc0c44002f0765000bc1bc4002f0587000bc165c002f047d000bc044c002f0119000bc0474002f00a9000bc005c00330085000cc006402cb02f300b2c1c2402cb001f00b2c1cac02cb05f900b2c08e402cb023b00b2c091402cb023100b2c097402cb05f102d9400660de60019819c80066066e00198378800660e3a001983db80066050e00198188800660e76001983328006600f2001980898006603420019808c80066022a0019817f8006606420019800a800660eca001980b280066062e001983bd800660412001983b0800660e5600198109800660fc2001983e6800660b460019817d8006607020019815880066063e001880b2c1bcc02cb033900b2c0cdc02cb06f100b2c1c7402cb07b700b2c0a1c02cb031100b2c1cec02cb066500b2c01e402cb011300b2c068402cb012100b2c046402cb011500b2c0be402cb02ff00b2c0c8402cb001500b2c1d9402cb062f00b2c171c02cb04f700b2c13c402cb04e900b2c138402cb04d900b2c134402cb05f500b2c0abc02cb06c300b2c168c02cb031f00b2c209c02cb078300b2c0bec02cb001900b2c1a5402cb038100b2c0de402cb079700b2c132c02cb014500b2c1ef402cb009900b2c1d8402cb032500b2c0c0c0c21) (ReplayFast.packedGroup 3 0x17838e8005e0f6e001783798005e0672001781438005e0e76001783328005e002a001783b28005e066e0017817c8005e002e0029807e800a601f20029800c800a603ca002980a2800a6005200878043802a602ca00a982fa802a60152019983618066606f2019982d181e0a02cb031100b2c0bfc02cb073b00b2c1edc02cb076500b2c1bcc02cb033900b2c1c7402cb058700b2c161402cb059500b2c165c02cb028f00b2c1dec02cb072b00b2c084c02cb020b00b2c167c02cb07ad00b2c07f402cb023b00b2c097402cb023100b2c17c40b6500a98379802a6066e00a9807e802a6067200a98080802a60f6e00a9839d802a60cca00a9803c802a605f200a9817f802a6064200a9800a802a60eca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3570014c029c005304a90014c1d64005303510014c0d54005303410014c131c005304bf0014c1294005304cf0014c130c005304d70014c12ec005304df0014c12cc005304e70014c12b4005304ef0014c129c005304f50014c128c005305c50014c1b3c005300e70014c0714005307b30014c045402250017802a8005e00ea001780168005e03da) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4f70014c13c4005304e90014c1384005304d90014c1344005304c90014c1bcc005303390014c0cdc005306f10014c0bc4005305870014c1614005302510014c094c0053) (ReplayFast.packedGroup 0 0x5303110014c00540053062f0014c171c0053))))))
def a6 : List (Nat × Nat) := [(11,0x10007903841780a004281fc09e019), (12,0x8003f41e40f1070828013e08503f80fc060019), (20,0x7e82f01760b905a82140fe04f01f00c0030011), (65,0xb4056021407a01d), (113,0x7802f01760b404281fc0a004f01f00f4060011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298177800a605d6002982e5800a60f8a00298334800a600520079803c8058601fa0161807c805860172016180438058602ae016180b08066606a201998008802ca02c307df01ab4055e05fe0157839d8055e0eca0157838e8055e0b1a015782c48055e0b0a015782ca8055e0036015781028055e0b3e015780fc8055e0416015780f58055e03ee02128059c0c24016701bb0059c1bcc016703370059c0d740167036d0059c01f4016706a10059c05dc0167019b00474021e0b1a008782c48021e06ca008781fd8021e03f20204803cc00a400f306f3003cc0ce400f30337003cc005c00f30283003cc0bac00f30597003cc165400f302ed003cc172c00f30669003cc015400f30075003cc00b400f302ff003cc1edc00f3073b003cc199400f30335003cc005400f30765003cc1bc400f3071d003cc163400f30589003cc161400f300790043c01dc010f00a70043c0e24010f037b0043c0e1c010f001b0043c080c010f02050043c167c010f031b0043c0ab4010f01f90043c0c74010f020b0043c0df4010f02130043c0694010f02910043c175c010f02a30043c07cc010f033102f2401e6005200798379801e606720079800b801e605d60079819b801e60506007982cb801e60b2a00798176801e60b9600798334801e6037600798177801e600aa0079803a801e6005a0079817f801e60f6e0079839d801e60cca0079819a801e60efa00798291801e60eca00798378801e60e3a00798337801e60b1a007982c4801e60b0a007980d7801e6003600798101801e6040a007982cf801e6055a007980fc801e603ba0079818e801e6041600798109801e6052200798151801e60662007982f2801e6100e007980ab801e60d2e0079832e801e60cda0079828f801e60b8a00798293801e609ea00798296801e609de0079829b801e60d060079829f801e609ca007980d281f6a005306f30014c0ce4005300170014c0bac005303370014c0a0c005305970014c1654005302ed0014c172c005306690014c06ec005300550014c01d40053002d0014c0bfc005307b70014c1cec005306650014c0054005307650014c1bc40053071d0014c1614005300790014c0584005300870014c044c005300fd0014c03e4005300290059c0de40167037d0059c1e0c016701f70059c07f4016702130059c082c0b3d0029802a800a600ea00298016800a60de60029819c800a6002e00298175800a605de002983e2800a6066e00298378800a605fe00298141800a60b2e002982ca800a605da002982e5800a60cd2002980b0800a60f6e0029839d800a60cca0029803c800a6037600298043800a602260029807e800a601f20029805c800a60b0e00298014802ce028a00b38008802ce0166019983ef80666078a019981db806660d42019980bb806660bf2019980c880666033607248059c1bcc016703370059c01e4016700070059402e605fe00b9839d802e60f6e00b983b2802e60e3a00b982c7802e60b1600b982c2802e60b2a00b9811a802e6079a00b981e4802e60f0600b980fb802e603fa00b98109802e60416059e8059c0bd4016706f30059c0ce4016703370059c1bc4016700110059c17ac016701910059c1ef4016706a10059c05b4085d0029817f800a602c200298379800a6066e002983db800a60e7600298332800a600f20029817c800a6067200298177800a607e20029840a800a6005200b381f1802ce005600b38003802ce017200b383c1802ce05ee00468043c1bcc010f03390043c005c010f02eb0043c0bbc010f07c50043c1edc010f073b0043c1994010f00150043c0cdc010f058f0043c162c010f01a10043c021c016703890059c0e04016706a10059c08d406ed008780d08021e02460087808a8021e00aa0087803a8021e005a0087817f8021e002e008783798021e06720087819b8021e0506008781758021e0b2e008782ca8021e05da008782e58021e0cd2008780b08021e0f6e0087839d8021e0cca008783788021e0052008783de8021e010e00b383e1802ce0d4200b383ef80f12010f01450043c1bcc010f03370043c01e4010f02f50043c0ce4010f00070043c05b4010f07610043c17ac010f07090043c0044010f061301ec400a60de60029819c800a605d6002980dd800a605de002983e2800a605da002983db800a60b1e002982c5800a6084a00298211800a607e20029840a800a6034600298015800a601660029803e800a6046a03d2800bc0154002f0075000bc00b4002f073b000bc1edc002f06f3000bc0ce4002f0337000bc1c74002f0587000bc165c002f0287000bc005c005301650014c00a4010f00fd0043c03e4010f035b0043c0d7c010f05f90043c1e0c010f01f70043c0914047100298317800a60b8e0029827b800a609e200298274800a609c20029826c800a609a20029800b800a600aa0029803a800a6005a0029838e800a60f6e00298379800a6067200298143800a602ca002983ac800a609960029800a800a606a20029839d800a60cca00298053800a603da00298188800a60eca0029819b800a60de2002980148021e010e019981ae8066606d6019980548066601ca019981b2806660226019980bf806660242019980d0806660f7a019981928066602da019983e6806660c2201998395806660f06019981818066605e60199804c80d6a02cb058500b2c165402cb001b00b2c057c0b3d00a98379802a6066e00a983db802a60e7600a98332802a600ee00a9817f802a6002a00a9819c802a60de200a9837c802a60d7a00a9836e802a60daa00a98041802a6053e00a98413802a6063e00a98089802a606b200a9817d802a60232005e8043c0c44010f07b70043c1cec010f06650043c0054010f06f30043c0ce4010f03370043c1bc4010f02590043c096c010f06e70043c0d5c010f00a70043c1d64010f03510043c0d74010f03650043c131c010f00e50043c133c010f01130043c135c010f01a10043c137c010f07bd0043c190c010f04e70043c1ec4010f04ef0043c171409e9) (ReplayFast.packedGroup 3 0x69b0016c0bec005b031f0016c084c005b077b0157400a60622002983db800a60e7600298332800a6002200298379800a6066e0029803b800a601d200298050800a605120029818e800a6002a002983b2800a6067200298378800a601fe00298089800a6022a0029808c800a600460029826e800a6005600298031800a60d360029817d800a6009a0029818f800a609da0029816b80a8a004707b70011c1cec004706650011c0bd4004707650011c1bcc004703390011c0944004700eb0011c1314004705f50011c001c0047031700114005e0f6e0017839d8005e0cca0017800a8005e0de60017819c8005e066e001782ca8005e0b2e0017802a8005e00ea001780168005e002e00298141800a605da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2382cb8008e0052002383358008e0046002d8089800b601fa002d807a800b609aa002d8276800b60bf2002d80fb800b60462023a8011c1edc0047073b0011c1994004700110011c1bcc004703370011c01dc004700e90011c0284004703210011c0054004707650011c1c74004701150011c0464004700230016c1374005b002b0016c018c005b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x23819b8008e0f6e0023839d8008e0cca0023800a8008e0d2a0023803b8008e01d2002380508008e0b2a002382c28008e0b3e0023819c8008e0de20023838e8008e0b0e) (ReplayFast.packedGroup 0 0x2381888008e0de6))))))
def a7 : List (Nat × Nat) := [(11,0x3c81c20bc05002140fe04f), (17,0x2e808e846822e11404001e40eb07083581720a004281fc05a019), (67,0x7802e014009f04281c006c018), (84,0x2000fd07903c41c20b4050027c10a03e01c00c003a018), (89,0xfc05a026010a07f038813c06002d014806002200c), (92,0x1e40ec05e02ec14009f04280d805c02c), (171,0x3c81c20bb05c028013e09904281fc07e018), (178,0x8003c81c20b9050027c132085)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16182c28058600f201618313805860532016182ff805860d7601618162805860d7201618164805860b66016182de805860b3e01618159805860b5207a68060c005c018306f30060c0cdc018303390060c0a04018306690060c1aac0183030d0060c0154018300eb0060c036c018100eb83db803ae0b1e00eb82c5803ae067e00eb8385803ae0b9200eb82e2803ae0e2200eb827a803ae0bda00eb8277803ae0cf600eb8273803ae09be04d6806dc1bcc01b70337006dc038401b700ed0207403060de600c1819c80306002e00c1810f803060c6e00c1810b803060e8e00c1819b80306050200c18334803060d5600c181868030600aa00c18180803060f6e00c182c7803060b1600c180608036e065a00db83e28036e046a00db81c88036e079e00db81ed8036e02b600db80268036e0f2600db80df8036e01b600d88060c165c018305950060c172c0183032f0060c1bcc018303370060c0ce4018300170060c0a14018303010060c0c84018307b70060c1d94018306f10060c161c018300790060c189c018302990060c17fc018306bb0060c00b4018302c50060c0b24018305b30060c033c018303290060c0acc018302bd0060c044c0183031f0060c0f6c018301d900e4401e60f6e007982c7801e60b16007983e2801e6046a03d2803ac0cd400eb06f3003ac0ce400eb0337003ac1bc400eb0135003ac04cc00eb01e3003ac1ffc00eb07fd003ac00dc00d1005582cb801560b2a005582e580156065e005583798015606720055810b801560602005583be80156066e00558378801560d46005582c28015601d20055802a801d6067e00758385801d60b92007582e2801d6067600758381801d60e2200758303801d60d6e0075827a801d6064e007582cf801d609de00758343801d6063a00758273801d60d06007583d2801d609be0075829b801d609ae00758267801d6098e00758342801d60cd60075803a801e60ee200798272801e6018e0079801a801e6022600798092801e6017e00798060801e60afa007982b8801e60af6007982b0801e60ed6007982bb801e602d2056e803ac1bcc00eb0337003ac03a400eb0339003ac1bc400eb04ed003ac013400eb01bf003ac036400eb0127003ac075c00eb0113003ac073400eb00cf003ac05dc00eb06e3037d401560b2e005582ca801560b96005583798015606720055810f801560c6e0055810b80156066e005583a38015600aa007583b8801d600ea007980a2801e60cc600798037801e6032200798019801e60d4203a2803ac1bcc00eb0339003ac087c00eb0637003ac004400eb0337003ac03a400eb0217003ac0a1400eb0301003ac1edc00eb06f1003ac161c00eb0597003ac01d400f30113003cc031c00f300cf003cc0fec00f303bb003cc189c00f30299003cc0adc0bfd0075831b801d60c5e007582e3801d609ee00758278801d609d200758270801d609b200758268801d60de60075819c801d602360075808a801d60066007582f5801d60cd6007581cd801d6000e0075826581b8a00ab06f3002ac0ce400ab021f002ac18dc00ab0217002ac1d1c00ab0337002ac03a400ab0281002ac0c0400ab07b7002ac1bc400ab058f002ac162400ab0023002ac044c00ab00cf002ac015400eb0145003ac198c00eb0191003ac1ef400eb06a1003ac0c9400eb022901e2401560de60055819b8015601d20055819c80156043e0055831b80156042e0055818080156005a00558212801560d5e00558203801560736005580df801560d6600d88016c1bcc005b03390016c087c005b06370016c085c005b07470016c165c005b05950016c172c005b032f0016c0cdc005b02850016c0c04005b03210016c1edc005b07650016c18bc005b05c70016c13dc005b04f10016c13a4005b04e10016c1364005b04d10016c1bc4005b05870016c189c005b02990016c1b8c005b05ff0016c0b14005b04cb0016c0b24005b02b70016c0ca4005b066b0016c0acc005b03bd0016c0f14005b015b0016c0c7c005b07930016c074c0391002383a38008e066a002383798008e06720023819b8008e0de20023808d8008e022a002380f78008e0cc6002383ce8008e026a002380998008e0a8e002380f18008e0ffe002383fe8008e006e0068800bc0054002f07b7000bc1bcc002f0339000bc0cdc002f06f1000bc163c002f058b000bc1614002f0595000bc165c002f073b000bc1994002f00170011c0cfc0047070b0011c1724004705c50011c0cec004707030011c1c44004706070011c13d40047059f0011c13bc004706870011c0c74004704e70011c1e94004704df0011c19fc004705370011c135c004706810011c14fc004704cf0011c19ec004704c70011c1a14004705ed0011c1a54004703090011c0284004700e90011c01dc004700110011c008c005b02830016c0bb4005b02ef0016c0bac005b07db0016c1bec005b06b70016c172c005b01770016c19a4005b04dd0016c0334005b00290016c044c005b011f0016c023c005b007d0016c1f7c0989002983db800a60de60029819b800a60e3a002982c3800a60b2e0029807e800a601ea0029807f800a609aa00298276800a60cd6002982fc800a603ee00298118808ea004706f30011c0cdc004707b70011c1cec004706650011c0054004700170011c1c2c004705c50011c13d4004704ef0011c139c004704df0011c135c004704cf0011c131c004706950011c01dc0047033f0011c1724004707110011c162c0047058f0011c19ec004705ed0011c03a4004700a10011c1a140047033b0011c1c0c004705950011c1614004706070011c167c0047031d0011c1e94004705370011c14fc004706810011c19fc004706830011c1a1c004703390011c1bc40047071d0011c0a1c004703110011c008c005307590014c096c005302570014c0934005302530014c057c005307630014c1f6c005304c50014c1394005304dd0014c0c6c005300f90014c0694005301130014c06e4005307810014c175c0053016d0014c1bb40d6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc18393803060e6200c1835a803060b6600c1835c803060b8a00c1827e8030601da00c1818b8030609ea00c1800980306029600c182778030609ce00c1826f8030609ae00c1833d803060bda00c180bd80306026200c180ed8072200ab06f3002ac0cdc00ab0339002ac005c00ab0281002ac1aac00ab030d002ac19a400ab021f002ac18dc00ab0217002ac0a1400ab0301002ac1edc00ab06f1002ac163c00ab058b002ac0154018300eb0060c030402d3077100b4c058402d3032d00b4c1f1402d3023500b4c0e4402d303db00b4c0f3402d3003300b4c031c02d3011b00b4c03b40225016182cb805860b2a016182e5805860642016183db805860eca016183798058606720161838e805860b0e) (ReplayFast.packedGroup 2 0x1560de60055819b8015606720055800b8015605020055833480156065e0055810f801560c6e00558142801560642005583db801560eca00558378801560b1e005582c5801560b0e005582ca801560b26005582cb801560b960055802a803060cb200c1835f803060e36))))
def a8 : List (Nat × Nat) := [(11,0x1e40e105e028010a07f), (17,0xa083f01e40cf05d027810a07f02780f806002d0100074032011), (20,0x5d011d08b81e40eb06782140fe03f), (22,0x7e03d41e40f1070833c1740a104281fc0e004f01f00f005001d), (42,0x3f01e40e105e02d410a07f01f00c003a019), (58,0x9cc2fc11e07e033c17409e04281fc0a204f01f008003200e), (60,0x1f80f005e02140e002c), (109,0xfc05d021407a01d), (117,0x5e021409c02c), (176,0x4001f80f5079038419e0bc05d82140e002c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd30046c033c011b03950046c0fb4011b03b90046c0fcc011b015b0046c1e4c011b02290046c1b9c011b01970046c0c94011b07bd01f8401d60c6e00758008801d60e8e0075800a801d60f6e00758379801d606720075819b801d60de2007582c7801d60b12007582c3801d60b2e00758089801d602360075808a801d60bd600758331801d6000e0075818b801d60266007580a2801d601ce007583c8801d60b8a00758115801d604520075827a801d6044e00758343801d60b6600758276801d60d32007583c380e6a00d700150035c1c5c00d706f30035c0ce400d703370035c1bc400d7070b0035c03ac00d705c50035c004400d704f50035c13bc00d706870035c139c00d704ed0035c137c00d7067f0035c135c00d704dd0035c133c00d700cb0035c00ac00d704c70035c044c00d7066b0035c046400d7004d00314016e002a005b838b8016e0c6e005b83be8016e0de6005b819c8016e066e005b83788016e0b2a005b83518016e0a12005b81788016e0b22005b82c98016e0e8e005b802a8016e0226005b808d8016e022a005b80f78016e0f3a005b82a38016e00ea005b80138016e004a005b80098016e001e005b80048016e0002005b827e8016e09f2005b82b28016e0d1a005b833e8016e0252005b827d8016e09fe005b82e28016e0a0a005b827a8016e0a16005b83438016e0a22005b83458016e09da005b83478016e0bc6005b82ec8016e0b9a005b83c380e3200ab07b7002ac1bcc00ab0337002ac163c00ab0589002ac032c00ab00d3002ac033c00ab0395002ac0fb400ab07f5002ac0fcc00ab03b9002ac056c00ab004d002ac08a400ab006b002ac0adc00ab01e70403400fe0de6003f819c800fe002e003f810f800fe0c6e003f810b800fe066e003f8140800fe0602003f83db800fe0de2003f82c7800fe0b16003f82c3800fe0b2e003f8355800fe061a003f802a800fe0d8e003f801f8016e0cb2005b838d8016e0b66005b82e28016e09ea005b82778016e09ce005b83418016e09be005b826b8016e099e005b833d8016e098e005b82f68016e0cd6005b80748016e00b6008d83b88023601da008d8272802360226008d801a802360236008d809280236017e008d801980236034a0412802dc1bcc00b70337002dc03a400b7071b002dc171400b704f5002dc13bc00b704e7002dc137c00b704d7002dc133c00b704c7002dc19ac00b70687002dc164c00b70727002dc13f400b704ed002dc013400b7005b0046c1ce4011b04130046c0234012f00d3038f4016e0de6005b819b8016e0e8e005b80a08016e0c4a005b80378192a007f06f3001fc0ce4007f0055001fc1b1c007f0333001fc0cdc007f0017001fc0a04007f06ab001fc0c34007f0669001fc0cbc007f021f001fc18dc007f021d001fc085c007f0285001fc0c04007f0321001fc1edc007f0765001fc1bc4007f0585001fc1654007f005b001fc1dc4007f00ed001fc00fc012f033f004bc1c2c012f00eb004bc1724012f05c5004bc0c24012f00e9004bc0044012f033d004bc0cec012f0703004bc1c44012f0607004bc052c012f04f5004bc044c012f02cf004bc167c012f06bd004bc1b0c012f06ed004bc16a4012f04ef004bc0454012f011f004bc0684012f02b3004bc0b7c012f04e7004bc0c5c012f028d004bc0ca4012f04df004bc198c012f018f004bc1c94012f0091004bc1a04012f0097026a400fe01da003f831b800fe0f6e003f8379800fe0672003f819b800fe0de2003f82c7800fe0b16003f83a3800fe007e009d80898027601d2009d809880276046a009d811b802760c26009d837c802760652009d818380276013a017b80a2805ee02fe017b8321805ee0e5e017b80cb805ee00660392804ec1d1c013b03e3004ec0e6c013b0189004ec026c013b009d0019404c601da013181c8804c6100a01318061800ca007f0637001fc1d1c007f00ed001fc0cd4007f06f3001fc0ce4007f0337001fc1bc4007f011b001fc0454007f0125001fc06e4007f01ef001fc00cc007f03a1001fc0e5c007f01a5001fc06b4007f00bf001fc00fc026300250098c04d40263013300f0403b60de600ed819b803b6018e00ed80698100200b706f3002dc0ce400b70055002dc1b1c00b70337002dc005c00b70281002dc1aac00b70669002dc087c00b70637002dc085c00b70301002dc005400b707b7002dc1bc400b7058f002dc162c00b70649002dc1aa400b7014b002dc172400b7033f002dc1d1c00b70131002dc03b400b7015d002dc038400b701df002dc0f3c00b7032d002dc051400b70235002dc0ca400b70643002dc065c00b70191002dc192c00b7005b0013403b6002e00ed8379803b6066e00ed819c803b6050200ed8334803b600aa00ed8363803b60d5600ed8354803b6002a00ed810b803b60c9200ed80a5803b60b9200ed819f803b6026200ed810f803b60c6e00ed83a3803b6060200ed83db803b60de200ed82c7803b60b1600ed8076805ee065a017b80a2805ee02d2017b8089805ee022a017b80d0805ee0ec2017b8321805ee0f92017b8194805ee046a03b480b4c1bcc02d3033700b4c034c02d300cf00b4c1f240785014b83b28052e0b0a014b82ca8052e0e22014b83038052e0b3e014b818e8052e0512014b81528052e059a02a28098c1bcc026303390098c087c026306370098c0044026303370098c03a4026302170098c0a04026303010098c1bc4026307470098c03b40263032d0098c0514026305e90098c0454026301130098c034c026300cf0098c1f24078500ed8379803b6067200ed810f803b60c6e00ed810b803b60e8e00ed8180803b6066e00ed8378803b6018200ed8357803b6084600ed81cd803b60c9600ed8069803b6023601128060c1bcc018303370060c0ce4018302850060c0a04018303210060c1edc018307650060c1c74018305870060c165c018306270060c0a64018306bd0060c1b64018305ff0060c0b14018305b30060c16d4018305b70060c0b6c0183077f0060c168c0565) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7583a3801d6066a0075800a801d60f6e007582cb801d60efa00758291801d60de60075819c801d6066e00758378801d60b2a00758351801d60a1200758178801d6022a0075808c801d60242007580f7801d60cc6007582f5801d60f3a0075809a801d60266007583a7801d60282007580a1801d601ce00758000801d6000e007582a3801d60a0a007582b2801d60b8a007582e8801d60a1600758094801d609ea007582a1801d60a2200758345801d609de0075829d801d60a2e00758347801d609ce0075828f801d60bc60075826f801d60cfe00758293801d609ae0075826e801d60a5a00758298801d6099e00758015801d60a7a007583d1801d6098e00758031801d60c52007583ad801d60cd6007580258173200d7003f0035c1bcc00d703390035c005c00d7021f0035c18dc00d702170035c0cdc00d702810035c0c0400d700150035c1edc00d706f10035c163c00d7058b0035c1c5c00d7006b003ac016c00eb008d003ac044c00eb0075004bc0684012f0097004ec0e44013b0235004ec1be4013b0329004ec190c0735009783798025e06720097819b8025e0de2009780898025e02420097808a8025e0236009783a38025e0f6e009780ad8025e0f0e009782f38025e00d2009780ef8025e006e009780a281d2a011b03010046c1bcc011b03370046c0ce4011b02810046c085c011b021f0046c016c011b06370046c1d1c011b02850046c1edc011b06f10046c163c011b05890046c032c011b) (ReplayFast.packedGroup 0 0x75831b801d60022))))
def a9 : List (Nat × Nat) := [(31,0x1e40e105e02d410a07f01f00c003a019), (42,0x3f01e40ba05c02d013c08503f813c07c039010007403200e), (45,0x7e03c819e0ba05c02d013c09004281fc09e03e018008003a019), (53,0x3c81c20cf05e02e810a07f01f00c003a019), (58,0x141079033c1700b404f024010a07f02780f8078030016808003a019), (96,0x3f41f00f507903c41c20cf05b828410a070), (118,0xf805b0214072019), (152,0xf805b02b013c09804281fc09e0320160074032011), (165,0x71c1fa0f2070833c134085), (180,0x1f00f005c0214072019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77d001bc148c006f0765001bc163c006f058d001bc162c006f0589001bc161c006f046b001bc00dc007f0101001fc040c007f00fd001fc03e4007f00ff001fc041c007f047d001fc11dc007f0393001fc0e5c007f0371001fc19ac007f038d001fc0e74007f0345001fc0d4c007f0771001fc131c007f0547001fc0e54007f04cf001fc1744007f002b001fc135c007f0543001fc1104007f04df001fc14ec007f0445001fc139c007f0449001fc13bc007f044d001fc13d4007f0453001fc1714007f066d001fc1c2c007f071b001fc039c007f0511001fc17e4007f0517001fc1d24007f051f001fc1dec007f0293001fc0a44007f0527001fc1234007f052d001fc14c4007f053d001fc1824007f0497001fc1264007f0495001fc124c007f0491001fc1e7c007f048b001fc121c007f0483001fc11ec007f0473001fc11bc007f0469001fc1194007f045f001fc1184007f0457001fc116c007f044f001fc112c007f0447001fc10fc007f043b001fc10f4007f0437001fc10e4007f0435001fc004c007f000f001fc00440d8900378379800de06720037800b800de043e0037831b800de043a0037810b800de066e00378140800de06020037800a800de0f6e00378317800de0b8e0037827b800de09e200378274800de09c20037826c800de09a200378264800de05e2003782c7800de0b16003782c4800de0b0e003782c2800de0b2e0037801b800fe0eb2003f81a9800fe0952003f81a8800fe06aa003f81a0800fe098e003f8265800fe097e003f8252800fe099e003f8269800fe0986003f826b800fe0976003f826f800fe0966003f8273800fe095a003f8277800fe094e003f827a800fe0946003f82e2800fe0cda003f8385800fe01ce003f8387800fe0e8e003f838c800fe00de003f8366800fe0f66003f82f6800fe06ae003f8391800fe0b66003f8113808aa006f06f3001bc0ce4006f0017001bc087c006f0637001bc085c006f0337001bc0a04006f0301001bc0054006f07b7001bc165c006f077d001bc148c006f062f001bc171c006f04f7001bc13c4006f04e9001bc1384006f04d9001bc1344006f04c9001bc1bc4006f02f1001bc163c006f058b001bc1624006f0587001bc1614006f0037001fc0e0c007f0695001fc12bc007f0343001fc0dcc007f0547001fc131c007f04cb001fc1294007f04bf001fc1744007f04cf001fc134c007f04c3001fc150c007f04d7001fc12ec007f053b001fc137c007f04b5001fc139c007f04ab001fc13bc007f04a7001fc13d4007f04a3001fc1714007f066d001fc1c2c007f00e7001fc1444007f068b001fc1d1c007f0517001fc1a3c007f051f001fc149c007f052d001fc14c4007f053d001fc1e84007f0789001fc1d84007f05ed001fc0dd4007f0723001fc16cc007f02270115400de0de60037819c800de002e0037810f800de0c6e0037810b800de06020037800a800de066e00378378800de0b260037801f800de00d60037838d800de0e4e003782e2800de09fa0037827a800de002600378277800de09ce0037826f800de0cfe0037826b800de09ba00378267800de01ca00378065800de005600378263800de022600378335800de02320037801b8012e00c6004b802581ce200d7003f0035c1bcc00d703390035c005c00d7021f0035c085c00d703370035c0a1400d702810035c0c0400d706f10035c1c7400d705850035c165400d7006b003dc0c4c00f7007b0041c0ccc010700830046c0cfc011b070b0046c03ac011b05c90046c1714011b00e90046c1c44011b06070046c052c011b04f50046c0b3c011b059f0046c16a4011b04ef0046c0b84011b02df0046c139c011b032f0046c16f4011b067f0046c098c011b04dd0046c0c34011b00cb0046c00ac011b01130046c048c01690083800b8020e0602008383798020e066e0083819c8020e05020083810b8020e043e0083801f8020e00d60083803d8020e0c6e008380468020e012e008380418026e01ca009b837c8026e07e2009b80a28038a012f0637004bc1bcc012f0339004bc0cdc012f06f1004bc044c012f00750027402360de6008d819c80236043e008d831b80236042e008d83a380236066e008d8142802360502008d83db802360de2008d82c7802360b12008d806580236018e008d806980236019e008d81dc8023607d6008d81f9802360456008d8114802360dce008d8181802360442008d81928023607e2008d81ef8023602fe008d83de80236033a0098803dc18dc00f70015003dc1d9400f706f3003dc0ce400f70337003dc1bc400f70585003dc165400f701bb003dc01ec011b033f0046c1c2c011b00eb0046c1724011b05c50046c0044011b07110046c181c011b04f50046c167c011b04ef0046c0c74011b02890046c0b5c011b04e70046c19fc011b04dd0046c032c011b002b0046c044c011b01190046c1a6c011b00630046c0c7c011b02fb0151401ee0376007b831b801ee0f6e007b8379801ee066e007b82c7801ee0b16007b82c4801ee011a007b8027801ee0196007b8069801ee019e007b81e5801ee0772007b81f9801ee046a007b8114801ee056e07c48027c1d1c009f07b70027c1bcc009f03390027c0cdc009f06f10027c163c009f058b0027c044c009f01210027c00dc009f03910027c08dc009f06130027c0c1c009f03930027c0624013500378379800de06720037819b800de0de200378089800de03de0037808d800de0e8e0037819a800de02b6003782f3800de00d200378027800de006e007b83cc801ee00f6009780c28078a011b06370046c1d1c011b01bb0046c1edc011b062f0046c171c011b04f70046c13c4011b04e90046c1bcc011b03390046c0cdc011b06f10046c163c011b05890046c01d4011b01130046c032c011b00c70046c034c011b00cf0046c0fd4011b04dd0046c0ee4011b03eb0046c0fcc011b04e30046c08ac011b02290046c0adc011b06810046c0c0c011b02210046c0fc4011b04d50046c05fc011b06a10046c06740131) (ReplayFast.packedGroup 3 0x21d0016c087c005b07b70016c18dc005b00370016c028c005b009f0016c0284005b075d0016c1d64005b00150016c1a54005b00eb0016c0294005b02170016c00b4007f06c7001fc06cc007f07c9001fc1be4007f00c10098400b6002a002d8379800b60672002d800b800b6043e002d83db800b60c6e002d819b800b6006e002d8051800b6013e002d8140800b60142002d83ae800b60d2a002d8075800b6014a002d8084800b6020a002d8142800b600f2002d80b0800b2006f06f3001bc0ce4006f0337001bc1bc4006f0017001bc0a14006f04a1001bc173c006f049f001bc1274006f049b001bc087c006f0637001bc0874006f0217001bc0a04006f0335001bc0054006f07b7001bc165c006f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3f82e2800fe0bda003f827a800fe0cf6003f8277800fe09ae003f82738137a005b06f30016c0cdc005b03390016c005c005b02810016c1aac005b030d0016c19a4005b) (ReplayFast.packedGroup 0 0x3f83db800fe0b1e003f82c5800fe0b0e003f82cb800fe0cb2003f838d800fe0b66))))
def a10 : List (Nat × Nat) := [(22,0x3c81c20cf05e02d410a07f), (27,0x1e40e105e02140fe030), (31,0xf206702f010a02c), (39,0x7902f017609e04281fc09e03e01e00e006002c0100074032011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23838e8008e0b0e002382c28008e0b2a002382cb8008e05f200238011800d605fe0035801a8010602060041807e8010601ea004183f5801060f56004183c18010603ee004182fc8010605ee004180fe8010604260041811c801060b3e00418110801060b52004181de80106056200418003801060636004182f58010600920044801ac008c006b02ff001ac1edc006b06f3001ac0cdc006b0339001ac005c006b027d001ac1cec006b0665001ac0044006b0077001ac0994006b0271001ac0bd4006b0315001ac0054006b0765001ac1bc4006b071d001ac00d4008301130020c033c008300510020c05140083017f0020c01ac008302f30020c1cac008302130020c1f34008302fb0020c0644008301950020c018c0083004102f5401ae065a006b83db801ae0e76006b8332801ae002a006b82f4801ae0322006b83e6801ae0f06078e8028c1bcc00a303370028c0ce400a306f10028c1edc00a300170028c09f400a3073b0028c199400a300770028c0c5400a300350028c044c00a300cf0028c031c00a300230028c0be400a300110028c099400a302710028c09ec00a303350028c163c00a305890028c161c00a305970028c00dc00a304250028c101c00a3041f0028c0efc00a301690028c0fec00a301bf0028c151c00a3022b0028c08a400a302270028c0c0c00a302210028c0c9400a305b30028c0f8c00a307e70028c1d9c00a3008b0028c014400d700dd006b400de05fe0037800b800de0de60037819c800de04da00378132800de04e20037819b800de04fa0037839d800de04fe0037818a800de06420037800a800de0f6e003783b2800de0de20037838e800de0b0e003782cb800de0c4e0037814c800de0586003782fa800de055e00378162800de063e0037831d800de0652003782cc800de0b5200378361800de04260037815b800de03ee003781e2800de077a003781db800de037e00378045800de0396003780ea80242006b0023001ac1edc006b06f3001ac0cdc006b0339001ac005c006b027d001ac1cec006b0665001ac0044006b0077001ac0bd4006b0765001ac1c74006b0115001ac0464006b011f001ac0684006b01ef001ac17ac006b0001001ac001c006b002d001ac0514006b07cd001ac17a4006b02f30395400b6002e002d8379800b60672002d8136800b604ca002d8138800b6061e002d83db800b6066e002d813e800b60e76002d8332800b604fe002d818a800b60cb6002d8281800b60cee002d828e800b60b2e002d83be800b60a46002d8292800b60a56002d8378800b6005a00358212800d6080e0035837d800d6037e0035829b800d60a720035829781a7a005b07b70016c1cec005b06650016c0044005b06f30016c0cdc005b00770016c0c84005b00150016c1df4005b07650016c0bc4005b058f0016c161c005b05970016c189c005b02990016c0abc005b02c50016c0c7c005b03290016c017c005b07330016c0244005b008f0016c156c005b05570016c01fc005b008102e64008e05f2002383798008e066e002383db8008e06720023800b8008e04fa0023839d8008e0cca0023803b8008e04ca002381388008e04f60023818a8008e0de2002382c78008e0b12002380838008e0e8e00238011800b60226002d8063800b601a6002d8067800b6005a003581cc800d6071e003581cb800d6074200358115800d604520035815b800d60442003581cd800d60726003583ca800d6028a003580458199a005b07b70016c1bcc005b03370016c0ce4005b00170016c09f4005b073b0016c1994005b07470016c0994005b01070016c0044005b00770016c09c4005b015b0016c0084005b01450016c17a4005b006f0016c0644005b07930016c1a84081d002180ad800860f6e0021837980086066e0021819c80086002e0021813e800860e7600218332800860e8e0021813280086020e0021803b8008604e20021813f800860042002d8212800b6080e002d80df800b60f26002d80f38201a004306f30010c0cdc004307b70010c1cec004306650010c01dc004303210010c0054004307650010c161c004305970010c189c004302990010c0b0c004305f50010c0abc0043031f0010c18ec004305990010c1b0c004302b70010c0ef4004307910010c01cc0c390017800a8005e0f6e001783178005e0b8e0017827b8005e09e2001782748005e09c2001783798005e06720017819b8005e0b1e001782c48005e0b0e001782cb8005e002e002181808008605020021814280086042e0021810f80086043a0021831b80086006e0021808280086021a002180528008601460021804f80086014200218075800860eba0021834a800860cd6002183ac8008602b60021801f80086005a00218010800d6036600358115800d6045200358113800d6060600358025800d60b660035826b800d609b600358193800d609be0035826a800d609ce00358275800d6044200358277800d609ca00358019800d609ea0035801a801ae0186006b82e2801ae017a006b80d481db2004306f30010c0cdc004300a10010c00fc004300eb0010c1d1c0043009f0010c028c004300a50010c1edc0043062f0010c171c004304f70010c13c4004304e90010c1384004303390010c1c740043058f0010c1624004305870010c1614004305930010c165c004300790010c189c004302990010c0b0c004302c50010c0ca40043004b0010c135c004304db0010c137c004304e30010c1354004304e70010c1374004304f30010c00ac004300210035c13b400d706130035c0ed400d702bf0035c08ac00d705bb0035c16f400d702210035c098c00c3030d011f400860de60021819c80086066e00218086800860212002180828008606420021800a800860eca002183c980086009a002180388008600e6002180308008600c60021818f800860042006b8159801ae063600428025c1edc0097058f0025c162c009705890025c161c009705970025c133c0097067b0025c1a14009705ed0025c1314009705b30025c089c0455) (ReplayFast.packedGroup 3 0x41813f80106062a0041819080106002a004183b2801060de2004182c8801060b0e004182c9801060b2e004183138010605320041816180106058a004182fa80106055e004181928010606520041818f80106057e004182d6801060572004181508010606da004183fb8010606c2004180e58010603a2061c801ac1d1c006b06f3001ac0cdc006b0077001ac0cd4006b0339001ac1bc4006b011b001ac0454006b01ef001ac198c006b079d001ac04d4006b0133001ac151c006b01e3001ac0784006b07ff001ac1ff4006b057300344008e0f6e002383798008e066e0023819c8008e002e0023813e8008e0e76002383328008e00220023803b8008e04ca0023817a8008e04fe002381908008e0eca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b839d801ae04fe006b83b2801ae00a2006b814c801ae0082006b82fa801ae06a6006b815080e8200a306f30028c0cdc00a303390028c09f400a3027b0028c163400a305890028c0d9400a304230028c0a8404050041837980106066e004183db8010606720041800b8010604fa0041839d801060cca0041803b8010604da004181328010604e2) (ReplayFast.packedGroup 0 0x1ae0de6006b819b801ae0672006b800b801ae04fa))))
def a11 : List (Nat × Nat) := [(11,0xf207082f010a07f), (16,0xf207082d413c09804281fc0e004f014007c03a00c), (17,0x1e40e105a82140fe04f01800b403a019), (22,0x17e09604702200f207082d410a07f038013c07c03001680a003a006), (26,0x2820fc079033c17409e04281fc09e03e01800b403a011), (27,0xf2078838416a09f04c02140fe07001800b405000c), (32,0x7903c41c20b505402140fe07000f807403000c), (37,0x2fc03c81d20bc05c0214058028), (40,0x3c01c20bd04281e00e0018), (48,0x1e40b605a02cc144092), (53,0x79038416a0a804f02140fe078038007403000c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x582c4800160b0a000582ca800160b2e0005800880016000a0021819f800860e16002182e4800860b8a0021819d800860e0600218303800860d6e0021827a800860b3e00218277800860d0e0021818e8008609ce00218276800860f4a0021826f8008601ea002180df800860a6e0021826b800860a7e0021826780086098e002180108008e0eb2002381018008e040a002381508008e0b96002383ed8008e0486002381868008e0d52002380fc8008e0cd6002380268008e01b2002380938008e033e002380eb8008e02260023800d8008e01a207cc8010c1c2c004305c50010c13d4004304ef0010c139c004304df0010c135c004304cf0010c1a140043033f0010c17240043033b0010c1c0c004305950010c1614004306f30010c0cdc004303390010c005c0043027d0010c1cec004306070010c167c0043031d0010c1e94004305370010c14fc004306810010c09c4004306b70010c0994004306870010c13b4004301bf0010c03d4004306830010c09b40043027f0010c09ec004303150010c1edc004306f10010c163c004305890010c0084004701130011c031c004700d30011c033c004704e50011c1f6c004704c50011c1c8c004706e30011c08ac004703250011c1bec004702210011c05dc004704d50011c06040047008b0011c1efc0047019b0048400860f6e0021839d800860cca00218190800860eca002183798008606720021819b800860de2002182c3800860b2e0021808a80086023e002180ec800860036002180bb800860122002180e58008601160021818f8008609aa00218157800860bf20021818b81c920037073b000dc0c84003707b7000dc1d94003706f3000dc0ce400370337000dc1bc400370587000dc165c003706fb000dc189c00370299000dc0b14003702af000dc0ca40037031f00e540016002e000583798001606720005813280016066e0005813e800160046000580028006e01ea001b80838006e0fd6001b83d58006e06c2001b80fc81e0a000b00230002c1edc000b06f30002c0cdc000b03390002c005c000b027d0002c1cec000b06650002c0044000b00770002c0994000b02710002c0c3c000b027b0002c0c54000b06f10002c163c000b058d0002c1624000b05950002c165c000b00210002c001400370113000dc006c005b002d001bc080c006f0205001bc0a84006f01f9001bc172c006f06a90121400d60de60035819b800d601a20035806281002005b01450016c0cd4005b06f30016c0cdc005b036d0016c1fdc005b06a10016c05dc005b01910016c1bf4005b05f303314006e0de6001b819b8006e0672001b800b8006e04fa001b813d8006e0b1a001b82c48006e005a001b800d800d606ca003581df800d604060035815081f22003706f3000dc0cdc00370339000dc005c0037027d000dc1cec0037027f000dc09ec003707b7000dc1d9400370591000dc163400370589000dc161c00370597000dc189c00370299000dc00dc003702c3000dc17d40037001b001ac0814006b02a1001ac0c94006b07e9001ac1f5c006b05ad015c400b605fe002d800b800b60de6002d819c800b604da002d8132800b604e2002d819b800b604fa002d839d800b604fe002d818a800b60642002d800a800b60f6e002d83b2800b60de2002d838e800b60b22002d82c3800b60b26002d82cb800b6060a002d8068800b600a2002d8313800b60532002d8161800b6058a002d82fa800b6055e002d8192800b60652002d818f800b60c76002d815f800b60b52002d82d6800b60426002d815c800b603ee002d8150800b606b6002d81b6800b60fee002d81b0800b60116002d80e5800b603aa00908002c008c000b00170002c1bcc000b03390002c09c4000b030f0002c1edc000b03370002c09f4000b073b0002c1994000b027b0002c1634000b05890002c0454000b01190002c047c000b01a10002c07bc000b00350002c0014005b002d0020c1a84008307cd0020c081406d90005837980016066e000583db8001606720005813e800160e76000583328001600ee0005817a8001600220005808a800160bd60005808c8001604fe00058190800160efa000583b2800160d4600058178800160b1a000582a980016000a0041834e80106062e004180a080106055e004182b280106063e0041809680106005e069a801ac1bcc006b0337001ac1edc006b0339001ac005c006b027d001ac1cec006b0665001ac01dc006b02f5001ac0044006b0115001ac17ac006b01a1001ac008c006b0271001ac09ec006b06f1001ac1634006b0589001ac000c006b00350020c1a84008307bd0020c0db40083016d0020c080c008302a10217400d603de00358010800d600460035800b800d60de60035819c800d604da00358132800d604e200358187800d6066e0035813f800d604fa0035813d800d6062a0035819a800d60de200358018800d6084a00358203800d6010e00358028800d6037e003580d2817920063011f0018c0464006307b70018c1cec006306650018c0044006306f30018c0cdc006300770018c0c84006300150018c1d94006306a30018c0bc40063058d0018c161c006305970018c189c006302990018c0b14006302af0018c0ca40063031f0018c0244006307330018c017c0063069b0018c155c0063055b0018c00bc0063003102e6400860046002183db800860de60021819b8008606720021800b8008604fa0021839d800860cca002180088008600ee002181328008604e20021813d80086062a00218378800860b1a002182c480086006a002180898008600e200218035800860042004181a980106071e0041810280106021607e88010c1bcc004303370010c0ce4004300170010c09f40043027b0010c1634004305890010c0084008302050020c042c008307e90020c0104077d006b8379801ae066e006b8182801ae01a2006a8038c1d1c00e300110038c1bcc00e303370038c01dc00e301450038c17a400e3006f0038c064400e306a10038c103c00e303a30038c01340c95) (ReplayFast.packedGroup 3 0x5470010c03d4004301bf0010c135c004304c70010c1304004305d10010c137c004304b90010c150c004304e70010c12c40043053b0010c13bc004304ab0010c13d4004304a70010c1714004304a30010c19b40043070b0010c039c004306cf0010c14440043068b0010c145c0043068f0010c147c004305d90010c149c0043052d0010c14c4004305370010c14f4004306090010c1e84004301e30010c1b04004307b30010c07d4004303590010c0ed40043001b0010c080c004302a10010c0cb40f910005837980016066e000583db8001606720005800b8001604fa0005839d800160cca0005803b8001604ca0005813880016061e0005813f8001604f60005818a800160de2000582c7800160b1a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x27f0002c09ec000b03150002c0cd4000b05970002c1df4000b05230002c18bc000b05c70002c13dc000b04f10002c13a4000b04e10002c1364000b06f10002c0bc4000b058d0002c1624000b05870002c1614000b00770002c0014004303db0010c1334004303a70010c0d1c004303d50010c0f3c0043067b0010c134c004304bf0010c12940043) (ReplayFast.packedGroup 1 0xb00170002c1bcc000b03390002c09b4000b02650002c09c4000b07b70002c0cdc000b027d0002c1cec000b06650002c0bd4000b))))
def a12 : List (Nat × Nat) := [(2,0x3c81c20b504281fc06001d), (13,0x3a085f02000fc079038414008503e81e80e003c), (24,0xa084001e40f107082b014008503800f00680300168074030006), (26,0xf805b0214072029)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2028001c0084000706f30001c0cdc000707b70001c0ce4000700170001c09f40007073b0001c1994000700770001c00140007027f0001c09ec000703150001c1bc40007058d0001c1624000701130001c046c000701150001c0464000700030016c0034005b002d0018c02a4006303650018c0efc006302030018c0a840f91002d8379800b60672002d8135800b6066e002d83db800b604fa002d839d800b60cca002d803b800b604fe002d813d800b60642002d800a800b60eca002d82c3800b60b2e002d83a3800b60cc6002d818b800b60266002d8157800b6015a002d83c8800b605ba002d83e4800b60c4e02c48006c1bcc001b03370006c1edc001b03390006c09f4001b073b0006c1994001b00770006c0bd4001b00110006c17ac001b03090006c09fc001b03150006c0c84001b00150006c1df4001b07650006c1a8c001b02f10006c1624001b02790006c0c4c001b002d0006c0bfc001b01e90006c0bcc001b077b0006c198c001b02af0006c0504001b01430006c0c7c001b063b0006c16a4001b05650006c017c001b031d0006c04ac001b012f0006c156c001b000d0018c154400b1002d8379800b6066e002d83db800b60672002d813e800b60e76002d8332800b600ee002d817a800b60022002d82f5800b604fe002d818a800b60642002d800a800b60efa002d83b2800b60d46002d8178800b60b12002d83a3800b60cc6002d818b800b60266002d80a0800b60286002d8157800b60aca002d818f800b60c76002d82d4800b60256002d8097800b600be002d818e800b6001a002d82ad800b60aa2002d82aa800b600d200588001c1c74000704850001c1edc0007046b0001c1bcc000703370001c0ce4000700170001c09f40007073b0001c1994000700770001c11440007058b0001c0044000704390001c10f40007043f0001c110c000704490001c1134000704590001c117c000704650001c11a40007046f0001c11cc0007027b0001c11dc0007047b0001c11fc000704890001c122c000702f50001c1bc4000703150001c044c000701150001c17ac0007011f0001c0084000703090001c00140007027f0001c1284000705cf0001c127c0007049d0001c126c000707650001c000c005b002d0018c0ccc0063026b0018c1fbc0063048f0018c00c4006f06e5001bc17f4006f0139001bc04ec006f0137001bc17ec006f05f70246400c606120031801880fc2005b00210016c0c24005b00050016c1edc005b06f30016c0cdc005b03390016c005c005b027d0016c1cec005b06650016c09fc005b03150016c0054005b02790016c00b4006f02f3001bc07a40e8d002d8379800b6066e002d83db800b60672002d813e800b60e76002d8332800b600ee002d817a800b60022002d808a800b60bd6002d8005800b603de002d808f800b60232002d813f800b6062a002d819a800b60642002d800a800b60b2e002d83be800b60a46002d83b2800b60de2002d82ca800b60d46002d8284800b605e2002d82c6800b60cc6002d818b800b6026a002d8099800b60e9e002d80a0800b6055e002d80f1800b603c2002d8282800b60aca002d818f800b60c76002d8285800b6025a002d802f800b60d36002d818e800b60ab6002d834b800b6005e002d80d3800b60dca002d80de81f62004306f30010c0cdc004307b70010c0ce4004300170010c09f40043073b0010c1994004300770010c00140043027b0010c0c54004306f10010c163c004305890010c0084005b017f0016c00b4006f0113001bc032c006f00c7001bc033c006f03b9001bc0fac006f022b001bc08a4006f0221001bc0c0c006f0325001bc1c24006f03df001bc1ef4006f019d004c400b60f6e002d839d800b60cca002d80a2800b6065a002d8008800b60de6002d819b800b600ee002d817a800b60eca002d819c800b60de2002d838e800b6022a002d80d0800b600ea002d82f5800b6004e002d83de800b60c86002d8003800b605e6002d8384800b60f72072a8010c0014004306f30010c0cdc004303390010c005c0043027d0010c1cec0043027f0010c1edc004305870010c165c004300210016c032c005b00d30016c033c005b03f10016c0ee4005b03f30016c189c005b02990016c0adc0585002183db800860de60021819b8008606720021800b8008604fa0021839d800860cca002180088008600ee002180028008605ea0021813f8008604f60021818a80086002a002183b2800860de20021838e8008602260021808a8008602320021808e8008600ea002182f58008605fe00218003800860042002d8011800b607e2002d81df800b60056002d83e4800b600c6002d8056800b605f6002d83bd8084a0047073b0011c1edc004706e70042400860612002183db800860de60021819b8008606720021813e800860e76002183328008604fe0021818a8008606420021800a800860eca0021838e8008604f2002180f4800860ef60021815780086063e0021831d800860b520021834d800860b3200218396800860056002183f480ee2000b07b70002c1bcc000b03370002c0ce4000b00170002c09f4000b073b0002c1994000b027f0002c0c54000b03350002c0054000b05970002c1df4000b05230002c18bc000b05c70002c13dc000b04f10002c13a4000b04e10002c1364000b04d10002c1324000b06f10002c0bc4000b05870002c1614000b02710002c0994000b026d0002c0014004303830010c1a54004304af0010c0d0c004303730010c0ddc004303890010c0dfc004305470010c131c004304a50010c12fc004300f50010c06fc004305d10010c133c004304c30010c150c004304d70010c12ec0043053b0010c137c004304b50010c139c004304ab0010c13bc004304a70010c13d4004304a30010c17140043066d0010c1c2c004300e70010c14440043068b0010c1b3c004305170010c1a3c0043051f0010c1764004305270010c14b4004305310010c14dc0043053d0010c1824004307af0010c078c004306a10010c07d40035) (ReplayFast.packedGroup 3 0x765001bc11dc006f0113001bc11ec006f0115001bc11fc006f0663001bc1224006f0139001bc04ec006f05f3001bc122c006f05f7001bc123c006f05fb02464000e0042000380028000e0de60003819b8000e06720003800b8000e04fa0003813d8000e0b1a000382c48000e000600378016800de006200378101800de040a00378150800de0216003783f4800de07720037806680f0a0063062f0018c171c006304f70018c13c4006304e90018c1384006304d90018c1344006306f30018c0ce4006303370018c1d640063035d0018c0d94006304cb0018c0334006306e301b5400b60de6002d819b800b60672002d813e800b604f6002d82c6800b60b12002d8401800b60192002d81ae800b60542))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x46b001bc1bcc006f0337001bc0ce4006f027d001bc1cec006f0665001bc01dc006f0451001bc162c006f0011001bc10e4006f043d001bc10fc006f0443001bc1124006f044d001bc1164006f045f001bc1194006f0469001bc11bc006f0473001bc1bc4006f027f001bc1284006f05cf001bc127c006f049d001bc126c006f027b001bc0c54006f) (ReplayFast.packedGroup 0 0x1bc1c74006f0485001bc1edc006f))))
def a13 : List (Nat × Nat) := [(1,0x1e40e104281fc0e004f01f00c005a01d), (2,0x1e40e105a82140fe030), (6,0x8f04702200fc079038417a0b4042813c07c03001680a003a018), (16,0x1e40e104281fc09e03e01800b403a019), (17,0x4a023810007e83c81e20e105a028013e08501e00e0060019), (22,0x38417a0b404280e4052018), (24,0x2d013008503800e4050018), (27,0x17a085037014009e03e01c00c005a01d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5183a3801460746005180b68014603460051833180146036201aa8010c1bcc004303370010c03fc004300f90010c03d4004300fd0010c0ce4004300170010c09f40043027b0010c0c54004300150010c0144004302790010c008400e303050038c016400e301570035401460de60051819b8014606720051813e801460e760051813f8014604f60051813580146080e005181b080146021606bc8010c1bcc004303370010c03fc004300fd0010c0ce4004300170010c09f40043073b0010c09fc0043027b0010c0c54004300150010c09e4004300210028c055c00a301e90028c07dc06b50021839d800860f6e002182c8800860b1a002182c4800860b0e002182c9800860b2e002181cd8008606a600218313800860532002181618008604060021815080086058a0021819280086057200218194800860b5a02be800cc1bcc00330337000cc000c003300f5000cc0ce400330103000cc0014003307b7000cc005c0033027d000cc1cec00330665000cc09ec0033058f000cc1624003300190010c008400a300070028c014400e3026b0038c0ef400e307eb0038c1eac00e302210115401460de60051819b8014606720051800b8014604f6005180018014601fa0051807c8014601fe005183db8014604fa0051839d801460cca005180028014602060051807a8014600320051801080146000e0051802c80146028a005181848014604fe0051818a80146002a0051813c8014603d2005181798014603ee005183318014607ce005180c881a82004307b70010c1bcc004303370010c0ce40043027d0010c1cec004306650010c0044004300770010c0bd4004305eb0010c008400a301910028c00ac00a306a10028c0fb400a3026b01fa4006605f20019837980066066e001980018006601fe0019807c8006601ea0019807e8006606720019808180066061200198002800660f6e0019800b8006604fa0019839d800660cca0019813f8006604f6001980288006600560019801080066000e0019802c8006600d60019813580066003204068035c1bcc00d703370035c0ce400d7027d0035c1cec00d7027f0035c0c5400d703210035c005400d707b70035c1d9400d702790035c07a400d701f70035c1dec00d702950035c0f8c00d703b70035c17d400d702af0035c0b0c00d702b70035c18ec00d705990361401660f6e005982c7801660b12005981c7801660726005981cb801660442022a8010c1edc004306f30010c0cdc004303390010c09f40043073b0010c1994004300110010c01dc004302f50010c17ac004300490010c019400410051837980146066e0051807f8014601ea0051807e80146000a0051819c80146002e0051813e801460e760051813f8014607e2005181ca8014607da005181ef801460032005180fb807a2004302f90010c1bcc004303370010c1edc004303390010c09f40043073b0010c1994004300770010c09fc004303210010c1d94004300430010c1a6c0043031b0010c0c7c0561000d839d80036072a000d81ef8003603ee01e88001c0c24000706f30001c0cdc000707b70001c0ce4000700170001c09f40007073b0001c1994000700770001c00140007027f0001c09ec000703150001c1bc40007071d0001c1634000705890001c1614000705950001c000c001b033f0006c1c2c001b05c90006c1714001b033b0006c1c0c001b06070006c13d4001b059f0006c13bc001b031d0006c139c001b07a50006c137c001b067f0006c14dc001b04d70006c1a04001b04dd0006c14fc001b04cf0006c131c001b06850006c0034004300210028c1d6400a302030028c081400a302a10028c1f6c00a300cd0028c044c00a3011d0028c068400a307cd0028c0c1400a3016d0028c1c1c00a307050028c1efc00a303070028c022400a3032b0028c060400a303030028c08f409a900218388800860de60021819b8008606720021813e800860e76002182ca800860b0a00218303800860b3e0021814480086063a002183db800860cca002180088008606120021803b80086062a0021800a800860eca00218378800860196002180158008602260021808c800860d360021803180086063e0021817d800860546002180a58008605ae02788006c0cec001b07030006c1654001b05850006c1bcc001b03370006c0ce4001b027d0006c1cec001b06070006c167c001b031d0006c1e94001b05370006c14fc001b07b70006c1994001b00110006c01dc001b027f0006c0c84001b07650006c161c001b05970006c1bb4001b06fb0006c1adc001b06270006c0a64001b02c50006c0abc001b03290006c0c7c001b07290006c032c001b002d0006c0334001b06e303ed4000e0f6e000383798000e066e0003819c8000e002e0003813e8000e0e76000383328000e00220003803b8000e000a0003817a8000e04f60003818a8000e0642000383788000e0b1e000382c68000e0b12000380108000e0006000d80a28003602fe000d801b80036005a000d8006801460666005181358014600a200598013801660322005983de801660f9a0059819280166040a0059811480d5a00a307b70028c1cec00a306650028c004400a303090028c1bcc00a303370028c01dc00a300150028c1df400a307650028c1c7400a306a30028c0bc400a3058f0028c161c00a305970028c0bcc00a3001d0028c1d1c00a307090028c007c00a3072b0028c084c00a305f90028c1f3400a302fb0028c058c00a3023b0028c065400a3019b0028c017c00a300630028c0c7400a305a90028c0c1c00a300910028c024c00a301790028c157c00a300b10028c053400a3014f003f40036002e000d8002800360042000d83db800360de6000d819b800360672000d813e800360e76000d8332800360006000d80a28003602fe000d801b80036005a000d802080036032e000d80c880036032a000c8020c1edc008306f30020c0cdc008303390020c09f40083073b0020c19940083027b0020c1634008305890020c1a84008307cd0020c081406d9) (ReplayFast.packedGroup 3 0xd8008800360612000d803b80036000a000d817a8003604fe000d813d800360032000d801080036028a000d80288003604d6000d80068010600820071802c801c60322007180f4801c605e600268028c1bcc00a303370028c03d400a303390028c09f400a3027b0028c163400a305890028c0d8400a301070028c1fac00a301f90102400360f6e000d837980036066e000d819c80036002e000d813e800360e76000d833280036000a000d8184800360006000d800c800360042000d80a28003601fe000d807e800360206000d80088003604fe000d813d80036062a000d800a800360de2000d82c6800360b12000d813c800360166000d8006801460406005181508014602ae0051818d801460742))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3390001c005c0007027d0001c1cec000700030006c00340033033f000cc1c2c003305c9000cc171400330711000cc13d4003304ef000cc1a1c003304e7000cc137c003304d7000cc1a04003304cf000cc131c0051000d837980036066e000d80018003601fe000d807c8003601fa000d83db800360672000d800b8003604fa000d839d800360cca) (ReplayFast.packedGroup 0 0x706f30001c0cdc0007))))
def a14 : List (Nat × Nat) := [(1,0x3c81c208503f80c005a01d), (40,0x17a0ba04281fc07e018), (44,0x2e013c08501b00b805001e), (53,0xfc079038417a0b4056027c130085038013c05c028)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb83ce8002e0016001381968004e0f7a001383218004e02de001380b58004e02da001383d88004e0b8a0013827a8004e09de001382738004e09be0013826b8004e099e0013833d8004e098e001382668004e0eb2001381338004e04ea001381018004e0542001383f68004e0762001380ba8004e02e2001382b28004e02ce05768005c0004001700030005c1bcc001703370005c0ce4001700170005c09f40017073b0005c09fc0017027b0005c002c002702750009c0f4c002703590009c042c0d79000b83798002e0672000b819b8002e0de2000b83db8002e002e000b813e8002e0e76000b83328002e00ee000b818a8002e000a000b80008002e005a000b80898002e03b2000b80018002e04fe000b813d8002e0642000b83b28002e0b1a000b82c48002e0b0e000b82cb8002e0016001381338004e0796001381ed8004e07a6001381ac8004e0c4e0013814c8004e058a001381018004e0542001381578004e0652001381ec8004e063e001380d180722001706f30005c0ce4001703370005c1bc4001707b70005c005c0017027d0005c1cec001706650005c01dc001703150005c0014001700010005c00b4001701130005c07bc0017079d0005c151c001701d90005c09fc001703350005c196c001705030005c19dc0017051d0005c165c0017077d0005c148c001705250005c14ac0017066f0005c143c001707ed0005c002c0027000d0009c006c002705370009c14e40027052d0009c14bc002705270009c18240027051f0009c078c002705170009c14640027051302ec400360de6000d819b800360672000d813e8003604f6000d82c6800360b12000d83fb800360ffe000d81028003603f201508005c1bcc001703370005c1edc001703390005c005c0017027d0005c1cec001706650005c01dc001703150005c0014001707ed0005c1bc4001700010005c00b4001701130005c07bc0017079d0005c151c001701d90005c04540017011b0005c0bd40017027f0005c165c0017077d0005c148c001705950005c1a8c001705090005c1644001705930005c1d1c001700090005c17a4001700250005c004c0017000b0006c13f4001b04f90006c1a34001b067d0006c13ec001b04ff0006c1714001b05050006c13d4001b050b0006c1a1c001b05110006c13b4001b05170006c06fc001b051f0006c006c001b05270006c14dc0a590009819a800260de60009819c80026066e0009837880026026a000980998002603c6000980f0800260ffe000983fe800260ae600688000c000c000300050000c1edc000306f30000c0cdc000303390000c005c0003027d0000c1cec000306650000c09ec0003058f0000c16240003000d0000c00240003017f0000c0004003300cb000cc031c003303b9000cc0fac0033022b000cc08a400330303000cc088400330325000cc1c24003303df000cc1f040033019d004c400060f6e0001837980006066e0001819c8000604fa0001839d800060cca000180a28000600ee0001818a800060eca00018378800060e3a00018089800060002001980d08006605e6001983a3800660f9a072a8004c0be4001306f30004c0cdc001307b70004c0ce40013027d0004c1cec001306650004c01dc0013027f0004c0c54001306f10004c204c00130009000cc044c00330001000cc04640033011d000cc1d1c0033001f000cc00640043006b0010c008c07a5000983db800260de60009819b800260b0e000982cb800260196000980698002607e2000981dc8002607e6000983138002605320009815b80b0a000306f30000c0cdc000307b70000c0ce40003027d0000c1cec000306650000c01dc000302f50000c0c540003077d0000c1bc4000305950000c1a8c000305090000c0bc4000305910000c164c000301130000c0454000301230000c17a4000300250000c004c0003000f0000c0024000300010010c13f4004304f90010c15940043068d0010c19f4004304fb0010c04a4004304ff0010c1714004305050010c13d40043050b0010c13bc004305110010c1a2c004304e70010c1a3c0043067f0010c178c004304dd0010c17340043002b0010c157c00430563005b400660f6e0019839d800660cca0019817a800660eca0019838e8006605e600198384800660e560019832680066045e07d68006c1c74001b04850006c1bcc001b03370006c0ce4001b00170006c09f4001b07b70006c1cec001b06650006c01dc001b04510006c11ac001b06f10006c09fc001b04a10006c173c001b049f0006c1274001b049b0006c0bd4001b027b0006c0c54001b07650006c1624001b00cf0006c001c001b04770006c044c001b04350006c0454001b04370006c10ec001b043f0006c110c001b04490006c1134001b04590006c117c001b04650006c11a4001b046f0006c11cc001b047b0006c11fc001b04890006c122c001b000d000cc05140033017f000cc009400330139000cc04ec003305f3000cc17dc0033048f000cc17ec0919000d8379800360672000d819b800360de2000d83db80036002e000d813e800360e76000d83328003600ee000d818a80036019e000d808980036022e000d8003800360006000d8002800360032000d81338003604ea000c800cc0be4003306f3000cc0cdc003307b7000cc0ce40033027d000cc1cec00330665000cc01dc0033027f000cc1d94003303cb000cc0f4c0033002b000cc0a6400330043000cc0c6c0be9000d8379800360672000d819b800360de2000d800b80036062a000d8067800360226000d80f7800360f3a000d82a38003603b2000d808b80036000a000d83db8003604fa000d839d800360cca000d813f80036066a000d832d800360a06000d833b800360a3a000d82cb800360efa000d8291800360a4a000d8295800360cde000d8287800360fda000d80068006600360019829b800660a7200198296800660a5e00198293800660c120019828f8006603c60019828b800660a320019828981762001b06f30006c0cdc001b00cf0006c043c0ffd) (ReplayFast.packedGroup 3 0x19800c80086076a002181ac80086040a0021808581fa20033073b000cc1edc0033058f000cc162400330587000cc165c003300190010c0d94004303570010c189c004302990010c0b0c004302c50010c08ac004302270010c0af40b650019839d800660f6e001982c6800660b12001982c3800660b2e00198102800660216001983eb800660fd2001981df800660c4e0019814c80066057a02c48009c0d84002703530009c056c0f0d000b80008002e0006000b83798002e066e000b83db8002e0672000b800b8002e04fa000b839d8002e0cca000b803b8002e000a000b813d8002e062a000b83be8002e0de2000b83518002e05e2000b82c68002e0b12000b80168002e0226000b80d08002e03de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1a1000fc0674003f0113000fc007c004702030011c0a84004707c90011c0ee4004700cd01e14007e05ea001f83db8007e0b1e001f82c48007e0eb2001f81ab8007e0eba001f81158007e0616001f800f8008e060600988010c1edc0043058f0010c1634004305890010c1f34004307c10010c0814004303250010c08a406ad001982c6800660b12) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x73b0000c1994000300770000c00140003027f0000c09ec000303150000c1bc40003058d0000c1624000300010005c002c003f0019000fc0cb4003f017f000fc0084003f) (ReplayFast.packedGroup 0 0xc000c000306f30000c0cdc000307b70000c0ce4000300170000c09f40003))))))
def a15 : List (Nat × Nat) := [(0,0x79038410a07f02780f806001d), (4,0x4e617e08f03f019e0ba04f02140fe05102780f804000e), (6,0x2730bf03f017a0ba04f82140fe07d03d813c07c018), (9,0xba04f026010a07f02780f0070030010007403000e), (12,0x2000f207082e014008503800b0050018), (16,0x2e00f205c028010a07f03880b0050018)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5803b800160cde000582ce800160b360005806f800160b2e000583be800160a4600058377800160a3e00058293800160b62000582d780016066a000581cf800160eae07548000c0c84000300150000c1edc000307650000c1bcc000303390000c0cdc000305870000c165c000300170000c09ec0003027d0000c09fc0003073b0000c1994000300010002c0294000b00a30002c027c000b00a10002c0064000b02f90002c000c000b06550002c0ed4000b06270002c0a64000b02c30002c0b14000b02b70002c17d4000b02af0002c1b0c000b05990002c0b740c75000383db8000e0de60003819b8000e06720003813e8000e0e76000383328000e05ea0003813d8000e0b1e000382c48000e0b0e000382cb8000e0006000581df8001607c6000581158001604460005832680016045e05b28001c1bcc000703370001c0ce40007027d0001c1cec0007027f0001c1edc000705870001c165c000706270001c0a64000702c30001c0b14000702bd0001c08cc000705b30001c1dbc000702b501db400060de60001819b8000606720001800b8000604fa0001839d8000604fe0001800a800060002000380018001601fa0005807a8001601fe000581bc8001606fe000581b88001604d6000580fb807a2000700150001c0004000703830001c151c000705d10001c150c000705970001c1df4000705230001c1a54000704c70001c133c000704d70001c137c000704e70001c13bc000704f50001c17140007066d0001c1444000705170001c147c000705270001c14b40007053d0001c14ec000705310001c1a3c000702f10001c1614000703430001c1294000704af0001c18bc000705c70001c13dc000704f10001c13a4000704e10001c1364000704d10001c1324000705870001c0dcc000704bf0001c130c000704bb0001c12d4000704ab0001c129c000704a30001c1edc000706f30001c0cdc000703390001c005c0007027d0001c1cec000706650001c1c2c000706cf0001c1a2c000700e70001c132c0007027b0001c1bc4000707af0001c000c000b032d0002c1eec000b06430002c0c94000b07b103914000e0de60003819c8000e066e000383788000e002a000380008000e0d2a000382638000e099e0003826b8000e09be000382738000e09de0003827a8000e0b8a000383368000e0d16000383858000e0a22000383478000e0bb2000383db8000e002e0003813e8000e0e76000383328000e01ce000381c18000e0a8e000382e88000e0a86000382cb8000e0efa000382918000e0a2e0003828f8000e0a4e000382968000e0a7a0003829d8000e0a62000383048000e05e2000382c28000e0686000382528000e095e000383178000e0b8e0003827b8000e09e2000382748000e09c20003826c8000e09a2000382648000e0b0e000381b98000e097e000382618000e09760003825a8000e0956000382538000e0946000383678000e0f0a0003829b8000e0a8a0003826d8000e000a0003813f8000e062a0003819a8000e0642000383b28000e0702000383138000e0532000381618000e058a000381578000e064a0003816e8000e07120003831d8000e0b32000382868000e0006001b81bb8006e0ce6001b82ed8006e0036001f80fa8078a000703290001c14b40007053d0001c14ec000705310001c0c54000700150001c1edc000706f30001c0ce4000703370001c1bc40007071d0001c0bc4000705930001c165c000703090001c18ac000706710001c09e4000702bf0001c16b4000702310001c14a40007023d0001c0c0c0c650001800280006002e000183798000606720001819b800060006000180008007e01ea001f800f8008e04ea0023813580f3a003f06f3000fc0cdc003f00ff000fc03f4003f0339000fc005c003f027d000fc1cec003f027f000fc002c003f0267000fc0f24003f0391000fc07dc03d1000b83798002e066e000b807e8002e0f6e000b819c8002e04fa000b839d8002e0cca000b817a8002e062a000b800a8002e0e3a000b82c38002e0b2e000b813c8002e020e000b83f58002e0f56000b82fc8002e03ee000b83268002e0472000b81178002e044a05b28000c000c000306f30000c0cdc000307b70000c0ce4000300170000c09f40003073b0000c1994000300770000c00140003027f0000c09ec000303150000c1bc40003058d0000c1624000305850000c1654000300010005c0cfc0017070b0005c1724001705c50005c0cec001707030005c1c44001706070005c13d40017059f0005c13bc001706870005c0c74001704e70005c1e94001704df0005c19fc001705370005c135c001704dd0005c14fc001704cf0005c19ec001704c70005c1334001706170005c099c001706b70005c13b4001701bf0005c002c003f0759000fc080c003f02a1000fc0c6c003f07db000fc0334003f01a3000fc044c003f01a1000fc06e4003f01d9000fc06ac003f001b000fc05b40041000b80008002e067e000b82e48002e0e22000b83798002e0672000b80018002e0f6e000b83858002e0b8a000b827a8002e09de000b82738002e09be000b826b8002e0cf6000b830b8002e0d6e000b83438002e002e000b82668002e04ce000b82768002e037e000b82678002e0d0a000b80028002e0cfe000b826e8002e0e06000b819d8002e0b2a000b82c28002e066e000b813e8002e0e76000b83038002e0b3e000b818e8002e0f4a000b829b8002e0cca000b803b8002e04fe000b813d8002e062a000b83788002e0196000b80158002e0226000b808b8002e0246000b80d08002e03b2000b836b8002e0036000b80058007e000e001f83918007e064a07c08005c00ac001706f30005c0cdc001700cb0005c0be4001707b70005c0ce40017027d0005c1cec001706650005c01dc0017027f0005c0c54001703210005c1df4001707650005c1bc4001706a30005c0bc4001700430005c1b2c001700470005c0c6c001705670005c1564001702b10005c15bc0017031f0005c0524001701cb0005c05d40ac9) (ReplayFast.packedGroup 3 0x765000bc0ce4002f06f1000bc1c74002f02f1000bc1b6c002f0299000bc0bbc002f0077000bc1d3c002f0005000bc085c002f063d000bc0a1c002f031f000bc18ec002f0311000bc1be4002f04cd000bc1b34002f0115000bc0194002f0113000bc017c002f00f5000bc0bec002f026102054001605e20005837f800160b920005819f800160b0a000581a680016094a000582c380016075e0005825f800160cea00058336800160b8a0005827a8001609de000582738001609be0005826b80016099e000582638001609820005825c8001609620005825580016094e00058251800160d9e000582ca800160d4600058284800160a1600058282800160e9e0005837980016066e0005800a80016070a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e7000bc137c002f04d7000bc133c002f04c7000bc1304002f04b9000bc12c4002f04ab000bc129c002f04a3000bc19ec002f06ff000bc1724002f033f000bc1654002f06a3000bc1424002f050b000bc1414002f0015000bc0e14002f06f3000bc0cdc002f06f7000bc0394002f0639000bc170c002f059d000bc1704002f0321000bc1edc002f) (ReplayFast.packedGroup 1 0x2f0585000bc0004002f034d000bc1294002f0587000bc0ebc002f04bf000bc19d4002f066d000bc1714002f04f5000bc13bc002f))))
def a16 : List (Nat × Nat) := [(0,0x79038410a07f), (1,0x79038417a0ad04281c005c028), (2,0x1e609e04281fc060011), (5,0x7e03c817a0ba05a02140fe03f), (11,0x1e20e105e02140fe030)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f82538007e0946001f800e8007e067e001f83108007e0b92001f82f0814a2003b06f3000ec0cdc003b02f1000ec1d3c0d99001b82d58058a002f073b000bc0004002f0321000bc0054002f07b7000bc1d94002f06f3000bc0ce4002f0337000bc1bc4002f071d000bc161c002f0597000bc189c002f0299000bc0b0c002f02c5000bc17d4002f02af000bc0b2c002f0329000bc0c7c002f063b000bc169c002f0661000bc10cc002f03f7000bc10c4002f01a300e440006002a000183db800060b2e000183be800060a46000183798000606720001819b800060b2a00018351800060a1200018337800060b1e000182c4800060b0e000182c280006066a000180008005e0b36001782ce8005e0b5e001782d88005e0cea001781a68005e075e001783778005e0dfe001781c28005e0cda001782858005e094a0017825f8005e0a3e001782e48005e0b8a001782828005e0a4e0017819f8005e09ea0017806f8005e09de001782738005e09be0017826b8005e099e001782638005e09820017825c8005e0962001782558005e094e001782518005e002e001b80888006e0036001d814080076042e001d810f80076043a001d81cf800760c6e001d81b480076003a001f83a78007e0146001f804f8007e0eaa001f81e08007e07ca001f809e8007e0456001f8110800ca00370001000dc18e400370017000dc1bd4003703d7000dc167400370321000dc0054003707b7000dc1d94003706f3000dc0cdc00370665000dc0294003700a3000dc108400370815000dc0a64003706f9000dc18ec0c79001782c28005e0002001781a68005e094a001782c38005e075e0017825f8005e0cea001783368005e0b8a0017827a8005e09de001782738005e09be0017826b8005e099e001782638005e09820017825c8005e0962001782558005e094e001782518005e0cf6001782d88005e0b5e001782cb8005e0efa001782918005e0cde001783778005e0a3e001782938005e0dfe001782e48005e067e001783a98005e0b2a001783518005e0a12001782858005e0a0a0017800a8005e070a0017831c8005e0b3a001781908005e0f6e001783b28005e0de60017819c8005e066e0017838e8005e05e20017800d8005e0cca0017800b8007e0e9e001f80028007e003e00238011800ae04ea002b8135800ae099a002b8205800ae02c6002b8366800ae01ea002b8396800ae0322002b801b800ae0c7e07cc8011c0cb4004702ff0011c1bcc004703390011c0cdc0047027f0011c1654004706a30011c1424004706750011c142c004705050011c1bfc004705c90011c0cfc004707b70011c18e4004706650011c1d3c004705850011c0d34004704a50011c161c004703af0011c12fc0047066d0011c1714004704f50011c13bc004704e70011c137c004704d70011c133c004704c70011c1304004704b90011c12c4004704ab0011c129c004704a30011c19ec004700150011c0e140047059d0011c1d94004706f10011c1c74004702f10011c10ac0047063b0011c18f40047077b0011c084c004701630011c099c004704cd0011c1b340047019102ef4007e05fe001f83798007e0672001f819b8007e04fe001f837f8007e0b92001f819f8007e0c72001f82ce8007e0642001f800a8007e0f6e001f83b28007e0e3a001f82108007e0532001f831e8007e0c76001f81358007e05ba001f80b18007e058a001f814a8084a00370001000dc1bcc00370339000dc085c0037021f000dc00140c6d001780008005e002e001b82108006e0cea001b83368006e0b8a001b827a8006e09de001b82738006e09be001b837f8006e0b92001b819f8006e002a001b81c28006e0de6001b819b8006e0dee001b80728006e0c72001b82d88006e0b7e001b82e08006e0f6e001b819c8006e0de2001b838e8006e0b26001b82cb8006e0cca001b803b8006e0036001f81998007e05d6001f81718007e050e001f81948007e0c02001f81888007e0c86001f81848007e0342001f80898007e01fa001f807a8007e102e040a800dc1654003706a3000dc142400370001000dc19d40037050b000dc1414003706ff000dc17240037033f000dc1edc00370639000dc19940037074f000dc005c00370421000dc16140037034d000dc129400370587000dc0ebc003704bf000dc19b4003705c5000dc13d4003704ef000dc139c003704df000dc135c003704cf000dc131c003704c1000dc12e4003704b1000dc12ac003704a7000dc128c003705b1000dc16bc00370597000dc1df400370523000dc19bc003706ef000dc147c00370527000dc1d4c00370015000dc0e14003706f3000dc0ce400370337000dc1bc4003702f1000dc10ac0037001b000fc03f4003f00f5000fc102c003f0817000fc1b34003f019102ef4006e002a001b80008006e0b3a001b831d8006e0856001b83db8006e0c72001b83328006e000a001b82ca8006e0d46001b82848006e0cea001b82858006e0a0a001b837f8006e0b92001b819f8006e0e9e001b83798006e066e001b81c28006e00ee001b800b8006e0842001b82d88006e0b5e001b82cb8006e0efa001b82918006e0cde001b83778006e0a3e001b82938006e0ea6001b837b8006e01ca001b81908006e0672001b83788006e0b22001b82c98006e0036001f81768007e0852001f80668007e0cf2001f80d08044a003702f1000dc1bfc003705c9000dc0cfc00370585000dc0d34003704a5000dc161c003703af000dc12fc00370675000dc19b4003705c5000dc13d4003704ef000dc139c003704df000dc135c003704cf000dc131c003704c1000dc12e4003704b1000dc12ac003704a7000dc128c003707b7000dc18e400370665000dc1b3c00370595000dc1a8c00370509000dc142c00370505000dc1d3c003706f3000dc0cdc00370015000dc0e1400370077000dc1bdc003700e5000dc1d9400370339000dc1bc40037071d000dc0a1c0037063d000dc0c440037077b000dc044c0037072b000dc0454003701a1000dc1ecc0f99) (ReplayFast.packedGroup 3 0x661000fc0b540b3d0017838e8005e0f6e001783798005e0672001781438005e06220017819b8005e0e76001783328005e00ee0017800a8005e0cb6001782818005e0cee0017828e8005e0b2e001783be8005e0a46001782928005e0de2001782ca8005e0d46001782848005e0cde001782c38005e0b0a001784068005e0e2e001780898005e022a001780ec8005e002e001f803c8007e0df6001f81a58007e075a001f829b8007e094a001f825f8007e0a5a001f82978007e0a4e001f828f8007e0a2e001f82888007e0a26001f83368007e0a16001f82e28007e0a0a001f82838007e09ea001f82778007e09ce001f826f8007e09ae001f82678007e098e001f82608007e0972001f82588007e0956))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5970011c189c004702990011c054c004702c30011c17d4004702af0011c0b2c0047063b0011c1664004705a70011c1b0c004706610011c057c0047038b0011c1ea4002d001f80008007e0de6001f819c8007e05d2001f81778109a002f073b000bc0004002f0765000bc1c74002f0585000bc1654002f0017000fc054c003f0427000fc2074003f) (ReplayFast.packedGroup 1 0x47071d0011c1edc004706f30011c0ce40047001f0011c0a1c0047073b0011c0004004703210011c0054004707650011c161c0047))))
def a17 : List (Nat × Nat) := [(0,0x38410a07f), (11,0x4001f80f207082f014008503800f806001d), (13,0x7d82e8136085), (14,0x69c2aa044010a04f01800b403a011), (15,0x80838410a070), (17,0xfc07903c41c20bc05002140e0030)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41838e801060f6e0041837980106067200418143801060066004180f6801060e760041800080106066e004182c3801060b2e004181d28010601f60041807b8010607d200418202801060bf200418127801060e92004183bd801720067073b0019c0004006707650019c1c74006705870019c1614006705810019c165c0067002b0019c05940067002d0019c1834006706610019c0b940067001b0019c064c0067072d0019c0bdc0067024700ff400b60e76002d83db800b60de6002d819b800b60e3a002d82c3800b60b2e002d8208800b601de002d8078800b6080a002d81f4800b60bf2002d83c1800b603ee002d8122808e20057073b0015c0004005703210015c0054005707650015c1c74005705870015c1614005705950015c165c005707a90015c1e2c0057078d0015c1834005702e50015c009c0057059f0015c18ec005705a101584009e0e3a002780008009e0e76002782c38009e0b2e002783068009e0eca002781728009e0cc2002781908009e0f6e002782d38009e05a2002781578009e0b66002783bd8009e0b7202388003c1cec000f00010003c0054000f07650003c1c74000f05870003c1614000f05950003c165c000f00070013c0e2c004f060d0013c1984004f00270015c182c005702d502cf4009e002a002780038009e0706002782a38009e0b2e002783be8009e0a460027834a8009e098e002782678009e09ae0027826f8009e09ce002782778009e09ea002782e28009e0cda002782888009e0a2e0027828f8009e0a4e002782968009e0a6e0027829f8009e0a92002782a58009e0ba6002782e88009e0a860027829e8009e00020027839d8009e003e0027800b8009e0a76002782988009e0c360027838e8009e0b0e002781c58009e0c1a002783b28009e05ca002783308009e0f6e002783798009e0672002781438009e0622002782c28009e0b02002784068009e0e2e002781bf8009e0036002780128009e02ca002780c98009e0e5a0027817b8009e048e01fe8012c0054004b06950012c131c004b04cf0012c135c004b04df0012c139c004b04ef0012c13d4004b05c50012c19b4004b02f10012c1edc004b073b0012c1994004b05850012c0d0c004b04a50012c12bc004b062f0012c171c004b04f70012c13c4004b04e90012c1384004b04d90012c1344004b04c90012c161c004b03730012c12fc004b04c30012c12ec004b04b50012c12ac004b04a70012c128c004b06cf0012c0e0c004b01450012c0bd4004b07650012c1bcc004b03390012c0cdc004b06f10012c1c74004b07150012c0dc4004b01130012c1c3c004b011b0012c0454004b013f0012c0684004b05e70012c01a4004b00250013c18c4004f00570013c014c004f05550013c1d4410210007800b8001e0f6e0007839d8001e0cca000780008001e003e000780a28001e0e3a000783798001e0672000781438001e0622000781968001e0f8a000783b28001e0b1e000782c58001e0b0e000782c28001e0b2a000782cb8001e000e002780f68009e0e8e002780118009e046a002781ee8009e0c1a002783308009e0c160027816a8167a004706f30011c0cdc004700770011c0ce4004706f10011c03a4004706630011c04540225001f83b28007e0e3a001f82c28007e0b2a001f819f8007e0dd6001f82e48007e0e22001f83038007e0c06059e8003c1bcc000f03390003c0cdc000f06f10003c1edc000f073b0003c1994000f00770003c1c74000f02870003c0c44000f00150003c2034000f07170003c044c000f00170003c0cb4000f07c50003c0004000f07650003c163c000f058b0003c0514000f000f0003c0bfc000f01650003c001c003f0235000fc0d64003f03dd000fc1984003f001b000fc064c003f072d000fc084c003f07e1000fc0bcc038d000783db8001e0e76000783328001e028a000780d08001e022a000783798001e066e0007803b8001e065a0007817a8001e0eca0007819c8001e0de20007838e8001e0022000783318001e0bd6000781798001e0bfa000783958001e0bbe000783e68001e000e036c8007c1bcc001f03390007c0cdc001f06f10007c01dc001f01130007c0454001f011b0007c0bd4001f07b70007c1a8c001f02f10007c163c001f058b0007c1d1c001f06630007c0094001f00270007c08d4001f03910007c003c003f03cf000fc0e9c003f0347000fc0f54003f0787000fc0134003f0155000fc0564003f006d000fc15bc003f0555000fc051c0b99001780008005e0f6e001783b28005e0de60017819c8005e0e3a0017800f8005e050e001781888005e002e00238011800ae084e002b8412819820047001f0011c1edc0047073b0011c1994004702f50011c0004004703210011c0054004707650011c1bcc004703390011c0cdc004706f10011c161c004705970011c189c004702990011c1af4004706e70011c1b64004702c30011c17d4004702af0011c181c0047029f0011c16cc0047031b0011c0c7c004705c90011c029c0047073d0011c0ad40047033f0011c0e2c004706d30011c0dbc004703c70011c03a4004700110011c001c004705eb0011c0454004700490011c0194004701130011c01140047005f0011c0bec004700670011c064c07490017838e8005e0f6e001783798005e06720017800f8005e050e0017839d8005e00020017800a8005e0b2e001783be8005e0a46001783b28005e0b0a001782ca8005e0046001782138005e0df6001781c08005e0cc20017829b8005e002e002b8296800ae0a4e002b828f800ae0a2e002b8288800ae0cda002b82e2800ae09ea002b8343800ae0056002d8276800b6103a002d816a8167a005705870015c0eb4005704bf0015c165c0057077d0015c148c005706fb0015c14dc0057052d0015c149c0057051f0015c145c005705110015c19b4005705c50015c13d4005704ef0015c139c005704df0015c135c005704cf0015c131c005704c10015c1a24005706f30015c0cdc005700f30015c03bc005700f10015c0794096d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x52b0019c0cdc006706f10019c0bc4006705870019c1614006703b30019c153c0067042d0019c0d3c0067065f0019c0e2c006704110019c12fc006705d50019c151c006704a50019c147c006700770019c03840067054d0019c145c006701130019c152c006705110019c0454006701a10019c15240067066d0019c14fc006705c50019c14dc006705390019c13d40067052f0019c13bc0067061b0019c139c0067018f0019c137c006703290019c135c0067000f0019c133c006701650019c131c0067036f0019c1304006704b90019c12c4006704ab0019c129c006704a30019c1b3c0d810007800b8001e065a000783db8001e0e76000783328001e00020007800a8001e0cb6000782818001e0cee0007828e8001e0b2e000783be8001e0a46000782928001e0a56000783798001e06720007819b8001e0de2000782ca8001e000e00338141800ce05d200338176800ce104200338375800ce0a9e00338216800ce071600338219800ce0b9600338184800ce01d200338008800ce02ee003380a2800ce0baa003382a3800ce0cd2003382a6800ce07ee003382a5800ce0a920033829f800ce0a6e0033829c800ce0a5e0033830d800ce0bbe003380cd800ce011e0033803e800ce0fbe03c68003c1cec000f00010003c1edc000f07650003c1bcc000f03390003c1c74000f05870003c1614000f05950003c165c000f02870003c001c006700330020c01040087060d0021c19840087060b0021c0b540b3d) (ReplayFast.packedGroup 2 0x19c005c006707b70019c1cec006706650019c0004006706f30019c0ce4006700070019c0bac0067001f0019c05140067071d0019c0a1c006703110019c0cb4006702f50019c00540067065b0019c140c006706770019c1474006705970019c1df4006705230019c14940067))))
def a18 : List (Nat × Nat) := [(3,0x3f01e40e105e028010a030), (7,0xec05e02e813c085028013c07c03c01c00c003a011), (11,0x3c81c20bc05002140e0030), (15,0x2000f206782140fc04e), (17,0x8502800f8070030016807402200e), (18,0x27c13504001fe0fb050027810a071037013c07c03c01d80e006001c), (19,0x10007f83c81c20db057828010a02e), (21,0x10007e03c81c20ba050027810a03f), (22,0xfe07902e81720a004f82140fc03f), (25,0xfe07903841780ba050021407c030)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d8379800b60672002d819b800b6000e002d813f800b6003e002d813d800b6062a002d83db800b60cca002d800a800b60cb6002d8281800b60cee002d828e800b60b2e002d83be800b60a46002d8292800b60a56002d8378800b60b2a002d8351800b60a12002d8178800b60b0e002d82c2800b60766002d82a7800b6085a002d81a7800b60cbe002d81c5800b60866002d8208800b6097e002d82ea800b60a8e002d8252800b60a3e002d803b800b60a9a002d828b800b60a96002d8288800b60a92002d8336800b60a16002d829f800b60b8a002d8282800b60a6e002d829c800b609ea002d83a7800b60a5e002d8277800b609ce002d826f800b609ae002d8267800b60cf6002d8263800b60d0a002d8260800b60972002d8258800b60956002d8253800b60946002d8367800b6002e002d8196800b60c36002d80168010e05fe004380198010e099a004381368010e00860045808a8011603220045808980116031a004583f980116064a07228021c1614008700010021c0d3c008704a50021c161c008703b30021c12fc0087042d0021c197c0087051f0021c145c008705110021c19b4008705c50021c13d4008704ef0021c139c008704df0021c135c008704cf0021c131c008704c10021c12e4008704b10021c12ac008704a70021c128c008706f30021c0cdc008707b70021c1cec008706650021c00540087038b0021c01dc008702f50021c0bc40087058d0021c1624008707b30021c1b04008703c70021c1d64008707c90021c0a84040500338196800ce0de60033819c800ce066e00338378800ce0cc6003380c88177a005b032d0016c0bc4005b07b70016c1cec005b06650016c1614005b034f0016c1294005b05870016c0ecc005b04bf0016c10b4005b065f0016c147c005b05170016c1444005b066d0016c1714005b04f50016c13bc005b04e70016c137c005b04d70016c133c005b04c70016c1304005b04b90016c12c4005b04ab0016c129c005b04a30016c1b3c005b05950016c1a8c005b05090016c142c005b05050016c1d3c005b06f30016c0cdc005b00150016c0e2c005b00770016c0bd4005b03390016c1bc4005b03a50016c191c005b07130016c193c005b073f0016c063c005b05df0016c01bc005b03290016c1ecc0f8d0017832d8005e0a060017833b8005e0a3a001782cb8005e0efa001782918005e0a4a001782958005e0002001782168005e0a8e001782a78005e0baa001782a68005e0a96001782a48005e0a7e0017829c8005e0a6a001782a08005e0de60017819b8005e0f6e0017839d8005e0cca0017800a8005e07160017803b8005e08660017819c8005e000e0017813f8005e062a001781908005e0eca001783788005e0b0e001782138005e0c4e0017814c8005e058a001781578005e06520017818f8005e002e002d8032800b6012a002d80e7800b60396002d80e0800b60a66002d8339800b607ba002d8008800b600be002d806a80242002f02f1000bc0004002f073b000bc1bcc002f0339000bc0cdc002f0007000bc09fc002f001f000bc1edc002f0665000bc1614002f034f000bc1294002f0587000bc0ecc002f04bf000bc10b4002f065f000bc147c002f0517000bc1444002f066d000bc1714002f04f5000bc13bc002f04e7000bc137c002f04d7000bc133c002f04c7000bc1304002f04b9000bc12c4002f04ab000bc129c002f04a3000bc1b3c002f0595000bc1a8c002f0509000bc142c002f0505000bc1d3c002f0015000bc0e2c002f0077000bc09ec002f02f5000bc1ecc002f001d000bc1b040031000783db8001e0e76000783328001e05ea000780008001e002a0007832d8001e0a060007833b8001e0a3a000782cb8001e0efa000782918001e0a4a000782958001e0de60007819c8001e066e000783788001e0e3a000781788001e0b1e000782c58001e0b0e000782c28001e002e000781968001e000e002d8175800b6050e002d800f800b6028a002d8020800b60766002d82a7800b6085a002d81a7800b60cbe002d81c5800b6097e002d82ea800b60a8e002d8252800b60a3e002d803b800b60a9a002d828b800b60a96002d8288800b60a92002d8336800b60a7e002d82e2800b60a6e002d829c800b609ea002d8297800b609de002d830d800b609ce002d826f800b609ae002d8267800b60cf6002d8263800b60982002d825c800b60962002d8255800b6094e002d8251800b60d9e002d8019800b6005a0043802180116074a004580b28011606de00458360801160322004580c780116031a0045819480116008a0047811a81332008b07cb0022c05cc008b016b0022c14cc008b05ad02944010e085a0043832f8010e0a3e0043828b8010e0a22004383368010e0b8a0043827a8010e09de004382738010e09be0043800a8010e0716004381968010e0de60043819c8010e066e004383788010e01f60043807b8010e102e004382028010e0cc6004381278010e0496004380c88010e0862004381e38010e02da018c8016c00b40f5100338178800ce00020033839d800ce0de60033819c800ce000e00338175800ce003e003383db800ce0cca003382c2800ce0082003381a7800ce094a003382c3800ce07660033825f800ce085a0033832f800ce0a3e0033828b800ce0a2200338336800ce0b8a0033827a800ce09de00338273800ce09be0033826b800ce099e00338263800ce09820033825c800ce096200338255800ce094e00338251800ce0d9e0033833d800ce0cb600338281800ce0cee0033828e800ce0b2e003383be800ce0a4600338292800ce0a56003382a3800ce0a9e003382ea800ce0a9a003382a5800ce0a920033829f800ce0a720033800b800ce0a6e00338297800ce0c360033800a800ce0716003380a2800ce0e3a00338143800ce062200338196800ce066e00338378800ce0b1e003382c5800ce0066004380118010e099a0043840b8010e046a0043811b8010e0c26004381948010e060e072e8020c1d940083071d0020c20940cc1) (ReplayFast.packedGroup 3 0x6cf000cc1a8c00330509000cc142c00330505000cc1d3c0033041f000cc101c00330077000cc0cc40033066f000cc0e6c003306af000cc00bc003300190021c01bc0087073f0021c055400870159032e4006605e200198000800660e76001983798006606720019819b80066000e0019813f80066003e001983db800660cca001983678006600ee0019813d8006605ea001983d9800660d8200188017c1bcc005f03370017c01dc005f03150017c0054005f06a30017c0bc4005f058d0017c0c24005f00110017c008c005f06630017c1acc005f02790017c01bc005f00650017c0364005f030f0017c01b4005f00630017c0c34005f00bb0017c02ac005f003b0017c02bc005d002d8000800b60e76))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x597000cc1834003302e5000cc18b40033034b000cc1294003303ad000cc12fc0033077d000cc148c003306fb000cc14dc0033052d000cc149c0033051f000cc145c00330511000cc19b4003305c5000cc13d4003304ef000cc139c003304df000cc135c003304cf000cc131c003304c1000cc12e4003304b1000cc12ac003304a7000cc128c0033) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x73b000cc1bcc00330339000cc0cdc00330007000cc09fc0033001f000cc1edc00330665000cc161400330595000cc1d940033071d000cc00b400330661000cc161c0033) (ReplayFast.packedGroup 0 0x3302f1000cc00040033))))))
def a19 : List (Nat × Nat) := [(3,0x1e40e105e028010a030), (11,0xfe07e03c81c20a004281c0076030), (12,0x3f01e40e105d028013c08503800f806001d), (22,0xfe07e03c81c20ba050021407c030), (25,0x10a07d03881b80a0030016807402200e), (32,0x2000ff07e83c810a07e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5170013c131c004f06850013c147c004f04c10013c149c004f04b90013c14b4004f05310013c12c4004f053d0013c12ac004f061b0013c129c004f04a30013c1c64004f006f0013c065c004f07b30013c0634004f03250391400460f6e0011839d800460cca00118000800460de60011819c80046066e001180038004604fe0011800f800460e8e0011800c80046028a001182c2800460b2a001183b2800460e3a00118016800460cc2001182c3800460b2e001183068004605ca001183168004604f60011818a80046002a00118017800460022002781d18009e02ee002780198009e02fa002780c18009e0f2a0027801381902002306f30008c0cdc002307b70008c1cec002306650008c0514002307470008c198c002300650008c01bc002300230008c004400770077001dc00540077058d001dc16240077004d001dc1e4c0077006d001dc018c00770657001dc0bdc0077003b0021c00cc0087020501b6400be0de6002f819b800be028a002f8331800be0322002f819c800be0de2002f8276800be081e002f8343800be02ee002f8019800be09ea002f80c5800be0af2002f80be800be0eda05c4800cc161400330595000cc1bcc00330339000cc0cdc00330007000cc09fc0033073b000cc1d9400330001000cc1c740033002d000cc198400330587000cc165c0033060d000cc0b940033062d000cc006c00330321000cc0064005f02ff0017c064c005f02130017c167c005f077b0017c169c0c89) (ReplayFast.packedGroup 2 0x13c148c004f03390013c1bc4004f062f0013c171c004f04f70013c0bc4004f05870013c1614004f04ed0013c0eac004f03490013c1024004f03990013c1a1c004f04f30013c12fc004f04a50013c151c004f04f50013c139c004f05d10013c1714004f04df0013c150c004f066d0013c135c004f053b0013c1444004f070f0013c133c004f))
def a20 : List (Nat × Nat) := [(8,0x3f01e40e105d028013c08501f00c005a01d), (12,0x1f80f207082e814008503800f806001d), (19,0x1c107903c01c80ba05c02c013c08503881900a004f02080f8074030010007402200e), (23,0x7e03c0174085038813c074030016807402200e)]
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
theorem routePg0 : ∀ i : Fin 57, outRef (0+i.val)/2<1049 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<57) : outRef i/2<1049 ∧ newAt (outRef i/2)=i := by
  have h := routePg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<57 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<57 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<57 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<57 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<57 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<57 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<57 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<57 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<57 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<57 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<57 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<57 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<57 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<57 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<57 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<57 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 25, newAt (1024+i.val)<57 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1049) : newAt i<57 → wantedMask (newAt i)=get4 s21 i := by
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

end C6NextFresh
open Replay ReplayFast C6NextFresh
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
