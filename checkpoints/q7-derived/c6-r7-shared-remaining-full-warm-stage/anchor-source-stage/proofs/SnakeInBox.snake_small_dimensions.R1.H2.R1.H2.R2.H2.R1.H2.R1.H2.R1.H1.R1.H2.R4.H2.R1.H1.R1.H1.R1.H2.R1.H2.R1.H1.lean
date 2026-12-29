import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x3bc480920bc80620b471d5c3d70eb9aae3a00006561a3c669155055715a45e617bcecd4982e380e883a40f203b245d0ec73e24f7f09e82773de02763dd81593b001550550eb70c103060c243390c847df24b01bb23c025709548e61fd809820e81301fe07ef1fb812b04a01271f94126 else (if page < 2 then 0x6c593c36c3cc934fa13e4322983860dd3c24f05aa24f6582d2a71a542dd0b6f45c91712a64a946098b1b449ca96656cb4145357febad2e98b9b2e3c223c890225c9303ebc90d65d49293eb09203e8c90a5c897216578faaba5ee6bb8ed828608c7821e10e8a1e987891e5c80b2028837 else 0xb9c2e401aa86ab1b486bbbb9059a169860b13e9fa0bb8ee9aba36e6eb8f8414105841710a44217651d8977fc1d30a7c29d0a5829577e016e765dd9205b5d90bb02eb5ba66e8cb9b6e3d34c8d37593cd503520d3e6c41a4e6e815776e90ce956a55a8337997165bcce255d9aa65655961)) else (if page < 5 then (if page < 4 then 0x868e387911209390f4ca4828a2c5824a40e82722bf7968c1f2f00bbf306cc177d14bbd7d10bb92fe22b87c98c0a7cdcbbb7cd4c078dd5f342fda2a87c922a7bc7af06ba46e428ddc8d02314954250094b7884950789e371888af05bae6e9db9062b51f107bc212a2bc8872f04bb96e9c else 0xbaf2ea0ba4ee74b9116805ac56845a996985a365e2978e5e086f55f257bd61886ce1bb57c669458721b8991145d515145b50b665051660bd514d457515af3979b91b746da5f54849f5f46d120d4831f5ebcb6f07bba2e9fba4ae73b90cda436a8dc936f8db18f5a4918e2a192864248e) else (if page < 6 then 0xbc26eeabaf6e75b9163c768f1a376869a2d688da748fa5a629809a6b8f8279e8fa26019da65fe9da2f01bac6e359e62305636d8dd66c99b8672a39466d19d38e719d966de3939e759d78e825be8e6e74b621588462658ab8b91883626277162a22e0969af44bccef20bc66f08bba6ec7 else 0x21c086faacaab11b66eb392ddd16742dd0f7481d127491d3074e5d147499d3274da72ba052f5bbd56f47bbb2e476e01b7d6df1bc56ef27a36f0e6999a6af5abd52f46bcc2f0abbaee76b91a4206bc5ae96b99ad96b89b316c95b27911e44d6ac5ab0906a622bd4ef45bcd2f2fbc86f1a))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x646593f646991d67cd9e6abc6c7bb1dec74aa9d7c35fb17c762dd8c0ab218bfb1d6ac7a9fd646aa35644b0a535c4e2d35e4d85474afde9da418109f418924148d924048febee3338c73ac669cf27bca2228289fe3124c52a798c4caabaae1235c965ab8aaddaad47cb21d0872aaf0871 else 0x6f4dbd66f42c3bb0f6c8cb0e5bd9ad66c3eb236b56b0eacadb0f2c8b6bf1af86d05b45ace1b3faceac25acdab3cb0a1b43b09ec79b08ec26b1e1a3e690da4268fda4069f5a8169e6b12ac62bf6ac46b1569fabf3ac3ec76ac52bf2ac5ebf5ac42c89ac5abf4b1ceb13afc6c72b21ead6) else (if page < 10 then 0xb616d20b612d9bb652af8abeed128ef2afdb626d868a622768a16279ab3ead5ab3acfdb3f2ad3ab32cfaaa6620d883ad5c8736a92b442d0a8106043814aa75b3de9dc7ab1eb77ac9e44790ed027735dccb3aab717219c7f71edd467501d447525d3e7509d45751ec9a6e41b956e4db92 else 0xb596da2b702476929e4abad764aead7eb5bb562d5ab666d5692c6b61ad72d5b92b6b5eb66ad57b6bed59b6624279162b40ad0ad48916a466ad1245facfed4b918ab41b632d498f223c98fd23f8ac863feac9e3f7ac82d258feeb24b48ab23b622d218fca3fdac9ab1fb4923fcb65ad23)) else (if page < 13 then (if page < 12 then 0xb7927939e36c919ed67649d8e75e9d7e77c9e02c7f9dee77fb1fa785b212d929c367159c4e7109cd27409cf2c54b786defb78267e99e26a89ab2c42b122d6198e663498c6663b0b6c2cb0cad5197665cf974260b9836611affebfeb012d2b94de531960258bae3e584b59e5879626db7 else 0xa41a905a412cd3b352cd7b722dc9b36adcbb7eacd6a45acd9a462cdbb732dfbb82e8e6a3968e2a3ce8f8b322dc1b32adc2a3eeccbb70e89aa252892a246890b2ea8adb2eecbeb6e6cbfb6eadbcb7c6832a116c98a046805a0127ffa00e801a08ec9eb286ca4b27eca2b69aca6b69eda9) else (if page < 14 then 0x2e64b882abcaa12064814b842909b83e8f1b83a89cb832e0aa04ee079d9edf99c82df49a0663fb77e5df9566480b6dada18f4ed93b60ed72b54a185b50607eb4c1ee9b405df0760acd26e72cb7b265a4965257f9b176c34b072c0aafaebcdaebeb0128c6ad8237eaab1f5af72bdf6f7f else 0x18845f51770117045448b11c045c1168280098425d091c245057c12f045011239b80b4bf82fc0bee2fb59f36ba375ad386aa7874aa96051f7441d0c6c21982616185356f958855f15794ff93fb4fe9208481920546f919a465d1954651184458d162457d13f43f10ef43b4c3030b4c29)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x7f352d47f312d33f45e3696dcf199675fc288b1fbf87d9f187c5a08b8226189861df0481fd27a5c99aa15b2910f4ed90c955810e54e84def2920c7f3364c96177c80320045d69075ab433fcca96aacc9288296f33820df6378848a11d8465178870c1b985d41c3c6f51b886e0092c248 else 0xb2aac52afc2befb08abecb0e2c37afb6c1dae86ba0ae72b9bae1ab09ac22b35ac0ab5aaa1aae9acf6a6aa9a2abeaaf6a66a86ecafad82b58ad0eb3bacc69b0b14eb7fa7ea9f3a7aea7aa9cea6ba782a97aa3ea87a786a65aa3aa83a9caa69a99e9f2a7aa9e7a64a9595d662389d352bb) else (if page < 18 then 0x4dfd6789a3e68c417e3ae7b858a60f51800adf950b5a8e8bf4bd135f971eadb0f423a3aae4a13542921b41713894e1c34764c6ad94f9e5f860d87f36c55b9f9919b0a426d090ad217e26e891392fae1e1aeb2babaeaaba9b5fadacb5a2d1fb47ad45b512d1bb556d54b472d42b2bacac else 0x5a52fb090dce2594389f4596db7a7ae5071646d03b40b89d6640de871e14dbf286553c8fa909eb0187a41e86ba823ed3845e1455bae9271205895046e8535560f20c44d5229254e09fbad1c2849a8d7de28beb0a9b68a160f9ca24998561e1c2a653aac2a3082ee0bfac315034ba549c)) else (if page < 21 then (if page < 20 then 0x7d98d7e40763a297c6037631a4a14d213f5ae898f310ecd8445a63c164e97dd54e97e85dc909d9f85c7794f91b867843290cf0377ae9c48563e4c5d5f9a7f364c02c164eea2a0b599320c9e5018c594e69b1211a93428698cd6c1b65ea25f808863f5e8e9c594e9c164cfea23a8d2a35 else 0x9bf2716564a6ec9b719f893cea3c6e0a53b7af1b0ca0383786f2a7a672366d3487d0245ac23183711e0a992605b9de2aa49825e023d343c410d02e43cc83657aecc199fbe7f8516aa42aafe0248f6a64865c279f424921868bd7ba5f183969e817dbae7ab9d91157e428b5ce563bd178) else (if page < 22 then 0xbe5d5b5948c3820b1c2c60b26a11348c2a63490d120c901bc580807439de7e436950e20f70e1912be8a06b808cc350cd44574489219fa6f46898f4434566f27b803e96b74d47a89964a653244310dc2a5714d7eb9b6605aaa9a87e0e0280c9f3e7de59f8d5e5a188e331dc01712d84aa else 0x389007301fc08401692480ad463607b82cd0b302c00828202080020b081020d07fc20503180c403140c303280d0030a1eb77b56bc3db0ea6237a756148c0621cae74696b659a3350c7b7555d54754da9f902e40abf7afdcbf6efdabf62fd6bf52fcdbf32fc7bf1afbebee6fadbea6f9c))) else (if page < 27 then (if page < 25 then (if page < 24 then 0xa92e91f0bed5ca66b2545561cb23295264550ea2b3068c8762cb458206ca7b9a9814e2069989a2c5876917e4b2e2aa62ad949087c4f88286907e731058474daca88a871d82920435eb4613287a34c593d0d88d4ea9022c7102837a0e043eb424e855a2dc95b9dd2ba6984dec099cce38 else 0x57cdbfa704157344dea03442c2417acc1370a9e5350f003e89381c2f287ea4a81b032593f567b946437f9c727185044c8d04f413e6da42855120b228e9543d8e99a8a03b5bfd8264a8a5f80e80192caeb2ba8a8959d83e694746930a09682a7057c95616a3ba84d5eb16e41450d51acb) else (if page < 26 then 0x6104d5aa4812f99948dc70da9fec363e91b11326e65b456d210967c9a8255114d826c391ac08b613a269551521c9b783cf0e0c38710c42b23ce034d39d164d593a7f028f4d8b28fa7ce45b67d40b742e0594a4d4a882a0503e26ed41c26cd08983a30f0437e21e074e2c525216ff0b32 else 0x425201950ee4ec7d86b9f4272440af314c717b4d450fec8ff485061c94f47fe94fc60a36491b989054e3188d35762a85fa17f98f864d935817f64c7188a8f257e225b97f45ec180033f6c4c3f75a7116b657d5b36c4a6d2441db11113579d63e8d1c7a90d274421900539d0389e665f7)) else (if page < 29 then (if page < 28 then 0x69443975d8db9473854e472bd2e65aad6685ab96ac63f967c531167494086e461187fa426105e2dc225692f83d62df03e563d86031e9d9337cda3011809902426969b26aa6a653068a4644460979e9e495de45d97a9534087994e517601186db65a097c1a894d5953b97c9a524d64619 else 0x6a9aef44ec1ab60fe28f9a866a20dc04017df89af9e6d1f90f455584e20d001189e604f9845111401803390ce887e239e423da56263e6050efce100b88472aeb8d0140553370d183e05aa846152be1fa101c48c0be9b5e530033164bd3e5aabd1130e31e888dcc460530905d05f938a) else (if page < 30 then 0xc166feac2670ebc0bf006bfef0b1c16f00fc1e30b0c0370e3c2db075c247076c26b0e7c21b097c22aff9c3cb083c1470c6c37f07dc2bb08dc1df0e1c3eb072c2d7088c35305635584b1872a540a83043886e43ba3cbda940f543ec94223ef95046dbaeb4e8915c265d981931244a9e5d else 0x30fdc12f01bc1b7070c383003bfcf002c2a70e8c1e7042c0a308cc33706bc076ff1c26306fc14f0a8c3daff5bfdb0abbff2ff8bfc3047c123049c2270b9c39b054c1ff011bffb020c07f01ec1f3093bfbb0a7c2d30c8c31f05dc01303cc393061c183055)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x5f8139021402c049817600b810f042405f01d006c056c16b060410c019807f01a414901900ff02640f201e80f705b41160324035052c0bc02ec11304f410a034c0b705140ba031c0a2050015f057415c0588112054407b007812b02d0106022807304a805505ec08e04fc15a02d816c else (if page < 2 then 0x29c0e6023c0ed062018804781880620188046005d04dc0cb0388172021018800d01880620077028c18802f417303e417706200ab04b408900280950070188061c06e034008204c41350110037059006a0218098005808301c4167014808b038c13403cc14601f812502440d8052800e else 0x4040b1056413b03281880050067062004e026c01f06200fd025c05701580db062004602a815004200e8062000802d41880080170062005b039c186062012306201880620188062018806200f003201880620188040002a04880790240188029408c03a418806200ee062016901ac148)) else (if page < 5 then (if page < 4 then 0x620050007414c062016006201880620188045009e031807004f01270620188062018806200fb062018801f00de06201880620188028018800e818802bc18805341880620088027411a02cc01a00c80e400c010704d80fa05941840184128060818805a0138026812c05e004806200fe else 0x6200750620188062018806201530620188062001506201880620054012403306201880620188055418803f0174034418805f418805a818800a418800a018802a418806201880620188062003605981410380188062010e016818806201880620188062016e0620188003c02b02c0188) else (if page < 6 then 0x62018805e80870620188062018805f01880620188062010b06200d7043404f00880e5062018806200a6033c188018017904400e1017818806201880248188055c07d02341210620188062018803d018806201880620119046c129062018806201170620188062018806201880620188 else 0x6201880620188041402302e4188062018803bc188031404b0558188060c188062002700241880620188062006f06201880620188062018800141880620188055018800180dc06200d902901880620188062009406201880620188062018802b812401940d2062018802b418804c0080))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x6201880620188006c1880620188062000005c41880620188045402103d818805841880620188062011f01a018803ac18804b80df062018800601880620188062018801c81880004188062015e0620163062018804bc18800940da06201330010188062018802700d4062018801300ce else 0x62018806200a8062014e0620102014c1880090142062001000b41880620096060018806200810620188016001105d414f0620188047018804c8003003018804101880098188062018806201880620188062018806201880354188062018806201880620188062018806201880620007) else (if page < 10 then 0x62018800bc1880620188062018802f818800f000206200c4062004d062018802b018806200cd00fc12006201880620013062003d062018806201880620188018c11d062018806201880620188062017f062011100e4158040c1880620188062004a0620188062018803580620620012 else 0x6201880620188006400d03e00bf01141880620188017018806201880620188005c188062018806201880620188062018801440c1062006d06201880620188062009f0620188050c0ec062018806201880620188030018800ec03e062004706200760620188062018806200b20620188)) else (if page < 13 then (if page < 12 then 0x6200b805bc18806201880284188051c18806201880620188062018806201880620188062018806201880620093062018806201880620188062018803a8059062018806201880620188030c18806200c2061418806201880620188062018801e01880620188062018806201880620188 else 0x62018806201880620188062018806201880620188062018806201880620188062018806200420620188062018806200dd062018801041880100188062018803c418806201880620152062018806200f504e818806201880620188062018804f80cc06201880620188010c18800e0144) else (if page < 14 then 0x6201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188 else 0x6201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018800c41880620188062018806201880620188)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x6201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188 else 0x6201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188) else (if page < 18 then 0x6201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188 else 0x6201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188)) else (if page < 21 then (if page < 20 then 0x6201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188 else 0x6201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188) else (if page < 22 then 0x6201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188 else 0x6201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x6201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188 else 0x6201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188) else (if page < 26 then 0x620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188002c188062018806201880620188062018806201880620188 else 0x6201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188)) else (if page < 29 then (if page < 28 then 0x6201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188 else 0x6201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188) else (if page < 30 then 0x6201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188 else 0x6201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188062018806201880620188)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x2d407a035012fa0350128056d406a03300aea0330128057d01a80cc02b3205901c80740340198088025cc06e035019f603701a80ce5e1299784665c06e01f00c005e02a013003a5c0ae01f00c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003a580ac01e00c005a02a0120032580ac03600c005a02a0120032580ac03600f006002d0120033d016809401bb405a02b006fa02d0158097b01780b40572908cca00d003801800a404c0240044a015003801800a404c0240044a015006801c00c00520260044a015006801c00c00520240045481a4072029a903480a404b52069014809f901b80a404fb80bc04e007dc052027003e701780a404f780a404e007dc05e029013ea02d0128017280d4052025d4052025002da0290128017501680a404b1802c00e004001900b00500111804c00e004001900b00500111804c016004001900b00500111804c016007002000c80580111804c016007002000c80500116403201700af702b80dc02f1604b015806c01e00b804800d5c06e01900bd700c805c00fb806402e007ae01f00c805ec81540320158a02500a803400e00540240049502a80d402b5406a015002ca81540320159501a806402b5406a01900aca806402a005aa01900a8017500c805400ba8074032015e806402a005,0xf2e0eff0ed20ea30e760e490de50db70d8a0d740d5e0cfa0c960c320bce0b6a0b060aa20a750a470a1a09ed09d70973090f08ab0847081807e907ba078d07600733070506d806ab067e0650062305f605c905650501049d043903d503a70379031502e702b9028c025e023001cc019d016f0140011100e300b400860059002c0000) else (if page < 2 then (0x6082f408203dfa03d01a80b6f40fa04101efd02080f403b7a04101e80b7e810407a02d8203d0168076f408203d01afd02080f406b0407a035016fa03b01a80b7e810407a03b8203d01d80b6080f4076035f20390148066e40f204101cdc8104072019f204101c8066e4082039014f902080e40530407202900cf20350148067c81040720358203901a8066080e406a029e406e02900cf902080e406f0407203700cc101c80dc0530407203701acdc26b37097cdc2533708ccd816c03e01c00dc06402600b4d816c07601c00dc06402600b4d816c07601f00e006e02600b5b81dc06e017b703b80dc04fdc06e02700bdb81dc07e037ee03f01b805fb80fc06e027ee037019805fb80dc066027dc06602700bdb80fc06e033ee03f01b80cedc0ee03901bf701c80dc04f35097cd42533508cf903a80e406b0407a03901acd00e803c01c00d406402400a4d016803c01c00d406402400a4d016807401e00e006a0320124d016807401e00e006a03200a4d016807401c00d406402400a4d016807401e00e006a02400a5a80d404a015ea0350128057a80f406a015,0xcc70c980c6a0c3b0c0d0bde0bb00b820b530b250af70aca0a9c0a6e0a400a1209e309b409860957092908fb08ce08a008720844081707e907bb078d075f07490733071d070706a3063f05db05ac057d054f052004f204c404960468043b040c03de03af0381036b0355033f031102e3027f021b01b7015300ef008b005c002e0000) else (0x29e129a784669c0ce02f014009e04a023003a9c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003a9a141a603300d8050026812808800ca603300d805c028013408800cba04d0258036940ca035016809804b021002ad813c09a04ba485069212fa484b692129a484669006802c01400920460220022900c802c01400920460220022900c803401400920460220022900c803401600a00490230022900c803401600a0049022002348144092045d20490238116c815c092047a303180cc056024011c084006c7027811c00f5c09e047003d7024811c00f3c092047003d7027812408f54092045002e502a812408b8a04d02481166812408a005aa04d024811682137a084d68212fa084b682129a084668008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c00c2800c0040010407c03c0180082800c0040010407c0380180082800c0040010407803801800830410204101ee0810407e0398103f810407ffc07e037017df81fc08203ffe04101f807efc08203f017ff02080fc05f0407e02f00fdf810407e037fe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d80be080fc076037,0xe3a0e240e0e0daa0d460ce20c7e0c680c040ba00b720b0e0ae00aca0ab40a9e0a880a720a0e09aa094608e2087e0850082207f4079007610733070506d706a9067b064d061e05f005c205ac05960580056a0554053e04da0476041203ae034a02e602b702880259022b01fc01ce019f01710143011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x37c0c205f027ef81840be057e106e81840bbf40ba055026ee81f40c205dfa06102e8077e81840ba04dfa06102e8157081740aa04dfa06102e816f081740b604dc205d02d8156b00d803c01800b205602a0123640f205900cec8164092019f20590248067640c205900cf90308164033b206102c812708164092019f206102c8126c8154092019c205902a8067c81840b2055c205902a8127640b205700cec81640ae049b20570248067c81640ae049c205902b8067c81840b2057c205902b8126c815c0aa019f205902b8156c815c0aa049c205902b8156ae14fab8526ae12dab8467c81dc0b2057ab03580ec05e02c015c0a4016ab03580ec05e02c015c08c016d703b815c02f7c0ae04700bf702b814c02fdc0ae053023f702c815c02fdc0b2057023f702f81640afdc0b2057029d542935509ad5425f5508ce102e81640ab5406a01d00b805802a81480295406a01d00b805802a8110029740aa04500aea81d40b2055ea05d02a814e9e149a785069e12f,0xb920b630b340b050ad70aa80a7a0a4c0a1e09f009c209940966090208d308a408760847081907ea07bc078e07600732070406d606a70678064a061c05ee05c0059205640536050804da04c404ae04980482045403f0038c035d032f030102d302a502770249021b020501ef01d901c30195013100cd009f00700042002c00160000) else (0x5c426b71097dc425b71094dc42337004001c40dc06c03401400617007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061e207103681a6040e206f034f103781b40d3de07f037813ff81bc09e02fde06b02780bff81bc0d602ffe06f035813fbc0e206f027f1037813c05fde07f03881bff81c40de02ffe071037813e040fa071036f681f40da02dfa06d03280b7b40e206d016f1036813405bda07d03881b7e81c40da02dfa0710368137881b40ca02dfa06d03580b7881b40d602db48566d00e803c01c00d20660320123c81a4092029e206902480a7a40f2071034f903881a4053e40e2069024e90328124053e40d2065014f10348194053e40d2067024d842ab610a4d8428361097d8425b61094d842336004001840bc05c02c01400416007001840bc05c02c01400416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c0140041c206102e8167841be06102fef81fc0be057df02f815c09ffc0be057027ef81fc0c205f,0xcdf0cc90cb30c9d0c870c710c0d0ba90b450ae10a7d0a1909ea09bb098d095e0930090208d408a608770849081a07ec07be078f07600732070306d506a60678064a061c05ee05c005aa0546051804ea04bb048d045f0431040303d503a70391037b0365034f03390323030d02a9024501e1017d011900ea00bb008c005d002f0000)) else (if page < 6 then (0x1790a4de42837909ade42537908cde01f008003c81d80e806802c5e01f008003c81d80e806801c5e01f008003c81d80e805801c5e01f007903b01d00d005801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c7c81e40ee039f903c81dc0b3e40ee05901cfc81e40ee069f207703480e7c81dc0d2059f904081e40ef0207903b8166040f2077034fc81e40ee075f207703a81a6040f207703addc28f77099ddc22f0207f03c81deec0f603f01e00ee072033015aec0f603c01dc0e406602b00daec0f603f01e00ee06602b00dbb819c0ae037fe07702b80dff81dc0ce037fe077033815fb81cc0ae037fe07703980dff81dc0e6057f703c81dc06fe40ee05701bf903b819c0afee07f03c81dff81e40ee037fe07903b815ff81e40ee067f2077039815ff81e40ee073f503a815406bf40ea05501afd03a819406bea07903a80d7d40f207502af903a815406be40ea06501afa81f40f2075fa07903a80d7e81e40ea055fa07903a8196e2161b8855ee214fb88536e2149b88506e2137,0xc0d0bf70be10bcb0bb50b9f0b3b0ad70a730a0f09ab0947091808e908bb088c085e0830080107d207a3077407460717070106eb06d506a6064205de057a054c051e04f004c2049404660438040903db03ad037e0350032202f402c602980269023b020d01de01af01810153012400f600c8009a0084006e00580042002c00160000) else (0x16a09904a80567413209500aea8274132095b504e826412b9c0ae04f023c1140860076042678008002040fc07c03c01c00c1010408184083020710308106040f2061020c081e40e20418103e81840830207d0388106040fa079020c0410207f020c081fc0c20418103f81c40830207f03c8106040fe07d020c081fc0fa0718103f81f40f37f0bcdfc2e37f0b0dfc2837f08cdf81fc08003f81e80ec05e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f7f81fc0ee03ffe07703780fffc0fe07b03bff03d81dc07ffc0f6077037c081fc0ee06fbe85e6fa171be8586fa155be8526fa141be84a6fa119be03f010007d03d01d00d805cbe03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f00fa07a03a01b00b803cbe03f010007d03a01b00b803cfd03e81b407bf40ea05d01efd03d817407bf40f606d02efd03d81d40bbf607d03d80eff81f40f603bfe07d03d816ff81f40f606bbc85c6f2161bc855ef2155bc853ef214d,0xbfd0bce0b9f0b700b410aeb0ad50a710a410a1209e309b409850956092708f708c80899086a083b080c07dd07c707b1079b0785076f070b06a70643061405e605b70589055b052c0516050004ea04d404be04a80492047c041803b4035002ec0288022401f501c70199016b013d010e00e000b20084006e00580042002c00160000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x2f81700b7059029812c036f605f02e016e0b205300dbd81700b7059029812c036f605f02dc1640a604b00dbdc17e0b701bdf82dc12e037bf05c82dc12ffa0f505e82d7e41ea0b905ae082f41720b5f405e02e016a0b20520252f01700b50590290128034f405e02e016a0b205200d3d01780b50590290128034f505a825406bea0b905a80d7d41720b504ade82e416a035f505e82e416b7a0b905a8257b817c0b005782a814c08eef05f82bc05fde0bf057823efc1620af017fe83b417a0adbc05802b41540a404600b3b01780b005682a814802cec05802b41540a404600b3b01780ad055029011802cbd05882b405bf20e905c82a7a01700b00548298148088b805802a414c0a404400a3a01700b00548298148028e805802a414c0a404400a3a41720a9014dc82a4112029e905882a4053720b105480a7a41720b1054ef02f814009f04b023803db80bc050027412808c00e7c8364172099d805c028013209604a02236014009904b0250110018d805c028013209604a0063601700a004c8258110018d805c02801320940440062e413208900cec826412e019d904c825c1133209704a80676413209704adc82dc132097d605b026012e092043005b5c16e09700beb82dc132097b704f826412f720b504c82575016809804a8248108014d505a825402b6a09d04a80575416a09d04aea826412a015,0xfb60f600f0a0eb40e5e0e2f0e000dd10da20d730d440cee0c980c420bec0bbd0b8e0b5f0b300b010ad20a7c0a4d0a1e09ef09c0096a091408be08680839080a07b4075e070806b206830654062505f605c70571051b04ec0496044003ea0394033e030f02e002b102820253022401ce019f01700141011200bc008d005e002f0000) else (0xff05f82bc07ffe0bf05b80fefc16e0af01fff82fc16e0afff05f82ec15ffe0bf05d82defc1760b7057ff830417e03fff06082fc13ffe0c105f82bffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb057e082fc1760b7fc06002f41740b405600f3f017a0ba05a02b013803cfd05e827407bfa0bd05680f7f417a0ad04ede82d413a03dfd05e82d413bfa0bd05a82b6f416a0ad04efe830417a09dfd06082f415b7a0bb05680f7f417a0bb056fe82f41760b5bd05d82d415b820bd05d82b70417a0bb05ae002e416c0b40540260071f00c005c82d81680a801c7c03001720b605a0260071f00b905b02d015009801c7c03001720b40540260071f20b904c80e7e41720a901cdc82a4132039f905c82a4133f20c105c8267e41820b9054e082e4152099f905c82d4133720b505480e7e41720b5054dc82d4152099f906082e416b820b905a8267041720b5054fc82e416e099f905c82dc153720b70548267e41820b905be082e416e099c105c82dc153f20b905b82d6e416e0b504cdc82dc16a0a9c105c82dc16b820bf05c82dfd817c0b805b82c814c096,0xcf80cc90c9a0c6b0c3c0c0d0bde0baf0b800b510b220af30ac40a950a660a370a0809b2095c092d08fe08cf08a008710842081307e407b507860757072806f906ca069b064505ef0599054304ed04be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4008500560000)) else (if page < 10 then (0xf906c835c1abb20d706a8327841b20d706aff83dc1be0d7e106f83641afbe0d7063825f7c1ae0d304bef835c1a60c7df06c835c0afbe0d906b825fe41ea0d906af083741b20d5f406e03601aa0d20620153701b00d50690310128054f406e03601aa0d204a0153d01b80d50690310128054f506a831412bea0dd06a8257741aa0c504afa83741aa0c5f506c835418bba0d906a8257541a60c504afa83541a60c5f206d03581a80d3061024bc81b40d40698308124052f206d03581a60c2049014bfc1de0df067ef833c18e04fdf067831c11fde0df067831f7c19e0cb063ee034019a0ca0620230099d80d0066832818808c0267603701a00cd0620230099ba0cd0628237b41ba0cd062f403601a00c90630310111b00d006483181880880247403601a00c90630220091d00d806803241880880246b832418e047cf064831c08fae0cf064831f541920c5022e6832418a045d5066832418b0006082f81780b80580282000c105f02f01600a00204001820be05c02c01400408003041780b805802800810106082e4083820b905881070417a0b9020c041820bf020e082fc142041c105f82c4083820bf05c81070417e0bd020e082fc17a0b9c005f82e816c0ae04f00fbf81800bf05d02d813c03efe06002fc1740ae04f00fbf81800bf05b02b813c03e,0xf200ef10ec20e930e640e350e060dd70da80d790d4a0d1b0cec0c960c400bea0b940b650b360b070ad80aa90a7a0a4b0a1c09c60970091a08eb08bc088d085e082f07d90783072d06fe06cf0679062305cd05770548051904ea04bb048c045d040603af0358030102d102a202730243021401e501b601870158010200ac00560000) else (0x1c20df06e8347841be0dd06cc041fe0e106fff037c1b40d606702780bdfe0df04f817ffc1be0cf02fff837c19e09fff06f835c0bffe0df06b827f7c1ae0cf04fff837c1ae0cfff06f836c19ffe0df06d835f7c1b60d7067ff83841be05fff070837c13fc20df067827ffc1c20df067f0837c1ae05fe106f835c13ffe0e106f835f841be0d7067ff83841be0dbe106f836c19fc20df06d835ff01ba0da06a033013805cdd06682740bbfa0dd0668277f41ba0d504efe83741aa0cde106e82740bbfa0e106e8177f41c20dd04ef0837419a05de106e833413bfa0e106e8337841ba0d502ef083741aa09dfd07083741abc20dd06d8337801b20d606a0320130058f806c83581a80c804c0163e41b209902cfc8364192059f906c8324133f20e106c8167e41c20d904cf08364192059e106c8324133f20e106c8327e41b20d502cfc83641aa099f906c8354193c20d906a8267e41c20d906af083641aa0c9d906b82640b3f20d906b8167e41b20d704cec835c192099f906c835c193c20d906b8167e41c20d906bf083641ae0c9,0xc5d0c2e0bff0bcf0b790b4a0b1b0aec0abd0a8e0a5f0a300a0109d209a309740945091608e708b80889085a082b07fc07cd079e0748071906ea06bb068c065d062e05ff05d005a105720543051404e504b60460040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 13 then (if page < 12 then (0xf907b83d41d3fc0f807b83c81cc0d603b7c03dc1e40e606b02d80edf20f706b82dffc1f20f703bfe03e01ea0f207203500e9f80f807a83c81c80b403a7c03d41e40e406a02d00e9f80f507903901a80b403a7e83d416a075fd07a83540ebfa0f506a82d7e41ea0b503afc83d41aa075f907a835416bfa0f907a81d7f41f20f505afe83e41ea0d5f107703b01d00d005801c2000f107703b01a00b00384001e20ee07403401600708003c41d80e806802c00e1e20e905881c6020f107681c7c41da0e9038f883b41d20b18083c41da0e98083c41de0edf107783b41d3fc0f007783a81cc0ce0377f03bc1d40e606702b80ddde0cf05781bffc1de0af037f883bc19e0afff07883bc15ffe0f1077833ff01e00ed075039019806cfc07803b41d40e405601b3f01da0ea072033015806ced06682b40dbfa0ed06682b7c41da0cd056fe83c41da0adfd07883b419bf00f007483981c80c80347803a41cc0e406402a00d1f00e907303901900a8034748324152069f907482a40d3f20e906481a7e41d20c9054f883a41920a9f907883a4153f20f10748326000e106f03701a00a00304001c20dc06c0340140060e106f82840c301070837c0c301070837c143c20df0688186020e106f8347841be0d9030f0837c1ba0618083841be0dd,0xed80ea90e530dfd0dce0d9f0d490cf30c9d0c470c180be90bba0b8b0b5c0b2d0afe0acf0aa00a4a09f3099c0945091608e608b708880858082807f907a3074d071e06ef06c006910662060c05b605600531050204d304a40475041f03c903730344031502e602b702880259022a01d3017c014d011d00ed00be008e005f00300000) else (0x8083f81f80f807803001010107f03f01f00e00600202020fe07e03c01c00c00404041e20e1060c041f20e1060c041f20f1060c041f20f1070c041fa0f1070c041fa0f9060c041fa0f9070c041fa0f9078c041fe0e1060c041fe0f1040c041fe0f1060c041fe0f9040c041fe0f9060c041fe0f9070c041fe0f9078c041fe0fd07cc001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83d81dc0de05f01fbfc1be0bf03fff83bc1be07fff077837c17ffe0f7077837ffc1f60df05fff83ec1de0df8083fc1be07f8083fc1be0bf8083fc1de0df8003f41f40f407603700f90007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807c8003f41e80ec06e02f00f9fa0ed06e82f7f41ea0dd03efe83d41ba0bdfd07a83b417bfa0f50768377f41f60ed05efe83ec1da0ddfd07d83d41bbfa0fb07a83b7f01f60f2075036817407aff07d82ec0f70007c83d81e80e806c02e2000f907b03d01d00d803c4001f20f607a03a01700788003e41ec0f406c02e00f1f20f607a03a01b00b803c4001f20f607403601700788003e41e80e806c02e00f1f20e906c81e7e41d20d905cc041f20d905cc041f20e905cfc83d41b20b9f907a83a4173f20f50748366020f907a82e7e41ee0e906cfc83dc1ea0d9,0xecc0e750e1e0dc70d970d670d370d070cd70ca70c770c470c170be70bb70b870b570b270af70ac70a700a1909c2099309640935090608d708a808780848081807c1076a071306bc06650636060705d805a9057a054b051c04ed04be0468043903e2038b033402dd0287023001d901aa017b014b011b00ec00bd008e005e002f0000)) else (if page < 14 then (0x3841820990308104033c20bf04c818407e019e105482640c202900ce082a413204101480678415209503080a402b820a904a8104052015804201008203fe0feff81fbfa0fcfe81f3f60fafc83e3f2078fb83dbea074f883c3e2070f783bbde06ef681b3d20e8f481a3c2060ef817bba0dcec8363b2058eb835baa0d4e9834b9e0cee7813b9a0cce68133960cae481238e0c6e3811b8a044e083037e03ede82f3720b8dc80e36e036da80d3660b2d782bb5a0acd582ab520a8d3829b4a0a4cc826332018cb825b2e016ca82532a0148003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e6072838c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a60d2066032c194,0xc5a0c110bc80b7f0b360aed0aa40a8d0a760a600a4a0a340a1e0a0809f209dc09c609b0099a0984096e09580942092c0916090008ea08d408be08a80892087c08660850083a0824080e07f807e207cc07b607a0078a0774075e07480732071c070606f006da06c406ae06980682066c06560640062a061405fe05e803f001f80000) else (0x23401b3405a00db403a00d9a00d002da00d002c48026480a401324032009a40320098e027003c700b801e700b801e7007801ee00f003c50128016500a801650068016a00d002d1808f8017811bbefd179ee816f6d3164fe0146078c3051d1810eb014602ca3049d1804e8c1174600bf907083040f2061020f883841820710308107e41820bd03c810407bd20c105b81a4082037f906082d40f204101af4830416a06902080d7c41820af038810405fda0b705781b406e02fcb05b82bc096037017e082dc15e04101b80bfd41820ad03a810405bc20c1056818408202ddd06082b40ba041016fc838415207903080a7d41c20a903a8184053e20e105481c40c2029f106482a40e2049014fc830415207902080a7c41820a90388104053da0c105481b4082029e106082a40c2041014f082fc15206101f80a7d416e0a903a80dc053e20b705481c406e029e105b82a40c2037014f082d415206101a80a7c415e0a903880bc053820af054810405e029b705782a406e02f014ff838413207f0308067e41c209903c8184033de0e104c81bc0c2019,0xc960c810c600c400c1f0bff0bea0bc90ba80b880b670b460b260b060ae70ac60aa60a860a670a520a420a2a0a1209fa09e209c009ab09960974095f094a0935092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0x1ec0d604bde06b015ef035812f681ac057dc0ce027ee067023f7034819f4819404bb40d2065f605b025fb02d814ee816c097c40c2051e2051024e102881278814409b840a204de2051027e1028813e8813c0934409e04dec06602bf4076033fc07a03be2041018c101880a6080c405b880b40530406202fc405e029c405e02dc2041010c101080660808403b0404201fba03d00edd00e8036e807402be807402bd00a80376c0b77603b9f00fce8076d80efb00ee88146c406342021a2021c404344013880261004c200da200f8401fe00d8f007cf017803e7807c01f7807c01f3c01e007bc01e007,0x73d071c06fb06da06b90698067706560635061405f305d205b10590056f054e052d050c04eb04ca04a90488046804480428040703e603c503a50384036403440323030202e102c0029f027e025d023d021e020901f401df01ca01b601a3018e017901640150013d01290116010300f000dc00c900b800a300820061004100200000) else (0xbf05e82efc41820b1f105882a7041620a9f105882b6c415a0a9f105882bf041620afb105782a6c415e0adb3051d5828e9c1474a0a3e1060828784142099c105082678414209da104e82677c17e09fdf04f823f7c13e097dd05e82777413a08dbd04e82377413a095bd04e82567412a08dda05d02781380920456d82ef6c13f7609fdb04edd82767c13ba00b00500238118088d1058d882874411362089a1044e88236c411b4208d8d044e8823ec411f4208f8f044c782373c15e08faf04f823f3415a08dcd04e8236b413a08dc9054822724132089a904c82268c10f46085ee073019f7039814fd81dc0e7ac09602b,0x77807560734071206f006ce06ac068a066806460624060f05fa05e505d005ae058c056a05480526050404e204c0049e047c045a0438041603f403ab03960381036c03570342032d02e402cf02ba02a50290027b02660251023c0227021201fd01e801d301be019c017a01580136011400f200d000ae009900840063004200210000)) else (if page < 18 then (0x76028c11e02cb803c010007f03881a009e030a905181fc0e206fb005182380fe071037f402e01460880146f828c13c09804b815fe41d00d506803341920c60244001f20f606b82e014607d03c01d406b2803400e006e03501800bc05a0290045c02c014603901b80d76817e0bd0518287b81600a304700ba820f004001c40dc06c02800c2000fa07b03c017c0ae05181fbf414604101f80dc059fa0b005682a814808c0167483841a20a805181a3fc1c20df051826012f2807c83c41d203801800a404c008be05c028c0f207702bea02d014609c04aec02e01460a004b02200317c0b0051823805d0007883b01a00b003c81a4053700b00518220051fa0f106082c014602c80030417c0bc05c02c014602c8c028c13006102480e00400160047f03e01ac0b80518278130036d60518278130097f905c02d414604101e80b6e01600a905181c40d3600a3036810407a035f405e02d414603d00c8056f416a0a302080f7f81e00b005181b808203fa304481f40e206da304481f408203df907882e0146028b8058028c132028e106e83541740a304f7e03e01e40e405e02e016a0a301a7702c014607f02080fef00f804001f40f206802c00d40536007002000f206102f014003370078033414608003e81b80d0050f3051f5828f9c147ca0a3df06d834f7c1ba0dbf10708347c41a20c9e10688327c41a20cde106883374419a0c9f1068833f841a20cfd106783274419e0cdfb05f82efec17a0bb,0x10d310a4104010040fbb0f7f0f360ed30e550dd70d8e0d520d160cb20c4e0c050baf0b660b1d0aac0a630a2709d10995093108f508ac084807d70774073806e20699065005fa05be0568052c04f004b40478042f03bf0376030502a10230021b020601f101dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x25e0f004001c40dc06802800c2601267f41c20d806803040c005d8b81c80d40660320108045fa0e106c03541a00c105001838419209904b0250110018fe07802000fe07603881b80d005e02800f80617107f02000fe076037017807dd00d806a83341920880245c02d415a0a90530220051fe0b805b82c814c09601b540218108028c905c02a414608803c00a26010c08400c5b0218108036c804302100914105a00f007003501900900297107002000c205e02c0140041b00d506082d41400990440063fc1e20c105180ba820a304001e40b3e20c905180a3e817c0bc05d82c81553407882d01620a303a00e006a02900a4d016807402080e006a02d0148053381980cb051d1825c032017b5058028c13a02cfd06c035c1aa0a304f02500a80349602b00d804101a80c005a0240066a033018a0a3fd07883b81d00d005801c2500a803400e006a0300148017fc1e20a304680bac014608e03f810407fd80b00518230059600a304601f407a035f1051823c0fa06d026de02c014608c0166e03601aa0d206202d40a9fc0ee06002f416c0b005180bb6016e0a004c8250110018ff07083741aa0bf057828c13d2805401a007003001780a400fe20ef05181fc0dff20d50518264069b00d705b82a414009900c7c83c41600a90518267e41e20ee07083401600a90386c035416a0a905002641100189403e41e20e901c00dc06002f01480236016e0a9050026412c018f1076828c0dbdc0d7068032414608e03881bc05fdc0b0051813c01fc20dd06a828c0e206dd405c828c13809904af0837c1ae0ba04e02481154607f03881bc0da04db005182300e206d026f403041600a90530290133dc0a304680bbb819a0a303680b8059dc0a303881b409a02e,0x13e2137e1366131012b9125612001169110510af105910030fd40f7e0f4f0f200ef10e8d0e290dc60d8a0d4d0d1e0cd50c570be60bb70b880b4c0adc0a6b0a3c09e60982094608fd08c10878082f07f3079d073a06e40681061d05e105a5054f050604a3044003c2036c033d02cd0291024801ff01a90160011700c1009200490000))) else (if page < 21 then (if page < 20 then (0x1700a303c81a40936007002000fa06102c0134041f00f005c02c01460680145c028c12c07903b815ee014607903881a7b01b80d0062028c11804cff05c028c0ee03f01b70837c14607f02fde028c11202cbe03f010007d03a017009a041016ff83e81780bb05b828fe01ac0b805182580f2036a403200d005802b814009e0490045800fe07903081700b00500278082800c005182000c203c01c00a6c00e004001840bc05c02c7f835c1820b805180dbd01aa0c10518264069e20cf058028c05dfa0f9060828c069fa0f106082e014604001a7c83c41820a30144001f20f606c03541820b503c4001820bb05c02c0140040ff07883601ae0d0060828c0c10007f835c1700a304c81a4092029d605b028c13c09904b80de6c12805b02a007c03801b80d4060029013005802a008b082600b0038010006402c008e004c01840bc05802a814009a03801a8064011ac0ce063828f041600a30248027c41820a304080dadf164c13c09c00f0073f41f20bc05c028c0690007c83d81e20d806482e00f17c0b805182781300369481400600200070030011fe0f9060828c06db40c105f82dc1380920455602600d805802a80f007003501800b405202000c8030011ec0d605c028c130036b405401d00d003c01c00d406002901200500110006c034017a0ba051828013c060d604302100ad5c08604200bbc010c08403867021810804ee004302100c10007e83e81e80f007503901780ac03e7f83601ae0d206302580ade00ed07503901980acbc03e010007903401600ae04101bea0218108054cc04302100992e05701b806e03301800bc04c0170075a0218108034d006682b41520a00470223f41e20e106c0354140060c004302100815808604200b2000ff06d03041780b805802801380920457f83681820bf04e0248115f60df05f827012408a,0x14f914bd1459140313ba137e132812df12a31274120311ba116410f31082101e0fc70f7e0f350ef90ebd0e670e2b0dc70d700d0d0c9c0c460b940b300a990a6a0a2e09f209a6095d08f908b00859081d07c7070906c0062905b80589055a052b04fc04cd044f03f903b0033f031002e10263023401de01880159012a009f00490000) else (0xf107703a01c20c105801c3fc1e20ee0740384160070c005f82d815c09d01b80bffc1fa0f107703401600ad0387f83e41e20ee06802c0152070a0030010004101f00f00710007083541a00cd05002640c1b40c105e82d413c0920455f81e20ef06f82bc10007f03b017807dfe0f107083601ae0a00307403601ae0cf06482200919a0b005181f408203dff07e83e41ec0e806c03540f11804c01840aa03801a8064011820bf05181fc07ff20f705181fc0effe0b80518102000ee07403401600a303874828c0d2029b8058028c0d2028b803c01820a303e81a00c2030ff070837c10c08402b5801fe0df06782000c205802800831c146049023e0828c0fa071036fe83b01b60d0067833411804cf907a828c0fa075f906482e014009904b0253a41700b0054828c0d3fe0ee070834014608e02b812408f2e07f83c41de0ae05180f8060026f805402000f2074034016007003001480980114806401a00c20550280134092008cc06401b00d005c02c014009a0490220030011c20d1057028c07c02901370026010006102c015c09e03801b8080032008f9074035419a0c90440122000ff07882e014606102c8066000ff07c83a01ae0c905c01e2000fd07c83d81b00d505c01e3f41aa0d0064828c11807103680b7f41b40c105e827812408af506282f41680a304afe83841ba0860420132e01460a004c82580f206102cd8028c0fa071036f8828c08203f01bfb03581700a304c01e40efe20b805182640510007e83c41a00ad03c81a40537807e83d416a08003c81a00b0038fd05c028c128034fd05c02d41640a404a00d2300d705b828c12e05801c0080011fe0f705181e40ef780b805a82c814809d04c80d3c41920b8054828fe41920b805802a4147fa0dd0308177d01780b805180d35c1920b70548280132018b803c014608003701a00a0041ff05c02bc14607701b5000f206102080f8078029,0x15b81562150c14b6145313f01399133512df1261120b11b5116c110910a51069102d0ffe0fa70f780f3c0ed80e8f0e1e0def0db30d500d140cbe0c750c050b940afd0a8c09f5099f090808b2084e07ea0786071606c00677062e05cb058f055304fd04c1045d03ec03b0035a02e902ad024a020e01c50196015a010400a000570000)) else (if page < 22 then (0x1dc0e46e00f003f81c40d005002080be000ff070837019e0a003046013006102b810406e0190045240a00300100038018008a0814006002000700300114f02800c004000e00600236817e0b7057827813809204550018008003f810407002f01053819c06e02f014009e049003d0018008003f810407802f01050018008002080e006a02d0105e413005801c00800320140044581ae0b702b00d803c017009001ae00f003f81f40e206c02800be300e406a0330190098042016008803800d0050012500a803881240700290127f83e41d00e106c02e016e078b882000c205e02e01600a0020ce05701b80bc050027811807c03701800bc0532805401a007003501680a4011f407e03d81c80d4066032016808403a0115f81fc08003f81f40dc066032017808403e01100780380120057ec0fe07db883f010007d03a01b00b803cab03580ec06102c015c09e04900b46418007d02080f807003001050018007d02080f807003001053819c06e02f015c0a004f02480bf5816c07602f01600ae04601f00e006e02600b4b815c07f03880dc05e0260077f83c41d00e105802bc0e17807c01f40f207603401600712e05701c409e03e017809a800c004001f40820380168082000f1076033c1600af0387403601920c60620122500a803400e006e02f0148022820fc04001f40e806c02e00f2320c0040010407c0380180083681820bf057827012408af5078037410007d03881b00d0050026810406a030a0030010007f02080f0070037dd06a81840bb4806401a00b005502681240114806401a00b0050027812400ffe0f906082f81600a90500103541780b805a82c8148034f907883b01c20d005802a40e1d80e106d834019e0cd04601337019a0bc05002741290007e83e81d80dc05a81f230098030815c07003700c8023fc1fa0f9074035c1aa0788003f41f20f607402d41520788003f41f20f607402e016a078b803c010007103581a00a0030a001fc0e204101f00f0070020b803c00fe07103601a00a0030f906b82e0140099044006002fb80c1056828013a09400e5a02100e804401e00e00480140060027f03e81ec0cc064021008803c01c009002b901a80cc06402d010807402200f007002400a,0x195d194618e2188b182717d01779172216bf165b15f71593152f14cb145a13f6135212fb12981234119d113910af0fe30fc00f5c0eeb0e870e230db20d1b0cb70c610bfd0ba60b420aeb0aa20a3e09da09760920087c081807e90785072106be0668060505a205590502049e044803e40380031c02b8025401f1019b011f00960000) else (0x11503901a80cc064021008a300b404c01d00b003c01c0090034014004a5823009802c00e0034014004bb823009802c00e0034014004b4810804401200500180094105d01e807c03c01d80c80553c05e02800f806002000f805801c00c0045c413c05e01f008003e01600743014008c030013008002c00e006002000f7102800c004000e0060022c2050018008001c00c0044640a00300100038018008ab821808c02600b003801000797821808c02600b003801000794821808c02600b0038010007b0821808c02600b00380100079b821808c02600b0038010007bc821808c02600b00380100078c821808c02600b0038010007a0821808c02600b00380100079a821008802400a003001000596821008802400a003001000597821008802400a003001000594821008802400a0030010005a6821008802400a0030010005bc821008802400a00300100058c821008802400a003001000586840b0680142050f8418c046e406ce0b00186cc33d053009b3c1898290049890b5412c0169820f607a01d80e96a023811800e006594049022810c084009002800c004b24569049004ba183c80e5d08e2e0ea07301a80cdc58dda0e40325bc2d3827803d6f8b2a09c00e67632683080859d0c960c20216723248308085930c460ba01d6ee36283680b5bb0d860da02d6ee363ec634fec434eec234de9e33be9c33ae9a339e4a311e48310e222fde202fcdf82e8de62dfc9822ec5c21afc03b9,0x10b910620fd80f740f100eb90e550dcb0d670cdd0c860c2f0bd80b740b100aac0a4809e40980091c08b8085407f0078c072806c4066005fc05ca059805670536050504d40495045703e403b2038d0341030f02dd02ab02790247021501e301b1017f0167014f0137011f010700ef00d700bf00a7008f0077005f0047002f00170000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0x1fa0e106f836819e0c105e82481151806b03501820b905b02a410c084ae05401fc0dc06801c00dc06002f01480380114e06701fc0bc050027811805f1806082e4152086042015c0aa037fd07083601a00cd0608182fc0fe07782000fe07602f00dc05f5406a01e40e805c02a811006a0199a02d00f207402a80f006a02400cf083541920ad04302100fa071036dc01e008003e81c40d0050016de01f007d03c81d80e206802c0156e207d03901c40d406803301680aa04201d00a404401e00e00480140068c02600b005501a80a4032016bc03e00f2076034015406a0199602b00e206c01e00d405a02900653828c0ce06301b80bc056028013c090042013803800df00c204302100f1c20d505e02d414009d0466d03081820b004e024811c08a043021005dc80d406602100b40520250110048014006bc03e017207f03e81e40ec06801ac6013005702a80dc06a0198c02600b005701b80d4032014cc043021005a00dbc03e0100079034015406a019bc03e010007d03c81a00aa02900cde01f008003f81e40e806802b8157841b60d806b83541a00a00305c413c05e01f00bc04001f00b5f01f808003e81d00e205c01e00b6500a803400e006e030014801ef80fc04001fc0fa07403881ac0b9fc0f007783a81cc0ce03f81c6500a803400c005a02901300163009802c00e003201600a5bc2c982781393605b01fc0ec03801b80bc0520168003041780b705802800814e06701b80bc050027811800f2c05601b007803001680a4018005d806a83341920c60440122f00f804001e40d005802a810406b0007e83e81f20dc05d82d40f940060020008203c01b80c0041fe0f605d82e016e0b205300da3009802c015408203501000640114007f830017e0af04001040700300107e83841ba0ba04f02481159808604201840ba0558c026010c084030815408203500446013006102a810406a01900446013005802b810406e0190044a015006802080dc05e02900460828c132028fc04302100f9fc08604201fa6412e08400bfa82d40f2075ce064031c147e20e9034cc8224091fa0ed036ddc0e406a0330190084022,0x184d17dd176c16d51671160015aa153914c8145713e713831312122c11c8116410f3104110050faf0f250e9c0e2b0dd40d700d340cd00c5f0bee0b8b0b270ab60a5209e1097e091a08c30891082007c9076506f4069e062d05c9056505020491041303bd03740303029f023b01d701a80179014a011b00ec00bd009b007900570000) else (0x4001fe0f1074034016006f02780be000e106c03401820b8058028012408a0300103fc1fa0f607083781ba0c1058028012408a03f0103f81f00df04001fc0f207402c013c070037017de01f007f03e81e40d005801a80a76817a0ba04f025412408ab803c00fe079038813c060029b082180ae04601b80a401c007f907883601920c40440122900c803401600a004900a8016900c803401600ae050024801e000fb070836c1a00a00304a015006801a80c00520260044a015006801b80d405e0290047f83f41c20df068030417a0920450182000fd070837c19e0c105c02c012408a020548224031fe0fd070837c1ba0ba049022bf41c20cd06202b409918070828413005701c00640280088003e41c20dc06802640c17007802000fe071036013c0610007083601aa0cd050018380130080030815c09e03801b80640110007883b81d80e80387f83c41d00cf06081c2980fd07083740f807102a813409202da0020008203e01c00d406001da804c01a00ae03501800a4040019002c6013005701a80a4040019002df81fc08003f81e80dc05701f4b815c06e01f00c005e029003f083601a00c104302100e206d03000b6a80d403e81700b005502200d40330007c83a01b00b803f81dc0af4c07083741980c9062821810807102800b6000f907a036017007f03b815f77188c18405a02100ea3009801c009404001900b002000b0007e83841b00d706803041600af04902280c0040e2815409b7105401a006e02f0148067741780b805a82c814809d01a4b015807102680f006002d0125702a00fe06e03400dc06002f014806401d2807c83a419208604201a006e02f00cca015008604201a006e02f00cca015006801b80bc0520199483c010007f03881a009e030ae05401fc0dc06802780e006e03001780a40110007083601ae0cf05001825c0ae03f81b807603001780b401d4e06701b80bc050027809c00f2907801c40dc06c0340140061c20d005802b413a08e0447a02f016e0b505202500697e07f02000fe076038817806e02ffd06d02f41740b504f0248115fa0da05e82d413c09c049022a9c0d7067032418e07f02f014009e02fa603601aa0d0066032418c08803601700a004d0240032a80d403a01700b0055026806400b1804c01600aa03800e80640117c07e02000fe07d03a016c0aa03c,0x1a8f1a1e198618e2184b17da1784172016bc16661602159e154714e3147f14021377135512f212a9123811e1117d112610a9105f10160f980f340eb70e530def0d8b0d0e0c9d0c390bae0b4a0afe0a8d09e809c5096e090b08a7081d079f073b06e4068005e90592052104bd0459040303ad033c02d9027601f8014600d500710000)) else (if page < 26 then (0x3f81f00f006c0340152099049022810c08403b017808203e01af0837c1ae0c0043021010007903881780700370107203501900c50610218109d80b0055023010c08402080f4059da0ad04302100e206db003fc1be0cf04302101000580280082e20c804c01dc0d005802b81400920380100064011920c504302100a804cb0038010007f030817009e020b604f026012e0920430212300b404c021810807903081540110007883a019a0b005681c3c0180041018fc03c0180041018d2019005802a814009a0490230022000fd07c83d81aa0b804c81e3681740a104c8248115fe0b005782a814c08e0174041fa0b005682a814808c0167e83c41d00d006682c01020708003fc1ec0ee070035819c0be04f01f80bd2e05701c80dc066032010807c03001780b404c02200900280097807c03d41000790340160082035cd064831410c054f106782f815e0a60177e83c41dc0d005801e40d2029fd07883b81920a90384a01e20e906480e006002901300223009803c815c08203700c8022900e906401e40a004902300640114807c83a4152058028012408c00898030816009e038018006402800e00600233815c06e02f014009e04601f00c005e026d606401d80d006102c015c09e04900b00225007902480dc05e0290127002000c205802b813c08203e01e00e00614003e818408203e01e00e0061fe0f9078835c1920b803c58026c0e005b01c40c205802b814008e04101b80bc04c02000cd801c008003081600ae04f01050018007d02080dc06002f0100066000fd07c83a01b00b505481e2f00f803f81e40ec07102c00e00530007c83d81b00d505b82d40f141027812406002f010003001141038813c06002f01000300114006001e40c204101f00e00610007f83841b00d005d027812408d0450183fc1fa0fb04f027012408adf06e82e813c095049022a900c803401600a0049012802000bfa0f107403841600ad0385b82d415a0a905302200510007883b81d00b004781c2e2086027812406e02900b002000f1905400e00600290130090011f20f107483200b005002481180700300148098011c009803881840ae04f02080e006e01900446013007902c015406a01900b4a413005801c006402c014f804c02000f205802b815406e03500cc001c20dc06d833c140060ff07e83c41da0e106e830414009204501800817807c01f40f2071034016006a019,0x1b461a7b19d71981191118c8184a17a5175c16f816a2163115da15ab156f14fe149a145113fb1397133412a911dd116c113010e71084103b0fca0f660ef50e840dfa0d700ce60c8f0c050ba10b4b0a7f0a1b09aa094608d50871080d07a9074506ba0664060e059d054704f1049a042903c503210297023301dc015f010800710000) else (0x7883a01460990147883b410c08403e0132e00fc078021810808003881a00a002d80035c19e0a305002640c1f20c105181c40d2049f906483041520a3f90740304146028fc066021810806102ef7033c17c0b005782a814dfe0c1058028c0de02ea003c01820a805182000d004101f00e005200da003e41820b8051823010004101f00e00600209403041620a303400e006e0290047c82e01460a004c822006e01f00bfc835419a0a304c81c40d20298003601aa0c105182780c000d8003601aa0cd060828c0c1aa0a304a806402b0006e03601a00c10518182c008003e81840bc0550248036c008003e81840bc05802a8140041f20ee06803041600a30348124053fe0fd07c83a010c08403c01580a9fe0b0055029811c08604200bbf41e20ed060828c01b820b50518230059f808604201e40ea035fd07883b410c0840168036000fe07c030417c0a304f01fc0c0036006ff03e01ac0c105f028c13c07f01b7f83d81c20df06082f81720b70590298146036c105e028c11802c8003601ae0c105182780fe07903000d801bfc0dd06d03601a00cd06082f016e0a304f01fc0c1c20d1060828c01bfc0fc07d828c0ff4e070834414607f02f015c0a002f9d04c825410c08402a7c83a40e20699703fc1e20c105c028c14003e01e80dc05200db083fc1820b905182640f206101f00dc01b1804c01e40c2038010006402c008f906082e014608c02080f6500ac054028c0d003801a80a40117007802c014608604202000fe07103401400617807c02000f20760308124070029c105181e4072037f907883b81d00c105181f80e004f02080bfe41820b0051823008203d8003e41e20ee06482c01460709702b810c084037013c07c03701800a6000f906082f81700b0051821810804101ed201900c505182181080680308160011e80b8051825010c08401a7c835c1700a304b0218108036a003e41800be05c028c10c08404001040700300178083a01b00d606803381920a30440122800c0051821810808002080fc07003701a80c00412e07f83c41de0a3043021007c03701800a7fc1f20be05c028c10c08401b6082c410c0840177c83241700a30440218108028f905c028c13208604201fc0f2077f806c02e012408a04302100e2069,0x19b7197b193218b4185d181417d8179c175316fd16b4161c1584151314a3144013dc1385134912f2128e121d11ad113d10da10911055100c0fb60f2b0ebb0e240de80d5d0cb90c7d0c410bd00b870b580ac00a3509c4096e08fd086507f407b8072e06d8067405f6056b04ed0497043403820312026d01e2017f014300e000700000))) else (if page < 29 then (if page < 28 then (0x1600a303c81040734107c03841b00cd064828c10007d03400e0040008b9054821810803601a7f030017e0bd057027807d4107c03c01b00b105182000fa0600280106c415208604200bae00fe07802c414608003e8140092041ee051821810806d02600b80597007802c41520a304001fc0fa0500185c01e00b105182000fe07d02781240617007c83c01b00d7058028c10007f03e81800617007802c014608003f81f40a0030f905c826410c08401b5c01e00b0051823810006c02780c3fc17c0a304302100de02eb803e41e00d806b828c140080036018009e0308003601a00bf05e828c14009e03078828c03e00fbe04001f80f907b03c41d00dd06c03401600a304001f40f005c026810406ba80860420164032015f90518284051f20b00518220051600a304401040720198003f41f20f606c02e010c08403c0152000fd07c83d81c20d005b82640fa0780304a015003801b80d405e02d0148023041720a301c80668210007f83e41a00b005181c007c03801b80c005e0290047c830414608604201f806d4107e03d81e20e806c033014608604202000fa07803601840bc03c006cd01f20f505a028c0fa03c01c00d4064014f906b828c132036d404302100b2057024ff83e41b00d0051828010c084030015a820fc07b03c41d00d805182000fa07803601840bc04d01e0037e41720b5043021006df20c9058028c0517007802c014608003e81c40d005001874036019e0c904302100ac04800c7883bc14606fb005182380e206f0177e03e41ea0f207203501680a303eff83e414609904b00dae00f9078035414608804001f40dc048006fc83a01aa0a3044021810807d03881b4091f20e806a828c1100860420130091f20a303081640920348c03fc1f20e806682c414609802c80e002c00df9074035419a0a30440122c415e08604200b2e00f005b82c41520a304c82000fa0790285882b410c08401746014609802c00e002c00df1058028c01a005bf03f81e20b005182000fa06b02f00fbc41460790348196c014607903881a77716fc18405a02100ebf41600a304600b3b817c0a301778828c0f2071034f8828c0f204101cfe83c414608c0165801c00a304001780b000d,0x191d18e1183c17f3179d171216d6165815f5157714f9146113f013a7133612e0124811d711a810b5106c103d10010fb80f3a0eaf0e3e0e020d430ced0c070b7c0b400af70a7a09ae0965092908ab083b080c07c30753070a067f05f50585053c04a4044e04120387034b02f402b8023a01fe01c20176013a010b00cf009300570000) else (0x16502500a8049022810c08403400e006a0300148048014006be03c41da0bd056828c10007d03a01840797807c03c41dc0d0058028c10007602c00d405365012408a04302100aa0490228048014006c105e828c07a035f406c03541880bd04e8153c41a20b005181fc0df0007883a01820a303f81bed0150074034015407803501800a404801900467032014607f03401780b0057028012405e008d6064031c146049d506082d41460990240062e014609903f81e40ef7807c02000f207603a01600532807c83c41820b905181a00700300130022e00f003f81c40d806102800c005ffa0ec06082c014602ca0828c03f650146019004f4036019e0c904402181080560247c828c13204101e80b6ca032012408a043021002400a004d94049022810c0840248048014009b2809204502181080490090028012006b805180fc06e01fb802e0146079030810407e01fc804302100c2051fd07c83a01b00b805181fc0f007702bdb82c01460990146b82c014609902080e7e41ae0a3043021006c018f106b833c1920a304c81e40d32805c82dc14606801c00c005a0290130023b80fc07203801bc0cc0640270108056022a083fc1dc0d006683241600a303c81c00820300148090018008b280a3014802781828f77165414601fa30308144051600a3046021810807c016460146098030812408202901000580112807482a014603801a80b4052008b803c01600a3043021010007f03c81c40a0030f10518064013600a3030814405d9c08604201840a32806082f81780b0054028c0d003801b80d4011820b905b828c0134107e82a414604f02680c004000e0045f81fc0a905182000f207102f015c07d9e0a304481c40de02e8c03f41f20a304c815c0aa04101480800320160047b035817c0b7059029814609e04c00dad010c08402080f405ba80a304e026012bfa0c105180c40531806082e41520a304c012403e008e10688218108048fd06c030414607903001640aff20b805180640139e0b005181c40de02ee8058028c110028a083e01ae0a304b02000fa06802080e006c01c00c8054010006f106682c014602c,0x1845178416f9166115d41598154214f914a2140b1374133812e21299123511aa113910f010cd109b102b0fe20f6f0efc0e7c0e400ddc0da00d230ce70c9e0c480be50b5a0ad00a0409d209ba09880959090308850814077c074d071106d5063d06010583050504bc0417039a0351031502d90268022c01c9018d01440108003c0000)) else (if page < 30 then (0x6222c9827813801e00e4641f20bf05d02dc14607f02000e006002f0027f03e017c0b805180da000f907403601ae0c105b81e2900c804302100d00580280118011fe0a3020005c00f4603500f006402a006d885bf061010aca828c07401ea804c01840b004f01e80e006002d01480980320140070023c41820b0051821810807c01678028c0817107702c014605002780c004000c0046082c014607f03881be980e806c03301920c505182340d805c0280134091f20f006082c01460340167e03c01820b005180f406b0007e03c01b00d006082c014609e03000b2ca05c41900a304c01a00c205001c00dfe41ac0b805182600fe077b803e41e00d706082c014607f0340140061f20d7060828c12c036f406a030417a0b8051826010c08401a5940a4032012408a04302100d0058028012402a012005001b741a80a304c0256e00f006082c014608003881a00a004f0184a01500a303400d405a019c1058028c0e206f027e0828c0f2071034e7830414607103780ba8c132040fc07c03c01820a304c8134078035fc07802f01600a303600b3f01e00ed075039015a08d0367e03e41ea0d405a028e8c13207d03881a40c205d014fc83a014608804302100a804c0245c01e00c105181fc0fa0610187083740fa05db7c5a72c9828c13c05a01d00780396007c838014609904001f40a004901a0083f81f40f606602a813408a04201100780380120057f03c01de0d1051813ffc1fa0df06e83401820a30307f83f417c0bc05d82c815409e04e02481157906401a00b005502681240117c0a303881bc09fe00b0054028c10007f03401400700290120023c015008003881b80d005001b80d405a02901362105182740b403a9401a006e03501800bc05a0290047c02a00fa07903b01a00b003701780a4011fa0f106c03541460a00306c828c132059f106f03601820a30306f833815c08f045021801d5a01472c07e83c41da0c105180f00600249604001fe0fd07883b81a00b005181c007803001680900190007883b81a00b005181f40db0007883b81600a303c81a7c41600a3043021009802c9604001fa0f1068030414607903480f006a029e806c034019a0c904402180a8048,0x190318b7181f17d61772170116c5167c164a1618155a14f714d51457140e1369131312bd123211b2115c10d11088100b0f4a0f0e0e830e2c0de30da70d5e0d3c0ccc0c760c130bca0b670af70a930a6409f1096608c3087a0817078d072906ed065605bf0580050f0485042f040003b70361034902d8021901b5015e010800700000) else (0x3f81e20e8064830417e0a304302100fe06002b810007c02f014d9409702dc15c0a805181b80b004001f00e005e02900b4dc15c098037016007c03801800bc04c01900b0023e01d00bf05b028c0fe05702000bc053b00a302000a6000f107603a01a00b005181e40d39c08603701780ae0500278098032008003c601720a302c015c08002901000165208602b813c08c02600c802000f760a303e81b409a040c206082e415208604201e3741780b005182740593405a01f40e803801a80b40520149402a007003501680a404c008fc06a03041720a304a00d3041720a905181d40ab46040014809f581900a303c81d80bc05802780a402c008f406a030417a0b80518260124086042015405202500c8017fc1de0df05f02dc1640a604b00daf00f806c828c10007f03a0100070029aa035014607d02c013408803500cd201ae0bd05d028c0f20680268102ca828c13db00a30248114080005e106c835c146045002d181840814603500c805400d6501f20b8051824811408604200d0032015009002800da8086042006402a005f905c02dc14604001b007802e015f905c028c10c08402a00d0032015f906a82e014603400c8057f01f00f207203501700a304a021810807401a74035c1aa0d0067833419208602a0122e014609603f81e40ef0007c82dc16a0a303c01840b2019be058028c11202ea8028013407003501800b405202601000380119c08603701780a004f023009802c008003c6014609802c00e006e03501000640111805182600c205802480e006e03501000780320088c028c13005801c00dc06a02000f006402e008a304f810005d700af051827808003694046015009803b80e006e03501800a404001900a002000b4e06702f814607f02f014008c040d7067031c146047f105f028c0fe06f027f702f814607f037813eca828c13c01e8c03a01a00a304c02200c204f02380a401a007be058028c09e00f8003f41e20e806682c00e16007002000fe06102c013c0416007002000c205e02c013c041bb8c42593061028c13c05a02100e803c01c,0x17a616db16271582150514d6146513db136a12f912b0125a121111a0113c10e6109d106e0fe40f260eb60e380dc70d560d310ce80c9f0c7d0c410b8d0b440ad40a640a0e097708fa08b108400804076d06e3066505c0052804f904b003f10380034402fb02b2028001e801ac015500f1008d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1977 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<12542 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<12542 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<12542 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<12542 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<12542 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<12542 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<12542 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<12542 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<12542 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<12542 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<12542 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<12542 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<12542 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<12542 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<12542 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<12542 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12542 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12542 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12542 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12542 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12542 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12542 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12542 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12542 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12542 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12542 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12542 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12542 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12542 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12542 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 57, refAt (1920+i.val)<12542 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1977) : refAt i<12542 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_15 : i<960
  · by_cases he0_7 : i<448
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
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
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
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
      · by_cases he19_21 : i<1344
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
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
    · by_cases he23_27 : i<1728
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
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<12542, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1977) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<12542, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1977
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96507148228c113a03f7030080bfc154e0993029c82e441eaa029107974180610160809000c80fdc131e0ec307b483cf4133e04fb07748225c131206790431813dc0b260ecf028181d3c0a020961011a8259401c609950282821f410d60865017782afc1956029b05c8811c60baa0437831b80f9207ef0f690405820241e7a099f028181d3c0a020961011a813ec132a0ec304b282f8c05ee0f690405820241e7a099f028181d3c0a020961011a83b0c12ca00e3027d826540a0a0f510774838a41312087d000582f8c004e02f9017f81e6c00a603598553800c41d0900c1876183da410160809079e8267c003204fb07748225c131206790431813dc0b260ecf028181d3c0a020961011a8259401c60995028283d441c52074703a281d0c0e820a5f04ac811bc08ca046d023881f141e860b9f05c883d54001600c105dc8009c1dea0793059c800d40282033385a88014a0183074f0405820241e7a099f04c483ba410fa0ec304b2801b405ee0a430640829f2014702b305e98012605ee0abe800cc3d441dd208090405826241e7a099f033c821f41d86096504d38006414be095906e581f140092046b0236811c412c6001f01ac826540146074f0159802dc017a00bf006082ff418420a4307434028e1012080b04c483ba412b207c507618259414be0dcb07b483d441e7a099f044b838a410fa051d020e82584131e0bd3002a801b41cc60a4306aa401261012080b04c483b0c12ca0a5f06e583da4134e01cd07a883ba41e7a099f033c8218c1c52087d024f80fb4131e033301ac8265417a6005500c9801241546051d07ab82584119a0e0105c88264c02720f468024c2024101609a701998262414be0ee9079e8267c0cf2087d04318127c07da098f07618259406b2099505e980bdc012e006d00058007c1cee095903e28372c1ed201cd03a7814b40566029905f18012401160e8700518342a06b3080904058269c1d860965000f83da4039a0ee904c483cf4133e0679044b8218c1c5205130288813a40e9e0593057d80acc0ac60f4f04d040cce1016080904c48297c1dd20f3d04cf819e410fa0863024f80fb4131e095903e283b0c12ca0dcb07b4807341ea20897071481d1c0e86096304df826cc081a074f01998144409d2096102c9808d418c60d4b052040cce1012080b04c4826cc0e9e0a5f04b1810341dd209bf079e8267c0cf2087d04318127c07da098f073b825640f8a0ec304b28372c1ed201cd07a88225c1c52086b04338265400160299052083a1c11a2033302c9823741e95033387748245c1016080904ca81d3c1e7a099f0761825940c6e0b91075980c7c06560333019c82ee4069b018f008cc069405e1001987b48202c10120ec304b28269c039a0ee904c483cf4133e0679044b8218c10fa08a3044f821ac10ce0b8f073880064093a049f06e580fb4131e01190208810340e9e02ab02fe80d34137e0d4501fc8252c10aa059302748265417ca0299017b83d22069b074f04058202413120f3d04cf8218c1dd2087d033c81274093e03ed04c783b0c12ca0dcb07b48269c039a0f5107148007c069a051104ca8321c17ca0357002a82e441eae08cc81a6c2024101609a7076182594003e074f015583ba413120f3d04cf819e410fa0863024f83da4039a0897071481d1c0e860961029680d34046a04e904ed83a640b260c8505ff82e42023308090405826241d860965079e8267c10c60ee9043e819e4093a0dcb07b48269c039a0f510714821a410ce0963000f80b040092096101a68276c0f8a011905da83db40b7a0d6e81a6c2024101609a704d08080c0fb20143078a80356036e01aa8024c202410160989077483cf4133e0679043e8218c093e049d01f68263c1cee0ec304b28372c1ed2051d028881d3c086e0995064580a64012e02f701778012417dd001984048202c171e0f69076182594134e01cd07a883cf4133e09890774821f40e8e074503a181d0414c6001904d28276c1e36046704d083d0c12c6020300668007c05820ac5005b80524028600bd059c8258417720511079b400661012080b04c482e3c14c60ee9079e8267c0cf20e7107b483b0c12ca09a700e683d44112e0e29043e81f141ee20961000c8258c1ed600cd000f80b040a2600b704ca802f405020f6d001482f9407aa079d04ec829fc1aaa0b9101ac8293c04e9001984048202c134e0f7104c482e3c14c60ee9079e8267c0cf20e7107b48218c10fa0ec304b28100c1766046901fb826b4118e0a6103008144c003200d507694006610160809079e8267c1ed2051304ca826241dd209bf023483d0c08ce06790431821f41766040304b081f14171e0a63076182594039a0f51071481d1c0e8a074303a081c440032001d079a82ce41b2a014101a6801941e9a0b5281a6c1e3c0f22002701a68057c0e27034700d3c069c02b507118405820241e7a099f07b48144c132a0989023483d0c08c204670201825840f8a0a6307a883b0c12ca0ee90714821f40bde006d00af83bf400ca0f6f06ca8001c0282079105a58012402a905ef84058202412ca0bb905f28003c1a2903f784048202c1312046907a18119c0806096107b483b0c12ca01cd07a883ba41e7a099f033c838a40e9a074703a281d0c0e8200cd000f80fdc19760bdd030e8144c132a05ef003682ee40052000703c782ce4028e0b6482f7c202c10120f3d04cf83da40a260995076182594019a09890774819e410c6087d05d981f141ea20897071481d1c0e8a074303a08228c113a086704328019418820f6f03c681e3c1672071101e082a7c0e260029000380504104e063102f782d2c00660d4c865dc202c10120ec304b28007c019a096103e283da4039a0f510774838a40e8e074503a181d04046a0f730032831040f1e0791059c800a400aa015f064dc326c19750f7384058202412c20235076182594003e00cd07b4807341dd20e2903a381d140e8607410036801bc02ca0bb90014832ec0f3a0761063582ce21ee30809040582624171e0a63077483cf41ee1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x99f000c8140c0e9e050104b0808d41dd2089704c4819e410c604f702c9813ec132a05050761825941c52087d03a381d0c01820b8f030080ab40596096305d9811a408c2085305cf8211c1722053105e583a9413250601876183da410160809079e8267c003204fb07748225c131206790431813dc0b260ecf028181d3c0a020961011a826540a0a) (ReplayFast.packedGroup 0 0x1acc08d40a0a0ec304b2838a405f602ff01ac82fba01830f690405820241e7a))))
def a0 : List (Nat × Nat) := [(12,0xe806b028c080029), (36,0x8c83e00fa07903b01a00b0038), (81,0x7c02600fa07903401600ae05501c00dc06a019), (96,0xe805f828c080029), (106,0xa783580ec05e02c015c08c016), (140,0x2f00f804001e40e805802b814c070017), (211,0x2900c802f81600ae050024811002e008), (409,0x4201a008803801800a404c02400a0030010005), (422,0x2f015407c035010007903a01700b005702a80e002e014), (428,0x5e41e20e106c835c1900b4058028c10c08403c81d00aa04902000f006a029), (507,0x1ae0a303b010006a029), (539,0xfd07a03b41ba0b50590290128034), (568,0x2000fd07a03c41d00dd06802d41640b005202500e0034), (759,0x2300f405c028c13005802a80e0052016), (905,0xbf05201fc0c804001fc0ec06e02c015c0a004902200f802e008), (1613,0x14809403200f206802c014009203701780a4010005)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8f04c982e441ebe02ad00b780a4c06ae00eb818080bc200c300190405820241dd2000f04aa8258413120ec304b4825941c520e0f020c8263c081a096306e5827540e9e01e1079e8267c0cf20897043e81d1c0e8a074303a082fdc1ea6000b06018322c134e002704a58006c0f26078f03cd81e7405320b8707438361c1c0a05d5040f8209c122e00eb059c8050400c20b4d0180800e4119a0e0105c88264c02e301f900b7403ae1dd20db10405820241312000f04b4800640832098f02068258c1d86096506e583cf4133e0863043e83c341dde0f1b02ac80ebc00e203d50244811bc12660b8f0075830640137009b0045401861dd2080b040483cf4133e089704c4821f40cf2000f04ea81d3c1d86096504b480064081a0963000d80a641b0e0b8702ea8245c1d0e0db104aa82584044a0d91020c8263c00160f5306e5807841c52074b03a281d040eb6014100ca82e3c055a02f101ab82e44119a0cd9064c800e413260b4f05aa82d5c02e2016f0030802240fd208010165c1f54032f00730540406561012080b04c483ba410fa000f07028209c1e7a099f044b819e40baa0ec304b2825a40032041904c78002c1ea6040d04b18372c13aa074f043181d1c0e86095904e78155c158204fb02c98320c17220eb3049b82fc4032a0197004580296014a0990814cc2024101609890007825a400320f53020c8263c081a09630761825941b960ee904ea81d3c12aa096100f083cf4133e0679044b8218c1c52087d03a381d140e860741014c80bbc018202b505c78273c0aae04fb02c9831ec17220eb3016582ce402820155017cc066417e102cb8405820240e86074704c483cf4133e0b8f0774821f410c60897033c8164c18f60b910451822841e1a0eef04208210c08de0657014dc0c4c0c4902998405820241d86096504c48003c12d20019020c8263c00160f5302068258c1b960ee904ea81d3c12aa096100f0838a410fa074703a281d0c0e8202fb017f82a9c02aa099300a08380416720eef00f2c01c401d6008a800cc3ba41012080b04c48003c13aa074f07618259412aa096100f083cf4133e0679044b8218c1c52087d03a581d1c0e8a074303a081d6c14be0c7d04e88126c093a09ff05c78006409f604f704ca8164c10a601e5000580a641cee00c1019c80bdc060a02ff07a28264c0a720531029e82e441362084701ab8258c064a08ed05dc8300c187a07ab06008006c06220f3f0542407961d86074303a38202410160989079e8267c10c60ee9044b819e410fa0c7d000c813ec09ee059307678003c13aa074f045182274131e09d7068a80336171605f4800cc202410160a5f05c783ba4001e095504b08262413aa074f04ff83cf4133e0863043e819e4093a074303a38225c18fa0ec304b2807841c52074503a08228c113e09a7029680aac09d205fd02c9826b410b2001f069183d0c00320bb9001481e74019a02ff063583b42019b0ee904048202c1312000f04ea81d3c1d8608a3052f8227c171e09a70155817f4135a0d2304b28007c1c52095504b0807840032002903ce83cf4133e0897033c8218c0e860747043e831f40a5a04e902c9827c412d20865043380efc103e03bd04ff81274093602ef055f82e4418c2044d02f5839b41302064102e3823a200330ee904048202c1312000f04ea81d3c1d8608a3052f8227c171e09a70155817f4135a0d2304b28007c1e7a099f044b819e410c6074303a3821f418fa095504b0807840a5a04e902c9827c413fe01b1017b806ac157e0143014d82e42001f0ee904048202c13120f3d04cf819e410c6087d0761825940e9a0f5107b480064170e000f05ee8165c0c22060303038140c0a260525052f81274135a09a704ca82e3c019a001f053180b040bde0055005e83084016e00e3823382692001f0ee9000c82e1c1ed20f510405820241e7a099f0761825941c52074703a281d0c0e82089f044e8038c0c2601e5000780bdc05f202cb01dc8168c009e050103cd81f14134e002907b183c6c003a03ed87a182ce20597000f017c80bdc101608090761825941ed201e50071800641ea20f3d04cf83ba41c5202cb028083324134e079b03e2800a4134a0f1b000f83c620597080b040480b2c132a000f017f80be41d86096507b48079400320613007183ba4170e0f5104c483cf4133e0679044b8218c1c52087d04518227412c2052d0553813dc13260593070083b3c0a7207c905c88014c05220031079740b2e001e0307017f80bdc101608090761825941ed201e5000c8184c01c60ee905c3826241e7a099f033c8225c10c60e29043e81d1c0e8a074303a08227c113a04fb0288813a4134e096102d18164c07720a5f024e82e3c10b202ab04f883d0c118e001f05dc800a40356079d00a383b42001f080b040483b0c12ca0f6900f2800640c2600e3077482e1c13120f3d04cf819e4112e08630714821f40e8e0743044f82274001e0995027d8144409d209a702d18164c07720a5f024e82e3c10b202ab04f88231c157e001f05c883d3c05370c6104d04003e00320f69030983ba4170e080b040483cf4133e0ec304b282624113e089d016580ee40b46050104d38003c17c60bcd0159826fa001f0809040583da41e7a099f000c8184c113e0ee905c382274059603b902d181404134e0ec304b28079401c60f5107148262410d6086504c78101407da096301598007c05de0abf014d82e4407ca0e11000780d661912004e8165c00641ed20613077482e1c1016080907618259413120a5f05c78030413ae0b9101ab82f2a01830be3016582f3200330f6907748202410160989079e8267c0cf208970431821f41d86096503a381d0c003205030280813ec09ee050503a782584132a0593011a80304093a049f01f68214c131e0e7701fb80d64179a09bf016580ad4171e0c7b032b82e4418d208810759832040a9a0ce9022e40d661016080907b483cf4133e0019027d826540a06074f04c48218c1dd2087d033c80304093a049f01f68263c05320e77028080d6412c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x55902ad814d4171e09a105c883d0c055a07d9014980d5c16720c79017880514134a0303055783c52032b080b040480184132a09890007825a40032041904c78103412c60ec304b28372c1dd209d503a78255412c201e1079e8267c0cf208970431838a410fa0d95000282f44004e09a703ce813ec1d260d5b05368314c1e82097702ac822bc0a6e) (ReplayFast.packedGroup 0 0x7e612ee))))
def a1 : List (Nat × Nat) := [(7,0x28c080029), (12,0x2e0146040), (48,0x8c028c0aa040), (77,0x9782d00e803c01c00d4064014), (82,0x12e05701b806e03301800bc02e00e), (96,0xbc03e00fe079034015406a019), (102,0x7e03e01ea0f2072035016a079), (113,0x1820bf05b821810802e), (117,0xa683e010007903b01d00b0038), (184,0x14c06601f40d8055028013408800c), (202,0x8c028c080005), (203,0xd4066032016808403a01b80d406602200f007002400a), (242,0x13405a01d007603801b80d405a014), (252,0xfe07c03841be0dd06d03601ae0d506803381820a3050024811408604201e40c0058024810007003701a8048014004), (333,0x7e03ec1e40ea06d02e80fa03b), (357,0xd4066032016808403701a80cc05602200f007002400a), (380,0x14906a01e40e805c02a811006a019), (428,0x5402600d005801c00c005202600c8058028008), (502,0x14609e049022810c084009002800c004)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20f010c80a341ace0ecc810ec01840ade0f4305c9838e4001e00cb04048202c1426003902b88159c0ad609a100bc8268c1d8e099f03ed80db403ba01d100eb80b9c132a0e6904c7806cc092e048d024a8109c1d920e230103c09e4140901b384058202403ae01dd00e8826541cd2098f05c2825841d2a085f02b78159c001e0a2701d0813d406f60bad04c98064c172200ef07604064e0e8e074304c18211c10d60869051683a9a02f3080b04048267c0fb6000f01b681f040e8e0743043e825640cca0d8503e381e2402a60a2300bc82e4c1c720193042f806cc114e020f074a8074403ae095704ca82e14025603a1007f80dec130901b380078288c12b207c7010f8087416d60d3100954064e001e0a2304ac81f1c1b0a087d040582024133e036d03e08106c131e019301078255c025600ed007783baa0327000f03e0834bc16d501798007836141016080904cf80db40f82074703a281d0c0e820965071480774114e021705b5800a41b2a001b059c4054e001e080b04048267c06da07c104358219c12c609df02358103c1c4203f904b280e4403ba007384e38229a00c30a1304358219c1016080904d380acc12c6046b046c80fe4081e08550462400e61426086b04338202c1012055704d380acc12c6046b06a182362001f080b0404826241dd20f3d04cf8003c12d209d503a780064081a09630039800e4055a02b3052a82e3a007300730405820241312000f04b4800640832098f0774827540e9e003905c880a4c00c202f700be83b0c12ca0dcb04aa8258403c20f3d04cf819e410fa0abf017883a1c06ae0db105c7825640aae0563026480546134e013f84d0803f60fb20ac68039c202c101209890007825a40032041904c783ba413aa074f001c82e4405260061017b8064c02fa009701958103412c60ec304b28372c12aa096100f083cf4133e0679044b8218c10fa074b03a381d0c0eb60e9302c9813a41d660995061e8002c0272013f00c78264c1c02053b0298803f4011600730038806cc157e02f105c383a1c1b0e022500a88054c06ae05d50674836c4171e091704ac8260c189a0321024f826840fd6045d03c48220402f2020383ff82b5203670061004b8202c101209890007825a40032041904c783ba413aa074f001c82e4405260ec304b28372c1e7a0e9304cf8225c0cf2086302c9813a4132a000b043e8255412c201e100c983acc187a013904c98380401fa008b0298814ec00da040d04b181d1c0e8602ad015a80284014e0b8f04ac8260c0f86065500d5c16ec1485003984048202c001e096904c480064081a09630774827540e9e0f3d04cf800e4055a02b305c78269c0aae01b2801cc3ba41012080b04c48003c13aa074f07618259412aa096100f083cf4133e0679044b8218c0356020701018202c10120ec304b282624001e0969000c81064131e01ab07748255412c2020704d38051c1e76014304d0821f4119a0061017b8372c13aa074f00f083cf4133e0679071481d1c0e8a074303a0815740abe055105c783d0c145a0b3906ca800e41696015107a0804ec17aa02ef02be8264c053a02fb82d4818e2040f006100c9800641dd20809040582624001e09d503a783b0c12ca095504b08078412d20f3d04cf8225c10c6074703a281d0c0e8201b3027b815640aaa097704bd82fd41e8609a104ca8264c028a0f53060282ce20357080904058003c12d20989000c8103412c60ec304b28081c134e001f00d54081e00c2017d0405820241dd2000f04aa8258413120f3d04cf819e4112e087d03a381d0c036604f702ab8156c0aaa0c3105c782684134a07d905fc406ce00c201930405820241312000f04b4800640832098f07748255412c209d503a783cf4133e0679044b8218c1d86096507498164c09f60541029c8265413260f5300d8c04e417e101ab8030806c41012080b0007825a413120019020683ba413aa074f07618259412aa096100f083cf4133e0679044b8218c1146089f04d3817ec035601b301038080e1d2601f982c9806de09d2052c80d9c3ba41012080b04c483cf4133e0679044b8218c10fa074703a182e3c0ac60195863d8164a00c3080b040482624001e0969000c81064131e040d04b183ba413aa074f07618259412aa096100f083cf4133e0679044b8218c00c2099500ca8269c003e02b305e883cec028e01b7014982e440a66059300d9806ac036b056304f882e3a0367080b040482624001e0969000c81064131e0ee904ea81d3c036e029305c883b0c12ca095504b080784081a096300ca8269c17a20081004183cec028e0dcb07148007c0052079d03cd83cf4133e0679044b821f4036601b507468055c198a0f6680dbc07e41012080b00ca8269c1dd2000f04aa825841d86096504c4825a40032041904c7827540e9e01e102068258c17a20f3b00a38372c1c52001f001481e740f1e02b30030826541e7a099f033c8225c10c6087d017783a1c1b62020302998164c05f60b8f0103806ac036e0b6700218276c182e09a0817dc3ba41012080b04c483cf4133e0679044b8218c10fa074703a18318c0533064f024f4080e0e8e080904058003c12d20989000c810341d86019504b182594134e001f01c983ba410fa09d503a780acc12aa096100f08372c03f202ef05c383814104e0e29001481e3c1b2e081f059d82cfc05e2041904c782f441e76014703ce81e6c1146089f02fd839ac1e7a099f044b8227410ce086505c8817cc167a097d058282c0c16920b47058082bfc168a035705c78256400860b5f05a1802e400f20b4080fcc20241016019504d383ba4001e095504b083b0c12ca098904b4800640832098f04ea81d3c03c2040d04b182f441e76014706e5838a4003e002903c780acc10fa030705ae806ac008609db04ac8268404060b8e80cac0654101608090030826541312000f04b4800640832098f02068258c1d86096506e583ba413aa074f04aa8258403c20f3d04cf819e4112e086303a381d140e860741027d82f1c1d260d5b05368306c03f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x38f0030c11f407f1003985098003c10160809001c8267c0f82036d0030815c40ad6056702b7826841e8607db00bc8268c1d8e0225050280a34114e020f04b280b94043a01528112c202c10120257068383b22043b000f00658202410160a13001c801840ae2056702b5826840ade0f4300bc8268c1d8e07cf04cf81f6c06da07c105c9838e4043a) (ReplayFast.packedGroup 1 0xc0602ea03a702568266c09a604b28177c075c170a01dd074a820d410de0a27015ac0e9c053b038b021d4087610d6086704058202412c6))))
def a2 : List (Nat × Nat) := [(7,0x146040), (28,0x1fe0df060828c0f2077), (48,0x7f83d816e0b2053025807e036), (57,0xe004c02000f206102f01600a0038010006402c008), (126,0xa703380dc05e02b813c09202f), (159,0x14e067021810806e02f015c09202f), (168,0x14e06b033810c084037017809202f), (169,0x3fc1ec0e006b830414607902f0140070036), (188,0x2ca03fc1ec0f107003681ae0c105181e40bc04f), (201,0x3fc1fa0da060828c13c09c), (202,0x4001fe0fd07b03841bc0d006082c014009204501f80c0040), (213,0x9703fc1e20ef05180f8060026), (216,0x2a80d403c81d00b8055026812406a019), (217,0x7f83e01e00df06b83041700a304c81e40c2059), (218,0x1c20df051821810805f), (219,0x7c03841ba0d906b0320130058), (252,0x8003e01c20de06c83581a00c805002600c0058), (257,0x3e80fc07b03901980c805a0258108074022), (259,0x9483c014608003701a00a0041), (270,0x3fc1ec0d7051826407e036), (274,0xc105181c40de04f), (332,0x10007f83bc1be0c105e02c0140040), (334,0x7c03001720b6054026412a038), (346,0x7c03601800b905b02a014009904b0220070018), (375,0x7c030016c0b1057828c13209603c81840b2038), (381,0x8003f41e80f106e033417807c), (384,0xa703fc1b00d706a834019c0c9050026412c08803701780ac050027812003000e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd85040582024082e04130204825a4131e02b1056b82e1c046a039f84b080e56170a0303828f812c20563080b04048261c10ee081307438360c11520b908153c2024101602b304b1821ac10ce039e812fc20241016096304358219c1406047900f5406961016080904d2811e41b11006380078202410160b8f00848361400720869043280c0c00c607a103e581f1c130e09a5049e823840b7603cd05c88362401f60479053a8258c043e0957015980c4c134d006384048202c171e03030007804241b0a0039050981d1c0e8a0e8f059b81d440e86074104358219c10ca01230097804c40266021f072e8255c062609a7015980a9c05620963012f8222c0b72055d02b4815d40ae60cf504cf8360413c20f43059781e640f2207e703f181f7c1c660cb103a98258413260b0905858069408de0395050180ff4141e09a50322811d4108e0489059c80f6c131e0379050b80fa4172204550227807b40e920e9d00198015e00ae00628244c2024101609a503a581d6c007a0c410494801a404520e3c8237c2024101602b304b1804bc001e010906c28284c0e8e074503a181d0410d6086704fc80fe408260409023c81914131e09a5023780f6e0262012f000783614006a093f071d82e1c10ee0c4f03a48245c128901a587a182024101609a701598258c025a0a13000781d340e8e074503a181d041146086b043382594144208c500148009c07f2001d00d281ed408ea0b39079d8132c108e000703b080024131e081502a58265419a20e3b0270820d407b603ac812fc20241016000f0084836140072030300918087c12ae031304d380acc12c6012d050981d1c0e8a074303a0821ac10ce09a104e18097c133e089702a9815840af60f43024481e640fae07d904c982584093609650462800a4004e03f9000e811d4167208470003821740a760995024ec14440b21049b84058202412c2099f044b82184170a051f025881644170e0595029c837f41721048987a182024101609a701598258c025e000f0084836141426074703a281d0c0e82086b043380e2c08d209f901fc8104c0812064f023c825a4131e09a5071c81e2415ea043b0237c2ce4007a092907ab8106c1d0d046984048202c12c6086b043380e54140603fd022e8269204bf080904058003c02120d85001c80c0c0246021f04ab80c4c134e09a1010280acc12c60a1304358219c196207db044b8163c0aa6056102c2808540716025f01cfc07ac11b1025f87a182024101609a101598258c056202a700c1804cc025e000f06c281d2c0e8e074503a181d040eb60479023a82694108e078903d480ddc073e045d04fc824640812096904c7838e415ea077f021d82ce40292003d0620824a402f60f57012f808a402da0ae0821dc202c1012043a822ec1e240e8e074503a181d041016080901f982e34143e0e39057a80fdc089b0b39021dc36540eee041b843b8261a07ef078901fb40e7e0f12080904058258c025e012d03a381d140e86074104358219c1c520af501cf825ac143e0b8d001781d74167203f780a480efe007a0b5881cfc1dfc1c52074703a281d0c0e82080b04048104c0812039f04b48263c1072087703a481ddc075f0f5701c9c00f41671038b87a1820241016096304d3804b40e8e074503a181d0410d6086704b2823141c5203f900148009c08f2001d04d282ce40f12035783ae82bd20627080b04048155c0ae2056b04cf83894041d03038007804241b0a0a1304358219c10160809051180b9412c609650181811f41c52099f01fc8077410aa08c502b8815ac142a09a1010b83c0a0213003905098003c0e8e074304358219c10ca080b04048268c19ce036b0084826840aba056b02b4815cc133e09a703e081f9c056601af067a8258c043e02e106518049401ba00e100698259407fa098f023a822ec142208468170c20241016096304358219c05ca02df823e8385a0213000f04048202c1346036b001c8339c0fba03130084808c41b1e022f011680b7c13ee02e1041b820c412d209610437821d4134a0749019c8267c0aae055d02b08269c13860f430159812c412c6051f02888101c12ca030304ca8263c0f7e0e5b0091804b41745033984058202412c2000f03e0807fc0642021f01078294c0aae0585068740c86001e080b04048048c15d2010706fd40c4e1012080b04d181f74001e036b001c8339c04b2025704d28362408fe047904b18032c056609a702ab815c4133e07c1065180c1e043e030584ab8083a0213080904058268c0fba000f01b582814051a03050084815740ad6099f04d381f04035e0a528182c0a340506080904058268c0fba000f01b5800e419ce096503df803740246030304cf807fc114d03038509821ac10ce080b04048155c11ba09a701598018600c209628084c003c1012080b04d181f7406d60a05014680a240506003906738284c0e8e074304358219c0212099f04308155c0ac6055302b0815ec134e09c301598258c05ca0303009181e3c0f7e017500a182584170a051f044981644125a04b304268136c108e090f05d240c0e1012080b04b1821841426000f03a381d0c113e089d04358219c1bfe00d9006e8038401a602e9041880ff411ee098f023a8169c108e051f0180c0de40741010984048202c134607dd000780dac00720ce7050981d1c0e86086b043381f0403fe01090107821840aae055302b081614134e02b304b180b9402460dff006e8038401a6083101fe80e84131e04750177c0de4108d02e584048202c12c6086b0433827cc08fa01eb81ca80fe2021301ff000781f041012080b04d181f7406d6003906738284c0e8e0745074782cdc0ea207430435821a41d2a01c301728074403ae02e704d3804841946099504b082e140aae056702b781f440422021d00848041c021a00af0597836240ea60649058482c2c05de04f505d68264c03e601eb05c883a7411c60847007b8254a05df080904058269403ae0b8504b080744132a01c304d3807741d2a0869043380bbc19ba0f090410820940601) (ReplayFast.packedGroup 3 0x5630c2f036081a1408f2069c80d7c2024101609a701598258c1426086b04338219412d60a2101cb8285a00c7000f04048202c171e010906c2800e41426074703a1821ac10ca006303cf81e540f1e079d03df81f0412ca099f02ab8154c0aba056102bd8269c134209c30159806bc12c602e1012f80ddc054e047504238193c05620a7502448263c08120379045d80fa20913089700078202c101200ed00788261c13de0877060940ac61016080904cf8259402ce02b10237c202c1012099f044b8259407b6044f04078147c0b220455842680e82089f080b04048279c12c103db844b8202c10120b8704ff80e7a056302fd00978225c001e))
def a3 : List (Nat × Nat) := [(43,0x12c05600f007603001780b404800c), (48,0xff07b02c814c096043021007e036), (49,0x1be0a304001f80f2077), (132,0x1fe0f006f828c0f2077), (210,0xff07702dc14602e), (215,0x1fe0fd06c83581700b505181e40ee034), (245,0x7b02f81720b70590298132036), (303,0x3fc1ec0af05182640ee036), (339,0x3d817c0a304c81e40ee057), (344,0x4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81ce0e6072838c1c00df06f03701b60da06c83581aa0d406983481980cb06501fe0d205f82dc0aa04d), (367,0x3fc1ec0d605b82c814c0a304f026007e036), (368,0x7f83d81ac0a304f01dc07e036), (370,0x3fc1ec0a304c81dc07e036), (375,0x6d02e816a09e04c825412408a), (384,0x6c02e016a0a004e8264110018), (385,0x7403841a00c90630264110048), (386,0x2c0141070028c10007903081780a0020), (387,0x141070028c10007903081780a0020), (393,0xb003fc1be0d705182000b0020), (400,0x5001800b9054828c10003801800bc05a020), (412,0x3fc1d00df06803001720a9051822010006102c014009e04801c00c005e02d), (427,0xa0814006002000a8038010005), (453,0x5041fe0f6078835814609e04c01600a004f01c00d8060020), (457,0x165012408a043021005e0290138048014004), (458,0x3a01c20d00648318132048), (463,0x7403841a00c604c8218108048), (471,0x2ca04a0150092045021810803801a80bc05a0290090028010004), (479,0x141043011805e02900b0038010007), (493,0x78838418c0b805182640f2069), (507,0x141043015c09e02f0148058010007), (525,0xf1058821810802c), (541,0x78828c01a005), (550,0x16501e20a3049022810c0840090034014006), (551,0x148064028c0d005802b814009e008), (554,0x6e83601700a004e8264110018), (558,0xb2814107882fc16e0a304c825c0ae05002780c005e020), (564,0x16502820ff07b03c414609904b81dc0ae05002780d8060020), (567,0xa404001e20c605c028c14009d03c81800b0057028013c030008), (580,0x3c41c20a304e823807a035), (590,0x8003841b80d50680324140060)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b103ae83cec0fea076d00b680b141eae0b788235c20241016096904d18095c0f12000f03e38041c016601230097804cc05060af507ab82af404de077f04c381cc410da093880b5c003c1012080b04d180dbc04ae07db00ff81e240f8e0b8f03a68018c17ba05f704b28027c073a086b043380ff408020107005a802cc11ba08550462813b40ad6016b033081cb41df20065039c825fa02d7000f00838202c1012096507048268c06de025703ed81e240f8e07bf03a581d041a22039b00998060c043e0283057a800b4157a006b00bb8084404de077f03d881d741002072f03f4805b400b60b7b00b540e76001e086b04338032401be03fc804fc003c1016080904b281efc171e074d003182f740bee064f042c811ac0c8a047d00d281f1c013e099f01b58269c0ae2056b04d081f6c073a00d7006f80344035e08b304c7813b413460f29030b8095c06de0d33023cc257404d9039d840582024013e099f05c781d3400c60bdd042c811ac08fa000f0327806940f8e036b04d3815ac134207db03c481d1c0e86047502b38211c0ae2096507a18396c0c8a0479032581efc0bee039b01ce8263c14ca0995027f80f3c082a0969024f80764004e0f3b00a2800f4197e025704d18134c14ce0b9101b482b2409b7021f01074134e0b2a0c8e824fc202c1012099503a682f741142089d04b08126c17220a6702a3817740b2a063d03208115c1cea0cd104cc4126e1016080904b08267c0fb60789000781f1c0e8e074503a181d0406d20ac900998087c05060af5010881dfc03e601f704c98223419a209f50237810ec0b2a0c6f059c820c418fe0c408237c003c0f8e080b04048268c04ae03df8122809ba079f0809040581d3417ba04ff04cf815ac134207db02b88003c0f8e07bf030d8185c0bba0b9101b482b24043e028301898084403b20a3500f9825841346099302ce8095c1149039d80078202c1012096503df81d3417ba086b043383ca408160a150014802d412d5039b80078202c1012012d016d82b240252098f05c8822ec06ef040b04dd40dae1016080904b283d0c1cb6000f03df821ac10ce08f500d780d94131e040b04b582be4025a0ac9009482e44117609ba81b2c202c1012096500e28003c0f7e0869043280b74025a01230564804a4172200ed04c380dbc134605ab007880b8610ee03ca816ec003c1016080904b281efc06d502db80078202c1012012d05b48048c1592012903bf80dbc172200ed016cc360c134501af8007821ac10ce00c9006f825aa013f000f04048202c171e064f00d281f1c10b20f43023a811f40c8a047902358192c12ca074d003182f740bee074703a18155c0ac6055302ae82374134e084704d081e2406ee009f03ed8160c035e00c9006f826b2035f080b040482594038a0e5b000781efc0e8e074503a181d04035e012d057a800a4004e001d0169c1d74167101af80078202c101201230564804a406de0b91022d8268c0c7a048902ef8263a013f080b03a1820241342078901bb8217412ca0f43072d8003c0f8e07bf04358219c035e096b004f8007c016602b104d18225c05660b97009682b2402520b9102448116c137502b3840582024039a01bf02c8822bc132902b183ee8095c157a0cbf00368067c005101af84058202412ca0f43072d8003c0f8e07bf03a381d0c01be041502058263c035e08af05cf82654172201bf056582e8a035f08090405825a412ca000f006f821741cb607c703df806bc134607dd012b80acc0b2201cd028e80ac412c203670119833cc04d902b384048202c12d2000f03e3825940f7e074703a281d0c0e820893051d82584007a0233062382ce20563080b040482e441346096500078037c0f7e01cd028e8182c12c206410119833cc054f0b830138406be10ba000f04058202412ca07bf044b812240b22012900e68144c025a016385d18265200c70809040582e3c001e074703a1804241b0a006301b680d940cce02d9016e80b4c05b6099f05c88225c0aae055302b08269c056609630153811d4108e0c5d042e8058c05c2059104c7806bc025a02b104b281efc1c52036b80148009c003a0f3a8153c20241016055704d380acc12c60a1304358219c07f202a7046e40b861012080b05c78284c001e006301b68267c0aae056104d380acc05c2096302ae826840212089701b282e4405b602d3016e80b640cce0d85001c81d0c10d60867042e814fc0b22016304c7806bc056209650462810d40f7e03f9043d8193c08f2091300d280ddc0f8e0489009440ac61016080904c78155c134e02b304b18157413420b910007804241b0a0a13045182274054e051f028a8104c0c96096102f8825a40fb20773031e81904089e03cf00b0834a2035f080b04048263c133e085d00848225c1722053f02c88155c134e02b304b1815841e86055d04e182684001e0d85050981d0c1146089d04358219c12d60a0301fe82884143e039d01cd826940c96051f028a838e40f12096102f880ddc0fb2063d0320811bc079e084f00b081d241072087b056b4058e1016080900078018c06da099f042e82e3c02120667044b80d941722053f02c881ea40aae09a701598258c0ac20f43016d80b6406d60a1304358219c08a601af0158825ac07fa0a21050f80e5c0c9e051f028a81f341c7203ad054d82584132a077f04158207413260aa704a48122402c60031074540ac61012080b04b182e4410d60867020480f84118a063d032580fe2035f080b04048003c00c6036505c88114c0d52036d04cf82174171e010903338225c0a7e059103658284c0aae056104d380acc05c206ab04b181a8c0aba09c3035981afc0ac606cd03628154c05b606c7016981b7c05ba06e5016c81b440de6036b036d81ba40d9e0d850352800e40d5a06e10376821ac0d3e0869034c8219c0d2a0865034981d340e8e08a30350806bc080e0409034b81a44118a068d01fc8193c0c9606d9037382a640c7a091702d5816a407be05e9036a81a6c0d76099304a681a240d860995026781adc0561) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x865049980f1c10da0b830472809bc0c4e0279030f8296c009d04fb84058202412ca096903b781f6c001e07bf03a281d04025a012f00c18087c15ea002d07ab805dc0422077f03d881d7409d307e900b682df209c3080b04048259412d2076f03ed8003c0f7e0b8f03a682f740bee0741009180b6c025e0183010f82bd4005a017500bb808440efe) (ReplayFast.packedGroup 1 0x9f709a301b781f6c0f7e04fb009082ba401e200ef05c8814040efe082b040e82db4117e0de48280c20241016074d05ee82e3c0cb6098704b48268c10d2))))
def a4 : List (Nat × Nat) := [(49,0xdf05181f80f2077), (79,0x37c17e0b705182600fc077), (177,0x4601a809804302100b004101a8080032008), (181,0x3c01be0b805b828c13007e03b818409e02f), (215,0x1fe0b70518258072019), (339,0x17007e83c01da07103701a00a0030), (344,0xce05702600ee07102f015c09e03e01c00c005e026010006402c008), (345,0x4001c20d005d028c14009e03001640ae019), (361,0xb2809204502181080150090034014006), (364,0x3f414608c04302100e002c), (365,0x8c830014606102800f8070035018008001c008), (366,0x8c028c13005802b80e006a008), (368,0x3c41d80bc05682a814802c), (434,0x1800a304c01840ae03e01c00d4060008), (437,0x7f83e41be0c005b828c13c098030815c07c030), (443,0x3f41f20bc05b82d4146034), (461,0x11907c830016e0a3030814007c038018008001c008), (462,0x1ec0be05b828c072019), (487,0x4001fe0f6070037c1ae0d506002e014607801f00e005e019), (495,0x17007803b410007d03881b80a0030), (565,0x3c01800b7054028c100077028013c07003701a80bc040008), (567,0x17007803b414608003e814009e02f), (572,0x78038010007103701a00c205e02c0140060020), (589,0x2ca04001fe0f907003601800ae05181f40bc054027812007c03801780a4040008), (591,0xb2810007f83e81ec0e006c030015c0a304e81e00bc054027812007c03801780a4040008), (617,0x7c83c41d2058028012408c03801800a404c008), (621,0xa0838010006102f01600a0020), (624,0x1c00ce06002a014609804001f80f007703701840bc05602780f807003601a80c002c00e), (628,0x2300ba04b01d00b003c01c0090034014004), (637,0xf607803801b00ce06002f81500a304c021810807e03c01b80c205e027810407403801a80c004c01e00c805801c008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12d016d82b2402520123078482e4401da036f041580b62076708090405825a412ca0e5b0007800fc12c600c903df81d3400c60bdd05c781d1c0e8a074303a08007c003600b100568269c1e760b3902ab800d4133e03b300288009c14ca012f00ec826541592012304b082e4406de0a95004cc16541345007d84058202412ca0f43072d8003c007e0963006481efc171e074d003182f740bee074703a281d0c0e82007d000f8006c015200b100568269c1e760b3902ab8267c0fb60511001a80ecc004e0a650286826540a2a043d00288125c01320f090047826d40efe0d1e828ac20241016074d05ee8003c07860429053382e4401de095f056440ece0fb60055002880ecc08520f09016d414460fb6000f04058202412ca07bf03a682f7412d203c302148144405b60f0903c4837d20a2308090405825a4001e096503df81d3417ba00270532807640a1a099504b08299c12aa0db705c88268c10de0ac904d28141602660abc803ec202c1012096507a18396c001e003f04b1803240f7e074d003182f74171e007d04b480f0c085204fb043d821d410de09a303a4826940fba00ed03c48041c0252012d057a800a41b420bce827dc375c001e080b040482594019207bf06db8375412c20833040f8209c11a601070270804b41592012905c8803b41b1504e180078202c1012096503df800a4119201c900f1836f200fb080b0404825941e860e5b0007800fc12c600c903df82e3c0e9a006305ee817dc00fa03b301e1810a4076e0f0902708010409f6002900168005c132a051b053382e4401de050503eb81f641b49050587848003c101608090280804a4043e0b5900a480514134e0d9f02ab815c41326099f00f980da40421050180078202c10120a2300838268c134a0d8901b3828940b7e08e70090413ee1e12000f04058202416b6014900a580514134e096102ab8141c133e04b103ed8209405b601070469413861016080904b28396c001e00c903df81d1c0e8a074303a083cec1672002d001a804b4012e04e10078803b41266098703bf8205c09cb0b6903eb8264a09c3008f0050804a2058b000f001d8029c11a6008f040e803c401da0932803ec202c1012096507a18396c001e003f04b1803240e9a006305ee81d1c0e8a074303a0810f4092e04950784801f400aa009707118296c058a0f3b059c809a4006a003b00538023c11a6081d068f40b1600aa080b04048010416b60f5700a48052c028a0d4104f78269c12c2082d0057c141c0961007d8784820241016074d003182f74171e066104b283d0c1cb6000f001f8258c019207bf0014800b4002e0f3b04ca801040a36007d04d38155c133e07db046482584013e04ad00578350413de077f0416826d40962059d0027402be1016080904b081f6c1e12000f07928264c111a0bad04798207c0b2a059d04698268c04ae036f074f4027e10160b6305b783d5c0efe0d40803ec3d0c1cb6000f03df8202c101201c500cf8357c1ac2099303eb82dba007f000f04058202412ca07bf05c781d3400c60bdd02fb821ac10ce009f01ce800fc133e055702ae8158411ba09a704d083d0c07f20401072d802bc016a00b30208810540816096904c781f3404d2078300a483d8416b60b590028800b400fa01288134c003c1012080b04b481f3412ca0e5b03df81d1c0e8a074303a083cec1672002d001a83242007f0809040582e3c0e9a006305ee817dc12ca009f01ce8003c0f7e086b0433800fc134a0d8902df813240b76064304d08268c0fb607cf01b7809a407fa0401005782154118a04ed030b834cc04da02830091804ac10e20d188134c003c1012080b05c7800fc134a009f06c4816ec1346036f03e781324134207db00ff819240b7e074d003182f740bee096501ce81efc0e8e07430435821a410ce08650208810540816096904c781dbc04d203f9046e82154118a094b0276813cc0ace02c5009082ba401e2098704f5821b4108e02e1840980f32058b08090405826840fb6000f04b281efc025a0183010f82994005a08c9010882654001a0f3b04b082aa409ca07830668805dc15ea016d04c9409a61012080b04b48003c134607cf04d2802bc01660123009780a0c1eae026f04c3833dc10da08ff0469400fe013e0809040582e3c0e9a006305ee817dc001e086b043381f1c007e09a102b5815cc134e08c501fc81004020e041101b5400fe001e07c704048202c171e074d003182f740bee0965004f80e740f7e086b043381e2403fe07db001f819741c52010301fe81004146a08b3005982154118a04ed050a8185c00aa08da8081c202c1012096507148003c0f8e039d03df81d3417ba086b043381044082a040b04b48263c02060269016280da4172202e10235803b41eae0f2500948015413260a23053280fe4132a085504628252c09da04f302ee81514005a000d0271411ae1016080904c38360c0b56087703bf820b40baa09b5046d40b861012080b04b4804bc15ea0f5703bf8360a058b08090405825a412ca0e29000781efc0e9a0bdd04348219402d6012d009780cbc15ea08db002883d5c0efe098706c1821dc172203cd0700824e401de0e7d04c98245c01060dbb00ef8009a04d308090405825a412ca0e29000781efc0e9a0bdd01b7805ac025a012f057a8299411b6004f07ab81dfc132a023301348261c1b060961043b82e440a2e0e0100778371202d7000f04348219410160809009082ba401e200ef04c382e44021f05ab01704040e1016080904b2838a4001e07c701ce81efc0e8e074503a181d0410d60867001d800f407f20f3b042a8252c005a0f43022682da2007f07db00ff81e24001e07c704048202c171e074d003182f740bee0965004f80e740f7e074b03a381d140e86074104358219c1346025701b7805ac082204150205825a4131e076f023580fe411ba08550462823d4129604ed027a83d0c0ad604e100818043c09f6003f001e80b1416720f3b0168800d4005a005500be82b7c17bd04fb84058202412ca096903b7813ec001d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x99e828ac202410160969002a82da41eae077f04c3821b41265007f84048202c12d2000f04b28258c019207bf03a682f740a2a002d00968015405b20ac900948048c133e0b91003f8198c00a2004d001d8296c1b12061f0324815f40c79051580078202410160963006481efc00f60f3b045e8010402520511809b802ea05b307db00078202c1012) (ReplayFast.packedGroup 1 0x3ec2f740bee007d020e8108407ba03e104b480ecc00fe0a230083802ac134609a5013481f740f0605150016822f4010a0051009782d8c174e014901b78269c0aae))))
def a5 : List (Nat × Nat) := [(31,0x1be0b705182600fc077), (62,0x2ca03fc1be0c205f02e416c0a304f026010c08403f01e00ee04f02080e006e0350180080032008), (76,0x1f20e90648218108070), (79,0x6082f01500a3028011807003501800a404c02000b0038010007), (87,0x7c83a01ae0d00648318110048), (129,0x4001ec0f106f82f81720b705182600f006102f014005e00e), (135,0x3f41e20bc05682a814802c), (181,0x140078830014608001c00d4060020), (308,0x594054028c13003801a809802c006), (354,0x13405f02d01600a303b80e006e035014809c048014), (364,0x8c830017c0a3030813c07c03801a80c0040008), (368,0x2f01600ad055029013a02c), (565,0x4001fa0f9078828c0e005001c00c0058029013008001c008), (624,0x4601fe0f9068028c14009802480e002c008), (626,0x2320cc043021009e0300100038018008), (637,0xff07c830017c0b0051826006e03501800a002c008), (640,0xff06002f81600a303e814007e03c01c00dc060020), (642,0x50415c07102780f805e026), (648,0xa082d807c03801b80c804c016)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99e82c9c003c1016080904b2803240f7e0e3703ab81d1c0e8a074303a081e2400760c21002a8164a012f080b0404825840fb20b8f04c7814c40a36074d05ee825941c12000f006481efc1c6e075703a381d140e86074104d181974012e061705c3801b405b20789001d83084136a043b02c9c15dc1e760b390016838d41e1a001f02b78269a0aef001b02adc051416c5054183a18202c1d2102d9840582024134a05bb06c4401b610160809002a801b4156a0d0b06c44025e1012080b04d1825840fb20b8f04c7814c40a36074d05ee825941c12000f006481efc03c6009705c3811bc134e0557027f8267c132a0a65002a80b640a2b0ab504ac411be1016080904b081f6412ca000f05cb8057c089d009784048202c171e074d05ee8268c0cba098f04b283824001e00c903df8187409d6099505d18002c0546006d004b825441a160f0906c4829f41a4202db04cf40b161012080b05c78018c007e096304d0801d4131e051b03a682f7412ca0e090007803240bee02c504d181974196a059504d38185c039a051d05cb8267c00da036506858348412b102c584048202c0e9a006305ee8259400ea0e0904d08003c007e0963006482e3c0bee02c5032e832d40b2a09a7030b814740a2902c584048202c134207dd05c78018c0e9a0bdd02fb800fc12c6007504c7814c40a36096507048003c0f7e0541078480b14130e052d014182bd40efe093906c5833dc1722036702378378c04dd052d84048202c130e074d05ee83824001e00c903df821a410ca055b0078803bc079a0b91041481dfc103a065b0250826d411a601230296830820ab7080904058261c001e012900958198406ce08cb0225c112c172102c5840582024131e000f04b2800fc12c600c903df81d3400c60bdd05c7803b4058a012900958198406de036704cf82e441126051d07548356a058b080b04048263c0062000f0064804bc026a0f57002083cec0589054184048202c0e9a0bdd04b283824001e00c903df82e3c0bee054102a2821b410e207490076804a4025a012f07ab801040162054b879d800b20a8b080b04048269404ae0d1a82a0c20ac1012080b03a682f74171e000f043482194026605410078834ac01de00ed009182e44130e03c7033180dbc10da08e504cf8189c0a3a061a82a0c01bc02660809040581d3417ba000f0094804ac0cc20d670296c14b414b606168298c146c001e080b040482594019207bf03a682f740a620a0f0506835d413460875043781d24134a00ed001d82af40a6b01330094414c60a360809040581d3417ba096507048003c10ce086504b08147c133e007d04d18197410f6059701e0818740c2e083302758175c132a0d0b003682e620a3f080b0404825840fb2000f04b2803240aae09a700e48050c05ba006d00af8113c1986023304d18342c10f60a7c828dc20241016074d05ee825941c12000f0064825a4116609a303ee80dcc12c2007d04cf8155c134e01c900a180b7402be044f06618230409df0831047b401f61016080904b283824001e00c903df80dbc00fa012d010f82a5c134e01d9018940dce10220966803ec003c101608090091804ac0cc20879068c401d61012080b04d08003c12ca003f04b1803240e9a006305ee82e3c00ea083b042181eac0aee085702b781584134e099f00e2801f40eea0e2903b78396c1baa09a304b483bbc10ea036f0210804040e920e15065c401f61016080904b28267c038a07db0007803240f7e074d03a381d0c18a20a97033180da406de012d002a801b4042e0b9104d18084c14460a0b003e8263c06ca09d5024b810a417b20dcd0466401f6001e0a2304058202417220965006481efc083a042101f7804a412d208bb0685822f40c720d8902d581e2400760eed03a4401d61012080b04d08003c12ca003f04b1803240f7e0b8f03a68018c17ba05f703a381d140e86074107a18396c00fa098f020e8108407de0969003a8007c003600b100568269c1672055704cf81f6c06e6012f00378048c06de09a30685810ec1b12037583c4826d206e708090405825a4001e096503df81d3417ba0051002781d840066075f052d8261c06e6061f00ef833041e12078906cc40dce001e080b04048198c0cba064300918268c194a0d88803ac20241016096904c7825941e860e5b04d08003c007e0963006481efc171e074d003182f740bee074b03a381d140e86074103ad821ac10ca051f003a800a4005a001704ca8146c1aba03e5045d804a4025e0133009b80a0c040a00510027802ec0ec207f103f98296c100e0b39030f81e0c16b20663032f819740c86014904cf8268c1b1202c903ed8095c00d60b810167c1fe404dd020584048202c12d2074d05ee81d1c0e8a074303a0800ec00820d89059c8190c0ec2061f052d8013200eb08090405826840a3e096904c78003c12ca003f04b1803240f7e074d003182f74171e074703a1821ac10d2086500968015400da00bd0564804a402460b91045d8198c07ca0075001d836240c920953064e818f200eb0809040581d3400c60bdd05c78198c12d2096507a18396c1342000f001f8258c019205f703a281d6c10d6004f005d81fcc14b6080703e9801d40c3e02cf01ba80b24040a04ef02968268c06e60d0b02c28335a0a5b000f04058202406de023304cf8147412c1051f84048202c12d2096507a18396c001e003f04b1803240f7e0b8f03a68018c17ba05f705118041c015609a306c48190c0766002d002a8013c14b60233030f825840a0e051d04d381456191a099e81d9c20241016096904b283d0c1cb6000f006481efc0e9a0bdd03a381d140e86074101d9800a400aa0051002781d8414b60233059c8187c12c2078305ad8141c07c3014904d340ece1012080b04b48263c1e860e5b0007803240f7e074d05ee81d1c0e86086b04328005c132a051b06ae8187c07ca0a5b045d8013c025e0ba701b780d9c133e0b9102a9801fe08a60c0a803ec202c1012096507a18396c001e003f04b1803240f7e0b8f03a68018c00f9) (ReplayFast.packedGroup 2 0x97840582024131e074d003182f7412ca0075070482684007e0963000781efc171e05f7028d814c4058a096103ec8025c046601e303c4830840b26012f0037826d40eee054504c3821b40a5901e384058202412c2074d05ee825941c12000f03df8227c113a0d89016c8190c0b4a061d030b813ac03c60995023782e8c134e021702ab80c4c06de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4e80f1c202c101201ff02b18267a000b080904058268c0fba09a50007825940f7e07590002809a4005a086f013b83c24118208d30138809b416d2081d012781ddc1c61) (ReplayFast.packedGroup 0 0x2c584d3825840aae0a3304cf8166c1a66036f0127c25a4040e))))
def a6 : List (Nat × Nat) := [(2,0x2ca03c017c0b805182600dc04f01c00d406002e0130058010005), (54,0x11907f83c417c0a805181a007c03801b80c0052008), (58,0xdf06702f81720a304c01f80ee030), (62,0x1fe0f906f82f81700a905182600e206102480f806e030), (63,0x3f41b40bd05a827812408a), (75,0x1be0ce05f02d014609803f01dc07c030), (241,0xff06f828c0be04f), (258,0x59409403fc1ec0f406f836017c0a805181e0070037018009c02a008), (295,0x1e00a8051821810808003701a00a004101c00c004c008), (354,0x8003fc1f20f006f82e014608604201e00e206e02b014009004101c00c004c008), (359,0x17007802000e206e035814006002b), (364,0xff07882f814602e), (441,0x1920b8054828c0f0028), (442,0x94814009e0300178080018008), (473,0x4001fe0f607a037c1800a80518278130078038813c06e034018009802c015), (496,0x1ac086042013c08e007), (549,0x1820bd056821810807c), (567,0xc805182600d005802b813c06e008), (631,0xe805c02c4146028), (650,0x4a01fe0f106082a014606801c00dc052008), (655,0x3fc1f20e106f83201520a304c013c07c03701a80c0052008), (666,0x97830008203e01e00e0060020), (672,0x1be0ce057028c11e00e), (674,0x12e057028c0e204f01f00dc060029), (677,0x2300a304c00e006a02000c8058010006), (685,0x129043013c09202600b0038010007), (699,0x252086027812406e02600c8038010007)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a707a180714020e0e5b05cb804b4042e007b05298084c0cc6036f01b48196413460b91064f8052c049e0b8702cb801b412d1024f84048202c134609a704b28267c038a074d05ee821ac10ca0c4d062780d940c5a062704c780f940c3e038302974052e0f520a0b04048202c13460595068e83134189e0835041580d940b52062d01d68263c13260383003ec07bc1329007b800781efc1016080903f181f9c0fbe096104d18264c0b2a065d06268313c195e007582d482e42000b0809040582e3c0e9a006305ee817dc13420075000281f740fb207db04d182584133e065d02ca814740c2d000580028202410160b8f04d08078c0e9a006305ee8259400ea0e090007800fc12c600c903df817dc00fa007b07518268c0cba0a23016c81e24049e026702ab8269c0046014b0014804b405920b688133c003c0f7e080b04048267c146a020e8127c087c05920b6a80adc202c1012099f04b283824001e00c903df81d1c0e8a074303a080764041e021704648009c00360f3b079c401ee000a007504048202c1342000f04b2800fc12c600c905c781d3400c60bdd02fb8198c02b609a702ab8267c06de036901628268c17220cb5016c8177c12c20789030e8093c0b2e007a80adc20241016074d003182f74171e0663003e8001412ca0075070482684001e003f04b1803240bee002300a582e5c00aa04d100ad8267c06de02c504d1811bc144608b30507801b202b7080b0404825941c12000f05cb8057c0e8e074503a181d040ac2051d028983d0c12c2046f04ca8050c04ce015b04d180504116602d9059c800ec0f120b5a803ec00141012080b05c78268403c6074d003182f7412ca007507048003c007e09630064817dc0e8e074503a181d0400fa099f02ab815840af609a707a18052c172e04cd002a8057c02fa02d10268c20241016074d05ee8003c0c2e061b02ef82e4406ce09a304598246c05b1014b84048202c0e9a0bdd00e6806fc029504cd84048202c0e9a0bdd04b2838241342000f03a381d140e86074105cb8057c02fa0097030b80b460a3a096100a18056c02ea0783059c8144c040f014104ca4025e10160809004b82e1c1a6609a2804bc202c10120965000782e5c04ee046f02ca8281200fb000504048202c171e09a100f181d3400c60bdd04b2801d41c12000f001f8258c019207bf02fb801f40b1a055702c28269c0c360a9700e28177c0bc6021705c88265406d20d56803ec00141012080b03a68018c17ba0965003a838241342000f001f8258c01920b8f02fb801f4012e02d106c480b640c8609a3010380dbc18a209a68168c2024101609a100f181d3417ba096507048003c019207bf03c48041c02ea018300be8061415e60a9703bf8269c017a06630103832d4146a0ef6804bc2024101609a100f181d3417ba096507048003c019207bf016283144134e009703c48041c02ea0183057980b260efe00bc8162c20241016074d05ee8003c0cc6036f01b48268c17220b870548402f6001e080b0404835a41a21009784048202c0e9a0bdd04d28362405b2064304d1834cc146602c504b0401f6000a0809040581d3400c60bdd04b2801d41c1209a10007800fc12c600c905c7817dc0fea009703ac801f4134a0d89016c8190c1346036f06288269c040e0d33005e80b1604660969043782962040f056f07a18003c1012080b04d180dbc12ca00c903df81d3417ba0a05014683b6c0626050700e98052e0c36010182f18265200fb0809040582e3c00c6074d05ee817dc007e0075000281fd4012e0965070482684001e096300648052c00fa0a970080801541845007d83ac801d41012080b04d0800fc12c6096503a68018c17ba0b8f00078269c00fa0961005e832d40b3609a304b48308406de0206803ec003c020e078904058202412ca00c903a682f74049e09a301b7801f4140a0c2d04b44093e1016080904b2807640e9a0bdd07048003c0f7e0cb5021d82bdc18da0cc080a5c003c1012080b001f8258c020e0759000281d3400c60bdd04b2801d41c1209a1006481efc171e05f70433821940296059f0080802f400fa09a3032e821ec08760a9301e08329c172208b5065b40406001e080b040482594019207bf00804052e1012080b04d081e240eb2074d003182f7412ca0e090007800fc12c600c903df825a400760a5b00a5802f4152e005505b4805360ebe0050805ec00fc00c60809040582e3c0e8e09a702b3815bc1e260ced005e4052e1012080b04b48003c12ca07bf00ec808cc1346043b04da83304017f07610028402f61012080b04d381fd4171e074d05ee817dc0e960747045182584029a050701688266c156e0619016481344100a04cc804bc2024101609a100f181d3417ba096507048003c12c600c903df81d1c012e00bf04b4801ec00760a5b005e8006c1eca014b00a28269c12c2056f05198141c19da066303308266c156e0619068881344025a099500e9800a2017b08090405825a414b60963001d8003c12ca00c903df838dc0eae074b03a381d140e86074103ad82ce416ee0e350786815bc134e0143054b8071400aa00bd010b832cc00a207f1011b402fe1012080b04d08078c12ca0e090007803240f7e0e3703ab81d1c0e8a074303a0802fc16720e350786815bc134e010180a1807141472096101b78283c134500bf870482024101609a1002183d940296014504d3825840a0e0a0d0056c166c102208370258401ee001e080904058258c020e09650704803240f7e074703a281d0c0e8209690610800ec00aa00bf054b8269c0ade0f43059c8006c0052002d005d8005c00f60f32804bc20241016074d05ee825941c12000f006481d1c0e8a074303a08362405b2064304d180dbc18a209a702b783d0c1672076d00a2825841466059b06998093a000b0809040582e3c134201e303a68018c17ba0965003a83824001e003f04b1803240e8e074503a181d04131e009705118041c1c9e01010056802ac134609a506c483bbc0fba05bf03218001416720f2307b2805140589) (ReplayFast.packedGroup 3 0xb46019207bf015982e5c025a0129056482e441b160c5d022d803b40b2209bb0164c182c0c7902c584048202c1342024f04b28396c10ce086502cb829dc0782042104c78099c133e0557028f8270c0a3a071f02584099e0fba080b0404825941cb6000f006481efc0e8e074503a181d0406de02db009182bd408760b39000d801041e160b5880a5c2024101609a504b4821bc0295024f800781e840f9a07c700a5c375400db081f0474400161012080b05c78003c000a07cf03e380b641345000580078202c10120965001f8258c019207bf05c781d3400c60bdd02fb81d1c0e86000502ae813240ad6057502b98267c1b12))
def a7 : List (Nat × Nat) := [(2,0x1be0be05182600fc077), (54,0xee058028c11202e), (58,0x1e20ed066821810807c), (61,0xa003fc1f20ee067828c0c205101b80c005e019), (62,0x1a808604201840ba04d), (75,0x7c83a414609804001b80b0057028013c06e008), (86,0x3e41b00c906302c4152048), (94,0xa003e417c0b8051823010003e01c00c005e020), (95,0x12805400e00600290130054010005), (128,0x1f20f505a8218108054), (165,0xf9077028c05c028), (166,0x12805400e00600290130034010005), (173,0x16501f20e005c028c13008002f0140092037), (259,0x1a8086042012408a005), (295,0x7c83b8146031), (307,0x59407883a01a00c00518260110071030813c07c03701a80c005200e), (354,0xb280ff07c83c41dc0df06803381800b0054828c13008801f00dc05200e), (356,0x10007e83e81f20dc06c82f017207c), (360,0x8003fc1f40f9070837c1a00c005d02c01460a004f0274130092046022810c084030015c08203e01b80c0032008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7bf01b78095c041e021100ba805dc03b201d30789805b412c2099504c98223411e6059502ce809b2071301fd009680e0c1012080b05c78018c007e0963000280b140e9a0bdd03278093c12ca085907a18396c001e010d0322803240f7e074703a281d0c0e82055702ae8269c1342002305cb800b4039209610449836dc1b9203f701698329203fb038304048202c0e9a006305ee82e3c000a064f01278259410b20f43072d8003c007e0963008681914019207bf00fe82b24091a048b0158804ac196e036704cf8268c1a3a03ce8158c003c10d6086504058202401de00f504c780fa4154209490709407f61012080b05c78018c007e0963000280b140e9a0bdd03278093c12ca085907a18396c0c8a064b0007803240e8e074305c8807f40922046504ec8122c08b6099f015882264108e054902a38264c132a07df00e9807fc138902b1840582024171e074d003182f74007e09630002821640c96064503278093c058a000f024881194172209d902458116c133e046d04b283d0c1cb600c903a381d0c0c7a063b02ef817741706099500e98002c071204d504c18159c0ad209a704d0831440f1202b106608353c134504d580078202c1012096503df82284113a07a9054d82a1c075a074904cc81dfc01da09af04ea4116e1016080905c8825941e860e5b000781efc0e8e074302ab8154c0aba0c5d04d38211c1342063d03d481e240bbe05dd04ca82f4c0016038901d682a6c0efe04e4816dc1f5c16d101fd8405820241722038303a68018c17ba0b8f00028193c049e000f001f8258c021a064503258216412ca00c903df81d1c0e8601230094807f408ee02db01b78267c0aa60c5d042380f4409a2045b04c780b4401da0813049940b6e1016080905c8825941e860e5b000781efc13460d1d04b080f3c133e01d903f180b6c042e04d105058084c03ff01ff02ba8268209a3080b040482e44001e03d104c7803c401da063b0243c16ac130d03d18405820241722000f02ef822ec0c7902db84058202412ca0f43072d8003c019207bf03a381d140e860741043582194152e002700148269c00360567059c83cec108e000904c78116c07a101fd8405820241722038305c78018c007e0963000280b140e9a0bdd03278093c12ca085907a18396c001e010d03228192c019207bf03a381d140e860741043582194090e087f01588268c1a3a096101e78267c03b207e300fe8269c0ae2056b04d081e2405b6002700148006c16720f3b00048126e131e03d182ef80f9205b7080b04048267c17220217016d80f4203fb080b04048267c1722000f04b2803240f7e0a9700fe80d94042e03d184c78084c14160ba881e7c202c1012096104d1825940aae055d053e8269c13420b8700e4811ba0563038304048202c171e0063001f8258c000a02c503a682f740c9e024f04b2821641e860e5b000780434019207bf03a381d140e86074101b78267c0aae056302ae8269c1342002303c481f740562003b00218375c1baa0db7059c820cc13de096103bb82da409c1038384048202c171e0063001f8258c000a02c503a682f740c9e024f04b2821641e860e5b0007804340c8a064b006481efc0bee048f01e88121c14f6087f01c18048c02520ac901e78268c05a2036f043a8267c12d2055702b181574007609a704d08008c056103cf8405820241722082b03a682f74001e086b04328360c01da098f02ef80f941752063f07098173409aa0a6681c1c00141012080b05c78018c007e0963016280f44001e048f041881d3417ba064f01278259410b20f43072d804340c8a00c903df817dc0e8e074503a181d04025a012f024d8267c152e038304d382e440ad609a103c481f6c15ea03cf00148009c003602d281e7c202c1012099f0007803240e9a0bdd00ec8074c12c2099501e782a540786059d06114126e025e012d0418820dc106a0809040582e3c00c6003f04b180014058a0965042c83d0c1cb6000f006481d3417ba055702ae8269c1386002305cb81384039a09610258816741849038381418087c025a080b0404825941cb6000f006481efc152e036904d38155c0ae2056b01898268403b201df00e981e240fb6096104ca8126c15ea095506d48095c134502c584048202c0e9a0bdd03278093c12ca085907a18396c001e010d03228192c019207bf04d28241408da047700a580b14106a08370418821cc10da09a303a480b44025a021f0141813340fce036f054b80e0c134e0b9102ab815c406260beb01088076403a60a5b00f983ada099b080b0404825941e860e5b00078267c0aae09a7015982e5a0707080904058268c001e0965006481efc0e9a0bdd03f380dbc152e09a701898076403a6096102688265205a30749000782284113a080b0404804a4159200ed007b82e44133a098f01f7826ea058b0809040581d3417ba014b048282694049e096507a18396c11d2082104128207c0f16081b04d08078c058a04cd02ab80b44070609a704d1829741a3a01c505c3811ba099b080904058269411d2081b04d081e2c103e082503a682f74029609050127825941cb6000f006481efc133e0e2702668048c02520ac901b782e44134605d9068e8362c0b5209610076803dc132601d904c7826ec0efa03ef045e83302099b080b04048267c12ca0e5b0007803240f7e074703a281d0c0e82012d00978087c05060af5054b8269c099a043b059c8006c1782004105ac8296c1e1504cd840582024133e000f03df81d3417ba09a301b78083c042201d900e982584132a04cd05c88362c09a30a9505178167404d504cd84058202412c2000f04d180dbc144a01f301358264c0b3a0a368162c2024101609a100f181d3417ba024f04b283d0c1cb6000f006481efc058a09a303ee80e0c133e036f06288048c134e021f01898084403b201d304b0826540b360a9506cf835c20707080b0404825941e860e5b0007803240f7e055704d380b4406de0ab1054b40b460e8e074302a98211c1012080b02ab8269c12ca0f43072d80b44001d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaf4801fc202c1012096902168287a000b0809040581d3400c60bdd05c78003c0e8e074503a181d0412ca07bf001f8258c019200050327821640c8a0f43072d8093c058a038300fe804b40306021f014180e24133e0a9704d3815c40ad609a103c481f6c15ea03cf04d18347408760961059c8006c119103cf840582024133e09a103ed81e24001e) (ReplayFast.packedGroup 1 0x38384d1800fc018e012f00fe82ad400760b8707ab8263c084a0a9080fec2024101609a304d2821cc11d2082503c5817641a92))))
def a8 : List (Nat × Nat) := [(2,0xdf05182600fc077), (31,0xf9078828c132028), (254,0xa084001fa0ee05181c00a003001700b4040008), (255,0x1fe0df04302100c205f), (344,0x2f01700b005182600fa03d), (354,0x7f837c17e0a304c01e006e02e), (360,0xa004001f40f907803001580a301f00e0060020), (365,0x8c813c09a0300100038018008), (449,0xa084001fa0f907b03b81500a304c8218108078038014008203701800b4040008), (487,0x2e01600a703e41c00d7067028c0e205e01800bc03200d), (488,0x8003e81f20dc05a828c0f803d), (579,0x1fa0f1076821810802c), (589,0xfd07c82f01640a404a0218108034), (614,0x8c04001fe0df06802e81460a004f02600c0037), (616,0x8003e81f20f106e028c0f803d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a1048982bdc0b760b9106a480e220b77036906ac411a6001e07c1040582024041e04690109400f61012080b03a682f7403fe096103f18268c0b5601c1032e8185c0a5e0519011082654007a021b02eb416ae0b7605aa82dcc202c1012096100e081d3417ba09a3022d81f8c089e056f04d08086409920566801ec202c1012096100e081d3417ba09a3022d81f8c03fe087302d58159c007a021905c3815ba0b570809040582694001e04c90327836c413420d0900a1800ec14460cbe801ec20241016074d05ee8268c0cba0961071b81d5c0b46056706278245c007905a3871a80aea0437080b0404825841116089104d08264c02860ce2801ec086c001e074703a281d0c0e82080b0404821cc10ee09a503a48395c0aea0b3903c0800f4028e0b6106388164e171a0daa82bac1d2408760bae82b7c202c10120961000781d1c0e8a074303a08055418d6044f04d0815cc1e860b3903b1815ba0acf080b0404825840382074d05ee8268c0cba07e300ff8003c0f82074703a281d0c0e82052f05c38055418d6044f04d0815cc19ea0f4301b482ce4172201410670826520a5f080904058268c001e07c103a682f74189e0617029181464041e021304ca811a606d201ef06be406761012080b05c7807fc001e07c1000281d3400c60bdd02fb81d1c0e86086b0433804bc02ce021f014183974057602c300ce8258c04be0dc106d58105c134a09a701c680ff40c9e0645023a811b40a92056704b0814bc0fc601c104d1811a41342055d02b4833d411160213066f8211c06d207a905c880e2414160571052d8313c0c2e061d052e80e5c0c62082b01d6415c61016080904b080b0c001e074703a281d0c0e820155063582ce40066056f80a080134132a00cf04924159e001e07c104048202c0e9a0bdd03a381d0c101e0527030b8165414b609a301b781f9c140a025704d0815a419ea0cdf04238071403720d3501d0415261012080b03a682f7408b609a302978149c0b3606168297c1f9c001e036f03e08202c10120961011980704089e04df867a8268208db000f03e0820241016074d05ee825a41c66003f045880dcc101a09a3041b8208c12c208f701b780704041e0a45066140b0e0e8e074503a181d041016080903ba838e412d2042d06828395205770e3703ab81d340e960f0d0777820ec108607a703d282c8c1de20b2c80cec059c0266012f00028202410160b8f03a68018c17ba05f70007806740b1a055702ae815840a46058904d38270c13420f43016180aec0fb604df04b48031c0a5a052f04d18288c1a160547052d811b414f9054784048202c1346096900b3804bc001e0b9502278269410e60d1c8297c20241016096900978003c0f82036f029882e540a5e09a50439813aa0a63080b0404808cc1a66096105c2812c20a5f000f04048202c12d200c70141804bc0e96074503a081d6c172a004d05e082a3c134a0bd706ce813aa0a5b000f04048202c12d200c703a381d140e86074100e0806e412c20b8504ca812c40b3a0925028fc2f041cfd04df83ed820241016074d05ee8116c085a09a3030b8166c1a66096100e08113a033b0283010f8202410160b8f00ff8003c0f82000503a68018c17ba05f701c180dbc0fce020f010883a540322099500ce8116c085a04df04d08019c1182026d013583a8c144a0645051882e4200cf028300998003c101608090437821d4134a0749008381e24194a025700338016e00b6026e826fc20241016074d05ee810b41d2a056b04d3807140382096105c28221c0b3606190506812bc09be083501d040676000a000f04048202c171e006303a682f740bee038301b781f040fce021f00ff8083c1d2a021104b481384033a04d50275407fe1016080900ff413561012080b03a682f741a660191026a405b61016080904b08087c0306000f03e0820940f16081b0258812bc15ea09a104e18078c062604ad0108805ec0322016d0678413ae001e08090405825a4018e012f03a381d140e86074104348219c172a04eb00264146e001e08090405825a4018e012f03a381d140e86074104348219c15be023305ca813ae17820cdd03c58206415ea0f430232c1d7c1671019d84048202c171e006303a682f740bee00050270825a4070607e7000780dbc05060873043681d24033a064302df8119409cb0233013641386001e08090405825a4018e038303f380dbc043e0133009781f040e9a0bdd04d28041c156a05450119834cc1342096102b5815d419ea052704d380844037204d5875c82654041b0a6705c8406761046083704048202c12d20b8f003181d3417ba05f7000280e0c0fce000f01b780a0c043e07c102488258408ca065b032e8191417220d89012182fac04de0eb9048a80844041a019d04d341246001e08090405825a4018e0e5d009781d1c0e8a074303a082b7c0466003305ca82f0416720d89042c83c3208cb02830097820241016074d05ee825840a4e046502488263c084a0617030d816740bbe0d7a8248c20241016074d05ee825840a4e000f072b820c4106e09690063804d40262012f07ab800c415ae003b0053834cc134a04af030b8187c10da0425061480234132602a3066841196001e08090405825a4018e074d05ee8174c10e60617023282692070701330097820241016074d05ee8003c1346065d0511800fc018e0d0b022d80e0c12c20527068e8165408db0873043b8185c134a07490232c109400760f5704c740e0e1012080b03a682f741346045b00998003c1446003f0685819740f8207e30232811b41722038301c4411b60fc6080904058268c08b6003f032e8087c025e000f03e080da41d5e046d07008264c03e609fd0108807040ae209a68236c003c018e080904058268c1eae0ad7001d82e1c192a08e88232c1f8c1012080b03a682f741346045b0007800fc018e021f009781f0410e6087704d281d240076038307ab82e4406d20eae822dc21ec1241038984048202c1346098706c1821dc105a0a7881c1c003c1012080b03a680e0c17b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x80b04d18288c0e9a006305ee8001408b60b8f032e8067402c2016502e682e541a16099504d28073c10e605ba801ec20241016074d003182f74000a09a3022d82e3c0cba096103f18067403fe000f03e0817dc10d6086500e0816ac007a0b8702dc805840b9a099502dd821cc10ee087d04d281d24172a0e570172836ac024a012901b48033c1722098f050b817660bbe0397030d416ee03fe07e304048202c1346022102f7816ec0bb105ef800781f0410160809044b82244173a021282e6c20241016074d05ee8116c0cba05f7071b81d5c0b46000f03a381d140e860741028c824940c3600cf02ee824fc17220b390077832dc178202e482ddc08841012080b04d181f8c03fe000f03e0811a40aba) (ReplayFast.packedGroup 0 0x5b980e780554154a0e7880b2c003c1012))))
def a9 : List (Nat × Nat) := [(30,0x6f83201700a303f01dc0e006102b80c0052008), (45,0x2e00f004001c40dc05001800b405600d), (51,0x14107802c41520a304001c40a004f01b80c0040008), (178,0x2920df05c028c0fc07703801a00c204901b80c0052008), (182,0xa083fc1d00e006f836015e0a304782201000610280120060008), (206,0x5041be0a303f01dc0c2030), (255,0xff06f828c0c205f), (262,0x1fe0f907b03a01b00d504302100f8078), (269,0x2900f1068832014605802b81540a0008), (349,0x165414601e), (353,0x59407c828c132009), (449,0x14107f83d81c00df05182640f007003080dc060008), (452,0x1fe0fd077028c0e002c), (557,0xf907882a4146099), (562,0xb2809204502181080250090034014006), (564,0x2c00f1076838014606102f01600aa050), (566,0x1600a403fc1dc0b805182640f006102f015c050008), (584,0x5041dc0df054028c0e204901b80c005a008), (618,0x7f83d81b00a304c81e00e206903081740b2029), (623,0x2c00ff06f821810808002c014009c020), (624,0x2820ff07b03801be0ae054028c13207803080dc060008), (626,0x17007802000e206e0280124060029), (629,0xa083fc1600af054028c0d005001b80c0040008), (653,0x14107f82c015e0a805181c40a004901b80c0040008), (655,0x16502500a8049022810c08403400e006e03501800a402400a), (662,0xb2812807c83601a00c6054028c13206102c815c06e030), (663,0x2c010007b03b81d00b805182640f007003081780b0050), (664,0xf906c034018c0a304c81c40d2029), (675,0x28210007c83b81500a303801a00b0057028013c06e008), (676,0x58029010007f83d81be0b8054828c132078030815c052008), (691,0x5802900ff07b03b81be0c805c028c13207803801840ae008), (695,0xa404a01fe0f906f83201500a304c81a00b005702800c0052008), (696,0x165029012807c83201500a304c81a00b005702800c005a029), (698,0x12c07882b014606c01e00c0052005), (713,0x3fc1f20a304c821006c017), (721,0x1bb8b2a0a3), (725,0xff07c83c41de0df05c028c0bc0570280124060029), (732,0x2ca0520190092045021810806803081540a004f0248048014008), (748,0x2000fd07c83d81700b504c825c12a078)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9103218315c105a083704478362c0c5a0993056b81926048e0c148321c003c0e8e07430435821a41016080905cf818a40c6609530086811dc0a8a09a5031fc01bc18c905a584048202c082e0963001181094131e042d0215810cc0fba099f04308148c033a0e3703ab8168c0586000f044f8227414b608df02d28315c101e038105c8814cc0a7e053904ca8243c1326094301d3812cc0f7e01d500a1804e41c32015f80af80572070307dd000780d9c01de0381031bc184c0c4903818141809e414ea00ab80558013a027b0809040582e3c0e9a006305ee80014033a003d04cf81574134207dd02b1815ec0aae09a702fe8148c0ac2055302fb8003c0c2e061b052d8184404e20337013f80a140c460b9101b38292c144a013d062b83acc063e0e57007d83afa027b0809040582e3c0e9a006305ee817dc000a019d001e8267c0af60523030d8155c0ac2055d04d08185c0ac609a702fe8296c0c460b910525821840aa60e3703ab8168c0586000f03a38228c1142089d0416820cc1126088f02bf82584089e099302db8050c02b2019b00dd80724027a093902658265407420931049280e04019e0f588311c2024101609a704cf838dc0eae05a301618177407520995062b8224c12c201bb0227409c61016080904cf8155c0aa6056102bd815741342056304d3817f40c220a5b03ee806740c4a0b910316809c407520c5704168223c1212099281d4c17740bbe0861029181d1c0e86089f044e821ac10d2080b040482e7c0a7e062903198188c12a60475046b8169412c609cb040680ea20c5b080904058267c0aba09a102bd81d1c0e860ea3012b836bc134a0825023b8317418ad0625800780d9c1b690623843081d1c0e86086b04348202c101206228308c296c0fba080b04048267c10c2074703a18227c113a086b0434820dc076a0c5702d2818040c22061305c88188e0bbe0b9f029f818a40c660953023a8235c12c609cb05244184e0fba000f04058202406ce0beb05028261c04ae0d988308c202c1012099f041b8315c105608610291806741c6e075702d180b0c001e0869043280cdc04f2060704c78177c0bce0b91075980d9c0c22024301228261c078e044304d4418461016080905c8838dc0eae05a30161806740c0e098f000781d1c0e86086b043280c7c06520e57007d8261c07d2086d042682694108e0b950311827ac12c50607871b81d5c0b46000f03a381d140e860741040582024019e093f056b82ce4130e092906cc418061016080904cf8315c10c2019d00078249414e605dd04888264c172203670556417f61012080b04d08267c033a0e3703ab8168c05860969001f82034085a09a306ea823dc1a0a07dd041b821bc0b3e0961062b826940286025703c4805d4030a02890227809c4037605ef848882652033b000f0405820240f9e07cd001f8268a007b0809040581d3400c60bdd0002838dc0eae05a3016182e3c033a0573001e815cc001e07c102fb8202c1012096905c9800fc116209a3043a80dbc0e920e57009282e9c05c90573800781f0410d208650405820240866041702158109412c6098f005080da406de0b9104d18288c02520e57007881526021e09868050c003c1016080906868048a007b019d000781f04000a0809040582e3c0e9a006305ee817dc007a052702fd8268c06de00a104ca82494019e02d1030b8186c0b360a5b02ee82e4401de09e30095826cc14ae00ab028cc09e418cd02d180078202c101205188050c20241016074d003182f74000a003d029380674001e07c105c7817dc06de00a106998185c0cc206450321834241b1200c70688402860fce000f01b78202410160b8f003181d3417ba05f7001e800140a4e05fb04078067403fe07c1071b81d5c0b46074703a281d0c0e8200a102f780b4404da028d013c8083c0626021502c68154c0ac209a700f88186c0a92060105c88031c0bbe0bc100268263c09930035059c40b461012080b05c78018c0e9a0bdd02fb800140a4e05fb0407817f4134204c902b4815cc19ea021903008180c1b12064501684180e001e00c705ca8041c1aea01228300c17dc001e074703a18202c1012096304d980b941a12047500918211c19be00d7006780e8406f2098e8168c202410160b8f0264800140e9a006305ee817dc001e09a507628381c1b12025f04368192c08fe00c70168417f6001e080b04048095c134a025f0063817ca0bf7065d04dc417ce001e022505d083a8a0b9b0809040581d3417ba000f02b583704196a09a10063817320bdf07e7000780dbc03fe07c104048202c0e9a0bdd00dc80644134e055702b583704196a021104d08031c051a05cd85028095c044a0ea305d082692014307e7000780dbc03fe07c1040582024044200a100dc80644134e0557010840286050a0161011081f9c001e036f00ff81f041012080b03a682f74041e0cf5010a81634134201f100f78185c0c360b9104c9816540b3605df013582814131e0257012c8033c15ae0902801ec06741012080b05c7807fc001e07c1000281d3400c60bdd02fb8227412c207e3001e80dbc046600a104ca833ec039e0141011080584041e021502c68148c03e201ef030d82e4413260c5b02ef81d24131e0e5700188033c13c60717056f405061016080904b08073c0fc60e3703ab8168c0e8e074503a181d040b72015700aa826840282056b059c8051e028e09a68050c003c06de019d03e0800141012080b03a68018c17ba0b8f04928033c014205198330819140c860d1106c440286001e0809040581d3417ba092500678146412c2023301b781f8c0f8205f7044f822740c2e061b02ee8178c0bca0b9100778278c025609b305278217c01420a2302d2809ac101a06f9013f80e8402cb03810045400f61016080904b080674000a0b8f03a68018c17ba05f700078268c0cba003d04d3815ac1b8209cd028582684018e0a23030d805940b720995049281774172205bb8077832da0b73080b0404825840fc60e3703ab8168c0e8e074503a181d040b71) (ReplayFast.packedGroup 3 0x32ac050c0fba000f05118147c02fe006f00b0815141a16044f04398244c0376017504ca824ac1d45051f80078033c1c6e075702d181d1c0e8a074303a08202c1012051e82d2c003c144608090405826840fba095903998089415b104d9844b820241016074d05ee8116c0702052300ce838dc0eae05a301618203c0bf60595025a8105c084a061f026c8258c131e0643075d40e060a46080b0404808cc1c1a0530809ec00141012080b03a68018c17ba019d001e8267c0a460b8f02bd817dc0aae09a702ae826841386056302fe804f40ac2041704b18272c0b4a061f02128263c085a042b021981f741c6e075702d180b0c0702))
def a10 : List (Nat × Nat) := [(30,0x1be0a303f01dc0c2030), (80,0x140060028c10003801b80d4060020), (85,0x2500a803b81a007e03801b80c0052008), (158,0x3c01be0a303f01dc0e2068), (160,0x14807f837c1900a303401840aa008), (163,0x1ac086042012408e007), (175,0x8c81a00b00500248118088008), (178,0x2680d505a026412a07401e00e006a032), (206,0x7c828c132031), (312,0xb803fc1f20f507803a41be0b805182640e2060), (360,0x5002020ff07c837c1700a304000e0060020), (448,0x7c838418c0a304c81c40d2029), (468,0x1fe0fd07c83d41e00e907083741ac0b80518278132068), (612,0x165012408a043021006a0290128048014006), (620,0x4001fe0f607883841ba0c9063028c13c09903c01c409e029), (652,0xb882a00d003501800a404c008), (655,0x9402a014606801b80d4060029), (676,0x7e83c41780aa052021810802c), (697,0x5001f20b905182640c2030), (722,0x3fc1e20ce060828c0e205e02300dc060029), (732,0xa40320146068030815409e008), (733,0xa001f40c204101f00e006a030), (742,0x1700a003fc1be0d706482e014609904001e00e206802800c0052020), (759,0x70837414608604201c40da054), (761,0x5001fe0af05182000e206f02780e0060020), (765,0x7f83e41ec0f106c0324170078), (766,0x10007c833814609903001780ae028), (768,0x8003e41ea0f006a834014609903881a00c0050), (769,0x14009403e41920a304001a006e03001780a4040008), (771,0x12805882a014606801a80c0052008), (776,0x10007f83e41ea0f007483681ac0b8058828c13c099038818009e029), (777,0xb803c01620a303e81c40d004f), (785,0x14808003fc1fa0f907a83c01d20d605c028c13c09903401800a004f), (786,0x17007802c014607d03881a00a0030), (790,0x1fe0fd07c837c1600a304c81c40de060), (795,0x170078028c0fa071034014009e030), (799,0x9782a00d003701a80bc052008), (801,0x7f83f41ea0e106e82a014609e03881a009e03701a80c0052008), (804,0x12907801c40dc068028013406002d), (810,0x1fe0f1070837419c0c8054028c13c08604201c40d005e02b813c09203701a80c0052008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23d018782ccc08eb0b310590401be061a000505308202c1012099f02918399c0c2e0b87030d8021410b20897062b8226408b6003f0430838dc0eae05a3016180674001e074703a281d0c0e8200c701608269c0aaa09a100378263c124a017f02ef820f41722035b07598153402ba0e57023a804bc009a04b785e08120600660b38823ac003c018e0117040582024024e012b023181e3c134a0433813082fea02bb080b04048261c10ee0e008037c20241016099f000280b04134e055504d080c3414c2052307338185c170e0595004282164112e0c57044c8116c007e0861071b81d5c0b4602c300ce81d1c0e86051f009780cb400de015902198211c115e053b0426826541286015d04c9405661016080904cf8262c0a72099500ac8264a08670809040580b04134e000f00638045c14c20b9101ad83acc11e200ef01928049c067a0463068d40c36000a000f00428045c10b2080b04048267c112e0c5700118067414c20433020b810ac084a0963024081214131e02ad0160821cc107a09a702aa8268408ea0b91018680d6c1d6600ef049380cf4024e0e89025ac0cbc0645047584048202c133e055504d081094131e041704b18225c18ae003f04308148c1316053904ca8250c121e099300ae8296c0c3e062f02ea80e0404660b89021fc2e1418dd015d83eb8116c007e0e3703ab8168c0586019d028f8058402b2080f02ca831bc096a01390528813d402ba01d501d34056602c207d7071b81d5c0b46074703a281d0c0e82080b040482584027201588042c202c1012099f044b8315c1132045b001f8008c10c20523071b81d5c0b4602c300ce8001414c2074703a281d0c0e82003d015680afc057202c104d3815640aaa09a10788802140856042504c780c341316053900cc826541326061f03eb81654170e0961028f804e402c2015980ac805141672043b001a8100600220b508186c202c1012098f00078288c007e00c704cf8225c18ae045b04308148c033a0b9101ad83acc01de01270097804cc065e051f068d8296c10e6061f06ed813641d7500858788800fc001e003d00638202c1012099f044b8315c08b60523071b81d5c0b4602c300ce8185c0c360b8700cc8021410e60c1d04d2406660e8e07430435821a4173e0629009ec18cc12a5008580078288c007e00c7040582024133e0897062b8116c10c2052300ce81d1c0e8a0e8f059b838dc0eae074d03a582e441a72035b07598292c010a013d019280c3c0622030d061a82c340eaa0b0700cc8147c025e0a75009583124094207bb0429826f20333080b04048267c0a460861044b8315c1722008507598003c1446003f00638116c1c6e075702d180b0c033a074b03a281d040eb6086b04348263c124a017f041e8254c0a9a043f07008049c025e004d05e082f5a027b000f00638202c1012032f0196829d40a3e04a104c7810fc02fd00858007821ac10d200ef007d8254c02fd006384358219c071e0400801ec21ac10ce080b04048258c082e03fc8011c00141016080903298155c134e02c104b18105c1a110005871b81d5c0b46074d0450822741016080905c78018c17ba05f7000280b0c033a003d04cf8155c0ac6055d02bd8148c10c209a704d0817f4027a09a3022d8225c18ae0085052d8185c0c3e0433020b8109412c60023023a8193c14fa0c4f043b8245c0c5e0198823ac003c1012080b04d18288c131e0b8f071b81d5c0b46074703a281d0c0e8202d903c4800ec08ea0d0b003780144006a0b3900a482d9208eb080904058268c133e0b8f04508227414fa0c4f032c821dc122e062700ccc16cc18a60eba8042c00141012080b03a68018c17ba019d001e82e3c133e057b009e8268c112e0c57022d8158c0aba055704d3817f4138609a104308148c0ac20553071b81d5c0b4602c302fb8003c0e8e074503a181d0406ce00cf00428105c0856096300118288c0a3e006f00b08342c08ea096103ec8050c0332044f00ac80b6403760789001d8265416c60a73059c804ec1325047584048202c1346074d05ee82284113a080f068e81654096a0877030f8313c122e062f01d2c12dc0b65019980a180584025e000f05118202c1012099f044b821841c6e075702d181d1c0e8a074303a08113c02b201bb04ca829cc1d2e08af04c982e4408ee013b0564826941672078f001d82d8a010b0809040581d3400c60bdd000280674007a0b8f04cf8158c0aba057b02ab8269c0bfa000f02fb8154c0ac209a1009e8268c06ce00cf044b8315c08b608610291838dc0eae05a3016181d1c0e860617030d817ec12c207d900a18173c074a0847062e822bc0a86053b05c8826541d7609930525806ec0272015700cc80584031a0085002640e961016080904b081f64134e0475012f8258c139601610227806ec03920995026e80e920b9f080b040482584028607d900078033c133e0897022d82184033a0e3703ab8168c0586074703a281d0c0e820d09016c8008c0a3e0789001d8058409a60b6300ac806ec16720995009d8136614e6099281b3c20241016074d05ee8267c112e0c57022d821840a460e3703ab8168c0586000f04c782494084a099502fd825840fb2014300dd8055c02c2017f012f83424172a02d8812fc003c10160809023a811dc030b096305ca8269202ff080b04048263c0e8e074304358219413520c2b0423404f61012080b03a68018c17ba000500ce800f4171e099f02b1815740af6055704d3817f4138609a10291815841c6e075702d180b0c0bee000f043481f740702013d044b8315c09b2096100a1805fc131e09250212826540c2e061b02d5806ec0b9e05d302ef8179c1226015705c880cc4030a036707598289402ea031f012b8395c127a0cf880bfc2024101609a104b08050c0e9a0bdd04cf8225c18ae045b03ee817f410c2052300ce838dc0eae05a30161817dc001e074703a1821ac10ce00cf032a8258c04be041701fe82b74134a047502e98095c0f1209a90650805d41266017f056b419561012080b04d08195412c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x74b041e821fc08e6046105db826940ea60b09058582c3c164e0b13058c8092c1722098b029c826ec0377099504c98033c03760ad700b0c0584154d024b80078395c1016080904b08267c18ae019d071b81d5c0b46035b06e783acc1496023d019780cb40662012705758033c0f3a092506df815c2047b000f01ad82284113e089d018f80c940496) (ReplayFast.packedGroup 1 0xddc22bc02fe053b00dd4092e1016080904cf8148c0c2e059504b082e1c0c36000f008b8225c18ae045b001f821841c6e075702d180b0c0e8e0745074782cdc0e9a))))
def a11 : List (Nat × Nat) := [(2,0x6f828c0fc077), (17,0x3fc1f20e106f828c132077), (30,0x1f20f605f028c132036), (49,0x3d81ae0be05c02dc146099), (55,0x10007c83c41be0a304c81dc0c0037), (66,0x10007c83c41be0be05182640ee060), (158,0x7e83e81ea0dd05f02ec1640aa), (172,0x2520fd07883741b00c805182800d006002780d4052008), (174,0x78833414602c), (176,0x9483200d005802a8134092008), (191,0x8003741b40d806802e81700a305002780c0034), (194,0x2500b605702a010c0840340104052008), (204,0x3f41ea0e106e82f814609e), (221,0x8003841ba0da06c03401900ba05c02a01460a004f027410c08403401800ae04902080b4052008), (286,0x74236185f01f80da05181fc0fa074033017007802d), (293,0x1d082000f907b03c41b40bf05d82e016e0a304f02640fe07803301800ae02d), (303,0x12807f82fc1760a805181a0052008), (390,0x10007c83c41be0b905182640ee060), (435,0x4001fe0f6078836814609e04c81e00d006002b813c068029), (466,0x7e03b41d40e406e831415806c), (512,0x12904201540880350120030010005), (537,0x5702a00fe06802780e006e03001780a401c008), (543,0x3e41e20d80648310132048), (570,0xe2c6c307203680c805a), (576,0x165012408a043021005a0290128048014006), (602,0xa083f010007d03d01b00b803c), (603,0x2ca04a0150092045021810806801c00dc06002d014809402400a), (810,0x1fe0f1070837419c0c8054028c13c07103401780ae03701a80c0052008)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8fb019e8381c04aa09a500a5820c410da047303a48211c1cae03e301bc80df406f6098f04ca83aec019e00310150818641a6609aa81f1c003c1cae041704058202417220e3703ab8168c0586019d049681efc01ae0125009780cbc064e0a4b030c834541a660ad681ccc1b541016080904cf81544171a06e300078045c0d56085904d381b14082e0b91056881ab40dd609a3036e81bc40a4606c90430838dc0eae05a30161806740dc209f1036681b3c0e9a074b03a381d140e860741045181d6c0dae026f013981e740fc207e5069981ae4132606b504b082e14095e06d3047b818641b3e04b1025283344044e0a4b03618133c1d7604c50255813040d5e06df036081ac40d6e03e301cc803ec10fe0125042380cbc1cba07a90242c2a0c064d0399835082024171a068b0353821ac0d3e0869034c8219c0d2a0865034981d1c0e8606a901f480de406fe0399042381a1c0d1e0473034e81a040d06069b04c681a5a07c700ef006780f8c024a092d0096806fc08c7000b00174091610d2086504058202404860a2501228261c10da0df9019840cde1012080b04d180674001e04c7012881f74066e0c550502837a41be608b7069980f1e09620960819bc003c0e8e0745074782cdc1c6e075703a681d2c10d608650405820240506035301a480c44061e0c35058681d54160e01bb0092803bc01f600f904c780fa406f209bd013ec1e1c16e101bb83a681d2c1c6e0757061a82c340eaa0b07000781d1c0e8a0e8f059b81d440f7a07bb075840606001e003d008b821641012080b06e08269c12c60b9104d18067413e2074b03a281d041142089f03ad82684177a04a104e1809440fba0845041f81ebc0906018104c3821b4144a0de904898391c1d7e028301a980a2402ea017701c0803ec024e012501a4805240ffe00cf03de81eec0622092505f3826520303080904058268c033a000f03a381d141d1e0b37071b81d5c0e9a074b072b8090c04de028301a980494069207bd03dd80c441b1a09bc804ec202c10120b9104d18008c0a46019d0002827c4001e08a1044f8042c058209a702aa82684177a025103ee806041cae0243013780a0c04fa0127009283914018e009d03c7825a40296086f0561406061012080b04d1826840fba025100078042c1722019d04c3806ec18aa0a0506f4837cc116e0d3301e5821b412c204b100c0809ee181209a480ddc20241016098705c88268c001e0283013e80f2c144a0e45075f803ec024d006f840582024133e0023071b81d5c0b4602c300ce8001413e2000f03a381d140e86074104508227c10d2086700378268c06be01bb062b81e8c104a082d0419820dc1126088906ea824ec11f2096104d082ef4046609130474823f405120279013e834dc02ea09a700a2815641b820e45059c81514156a003b01eb81c1c0e1200530242800cc10fe093280ddc0014001e08090405801bc1346035f04cf8008c0a460a6104f8822640afe01bb023180cdc13420251025080ab4021602c101e38269c0ab2027a8250c3704007a0449842c815e2066f0463014380cdc0506000f00dd8395c1132000504048202c00de09a301af8267c10c2052300ce829840abe0d7904d380aac05820963001e8105c022e0c3702208112408c2087f0299814e40c6a09bb009382654132600cf0625825a406e609608231c202c1012099f00378268c037603c5044c80014001e035f04308148c033a0a6103a381d0c18aa09a102af835e4134e02c104b1800f4082e0c3b0699809ac04e607e101298264c134a053b057840f161016080901218091c14520b90813dc003c1cae080b04048267c0a4603370143809ec078a04490299814e40bbe063504ca8250c1326098f062581df4048e096105c2812bc17c2059b04b4411261016080905c883acc14960bc28220c003c0e8e0743040582024108e0b9f02a1814ec172209930525827b2078b027d019b80a0c1b82000f072b8202c1012099f04308148c033a074703a180f1407960e4502208049c173e0727061f81cac0887031f05c840f2e1016080901e54110604fa028306e080674001e0e45009382e4c085604a1023181512078b080b04048267c10c2000f04d480f1408820e450093406ee1016080904cf815fc113200050007801bc1346035f0011821840a460a6104508227c130e01bb04d3815640aaa0dc104d082ef4055a010b012881f74061a03c7026c8110c088e0449043f83aec17220d89029b824440bca0acf0571413661b82080904058261c1346099f04308148c033a0869043280cc419ee0de10042809f40797087504368346c12d103c7800782024101609a301af806740c36061f0212810b41a66098f04b48307c0a3d033181e3820ac0795032d8405820241326098704d182284113a0869043282e44048205b7075f820ac078d030d84048202c130e09a304cf81d1c0e8608a1044e821a410ca09a9042382e7c0a76085105c88264c078e024102db406ee1012080b04c38267c0afe089900378268c0046086102918001414c209f10007821ac10ce02c1015b80af412c6003d020b82164022e0c37061d80fec1a660b8d00dd8092c091e086d0241406ee001e011704048202c130e09a301af8267c10c2052300ce81d2c0e8a07410450822740eb60869043281eb410fe047304d28094c010a082b043a80f1c12d20cf70317809cc0b6e0b91019b809f418a6053d052580c7c06520bbf06208265401f2030f05f381e140f760b708042c20241016098704d182284113a0869043280f2c12660cf7031783af200df080b04048267c10c2052300ce8001414c2000f0451821a410ca003f044b8315c11320085042c8045c061a0e67030d801bc12c60dc104d380adc057a0b3500dd8261c02ba08770125820f410fe046101e58245c0c5e0b9101ad83acc1496054d04928033c01de0ab300934092e0e8e074304d483d6c108d01bb840582024133e0523030b8165412c20b87044b8315c08b6003f0430838dc0eae05a301618003c0e8e07430125806ec108d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb910365802740d46096306e0800f4082e09a7042c8045c1cce03fb015b80af4171a018102a880cdc0d7a0245012980e640506035301a480c44061e01bb061a80494161a0e570077803ec01f2075504c383afc131e03e90583821b406f209bd05e28269204a7041707338003c022e080b040482e441c6e075702d180b0c033a0a6103a381d0c04a6) (ReplayFast.packedGroup 1 0x2383a283a3c166e0e3703ab81d340e96086b043382194033a052304308008c0dde006f01b1819cc0cda067702c3816041346))))
def a12 : List (Nat × Nat) := [(17,0x1f20f6070837c146099049021810807f03b81800bc041), (66,0x3d41e00dd05e02c014602c), (78,0x7e03e41e00e106f83401800a304c82000ee037), (221,0xa304f0168074021), (290,0xfe06002fc14609e03e81c40da03e), (293,0x8003741b40d806802e81600a305002780c002c), (317,0xa7035c19c0c906382b810c08403f81780a004f), (318,0xb882780bc04f01f008003e016), (390,0x8003c01ba0da06c03401740a305002780c002c), (406,0x1f80f006602f014602c), (408,0x1d80bc05682a814802c), (482,0x1c20dd05181c40da02d), (483,0x7403601a00c60440218108048), (485,0x12e05882b414606e02780f806e030), (544,0x5f01f20f507083741b40ba051827810002d), (545,0x17c07e021810808003a01b00b803c), (548,0x3f81be0da06b033817e05e), (561,0x11802c0154070035010006402c008), (578,0xbe03f010007f03e81d00d8066032010807802200f007002400a), (592,0x1fc0f907b037c1b40ce05182640bc036)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d1031c82084106a085d02e382604122608e901eb8309a094b0533076740e6610d208650405820240a91004380078202c1012096503df8001414c2086b043380b34019200df00688258c07f609ad04c7813b4008502cd811c820241016096900078014c0252098f045d8177c08420a08811cc003c0f4207cb06ea8209c1b1500538007821a410ca080b04048048c0252035f0076803c40a9209a28021c20241016096905308003c0bbe042104598186c19ce035d01748048a0043000f0405820240046096503df80014133e09f101ad80084058200c904d38155c0aaa09a100218263c00a602378091829d40f4207cd0093c22d41ba90053840582024133e02c104d38140c055a000f01ad82984025a012f009980a0c00a607cd00938066c13460c5506f58151404860d9c80cdc003c0f9a080b04048259401920e3703ab8168c1cb607bf03a381d140e86074103398066c07de061f052d8236c009a0bc10058830cc1671019b800781f341016080904b2803241c6e075702d18396c0f7e0617030d8165411b605e304b0802c4132a01d500144049e1016080904cf8140c0842012702cb805160ce606168093c003c0f9a080b04048267c0a06035b04d1837ac10de05448029c202c1012099f02818003c06b609690210822cc046d004384048202c1342099f01608269c0a06000f04b280324055a035b071b81d5c0b460e5b03df8298401de0a750096804d40506012700cd8014c12d20043079d800b401520145011bc268c19ce07dd06f7837aa028b08090405825a4001e00ef04598165c0ce6042106e18187a008708090405825a4030609a1071b81d5c0b460e5b000d81e0c028a0b590021826940296086f0131836dc02ea07d904b0405161012080b00a28268200a70137009a804bc025a08090405826841c6e075702d1825941cb601e70029801040036078305ac805161e2601450048c067c12c10053800781f3401de080b04048259401920e3703ab8168c1cb607bf03a381d140e860741059c83cec006a002d0054802c40122008f00298292c08420a5b030c4079e001e07cd04058202412ca00c9071b81d5c0b460e5b03df81d1c0e8a074303a0802ec16720f3b078b402ee0082001b005d8014400f3007900164066e025a0809040582684133e02c104d38140c001e0965006480afc055a0e3703ab8168c1cb607bf005a802cc005a0029000b83cec0006078305ac83c4c028a096100f3808e4033e019b04b44067e1022059b02584066e001e07cd072e80d3c025e035b03a581d140e82075b05e08014414b607f1011b82a0c04a203488010c0014001e035b071b81d5c0b46080b04048008c12ca0e5b03df82984133e09630037810540816096904c781f3401de01250096800840a4a051300b140086000a0a6100118202c101209650007801bc01be096302058263c0f7e00ef01ad8105412d207cd0092804b4069e0e5d04cf80a0c024e03e300cd812941c6e075702d18396c0e8e074503a181d04004209a7016e83114033e01a1059c800b4001a00650239826940353078101df401961016080904d3806fc132a01c904b08267c06c602b304578226c0aa2082f02718270c0c1204b08010c001414c200230037820241016096304b28003c01be040b04c781efc01de035b020a825a40f9a0125009680d3c1cba099f01418049c07c6019b025280fcc0ca601350097827c40e8e074302aa8153c1342002101b180e64108e048304ca821cc10ba02a10005816441eb2024a8010c3974069e013300968003c0f9a080904058258c06b60e3703ab8168c12ca0e5b03df81d1408e6037d04d28000c0f12026100168009c06920c410032806a400420957040181fdc058f02cd01634129607c6080904058258c001e035b071b81d5c0b460965072d81efc133e09f103a381d141d1e0b3703a681d2c10d6086701fc82374118a094b0276828540aaa054f001682684002e000304ca80d8c0f5a083d04de82c1c0eaa0b0d061a80c3c06920263078740f8e1012080b04b1821ac10ce0855042c80fe20337080904058267c0ce609a30002829840046006f0302818340b02060f032f8003c12ca07bf04b18102c131e00ef01ad8105412d207cd009280a0c024e00df04358219c0336055506f58268410620ded062a82584048a04b1027a80fe20337080904058268c001e096503df803bc000a035b009280a0c025a0963071b81d5c0b460e5b03a681d1c1146086b04338269c118a02dd01fc8066c034201bf0122800b4132a0c5500068268409c60551026540e661012080b04d18003c12d207cd000280d6c1c6e075702d18008c12ca0e5b04cf827c40e96074703a281d0c0e82075b02aa8153c1bd609a104238181c04a20c5503d481fcc0fde0ad28037c202410160963000780d6c1c6e075702d1825941cb607bf04cf827c40e8e074304358219c135a03fb01fe8155c0ab2055502a78140c129609a10037803bc01a20a75009680a0c069e0e5d050a800b4002e000304ca8049c06fa084701b1821740ce609a30673809141bc1037d800780d6c0e8e0745074782cdc1c6e075703a681d2c1016080903d6820f408e609bd04d282c1c04c2075501a482c34061e0c3481b1c202c1012099f03a381d0c108e08af019bc21740b2102b784758377a024f000f044b8339c04a5006f840582024133e054f02ac8003c06b6096503a381d0c10d6086504c7801bc024e0aa102f1821fc18ea0d148093c202c1012099f02818003c06b60965019b80604056e0833041b8225c1ba60ce706f580a0c024d0337840582024131e086b04328217411d60e1301f440ade1016080904c78267c10d6086502c883b3c02fe087f01f44094e001e035b03d1820dc112e0de880c0c202c1012098f04cf8003c10d60865007d80ac407d2083707678164200df080904058267c0aaa09a10281815640aae000f03df8219c0ce6058b04d18339c048a0de1014180494024600f5045a8035c130e0c9704b44008e000a0a61040582024133e09f1000781d1c0045) (ReplayFast.packedGroup 3 0x19dc04dc025e012d03368001410d60865019d8102c0842019b04b1825a403ce0b8301f2812940c71033b82ef819b41c6e075702d18202c10120965072d8003c0f7e0a610435821941db209bb01f58140c01a2000d030d80b9c004d019b8141804bc025a000505308003c1016080902058108412c60969015680b040f9a09a702aa8140c1342019b04d1804a606be0c548021c202c1012099f001082e440cda000f0011825940f7e0005053081d1c0e86086b04348219c10ca004303e68035c00a6012300948263c06ba035f019d822ec0bbe09a301f2826ec112e040b02108258c058209a702aa8140c1342061f052d812940b22))
def a13 : List (Nat × Nat) := [(16,0x7c837c1800a303e81dc0c003e), (17,0x1f20df05182640ee060), (33,0xa003e41be0c005181dc0c003e), (41,0x2800fd060028c0fe03e01c00d4060020), (50,0x2000f906f83601ac0d005d02e414609e04a01800b2019), (55,0x7c83d81be0c005c028c13007f03e818007c036), (60,0x23009801c00d4066025010006402c008), (72,0x7c83601a00c60548218108048), (93,0x9b04a02300b6054026007c03801b80d40600290100064010007), (147,0x3e41600a303e810407a028), (148,0xb803c00fe071036013c082030), (162,0x7c83d81e20e80708360170078), (192,0x4001b00d405c028c14009803e818007a034), (205,0x2820f9070837c1720b505182600ee06c), (207,0x3e41b00d00648318152048), (212,0xa0821808c02f0148058010007), (243,0x9b04a02300b6054028c13007701f00dc06a029), (283,0x2800f9060028c10007d02080f8070020), (284,0xfd07c828c062028), (297,0x5c01c20d105181fc0fa030), (347,0x10006d03601a00bf05e828c13c060), (355,0x8b83d80f007703901980ac036), (358,0x2800fd07c830014607f01f00e0050020), (411,0x4001c20dc06c034013a060), (413,0x5041fa0f907a03841be0bc05a828c13008604201f00ee03e), (433,0x10006d03601aa0d005d028c13c060), (446,0x2fc0fe05f82ec16e0a304f01fc0fa05e02780f803c01c), (460,0xfd07882f014602c), (497,0xf606f828c13e036), (594,0x1fa0e106e828c130095)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7bf00968255c14290003840582024133e0005071b81d5c0b46000f04508227c10d6086705308008c12ca07bf072d8003402160111008b8046c06860345019f8258c07c609a504db80fe41b12041501ce8102c082208c504a5813b412d2098f02aa81f340b8a08970339805ac10e6012d0097804d4065e093b050a800b400060821000b803bc0b2209950759814cc18a60323049a8264a001b0e3703ab8168c101608090011825941cb6000f03df8267c000a074703a1821ac10ca000d033b801940aae055902aa8153c0a0609a100ea8015414e2041d008f8276407d20aa105c88384c109a0d5b03d1820dc112e0eab0129834ec1dcd011f802a8107403aa080b04048267c00ca0503033b8218c1c6e075702d1825941cb6000f03df8298410d60867006881cdc0c36061704e98177c039a0735019d826541722011f046f8258c1daa03fd000580d6c0b22046104a58123c005a024b01958110200ab006504058202412ca098f02558104400a904ab80078202c1012098f006880754133e0503033b838dc0eae05a3072d81efc14c204ab030b8188406ba02ad017383cac039a012b04b181316025a0a148255c003c1016080904c78034403aa099f0281819dc10c60e3703ab8168c1cb607bf053081d1c0e86086b043380cec12c603fd0230826c4091e03ad008f825a414b608df02c880d8c04960b9f04ca800c4172202a1073740eb6001e080b0404803b41a56081304c340cee03aa080b04048267c0a060677053080ab4037e01cd030d40756001e080b040481f3c0f9a09d504d1407361016080904cf819dc10c6000f04348219401da00ef0078834ac130e0b91041680cc40c5e059080dfc202c1012099f0281819dc10c6000f008f825a4021e0a5b00978237c02560a8d02c880d6c13460b9102ca80562023f000f0405820241aea087902cb8291c12c209a303ec82a3405060ed68087c202c10120969052d8147a00ab080904058258c055a000f04b280344133e00650281819dc10c60e3703ab8168c1cb607bf05308125c091a04950214825a40f9a011f00968015404ee0e2300878296c037e061e808fc003c1012080b0214825a40f9a048d04b180ab412ca00d104cf801940a0606770431838dc0eae05a3072d81efc14c201a1008f809e4021e012b0546806fc06b609a3030f82e44112e059505c3805640b21010f8007820241016042904b481f34092a049704cf8140c10c6086904328043a023f042900d08003c1012080b04b481f34092a048d024b8258c055a096500688267c00ca0503033b8218c1c6e075702d18396c0f7e0a610434821941c4601e7052d80a040c3e01bf0087c047c01da00ef045f8261c1722010f06f0406fe1016080904cf8003c02560a8d01ad8268c1722089700cc81642034308090405825a412c6012f009b8079a0187080b0404817741bb201d48044c20241016042904b48003c092a048d024b8258c12ca098f0068819dc1c6e075702d18396c1c4601e7052d8030c0c3e04ab02ee8376200cb080b04048269c1db20043816080086082209628006c38dc0eae05a304058202400460965072d8001414c2099f000781d1c0e86086b0433800841722066d0021804b4025e0135019d8263c01a2006500018269c058202dd04b180f8c039a01c900df8231412c2099501fc8224c0bba053302c8818f410ba09808001c202c10120b9100328003c0046096504c780344133e066d071b81d5c0b460e5b03df8001414c2074703a1821ac10ce055902a78140c01120029001382e8c1296000d079d8000c132a001b02ee814cc12c6063d01fc826041106085d01d6820b406c50089840582024133e050302a7815641722006504c7819b40046096500028298410d6086701738068401120963020a825a4095600170006826540bba053302718187c0c7a04f3052d80fe411be088301b1412ae001e08090405825a40f9a096504c7803440cda0e3703ab8168c1cb607bf03a381d140e8607410016807540c3e0a5b049f8319c087b0769059c40756001e080b04048263c01a2060902ee81784132a01d504b08224c129e00b384058202412c2086904328261c13de03310257816bc1285008981738003c1016080904b28263c01a20e3703ab8168c1cb607bf03a381d140e8607410059810f40786061f02ee81784132a000b00ea800b412c200a9000d8022c01120b390076800d407af0987043a836da0343000f04058202412ca00d1071b81d5c0b460e5b03df8186c0c2e05dd04ca8002c03aa002d04b08252c0b36059502ce8344c12d20ce7028f40196001e080b04048008c12ca098f00688267c0cda0e3703ab8168c1cb607bf00028298401e2006502ac8153c0a0601a1017380f5c0c3605dd02f0826540016002d00458252c01520d1281ebc001414c20023040582024131e099f0336801940ab2054f02818068405ce000f00788259401a20e3703ab8168c1cb607bf01eb802cc087a03c3030f817740bc209950005800b4016b00a90045402ce05ce000f04058202412ca00d1071b81d5c0b460e5b03df802d4016604150016809a412d2001703e682f04132a0a5b01f5c17740c3d03d7840582024133e055902a78140c0342000f04b2803440cda0e3703ab8168c1cb607bf04358219c12c6041504b480f5c005a094b01fc80adc105a0837044b8224c1b1609a304b0808cc1d9503d784048202c12d2096304cf8140c0a9e05590336821ac10ce00170006826540bba0533030f8138c14b604f3046f80adc07f101a180078202c1012096500688267c0cda0e3703ab8168c1cb607bf04358219c0052002704a583cec0036076904b180fec07f20415015b825a4105a083707ab8362a00cb000f040582024004609650068838dc0eae05a3072d81efc000a0a6104cf821ac10ce09a7076c80b0405ba096301f180734039201a1046282584005a03f904498003410fe0064819dc202c10120b91000280cec08a6044501af8269c1db202c106dc40d7e0e8e0743048640cee1016080905c88177c0675) (ReplayFast.packedGroup 2 0x5cb02e4801b41c090055800781f1c0f9607a103cb8038407e6000d0469829d4103a00f104994008e1012080b01558269c055a096301578003c06ba08a1044f821ac10d20867043280444022e034304d280fe41b12038f02e2825941c52087303df824ec103e081d000682ba402d6098701e481f34002f05c7070240036001e080b040480e3c12ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2290541401561016080904cf813dc0a9e03e304b181d3c001e086b04348219c10ca07a1067281f2c0f9a07c7044b8261c134a005501fc811cc06be0813049980f24056e) (ReplayFast.packedGroup 0 0x8dc0c9c00db))))
def a14 : List (Nat × Nat) := [(1,0xf906f828c0ee060), (6,0x14106b82dc14609704001e4070008), (11,0x3c41de0ed058028c110028), (16,0x1f20c105c8218108036), (17,0x1fc0ce060028c0fe07903b80fc070035), (33,0x7c830417208604201fc0ee057), (42,0xf807b037c1ae0c005c828c10006001f00d806a031), (50,0x3e41ac0c105182600fe077), (54,0x7f03e81ec0f2069033010805202200f007002400a), (68,0x12808c03f41f20f607083601820b905b02d014609803c01dc0b203e), (89,0xfd07403601a80d005e028c09002c), (90,0x2680b403b81d007803801b80d402e014), (97,0x13407e83e41ea0e106c02f01720b40518164052019), (135,0x4a01d20a805180dc06a030), (141,0x2f80fc04001fc0fa07903a01b00d206602100f005202200f007002400a), (208,0x14108c02d81500a304c01dc07c035), (223,0xf9074835c1820b805181fc0c004f01f00f007003701a80c0040008), (234,0x7c8304146031), (431,0x1c20df06b82e814609c), (470,0x3e41820b8051827407a035), (491,0x7c83241520a30430210058028), (501,0x8003f41f20f607403601aa078), (542,0xb28092045021810802700b8048014004), (610,0x14106b82dc14609702c00e0040008)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96503b880784023e0323008b826dc080e040d0195c05ac131d032384048202c12c60e4704b48003c10d6086704328048c0256040d007f80ac401da03fb052c82e44131e03e7050a80a4605ee0a1a808fc202410160969043d8391c001e00170091804ac081a08cd007f8046e05620b90800bc202410160969043d8003c127608ab040f8005c11fd005584048202c12d202ad04b18003c0f4207cb03e781f1c134609db00018101c081a098f000a829d4068a0022800ac003c101608090077803c407320b908001c20241016000f03e78268c0f96098703e381e8412d20869043382194119e03bd040f8209c11d205c701e440006000a0e3703ab8168c001e086b04348219c10ca080b04048267c0006074f01ae80ab4055602af04b180f8c134e055702aa8153c09ee09a1000083bec1cce03fb04b28396c01ba000d000a81e840f9607cf03e681f1c130e09a304678225c103e082704f7823a4079205c9015b40056001e080b04048259401ba0e3703ab8168c1cb607bf008b8258c06ba099f03a381d0c0246012b0233826c40926048f024580ac4134a0d3f05c881e2404a609a3008f81f7416d90001840582024133e0005000181d3c055609a7027b8153c0aaa0557015780ab407c60963015280aa4001e035d04f8838dc0eae05a303a381d141d1e0b3703a881d340e96086b04338038400aa098f020481014080e096504b481efc1cb607cd008d8048c025a0133017e80d3c1cba0957000682cbc0052002701fc81d4c16120b0b058782c9c16260b190195808f40002087f06fc80f6406be087303d48094c069e032f00978003c1012080b04b481f341c6e075702d18396c11460b3503a780d741142089f044e82e441b260b33019181da4002a004f014883004045204748191c1d3c1012080b04b18269c1c6e075702d18396c001a0e5d000781d2c0e8a075b070182b9404520978800ac003c1012080b04b481f340e96074503ad81d640ed200150027808a416fd000184058202412ca098f04cf813dc10d60865000080c8c04a603e5013dc0e1c1c25023d814182024101609a1013d8047a0003074703a283a3c166e0751059781d4c16120b0b000781f341012080b02aa826840aae09f1071b81d5c0b46074303a082e440676035f023980df4134a0001011e40cfe18820b38819dc202c10120b9104c78003c0e9e035d04518227410ca085d012680e1406920c110131809841716090505ed817d20657080904058267c0aaa09a102ab8003c0e9e035d04f8822ec0f6608bd05c580bac045e09a3019182e4401ea037d04c380d7c10ee09488191c003c0f9a080904058267c0aaa09a1027b838dc0eae05a303a381d140e8607410129817a406be099502398001c134a023d859c805a604c20c40808dc38dc0eae05a304058202412ca0e5b000781efc131e02ab04d380ab412c602af01ae8267c1142089f04358219c10ca0111008b80d0c134a0d8901fc81714001a0897043980484127608bb04108207412660abb05c88094c1d2e067107098164403320c10802ac000c0e9e000f0070820241016099f000280aac134e055504d0813dc0a9e0557015780ab407c6096301ae827c410d60867002a83884081e040302068125c0932049504b280fe41a8e0969078481efc0722000d03e68046c02560343049d82094103a0d5b06a0834f4132607d7079282da415e60c1702a54046e1016080904cf813dc001e086b04348219401da00ef04c3835041722033104168204c1ab6035f03158254a00ab000303a78003c01c2080b04048267c000a02ab04d3815540aae08a3015282cd4055e02ad01f18258c0552035d071b81d5c0b46086b04338008c00aa011b01fc80e3c12ca07bf072d800340245011b84048202c133e055504d0813dc0a9e0557000781d3c06ba09f1071b81d5c0b46011b041a820dc1056023d0191821cc10f6067106c1826940906096902c8803b40f12026103d6838e40a720a7504c98060c0fae077d00bb82bd402d201ba8191c20d41012080b04d08003c1346027b002981e540f7e09650491825a418e6022f013c8181a04f70809040582684134607dd0128820c4106e000f01ae8060c05060a050639808c4045a096904b0821bc04f604b0811ec003c0e9e035d040582024172200ef0149829d40262032f01a783974047a09a303ee837da047b074b03a681d1c0e8a0e8f059b81d44165e0753058482c2c161e0b27058982c64001e080b040482e4401de0873043d821dc134a048304b481d2404c2037d001881dec047a030f81a48017e062e005e808dc20241016099f02aa826840a9e0557000781d3c06ba09f103a381d141d1e0b3703a881d340e9608a1044f8227402360789013080c8c172200ef0149829d4050602fd01a78397412ae011f01a48364c165e02eb018782ccc0ea60d91059882c2416420b0b058c82c3c16260b268191c202c1012099f027b8153c0aaa0557000781d3c06ba09f103a381d0c1142089f01918225c0ce20253015b8260406be03990239803b40b860a75074380bf412ae0cd3017582eac052609950299818f206470809040582684001e035d04d18047c0fba02830144805dc00a60a750072806ec06a6031183f680d2204a7053f042e8225c04a5011b84048202c133e055504d0813dc0a9e0557000781d3c06ba09f103a381d141d1e0b3703a882284113e09a5023980d7c10ba011b04748098c0b8a08970244829d4069e0e5d01a482cbc0ea60b0905858093406460b908126c0c44061e0e9c808dc202c1012099f042e81ea4001e074f01ae8209407a6011b0076829d4050602fd01978397412ae011f012680c8e0a7e0253833881642049b000f007681d3c06ba074b03a281d040eb6080b040482e44052602eb05c38363c1b2205db054180736049a0326808fc003c06ba080b04048268c0fba0e2a808dc2074103e0825000781d3c06ba074b03a281d040eb6080b0404823fc1b16093305c8803ec056e0293053a819fc0b9602fd01978397412ae091707028046c1151) (ReplayFast.packedGroup 2 0x98f0202825241cce03e905508384a06470809040580ab412c6000f01b081c5c081a08a7008fc399c12c9010984048202c000a02ab04d380abc055a03e304b18003c0002036103e0825a400aa011f04d18042403c201230206821e41d8e09fa80f0c2024101609a3047d8003c02220df5045c4047e1012080b04b48258c001e087b04aa8391c12c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1230500803fc1012080b04d1808bc0fce0e3703ab8168c1c7202ad04b181d1c0e8a074303a0821ac10ca0d270146809e406460d6b07508013c16da0767059c800d40066) (ReplayFast.packedGroup 0 0x6b))))
def a15 : List (Nat × Nat) := [(0,0x6f828c0ee060), (1,0x5c028c062028), (10,0xf105180f406a02c), (11,0x1e20a303f80fc058028), (26,0xa003c01600a304001fc0f2077030817808203e01c00c0052020), (42,0x14005182000fe07903b80e0062028), (47,0x2580ac03e81ec0ba03c01800b404800c), (132,0xa003e01be0a303c81dc070028), (141,0xfc05e02e01600a304c021810803d), (143,0x5c028c10c08403f81e40ee018), (180,0x12e05701fc09e03e01800bc052007), (230,0x17c07e03b410007d03d01d007802d), (240,0x1fc0f0054828c0fe03f), (286,0x2820f006c035c19c0a303f81e40bc030), (294,0xc420a304e81fc0fa07b), (297,0x1fa0f1070836013a060), (317,0x16a0a304e026012a015), (328,0x11907e83d416a08003c81a00b0038), (391,0xbf04b01fc0ac04001fc0fa06e02f017407c03c01800b404800c), (392,0x17e07f02000fe06e02f016c09603e), (405,0x5001e20c005a028c10c08404000e0060020), (415,0x165025c0ae049022810c08403700f806002f0148048014004)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x501b081f040e9a074703a281d0c0e8200fb00768263c01ce0d27011782f74137605df02128102c084200db04b28258c117a002d00588006c090200508073c202c1012000f0002800040046028303e6803bc01f600ed04c7803cc01ce09a303f3803e41cba021f01b0808040f82074b03a281d040eb608370418820ac022a0b83011f808ec024e02150107807ec0b1a063902ef817a40e9e0995015480a9403d20a808093c202c1012098f03a68255c17ba0da304dd8109412c2096505178047e03a60994808ac202c1012098f00008268c0fce000f03e68008c0506021f000280d84040207c103a6809ac18aa022f01198296c13420bdd04b0826ec084a040b00cd8258c041e02c102948396201f7080904058268c0fce000f01b0821a410ca0987019882e0c18aa026f073082684134a086d0703403e6001e0361040582024063a00f5007d8261c073209a303f3803e41bd100ef801180a0c043e017300028003c00020361010081f040e9a086904328202c10120b910077803d401f608b504c380cc40212015d043b8245c1326093303ef807cc042a021104ab8161417ba0da304b0816541dc60c6e8084c21a4001e080b040482e4401ea0865007d8261c066209a3019681f9c19ee0a69007cc39841b31002380028003c00020361010081f041c6e075702d181d3410d6086704328202c10120023008882f7414c2010903e6838e401ae00cf006d8031c12ca098f04b180f8c07f603fd049283704022e065304ca8269c057a01b9008a803fc1cae08bb04c3826ec07ce03e905c88179c06fe00f900f8804741346032d03f38091414d20215043680a341cc209a4808ec202c1012099505c8807c410d2086504c380cc4001e036103e081d2c0e8a074103ad8057410ee091704c9824cc0fbe077f010a82dac066a022306ee80ca41d5a018c808ac202c1012074d05ee82494132a01b904c7838dc0eae05a3071c8003c0f9a0a6101b081f0410d6086504ec8124c09160b9101f380fa403e205e701bf80e5c0c2e0a5b008a8165412c207e3010a8088c0442018f00d18055a022b000f01b081f041016080904d183ad40fce0ada8088c003c10160809006e80384023d01098000838cc1012080b04b48008c000a000f01b0808040f8208a1044e8298405d204310001822cc06e609a304b0823ec006a00ff008e82e4c10f20d7704b2801941ba609c1076b8032401a201d904198209c06a6028d0142826cc13b20ee10107808541a2e034905c88160c0e52031700f9816d413e900ff8007821ac10ce080b040482e9c024a003984b18045c07f9003584048202c12d2043100078219c0126098f045d8230c13de096d04c34008e000a000f000080d840f82074d04058202400460bdd001a800e401d20123053a80b340f42012705c8403a61012080b04b48003c03aa0429008a400e6000a000f000081f0406c20809040581d3400460bdd001a808040f9a01230095800e412c600e902b9810a4092e041d04c780054117e09a303f383b9404de02770140809e403cd00e984048202c12c602c104d38003c0f9a074d05ee8298406c207c1071b81d5c0b460d2b0413820ac01ca09a303f383b9400aa08bf076f809bc0cde0277014080a3404f200e9052d8043c0e2e0d750107808441db6050f00c88374201d3080904058258c0e9a0bdd0433821940c2e03c102858079a00ab000f0695820ac10160809002a40396001e0809040581d3417ba0d2b03bf803fc1c6e075702d1838e410d608690432800540cea098f04dd80fa4154208c305c882124132a0e1304c38057403e2050b01988264c0c2e091703ef8296c0b2a0961009c8368c1479003980028003c000207c101b0820241016074d001182f74006a07cd0091804ac01fe0e3703ab8168c1c720a61010081d1c0e8a0e8f059b81d2c163e0b1d058b82cac10d608670432810441a56082903bf8209c10560039000a819d4131e09bb01f482a841a3208c305c8821241c26085902308057401f200e905928264c161a07df03aa82c1c137a0ddd05b982e341aca03fa801cc0014001e000101b081f041012080b03a68008c17ba003503e6804ac024604110695820ac0072005584c78230c1dc1003980028003c0002036103e0820241016074d001182f74006a07cd00958048c08220d2b04158268c1dca07e703bf838dc0eae05a3071c81d1c0e8a0e8f059b81d2c163e0b1d058b82cac01ca03ad0624822fc1dbe026f033782db41a320859023381184134a0b2503c283bfa006b0a610007821ac10ce080b04048042c0222011701a180d1412c609a501fe8102c0822041504c7825a415d207cd04c3805ac10da08b88011c0014000202010007821ac10ce080b040480ab4055e0963001c801540222011701a28269407fa040b020881054131e096900118333c0069005584048202c055a0963000780d840f82010904b480154082a0123008ac04ac1a56087904138375202130809040580aac134e02ad06e08258c001e036103e081f34006a0a01009181cec002a0411043e826ec0235003984048202c000a02ab04d380abc055a03e304b18003c00020361010081f041c6e075702d18228c113a086b043382194021207cd071c800d4020a0a010091803fc0072087d000a8263c080a0efb073380fec07ce0aa104568124c12ca04ed027a80774142a02f7050d83b1c13fe0a5b07838258412860ab6800ac003c01da00148082c2024101602ab04d380ab412c602af000780d840f82074703a283a3c166e0751071b81d5c0e9a074b04358219c020a011500888045c06860b2f04d280fe4199e0753043980e3c13420b090713825941e120b0b00ee8285402fa021705b4805dc042a07b703f483c02006b0e3703ab8168c1c720809040580aac134e02ad04b180abc001e036103e0821ac10ce09a303f3808bc006a011701a180fe4140a038f01c8809dc1a5a0964801ac003c0f9a0809040580ab412c602af01b081f0410d608670091800d4091e049701fe400d6001e07cd01b081f040069) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x80b0404808d412c20895000781f34199a0db100358389a02e7080b040480054131e0139071b81d5c0b460e39000781f340f820a6104dd8177c084a040b03358036c12ca0963045e80ab4005a002700588077c11b6061e809cc003c08b200f3807b81d2201cf000104048202c134607e7000781f3401de0e3703ab8168c1c7200230141804bc025a) (ReplayFast.packedGroup 1 0x14612ca002900138101c117a05e9050d82654000e0b3903b281da400a2005d002c82bd400d6087300348269200d7))))
def a16 : List (Nat × Nat) := [(10,0x78828c07a035), (17,0xa0037c146077), (26,0xf905180f4072028), (28,0x1ec0b8059029810c08403f810407e036), (40,0x2ca05e028212e09404601fa0f105e02e416e0b5051826012408a0430210100079030816007c03d01c00c005a0290100048014008), (42,0x3e41e00c105c028c07a034), (114,0x1ec0f106b83041700a303c018407a029), (115,0x3c01be0bc05181dc07a029), (116,0x14007c830414608001f00e0050020), (119,0x1f80df05181dc07a030), (121,0xbd056028c08203d), (124,0xb803f414607f03e818407a030), (125,0x17007e83c01780a303f818406002c), (127,0x2800f606002e014608003f80f0060020), (130,0x78828c13c07f03c81dc0c205e01f80e0060008), (132,0xb803f01e00a303f818407a030), (136,0xa303f81e40ee039), (138,0x1fa0f006f82f014608803b81b0068029), (142,0x7e03c41a80bc05181fc0e806603081780b00300160070028008), (143,0x1a808604201840b2019), (147,0x14107e83401780a304602000e206d030816406802d), (156,0x7e82f414603d), (185,0x4a02300fd07c83c414607f03b818407a029)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2af015680f8c00ba0023010f8003c0002036104ab81f041012080b01558269c0626086b04338258c1c6e075702d1838e401b2012d050a80fec092a020103e68041407f20df90439821fc0826040904c7800bc046a0e8704b082e1407aa03d3044a8039c1c4e020e8073c163c06be084f041c400be1c6e075702d1838e4001e07cd009781f040e8e074503a181d0410160809063382b5c127e0d8300ae82ce40efe099303b381f7c15e9001380118059c025e000100028202c10120a610335805dc0336001300178259408b60e6700c78186c0c2e05dd007382652031f052b00c74039e1c6e075702d1838e410160809052d8165415ae096100ae81f8c147e09928017c004c033600050335805dc14c20e3703ab8168c1c72000f03e68008c025e012d000081f0410d6086704058202401ce045b07338088c0c36061702ee8043c132a096301fd8002c03a6094b00174088e000201df00c74039e14c2000f03e08202c10120ed905cc826540bba04ff030d80ab405ce0f2b04b1802a6072200288009c066c000a066b00bb829841c6e075702d1838e4001e07cd0011804bc025a000103e08202c10120013011180ab405ce02e304b18105c082a096500148009c01ce0c668009c066c1c6e075702d1838e40046012d00008003c1016080902ee826541736080b040481774132a060902f0801740c62060b00cd80f74000a066b00bb801441c6e075702d1838e4001e07cd0011804d4025e012d000081f0408b6041704b18288c0582051f04d3809740026001104a88021c0062098706c18115c1052082d04138243c0baa05310045c13d4074d001184048202c12c60e3703ab8168c1c72000f03e6804dc025e074703a281d0c0e820011059c8010413910013871b81d5c0b460e39040482e34015200b1004583d5c00260d8304148209c074d025d80058074c047f008b011dc02a4005d0223800781f341016080901118116c07560417030f8043c12c50223871b81d5c0b460e39000781f340f82074703a281d0c0e82080b0404825941732099500fe8269c09fe061f01e18296c0b2a08db049f82584167207690464407f61016080904b28071405b9019b8002819ac02ee0a61002e838dc0eae05a3071c8008c043e012f00968003c0002036101008202c1012098f02ef81144088a045303a48088c084a040b04b180ab4058209a701af807f40a1a019a80fec202c10120965071b81d5c0b460e39000781f040052020f00fe81f8c0c3e050704b04088e1016080904c78177c0cd6002300968003c000207c1000282864044602e70681825940453006b00134088e000a0a6100118087c001e000101b0808040f82080b0404818740c36059502c2825840fc60da30107405de14c2000f04358219c1016080900888035c019e00db006382594131e0a1904b18176407f5005d8007805dc00ba00cf006d826ea00bb017703358001414c2039900288008c026a012f00078000406c2080b04048017412ae022300cd814ac03be09648111c38dc0eae05a3071c81d1c0e8a074303a08202c101205df02f081774131e099500188074c0372008704b28269c0022045b06e082ce403f7004107ab4066e1c6e075702d1838e410160809030d8187c07860a5b02ca82b5c1b460960802ec05dc0cd600050530838dc0eae05a3071c8008c025a000f000081f041016080900cd825940052094b00b1807ec00ba0f2b030d4017602ee000f000081f040046012d071b81d5c0b460e3900cd8058c03f6080b040482594004e002903358001414c2039903e6804bc03fa061f015680b8c00ba0963071f8039c131d01fd871b81d5c0b460e39000781f340e8e074503a181d041016080901e18296c11b6004d03b48120203f7066b00118087c000a000f000080d84040207c10405820240b0a020f04f081f8c0fbe0a0b04b08264c0a2e05a904ca807c40c71016384058202412ca000f02ef8177402c6098e80cdc05dc0cd60005053080e6400a20e3703ab8168c1c72000f03e68008c026a012f04058202408b6018f00cd8105c084a096304c780ab4021e003100d1c06341ead019b8530838dc0eae05a3071c8399c0c2e0e2d04dd4063e0046021f00028003c00020361010081f041016080902c28149c1c96020e80c6c202c1012098f020b80eac12c6017d830f8029c0bc2008c80bbc0e6400a20e3703ab8168c1c72000f03e68008c043e01830098804bc025a0005000080d84040207c103a381d140e86074104358219c1016080903a780ab4055602af006c8255c12c609a7050a80fe41e56048d002e8263c01de0413056b83d5c045e0a5b011a82584170a0509044a83904096209a1025681f6c1e0a0bf902c682694143a01fd0439836c411a20c1705c1805ce0aea0b388077c202c1012098f000781d3c01b20e3703ab8168c1c7207cd0097804b40f8209650675800a4004e043504ca83cec076e03b903b281da41c7e023504b0813f412de0a6b04c98387c1341005d800282024101602ab04d3838dc0eae05a3071c8003c000207c1001180d8412ae02ad04b1804b401b20a15079580e64025e086502038102412ca002900138017400d60c1107ab8039e0ed20f3a8035c0e1404f5005d871b81d5c0b460e39001180014001e000101b08255c01b2080b040480ab412c602ab04d381f04025a0a1507958102412ca00270014821ac10ce02af01fc81234040207cd01f180414054a02a9017e8060c0e8e074503a181d040bd20a1b04ca808d4045200070601825841672089503b281da40ed6005d0439833341b6203d502de8389c00d3017504d0401760046021f0007800040f82000501b080c4c1cba0133010081d2c0e8a074103ad8202c101209a50241833540f5a0261012e8268415020555002cc07a413c10051871b81d5c0b460e39000781f34004602fd0099804bc025a0005000080d84040207c103a381d140e86074104058202401de01390073800540732098f00b981d3c055a02ab01578036412ae096301f18269c142a010507958102400a1) (ReplayFast.packedGroup 2 0x1303a780abc055a03e3002e8008c043e000f000080d8412ae07c104048202c055609a70189821ac10ce0963071b81d5c0b460e39006c804b4142a03fb024a808040f9a010501fc837e410e6087f00738066c06be084f0229803bc1b15019b84398003c06c207c1040582024041e0f0503f381f7c1342099300c7c16a4157100e780028004c0e9e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa15008280c4c07f603f9024a821fc1bf20873007381634041e0f0503d181f8c0fce07df07138268412c2099301ea8159402ba0ccd06658211c15ae045304c74039e000a) (ReplayFast.packedGroup 0 0x73c0abc01b2095704b180f8c134e))))
def a17 : List (Nat × Nat) := [(8,0x50416c0a8051815407c03801a80a402c015), (9,0x3f41f20f106f828c0ee029), (23,0x2820fd07882a014606803080e006a029), (40,0xdf05181dc07a029), (44,0xb0038010006102f016c0b0055), (46,0x3f41e20df05e028c0ee029), (52,0x14e067021810806e02f014008c00e), (53,0xb5051826012a015), (69,0xdf06c035c18e0a004c8250110018), (84,0x2300d705b826012e05801c0080032008), (115,0xb0050425011807e83c41be0bd0590298146092045021810808003f81e40ee06102f015808203601800a4040008), (119,0x2820fd07c035c1800b905b82d0146098030816005a029), (177,0x11807e83e41ea0a304c0160040008), (185,0x2ca04b01e20ac051824811408604201b00780300148048014006), (187,0x8003f41f20a303f81dc072029), (190,0x9a04001fa0f907b03a01b00b403c01dc07803801b80d404e024), (198,0x9a04001fa0f907b03a01720b405182640f007701e00e004e024), (199,0x8003f41e20cf06682c015e070), (209,0x13409404001fa0f907b03a01720b4054028c13207803b80f007003501680a4048008), (253,0x12805400e006e03501680a4010007), (254,0x8c028c13006102b80e006a008), (276,0x2300b5051826012a05801c0080032008), (285,0x23007702c00e006e0330100064028008), (287,0x26811805a01dc0e805801e00e006e0350100064028008), (302,0x26811805a01dc0e806102a80f007003701a8080032008)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58d02c28187a020b02d705258202c101209610002829840046021f00078000406c20201028b8187c0b1a010503ed81f7c1342099306cf823cc094608270407812a40982096504d3812fc038a0aa904f040416000202d70002829841496080b0404825840a2e061f02c68008c043e000f01b0808040f82020f010880624155201f304c98367c19a208f304078139c12ca04f1007dc0714134d008f84058202412c2001305c88014400460e5d019780a0c0002000503f38023c018600b1016b8202c10120b91052582584000207e700478145c000a0a6100118087c001e0361010081f040c32061f0323816340932067b010780844112a05d100c482aa403e6099306cf8334401cf0827025d4030e10160809045b8369a016307e70405820241722000f03e680d840e96074503a081d6c063e032700fa80cf404ea07f3011382a0a014f080b04048090c17da09868047c001414c2080b040482e440046021f00078000406c2020103e08228c113a099500f8808540422095702948074c0b1a0965030b8187c084a0dac8009c01441c6e075702d1838e4001e07cd001180a0c043e013100968001400020361010081f040e9a080b04048004c134607e700738255c17ba0a6100618041401f6023304b0814a4022a00cf00938088c04c209a700538265403a6019104b280844011e058d030b4029e1012080b04d082e0c12c2074d05ee8268c030608a1044f8177414ce018d030f82ef4130e08ff0053820dc1062086d0258826941e260bf88053c202410160987071b81d5c0b460e39000781f3410d20865066d809bc11d1008f80618003c0f9a00130073804141012080b04d1803ec0466011501ee81254000a00010011804b41c6e075702d1838e406c2095703a682f7412c20529006780984134e0131014180144024e01350097810b4082e0dc10085809940e92003107ab80634016200a704ca80044011d026580028003c1012080b03a68008c0002036100738255c17ba012d071b81d5c0b460e3900828004c134600fb0119825840a5207cd006180454019e026104d38370402160131014180144024e022304d08099417060a6103f38087c0266020103e082284113e0457022380f2c06be021100c881354132a0bbd00c6824bc1272026f83bf8329204c30809040581d3417ba02c101378392204470809040581d340046000500078000406c2095705ee825840a520a6103f3804b40446099502ee806340c320987022b8111c04c209a70160809be1bce01fc8130c1d1c0e86024782b2815b4108d022380118087c000a000f000080d84040207c10405820240372019104d3815540421012784058202412c209a303f38003c0f9a0361062a809bc1cc209a104d28221c1c0e086d041881d2417c20a6b025781df4134e099300dc83342022b0809040581d340046000500078000406c2095705ee825840a520a6104d180a0c131e045101f881d240c32040b01ec8109412c6096501608074c134e099504a3806340ada0c5504d0403ee0186000104048202c002609a303f3838dc0eae05a3071c8003c0f9a00230141804bc000a036103a381d0c15160d27057e8281411fa0b83041b820ac11f600fa8082c030c0002080904058004c134607e7071b81d5c0b460e39000781f340046028300978001406c2074703a18296c15160d27057e8281411fa0b83041b820ac076a00fb812a8242c1342060706c48264c131e0859043f82934181900c384048202c0e9a002300028003c0002036100738255c17ba001304d181f9c0f9a02830097803ec022a00c3052d82a2c1a4e0105041b820ac024d011584048202c134607e7000780d840466010506d14030e1012080b03a68008c000a000f000080d8401ce095705ee8030c0bbe028303e68004c01f60a6104d181f9c025a096100d1814a40c32040b02128258c12ca010b00e980684132a018d062a809bc1cc20115070d826820187000500008008c0506000f03e68004c01f60809040581d3406c200e704ab82f74134607e700288087c0262012f010081f04131e003100828296c046600c3010880644132a018d062a809bc1cc209a104d28381c10da0831061483692031b080b040482584048e09930446828dc104e0a2e8061c38dc0eae05a3071c800140002002301418003c0f9a0013007d8202c1012098f0067804bc01ce036104d181f9c020a0a5b01198068c1eae074d04ab82f7412c2052900188298400a2013502c68185c0c3e018d00618259203470809040581d340046000500078000406c2095705ee825840a5209a303f380a0c043e020103e08204411f6026f01238264c111a0d9f00cf8265403a601b900c882594134e02110216813d40b1e08d48082c003c019e080904058268c1c6e075702d1838e404c100e78000820241016001304d181f9c00a20e3703ab8168c1c72000f03e68008c05fa0283010f804d4025e012d000280d84040207c10107816340b0a05830073803ec0446010504c78033c034602618502823ec15ad01a3840582024131e003100078033c1c6e075702d1838e40e9a0a5b011782f7414c20163030b810b40345022384048202c1346000f03e681d3404460a5b011782f7414c2061e8111c2a2c17d6019b85c1818e2020b000f02ef81d3c01b2022f050d4039e0002000501008003c06c207c100118087c1012080b00098268c0fce020f02c4838dc0eae05a3071c81f340506012f03a381d0c01ce0a8b069382bf4140a08fd05c1820ac11f602550485826840c0e0d8904c982a740abe098f043f8303201cf0001000280804001e036103e08008c043e080904058004c134607e70107816240b0a058d0028838dc0eae05a3071c804d4025a074d052d808bc04660bdd04b08298402ee061f030b8177c0bc205dd00b18263c132a041705c280e0412c604af016080974145609a7002ec13d412e90013871b81d5c0b460e39000781f340046021f0097804b4000a000101b0808040f82074703a1821ac10ce080b0404801740026074f015680aac01cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8950082801440046032f010f80014001e000101b0808040f820211067780c7c13c207df04d08245c0a52099300c48265419a20d9f04798209c031b04c1025e406261016080904b08074c03720db28082c202c101209610002829840046021f00078000406c20201052580b5c020a099500f880a84131e011504f0814a403a60619021282592022b) (ReplayFast.packedGroup 1 0x22784c98367c11e604a30413812ec097e091702d681304064e057504d08270c067a0b3903ed83c4c1761022384058202400260b9104b08023c1346))))
def a18 : List (Nat × Nat) := [(9,0xfd06f828c0ee029), (46,0xe106f835c1920c704c8250110018), (71,0x7c83a01be0a303b81c4090029), (83,0x3841aa0c905181f40e206d), (88,0x17c0b803f014607f03b81d00e206c03080f005201e), (97,0x7c83a01aa0a303e81c40da048), (115,0x3b01b80d0066831011204c), (125,0x1ac08604201840b2019), (130,0xf9074037c1a00a303e81dc0ea048), (138,0x7c83d81e80e8070837c0f0061), (147,0x2e012c07803a01b00a303f81b00c205902400f006a029), (196,0x74036019e0a303081640aa048), (198,0xec06f834019e0cd063831011804c), (205,0x4001fa0f406e02f00f806d), (209,0x1e00e806f82a414607702c812006002d), (273,0xf907403801be0a303b8170090029), (275,0x2ca05f029c12c07e03e41e20e806f83701aa0d0064828c12408a043021010007f03e81dc0e806102f013009003c01800a402400a), (291,0x37c1ae0cf05d027012408a)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a7059a8083c042a0b2f02aa8153c0b1a058502c48163c0ea609a1058482c2c161e0b27058982c64013a0e5b0047828541e560407020980ec4131e0029001383cec0f06076b00bd805d40fd207fb01288098c16420b3304d183a1c1662029701754027610160809049182592011f0809040582684055609a701568258c02220e3703ab8168c1cb60a1507958101c0826098f00148009c1e76078303b5805d417f2025101318269413460873052e401c60002001307198202410160969001180a0c025a0005000780d840f820e3703ab8168c0066004f072d801c411660955001f810c4082a042104b08258c131e01d900478232200e30e3703ab8168c0026000500078000406c20023014182024101609690719800cc009e0e5b05308087c025a020103e08268c11f60a050171801c4041e058d02c2804540c2e03ef021881054085a098f07908258a011f0027000d83cea00e3001300028003c00020361001180a0c1012080b04b4838cc00660d7306738013c03b2096100d180f5a009f08090405825a412ca0c5f0216823da006f086904328202c10120987040b821d40b6203c88019c003c1016080902cf8165c134608fb05024004e00460283009780014001e000101b081d341016080903e68004c17220037052d800cc12ae0bdd0046801341346026b013682bf417d60241012a837c2009b080b0404816540b2e096106d1807640382010f04b2801161b8209a68019c00dc14b6080b04048004c17220e3703ab8168c1c72000f03e68008c0506021f00028000406c2020103e08013c134207db0782808540b0a01f304c98014402ba003303a7801c401b20dfd04b0400ce14b60e3703ab8168c1c72000f03e68059c025e074703a281d0c0e82080b0404816540b2e0961022782a94134e0b39001982eec009a0045006b8390a00a3080b0404823f41345004f801b8004c00a20023072e80d3c065e021f009680014001e000101b0808040f82080b04048013c14c2008d0107833d40b1a058502c7815540abe055104d380aac0582021503a381d141d1e0b3703a882cbc0ea60b090585820241016096305c8838dc0eae05a3071c8003c06c2074d03a5807c403da01f300fa807dc132a0993044282c8c16360b15065482ca4131e0b110067807f4161a003d020b81d54022e061b05838292c137a083d01bd8093415360c4301938122c1bf2045f01228170410da0e8904d1402361016080903f181f9c013209608027c00dc14b6080b04048004c17220e3703ab8168c1c72000f03e68008c05fa021f0097804b4000a000101b0808040f82074f063b80ab4055600d904c78258c134e0a1502aa83cac13c203b90204807d4009e096500148009c0ed20e02801bc202c1012001305c88008c043e000500078000406c2020103e0800dc0e9e02ab04ab8269c00e20961004681554110e09e104fe807c413260f2d04ca4023610160809001b801c412c2074703a283a3c166e0751001183974000a074f015780ab407c60b2f03a982c241616000f04358219c12c602ab04d3838dc0eae05a3071c800040f82036104ab80364025a0a1501fc8045c043e0313000982e4400a207cd01a780cbc040209a103ed83c1413ca058d02c28162403e601f5011e8264c06fa015d06fe80d7c044602d5012680c9a00e3074b03a681d1c0e8a0e8f059b81d4400460e5d000281d3c055e02ad01f182cbc0ea60b09058582c3c164e0b13058c8003c10d6086704048202c12c602ab04d3838dc0eae05a3071c800040f82036104ab80364025a0a1501fc8045c043e0313045180a94166a02a9000982e44069e02fd010082284113e089d03f1808d4041e02150175815540a9e01ed014780c5413420b2101a4800ee1662025b0599400de10160809000982e441c6e075702d1838e4001e07cd001183974069e0283010f804bc000a000101b0808040f82074b03a381d140e86074103ad82984011e07e3004e80844041e01f100f6807cc03ea095706d18076c03b201c104ca8264c019e096504d383704057e010b001b826840466015d022d800c415ae0f57056f808ac0082003b01c182a0c167209a501a481ddc10e60263048982bd2006f08a3000280ae4166a000f008580afc1016080904b28033c00260b910028838dc0eae05a3071c81f3400460e5d01a7804d4025e000101b0808040e8e0745074782cdc0ea2074d03a582284113e089d02b2815b40ad60b23059782c6c0ea60b15058482ca416160b11058782c34164e0755058982c1c163209bd0590820f410b60e9d0126801c406920b7503fe82ccc1662029f001b808ac011a004d0058c317c1239009d80478001414c2080b04048004c17220e3703ab8168c1c720023009680004001e058d02c281624013a020b00f98264c048600b102aa8269c055602c1061d8045412c600db01f78105c04c302dd04c7402c6000207e304058202400260b91000781f3400460283000280d84134200b101194090e149602d7030f408ce1bda0de88058c2024101609a1000081f8c00260b9100288003c0f9a0023072e80cbc0506018300988001406c20201071b81d5c0b46074703a281d0c0e82015d0111802c4064e033d01a08089c0b5a0575057682ce2044f08a1044f81754189e087302e14088e1142089f048b8090c0baa0c4f0439819441b6205c2804ec00040b12058502c68023c0fc6000505308202c1012001305c880144001e07cd001180cbc043e0133009780d84040207c1010a8255c1b4601d900e0804540c2e096504d38292c1b82042b021681554063e032500858147c013a09a1048b80cf404660d1b0082c21cc0ba9008f84058202400260b9100288008c065e000500078000406c208a1044f82584011e09a3044a80414044e031f01928088c122e033d01a0816340b0a05d50627820c410e604b102618170a044f080b04048004c1722096100478268c112a010500288003c0f9a002301978060c02620005000080d8404020e3703ab8168c0e8e074503a181d0403e201f300fb8089c1329) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8fb0118825ca000b0e3703ab8168c0e8e074503a181d041016080904aa82e1c12c202ed017f831b4154a0b388000c38dc0eae05a3000781d1c0e8a0e8f059b81d440e9a074b045182284113e089d040582024000a000103e08080406c2002300968060c043e02fd072e8004c12d20e33003881d3c055a02ab015480a94055e011104ab8258c07c6) (ReplayFast.packedGroup 0 0xb055704d08004c0b2e00048009c003c1016080904d1807840f9e))))
def a19 : List (Nat × Nat) := [(0,0x37c146077), (2,0x3a41c20df06b83381520a3043021010007f03c81d80bc05802800e0050015), (9,0x3f81e00e9054828c10007f03c81d80bc050), (25,0xb803e41d20a905182000fe050), (27,0xcd054828c0da02c), (29,0xe846ed07503981c807f03781980c804f), (34,0x3e414609904302100ac036), (38,0x9403e41e20e905181840b2030), (39,0xf9074028c050018), (40,0xb803c014608003f81a009e030), (70,0xf9074828c0c2051), (78,0x3601ae0b7054828c140018), (88,0x3601aa0b50548280132018), (130,0x4001e20ec074034015e070), (273,0x4001e20e806f834019c0a303f81f40da02d), (275,0x2000fe07883b01d00d0067028c0e006e), (289,0x10007c83d81d00d805181f40ee075), (304,0x2300b4051826010c08402c015c070008)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc93076f81324010d009584048202c134601f5000781f3c0002015500048004c000a07c103a682814012a0bdd01e18166c12c20da300ec8070401d201cf00ed82594134e099506e0815ac09f200c504d0808941d46018b03228019c0c3606250064c177417210095800781f3c0f82080b04048070c12ae01dd04d3825940ad609a1012b8269410de0e4502f94001600120155000781f040002080b040480014019209a301b780254041e058d02c28160c0b1e00130189833d40aa6056104d08034c035a01f582cf808c40e9d01ad800782024101609a303e78317c12ca074703a18281404d60ea3012b809640c9609a504808069410de047704c98258c0c4a084704818272c1722024901d38061e1096063a8069c20241016009500048003c019209a301b781f04000201550009833d41342031304d38001412ca020f00bd8163c0b0a0215062f80a0c0616028b009d810bc07460b8d0566806b412c2059b02d081d3c05ea00d300c3807b6131e00b104ca4004e1012080b04d182e3c002608fb00f0825c20347080b040482584001e07c1000080c4c19ea09a7065e82682012b000f04048202c019209a301b781f3c0012000504b2805540f820001071b81d5c0b46074d010f808640442028d00098025417ba059f01e18166c05860a05013580504132a092500d180314012601e984d9806be00e2012480d1c38dc0eae05a301618003c1012080b04d180dbc0f9e07c100c582e4c13660879052b835b40e320b9104778397a0317018b00074025600020155000480324001e080904058268c06de028d0009808840612021f03e78001412ca07c1071b81d5c0b460023004a80f0c0b3602c300a082654124a00d300708062e024600a1003840386001e071d05c940256001e0a0504048202c1346000103a381d0c10d60867017a80bb401c200950065837fc131e096304b5821bc1716038d06cd826941a2a0a0905c88095c06f2044504d0815a4108d0013840582024171e0033000981d3a02ab080b04048080403fe0b8e809dc003c1012080b04d181f3c06de07c10091804840fa20c5f04b2800040e8e0745074782cdc1c6e075703a681d2c0e86086b0432808240b0a058f010a81ee40276098f00588107c117603e901f380de4132a03a300f8807a410aa0b91061a8177c0bda0b0d03a7834040eaa02f5058380c2c1c9a09bc809dc003c1012080b04d180dbc0f8207cf00908048c10d208650050803c415d2096304c38104c10ea03cd045882304117e081d038a809ac11a6030b068880bb40e9d00c98405820240012000504b28003c0f820001071b81d5c0b46074703a281d0c0e820597043d81664170e074f04b080db41bfe02ed017e80bfc061200c905c780804041e058502c7803a402aa017b05778276c134205b9055282654167200b1009d8263c13260ae900ae405ee001e071705c9403a61c6e075702d181d1c0e8a074303a08202c10120e528064c202c10120961071b81d5c0b46074703a281d0c0e820313067a8269c13420c6b07288113a0013080b040481f8c0fce096102cc8268a000b0e3703ab8168c1cb6000f03e08000410160809000282e3c0012074f01b680374004602ed017e80bfc0612030b0189833d4134e09a102278166413460a0503e7817cc0057025704d2400261012080b000282e3c1c6e075702d18003c0b3e059701e18166c1346036f0004800ac00e200c9008383b6c021a09a506c4816fc1409002b84048202c000a0b8f02cf8165c0786059b00048003c1346036f03e78258403fe07c1071b81d5c0b46017b00158048c01d209b3038b8056a0057080b04048166c12c2059f071b81d5c0b460e5b00968059c0055017b80ff8003c0f82086b04338202c101200d70064800d412c6096b04d98049411ba04da8004c003c1012080b04d180dbc0f9e07c100048045c02f6012300928035c0069017b800782024101609a301b7807fc1c6e075702d18396c0f820167010f80a0c041e0313050281bec0e06070102368269a022f000f0088c1be417250009800782024101609a301b781f3c1c6e075702d18396c0f820009010f80884051a0141050282654124a00d100388041c0142087906b6401c61016080904b1811f41a11000984058202412c201ff071b81d5c0b460e5b000781f040002020f0189833d40dfa09a704d083424003e0cbc8002c003c0f8200010405820240402036100048001400e2003302cb80d4c051a09a30107823ec0e0a008f80f080d1a00e3000f01b081f041016080903a780374004602ed017e80c24041e06fb038281bfc00260a1f020f8104c131e0963000a82aaa0047080b0404801c20013000f04058202404ee02f7001981d3c01ba008e8002c38dc0eae05a3072d8003c0f82074703a281d0c0e82080b04048008c12c6010b006482a5c0052002704d38006c16720f3b000380024132a000501e183cc2000b000f01b0800041016080903a78023c1016080904ca8003c06c2020103e08000405fa035501848083c042a031302c281564000a034b04a38280406320b908011c003c06c20201071b81d5c0b460e5b03e08000410d60867001181f3414b603b9006b800a41296011103a780bb405fa0309010781c5c0e1e0ca3008b80ffa0223000f006b8296c1c6e075702d18396c1016080900198166c050a09610015c036c19850023800780d8404020e3703ab8168c1cb607c1000081d3410160809001182f740066059f02cb80f0c0b36028d01428268c00060961010a823ec19860155006d803440222002b04a5806bc022b01e104b9404461016080900c583cca01b7080b0404825841c6e075702d18396c0e8e074503a181d040052002703b583b420047000f01b0808041c6e075702d18396c0f82000104058202401ba0027001180014041e03090146800cc011f02ed0038c2e1c046209a28011c38dc0eae05a3072d8003c0f8200dd00148252c004e086b04338202c101209a7054b80b74131e04070035827a407f605ff068a400160002080b0404815540009) (ReplayFast.packedGroup 3 0x27001303e7807d4012a0283018580a34018a074f02d38070c03ba01d104d382594132a0557027c80844036601ad06ff8032c106a01cf85038258a035b074f000781f041016080901798034c172205eb0651806b4043901b38405820240e9e01dd04b28070c134e042700d9406b6001e080b0404804840142013904c78107c141100d3800780a4c052a031b04ee80482018b0095013f80a0c001e080904058268c0f9e000100aa800240026000503e0838dc0eae05a303a381d140e86074101e18166c12c20da300ec8070401d201d700e78076c12ca0c5f04d3826541b82056b027c80314134200a1016882e4c10be087904ad8186c07420a8902ee817940dea))
def a20 : List (Nat × Nat) := [(2,0x1d20df054828c0c2058), (4,0xe9054828c0c2051), (9,0x1e00e907303901be0a9051821810808003b01c40c205e02c8140082020), (17,0x74828c0f2069), (21,0x15c08604201c40de04f), (56,0x1fe0f905c028c07e036), (71,0x2fc0fe07802a414608003f81d80dc05e), (100,0x1f20f506a821810807c), (105,0xa0035414609904001f40f207502e80e0060020), (109,0xa404601900a304c01a00b005002380e0040019), (112,0x1f20c1054828c132079), (116,0x28c092009), (136,0x1820a90518264082019), (138,0xfe07802a414608003f81d80e206e03401780a0030), (139,0xc1054828c132019), (157,0x1600a003c01c20df06002a414606102c0140070018), (170,0x6f828c0c205f), (189,0x1c20c1054828c132061), (195,0x8003f41f40ec06e027412a07c), (197,0x5001fe0f906002e014608001c00d4060020), (209,0xb003fc1be0c805182000d006102c014002c008), (215,0xa003fc1f20c005c028c10004101e00d8060020), (231,0xd706482a4140099043021006c018), (244,0x5001fe0f905c028c10004101e00d8060020), (246,0xd805482801320860420150068018), (250,0xe9054828c0e2069)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7705c881404171d0087871b81d5c0b46080b0404825941cb6008700144033e1c6e075702d18202c10120965072d8003c0f8201d904648021e004e001b0779400c6018e015500028002c01a2000704048202c134607e7000781f3c0f8208670432800c40eea081f041882044101a0c5f046080ef412c201d9006f81c5c008a0123038a8344411a5004584058202412c2012d00b38036a006300c700aa80014001600d1000382024101609a303f38003c0f9e07c10000838dc0eae05a304338219411ee03c1071c820dc10de0879043a82694003a07490096804c4069e00cf0076800c41852099300228021c0b1a0585037d8185c03fa09a702fc8155c02b609628043c003c0f82080b04048037c041e096100e98077c1d01004584058202410ce0005043280f0410ea000f00688268c0f9e07490067803b40f82000b0063821e4003a0131047b800c418520993009a804bc10de09a5041a838dc0eae05a3071c80554000e07e704b28021c041e021100c8826541b3e0d6300e083a6c0089008782c6816140e1a061501d081c8c0dee00868067c003c0f820005000582024101600d104d181f3c018e0867043280f0410f2001d01a7804b410de09a5071b81d5c0b4608f7071c80554000e07e700008033c00ce09a1006b82594023e0cf500adc303c171d011f840582024124a099506d1814ac031100d7847b8003c0f82080b04048035c0df60925008f8083a01af0e3703ab8168c11ee0e39000781f0410160809006b82be403b201df04d3829ac12c100cf800781f04000a000b04048202c01a209a303e78031c10ce086501e0821e4003a012d041b838dc0eae05a3047b838e4019e0965006b80764038a01df04b08269c033e04f506894035e1016080904b2838dc0eae05a303a381d140e86074100148009c00360f388067c202c1012098f00aa80014001600d100038268c0fce000f03e08056a018f015500028002c01a2000704048202c134607e7000781f04086201ad047b8035c019e00c704b28263c02b7092506e082654134e01b90107808540b1a058500f88012e195a0b908003c2024101609a303f38003c0f9e07c1043382194043e021701468056c000e043100d6823dc078200cf00638012c10ea098f050281d2411f608c300d782e3a035b000f04338219410620c5f006b80ef2000f000f03e08202c101201210089800741022080d0003825820227080b0404810540842096300508263a003b000f00918219c10ca080b040480f0410de09a5008983442000f0e3703ab8168c1016080904b28396c001e07c103a381d140e86074104358219403b208c900138006c16720f3b00038263c132a0421045d82a820037094b040582024003a001b04d38258c082a0d1280abc38dc0eae05a304058202412ca0e5b01108085c01b700db00ab4056e1012080b04d181f9c001e07cf071b81d5c0b4608670432835cc08520d75043c81c5c1182096104838056c1a4e0dc68068c002c001e07c1071b81d5c0b46080b04048116c12ca0e5b004a803440f9e01ad010f8085c0366096100ec8009c03b6071b04ea4076e10160809022d82594012a000f04358219402d6012104c7822ec0842006b01f4406ce10160809022d82594012a0d750507805ac0842098e80d6c03440fce000f03e78202c1012045b04b28025410f6000b0002805540f820001071b81d5c0b4608690433806b412c2089506ba82044141e0955020a810840e42096304c78083c144600a100e28077c0266034f04d3829ac13420545013381c2c0f160913066e829bc171d01ad800781f3c10160809022d82594012a0e3703ab8168c1cb607c100ec8037c0e42073d0459810540842096304c780284025a0e5d078f4034610160809022d82594012a087b00058001402aa000f03e08000410ce0865006880ef4141e03c103e6825841066081f03f1806b41b6201b304d3816ac171e093b01a380d3c06a20123038b8037a0367015500028002c1016080900688283c12c20867043d8219407820833040f806b41b62045b04b280764001e03bd03e6802540f82000104508227c036600df0189815540e2e0b8f02e1824ec14de01c381a78048a0367080b04048283c12c207e3000781f3408b60965004a838dc0eae05a3072d81f04043e021707178252c1a260a2300ad81c5c024501ad84058202408b60965004a821ec001e07c1053b82974123e08e905c7819d401be0163810f82bba01a3080b04048116c12ca0095071b81d5c0b460e5b043d8002c000a0155000781f040002041502148108412c6098f05118005414ea012d00998087c069e0b99057c82654134e001305c780d1c1ce60db1048f82504172200df04b08204401a100df83f180764041d00d1827f8003c0f82080b04048258414d60d9f04d08264c018b01f306774004e001e0a2303e08202c1012065d01898076412c20d1d04aa81f341a15000b8002838dc0eae05a3000781d341016080901b680d8406e2036901b782f74171e0b9104d18116c12ca0e5b00098269c012a000b04ca81774018a041502148108412c6098f051180d94019707cd011c403161012080b04d1821ec0e9a0bdd0433821940c3a03c10326820cc14ed009580078035c01be08b28005c0014001e036d04048202c06c20b8f01b482e440e9a0bdd01b78268c08b60965000480dc410f60f0704c9838dc0eae05a3072d80554012a058505608157419320cad04d2826840e92098f03e381e240efa000b06604025603de07df071b81d5c0b46080b0404825941cb6000f03e08084c138a021704c78009c02c6042100358345200270005000780db41012080b01b082e3c06d20b9103a682f7406de09a3022d8259400120371043d83c1c132607df071b81d5c0b460e5b00aa8155c152a04f904ca82a4c131e00d104e2400261012080b03a682f7403a601c506a940016001e080b040480014002609a301b7800220027080b04048165c0b32074f00eb8258200130005000480554001e07c100008227c113a080b04048004c1345) (ReplayFast.packedGroup 3 0x3b042d0070803640e4a0305000e401de001e07c104338219403ba08a7006e81cfc0e06072500168010611ee0031841880ef2005b080b0404810840226098f009683974010d002584048202c01a209a303f38003c0f9e000b000281f0400020e3703ab8168c0e8e074503a181d041142089f04348219c018e0031020a810a4085a042104b18044c12ca098f0096839741cb60b9900fe82654134e04ff00678258410220a3705358264c1342006706ea8021c004a002d000d82ce40ef20af5065281e2c122609a5066e836bc0b890025871b81d5c0b460e5b072e804dc1012080b04b18003c1de60025002081e0c016e00b9070f8042c021a))
def a21 : List (Nat × Nat) := [(2,0xe906f82a4146061), (3,0x16107c83c01d00a905182000c205e), (4,0x7f83f41d00a303c01840b2019), (5,0xdf054828c102061), (9,0x2c012e07f83e41e20df06b82c0146080038018406e019), (13,0x1f20a9051806402e007), (14,0xb003e41d00a9051826411008003c81840bc05002080c0052020), (18,0x1f20df054828c0f0061), (22,0x3e41800b9054828c13008002c00e0060020), (24,0x3a01700a90530290112028), (32,0x3a01700a90530290146028), (34,0x5041900a304c01a00b005001c0080032008), (37,0x2000f9074036016a0a904302100f8078), (59,0xb003e41d00a905182000f206102f0140060019), (67,0x2300f9054828c13005801c00d404001e), (74,0xf9078828c072019), (98,0x16007002000fe07d030813c09a020), (101,0xfd07c828c082031), (104,0x1f20f106f82a4146061), (109,0x14808c032014609803401600a004901c0080032008), (111,0xb0038010006102f0124040019), (137,0x2800f906002e41520a304000e0060020), (143,0x7c83a019e0a304c81840b2034), (171,0x2c20c805182600d00580280124070020), (177,0xb0830010007f02080e005e020), (214,0x1d00b8054828c112039), (225,0xbf830010004101f00e0060020)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74703a281d0c0e82081f041181e2c02ea014300a4825841672019f025981d3c1bfe02ed00de8265419a20911029b8129c1326008183bc805ba00cf00270185809dc05060809040580014133e002502ae826840aae09a702bd815840aa6000b00078268c0f9e074703a1809641d46025704d28069410de047f023b8258c1b5e0847041082094103e04cd04e58019c0afa0c5d018682134172203a7007a81efc02490067840582024133e000f02c88315c1d2a099703a74009e1012080b04d180014133e002502ae826840fba057b02b08154c001e07cf03a681d1c0e8608a3044e8281404d6025907518095c120a064b04d28240410de047704c9818941b5e0847001b8223c17220821029f809240b2209f5032082a6409ae098f04ca833ec0546051d02f8400960016000f04048202c134607cf00028267c003e0001043582194171e0025047d80784068e079d03ee81f84069e035301aa82684132601230092809cc0aaa003700498269c01ee098f02118230c07ce0aa103a782e2c179209948005c003c1012080b04d181f3c000a099f000f8000400160029001382e3c004a08fb00f080d1c0f4607e103f280d4c132609610139800dc0a420c3e8013c2024101609a300148002c000a099f000f8155c0aba056104d08009c000d0029843c81d3410160809076383d741181002784048202c134609a103ee80894138609a704cf819a410c6074d014380a24005201c707ae8009a0053080b04048267c10c6087904d1825841aea08110449814840e9e059102598382c037a0cd1061c83b72004f0809040582684134e087903a68071c0392014f00e582f7412ca0c5f00ba80e8c13660f0901fa8272a0017087904048202c1346000504cf8007c0002000b0214835d411820961007481f94004a055702ae8269c1342000701428113a004b000f04048202c134607cf05c7823ec0229001f8405820240369000b843c82024101609a300028267c0002000f03a783b1c1bfe02ed01aa80c2c000e09a102ae82e3c11f6008e8003c2024101609a30007808940fba0a048002c0004001e080b040481f0402aa000500058001c0e9e002500ee80374003e087900138268c0f9e07e706c780bb40612030b069382814171e0225026f4009e022e0879000781d3c01ba01dd071b81d5c0b460e5b03e08219c10ca080b04048009c019e03bb020c81034092a09ef04c78258c0f9600150511804ac025a0e5d078e800a2004f000f03a78037403ba07c10405820240f9a002707328349405da09610507822540832040d024c8263c12c6001501498288c1722012b009883a0a004f000f038b81c6c10f207c104058202406aa030901078037c0f4607db07138258413420a0f06268103409320b8f04b182fcc0bad001f80078001c0e9e0025006e807741c6e075702d18396c0016000503e08000410d6086704328202c1012002703e68007c13c6012300238258c00ce087b00b58263c080e08bb01e08283c07d2080d04b0801ac15ce0d248033c003c004e07cd000381d3c004a00dd000581f04003e012300ee805540002080b04048268c0fce022f017680c240616020f050281c5411f60ea3026f82e3a008f074f00078202c10120a2300838042c021a09a304d282e3c1b1207e70117816fc05da030b05024007e004e000f000381d3c004a00dd00ee8002c000a015503e080004101608090096804dc043e02fd01a78349405da096101178011c1346087b05078225400ce0963005c8288c131e00b7020f8007c010209a706d880c4c14ba094102c6819f200cf080b04048002c000e074f001380004001e0025006e80bf41a4a096100ee80bb4045e09a3044a8283c10f60e6501a78087c025a0e3703ab8168c1cb6015503e08104c080e098f0149807f41cf60b9104d3836c4062600ef05c78362c068e081d049d4009e001e000703a78009401ba01dd071b81d5c0b460e5b00058001402aa07c100008219c10ca080b0404838cc019e00c700968060c043e02fd01a783974041e02ed02c68162400ce03bb06c782034134605d700148009c1b62008104b18101c131e01fd07798269c0eca076b02aa801a201030e3703ab8168c1cb6000100078202c10120a2306638269c062600768033c05540016000f03e0838cc000e074f001280774000a00dd00678031c043e020f02c481614000202fd017680bc4069e01310096838dc0eae05a3072d8202c1012083103d0821ec10de087504d182694045a096102578020412c601070033833f4134209a7067a838720103074900078037403ba0e3703ab8168c1cb607c1040582024082604070013833ac131e0083004083344185209928067c219c10ca00408063c003c0f82080b04048031c19ce012300908033c12c6040704c782ba401e2098704f7821d41c0900cf80078219c10ca080b04048041c021a09a5043783c9c077500c783a78003c0f82086704328202c1012087b06bf80eec018e098f02038258c14460ca3053a81f2c117609ee8063c207c001e080b040482ba402d6001504f781f1c14ea03dd04d28234c08f604388012c001c0e9e000b000781f041016080904b280094083e04130213810bc131e096300638255c03ae00a104b081f3412aa0ce48063c20241016096500128104c12c6041f04c7810bc084e0c5f000381d3c0016000500aa8003c0f82000103a381d0c01720e3306bf8381413460ce7041b821bc10ea00a104d281d24043e02fd00838083c05da05850116833fc19ea033904d0402e60e9e000f03e08202c101207cd0050804cc05fa034f07328349405da029304b0808bc172209a306658288c1b620d0b003bc0d1c171d0025862f8001c0e9e000b000280554001e07c100008219c10ca080b0404823dc078200d9041a821ec10f2087504d181d240fce09f7001280bb405fa0309009d8083a004b080b040482594001e07c1074a8255c03a20ae900f6400760162098e8003c002c000a0155000781f041016080900688268c0f9e07e700038009400ee0965062f80074009d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x91025981d3c18720539066882e44037a0be88041c020c1012080b04d081f740126078900ba8050c12c2009104088202c10120961041c81dfc096604b900474024e10d208670405820241aa100918405820240121008f8405820241326000f03a7837fc05da01bd00e38265412c20911029b8301a010708090405826840fba0e3703ab8168c001e) (ReplayFast.packedGroup 1 0x8f8410820bc106a08610049825940f120e5b06e98316402ea0b6d00a480b4a010708090405826840fba099f02c88020c1062086f043a826940e92078900ba8050c12c2))))
def a22 : List (Nat × Nat) := [(2,0x6f82a4146061), (3,0x5c01e00c105182000d004f), (5,0x1e00df06082a4146080), (14,0xd806a82a41400990430210068018), (15,0x70837c14605f), (18,0x3f81e00df054828c100068), (19,0x5c01e00df054828c100068), (20,0xc1054828c0e2069), (35,0x1f00a304001d80c205801f80e006e029), (51,0x3c01be0a905182000de068), (59,0x17e07f021810808003b01b80bc03e), (64,0xa603300d805c0280134088005), (65,0xbc053829810007f83601a00ce06302a41460a004001d80e206e03401800bc057), (71,0x16502e214e08c03fc1c20ce051828412408a04302100dc05e02b814009e041018008002400a), (72,0x3e41b00d006302a4146048), (73,0xff058028c11c02e), (103,0xe805c02a4146028)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x5bc2b1c12c1008f8144809dc1012080b04d0838dc0eae05a3000781d1c0e8a074303a081e7c011d
def a23 : List (Nat × Nat) := [(71,0x5c41fe0e1067028c14206e02f015c0a0030), (91,0x53819c0c804302100dc05e02b814009e02f)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s24 := by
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
  have h22 := step21 h21
  have h23 := step22 h22
  have h24 := step23 h23
  exact h24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<1978 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<1978 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<1978 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<1978 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<1978 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 ∧ outRef (320+i.val)/2<1978 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 8, outRef (384+i.val)%2≠0 ∧ outRef (384+i.val)/2<1978 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<392) : outRef i%2≠0 ∧ outRef i/2<1978 ∧ newAt (outRef i/2)=i := by
  by_cases he0_3 : i<192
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<392 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<392 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<392 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<392 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<392 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<392 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<392 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<392 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<392 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<392 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<392 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<392 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<392 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<392 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<392 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<392 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<392 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<392 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<392 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<392 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<392 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<392 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<392 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<392 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<392 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<392 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<392 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<392 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<392 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<392 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 58, newAt (1920+i.val)<392 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1978) : newAt i<392 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_15 : i<960
  · by_cases he0_7 : i<448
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
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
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
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
      · by_cases he19_21 : i<1344
        · by_cases he19_20 : i<1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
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
    · by_cases he23_27 : i<1728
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
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
