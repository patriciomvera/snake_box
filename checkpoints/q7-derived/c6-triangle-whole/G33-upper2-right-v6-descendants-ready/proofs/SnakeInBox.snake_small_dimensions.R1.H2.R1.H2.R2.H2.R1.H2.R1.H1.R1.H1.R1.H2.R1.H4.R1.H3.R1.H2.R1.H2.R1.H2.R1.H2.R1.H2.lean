import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0xdf05dd176c5d5173c5d4174c5ce172c5c016fc33f17345ca17085bb17240a4028c0a20bb40a10bb006e0b3806d01b02cc01ac2cb0b185be16e811c030409e07f009c026c1f916e0065072806301881c901801c0047c118045c11603080be02f00960250093022808901640570154054 else (if page < 2 then 0xf4c3210ca43d40ca02fe0bf43020eec3010ee82e30b983a70e985e417845de17705d717405c417045bc09502500f3025b094425a084c3b70fdc3b60e8c1ea062818906303ca0ed43b417585c3048c3890e1c3820e100a902a03ae029c3ab0ea838a01d40730e200720e140710df8070 else 0x124048f14ec53813ec51312a848612144fe12104fa12ac4a912a04a711e447711d847411cc47217bc5ee17b45ea17985e317805da17485c817b05e917645c70db03610d8c3f90d903fa17ac5e817183570d605b90d403f20d443f31044347179c5e517885df17605d117305c516f4322)) else (if page < 4 then 0x105c416105441310484060ff83fd0fec3f50fd03de0ea03650d0032a0c0c2f10b9c2d10b1c28d097421408041ec07341c20650126031408e01d8572168c59d165c59816b455c156c54f1510543148852114185051424504142058c0f643950e5039816043930e5c39615f053a15a0491 else (if page < 5 then 0x73c1ce06dc1b606d41b106ac1a906901a306881a1068019f067819c058c162057c15e057415c056c15a0564158055815505501530544150053414c052414705181450510142050414004fc13e04e813704d813504d013304c813004bc12e04b412b00d403200c443410cc42d10a4423 else 0x27c06a017c03617f03e50f083100c3c30e0c3430a0c183050bcc2f20ae82b90ae02b70ad82b50ad02b30ac42ae0ab42ac0aa02a70a982a50a8c2a208e423608d423408cc23208c422d08ac22a089c22608942240888221088021f0824208081c2060814204076c1d8075c1d607541d4))) else (if page < 9 then (if page < 7 then 0xbc02ef0b403920e442cf103c40b10282bf0af82bd0af020007fc3af072c38f0e341cc0e301c10f9c3e40f8c1b806d03f103100c30ee03ad0eb03a402343a10e0437f0df404f00ec3e60ee40380e9439e0ac02a40a842a006b419a06640a5027409501bc066019005d016805801581a7 else (if page < 8 then 0xbd40110e6800306580bb03cc4fd0dc80ba132c5300ac840c0fa02c00fb014f0b283a20ce0410125c03014c812514b4283002438e06b85b0151c5af16b853c160c58216ac5ac145051516885a1168059b16704ae12b458d12b057f15f857d1248488121c47f11e847811d442610942ee else 0xb842e20b782dc0b7c35c060416a05e816805b418515bc56e158c2450a083ed0f2412408740d900a80040a70026065c02e001c00600143db0ea43780cf82e90ff0285074820a082c1dc077423e10c84310fbc3f00fd85fb0e745f60c5c5f40b5c5f317c85f117c042c10104050f1c342)) else (if page < 10 then 0xa202890a2828c14f854913a0553154834c092c28b0cec3560dac518159051b149c52615945740d7424d14cc56615d457a16985a716c45a816c83440d0c2f8079434b09281e607841e2078c31b0c7031e0920319145c519155052815545b616dc5a914a85b30be82f605ec2f90bdc1e4 else (if page < 11 then 0x10dc04706982120d7c3da0bac2e809e81ba07bc2770e805f706f011403000e509584cd14580ce07b45fd10044a4070c16f09641f3039c069017006801d028409f402900fc41e13740b00a582fc02804bd00904f202bc01d00dc0dd140c210084450216d44e60ce833913a8540083820f else 0x20c01e0de402c095c03c038c0e100e41df02e011a134410001f40c602d00d70fb859e0e185f80e0c2290f7c1e80ecc1950ef43160d0429f08fc2d60bd03e20c103490d685fa08703e0074422e00f402b13fc0fc0f743800b5410f0dd81d909600100da833209f04d00a78186093825c)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0xf70018115c07b0230330126c34f0f3c1b910c0280053812c05284c204780e804182db00840e9109c58b0a1c4df0f484db13704d70348320026020c0b040230a5c32713644070e2c4d806604091020129136859116404f106cc025128028f0a540080a402910f183b013e44671254537 else (if page < 14 then 0xda42810378091037c0ef0abc57713504f614d44f313f057314c44be12fc53415b44af14404f513dc4b512cc4bb12784a5128849f12644a6151450e143c4c903c8077134c5a515185a4144458a12d049a11804ca167c53d162059a048011904884f8159c53614e45b40d881af15741f2 else 0x139c4e3000054a15a456a10a01bb09bc26e09b426c09ac26a09a426809982670dec57b0de83c50d2835b17d4331032810503fc0b102100b90da02ea07d43670d4835505481c402c83710dd41f707d81be02dc2c402082c50d5035307180d6020007e0cd03350cdc2c803c40f902ac07a)) else (if page < 16 then 0x2cc37301e40780cb80a602480520144088021c184044411b14bc1e9120848d12c430005c00f00aa41e709fc1a80d98166142c2e415e04c0158857111ec55815d84f4128c5600948489142816906480480d20090023c3460d1404e12045790aac40005802bb13b04b208e047015ac49d else (if page < 17 then 0x3dc34d045425e03600ec092402d098c2640440104091832f07e026509880d10080102074008103b4015039010b09800db0cb01a502680da09c0099091c0ad03300b505f007c03d020d03f44cc0b940fb140037400cc112064411309d80860bfc1ee0910097071c51a022c3600c7c0ac else 0x11504401128465112c46316104711534441118843e112443f119054c10e04c102a8589131c51e163c4511148450110851c14744c3131048a122c48c114c58513bc4c6161c58613b8548034005b0cf0085033c3590a5012704a039c0324273007c10d0064237042410e03980dc03f801a))) else (if page < 21 then (if page < 19 then 0x8f44f00c8c3e100881f00aa8043011000d06c851f05b80270f002fb144839012f05800584596133c014123820217e44b906f43b110d416510e80bf16384581118459127041f111c43911a8219113c42010d80160ec846611a44441314443132043d113047d124c46d11bc46e0ef0455 else (if page < 20 then 0x150833614343330ffc561100c3141034414103842b10b83eb1068419109042a1494240134852c16485931650559165452e16a85990c681da0f2c0121480461014c0670efc07f014005e0b683be0f0443b09c846807ac2d203a8399071430c0f443c806fc48311f04de0e7c50107784e0 else 0x6c243002c00203d410a00f844507f84e907f41f4003004004a802f074c4980b0c0d4141c3120b64255113428e00705510f0c52904c411d048429d052c19b080c33d0b802d314ac5fe00d0148148c21e13384e2139050c108823c15382280b0818714fc54b15784d6106c42f0c544e1)) else (if page < 22 then 0x4ec4b80f101b012e8299116c3e90c6000e00a000f0134242013024f12c004211381f107ec4ed120004115580c807e804a0f6003a0fe0183012c045011800a10844eb15b047e062c57015682cd0904107031c1e00b2429b157c55005b03d612581ac0d7824c04f417e0b600e20124402 else (if page < 23 then 0x2d813c0fa8298117416b1490164034c1aa0404177060821b0b7434e08ec23a0854108063819d12843d5135422304e417805d045f15042710cb43d7085c22f08c04940c904e511580fa12dc2d412d8448004c25f085832b055c13807200ee086021a040c0d506343ce060017f155c193 else 0x5ff05cc16709e43261074275106036e0a4841c062036d03d80f80c200cb0dbc3250c743070a4c30905e437702b8017063c0bd0dc039b09d017605c83d009f83cd08b0061094c0cd0c4446c09840e009ec2780c4c19003ac10c05f445a10f0171117845c0a6830b05d446b0a18143)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := 1
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004000 else (if page < 2 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001)) else (if page < 4 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else (if page < 5 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001))) else (if page < 9 then (if page < 7 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else (if page < 8 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001)) else (if page < 10 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else (if page < 11 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else (if page < 14 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001)) else (if page < 16 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else (if page < 17 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001))) else (if page < 21 then (if page < 19 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else (if page < 20 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001)) else (if page < 22 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else (if page < 23 then 0x40010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 else 0x10004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x57027812408f3b09bcec26b3b097cec25b37097cd425f35096cd42533508ecd4233d80dc06a0339784b65e12997847e5e1119684a7580bc05600bec05e02b005f602d015802f580bc05a02bbc05a02b005f602f01680af380dc04e007ce037017809f7017809c00fb80a404e007ce02f014809ef014809c00fb80bc052027d405a029012c7c2331f088fc036017007c201d00a8036d80ec03600bb603b00f806ed807c03600bec03e01b005db00f807403717086d701b805c00f5c06e01f00bd700f805c00fb807c02e007ae01f00c805fe01900b801f500e806402b3c05e01f007cf017804401f3c03e011007de01f008803e680b403a00d9a02d00880366807402200d9a02d006802e6804401a00bb402200d005c9014804401324032011004c9014802400f24032009003c9008802400f48044012007,0x9bb098d09770961094b0935091f090908f308dd08c708b10884086e08580842082c081607e807bb078e07600733070606d806aa067d0650062205f505c8059b0585056f0543051604e804ba048c045f0431041b03ed03bf039103640336030a02dd02af02810253022601f801ca019c016e0140011300e500b70089005b002d0000) else (if page < 2 then (0xfe06f035813f881bc09e02ffe07103780bff81c40de04fe206f03580bfe81b409a02de206d02680b7e81c40da02dfa0710368137881b40d602de206d0358137881a4092029f207103480a7c81c40d2049e20690338126c214fb084eec2137b084d6c212fb084b6c211fb08476c2111fe05f027807ef816c09e01ffe05f02d813ff81840be01fc205f027807f0817c0b601ffa06102e8077e81840ba04dfa06102e816f081740b604df206102c8127081640ae019e205102680470814409a011e20510278047881840a204fe205102781370814409e04da784be9e11fcf027811c01f9e06f027811f3c0be04f023e7813c096047cf028813c08fac09e04b005db027812c017ac0b604f025cf026812c017ac09e04d025db02781340979e0c7027811f1c0ce047003e3813c08e007c7033813c08f9c09e047003e3815c09e047c7024811c00f8e057024811e7812408e007,0xa840a560a2809fa09cc099e09700942091408e608b8088a085c082e080007d207bc07a60790077a0764074e07380722070c06de06b006820654062605f805ca059c056e0540051204e404b60488045a042c03fe03d003ba03a403750346031702e802b9028b025d022f020101d301a501760147011800e900bb008c005d002e0000) else (0x39c1520a7043db82a414e087b705782a414f6a0ad05482977413a09b04aed827c13a09b9904b8254113ae09904b821edc132097043eb827c1320979f04c825c10f6a09d04c825724152099044e482a4122089c904c824411352099048822724152089043e48264112087a904c822410f92091044821ea4122089043cc8244112087bf85f6fe179bf85c6fe161bf853efe13bbf84defe12fbf84b6fe11fbe85c6fa161be84befa11ffa07b03680f7f81ec0b603bfe07b03580eff81ec0d605bfe07d03d80eff81f40f605bbc85c6f2161bc847fc81dc0d2039f207703a80e6ee10dfe07702b80dff81dc0ce057fe07903b80dff81e40ee057fe07903b819fe81e40ea035b88586e214fb884eee2137b884bee212db884a6e211fb88447f81bc09e02f,0x90e08df08b008810852082307f407c5079607670738070906da06ab067c064d061e05ef05c0059105620533050404ee04d804c204ac04960480046a0454043e0428041203fc03e603d003a203740346031802ea02bc02a60290027a024c021e020801da01ac017e0150012200f400de00c800b2009c00860070005a0044002e0000))) else (if page < 4 then (0x1de06fed036f581afa40d3ce067e1030ef817f740bbb605bd902ceb815f440a392049bb01dd980cebc05f5a02dab015d480a69c04f4a025a1010cf807e7403b3601b9900ccb805e5402b220118f007c68036240130e007ff07d83ac177fe0fb075836ffc1f20f706bc041e20e9068c041e20ef068c041e20ef074ff83bc1d60aff107783ac15fe20ed07582b7c41d20c9054f4839c1920a9fd06e836c13bc20dd06d8277e41b20c904cf08364192099f906c835c133b20d70648267841b20d704cf083641ae0c9df067831c09fce0c7043811f5c18e087023f3835c18e047e706b833c18f920c7043811f9c1920c7023eb832418e047d7067832418fea0b50598296ec16e0b5059f382dc14e087,0x8690854083f082a0815080007eb07d607c107ac07970782076d07580743072e0719070406ef06da06c506b0069b06860671065c06470632061d060805f305de05c905b405850556052704f704c7049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x15c09c04c00b80380189c04c008c038018fe07001f80c0013f007001c00c0013e00328180027fc0ce03f0138027c00ae03000b8027c00a803000a0027fc09e03f0078027f809e03e0078027f009e03c0078027e009e03800780273c06500f004f8013c06000f004ed813c03600f004f3813804e00e004ff81f809003f01f0021fc0f804801f80f0010fc07802400f80700087f02400fc0650087f038012007e0300043f01c009003e0180021f00e004801e00c0010e004801cc0c0010f007002400e00600087002400ca0600087f033812007e0270043381200730270043381200650270043381200550270043c016c09003800d8021c00b6048018006c010e005702400c002e0087002b012006001600438015009003000a0021fc09003f008c021f809003e008c021f009003c008c021c0090030008c0219c090027008c0217409001d008c0216c09001b008c0215c090017008c02158090016008c0213c0900118078021c009c0480180038010ce04e024009c01c0084e024004601c00878026012007000c0043801300900300060021300900118060021e0090038004c0212006500980438012006000980433812004e00980426012001800980438013c06000f00178012006000800173812004e008001602081ff03ffd81efdc0efe2071,0xf010eb80e7c0e400e040dd50d990d5d0d210ce50ca90c6d0c310c020bc60b8a0b4e0b050abc0a730a3709ee09a5095c092008d7089b0852081607da079e0755070c06c3067a063105f505b9057d0541050504c9048d0451041503d903900347030b02c20279023d020101d20196015a011e00e200a6006a0054003f002a00150000) else (0x11802e3003cc00f18017811bbff81c007e0300157c019c073038013bf81c00ae03f018005dc00ae039818005de00e005701c00c002ee005701940c002ef006702b80e004e0177002e815c06001d00bb8016c0ae03000d805dfc0ac03f0154059c00ae056018005c02ce00300154047fc0ce03f0138047e00ce0380138047c00ce03001380479c055027008f8017406001d008f3817404e01d008f8016c06001b008ed00aa034011e702b809c02e011dd02b807402e011db02b806c02e011f002b00c002c011e702b009c02c011db02b006c02c011d702b005c02c011f002a00c0028011d702a005c028011fc03c013c078038007bf81c009e03f018003df80e004f01f00c001ef807002780f006000f7002780e606000f78038013c070030007b8013c065030007b8016c09e03000d803dfc0b404f01f806801ee005a02780c003400f7f02780fc02300f7802780e002300f7002780c002300f4f015404601ece04f013804601eb604f00d804601eac04f00b004601ea804f00a004601ee005702700c002e00e7002700c002300e67027009c02300e57027005c02300e70027813806000f00727813802300f00738019c0980300138031c0098030008c0315c098017008c03158098016008c031c009e04c018003c0189e04c008c03c018,0xeed0eda0ec70eb50ea20e8a0e4e0e120dc90d8d0d440d080cbf0c760c2d0bf10ba80b790b3d0b010ac50a960a5a0a1e09e209b30977093b08ff08c30887084b080f07d30797074e070506bc0673063705ee05b20569052004d7049b045f042303f403b8037c0340030402bb027f0243020701be0182013900fd00c10085003c0000)))) else (if page < 9 then (if page < 7 then (0x3d81ac057b40d602bee067013f7033811f7819c08fa40ce027ee069033ed032e9032f3011eb011e7011e5011fb02d806ee816c037740b604bae04700bf702b811ef815c08f640ae017b2057023d500af502add02ad902af3009d7009db02bed0268036e813401bb40ba04dda04d025dd026812f4816409344092009d2051024e9024811ec812408f44092047a303180cc056024011c00d9400b940ab9409b2400b94093340939808eb011ce023940479804f6013b804e580ac0175806c017b006802e3809c00f1c02e0079c02e0078e00f003c7004801e7004801ee009003c6013,0x70606e506c406a3068206610640061f060b05f705e305cf05bb05a70586056505440523050204e104c0049f048b04770463044f043b0427041303f203d103b0038f036e034d032c030b02ea02c902a80251023d02290215020101ed01d901c601b301a0018d017a016801560135011500f600d500b4009400730052003200130000) else (if page < 8 then (0xbf00ac0165540430018009a68098048c805402601200440120050018009fc0fa07b03301900ac054011004a5807b03580f006002d0064b80dc03e01800bc04c00ef605f02e016e0a604b5f810007f03d01d80ae03e96019407803001680337817c0a004f825811d0007083701ae0c70504d00e803c01c00d4047a680cba680ab550047bb8d8a05a02b5a02400680109b01cc07c03801b809b881440937004001c40dc0650187f037819f9c19e0be05802bc10fe0058003841bc0d80680282f813c01fbe0d704fd8010006102f01700a0020aa800a00300133815c08f3603b00f8070037009fd83bc1d7da0eb055fd83b41d7de0ed075fb839c14fde0e7063f4839c18fee0e9073f5839f6c19609bdf06d826fec1be0dbfb06e836f7c1ba0dbf706c835f6c1afd20c9044ec8324113d20d9064e4831c113d20c9063ec832418fa20c9063e3829c10f8e097043d3825c10f8e08f043e3822410f4e089043cb822410fdc0e7d40e7ac09602b,0xb540b2f0afd0ad80a6909fa09a3094c090308ac0862081907cf0785076d0755073d070b06dc069206710627060605bd05ac05620541051f04c804960475042b040903e703c503a30381035f033d031b030602e402c202a0027e025c023a0225020301e101bf019d017b01590137011500f300d100af008d006b0049003500210000) else (0x72037014f901c80a7101780a7101680a7880c4053f407a03bc405e0118403a011c2021008c2019008c201f008f10188046020b9bf05cdc82c70808403f6003881840bc05c02800837601680ad7c0a204f9e04b007dd004f008803d1e02f00f804001f00b003b901a80cc06402a01300900220027203501980c8022009002800c004a381c80d4066032008b901900b405602a01300900120025440e405a02b015002551032015009804800249c04401200500180091b011004801400600243404401200500180091288160d806801600a10287c20ca0257c03a305f00fba21bb82e01640380196ec34b05802a806002a8960dc02e6440a00105a804e0260038018b5057f04e0072d302700396a0afe09800c5a604c0062e8169c13c01eed60fe03f76b07e01f3771b141ac056dd80d602b6ee36283680b5bb0d8ba68190048d34673c400ae0176202fcdf805400a2fc1746e816a6d315ff4a191f6b07c01e3811bb41c0060dde0e00306b034d833809d880168034,0xb9f0b7f0b5e0b3e0b1e0afd0adc0abc0a9c0a7b0a5b0a3b0a1a0a0409ef09da09b90962093d091c08fb08c9087208030794074a06db0691064705fd05b30569051d04eb04ba046f042403ff03db039c036a0345031302ee02bc029702720240021b01e901d101ac0194016f01570132011a010200ea00d300ae007c005700250000))) else (if page < 10 then (0x1880879010fa02181010d882bc153620af056d882bc1237e0b7057f882c415ff80ec06ff80ec03ff8087f018fe039fc07b7a0b504ede82c7f417a09dbf05b827efc15e09fbf058df82f7f80fc077fc07e01f808286020b18082f6020bf8083c41c30107c8386020f9078c041fa0e18083f41e3f407a035f203901afa035016f203700cf901c80dff01b807fc80e4033080740330807c03384042019fc06e02ffc07602ffe03f017fe02f00ff101880bef415a09dbd05d8276fc1760afbf05d827ffc17e0af8083fc1f30107f83f6020ff070ff82fc13f0107f83c7e80f405b880bc05b880b4023e80ec05bc406202de4052019,0x7950782076f075c07470725070306e106bf069d067d065d064a06370624061105ef05da05b805960574055f054a0529050804f204dc04c604b0048d046a04470424040103e003bf039f037f035e033e031d02fd02dd02bc029c027c025b023b021a01f801d601b401920170014d012a010700e500c200a100810061004100200000) else (if page < 11 then (0xc80540240112086ba012e03700f806002f013004800d1e02f00f804001f009d8010006102f014009a01dbf02000fe06e02d813c077bb8ce60ce027ce80e603e01e00ec0552c03280f006002d0155800fa06102d814009e020ddc69b009c780bc04f017808003e01ab001f40c205e0280134041840a2049d88673ddc6c5009d380dc06902f013c0940490075f82bf82b0138011006cbc0dc05e02d814009e04601f008003e00eddc6c502f813c03fae0c705f028013e08ee106d83601a009f04ecb807c02f011804401d3a01f00ec04601d00d740381ec507f03800fc060e805c02c01520a40444d807c037019009803201688013c09202900f8046f815c03f3a01f00f007602300d5840dc05e02b814009e04a01f008003e00e8f017806e02000f801fe00f003d840e205e02780bc04001f003d7023801ec008003081780aa020b001840bc0550280082d3027010e01f00d8013281680ac012005001bf81e007e0386f033c17c09f04d0246c206c02e013c09a030010004401938056026808ae007f038813c09a02d9701b807c0300178098017780b005682a814808cafc0900080013c41dc0e807082462005002780bc04001100655409704780dc05e01800bc04001f00700126803b01b80d400b0005e01f00f0070030010007c03400eb905a8267d0168077d01d8076e41520998083f41f3620a9048fa031e4063e20b1048f882c41530807c03b8404201d,0x106410280fb50f6b0f140ebd0e8b0e410df70da00d7b0d240ccd0cac0c940c6f0c0b0bbf0b340af50aac0a630a1909cf09b70978092f08d8088e086d08230798074e072f06cb06aa0660061605ca05820553050a0499046a042003c90380034e031202bb022e01f1017401520132011200f000cd00ab009800850063004100210000) else (0x9400d405a0290130023771b14aa811e04f017807c037010007c01c004c420ba05b00feaa04b80fe06e035813c05e02d0025f80fe07d03d01b809e01fae002eee362838010007103081780a003e01e00e006002000f803b771b142e20fe04001fc0dc05e01f00bc04001f0076701a80cc05602700175885800e206102a013c03e01d00cdf809602b007603001500900195c04f011007c02400fee05f02c015e0a60475f909702b80dc03b016803a20090038818409e01f00880223c07f02f007c02c0110075f809602b00d802a01080323c05e017808003e0160077803981b60ce03801980adee0e907003677719cc19005a027811f761a6f620164098047ae04f00b803dac40b405602a6c40b001c40c205e026006762013809b55413c02200f004b6203380a804ebf20ae0175f905a00d2d4808ad4827803d744150028ba20ac0166c434d8152d015c03401762105b00db1082e8075bb8d6369c13c02200f6b106b01580a95fc13809800e0062e813c03a00f6c4002eb103501980c80540260120044004e106f03701ac0d006402801310007103701ac0bc050027811806002b0076c434d01c40a39c092047bf00e805c02c014c0880145f909702e815c07103701ac07c00eed617e07f02000f406e02f00fae802b813002e00c5f810007f03d01b809e01faa808003881b00a004f01d80bc00c004be02000fa07303600f3b598802f017007c02b414a08003e81d80e206c02c01400616003881840bc05c0278083ac17c0b0057829811d740b4e022c400bb0188046c0080030815c0a004700feee36281fc0be01f,0x124411fa1160112e10bb1064104f0f8e0ee70e9e0e2b0dc50d7c0d330cda0c760c1f0bc60b6f0b190aea0a9e0a860a540a2509f3099a09750936090408df08ba08a2087d08580833080e07df07ba0795077d074b071906da06ab0693062005bd0533050104e00487041403ae036f03180298024e018d013600ed00c80096003f0000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x2e007103701940c2050ce04f021c0fe071028013c09802200f8044016004ca05782b413e09d0436b0280134076030016804401c008aa80860238026e00f003c81c40ce05002780c2020d00488238111d00ddc6730bf02000fe05e02780f806fbb8d8a07f02f813f77169c027c0c1f807ce046ed0b003800bc05c02c014004169c15c090017004230098048012407001d0098042e8833c17e0b2050024411c06e01f00dc05e02a0086802a41400910470237ac19e0be040018409e04c017807001f3c08003f81b80bc05d02d813c07c02000f803ba11c0c2e00fe05701fc0e206d03301900bc05002780f806002f00767307f02000fe07303881b80bc05001800b405355025c0fe05702000fe06702f014009e03e01800bc01c004ddc6c508f02780f607702f00f804001f0076ee34d81cf841a20c9cf05802b812202e010e782c013a091e8470303f81bc0c804fcf05482641239e0b004c82467c12208fe847030a701c40c805e027812808c01100774238181bc0c804f017f4238184b80dc06401f00bc05200e005dd004e0072bf008efc033c1920a00160088020004d6067815809a022e8470303881bc0c802fcf04f823fa11c0c0d4066032742362838018e06603201800ac047cf048823ebf1554025d08e060ea0350193a11c0c1cc06603257e04800480219e0af047f8834419fc20d1067e8833c1239cc19c04f009e3827810e07f038813c09802200f8068022004d805c0280132096044670244058022ddc69b2aa83200b404f023808b501980c804c024008801400600267032015802c011788338058022ce60ce064013b77035819c04e0265a026012b0107303381900ad04377031c17c0b0057821ed01500a5,0x138a1340129c125311e411b2114e111110911052102d10080f950f560ef20e4b0e020d850cee0c130b790ab80a2b0a0609e4099b096c092008f108c208a0081307c707470722070a06a40668061c05fa05bb05480526050104c204830451042f040d03eb03c90397030002b70288022201b301770148011600d700b5006b00220000) else (if page < 14 then (0xbe02000fa07a03a01700796004001840bc05802800823c05e01f008003e01a0074680b403a00f006c0151e02f00ec03e01d0074b807c030017808c01d2e03700f806002f011c001fe0eb06d833c17dce0c705f02c015e08ef405e02e016a0a404a7a02f01700b50590293601700a004c82581297c0b805b82c814c0968003f41f40ec06e02f3841bc0dc06c0340141d80bc05802b414808cec05e02c015a0aa0467602f01600ad0550292000f907b03a01b00b8d0058028012208e0467d02f81780bb059026af01700b50590290129e80bc05c02d4164094dc05e028013a0940465e028013a09a04a0233701780a004e8268119700a004c8258128088e805c02c01520a60445c02c01520a60520223601700a004c8250111600a00488238118088e806c03401920c60447d02f81780bb05902aaf81780bb05902a8135f40be05e02ec15409abe050027c1340960474b80dc02f015009801d10028004401c00c0047702f81600af055023bfc1f40f6077037ba81740ae05602aff41f40f407603736817409e04e026fe01e00e907303237013a09a04a02334012208e04602239816c0ae053821b7813e09a04b023bf81f80fb075036be01d20e606402a3e01c00d906b0323f81f00f7073035aaa013c03e00faa804f008803eaa013c05e00f9c04c0256d81680b3ac0540296d01580a5fc07c03d7b585f81f807f03701780773a03f81f4076013f907883b819e0c90585d01c409e03c01d80bc04601a,0x10e0108910320fdb0f910f470efd0eb30e690e200dd70d8e0d450cfc0cb20c690c200bd70b8e0b440afb0ab20a690a2009d7098e094508fc08b3086a082107d8078f074606fd06b4066b062105d7058e0552051604da049e0462042603ea03ae0372033602fa02be02820250021e01ec01ca01a801860164014200e900ac00630000) else (0x40419e0ad048e782b4140091fc06701f2ec15e0adba05b02cfe01ea0b4d62073d62013bf820007c03c01c00c00417104000f80780380180082c208001f00f00700300104ec10003e01e00e00600209b820007c03c01c00c00412f04000f807803801800825a08001f00f00700300104a410003e01e00e00600208c820007c03c01c00c00411f04000f807803801800833808d9c0c69c046c602767205b00db3902e80759c8c437006782000e206502780c22004902380c00400110074b80ce04701f00c005e00e9701b80d603e01780b401d1c01e008003a01a00a00325006801c00c00520260044b00d803c01800b405400cbe02000fa07a03601700793a03d00f807803b01900aa7403e01e00ec06402a00d5f010007d03a01b00b803cbc02000f207403401600717804001e40ec07403400e2a007002881380980480084d807c03801b80c804c0168e017007802000e80680197e04001fc0f407602780fafc08003f81d80dc05e01f4e80f403e01e00ec06401a9d01e807c03c01d80a80353401e00e006a03201200525803c01800b40540240064a00d003801800a404c0249400e006002901300900112c03600f006002d0150092f008003c81d80e805801c5e010007903b01a00b00389b01d807c03801b809802d1e02f00f803e01a00b003a3005801c008003201600446007002000c8058028008b802000e206c03401400617004001c40dc06802800c2e008003881b80d80500184b80dc03e01800bc0540269700f806002f015009801d2e03700f806002f015003a20050018008002200e0064400a0030010004401c008,0x12731243121411f211d011ae118c1174115c110510ae105710000fa90f520efb0ea40e4d0df60de10dcc0db80da30d7e0d590d410cea0c930c3c0be50b8e0b370ae00a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000))) else (if page < 16 then (0x1c0056026808804001d0065f810007f03c819c0bc03ef007001d00c804c018008f005201d00c804c018008b801fc0e206702801240612e03f813c06002f016802e5e04a015006801c00c005dfc08c02600b003801000797811804c016007002000f7103401600a00490230022c206802c01400920460045c00fe071034013c060011a701b80bc050025011801d3c04f017808802400fe106e035c1a00c70505800e206102b813c033a00c70580280122087de06382f814009f043e4831c1600a00488232e007d03881b80d002d88013c09a02d00f80465c06e01800bc04600e9601b0078030016808ec00800308178092019b001e40c205702800826c03e01c00dc04c013be02000fa06502e00f33c15e0a004e8244021ae0c705f028013e09ab801e40e206c02800a6000ff07b037819e0beec07582ec1600ad0464001e20eb07403401610007e83e81d80dc05de382c0140091046021e000f1076034019e0af8003fc1d40d706782fb601920a90500264129ce0b805802a41480888003c41dc0ec06782c36283f80c805f027807f1c17c0a004f826810fbc0cf057828013e09a8f01fc09e01f00d0046e007f03881b009e0118b015806c01800b801aec07803b81980ac03686013005801c006802a1804c00e004001a00abe01f40f407903600d6f007d03c81d80b003593019806c028013801b401520a0048821e000ff07d033c17d2c03e81c405a023e820fc07001f00c1d041e00900380043a11bb41c0060011f703781940c6048e782c01400910465a707002780c001ee606b0338190086f807b83981ac0b680833c122088,0x1271121b11c41170111c10c5106e10170fc00f690f120ebb0e640e0d0dc40d7b0d310ce80c9f0c560c0c0bc20b780b2e0ae40a9a0a500a0609bd0974092a08e00897084d080307ba0770072606dd0694064a05fe05b5056c052204d8048e044403fa03b00366031c02d202960259021c01dd019e015f012300e700a8006c00300000) else (if page < 17 then (0x5702000e206e036014007c03001780a801dbb8d8a17e07f02000fe06e02780ec06fbb8d8a14e03f81ec0ee067028013c01d0007903881b80d803e01e00c00520208002f00f8078038018008003e01600757020007c03c01b80bc054029010003bf80fe079037018407c03c01b80c003fd08e06554097019009e03b01800bc009c40c205e02c014007c03c01c00c00410006102f01600a003e01e00e0060020e847030a701c40bc04f026812808c00e8003881ac0a004d01f00ec06002f0075702000fe076037013c06002f013007f8185c01fc08003881b00c805002780c2000fe07a03701780b805b02500f80350007f03d01b80bc03e01e00e00600208003f81e40dc05e01f00f006e0300107002000c205e028012408e030008803aaa04b815c06e01f00bc05a0290070012aa04b815c06e01d80dc06002f0075a82bf83781ae09f04702180380189804001840bc04901b806402c0088003700ec07003001780b404000eaa812e033813c07c0300178028009bb8d8a11e02f00ec06e02000f803ab810007b03881ac0a003e017803b881b00c205e02e014009e02f0104001840ae05001f008003e0190077c01e40ec07103701600920380185b0178070037013008003e013a701c40d605e028011801c00b8003081780aa03e00f805801dc40dc06102f012408e0300104b815c06e01d80c005e00e005ce817407d02d80f807602a00ff103081780b804f0088038019c40dc06102f01240400110076e01f00f006002f016808c0199e071030817009e04d01680462009003881840600110070023f81e80e206e02f00bc04c00e8f01780b604f017808003e01d9701fc09e03b01800bc05a00eee06f02f81600af050027c11d7004001e40e206e02800a65c07103700f805e02a0077083781b60d006402801317e03f81d80e206e02f00fb3814006000f0070030005a701ec0dc05b028011801d7004001c40dc06c02780469c07b03581780a004600758010006102b81400920209402a00d003501680a40117004001f40e206e02800b6000c205502800f003a01ab001c40c205c027808003f1e030817807601f007002e6c07f03c80f806e02600b4001fe0fd076036c17809db802000e204901800bc0137e04001fc0dc05e02d80eefc08003f81e80bc04f017c400e2050010004401c00c,0x1a6719dd195d18dd186017e3176616e9166915ed157014f0147313f6137612f9127c11ff11821102108f101c0fac0f3c0ec90e560de60d770d070c970c340bd00b6d0b0b0aa70a4309e1097f091d08ba085607f40790072c06c90672061b05c5056e051804c1046a041303bc0365030e02b80261020a01b3015c010500ae00570000) else (0x15609b0434d823410d3608f0437582ec156086af04f823c10dd60ad055821b6c19e0cb06475836c196086fd076832015b5a09d046821aec15a0ab0434e824411a086af048823c10d90091046821bac15e0ab0437883b41900adca055026811c08c0437603701a00ca064023218017da0dd0646e832011bfa0dd0640277f01e00ed0750326ec13a09b0436d82741360869f04e826c10d9009d046821b741b60c804ef0837419009dc804e824411b900ad04e82376813c09c04d821f6817409c04d821f6817409e04d821f6c13e09b04368832c191e20d106402474419008ded0688323741a20c8e10688320123f80ed07503241592e03f813c05e02a008803afe07f037017806e02f00f803800f580a803880c6e884a01680ac01480980112e03f81b805e026008803b1003a015a08803c80e6bf82a013003901155504c02400300120085a82aa8240024010d606730640122d304401b00b805002580a0030014808002200ef803f81e40ec06803081780b004f01f00e004155025e06e02f015c0a004f01f008003e00e00274238185c029c080038817809e04d02500c001d2e05701c80dc06401d80dc06002f0090038009c20de06e028013e09d04d026411806000f74238184b80fe07b03b81b80c8030017803ae208003f81b80d605e028013c08c03e00753823c06e02d814009e04601f008003e00ece05e028013c094030017808003e01a0077f02000fe07a02f013c07c03b01780b401d55029c06e02b814009e01f00d805c01c004,0x11551133111110ef10c010911062103310040fd50fa60f770f480f190eea0ebb0e8c0e430dfa0de50dc30da10d720d360d070cd80ca90c7a0c4b0c1c0bed0bbe0b820b460b0a0adb0ab90a8a0a680a460a2409f509b9096208f108c20869081207c60787073b06fc06ca0630059904ff046503cd034302b6022b01a00117008d0000)))) else (if page < 21 then (if page < 19 then (0x6ec06782f813a01ee106d036019e0c9048ff03c00de04f017eec06703240a97e0aa812e06782b814009103700f805e00e00247819c04e01f008003e01a8003e81c40d0050016808f3810c05f02b013804401f009001b381920560270088024006ce043015809c02200900180099c087027004f7419c09d9700bc04601f008e702180ce04e0090013ac1c00d6067018009dc0cce45a6063828013e08c01e80b73813e09d04ded83381920c704e82440cc047dc06d82ec14009d0467883b81d80c9063df01f80ac04802000e60710087883b81d80e80687702bc1540a60476381a80cc064027813008e02200500133817c0a004f821f3c17c02e016008803c01ced474134df083201780a004e8268119bb0027ac0ce60c902678834013a091044021b2017e0910470220021b80bb0500274118086aa8087016804401bf80e006e8368193bc0af04f827410db60c8055026812208e0437d02f81760aa04e821b3c19009d0488223c41dc0e7068032015a0a90386502ec15409d048823810dd60ca05d827411c08c0437d036c1780bb057821ad3836c19e0be050023810c02200f4041bc09f04b021a000fc07883a81ce0cf06481c3401600a0048822010d55010e00a00269a0648133ac1900bc05802b410dd60cf05f02c015e086cb046821b2c19008dab046821bb419008d8f046821aac11e086c9056024011a087ea05d02b8156087cf065832010dd60cb064021b6c1960c80436401372c136086,0x10d31094104b100f0fdd0f430eec0e960e260dd00d6d0d3e0d1c0cdf0c960c4d0bda0bab0b480aff0ac30a5f0a2309e7096a092e08d808b3085d0845081307ca0781073806f906bd0681062b05e205a6054304ed0497044e03db039e033a02f102bf029a0251020801e601c401a20180015e013c010000c400950066003700220000) else (if page < 20 then (0x4001e20cf06482a7a085c01e008003901b80d005001840419e09f04d7410b804040fc06e0338140061bb41a20cf03901c00c8060fd078833c161fa0e106f0340140060f106782bc14009f017740035019ba003a80d5d001cc066fe07c01f80f1fc0fc03f01f36283f80fc06402d015bb503c00e4070e820f003901c3a181cbf01f007c03c4001c20dc068028013f9e0bb050027c03ddc0be05782a411dbe0cf04ff0837c19ffe0df067f883bc19fde0cf057ff83bc19fc20df04ff5039b681ad9e0c9050024406202ffe06782440de02f00c67307f03c00fc051027d540bf05c029c12e07f03c019e09002f014008c030017808804001f008003801400480038419e09d8003c419e0a904367817806002f013008003e016004001f3817c0b005782380c202d010007c00f0006702bc122086033018009d0006102f01700b0038010006402c008f0070033c1920b005702700c003e01700b405202000f8058018008003dc026c10006782f815e072030017807c02e00f8058020007e066b033985c01e007f039013c06002d014ff03380fc06602b013b3983380cc04e8003c01c20d0067032013a08c04344410007103701840bc05002680c00419e0be05b82c015e086ddc6730b002000c205e02e81640339e0be05780b0051bb8c4211e05d015809e02000f803b5819cc0980489b00f807603701a809802de00e005701bc0c004f0176c507803800de064030013f3c09d3403a00d406402400a54827c132094043da82b013a099046021f3c15e09d048e7013c093b80b504e8268133740b5009800c6782bc13e091,0x124312061193116310fd10a41075102c0fe30fbe0f990f740f450f160eca0e980e660e4e0e1f0dd50d990d5d0d3b0d190cf70cd50cb30c910c6f0c5a0c450bfc0bb30b670a580a2809eb096e08f1088d0810072b066c05df0596056404f30475042c03b9037d030a02d80281022b01d201bd0173013700ee00bf009d0061002f0000) else (0x5d008f027013005e01f008804001f0070012aa04780dc05e02b814009e030017808003fbb8b5009002b007c03601200800180096807402200e006c02400a00300138183f81e008003f81900bc05002780f806002f015003bb597442000fe078833c16008003f817807c03b017803bf81b80ce06102f01680ac05001800bc0440200090038014006fd06802ec13a099048823810dbb8c420ba02b007c03700070833c15e091fe06e03081780b6050027807c0370007f03701780b603e01d80b405401ab5009c048007c03601200800180099cc1fc0f0070033c0fe05601f00c005a029010007c036012007002c00d74012001200862108f02e80ac04f010007c01c005b50100070833c0380188003c419e0be057821fb5008e3c03e010007c02600e80038419e0998003c419e0bf057827413408601767307f03c01c007a03901800bc04f01f00c005a029fe070017c09e01fce05d8274122086fe07e82c00fc07203800b0045d00aa814e09702b813c05e028013c07c030017808003e00e0026782ec1600affc03e013bc419e0bf04fe782fc14009f048004c02188419e0a004f813c06002f016808803400fc4211806782f814009f048013c05e022007da706782f814009f04c808b10974419e0b0050027c12206e01780a80219e0c905f013003c01c009dd006782f804401e00e5d106782f80e2031ba20cf05f00c405374419e0be01700a3c41940c604ff6a381f0833c138060010807800b9e0be050024405c0280086782dc14009fba00cf05d828004401eff063828013e08eff063827c1239e0be05782801239e0b104f826b8183c00e19e0be04f827403d00078833c15b9e0be057027411c02e00f703011e20080833c062011cf05f02bc1539e0be05782b6000f1074033c161e20de065031811df80f003e01c3f81f807e03e5f906782f815a02ecf05f02c013e091,0x156314d6144913c9135a12a611f2112810c51079103c0fcd0f500edd0df50dc30d500d040cba0ca20c580c280bb70b100ad40a980a3509670938091608e7089108040777071e0691063b05ef05b005710532050304eb0495043f041003c403880359031d02ee02c9028d025d020701ef01b001810152011500d900aa007b003c0000))) else (if page < 22 then (0xafc09e0480078021b60c805e028013a09a0466402bc13e091043013b8183200d404e009e702f014009d04d02338010c060027008b8418e0af04f821b4d83800d406603001680ad7003881940c204f01800beaa847819c0bc05d028011805e02780f805e022010007c00c004b4c0ce064024410e01f00d80123c0e0067032012208603f817809e02f011008003e00600276a067032009e02200374134d85f82e016007783ac1b40af03f81840bc04f016808003fa6c1cc0e006702180c004f011001bf81c40dc06c03401840bc05b028013c03fc20c8058024411c08cce048013c0440100037f83ac15e0910436701fc0c205e02c014009c02000f806b38190091027008c03e01b8003841bc0c80638247701900c704e8268122087ce06481380440100034001fe0de06382be3e04d01800b4054024010004401d9c0c8055023809c02300f806f3815c02e011001b39833810e04fe06673067013c00bc0c19c066032016f8184440fe071032017809e03e018004777033809c0220035550670138044012003673067013804401200347819e0ba05b02c014005e01f008804001f008003800c004e8269b07801c2000ff06782f81230007f833c16f0007f834019e0be047021fc01c0060028813c0230007f833c1770007f83c419e0afed47400b803c010007203881b80a0030015809e3e0fe07801fc0c205e02780c005e022010007f81847c1e007f037017809e03e01800bc01d10027812406002000c804401d7e023e0ac054020007c02f01000740333603f81e407c037019009b5802400c2051027808a000f907883b81d20cf0586782dc1600afddc17e0b004401fc07f03701840bc04f018008003e011f003f81c80de04fe106782f81600af043f4208f83f81e00e003f81800bc04f01f00c0027bb4d8a17e07803800fe06e030015809e03bbf01fc0fa06e02780ec03f74012002200878833c15803101700473983c01c007f03b01c80dc06002f013c07c03001680a6d4047813809802b80bc04001f0076ee08f033c16009102f015805e022010007c00dc08dda0fd068033c140060,0x17f817b91763171a16db16921656161a15c1156a149c14361377132b125d11ea1161111810cf109310160fc00f760f200ed70e9a0e290dc60d8a0d580d190cda0c5a0c1b0bcf0b830ac40a920a550a2509ce098509550918087e07e6075906f50675061e05d2057b054c0498045c0413037902ec02950263021a016600f300590000) else (if page < 23 then (0x5f805601fc0e206e028013407603001180333819209f0270088021d08dda0e607001980c005a02b7f033810c07e02d0138045d60db05e02ec13e08680038019e09f03000c005c02300f0046000ff067828013f6a0aaa0fe04801f8021bbcce655407f03c01c0080037014009e04801800bc044020009003bc01c00ba04001800a004f01f00bc05a029009eee33983f810007f027812007603701800bc01dc0825e0fe07002000fe061028013c09002f0100047c01c00ba05b02000fe070037018009e02f008dd006782f813e099011007b8185c01e008003901900a004f01680a7771b142fc0fe07802000fe07202780ec06f00070833c13e09100f67027810c01efe07002780dc05002780c005e023010007ba11c0cd8a55407f03c01c008003701900a004f01800bc01d9cc1e00c9028813c0239cc09002200e804f601ae0b70500264111a6c1fc071037813e000f106782f815e08ec420fe06782f814009f04001b809e02300f67827806202f0118078021c08d3612f07f03800fe04f0178080023000710278124052026012008002300078833c19009f0434001e20cf06402a65e08003881b80c205e0280124060020e847030b083c00fe06102f013c07c030d360f003f81bc09f8802000cf050027c10e04f017008803d9cc1e00e006402780a204f00f7802780fe06f027807a000f106783201740b0057821f4d83c00de04f017c001e20cf0500247381900bc050027c13a086e060fe07802b810007f02f014009e03001780a801d9c0ad050027413408cbf00e805c02b414c08801470832015a0a004e8268119bc0c705f028013e08e0437402aa04b80dc04f01f00c005e02d00700280099cc25e0fe078038019007f030813c07c0300178083f81e00e005702780c004f01800b405202200f74233985f82e00f007002fc13e07f03701900c204f01d80dc0619cc1e00e006402400c00510086782f813e090043013005c02200f00433904d81740b605a00f804c016ddc6c50bf838010006e03081780a004f024808001d7401bc0c805e027c13a099047023010c02200f5d006782f814009f04c821804401ee847032fc84b8174071037019007c03701800bc01d7e40dc03e01d80bc05a01300767307803200a204f008ec507001fc0be04fba25a608003f81e20cf06402bc14008602780b8023744b4c10007f036c19e0c806302bc14008602780b80230007883ac19e0c8057dd12d304001fc0d6067832018e0af050021809e011,0x1c2b1b9e1b551aef1a991a5019d219951949186e17d7173d169615ff15a615261499144f1420139612d51289124a120111c2117810eb109510150fa50f5b0f1e0ea00e200de10d610cfb0cb20c4e0c0f0bd20b7c0ad50a8c0a3309dd098708ed084607af06e1067b05fe059804f1045703e4033d02d7028b024c01a500f100a70000) else (0x67207f03f01ec0ce05f02e014c09603f81e40dc06101f00c005a01fcf0110080023c0051027804c023bbcce616007003240e005e02b014009e020d36101037813c05f0107081f80e1c08d8a16007001f40a004f0248083a084040fc0720386ee33985f820207f03801b80bc04f01f40419e07c03800fc05c0228083fc0f8070b001fc0f206102f0140092011e066730bf03f81f008003e81900bc04f01f74238182000fa07903881b80c805001f00c005e02a00774004001f40f2071037014007c03001780a801d0106781fc07e02ee0467307f03800e205e02781200400110076730bf03f81f008003f81f40dc05e02780fb4d83f80de04f017f400bf02000fe07d03c817809e03e017c041c20cf04381c007e02ee0610106781c007e02e01167206782c007e02eddc6c50b001e40c205e028013c09a020008f403771b142fc08003f81f40dc05e01f69b07f03c419e0c903781840bc050027813405c0200088033771b14aa814e08f01b80bc05002780f804001f007002c0099cc1c005102780473c17c04d017008803c011006f6b33985f81fc0f804001f40dc05e02780fb819bb8ce607f037813c0919cc2c007d03c81840bc05002781200419c819e07f03e81e409e03e01700800230c0220100047811bb4d8a0e002f813ec006102a81400419cc2020f0038017c09f9e0a004f80e806c01ed6207d03881840bc05002780bc04001f00b801e020f0038017c09e01f8f81c40c205e028013c09a020008803b8117e42020cf043018005d01070833c15e086e065f9078833c19209e030814009e02f0106ee31084781e20da06482b4134086027808804001f0076730b003240fa07903081780a004f0106730b003240fa06102f01580a004f0105f908083c419e0c904300bb8103800a204f008df908f84041e20cf04f01fc09e030017807c01d7441fc0ba05602000fe07d02f013c05e00ebf0101078833c19008601880b80230106d832013a0868083701b609d046021a7008804001180835c18e09f0434041e20c7057827c10d0107f03c4120087027008ab810c04e0177f03c415e09e04301840a004e016808002301073831c15e0868000838019c0c904f8138046010,0x1903182817f917bd173016f116c1164e160f158f1538150814a41417136312c9128c11ff1172113310b3105c10030fc40f370eb70df60d350cf60c930c060bad0b2d0aad0a7e0a3209f509a9096008c6087c07fe07a5076806db062705a7052704ce048f03f5036802f502b8026e0240020301b90162013300a9006c00560000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1535 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<1535 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005040000000004000410000400040000082004002000000004001200080000000
noncomputable def wantedMask (i : Nat) : Nat := 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<1536 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<1536 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<1536 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<1536 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<1536 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<1536 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<1536 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<1536 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<1536 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<1536 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<1536 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<1536 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<1536 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<1536 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<1536 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<1536 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<1536 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<1536 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<1536 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<1536 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<1536 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<1536 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<1536 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 63, refAt (1472+i.val)<1536 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1535) : refAt i<1536 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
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
    · by_cases he18_21 : i<1344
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
      · by_cases he21_22 : i<1408
        · have h := seedPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<1536, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1535) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<1536, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1535
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c3808980b0e106602c3841c80b0e0df602c3838780b0e106202c383e280b0e038602c3800980b0e039e02c380fc80b0e038202c384ce80b0e052202c3816080b0e057a02c3836780b0e0a9a02c380e480b0e02f202c382db80b0e097602c3825e81c92053b0419014ec1754053b0391014ec284c053b02f7014ec16c4053b036d014ec277c053b0a5b014ec2e0c053b0207014ec03e4053b012d014ec1e34053b083705ee404b601f2012d8103804b608d2012d8104804b6098a012d8260804b60812012d8212804b61786012d80a7804b60f4e012d83f4804b601de012d80728266202470a5b0091c0c7c0247031d0091c2e0c024704cd0091c1324024702090091c1d3c024704150091c105c02470a0d0091c283c02470a490091c2a64024703ff0091c104c024707510091c1d4c0247047f0091c1214024707610091c1d8c024707210091c1e4c024700e70091c10940247050f0204400be1322002f81c8800be06d2002f81b5800be13de002f852d800be1426002f81b6800be0646002f818f800be0642002f85c1800be099e002f85f7800be13c2002f8103800be098e002f8261800be173a002f8204800be005e01238091804b608e6012d800e804b60202012d8455804b616b6012d803a804b61692012d8513804b6153e012d820c81d4a0247002f0091c0e4402470a5b0091c2e0c024703690091c0dac024709ef0091c0db4024709e10091c12fc024704250091c130c024704090091c264402470a130091c131c02470b9d0091c2fbc024709df0091c0c8c0247031f0091c133c024704cd0091c2ef4024704190091c1594024705d50091c2c240247078d0091c048c025b0be70096c0374025b0a9f0096c00c4025b0a990096c27c40539012385c18048e0722012381b48048e06d6012384f78048e06da012384f08048e098e012384ef8048e13220123852d8048e0986012382048048e17de0123825f8048e084a012385de8048e0832012382ea8048e0f1a012382b28048e1612012380178048e1426012385ce8048e040e0123817b8048e0b62012381918048e063e012382678048e0992012381048048e13320123844c8048e177e012380a68048e01ba012385ed8048e153e012385e58048e002a012380188048e141a012384f880a6a006305d10018c289c0591002f81c8800be14b6002f85c1800be06d2002f81b5800be13de002f81b6800be13c2002f825f800be084a002f8261800be0812002f8263800be17de002f8103800be1322002f8509800be05ee002f84ef800be063e002f8104800be019e002f8017800c603c2003184b3800c608e600318080800c600c20031806c800c6028a00318433800c6152e00318401800c60232003183c6800c6025a045c8017c2644005f0b830017c0e44005f036d0017c0da4005f036b0017c27bc005f0bef0017c033c005f001b0017c296c005f09e10017c12fc005f04250017c130c005f04090017c284c005f04c70017c2e74005f06210017c273c005f09df0017c0c8c005f031f0017c1324005f04670017c2ef4005f04190017c1594005f05d50017c1e34005f02c30017c079c005f00bb0017c2f9c005f00d50017c0344005f00dd0017c1154005f05490017c2a7c005f01cb0017c28c4005f002f0018c142400630a110018c121c00630a890018c16d40063099d0018c280c006308e10018c0af400630b970018c25540063017d0018c07e4006303f10018c080c1129002f8207800be0036002f85c1800be0722002f81b6800be06d2002f81b5800be13de002f85f7800be019e002f806a800be08aa002f80e5800be14b6002f84f0800be0986002f8204800be063e002f8191800be01ba002f854f800be0df6002f809e800be029a002f8068800be064a002f80f3800be097e002f8212800be1426002f8263800be173a002f817b800be05fa002f817f800be099e002f8104800be08ce002f8380800be0e06002f8551800be0382002f84c1800be0c2e002f834d800be0746002f80f5800be083e002f83d2800be06c6002f81b2800be0062002f80178048e0e5a012383d08048e0916012383b58048e024606fe8161c2e0c058703910161c0da40587036b0161c27bc0587036d0161c2784058704c70161c277c058709910161c296c058704c30161c102405870bef0161c12fc058704250161c2ef4058704190161c17540587078d0161c1594058700cf0161c006c05870a130161c2e74058702070161c0bdc058705b10161c0c8c0587031f0161c1334058704c90161c0824058709990161c226405870bbf0161c0354058700d10161c0534058700dd0161c04a4058704550161c1bec058707d70161c2f6c05870a9f0161c073c05870bcb0161c070c058700130161c176c05870a0d0161c2a64058505db852d8176e084a05db85098176e05ee05db85c18176e099e05db82658176e041205db81488176e0d9a05db83678176e127605db81d18176e084605db808c8176e06b205db84248176e0f3605db81438176e02d205b681c8c2e0c072304cf01c8c1334072304c901c8c08240723046701c8c2e4407230bbb01c8c06fc07230bfb01c8c1d640723075b01c8c261c07230ac701c8c253c0723038d01c8c0e2c0723039102edc0e4c0bb7008702edc022c0bb7018d02edc064c0bb7019502edc1d3c0bb7041b02edc2b9c0bb709c502edc271c0bb7041502edc16240bb7041102edc17d40bb7041702edc161c0bb7045702edc11cc0bb7001d02edc2fd40bb704a302edc1a640bb705db030cc02cc0c330619033ec109c0cfb0491033ec12540cfb069b033ec10240cfb06a9033ec166c0cfb0827033ec040c112d0619805981866158e061983a781866082a06198208818660b0e061982068186608ae061983ac818660eb6061980c68186612060619833e818660c320bfd849082ff60632062a834cc271c0d3301fb034cc27140d3301ef034cc13240d330467034cc131c0d33048d034cc130c0d3304bf034cc18340d330af1034cc109c0d33069905fec2ff40811) (ReplayFast.packedGroup 3 0xd10004c036c001301130004c070400130009017fc103c05ff02c1017fc0af405ff0455017fc200405ff070f017fc260c05ff01cb017fc070c05ff01fd017fc1b2c05ff06e1017fc072405ff0179017fc16dc05ff04bb017fc12f40e4902c381c880b0e14b602c385c180b0e132202c3801780b0e003602c3823480b0e024602c3850980b0e05ee02c382b280b0e0ab602c3814e80b0e084e02c3824a80b0e081202c3824980b0e084a02c3820c80b0e0baa02c381b680b0e13be02c3824880b0e0f1a02c3805980b0e0b6202c3819180b0e063a02c380e380b0e099e02c3826680b0e099602c3826480b0e041202c3823380b0e133202c385df80b0e018202c385d680b0e01de02c3806880b0e01b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x31d0004c2e0c001304cf0004c1334001304cb0004c1324001302090004c119c001301230004c1064001305650004c17540013055b0004c0a74001304270004c1244001304930004c12540013078d0004c1094001304090004c0b0c001300bb0004c039400130b470004c2fc40013085d0004c25cc001307eb0004c28c40013099d0004c03540013) (ReplayFast.packedGroup 1 0x4c26440013001b0004c00bc001300b30004c11a4001303910004c284c001302f70004c0db4001309df0004c296c001303230004c0c7c0013))))
def a0 : List (Nat × Nat) := [(4,0x19e03e017008003e011), (23,0xcf03800f8040011), (24,0x33c15c0a001b00b804601e), (145,0x339033c0e203e01800b8046020), (150,0x1dacd6067308083840fe07102f013c07c011), (456,0x88040011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31817b800c6006200dd80f380376064a00dd8199803760c1200dd80c980376032200dd830280376170e02c48018c0024006303910018c284c006302f70018c16c4006304030018c2e0c006303690018c0dac006309ef0018c0db4006309e10018c131c006302d90018c2fbc006302070018c1d6c006307590018c0fec0063041b0018c02d40063018b0018c0634006309c70018c2e1c006301af0018c0b14006301ad04ac4002607220009831d80026081a000981b48002606d6000984f78002614b6000981b68002606ce000981808002605f2000985c180026099e0009810480026132200098004800c609ce00318017800c6084e003185f7800c6092200318249800c6092a00318059800c6084a00318204800c6006200dd800e8037601fa00dd825180376094e00dd8254803760faa00dd85d98037600c200dd806c80376021600dd8150803760f0e00dd828f803760e0200dd82b7803760f9e00dd840d80376068e00dd84038113200630b830018c0e440063036d0018c0da40063036b0018c27bc006300090018c00bc00630bef0018c26440063063b0018c10340063031f0018c0c74006304cf0018c1324006302090018c00c401bb0113006ec2d1c01bb0a31006ec0374024704290091c289c024709d902fd4044e0062011385c18044e07220113852d8044e0012011380178044e084e011382488044e06da011384ef8044e099a011385e88044e0832011382ea8044e0f1a011384c88044e1426011382b28044e17720113824a8044e0812011382498044e084a011381b48044e06d6011384f78044e17de011380598044e09ce011382718044e05ee011382d88044e0992011384cc8044e177e011380778044e01820113806b8044e0226012382968048e0fa6012383e28048e0026012384ce8048e14620123831e8048e143205d08018c2e0c006303910018c296c006300090018c00bc006304270018c12440063036d0018c277c006304cd0018c2f44006304190018c17540063078d0018c1594006304950018c1024006304930018c1094006309910018c0da40063036b0018c27bc00630bef0018c02cc006304e70018c139400630a130018c0c7c0063031d0018c132c006304c90018c08240063001b0018c00c402470b470091c039402470bf10091c02ec024709730091c0344024701290091c044c0247099d0091c0b04024708010091c1cdc0247070f0091c0af4024701c30091c0454024701fd0091c16dc024701790370400c6001200318275800c60966003185c1800c607220031852d800c6005e00318213800c60922003181b6800c613be00318266800c617a20031820c800c60baa003183c6800c6132200318509800c60aca003185dc800c6092a00318204800c6092600318212800c606d2003181b5800c613de003185f7800c6016600318273800c609c60031817b800c60b62003180e3800c6099200318104800c608ce003184cc800c6177e00318077800c6018200318068800c601ae00318089800c6027a00318296800c60fa60031839f800c60e1e003182f1800c60f8a00318009800c6133a00318160800c6040a003180fc800c6038200318518800c6057a0031831e800c60b8a00318164800c6059600318594800c602fa00318475824d2005f04a505ef400261322000981c88002614260009817b800260b620009831d80026081a00098190800261706000982678002609920009810480026005e0009823480026016600098004800c60062012380f08048e003a0123837a8048e01fa0123843f8048e00c20123803c8048e02160123828f8048e0e02012381a38048e100e012384cc8048e0e9e0123820a8048e0822012382078048e0852012384fd8048e13b20123850c8048e039e012383a88048e0aa604308018c00240063002f0018c11a4006309910018c0e4400630a130018c0bdc006305b10018c18ec0063040d0018c0c8c0063031f0018c0c7400630b830018c133c006304c90018c0824006301230018c00c4053b0999014ec2d1c053b0a31014ec103c053b0429014ec27ec053b09d5014ec18cc053b0a27014ec2764053b0a19014ec0fac053b01cf014ec10c4053b01cb014ec0374053b05b5014ec16cc053b0553014ec01f4053b054b014ec260c053b016d014ec05ac053b08bb04e240376082a00dd820b80376141e04128018c0e440063002f0018c11a4006301230018c1064006305d50018c1594006300090018c2644006300b30018c18ec0063040d0018c0db4006309df0018c296c00630a130018c2e0c006304c90018c00c401bb0427006ec124401bb0493006ec125401bb078d006ec2ee401bb0425006ec102401bb00ef006ec030401bb0569006ec14b401bb0113006ec004c01bb07c5006ec28c401bb0429006ec28640c79003181c8800c6005e00318234800c602460031820c800c60baa003182b2800c60012003184c8800c6016600318509800c605ee003182d8800c606da003184ef800c614b600318191800c6063e003185c1800c6099e00318264800c604120031807c800c60cde00318096800c60f1a0031809b800c6084a00318287800c60812003185e7800c601ba00318089800c6153e00318294800c6104e003184ce800c2026f00b3009bc03bc026f0569009bc044c0f4d000984c880026005e000980598002608d2000981c88002606da000984ef8002614b6000981b38002606020009817c800260642000985c18002604120009800d800260012013780f0804de12ce0137807e804de10fe01378030804de01b201378085804de0a3e01378380804de0e1a013781a3804de100e013781fd804de0baa01378092804de084e01378248804de09260137824a804de0f1a01378212804de081201378063804de0a6e013782b7804de0f9e044c8092c0e44024b09670092c0514024b01e10092c296c024b0a130092c0c7c024b0b830092c0824024b02070092c219c024b0b490092c164c024b04c50092c1304024b04090092c1094024b0125009bc04dc0ec9) (ReplayFast.packedGroup 3 0x123817b8048e0aea012383a78048e082a012382088048e081e0123831d8048e1706012382678048e09960123806a8048e01a2012383d48048e0e06012380e78048e03860123857b8048e0862012382af8048e0dee012383bc81d420227036d0089c0d9c022703010089c0be40227056f0089c14dc089900dd81b68037613be00dd83c68037605be00dd82ea8037612f2041a8018c0e44006303690018c0dac006309ef0018c0db4006309e10018c0024006307590018c2e0c006304cf0018c1324006302cd0018c00c401bb094f05c6400c60012003185c1800c60722003181b4800c606d6003184f7800c606da003184f0800c6098e0031816c800c617de00318103800c60eb6003183ac800c61426))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12984c3804a601ba01298509804a605ee012982ba804a60e9e0129820b804a6173a012983ac804a60eb601298043804a6097e012983bd804a617de01298191804a6064201298268804a6019e01298089804a601be01298091804a60a16012982c2804a60ea20129809781cf20227056900894048e019e0123800d8048e0012012381c88048e1426) (ReplayFast.packedGroup 1 0x12981c8804a60012012985c1804a606d2012981b5804a613de012981b6804a613c201298263804a60062))))
def a1 : List (Nat × Nat) := [(4,0x33c040011), (23,0x80833c0fe03f), (24,0x7002700b8040011), (110,0xe00670180090023), (137,0x2c007d03081780ac0500278120046020), (145,0x16105781fc0a004f018008003e011), (146,0x34d81fc0dc06d034813c07c030017808003e011), (148,0x70017008003e011), (155,0x7f03e81c40c205e0278134040011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87000dc261c00370a5b000dc2e0c003704cf000dc006c007f003f005ac0374016b00c7005ac02d4016f0427005bc124c016f077b005bc044c016f00d5005bc0344016f00d7005bc2004016f0793005bc070c016f03ff005bc1de4016f0751005bc13ac016f06f7005bc1bec016f063d005bc073c165500b58009802d6072200b58004802d6130e00b585c1802d6006200b58059802d6007e00b5806e802d6018e00b5800d802d603a600b583ac802d60eb600b58043802d608d200b581b6802d606ce00b58180802d605f200b58104802d601f200b58268802d6024600b58407802d60a6e00b5832e802d6089a00b584d1802d6068a0800801fc284c007f02f7001fc15d4007f074f001fc1054007f0a5b001fc0c8c007f0321001fc0824007f0491001fc1304007f0427001fc1dec007f00f9001fc1344007f0019001fc0ffc007f0779001fc1d44007f0a8d001fc04bc007f0475001fc05240e790019840980066021207928009c00c4002704690009c00240027075b0009c1d64002703910009c284c002702f70009c0da40027031f0009c0c04002702fd0009c2e0c002704cf0009c132c002704c90009c0824002702d70009c269c002705c70009c1d3c002704150009c10440027003f0009c0b3400270013000cc0a7c0033094f000cc2e3c003309c5000cc182400330423000cc240c003300b7000cc0d6c00330357000cc062c003309c7000cc2ddc003302d3000cc129c00330019005ac0b64016b06fd005ac0364016b0555005ac15f4016b01c5005ac03ec016b0a23016e40066059a001983ac80066099e0019826480066129e001985c780066138a00198265800660eb6001985098006605ee00198304800661206001980c580066138e001985bb8006605a60019825380066064200198104800660922001982608006613920019816e800660ef6001985928006601f60019807780066038a087e8009c0024002703910009c00fc002702cd0009c284c002702f70009c16c4002704030009c00c4002704690009c1d6c00270b830009c133c002704cb0009c0064002704a30009c259c002700630009c0184002709750009c1d2c002701cf0009c0fec002700b70009c2004002701c30009c004c016b0af70149400fe0012003f81c8800fe05ae003f82e3800fe0062003f83ad800fe0eb2003f8509800fe05ee003f85c1800fe099e003f8266800fe0996003f8264800fe0412003f801f802d6053e00b584a7802d6171e00b5847b802d615e600b585c2802d6138a00b58304802d6084600b58511802d605b200b584e3802d6016e00b581ad802d606ae00b581ae802d605ba00b5837e802d611c600b585bb802d6029a00b58359802d605a600b580ff802d609a6072a801fc00c4007f0469001fc0024007f075b001fc1d64007f0391001fc284c007f02f7001fc2e0c007f0209001fc00fc016b01e7005ac0c94016b03d9005ac0cdc016b0335005ac1824016b0193005ac0644016b0605005ac271c016b02c5005ac238c016b0973005ac291c016b0493005ac1304016b02dd005ac0b64016b00c9005ac2b64016b085d005ac07141595003f8004800fe0722003f816b800fe0b8e003f8509800fe05ee003f82d8800fe0806003f8018800fe0eb6003f83ac800fe1706003f8266800fe0996003f8264800fe0412003f81fd800fe0836003f805b800fe0316003f80c6800fe0312003f84e3800fe138a003f8211800fe11c6003f81ad800fe06be003f81ae800fe007e00b5816c802d60b0600b5806a802d6029a00b5805a8046605ba011980d880466037601198359804661256011980e28046605a60119827581152016b04cd005ac1324016b04d1005ac1784016b0821005ac0714016b01ff0359400fe0012003f83ad800fe0722003f816b800fe0b8e003f8509800fe05ee003f83ac800fe0b62003f8201800fe0836003f80c4800fe0846003f81ae800fe06ae003f81af800fe06b6003f80c6800fe0316003f84e3800fe11c6003f8018800fe07f6003f805b800fe08d2003f85c1800fe099a003f8264800fe0412003f8248800fe0982003f816e800fe0ef6003f8268800fe01de003f801f802d6038a00b58359802d603fe00b58395802d6029e070a801fc00c4007f0009001fc2e0c007f04c1001fc1dec007f00ef001fc0e44007f0491001fc0b74007f04d1001fc1314007f00b7001fc0da4007f09a7001fc1d3c007f0469001fc296c007f031d001fc0c84007f04cd001fc132c007f0209001fc1154007f003f005ac0414016b0127005ac2b34016b0801005ac0b14016b01c3005ac16340a4900318004800c60722003181b4800c606d6003184f7800c61426003181b6800c60642003185c1800c60412003185f7800c613c200318103800c6098e00318018802d6016a011984c380466173a0119800e804661156011985b480372016b0b83005ac0e44016b036d005ac0da4016b036b005ac27bc016b0bef005ac00c4016b04a5005ac0024016b09e1005ac12fc016b077b005ac296c016b04c3005ac1024016b04c7005ac1d6c016b0759005ac284c016b02f7005ac133c016b04cb005ac1324016b0209005ac0b64016b02d7005ac171c016b0129005ac0a7c016b094f005ac2e3c016b09c5005ac1824016b0423005ac240c016b00b5008cc0464035b018b00d6c1f3c035b09c700d6c0534035b0b7700d6c0fbc035b012f0169404a60012012981c8804a614260129817b804a60b6201298201804a61706012981b4804a606d6012984f7804a606da012984f0804a6098e0129816c804a6006201298239804a6097e012983bd804a617de012983ad804a60032012984b3804a6019201298030804a601b2012983a5804a607f60129805a815a2006303910018c0da40063036b0018c27bc0063036d0018c2784006300090018c1d6400630a130018c0bdc0063063b0018c103400630b830018c133c006304c90018c00c4025305750094c1d3c025304150094c105c025304110094c04a4035b042900d6c253c1719) (ReplayFast.packedGroup 3 0x3f807c800fe164a003f81d3800fe0756003f80f9800fe0f0a003f81ca800fe0732003f81cb800fe0736003f80f7800fe130e003f8579800fe01ba003f83ad800fe010e003f8211800fe0166003f81b6800fe06ce003f8191800fe063a003f8180800fe05f2003f8233800fe089a003f82e9800fe06aa003f81a8800fe06a6003f829b800fe1072003f821b800fe029a003f806b800fe01b6003f822c800fe0882003f8343800fe0bd6003f84c7800fe087e003f8287800fe0d5a003f836e800fe059e003f821e800fe0812003f80c2800fe1142043a800dc002400370391000dc284c003702f7000dc004c00370575000dc1d3c00370415000dc104400370031000dc02cc00370759000dc1d6c0037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f800d800fe0852003f83ac800fe1706003f8267800fe0992003f84a7800fe11ee003f8511800fe084e003f85c7800fe138a003f8265800fe170a003f84e3800fe16ee003f83a8800fe09a6003f8266800fe11c6003f8359800fe0776003f8478800fe1176003f846f800fe0386003f8190800fe0062003f8234800fe086a003f8205800fe0872) (ReplayFast.packedGroup 1 0x3f81c8800fe14b6003f8004800fe1426003f817b800fe0026003f82ba800fe0e9e003f820a800fe0822003f831d800fe081a))))
def a2 : List (Nat × Nat) := [(9,0x138040011), (12,0x2000fa071037014005a023), (13,0x57808003e011), (24,0x1c0040011), (31,0x578130040011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3fb005bc100c016f0771005bc1dcc016f096d005bc14fc016f030d005bc2104016f05dd005bc112c016f0449005bc04e4016f00bf03e54020e17060083805a8020e1322008380048020e099e008382668020e16fa008383058020e0e9e0083820a8020e0822008385458020e0c8a0083845b8020e11ca06d8801fc2e0c007f00b5001fc2644007f060d001fc1224007f04c7001fc006c007f048d001fc0784007f05f5001fc1d5c007f0755001fc128c007f003f0041c021401070083005bc0cd4016f059d005bc25b4016f09a9005bc0c64016f00c9056c402d6091a00b583ab802d60eaa00b58267802d6099a00b580c6802d6171600b5845b81f7a007f0b83001fc1234007f0991001fc00fc016b0275005ac2de4016b0965005ac0d241351003f84c8800fe1706003f825f800fe0ef6003f8306800fe0916003f8263800fe0036003f83ab800fe0eaa003f8004800fe0412003f8064800fe007e00b58201802d607c600b581f2802d607f600b5820d802d60ad200b58060802d601ea00b58568802d6027a00b5839f802d605f600b5829d802d6011e03f6801fc2644007f0b83001fc12fc007f077b001fc1834007f048b001fc131c007f001b001fc130c007f05c1001fc1d54007f0009001fc133c007f04cd001fc0824007f05b1001fc1dc4007f02f7001fc2594007f0a2d001fc269c007f0409001fc1d3c007f0031001fc1054007f076b001fc1044007f047d001fc12c4007f0a8b001fc104c007f0983001fc0584007f0923001fc0e54116d001784c88005e0eae001783aa8005e1436001781798005e05ee001784f08005e0b620017855f8005e0806001780428005e011e0017820d8005e031609ea8009c2644002707570009c1d54002700090009c2e0c002704cf0009c1334002704cb0009c132400270013000bc131c002f060d000bc02cc002f00b7000bc236c002f0b85000bc02d4002f09c7000bc00fc002f01fb000bc238c002f01af000bc0ccc002f06b3000bc239c002f0911000bc23ec002f0245000bc082c002f0213000bc0924002f0247000bc2bdc002f0965000bc1144002f0223000bc114c002f053b000bc005c0ffd00b78246802de0eaa00b78266802de099200b78301802de071a00b781c5802de171600b780da819ca016b0991005ac1d54016b0b8d05ae402ce132200b385c4802ce037e0ac8801fc2e0c007f04c7001fc006c007f048d001fc2644007f0757001fc1d54007f00b3001fc0324007f003f005ac0ca4016b01e7005ac0214016b0083005ac0cd4016b060b005ac2b64016b074f005ac0c64016b0415005ac25b4016b0411005ac2e2c016b05870575402ce170600b38263802ce003600b384c8802ce0c1a00b38246802ce001200b38266802ce099200b38125802ce084e00b38516802ce05ee00b3855f802ce037e00b38473826d2007f0991001fc2e0c007f04bf001fc1dec007f060d001fc122c007f04c7001fc006c007f0757001fc1d54007f0009001fc0824007f04d1001fc0324007f003f0059c100c016703e30059c0f94016703fb0059c106c016705690059c0304016700f50059c2b440167013d0059c1cfc016702fb0059c14ec0167008f01fb400fe1322003f85c1800fe097e003f83bd800fe0c1a003f8245800fe098e003f800d800fe0986003f82e0800fe0eae003f83aa800fe0012003f8267800fe099a003f8104800fe0b62003f817b800fe145a003f8204800fe0062003f80a6800fe0ffa003f84d3800fe0e9e003f820a800fe0822003f8545800fe007e00b383b5802ce08f200b38209802ce016600b583dd802d60fbe00b580c6822d2016704c90059c2e14016708e70059c271c016701af04eb400fe0e9e003f820a800fe0822003f8267800fe099a003f8264800fe08ce003f825a800fe08fa003f8258800fe0ea6003f8209800fe1306003f80b0800fe02f6003f82cd800fe0366003f80db800fe0c0609228018c2e0c006302090018c1f3c00630bb70018c0f24006300bf02e74004e13220013800980ba200370991000dc2bd400370405000dc06fc157d001384c88004e0eae001383aa8004e1436001381798004e05ee001384f08004e157e001380df8004e011e001385c2827aa00130b830004c133c001304cd0004c132c001304c90004c0824001303910004c18ec00130a130004c1034001302f70004c0024002707590009c1d6c002700310009c11a400270013000dc261c00370575000dc021c003700b3000dc1d3c00370415000dc10440037001b001fc105c007f00fd001fc0074007f07d5001fc0184007f00d9001fc042c007f051f001fc206c007f01c3001fc07f4007f0347001fc0fec007f003f005ac10a4016b094f005ac2e3c016b09c5005ac108c016b08bb005ac16e4016b0af7005ac2edc016b055f005ac0374016b06df005ac2724016b090f0592400fe0012003f8009800fe130e003f8018800fe0166003f81c8800fe1426003f817b800fe0aea003f83a7800fe0036003f820b800fe08d2003f800e800fe01fa003f83ea800fe00c2003f828f800fe1706003f8104800fe0216003f840d800fe068e003f81fd800fe0e1a003f806c800fe0eb2003f83ad800fe010e003f852d800fe0946003f8092800fe084e003f8248800fe0926003f806e800fe0ef6003f80638044a00370009000dc0e4400370a13000dc0bdc00370013000dc15d40037074f000dc105400370411000dc103c00370031000dc02cc00370987000dc11a400370759000dc18ec0037040d000dc296c00370b83000dc133c003704cb000dc132400370209000dc006c007f0429001fc253c007f0b8f001fc23dc007f0af3001fc2e14007f09c5001fc1e14007f0b25001fc288c007f00dd001fc271c007f08bb001fc23c4007f039b001fc0e64007f01f3001fc109c007f08e3001fc2ddc007f00f9001fc237c007f0751001fc070c007f04d3001fc00fc016b0137005ac2dfc016b077b005ac19ec016b050f005ac10c4016b0409005ac15e4016b0513005ac22840ed5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3f800d800fe016a003f8041800fe16ba003f805b800fe007e00c1806480306018a0b78805bc2644016f0757005bc0d2c016f053b005bc2af407f9003f8009800fe002e003f84c8800fe1706003f805a800fe0106003f85ae800fe007e00b780f4802de0eae00b783aa802de001200b7805b80306120600c18195803060b9600c1829580306073600c180c580306031200c1856880306128600c1821180306011e00c181248030605ee00c184ef8189a016f0757005bc004c016f0017005bc2644016f0b83005bc02d4016f0083005bc2d74016f003f005bc0ccc016f04a3005bc12fc016f077b005bc1834016f048b005bc131c016f001b005bc0784016f05f5005bc0024016f0209005bc1ccc016f) (ReplayFast.packedGroup 2 0x7f04cf001fc1334007f039b001fc0e541245001782678005e099a001782648005e002e003f8301800fe036a07de800bc1334002f04c9000bc2e14002f08e7000bc271c002f08e3000bc06bc0d65001384c88004e1706001380098005e03c2001782fa8005e002e003f8263800fe091a))))
def a3 : List (Nat × Nat) := [(4,0x40011), (9,0x380138044020), (11,0x101078831c15e091), (13,0x70018009c022), (24,0x35885800fa07903081780a0020), (31,0x101064831c122086), (89,0x57013805c022), (91,0x8602b8138044004)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc181ff803060c7a00c180e1803060b2a00c1823c803060bea00c1820b803060a2a00c18240803060ff200c183a7803060c5600c181fe803060a7600c18186803060a5600c1843b80306128a00c185e98030605ee05b0805bc2e7c016f0a1b05d5400c60b8200318009800c60012003185c1800c6120600318042800c6151600318208800c60b8a00318018802de175200b78194802de010200b7810a802de113603fc8042c133c010b04cd0042c23940f110031820a800c60b8a003183a7800c61752003184cc800c6080a05b08009c002400270b830009c0824002707550009c1d5c002709910009c004c006300310042c0da4010b063b0042c284c010b02310042c269c010b040d0042c0bdc010b00b50042c1d3c010b05b10042c240c010b04150042c100c010b06090042c1044010b03fb0042c064c010b0b8f0042c0644010b04290042c0f64010b03370042c0cd4010b06050042c2b5c010b02c50042c25cc010b0a470042c124c010b04c10042c0b74010b02d90042c032415b1003184c8800c60eae003183aa800c60012003185c1800c6099e00318266800c60062008580df8021612d6008580c6802161576008583a780216082a00858208802161516008583dd80216116a07de8018c004c006309910018c1d5c006307550018c002400630b830018c133c006304cd0018c1324006300830018c1854006300b50018c120c006309030018c2394006300310042c2d74010b0b8f0042c2bec010b06450042c2884010b09c50042c1824010b05f50042c2e24010b0b250042c2b7c010b06d90042c07bc010b08bb0042c2414010b04050042c02dc010b01f30042c07a4010b0b790042c237c010b00d70042c1294010b01dd0042c20fc010b041b0042c100c010b07710042c16b4010b096d0042c2edc010b03090042c0c3c010b00d90383400c61322003185c1800c6001200318041800c6016a00318305800c60e9e0031820a800c6082200318472800c600260031830a800c60906003183ab800c6099e00318266800c6099600318104800c60182003182fa800c617120031805b800c6094600318068800c600360031806d800c60062008580f48021606660085836c802160836008580e28021611f6008582018021615ee008582d8802160ee2008583b9802160c7a0085817b8021612da008584b28021613be0085828a80216061e0085818680216135200858249802160ef6008580788021601860085804280316018a00f582e7803d6065a00f581a9803d60c6a00f5839c803d6027603f28042c16c4010b02f70042c2e0c010b02090042c2104010b04550042c173c010b01390042c1f2c15850031806d800c60182003185c4800c60946003182fa800c6016e003185c1800c6001200318041800c6016a00318481800c613220031830a800c60026003183ab800c60eaa00318104800c60062008582018021607f600858042803d60b3a00f5855f803d612da00f584d4803d605ee00f5818c803d6092600f5857c803d612ea00f583bd803d601ee00f580828204a006300db0018c03440063001b0018c030400630b890018c128c006305f50018c02dc006309910018c0024006300830018c1854006300130018c1d5c00630b830018c0824006305b10018c1dc4006302f70018c25b4006309650018c28b40063053f0018c0c34006309a90018c124c006304950018c1dec006304090018c122c006300f10018c00c401eb00c5007ac173c01eb0351007ac0d4c01eb0bb7007ac04f40e710031822a800c601aa0030806dc034401b7001b006dc030401b70b89006dc128c01b705f5006dc02dc01b70013006dc264401b70009006dc020c01b70615006dc120c01b70b83006dc02d401b70757006dc03ec01b700c9006dc20fc01b7041b006dc100c01b70771006dc25b401b7053f006dc0c3c01b7030d006dc0fcc01b70063022a40346018200d185c480346094600d182fa80346016e00d184c880346170600d1800480346010600d1805a803460c1600d183a780346082a00d182088034611ca00d18009803460c2a00d18241803460b8200d183ab80346099e00d1826680346041200d1824880346098a00d1826080346115e00d1856f803460ef600d1849180346038a00d182458034601e200d1806b8034601a200db81998036e083600db82018036e0b6200db83b88036e05ee00db84b68036e145a00db81878036e081200db81f98036e10f200db83b28036e082600db82588036e02c20982806bc264401af0757006bc0ddc01af00fb04d440346001200d1804180346170600d1805a8034611ca00d182668034615be00d180e280346132200d18260803460ef600d1806080346171200d18251803460bea00d1805b80346002600d1830a80346090600d183ab80346041200d1840980346020a00d180858034614b200d181f980346061e096c8060c0024018300830060c2e0c018300b50060c2394018309910060c1854018307570060c1d54018304cd0060c1324018302090060c2e14018308e70060c271c018307850060c2b7c018301fb0060c238c018309070060c2b6c018301eb0060c006c018308df0060c1acc018309b50060c073c018301ff0060c2afc018302f70060c28b401830af90060c109c0183096d0060c25c4018304d10060c0f44018305ef0060c1bec018303790060c05040e55008384c88020e1516008381058020e0426008382088020e12ca0083820a8020e134e074e8009c2644002707550009c002400270b830009c133c002704cd0009c004c01070a130041c08c4010702db0041c0bdc010700b50041c240c010708b70041c020c018306090060c1f7c01830b8f014f402d60eae00b583aa802d6031a003e8041c2644010700130041c0b5c010705c70041c2e0c0107036d0041c0da40107036b0041c27bc01070bef0041c284c010702f70041c1604010705b10041c100c010702db0041c131c010702d90041c0024010702310041c1d5c01070ad70041c106c010703350041c0ccc15b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc1828a803060c5600c181fe803060a7600c18186803060a5600c1843b80306128a00c185e98030605ee05b0805bc004c016f00a7005bc027c016f00a3005bc0024016f0b83005bc133c016f04cd005bc1324016f0209005bc1044016f0a31005bc1054016f05c5005bc280c016f0a33005bc2924016f0a99005bc16ec016f05b3005bc17ec016f05b5005bc1214016f047f005bc21b4016f075d005bc21dc016f0359005bc2984016f0541055c400c6002600318053800c6014600318004800c6170600318267800c6099a00318264800c6041200318018802de016e00c18208803060b0e00c1854580306081a00c183c0803060efe00c18326803060f1200c1832380306145200c1850f803060382) (ReplayFast.packedGroup 2 0x318009800c6014e00318051800c60012003185c1800c6099e00318266800c6099200318104800c6006200b7805b803060b0e00c1854580306081a00c18326803060c8e00c1851480306143e00c18042803060c7a00c182ca803060bea00c182e280306082e00c180f380306090200c1831c803060e9e00c185aa8030608f2))))
def a4 : List (Nat × Nat) := [(9,0x9c020), (24,0x6782180e0047017008804001f), (65,0x900430138044010), (66,0x1010678320122086), (90,0x80832412204e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc58251803160b8200c5806b80316082a00c583a780316083200c584a2803160baa00c585fa803160ca600c5829580316150a00c580a08031617da00c585f98031617de00c582a88101a01730b83005cc02dc017305b1005cc027c017301e1005cc17d401730013005cc007c017304a3005cc170401730009005cc133c01730209005cc2a2c01730523005cc10440173040d005cc10540173066d005cc1d3c0173089b005cc106401730565005cc0ff4017305d5005cc2fd401730653005cc156c017300b90062c2514018b032b0062c27dc018b00c50064c101c01930a810064c1244019304c70064c131401930bf30064c278c0193025b0064c2f0c019301410064c0514019308a90064c17740193051d0064c090c019300290064c008c0193047b0064c108c0193021f0064c16f4019301990064c059c16a500c5800980316082200c5820a803160e9e00c582b2803160ab600c5820c803160ca600c585c18031617ea00c580f0803160bea00c581fe80316003e00c58251803160aa200c5850d8031617de00c585f680316028200c580a2803160bba00c5837d803160a3a00c5801480316039e00c5824480316084600c582dd8031607460ba4805cc004c01730b83005cc02dc01730411005cc10540173074f005cc15940173055b005cc106401730653005cc2fd4017305d5005cc0784017305f5005cc0ff4017305b1005cc007c017304a3005cc0024017304cf005cc1334017304cb005cc132401730209005cc226401730327005cc27dc017300b90062c101c018b0a810062c1244018b04c70062c1314018b09e30062c096c018b0bc30062c0504018b01450062c1774018b06fb0062c1474018b00290062c073c018b04890062c108c018b099b0062c16ec018b03a30062c23ac018b06bb0062c24740d3d00b98009802e6082200b9820a802e60e9e00b982b2802e60ab600b9820c802e60ca600b985c1802e617ea00b980f0802e60bea00b981fe802e6003e00b98251802e6099a00b98265802e6099200b982a8802e6143600b985f7802e6091a00b9825f802e617da00b980a0802e6028a00b982ee802e60df600b9828e802e6005200b980e7802e6091200b98211802e6133600b982dd802e6074600b98475802e60d7600b9848e81a7a013f05c1004fc004c013f0009004fc2e0c013f04cf004fc1334013f04c9004fc0824013f009f005cc1e040173077f005cc193401730647005cc28a401730a1f005cc0214017301c1005cc17d4017305c5005cc105c017301e7005cc1044017303ff005cc1d3c01730587005cc18f401730983005cc11e401730419005cc15940173040d005cc2d5401730515005cc1204017305d5005cc18ac017305e9005cc0ff401730023005cc0314017300c7005cc21dc01730bd3005cc2fac017302f7005cc030c017305b1005cc26c401730999005cc02e40a5500c5800980316170600c5810480316016e00c582ad8031610ee00c585e980316005e00c585f98101a013f05c1004fc004c013f0009004fc2e0c013f04cd004fc1324013f0209004fc2a2c013f0411004fc28c4013f0415004fc1714013f0a03004fc28cc013f074f004fc2734013f0623004fc2924013f0a99004fc246c013f05bb004fc1594013f05e7004fc1acc013f05b3004fc17ec013f05b5004fc271c013f01d9004fc0774013f0485004fc11fc013f01f7004fc1d74013f0767004fc1d8c013f07cd004fc0f6c013f0571004fc226c013f09df004fc1a5c013f0041004fc0bdc013f00b7004fc1544013f0631004fc031c013f0bef004fc03fc013f01330430401060026004182ad8213a006301d30018c004c00630b830018c1334006302090018c028c006300a10018c02940063009f0018c029c006300310020c0784008304a30020c17d4008300c50020c079c008300410064c032401eb0781007ac1dfc01eb064d007ac191c01eb0165007ac035c01eb0415007ac1d3c01eb00db007ac0bdc01eb05b1007ac266401eb052b007ac150c0b0500db80098036e174e0a1a8064c0104019300310064c128c019301e10064c17d4019300c50064c004c0193009f0064c074c019305c10064c002401930a8b0064c1044019304150064c1d3c019304190064c032401b703fd006dc226c01b70219006dc15b401b70ba7017b40326083200c980fa80326094600c9800980326014e00c9804f80326014a00c9805180326170600c98266803260a7600c9818780326061a00c9818380326136e00c9822a80326091200c9806a80326028200c985d08032617ee00c985f68032617d200c9832980326149a09e68020c00c4008304a30020c0784008305f50020c0314008301e70020c004c008300a70020c0294008300a30020c170400830b830020c133c008304cd0020c02dc008305b10020c0324008307810020c1dfc008309c30020c1934008306470020c0704008301650020c0344008303fd0020c035c008304150020c1d3c008304190020c26640083056d0020c14ac0083062b0020c0d7c008303570020c2a140083042d0020c227c0083004103894035e03c200d782fa8035e094600d782e08035e170600d781048035e082200d7831e8035e130600d78550829fa01a300130068c028c01a3030f0068c0c34136d00c985c180326016e00c982e080326002600c9800480326151600c9829180326082200c9820680326082a00c98336803260e9e00c9844d803260aca00c981fe80326061a00c9822a80326028200c985f68032617e600c982a780326091a024e8062c004c018b009f0062c0294018b00a30062c1704018b00090062c2e0c018b02090062c240c018b00850062c2a2c018b04110062c1054018b074f0062c0304018b02f70062c02dc018b0a2d0062c286c018b048d0062c130c018b04bf0062c109c018b04090062c1094018b0bdb0062c0534018b06fd0062c0cd4177d00c1820c80306002600c18004803060b6200c182b680306133200c1844d80306010203fc805bc0bdc016f0405005bc131c1435) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc5854580316082200c5820a803160e9e00c5820c8031617ea00c582b28031603c200c582fa803160a4600c5820680316017200c580638031603ea00c5800f80316094600c58018803160b8200c5826680316099600c5810480316018a00f7817b803de0b6200f78336803de0ca600f7854e803de113200f7844d803de162a00f781fe803de17da00f785f7803de019200f7807a803de091200f782dd803de123a00f784f6803de01ee00f981ef803e6102e00f98014803e601aa05dc807bc004c01ef00c7007bc2e0c01ef0209007bc026401ef07e7007bc02a401ef00e1007bc1bec01ef036301e4403d603c200f582fa803d6002600f5800f803d6094600f580e9803d60a3a00f580548292a019300130064c224c0193055d01ef40316170600c5800980316082200c5820a803160e9e00c5820c8031617ea00c580f0803160bea00c5800f80316094600c5800480316099a00c5826580316041200c5851680316143600c5824680316098600c5825f80316139e00c5831080316084e00c583358031617b600c580a080316028a00c5852c80316113600c5828e8031608f600c58244803160b7a00c582dd80316126200c5848e8271a0173009f005cc004c01730b83005cc133c017304cd005cc02e4018b07810062c1dfc018b062d0062c1934018b07890062c191c018b00850062c0594018b039b0062c2464018b00c50064c07cc01930a0905d740316170600c5805b803160b6200c5800980316003e) (ReplayFast.packedGroup 0 0xc585c180316002600c5804f803160012))))
def a5 : List (Nat × Nat) := [(24,0x33c10c070023808804001f), (32,0x3771b1423c03b01b808003e00e), (79,0x33c10c070017008804001f), (91,0x37784040e0060), (92,0x33c10c070030008804001f), (96,0x6ee33996a0120086026011c040004), (98,0x678320120086038008804001f), (100,0x6ee362955025e06e02f014008c03e010007c01c004), (104,0x67811c06002f010007c010007), (107,0x17e01580a804e02600bc02f011008003e00e), (109,0xe065f9067832413c070030814005e020), (122,0xe8055409701b80bc05001800bc04001f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5846d80316170600c581048031607fa00c5829e80316101e00c5829c803160dfa00c5805e8031600c600c5808280316104a00c584288031615de00c58385803160e1a00c581be80316067a00c582d282262017b0013005ec02c4017b01e1005ec17d4017b001f005ec03f4017b04a1005ec2e0c017b0209005ec15ac017b051d005ec29f4017b0363005ec2d04017b05cf044c401ae0012006b8545801ae0822006b820a801ae0e9e006b82b2801ae0832006b8011801ae03c2006b82fa801ae0026006b800f801ae0946006b8014801ae01fa006b8250801ae0402006b82e0801ae1706006b8104801ae0062006b82d8801ae0ada006b844d801ae07fa006b8035802f6128a00bd8057802f6015a00bd8031802f6015200bd8082802f607e600bd8385802f6061e00bd81a081f9a0173032b005cc004c01730b83005cc082401730891005cc02540c6100ad80f0802b60bea00ad8009802b6003e00ad8251802b60bba00ad828e802b6061a00c88035c002400d70a8b0035c104400d704150035c1d3c00d704190035c170400d700290035c080400d700230035c128400d700130035c03f400d700310035c194c00d709df0035c15b400d7089b0035c16c400d705d50035c159400d701e10035c17d400d7001f0035c128c00d708db0035c2e0c00d702090035c240c00d700c10035c226400d703270035c0f6400d700c90035c03dc00d708250035c147400d708510035c168400d700a90035c041400d706310035c26f400d704910203400c603c2003182fa800c600260031800f800c6094600318004800c6170600318104800c605ee00318202800c6145a00318248800c6098a00318260800c6084e00318335800c6154a003185ed800c614b2003180a2800c61136051c8011c00a4004705c10011c004c004700090011c2e0c004704cf0011c1334004704c90011c0824004700310011c031c0047009f0011c1e040047077f0011c1934004707890011c191c00470a290011c287c004700850011c0704004708fd0011c2454004704770011c17d4004705c50011c105c004701e70011c1044004703ff0011c1d3c004705870011c18f4004709830011c103400470b550011c1454004704810011c18ac004705e90011c0ff4004700230035c01ac10ed009f80098027e0162009f80638027e03ea009f81008027e0b82009f80048027e1706009f82668027e0992009f81048027e1516009f82088027e1462009f851a8027e082a009f82e28027e1406009f83a78027e139a009f83118027e1492009f854c8027e0b76009f82b28027e0bce009f82d98027e0bf6009f82da8027e03b2009f82428027e08fe009f84228027e0ece009f83b68027e1136009f81ed8027e0e9a009f834b8027e16c6009f817b817ca006300290018c0804006305c10018c004c006300090018c2e0c006304cf0018c1334006304c90018c082400630031004fc1e04013f077f004fc1934013f0789004fc191c013f0a29004fc287c013f0085004fc0704013f01c3004fc23f4013f0915004fc11dc013f05f5004fc1714013f0417004fc079c013f0411004fc0ffc013f074f004fc161c013f063d004fc260c013f0565004fc1034013f0b55004fc1454013f0481004fc18ac013f05e9004fc0ff4013f0023004fc01ac013f076d004fc21dc013f09af004fc1d34013f049103d7401ae0902006b828a801ae082e006b85c1801ae0996006b8264801ae0966006b8275801ae0b6a006b82d9801ae0d7a006b80f1801ae0306006b82db801ae0042006b8021801ae0e4a006b803581c42006300290018c074c006305c10018c004c006300090018c2e0c006304cd0018c1324006302090018c2a2c006304110018c28c400630a350018c1054006305c50018c280c0063074f0018c292400630a990018c2ea40063023d0018c1594006305b30018c17ec006305b50018c0854006304050018c08340063055b0018c12140063047f0018c226c0063075d0018c1a5c0bf9002982e0800a60026002985c1800a6099e00298266800a604120029804f800a609460029800f800a6017200298063800a60052003183c0800c60efe0031830e800c60c9a003183c4800c60c8e00318042800c60742003180b2800c611fa0031848a800c603ce003184e1800c601ae0031820a800c60e9e00318018802b605ee00ad82d8802b6133200ad8056802f60a5600bd8424802f6150a00bd8219802f601aa05788018c0784006305f50018c004c0063001f0018c128c006301d30018c2e0c006304cb0018c1324006302090018c28b400630a1b0018c1234006304bf0018c273c006309550018c109c0063066b0018c22b400630b9b0018c0ef400630a7f0018c1aec173100298009800a6017200298063800a6013e002980f0800a60bea0029800f800a60062002982e0800a60012002985c1800a6041200298545800a60a4600298208800a6081a0029820a800a60e9e0029820c800a60aca002985fa800a6018a002980f3800a601b60029817b800a60b6200298336800a6153a002984cc800a61136002981fe800a6017a002981ef800a6005200e182ee80386015200e1806a803860fce00e1819f80f22017b0013005ec2e0c017b0209005ec024c017b00bd0070c1f9c01c300e101e4403de03c200f782fa803de002600f7800f803de094600f780a0803de029600f782ee803de0df600f78443803de110203de806dc031401b70b83006dc004c01b7009f006dc002401b70a8b006dc104401b70415006dc1d3c01b70419006dc2fd401b701e1006dc17d401b70523006dc02e401b700c7006dc007c01b704a3006dc074c01b705c1006dc082401b70a2d006dc286c01b700db007bc123401ef04c3007bc12fc01ef0621007bc2a7401ef0427007bc19ac01ef0771007bc2f6c01ef089b007bc050401ef0145007bc053401ef03fd007bc177401ef051d007bc14e401ef0029007bc008c01ef047b007bc16b401ef042d007bc16f401ef0187007bc059c01ef019d007bc06ac0d81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaa5005cc27e4017100c9817b80326145a00c980628032603ce00c9800980326016200c980fa80326001200c9854580326082200c9820a803260e9e00c980f0803260bea00c9800f8032601fa00c9825080326040200c982e080326170600c9810480326113600c985b78032607fa00c9824980326092a00c9829e803260cd600c985d181022018b00130062c02c4018b00090062c2a2c018b04110062c1054018b074f0062c007c018b04a30062c03f4018b04a10062c1704018b0b830062c0824018b00c50064c226c019307710064c2964019308990064c0354019301050064c1bf40193033d038640316120600c5800980316016200c580f0803160bea00c5800f80316094600c5807e803160942) (ReplayFast.packedGroup 2 0x17300c5005cc004c017300b1005cc002401730a8b005cc104401730415005cc1d3c0173001f005cc128c017300fd005cc128401730201005cc2e0c017302f7005cc1544017300c9005cc0d3401730771005cc2964017309df005cc2514017300a9005cc04140173))))
def a6 : List (Nat × Nat) := [(17,0x19e086017008804001f), (20,0x19e086038008804001f), (24,0x37799ccb500f004801b80c005e01800bc04001f), (53,0x67824010c06002f008804001f), (79,0x6782400e2061017008804001f), (86,0x3771b14aa811e03701780a0030017808003e007), (92,0xdde09004301c40c205e017808804001f), (94,0x339955023c0c803881840bc05d02a00bc04001f), (98,0x19009004301c40c205e017808804001f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b80a28147200830b830020c02dc008301e10020c17d4008300130020c10540083074f0020c106400830bf50020c007c008304a30020c074c008300090020c131c0083048d0020c095c00830bed0020c2e6c00830145028e4008e0012002385458008e08220023820a8008e0e9e002382b28008e000a002382e08008e0026002385c18008e099a002382648008e0412002385188008e0b8a002385018008e1466002384e68008e0c46002385248008e1532002381e98008e1526002382dd8008e0bce002383598008e0b66002382fd8008e0b6a002384e38008e03b2002380ee8008e090a0023823f8008e03f6002383b38008e0ec6002383ae8008e0ede002381ed8008e0f9a002382b88008e13be0023844d8008e0d2e002380208008e05ee002382028008e0aa2002385168008e0c62002380638008e013e002383c78008e17de002381ea8008e097e06868002c004c000b0b830002c133c000b04cd0002c132c000b04c90002c0824000b00230002c001400d707810035c1dfc00d7064d0035c1e2400d70a010035c191c00d70a1f0035c021400d701c10035c059400d701c30035c23f400d709150035c16bc00d704570035c17d400d705d10035c270c00d705bd0035c10bc00d7042b0035c104400d705bb0035c120400d704150035c145400d707fb0035c1d3c00d707e50035c172400d704190035c0ff400d70bf50035c011c00d708530035c16a400d706bd0035c078c00d7004f0035c12a400d705b50035c060c00d705c30035c229400d700210035c010c00d7006f03924013e0bea004f85c18013e0412004f83b28216a000b00230002c236c000b05c10002c004c000b00090002c2e0c000b04cf0002c1324000b0a8b0002c1044000b04150002c1d3c000b00290002c27ec000b09d50002c18cc000b0a270002c2764000b0a190002c22ec000b09010002c2c94000b09270002c2824000b05fb0002c16d4000b09c50002c072c000b016d0002c07ac000b052b0002c2c64000b01e10002c17d4000b05230002c10c4000b004f0002c2ed40009004f80048013e1516004f82088013e082a004f85c18013e099e004f85138013e0b6a004f82e08013e03c2004f82fa8013e0a46004f82168013e096e004f82d98013e0a26004f80098013e0e9e004f820c8013e17ea004f82fd8013e0992004f81048013e146a004f83b28013e0ebe004f83b68013e147e004f83a68013e07e6004f82cc8013e10b2004f80268013e009e006b844d801ae0cca06108002c0024000b01e10002c17d4000b05230002c10b4000b04190002c1754000b00130002c2e0c000b02090002c286c000b078f0002c0864000b02f70002c226c000b05b10002c0304000b06930002c0ff4000b09990002c0134000b00050035c1fc400d708550035c19c400d70bf30203400a60b5e0029820682bfa004700130011c2e0c004704cf0011c1334004704cb0011c1324004702090011c00a4004700230035c128400d700fd0035c128c00d7001f0035c01ac015b07810056c1dfc015b061d0056c1934015b07890056c0214015b039f0056c0e6c015b08fd0056c2454015b09190056c02b4017301f3005cc116c017300cf005cc151c0173078b005cc14ac017309cb005cc247c01730427005cc294401730a2d005cc252c017304c5005cc1304017306e3005cc25f4017302f7005cc27a401730a05005cc0ea4017305b1005cc156c01730be1005cc1aec01730945005cc16e401730751005cc014c05c500ad85c1802b6099e00ad8266802b600d600ad83c4802b6122a00ad847e802b6010a00ad83c0802b602ca00ad80e0802b60c8e00ad8326802b60efe00ad8009802b6004600ad800f802b6094600ad8014802b601fa00ad8250802b6040200ad846d802b601ae00ad820a802b60e9e00ad805c802b605ee00ad805680316019200c5852c80312019300130064c02c4019305510064c079c019301e10064c17d40193001f0064c128c019300fd0064c1284019302010064c2e0c019302090064c018c019300d50064c041401930aa50064c20940193080f0064c14e401930aef0064c1c2c019309f90064c0df4019303430064c1694128900c5800980316016200c5800f8031601ae00c5820a803160e9e00c580f38031603c200c582fa80316094600c58250803160b8200c585c180316041200c582ee8031614fe00c58542803160b7600c5829580316128a00c58062803260c5600c9821880326113e00c98216803260a2a00c98437803260ed600c981a7817b2018b00130062c02c4018b01f50062c0bdc018b01e10062c17d4018b001f0062c03f4018b04a10062c0804018b0b830062c0824018b03fd0062c2dbc018b0bb10062c124c0cd500b9820c802e603c200b982fa802e6002600b9800f802e6094600b9807e802e6094200b982e0802e6170600b98104802e60b6200b98329802e6128a00b98195802e6015e00b98295802e6150a00b98031802e6015200b98082802e607e600b98385802e60e1a00b98075802e6068200b981ba802e60fce00b98068802e60ada04508056c2e0c015b07810056c0e7c015b04cd0056c191c015b064d0056c1874015b077f0056c0784015b05f50056c004c015b001f0056c128c015b04cf0056c132c015b04c90056c0824015b02f70056c1014015b0a2d0056c1244015b04c10056c274c015b06e30056c25f4015b04270056c19ac015b03a90056c2a94015b06bb0056c2e6414fd006b8009801ae0012006b85c1801ae1516006b8208801ae082a006b83a7801ae0aca006b8035802b6019e00ad8063802b60ab600ad817b802b6080a00ad8516802b6092204268035c002400d70a8b0035c104400d704150035c1d3c00d705650035c106400d700230035c078400d705f50035c004c00d700290035c03f400d704a10035c170400d70b830035c082400d7006b0056c02c4015b00c50056c02e4015b05b10056c15b4015b09450056c226c015b03fd0056c14f4015b00ad0064c203c019301050064c0d0c0e15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4150035c1d3c00d704190035c2fd400d7001f0035c128c00d705650035c001400d709210035c01ac013f02f7004fc16c4013f0653004fc2a74013f0085004fc1474013f00f5004fc0504013f0bed05f7402160026008580318021601560bc88035c078400d705f50035c2e0c00d700130035c105400d7074f0035c106400d70bf50035c007c00d704a30035c074c00d702090035c28b400d70a1b0035c123400d704c30035c12fc00d704270035c19ac00d70b9b0035c2f6c00d70145028e4010603c2004182fa8010617060041800980106082a004183a7801060832004185fa80106003e004182518010600120041805b801060ada0041844d801060082006b8127801ae17e6006b85f6801ae0282) (ReplayFast.packedGroup 2 0x10600260041801180106003e0041825180106001200418545801060822004180e9801060b82004185c1801060082006b844d801ae0432006b852c801ae091a006b85cd82dc2008305c10020c002400830a8b0020c1044008300230020c010400d701e10035c17d400d70b830035c004c00d7))))
def a7 : List (Nat × Nat) := [(2,0x678218044020), (17,0x19e090017008804001f), (20,0x9e048008803c010), (32,0x6782400e005e018008804001f), (39,0x2aa02b80dc03e01e00e006002f01680a404000e), (66,0x6ee362955025e06e02f014007c02000f8038016004), (100,0x1c0cce611f06481c40c205e017808804001f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b8323801ae0c9a006b8002801ae037e006b82e0801ae150a0a82801ac2e0c006b0013001ac00c4006b0005001ac008c006b0781001ac055c006b001f001ac1dfc006b04cd001ac1934006b0647001ac035c006b0415001ac1d3c006b0419001ac2fd4006b05d5001ac128c006b0025001ac0bdc006b0159001ac133c006b0789001ac235c006b061d001ac06fc006b0209001ac101c006b0a81001ac1244006b04c7001ac1314006b09d3001ac2fcc006b05a3001ac281c006b0bdb001ac07ac006b01410541400c6004a0031817b800c60b62003185c1800c6099e00318264800c600460031850f800c60bea00318266800c60f12003180e1800c6000a003183c0800c602b2003180e0800c60c8e00318326800c60efe003182e0800c6002600318004800c60412003182e2800c614520031820b800c60822003181ff800c60e9e003182c3800c60c7a003184c1800c608f20031820c800c611320031829a800c60a2a00318240800c60ff2003182ea800c60bd20031828c800c617aa003185f5800c6080e00318061800c60fa20031806981cba004b0b830012c008c004b077f0012c0014004b07810012c055c004b068d0012c1334004b064d0012c191c004b06910012c0564004b04cf0012c1e24004b09130012c0e1c004b03890012c1874004b00130012c132c004b04c90012c0824004b04670012c28b4004b0a1b0012c1234004b04c30012c12fc004b09cf0012c2554004b04270012c1024004b066b0012c1a24004b01f90012c1a74004b002f0012c1bb4004b03b30012c0fc4004b00250018c007c006300d70018c0404006304150018c170c0063074f0018c16d4006304bb0018c045400630bdb0018c046c00630151039a400961706002583c0800960382002582678009609920025850f800960efe00258004800960412002582e2800961452002582db8009607fe0025823e8009609720025823c800960ec208148011c004c004700090011c2e0c00470a8b0011c1044004704150011c1d3c004705650011c008c004b00cf0012c031c004b055b0012c1014004b02f70012c1244004b042705164008e1706002382648008e0012002385458008e004a0023851a8008e0402002380098008e08220023820a8008e0e9e0023820c8008e0046003185fa800c6003e00318251800c60b8200318104800c6006a0031844d800c60ee2003182b6800c614b200318020800c605ee00318018801ae01aa006b8082801ae0192006b837e801ae0e1a006b819e82262006b0b83001ac1324006b0009001ac2a2c006b0025001ac28d4006b0023001ac0784006b05f5001ac004c006b0411001ac1054006b074f001ac1064006b0bf5001ac007c006b04a3001ac1754006b0565001ac0014006b01bf001ac0824006b0921001ac00d400d705b10035c194c00d709df0035c010400d700850035c03d400d7051d0035c1c1400d7094b0035c02a400d700d50035c041400d703150035c0c4c00d7005d0035c0f5c00d7070b0035c1c3400d707e70035c221400d705610035c024400d7044f0035c18c400d709990035c0cc400d700ef0035c0d0c00d703570035c109400d704c103344010607b20041805782662006b0201001ac0784006b05f5001ac2e0c006b0013001ac0024006b0a8b001ac1044006b0415001ac1d3c006b0419001ac2fd4006b001f001ac128c006b05c1001ac0824006b02f7001ac00c4006b0551001ac02c4006b00350020c018c008300d50020c0414008300c90020c2a94008307050020c14e4008306fd0020c19fc0083070d0020c240c008309f90020c01740083033d0020c1694133100358009800d60162003580f0800d60bea003585c1800d60832003585fa800d6003e00358251800d60412003582b5800d60a3a0035853e800d606260035801a8010601b20041843f801060a720041822f801060686004182e780106128a00bc8012c0024004b0a8b0012c1044004b04150012c1d3c004b05650012c004c004b0b830012c0094008300c70020c02dc0ab5002580098009600460025800f800960946002580048009615160025820880096082a002583a7800960832002585c1800960412002580128010604320041810b801060ada0041852c80106091a0041826180106097e0041817b801060282004185f2819aa004b00090012c2a2c004b00230012c0104004b04890012c16ec004b047b0012c16f4004b01e10012c17d4004b05230012c2e0c004b00130012c1044004b04150012c1d3c004b04190012c2fd4004b001f0012c1594004b00050012c1704004b04cf0012c0824004b04670012c226c004b09210012c01ac004b009f0012c0bdc004b05b10012c0094015b0a9d0056c02a4015b00d50056c1bf4015b03c90056c07b4015b099f0056c10b4015b015b0056c185c015b01710056c108c015b05830056c205c015b07e70056c025c1331009f80358027e03c2009f82fa8027e0012009f844d8027e1242009f85c18027e0026009f83a78027e0832009f85fa8027e003e009f82518027e037e009f82668027e0412009f82338027e145a009f850d8027e091a009f82618027e097e009f84e78027e0c42009f82138027e0cd6009f85ed8027e0282009f80a28027e0ad6009f84068027e0626009f85338027e0b66009f835b8027e03b2009f804f802b602be00ad80d581b22013f0931004fc230c013f08e1004fc1f04138d006b85c1801ae0026006b83a7801ae0832006b85fa801ae0946006b82ea801ae016e006b8329801ae004a006b80a0801ae17da006b85f9801ae17de006b82a88101a004b00090012c226c004b01e10012c17d4004b05230012c004c004b001f0012c128c004b074f0012c1594004b01d30012c06fc004b0b830012c133c004b04cd0012c132c004b04c90012c119c004b05dd0012c15ac004b05fd0012c072c004b01cf0012c29ec004b0a670012c16d4004b00250035c05f400d7042d0035c0fc400d7015b0035c185c00d706c90035c0e7400d705d90035c230c1291) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3184c1800c60a6a0031828a800c60902003183fc800c60bd20031828c800c6096600318275800c60b6a003182d9800c60dce003180f1800c60306003182db800c6008600318010800c60e4a0031803681d12004b00050012c008c004b0b830012c1e04004b01570012c0564004b04cd0012c191c004b064d0012c1dfc004b00130012c0824004b00250018c0bdc006305b10018c00c4006b04a3001ac007c006b00d7001ac1054006b074f001ac1064006b0565001ac2264006b0bf5001ac00d400d701f50035c159c00d70b150035c2fb400d7006b0042c0354010b0bf10042c2fa4010b0a050042c12fc0a61006b8009801ae0062006b800f801ae004a006b817b801ae1706006b8266801ae0046) (ReplayFast.packedGroup 2 0x318002800c60046003185c1800c60f02003180ab800c60efe00318012800c6114e00318267800c609920031850f800c60bea00318266800c60f12003180e1800c6070e003181c4800c6038200318323800c60c9a003182e0800c6002600318004800c6041200318233800c60b8a00318514800c6082e00318208800c607fe003182c3800c60c7a))))
def a8 : List (Nat × Nat) := [(17,0xcf048008804001f), (18,0x19e07002f008804001f), (24,0x19e05e017008804001f), (32,0x6b033981c40a204f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25846d80096010e002582bd800960df6002581e88009612a2002581b78009606e200258570814ca004700130011c0354004701050011c050415c9002183ad800860eb200218266800860992002181c980086071a002180ca800860b1209c68002c004c000b0b830002c133c000b04cd0002c1324000b02090002c119c000b00050010c008c004300250010c0784004305f50010c00c4004307810010c1dfc0043064d0010c1e2400430a010010c191c004301c10010c05640043038b0010c055c004303890010c0e1c004301c30010c245c004305af0010c115c004305bd0010c01b40043042f0010c10ac004304110010c16ec0043047b0010c1204004304150010c14540043074f0010c1fe4004304190010c1f94004305c90010c2fd40043004f0010c214c004309210010c00bc004304a90010c16a4004300550010c16d4004306e70010c078c004301830010c0aac004300430010c008400d707230035c01c40e4900318012800c603c2003182fa800c6004600318002800c60b8200318009800c60012003185c1800c6099e00318266800c6099200318104800c608ce00318545800c6005200318291800c60822003184fd800c613aa00318319800c6144e003184ec800c6143200318206800c608620031820a800c6039e003181f5800c60b66003182fd800c6147a00318289800c60e9e003182da800c6071e003181c3800c6085a0031820c800c60aca0031825b800c617ea00318018801ae05ee006b82b1801ae1136006b8349801ae1242006b802d801ae10ea006b82de801ae0d8e006b80eb801ae00d6008581ee8021602f2008582dd80216091208528035c12dc00d705130035c01a400d700210035c1c9400d7007b039d400c6170600318009800c6004a00318004800c6151600318208800c6082a003183a7800c60832003185fa800c6000a00318011800c6005200318264800c6099e003184ea800c60fba003184fd800c61432003184ec800c6117e003181d7800c6145e003182e0800c603c2003182fa800c60a4600318206800c6147a00318216800c6144e003182da800c6096e003182d9800c6086200318289800c60bf600318104800c614360031851a800c60eca003183af800c60eda0031851f800c607ae00318587800c610b2003184ef800c6069a089a8012c008c004b0b830012c133c004b04cd0012c1324004b00250018c280400630a1f02e8400960046002580048009617060025826780096099a0025826480096151600258014800960822002584ea800960c66002582e280096139a08288011c0014004700130011c2e0c004704cf0011c1334004704cb0011c1324004702090011c119c004700230012c1e04004b077f0012c1874004b064d0012c1e24004b06470012c287c004b01c10012c0564004b038b0012c055c004b03890012c0e1c004b08d70012c245c004b06910012c1a34004b006d0012c009400630a510018c07cc006300cf0018c1314006304c10018c168c006306e30018c2fcc006304270018c1a24006309e90018c2814006303a50018c229c00630a2d0018c1bb4006303f10018c0bdc0063055b0018c15940063074f0018c1d4c006304150018c105c006304010018c12a4006304b50018c0ffc006304130018c12f4006307610018c01140bfd0025801180096000a002585c1800960f02002581c58009602b20025826780096099a002583c480096122e002580368009602ae00258323800960c9a002583bf8009600260025810480096004a00318100800c6114e00318018801ae003e006b806b801ae01fa006b820a801ae0e9e006b82b2801ae00d6008582d88021600820085844c80216064e008580428027e107e009f804f802a6015200ad806a802b6154e00ad83f3802b608be00ad840b802b606c209e4804fc01ac013f0013004fc00c4013f001f004fc2e0c013f04cd004fc008c013f0647004fc1934013f0005004fc06fc013f05c1004fc2a141505008585c180216099e008582648021600460085850f80216000a008583c0802160716008580ac80216099a008583c480216122e0085803680216004a008580ab802160efe008584538021600620085800980216003e00858326802160c8e0085806b80216082a008583a7802160aca00858035802160b62008580208021611320085820c802160ca6008584ef80216010a009f81938027e0ada009f82ea8027e01fa009f82518027e0d1a009f82fa8027e0d22009f846b8027e070e009f81c48027e0c3a009f80e98027e037e009f82658027e08ce009f82038027e1502009f82628027e13a6009f82d18027e0dc6009f83448027e1046009f80f58027e074a009f83768027e1182009f85418027e07e2009f80318027e0d1e009f82da8027e104a009f84478027e03ba009f835e816ca010b03270042c004c010b00fd0042c007c010b04a30042c2e0c010b02090042c28b4010b04270042c17c4010b07f70042c196c0e15006b8009801ae004a006b8018801ae01fa006b800f801ae0946006b8002801ae0046006b85c1801ae0f02006b80ab801ae0efe006b8453801ae0402006b81c5801ae02b2006b8267801ae099a006b83c4801ae122e006b8036801ae0992006b850f801ae0bea006b8323801ae0c9a006b82e0801ae05ee006b8516801ae084e006b8552801ae0ad6006b852c801ae14fe006b8542801ae0b76006b82de801ae006a006b80358101200db09d10036c272c0f15006b8009801ae004a006b8058801ae000a006b8011801ae1706006b83c0801ae02ae006b8018801ae003e006b83bf801ae099a006b8326801ae0c8e006b806b801ae082a006b83a7801ae01fa006b8251801ae114e006b8100801ae099e006b8264801ae143e006b82fa801ae02b2006b80df801ae0412006b8103801ae1642006b8535801ae14ca006b832c801ae14e6006b83a3801ae0a660450801ac28b4006b0b83001ac0824006b04c5001ac1304006b0409001ac19ac006b00e7001ac11f4006b048b001ac1db40fb1) (ReplayFast.packedGroup 3 0x8fb0011c20ac00470bc30011c0814004706bb03a840086002600218002800860012002183ac800860eb6002180468008615ba002185c18008600420023801f8008e170a002385738008e138e0023856d8008e084e002382688008e000a002380098008e0012002383ac8008e0eb6002380468008e15ba0023830a8008e130e002385c18008e00420023801f8008e0836002385c28008e138e002380458008e13d6002383c28008e0746002384738008e099a002384728008e15be002385718008e0992002384718008e0d660023856d8008e14a2002385738008e084e0023801180096120e0025846f80096039e0025800b80096156e002585a880096099e0025836c8009603d2002580fd800961206))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d0011c008400470ac90011c261c004700090011c2b740047003f0011c106c00470bf50011c2b9c004708e50011c1854004704890011c007c004704a30011c17d4004704cf0011c1334004704cb0011c1324004702090011c131c004704c30011c12fc004708b70011c2ba40047077b0011c1b64004700630011c0504004705f70011c243c0047) (ReplayFast.packedGroup 0 0x4702070011c2e0c004700130011c0014004707590011c1d6c0047))))
def a9 : List (Nat × Nat) := [(2,0x33c044020), (16,0x57808804001f), (17,0x3c410c07f02f008804001f), (26,0x70307081c40dc03e01800b4052020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75b000bc0094002f003f000bc106c002f08e5000bc074c002f0369000bc0dac002f09ef000bc296c002f036d000bc133c002f04cd000bc132c002f04c9000bc0824002f0017000cc239c003306ef000cc2784003306d9000cc2b7c003309c7000cc181400330785000cc07a4003308b9000cc22c4003308b3000cc0374003308e3000cc2b6c003303ff000cc0e8c003300c7000cc1acc003308df000cc109c00330b51000cc120c003303c1000cc073c003304d1000cc0064005f077b0017c143c005f06ad0017c1024005f07750017c00bc006b063d001ac1aac006b0515001ac1afc006b0873001ac060c0ea5002f8002800be0602002f8004800be0026002f8509800be05ee002f82ba800be0e9e002f820a800be0822002f8531800be1706002f83ac800be0eb6002f8012800be007e002f8472800be1206002f8207800be0646002f8190800be099e002f8265800be0412002f8527800be0da2002f83a8800be02d2002f8242800be14d2002f839d800be1306002f820f800be01be05cc8010c0014004303690010c0dac004309ef0010c296c0043036d0010c0c84004300130010c2e0c004304cd0010c0824004300210017c1dfc005f06470017c00c4005f04a30017c007c005f002f001ac109c006b0bef001ac1244006b0493001ac1284006b00fd001ac2094006b0425001ac019c006b00d9001ac1e4c006b02c7001ac0a14006b00c7001ac02c4006b0b41001ac1f840225002f8009800be0042002f8018800be003e002f85c1800be099e002f8266800be0f12002f80e1800be0c9a002f83bf800be000a002f818f800be063a002f8190800be0202002f8017800d60d6e003583a7800d600ce0035820a800d60822003581ff800d60c7a00358244800d60a2a07228018c2e0c006304cf0018c1334006307890018c070c006307810018c0704006304c90018c287c006306470018c19340063077f0018c00140063031f0018c0c74006303210018c002400630a290018c0b04006302910018c0a1c006304790018c1454006304810018c1c8c0063005f038f40086000a002185098008605ee002182d88008606da002184ef8008606d2002181b58008613de0021818f8008606020021819080086002600218004800861706002185318008608220021820a800860e9e0021820c800860aca002182ea800860ab600218010800c6003e003185fa800c60d6e0031806c800c6005e0031811c800c617de00318248800c609260031824a800c60082003183c6800c6046e0031811a800c617e20bbe8017c0014005f03210017c2e0c005f00130017c1064005f0bf50017c0c7c005f001f0017c1adc005f01450017c018c005f04a30017c284c005f02f70017c1594005f055b0017c074c005f02090017c2fb4005f082f0017c19540e550021800980086000a002185098008605ee00218180800860012002185318008608220021820a800860e9e002182b2800860ab60021831d80086081a0021819180086063e002185c180086099a0021826480086041200218333800861462002185018008614920021854c8008614660021811480086045e00218116800860bf6002182428008608fe002183b3800860ed2002183ae800860e62002182a280086007a084e8002c004c000b00090002c2e0c000b04cf0002c1334000b04cb0002c1324000b02090002c0014004307590010c1d6c004309870010c0234004300870010c2b74004306150010c077c004300250010c236c0043003f0010c240c004308e50010c106c00430ae70010c0084005f0b5d0017c1914005f0a210017c2cbc005f0b8f0017c2c94005f06d90017c2b7c005f04270017c2714005f07850017c07cc005f03a70017c07a4005f08b70017c22cc005f0b3d0017c07bc005f08bb0017c0eac005f03b10017c2e14005f09370017c17d4005f0ac90017c1abc005f03fd0017c1224005f04a50017c0794005f06d70017c184c005f02f70017c1014005f0a1b0017c008c005f034d0017c186c005f09df0017c1d3c005f0b3f0017c1054005f058b0017c1044005f05870017c18f4005f09610017c030c005f077b0017c143c005f06ad0017c1024005f07750017c217c005f018303a94008e0b82002382228008e0c56002382998008e0df2002382188008e07f20023828a82042004300050010c004c004307590010c1d6c0043008d0010c2e0c004300090010c2b74004300250010c00fc00430ae70010c261c0043041b0010c0084004705f50011c0ff4004700230017c033c005f00c70017c0334005f04270017c184c005f0491020240096099e0025826680096031a002583dd80096116a07de8011c0084004705f50011c004c004700050011c0024004707590011c1d6c0047008d0011c2b74004709870011c2e0c0047003f0011c0ff40047041b0011c008c004b056d0012c15d4004b062b0012c1d3c004b040d0012c1054004b041102c34008e1706002380098008e000a002383ac8008e0eb6002380468008e0042002385648008e130e002380048008e15ba0023801f8008e0836002385fa8008e15ce0023846d8008e0c2a002382448008e003e002382518008e0bea002381048008e05ee0023801180096084e002582468009609220025824980096143600258202800960ef6002580588009601e2002584098009610fe0025842580096020a002580298009601860025805f800960ad6002582bd829e200470b830011c004c004700050011c1d640047075b0011c0234004700210011c2b24004709870011c002400470add0011c00fc0047041b0011c2fd400470ae70011c2394004705f50011c0ff4004708db0011c1854004704890011c007c004704a30011c022c004704cf0011c1334004704cb0011c1324004702090011c008c004b0a1b0012c2a94004b0ae90012c15ac004b057b0012c2bb4004b04c50012c1304004b00350012c2b7c004b01cf0012c111c004b04090012c1dec004b090f0012c122c004b06bb0012c217c004b02050012c1e64105d) (ReplayFast.packedGroup 3 0x1984c3800660eb2001981808006600120019820a80066082200198531800660eb60019801280066007e0019820d8006617ea0019818f80066003e0019835b80066028a0019806c8006600c600198251800660baa00198472800661206001980438006606da001984ef8006614b6001981b38006605f20019826780066099a0019826580066099200198104800660ad6001980e78006615ee0019831e800660dee00198416800660ea200198226800660a72001983c68006609220019856f800660b2e0019848780066040a06ba800bc004c002f0021000bc261c002f0b83000bc1d64002f0005000bc0c04002f0009000bc284c002f02f7000bc15d4002f074f000bc1054002f0411000bc298c002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13000bc0024002f0b83000bc0084002f0759000bc1d6c002f0987000bc15d4002f074f000bc1054002f0411000bc298c002f0025000bc00fc002f041b000bc1754002f0017000cc033c003300c7000cc109c0033049103c64005e000a001781908005e0026001785098005e05ee001780108005e0aea001783a78005e002e0019820b800661706) (ReplayFast.packedGroup 0 0xbc0014002f0a13000bc0bdc002f036d000bc277c002f0a5b000bc0c04002f))))
def a10 : List (Nat × Nat) := [(2,0x44020), (11,0x4001f), (17,0x55504e02000c205a02b014009804801d00b404401e009002800c004), (18,0x101063824410e047), (24,0x67824405c020)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ef0027c05a4009f01cb03654012e000a004b80178012e002e004b82308012e0832004b82ea8012e080e004b82358012e04a2004b84ef8012e049a004b83208012e0d2e004b82b28012e16360b58801ec004c007b0017001ec0024007b08cb001ec081c007b0411001ec1054007b09cf001ec1ec4007b0a75001ec2364007b093f02d9400c6000a0031800b800c600260031800c800c613220031834b800c608d600318230800c6042a00318312800c6081a00318208800c6082a003183a7800c60832003182ea800c6080e00318516800c6041a00318126800c604a200318333800c60c4600318018800f61242003d801e8012e084e004b85568012e092e004b83ca8012e1556004b82d98012e1462004b85018012e1562004b81028012e0066004b82dd8012e03d2004b802c8012e16c6004b808781c9a007b0005001ec005c007b0013001ec0064007b046b001ec1184007b0215001ec1894007b040d001ec199c007b0251001ec277c007b0991001ec1044007b0415001ec1d3c007b0565001ec1014007b055b001ec0934007b0503001ec0894007b04ad001ec0874007b0419001ec1754007b0407001ec074c007b0207001ec192c007b0035001ec13c4007b049b001ec0904007b05b3001ec00cc007b087d001ec0504007b0149001ec1c54007b002b001ec108c007b03df001ec0e8c007b009b001ec04d4007b08bd001ec218c007b0729001ec07c4007b0069001ec261407b900358009800d6005e00358208800d6082a003583a7800d60832003582ea800d6080e003584ef800d6132200358325800d6040e00358311800d6080a003582d8800d60aa2003582b2800d6146200358501800d6169e003582dd800d613c2003584d5800d6150e00358529800d6008200358088800d610f600358318800d6108600358098800d606ba03de8018c0014006300210018c004c006300170018c11ac006304610018c0854006306250018c1034006306670018c2644006306970018c1014006305b10018c1044006304150018c1d3c006304190018c1754006304070018c28b4006305510018c08340063024d0018c0944006303fd0018c00c4006b0427001ac2744006b0ab3001ac125c006b07c3001ac2aac006b0241001ac28c4006b0a03001ac080c006b09e1001ac009c006b004b001ac16ec006b0041001ac1c5c006b010d05b1400c6000a00318017800c600260031800b800c608d600318230800c6042a00318312800c6081a00318333800c604a2003184ef800c6132200318208800c6082a003183a7800c60aca00318202800c60ab6003182d8800c60832003182ea800c6080e003182a8800c6049a00318103800c60c9600318018800d6128a0035801a800f609ae003d827a800f609de003d8518800f60b76003d84f0800f614a6003d84d5800f6150e003d8020800f60222003d843d800f60c62003d8444800f60262003d829d80f7a006b0005001ac004c006b0017001ac00bc006b0461001ac1d3c006b0419001ac1754006b0407001ac11ac006b024d001ac0944006b09df001ac2644006b064b001ac081c006b0215001ac1894006b040d001ac199c006b0565001ac1014006b055b001ac16c4006b0551001ac140c006b0225001ac2924006b0a99001ac16cc006b0241001ac009c006b087d001ac0504006b0147001ac052c006b014f001ac1c54006b09ad001ac073c006b0a6f001ac2954006b053b001ac2784006b086b001ac0104006b03410432400c6000a00318017800c600260031800b800c608c200318208800c6082a003183a7800c60832003182ea800c6080e00318235800c6049a00318128800c613be003184c8800c60c9600318103800c6042a00318312800c6081a00318333800c60aca00318202800c60ab6003182d8800c60a0600318112800c6113200318465800c6010200318018800d609ae0035827a800d609de00358518800d60b760035858d800d6150e00358529800d6135600358088800d611120035843d818c2006300050018c005c006300130018c0024006304610018c1d3c006304190018c1754006304070018c11ac0063024d0018c0944006309df0018c26440063064b0018c081c006302150018c18940063040d0018c199c006305650018c10140063055b0018c140c006302250018c292400630a990018c16cc006302410018c009c0063087d0018c0504006301470018c053c006307150018c26b4006301cf0018c00dc006304d50018c2bf4083d002f827f80012004304fd00024006609f60004800bc13e400090013827480012001301d50002c2e0c000b02090002c1324000b04cd0002c133c000b00090002c004c000b0005000bc0c84002f0301000bc0c7c002f0369000bc0dac002f036d000bc18ec002f0a13000bc296c002f09ef000bc1034002f02f7000bc005c003300190010c1d640043075b0010c261c004305750010c021c0043074f0010c1054004304110010c298c004304290010c0094004306450010c288400430b8f0010c2c940043003f0010c109c004304230010c07cc004309c90010c23940043041b0010c1e14004300dd0010c1b64004305b90010c2e14004308b70010c14e4004304170010c278400430b3d0010c0364004304a50010c12840e110019800b80066000a0019818f80066063a00198190800660012001985c180066099e001982668006609920019800c800860f02002183bf800860c5a0021830e800860c9a002183c480086140200218323800860062002180e080086051a002180e1800860cc2002185a5800860536002181408008605320021828a800860e46002182408008600be071e800cc005c00330005000cc0c8c0033031f000cc0c8400330009000cc2e0c003304cf000cc132400330227000cc27ec003309d5000cc18cc00330a27000cc276400330a19000cc073c003303eb000cc08b40033022f000cc0884003301cb000cc13b400330513000cc1cec0033007d000cc152c0033021b000cc05b40033016b000cc22ec1389) (ReplayFast.packedGroup 4 0x3c0014000f002f0003c005c000f00130003c1184000f046b0003c0834000f03fd0003c1044000f04150003c1d3c000f04190003c1754000f04070003c0944000f09df0003c0934000f09910003c00c4000f06410003c0784000f06970003c1594000f04050003c156c000f05b10003c28b4000f05030003c0894000f02070003c00f4000f09cf0003c285c000f09b90003c16ec000f023b0003c001c009f085b0027c011c009f01450027c219c009f05970027c0814009f004b0027c16cc009f08d10027c013c00bf049d002fc1aec00bf04d7002fc27d400bf0683002fc2f940cd5004f80048013e0402004f847c8013e122a004f84e38013e0c52004f849f8013e124a004f80988013e034e041e8025c005c009705770025c04cc009703df0025c04740c61003d8017800f6002e003d84ef800f60c82003d82a8800f60aca003d84f0800f600820b588003c0014000f00130003c0024000f01df0003c081c000f04610003c11ac000f020d0003c0ff4000f04110003c1054000f074f0003c1064000f05d50003c101c000f02510003c277c000f024d0003c2644000f00310003c1904000f01e10003c1a5c000f05650003c1014000f055b0003c16c4000f0a2d0003c140c000f02250003c12b4000f021d0003c2264000f00810003c012c000f09b90003c00f4000f023b0003c15fc000f04630003c216c000f00470003c001c009f00650027c2294009f))
def a11 : List (Nat × Nat) := [(2,0x20), (3,0x5d12aa04001c00cf04802180fe01f), (4,0xa1), (9,0x3f), (11,0x81), (12,0x3d), (16,0x39), (23,0x31), (24,0x2e895502000e0067824005c01f), (26,0xba2100070033c17c0af03f81c80c806002f00b801c00b), (30,0x3819ac0ce655407f03c01c0072032013c05e00e), (37,0x3a11c0cddc6c50bf01fc0f6077037019009e03b)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7150024c072c00930049002fc27bc00bf0ab7002fc010400bf03d7002fc27f400bf07e7002fc113c00bf00e5002fc024400bf035f01984012600420049800b801260012004981bd8012606ea004980248017e0e32005f82de8017e03da005f80ad8185a009f00130027c005c009f002f0027c1064009f06530027c16c4009f05650027c252c009f09e30027c0104009f004f002fc051400bf014f002fc0fcc00bf0aa903824013e002e004f80098013e03c2004f85e68013e0e56004f84018013e13ba004f808b8013e109a09ee8025c005c0097002f0025c004c009700090025c0784009705f50025c0ff4009708db0025c033c0097001f0025c1044009704150025c1d3c009704250025c2f0c009701410025c05140097014f0025c22a4009703f30025c16d4009700470025c0c2c009705bd0025c1c54009701cf0025c012c009f05bb0027c23b4009f0b270027c1b34009f01a10027c059c009f01a50027c2d4c1389004b80098012e005e004b800b8012e03c2004b82fa8012e0832004b85918012e156e004b80208204a005700050015c00bc005700130015c0064005700170015c0084005700cf0015c1304005704c50015c131c005704910015c12b40057046b0015c0784005705f50015c148c0057042d0015c140c005704310015c1044005704150015c1d3c005704190015c2fd40057001f0015c132c005704670015c1184005702f70015c02dc00570a2d0015c19ac00570aa50015c102400570bc30015c05140057014f0015c0544005701530015c2094005703d70015c00c40057089b0015c00ac009709210025c0174009703130025c1c54009701cb0025c00cc009709df0025c0e0c009703850025c1dcc0097058f0025c1c6c009707350025c03bc0097033d04cc400ce005e00338009800ce00420033800b800ce0012003381f9800ce0c7e00338318800ce0b7a003381bd800ce06ea003380ad800ce0e32003380f68185a006300130018c0c6400630317038a400ae000a002b800b800ae005e002b8009800ae0012002b846d800ae029e002b81eb800ae003e002b80a2800ae07e6002b80a9800ae019e002b80f0800ae0bea002b8208800ae082a002b8235800ae10a2002b81fe800ae008e002b8454800ae0616002b82de800ae0b6a002b838a800ae039e002b8015800c60b7600318476800c6164e00318366800c60342003180b3800c6034a003185a982712005700170015c0784005705f50015c077c005705f90015c255c005709df03184009e000a0027800b8009e0032002780178009e099a002782658009e0992002782338009e08220027820a8009e0e9e0027820c8009e0baa002784c88009e08c2002782358009e0b8a002785188009e1406002784e68009e0c46002785078009e14920027854c8009e0bce002783598009e0b76002783468009e0b66002783bb8009e0b6a002780ec8009e03ba002780088009e080e002782028009e04a2002781268009e0aa2002785168009e0b6200278013800ae084e002b85f7800ae091a002b8249800ae092a002b8020800ae0cd6002b8344800ae16c6002b8078800ae0dd6002b8084800ae0e3a002b802180f72004f00170013c00bc004f00130013c277c004f05b10013c28b4004f05650013c081c004f064b0013c21f4004f01470013c0524004f014f0013c26ac004f04c30013c12fc004f04090013c19ac004f080b0013c20ec004f002b01ef40046099a001182648004615260ba88003c0014000f002f0003c004c000f00190003c0024000f04110003c1054000f074f0003c1064000f05d50003c1594000f09910003c1184000f046b0003c12b4000f05030003c297c000f04070003c0874000f02250003c1014000f02150003c0944000f024d0003c0834000f0a2d0003c156c000f089b0003c277c000f06970003c00c4000f00070008c2484002300110013c109c004f09d10013c272c004f0aad0013c2acc004f05b30013c0904004f00330013c21c4004f005b0013c018c004f00790013c1c54004f073b0013c1c9c004f01cb0013c00ac004f00690013c0814004f04230013c0f74004f06b10013c0e94004f05170013c05a40dd10011800280046005e0011800b800460026001182308004608d60011810680046000e001184908004608220011820a800460e9e0011820c800460baa001182038004604a2001184ef80046049a001184c880046006200118320800460d2e001182b280046080a001182ad800460b6200118516800460a060011811280046095a0011810e80046040e0011801e80046142e001182dd8004600aa001183fa8004600ca00118033800460156001180a2800460b2e00118395800460096001182d980046004e00118231800460a0a0011811d800460022004f826b8013a002300190008c00bc0023090d0008c25140023098b0008c004400bf03dd002fc010c0e45004f80028013e0042004f80178013e08c2004f82358013e0476004f81288013e13be004f82b28013e080a004f82ad8013e0b62004f81268013e095a004f810e8013e0832004f82ea8013e080e004f844c8013e006e004f819c8013e0676004f83a18013e102a004f80ec8013e008a004f81ee8013e0482004f80b78013e030606e6801bc1594006f087b001bc18c4006f0131001bc175c10310027800b8009e0026002784e78009e1322002785058009e13ea0027854d8009e17ca066a8003c0014000f002f0003c0084000f00130003c00c4000f09910003c1a5c000f046b0003c1184000f02510003c277c000f04110003c1054000f074f0003c1594000f04050003c156c000f04190003c1754000f04070003c28b4000f020d0003c0934000f05030003c0894000f04ad0003c0874000f03fd0003c001c004f04270013c2744004f09cb0013c2ab4004f0ab30013c16cc004f02410013c21c4004f004d0013c009c006f0063001bc01d4006f0715001bc265c006f0717001bc073c006f00370027c0f74009f02030027c107c009f09850027c0ea40d61) (ReplayFast.packedGroup 3 0x49800980126002e004980178012603c2004982fa8012607fa0049846d8012607e60049842880126061e004982d0827ba005700050015c004c005700170015c00bc005705c10015c11ac00570a8b0015c001c005704c10015c1314005704c70015c1244005704ad0015c009c005701e10015c17d4005705230015c10b4005705030015c10c4005709910015c1044005704150015c1d3c005704190015c2fd40057001f0015c132c005704670015c033c0057002b0024c16c4009306530024c15b40093089b0024c013c009304090024c10940093004b0024c2f0c009301bf0024c2484009301410024c05140093014b0024c053c009301510024c149c009307050024c0c540093005d0024c0c4c0093))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b800f800ae0aca002b8248800ae098e002b8262800ae0982002b801580126084e0049812c8012616e2004985f980126137e0049812e8012604be004984a5801260f5e004985f080126009600498085801260222004980248013e1242004f818a8013e00ba004f83f38013e0e9209ee8025c005c0097002f0025c1c2c009706750025c0df413dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2b800b800ae005e002b8009800ae08d6002b8545800ae0b82002b8003800ae004e002b80f0800ae0bea002b84c8800ae0822002b820a800ae0e9e002b820c800ae17ea) (ReplayFast.packedGroup 0 0xae000a))))))
def a12 : List (Nat × Nat) := [(3,0xba25a8080033c12001f), (8,0x80838419e0af), (19,0xba2101067824005c01f), (21,0xe1067824004401f), (24,0x11e02f007c02600e), (25,0x3a11c0cba217809702e013209604381e40dc06a03200bc01c00b), (27,0xe8470337719cc29c0c803f81ec0ee06402f014009e00e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f0020c2644008300310020c1044008304150020c1d3c008304610020c12b4008305c10020c140c00830a5f0020c1014008305b10020c001c00830b310020c1064008305d50020c101c00830a1b0020c0104009306530024c277c009305650024c156c0093056d0024c00dc00930b330024c1df4009305bb0024c007c009300490025c17d40097046b0025c153c0097003d0025c2cb40097062b0025c0774009700530025c0154009704310025c10b4009705b30025c1934009706490025c135c009705bd0025c294c00970a870025c26ac009702050025c042c009701090025c24d40097088b0025c0fb4009701bf0025c0cac0097044303cf400c6001200318002800c608c200318256800c60b8200318281800c614be00318202800c60b6200318003800c61662003184c8800c6006e0031800f800c60b0e0031831e800c6081a00318326800c609ae0031855a800c60062004b820c8012e0baa004b83298012e0ada004b82038012e0c56003d801e8012e064e004b819582662006300050018c0024006300130018c00bc006300170018c00dc006304ad0018c001c006305030018c18f40063064d0018c135c00630ab50018c2704006305870018c1034006305c10018c260c00630b310018c297c006309910018c007c006300490018c17d40063077d0018c11840063074f0018c1054006303ff0018c00c4009702f50025c153c0097027b0025c14c4009705b90025c18ac0097059f0025c25dc0097004b002fc042c00bf0155002fc1c2c00bf0933002fc03cc123d00318009800c6002e0031800c800c6005e00318002800c6001200318003800c60b8200318256800c6130600318324800c60e9e0031820a800c60826003183be800c607fe00318281800c614be003184c8800c60c7a00318326800c609ae0031855a800c614a20031801b800c6138200318346800c609be00318231800c60b0e00318206800c616620031800f800c60092003182fa800c60c3a00318316800c60062005f83158017e12ee005f80258017e00ce005f80a28017e1242005f80aa8017e1006005f802a8017e1266005f83528017e040a005f80e18017e0e46005f82ef8017e0086005f80fe8017e0802005f80b48017e0d8a005f83658017e0daa005f83768017e033a005f80d18017e02de005f84e28017e0d12005f83bb8017e034e07bc8018c00140063002f0018c004c00630a510018c11840063034d0018c00c400bf09df05484012e0012004b800c8012e0026004b83168012e0c3a004b84748012e0d4a004b80e08012e0c92004b83a78012e082a004b82098012e0efa004b81ff8012e0d1a004b83268012e09be004b82318012e0bea004b81fe8012e12ee004b80238012e00ca004b803c8012e0bfe004b82008012e02d2004b83678012e0daa004b80e78012e11a2004b80f18012e0ea2004b802981cea006f0005001bc0024006f0013001bc0064006f002f001bc0124006f0007001bc1df4006f061d001bc18b4006f05c1001bc2644006f0461001bc11ac006f04ad001bc140c006f002b001bc1d3c006f0419001bc1594006f05d5001bc193c006f05c5001bc1334006f04d7001bc141c006f0411001bc0ffc006f0a5f001bc28a4006f0ab5001bc0bb4006f0983001bc1014006f0407001bc2654006f0273001bc0bbc006f02eb001bc153c006f0a51001bc16c4006f05e9001bc277c006f0a53001bc2a1c006f09ab001bc0104006f00370025c0444009701090025c05540097087b0025c1a94009706310025c070c07e90049800280126000e004982e080126095a004982818012609e6004984c4801260c8e0432801bc0024006f0005001bc004c006f002f001bc2644006f0503001bc001c006f002b001bc1d3c006f0419001bc2cc4006f0b3d001bc081c006f0461001bc12b4006f05c1001bc297c006f0405001bc16c4006f05d5001bc101c006f0a1b001bc0104006f0653001bc277c006f0565001bc156c006f077d001bc1874006f062d001bc18f4006f0983001bc2624006f08e9001bc1924006f05c5001bc0b84006f02eb001bc1a94006f0413001bc294c006f0a87001bc058c006f09ab001bc0444006d002b820a800ae082e002b8208800ae1312063c8003c0014000f00170003c00bc000f00130003c1704000f09910003c1184000f046b0003c12b4000f05030003c2a2c000f04110003c1054000f074f0003c1064000f05650003c1754000f00070015c119c005700270015c07840057001f0015c2fd4005705f50015c148c005704310015c10b40057002b0024c101c009304050024c0854009302510024c0934009305510024c28b4009305b10024c156c0093089b0024c277c009300490025c109c00970bef0025c124c009704950025c0104009702550025c094c00970be30025c013c009701050025c042c0097012b0025c012c00bf0921002fc017400bf0313002fc00cc00bf01cb038a4013e005e004f800b8013e0aa2004f84fc8013e0e16004f81be818c2009700130025c005c0097002f0025c0784009705f50025c0ff4009708db0025c0fcc009708510025c0c3c009705a1031840126000a00498017801260026004982358012608c2004981288012613be004984c88012608220049820a801260e9e004982b280126080a004982ad801260b6200498126801260832004982ea80126080e004980138012603c2004982fa8012617ea0049800f801260996004982648012608ce004980e980126040e0049801e8012604020049826180126097e004985cd8012617da004981298012604aa004980a28012602a2004980a98012607e6004983828012610e2004982d9801260092004b84908012e00ba004b81898012e0066004b80e581c52009300050024c00bc009300130024c07740093046b0024c1184009302510024c277c0093024d0024c0784009305f50024c236c009303fd0024c2344009309350024c21440093004d0024c1af4009302050024c18c4009302410024c060c0093037d0024c1e7407b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2782358009e0a06002785318009e0442002781198009e08220027830f8009e1376002784e98009e13e60027820a8009e004e00318248800c6098e00318262800c6046e003183a7800c6003e0031837a800c60472003184bd800c6028a0031806782f6a000f00050003c12b4000f05030003c1704000f00070018c00c4006f04cd001bc1934006f06470219400c6000a00318004800c600260031801b800c6000e003183be800c60c5a003184c8800c608d600318598800c6006200418208801060b760041820a801060e9e0041820c8010616660041802080126155a0049855980126156a004982d9801260eee004982da8012600a606628020c0024008300050020c005c008300130020c00640083) (ReplayFast.packedGroup 2 0x2b8002800ae004e002b8003800ae06da002b84ef800ae08c2002b8281800ae0056003183a7800c60832003182ea800c60f1a00318002800c6006200378266800de0022064e8018c29b4006309bb01484009e000a002780048009e005e0027800b8009e0026002780038009e0602002784c88009e08c2))))
def a13 : List (Nat × Nat) := [(3,0x33c04401f), (19,0x33c12001f), (21,0x33c05c01f), (30,0x1c0cd606732aa03f81e00e0039013c05e00e), (39,0xe847030b804040fc07103701900a002b)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e7001bc0264006f0631001bc18a4006f07f7001bc2c0c143500318003800c6001200318208800c60b8a00318311800c6139a00318465800c61212003184c8800c6119200318467800c60d9a0031846f800c609aa0031826f800c611c600318494800c60bce003184e3800c6160a003181dc800c613a207c28015c001c005703290015c1704005700810015c01fc005703fd0015c108c005705c90015c18ac005703cb042b4009e0012002780178009e000e002784c88009e08220027820a8009e0e9e002785e38009e080a0027820c8009e0ca6002784ef8009e0baa002782038009e0b62002784818009e1332002781938009e0aca002782e28009e0c46002784658009e1212002780cb8009e1272002785678009e0b5e0027815c8009e160e002785808009e166e002781588009e03d6002780c78009e138e002783138009e125a002783fb8009e0b52002780a782a3a004b00050012c001c004b08cb0012c0744004b05870012c2a2c004b0a370012c115c004b046d0012c1354004b09d50012c18cc004b0b1302154007e000e001f80028007e03ea001f84dd8007e14ae001f85158007e003e0025823880096095e002582168148a003f0007000fc0014003f01f5000fc26ec003f0a2b000fc297c003f0431000fc11b40a45000780028001e0012000782818001e08c2000780038007e0eb2001f83ad8007e003e002580138009614260025817b800960062002584c3800960aea0025806e800960e9e0025820a8009608220025831e8009612d20025801580096004a0037801f800de11d2003785c9800de115e003783f182712006300050018c0024006300270018c007c006300070018c1d6c006307590018c1184006305030018c0a4c006302d90018c25a40063002b0018c0094006300b50018c23a400630b930018c22bc006307e304e24009e00120027800f8009e000e002783ad8009e0eb2002782e08009e004e00318265800c6099a00318012800c6007e00318472800c6008200318018800de006e0049857b8012611f60ade8020c0014008300090020c007c008300070020c1d6c008307590020c009c008300250020c00fc008308e50020c1334008304cb0020c1184008305030020c006c0083060b0020c2b7c0083074f0020c23ec008304150020c2bdc00830411031e4009e000a002782e08009e000e002783ad8009e0eb2002782308009e0082002784c38009e0116002780438009e0062002780158009e004e004980c6801260326004980ca801260836004984e280126138e004980f78012603f60af08013c0014004f00170013c004c004f00410013c001c004f04610013c1704004f00310013c00ac004f04050013c15d4004f074f0013c1054004f04110013c161c004f040d0013c1d64004f075b0013c0234004f00270024c0784009305f50024c007c009306150024c293c009300370024c0ff40093050d0024c141c0093062b0024c104c0093056d0024c158c009302790024c167c16d90041800280106000e004183ad801060eb200418230801060a060041800d80106005600418130801060c7a0041820880106082a004183a780106134e0041804782aea005700090015c007c005700070015c1d6c005707590015c25a4005703e90015c27140057002b0020c063400830ad50020c0eb415a5002b8004800ae000e002b83ac800ae12d2002b81f4800ae138a002b800f800ae11d2002b8467800ae15ee002b826f800ae0fb6002b8457800ae0f0a002b84d2800ae076e002b81da81482004f00090013c1704004f001f0013c001c004f075b0013c1d64004f00270015c02340057008b0015c2b24005704f30015c00c40057002b0020c00dc008307bb0020c0634118900378002800de001200378003800de08c200378202800de0aea003783a7800de082a00378208800de0b0e00378206800de0b8200378018800de0eb2003783ad800de010e00378046800de130e0037800f800de11d2003783ed800de0836003782b6800de15c600378315800de0322003781fe800de084605a68018c0014006300070018c1d640063075b0018c0234006305030018c18f4006304310018c1044006304150018c1d3c006305750018c2b1c0063061b0018c0bdc006308db0018c18ac00630ac501e3400ae0012002b800f800ae09e6002b8003800ae0eb6002b83ac800ae12d2002b81f4800ae138a002b84ae800ae118a002b83dd800ae11ce0ade8013c0014004f00070013c1d6c004f07590013c140c004f00b30013c009c005702610015c18f4005704110015c10540057074f0015c269c0057008f055d4009e000a002780048009e003e002782798009e08c20027800d8009e000e002783ad8009e0eb2002782358009e12d2002781f48009e138a00278013800ae03ee002b8047800ae15a2002b8462800ae0f7607848013c0014004f00090013c007c004f04f30013c001c004f075b0013c1d64004f04610013c26cc004f095d0013c23140f75001f80028007e000e001f82358007e003e002781808009e1426002781188009e14c60027817b8009e0822002782ba8009e0e9e0414800fc0014003f0007000fc1d6c003f0759000fc11ac003f001f0013c023415b9001f80028007e08d6001f85458007e0822001f820a8007e0e9e001f80038007e0426001f80418007e037e0aba8003c0014000f04ad0003c140c000f0007000fc18ec003f0027000fc007c005704cd0015c19340057064702d54007e000a001f80048007e0026001f800c8007e002e001f80178007e000e001f84c88007e0056001f800f800c60dea00318085800c600ce00318013800c60efa003181b6800c613be003181b4800c606d6003184f7800c608c200318256800c61662003184f0800c601fa00318018800de0f1a00378144800de058e0037820e800de0baa00378324800de106a003783e9800de0b3e0037815f800de068e003784fe800de01d203fa8018c0014006300070018c18ec006304ad0018c140c006309bb0018c295c0b55) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5d50013c101c004f03270013c194c004f05650013c188c004f01d10013c2644004f046d0013c2f1c004f00270015c00ac00630031001bc2714006f041f001bc0a0c006f0695001bc000c006f00370025c118c009704d70025c13dc009704ef0025c28c40097094d0025c15fc009702b10025c2d8c009700e90025c041c009707ed0025c2054009701ed0025c170c009701690362400de080a003783a7800de083200378329800de13be003782ea800de080e003782d8800de1206003784cc800de0aca00378524800de0082003782d9800de006e054e8024c275412710041824b80106123607b6801bc005c006f002f001bc0c9c006f0991001bc19bc006f064b001bc2014006f014b001bc053c006f) (ReplayFast.packedGroup 2 0x13c001c004f00250013c1044004f05c50013c0124004f00290013c0014004f00070013c005c004f00090013c1704004f001f0013c1014004f05b10013c240c004f00250013c1044004f04150013c1d3c004f09990013c0ca4004f04190013c15b4004f05c50013c0124004f05c90013c0ff4004f))))
def a14 : List (Nat × Nat) := [(3,0x1f), (15,0x5a8080038419e090), (18,0x174019e0c804e824010c022), (19,0x100067832013a090043018005c022), (32,0x4001fe0d706782c015e086), (36,0xcf057827c13a086)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x130001c005c0007002f0001c11bc000704110001c10540007074f0001c1064000705d50001c101c000709910001c2f1c000705650001c1014000705b10001c0074000709090001c232c000708990001c0c9c000700030015c18cc00570b730015c233400570b450015c237c0057054f0015c07740057066f053b4000e000a000380038000e002e000380178000e08de000382028000e08220003820a8000e0e9e0003820c8000e0ca6000384ef8000e0baa000382038000e1322000382d88000e1132000381938000e0c82000385168000e0aa2000382b68000e178e000382b28000e003a000382368000e03c2000382fa8000e0506000382e48000e07fa000380408000e0006002b8015800b6138a002d820f800b6005a00318556800c61566003182d4800c60eee00318156800c610e200318026800c600ca00318085800c6006200378158800de13fa003780fc800de01d200378072800de0b7a00378204800de0a22003780dc800de033e06da8018c285c00630b430018c1a34006305bd0018c2294006304e10018c145c00630169036a400b6000e002d8009800b6002e002d8202800b60822002d820a800b60e9e002d820c800b60ca6002d84ef800b60baa002d8203800b61322002d82d8800b61132002d8193800b60c82002d8516800b60aca002d80f0800b60bea002d815c800b6007a002d8337800b6142e002d85a1800b60b76002d82de800b610b6002d8055800b6028a002d840e8165a005700090015c001c0057002f0015c005c005704050015c1044005704150015c1d3c005704190015c194c005709df0015c1754005704070015c2644005705b10015c2264005703270015c1904005708cb0015c1544005701e10015c17d4005708c90015c233c00570afd0015c256c005709850015c137c0057049f0015c1374005705a90015c0aa4005705bb0015c1e44005708710015c01940057010b0015c204c00570a1b0015c282c00570b430015c07e40057081502de40096000a00258003800960012002582e080096003e0025823780096080a002582d88009613220025801380096003a002582368009603c2002582fa8009603a2002582c380096146e002585128009608ae00258012800ae1306002b8206800ae08ca002b826a800ae148a002b826d800ae13aa002b8319800ae16e6002b8466800ae0d42002b80f3800ae155e002b84bd800ae0396002b80b6800ae138a002b8016800ae0c56002b81fe800ae005600318018800de0832003782ea800de0ca60037801e8101a0063002f0018c004c006300090018c1ddc006301e10018c1d44006307530018c21640063004d0018c01d4006307ef0018c2c5c006301c10018c05a4006309850018c1b4c006306c50018c069c006301a30344400ae03c2002b82fa800ae07fa002b84c8800ae003a002b8015800c60a760031831b82512005b034b0016c15b4005b063701fd400ae005e002b8009800ae0012002b83a9800ae0ea2002b80f0800ae0bea002b81fe800ae0cee002b842c800ae009a002b8030800ae00ea002b835a800ae162e002b80e1800ae02d206ce8013c001c004f00050013c009c0057046f0015c00a400570a8b0015c2864005704d90015c17140821002780038009e0b820027800f8009e004e002b8015800b60052002d811f800b609b20a188015c001c005700170015c079c005704050015c16c4005701d10015c26440057002b0016c1044005b04150016c1714005b074f0016c0124005b04190016c1594005b09450016c2f1c005b02af0016c083c005b02650016c0acc005b05c90016c1754005b06950016c0ff4005b04070016c00c4005b00370016c2924005b0a990016c00b4008305a90020c16d4008303a30020c01040097041f0025c153c009700930025c032c00970bc10025c21f40097014b03f3400de000e0037800b800de0822003782e2800de13220037826b800de09de00378518800de129a003785e2800de0002003785b1800de020606b48016c001c005b002f0016c1044005b04150016c1d3c005b05650016c1014005b04230016c2714005b04190016c1754005b04070016c2644005b02650016c1724005b06950016c0acc005b09df0016c0abc005b0bc70016c1714005b0a490016c2a64005b05a90016c16d4005b002d001bc125c006f06f1001bc28c4006f094d001bc18a4006f0001033c400b6002e002d8010800b60026002d8016800de0832003782ea800de080e003782b2800de080a003782a7800de178200378337800de10fa0037808f800de028e003780a5800de0e2e003783f3800de00a20037804a818c2006300070018c00bc006300130018c1044006304150018c1d3c006304190018c1754006304070018c083c006302650018c1724006303fd0018c2644006306950018c0acc006309df0018c0abc00630bc70018c1594006305c50018c1014006300a30018c0284006300a50018c19dc0063053b0018c0224006306370018c0f7c006306310018c07ec00630031001bc135c006f04ef001bc2f14006f07b7001bc0ac4006f06b5001bc2b040a9d00318003800c6005e0031800b800c608220031820a800c60e9e0031820c800c60baa00318203800c60566003184ef800c61322003185e3800c60aca00318524800c60082003182d4800c60a9e00318402800c60cf2003180a5800c6029e003182dd800c611220031850b8286a005700050015c001c005700090015c005c0057046d0015c1014005705b10015c0744005705c10015c2644005705870015c28dc00570a250015c115c005709830015c103400570a450015c136c005709d50015c18cc00570b730015c2334005704d90015c1a84005702ed0015c0b94005702f10015c17d4005704170015c0bbc005702eb0015c09cc005702e70015c05b40057074f0015c277c0057062b0015c1064005705650015c2514005706950015c0ff4005705d50015c19bc00570b610015c108c005704070015c052c0057014f0015c14ec005706430015c0d040f4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7000ac00bc002b0017000ac0084002b0013000ac11bc002b0405000ac1044002b0415000ac1d3c002b0419000ac194c002b09df000ac1754002b0407000ac2644002b05b1000ac2514002b032b000ac1904002b0551000ac15b4002b0bc7000ac0074002b01e1000ac17d4002b05c9000ac0ff4002b00150015c0ac40057003d0015c2ab400570ab30015c16a4005702ad0015c21a4005708710015c0134005706310015c0184005700750015c042c005709fd0015c1c2c005703730015c0d1c005707170015c0c0c0d69001580098005613220015800e8005603c2001582fa80056142e001584ff800560b76001582de80056002a002b842d800ae0002002b803081ad2000700050001c00240007) (ReplayFast.packedGroup 2 0x380028000e000e000380048000e005e0003800b8000e004e000382e08000e003e000384c88000e08de0003800e8000e080a000380128000e08220003820a8000e0e9e000382b28000e0006001580f380056002a002b8513800ae13b2002b85b9800ae0b6a002b82d9800ae16d6054e800ac0014002b))))
def a15 : List (Nat × Nat) := [(1,0x40019e09d0480218044011), (19,0x40019e09d048021805c022)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f50006c06fc001b03c70006c1014001b04110006c1054001b074f0006c1064001b06530006c277c001b05d50006c101c001b09910006c0abc001b06410006c285c001b09ff0006c16ec001b090d0006c262c001b05bd0006c0154001b02a90006c216c001b00430006c019c0e45000b80028002e000e000b80178002e0032000b800b8002e0026000b82378002e080a000b82088002e082a000b83a78002e0832000b83298002e13be000b82ea8002e080e000b84c88002e055e000b83208002e178e000b82d88002e003a000b80f08002e1132000b8005800360562000d801580036155a000d8559800360b52000d81568003610b2000d802d8003600c2000d803c800360216000d8403800360e1a000d835a8003601c6000d8188800360c62000d842681c9a001700130005c26440017001d0005c0784001705f50005c285c00170b430005c16ec001705bd0005c00340017085b0005c002c005b0061035a4009e000a002780038009e0012002784c88009e003a002782378009e08da002780e88009e0b82002782c38009e146e002785128009e08ae002784c18009e081a002782328009e09aa0027826b8009e148a0027826d8009e13aa002783198009e16e6002780b58009e155e002784bd8009e0d42002780e78009e02ea002784e28009e005600278013800b602ba002d80ce8185a005700050015c11bc005704050015c16c40057001d0015c1064005705d50015c15b4005706530015c101c0057062b001e4009e0032002780098009e0042002780178009e0eee002782028009e0e9e002783a88009e0ea600278013800ae0c56002b81a6800ae0636002b84a3800ae0ada002b813b800ae04f2002b813d800ae13be002b8203800ae0836002b8015800b60216002d8087800b6021a002d8394800b6111603c28015c005c0057002f0015c251c005704070015c0d34005709df0015c09dc0057070d0015c1fdc005701f90015c03a4005706270015c09c40057017f0015c056c0d91002780178009e00260027800c8009e0012002780b58009e03c2002782fa8009e037e002781e38009e10b20027802d8009e00f20027839d8009e0e4e002780348009e040a002782008009e02d2002783748009e0daa002783698009e131a002780cf8009e0d12002783468009e11aa0027847781b92004b00070012c000c004b05c10012c007c004b00250013c00a4004f0a8b0013c2864004f04110013c13640b89002580038009603a2002580128009e0822002782e28009e004e002b826c82862004f00050013c001c004f00170013c00bc004f00190013c11bc004f04110013c1054004f074f0013c1064004f05d50013c101c004f04050013c194c004f056d0013c2644004f0bc70013c1714004f05b10013c06fc004f02af0013c083c004f05c90013c1a54004f03c70013c009c005701e70015c25140057000f0015c00ac005b02b10016c00b400630aad0018c125c006305a90018c28c40063094d0018c03cc00630b630018c01640063010903a0400b6000e002d8017800b6002e002d8158800b61322002d804b800b6055e002d8202800b60822002d820a800b60e9e002d820c800b60ca6002d84ef800b60baa002d8203800b60aca002d82e2800b60572002d8337800b6006a002d8278800b60936002d8156800b60b52002d85b0800b60296002d80a782242005700070015c00bc005700190015c1044005704150015c1d3c005704190015c1754005704070015c28b4005705650015c1014005709910015c297400570aab0015c188400570a170015c13bc005707b90015c126c005702b90015c16ec005709f50015c07f4005705a90015c2f040057066f0015c0164005706870015c050c0e81002780028009e000e0027800b8009e08de002781078009e037e002782028009e08220027820a8009e0e9e0027820c8009e0ada002782e48009e078e002784c88009e0d2a002781578009e0baa002782038009e0ca6002785e38009e0b8a002782d88009e113200278013800ae0056002d824b800b61462002d84a6800b60016002d8006800b616c6002d808181ad2005700070015c005c0057002f0015c2644005702af0015c1044005704150015c1d3c005705650015c264c005702b10015c1014005704190015c194c005709df0015c1754005704070015c1714005702b90015c19bc005700350015c13c40057049b0015c0ab4005705a90015c2d840057014b0015c053c0057070d0015c1fdc005705610015c02740c610027852e8009e09de0027824d82cd2004b00050012c001c004b00090012c00bc004b00170012c11bc004b04050012c16c4004b046d0012c06fc004b01d10012c1704004b09910012c161c004b0a370012c2894004b04570012c260c004b040d0012c2914004b04db0012c2754004b06330012c2dcc004b0b3b0012c1364004b016b0012c2654004b02ed0012c2abc004b02e50012c0bc4004b074f0012c16cc004b05f50012c0bbc004b02730012c1a84004b04190012c1594004b09df0012c18ac004b01750012c1754004b066f0012c2d84004b06950012c0f1c004b041f0012c101c004b014b0012c053c004b009b0012c1c34004b08910012c15841331000380038000e005e000380108000e0026000380028000e0012000380e88000e0b820003800f8000e1322000380138000e03c2000382fa8000e000600258014800961516002582918009613aa0025831980096144e002584ec8009616e60025850c80096119a00258350800960822002583bb8009608ca0025826a80096148a002585218009603960025820a8009612f60025844d800960e9e002582da800960b66002583498009607fa002582b28009610b2002580268009600ea002580a28009607b6002584cb8009607ba0025800a800960956002582168009610ae002580b480096130a002584e2800960d9e0025836a800960da6002580d380096119200258476800960d1a0025834480096034607b4800ac005c002b0405000ac2d8404ad) (ReplayFast.packedGroup 3 0xb80178002e002e000b80038002e0b82000b800f8002e08de000b82028002e0006000b80128002e004e000b82088002e082a000b83a78002e0832000b83298002e13be000b82ea8002e080e000b82b68002e1322000b85e38002e0aca000b82d88002e003a000b82368002e03c2000b82fa8002e037e000b82d78002e055e000b81418002e0b92000b82068002e0c82000b81e38002e0016000d84a280036001e000d804b80036001a002d8158800b60056002d8556800b61566002d82d4800b6055a002d842c800b600b6002d82c8800b60fe6002d80fe800b601e6002d8077800b60072002d82dd800b6056e002d820f800b6093e08088006c001c001b00130006c0064001b002f0006c0784001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5c10005c007c001709910005c11bc0017001d0005c1014001700270005c1044001704150005c1d3c001704190005c1594001705d50005c194c001704070005c277c0017000b0006c289c001b09d90006c2dcc001b0a190006c16d4001b05b30006c2f64001b054f0006c2914001b0b6b0006c2d9c001b087d0006c0c9c001b014505874002e000a) (ReplayFast.packedGroup 1 0x1700050005c0024001700070005c005c0017002f0005c004c001700250005c000c0017))))
def a16 : List (Nat × Nat) := [(1,0x2000cf04e824010c022), (5,0x2000cf04e8240044011), (10,0x36285f81fc0f007002400e406002780ec06e010), (18,0x2000cf04e824005c022), (21,0x33995f81fc0f0070013c05e011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90012c007c004b09d90012c289c004b07770012c000c004b09810012c2dcc004b09d50012c002c004b0b310012c1df4004b061d0012c18b4004b01c70012c2644004b00250013c25ec004f00270016c1044005b05bb0016c1054005b05b50016c16cc005b00530016c198c005b0a3b0016c14bc005b03eb0016c118c005b04df0016c1434005b01cf0016c23f4005b08bb0016c1a34005b05bd0016c2904005b06a50016c2714005b00450016c1794005b01c10016c05b4005b00650016c1a44005b06d504524009e000a002780038009e00120027800f8009e0016002780018009e0b0e0027831e8009e095e002782158009e0c8e0027826b82c42004b00090012c001c004b00050012c000c004b001f0012c2604004b05c10012c193c004b05c50012c135c004b04110012c2c44004b0a370012c12bc1305001f80048007e000a001f80178007e000e001f80058007e0006001f85988007e0efa001f84c88007e0b5e001f822b8007e085e001f82dd8007e0a02001f82578007e0856001f83238007e0c92001f852b8007e09ae001f82798007e0b7a001f855a82c7a001700090005c00bc001700050005c001c001700030005c2cc40017077d0005c18740017062d0005c2644001701d10005c26240017064d0005c26ec001704630005c135c001704df0005c143400170ab50005c28dc00170a190005c28540017068d0005c16f4001704110005c16ec001705af0005c25ec00170b1f0005c12ac0017042b0005c002c003f0155000fc24cc003f06a5000fc070c003f0015000fc007c004b05c90012c1f94001d001f80038007e0696001f831b828e2002b0009000ac05c4002b019d030b4003e0032000f80178003e0012000f80108003e0026000f80df8003e082a000f82fa8003e078e000f842d8003e00aa000f80338003e00ea000f83918003e0086000f82e18003e02d2000f83658003e0daa000f80e58003e02de000f80f18003e0b6a000f802281cc2001700090005c0014001700070005c005c001700190005c00bc001700130005c000c0017064d0005c135c00170a190005c16bc00170ab50005c264400170b310005c2624001701d10005c28dc0017050d0005c16f4001709bb0005c1df4001705bb0005c2c7c001704ab0005c10ac001704110005c10540017074f0005c10640017062d0005c28540017097b0005c1a34001704df0005c118c0017061d0005c071c001708db0005c23a4001706a50005c0704001701630005c240c001709090005c2ce40017000b0007c0f34001f00a70007c1f94001f065f0007c0d34001f034b0007c1dc4001f056d0007c09a4001f02670007c09bc001f09c70007c277c001f09990007c0bdc001f01f70007c03a4001f06310007c2d8c001f07ed0007c03b4001f00570007c042c001f014f0007c0424001f00bb0007c1d04001f07090007c2084001f079f0007c0114001f012103d14002e000e000b80048002e005e000b80098002e0042000b800c8002e11d2000b83528002e02c6000b80e08002e0b76000b82088002e0016000f82d48003e127e000f84968003e14e2000f84688003e125e000f84648003e0d3e000f83678003e03ba000f836b8003e0392000f80b48003e0e0a000f80f18003e0b86000f80398003e008607248005c001c001700090005c0064001700130005c16ec001704110005c17d400170b0d0005c014c001705e50005c1724001700650005c01e4001703fd0005c011c001708a50005c05a4001706cf0005c1b54001701cf0005c078c0e75000380038000e0012000380098000e005e000380108000e0032000380028000e0b82000384c88000e003e000380018002e001e000b800580056001a00158014800561516001584ea800560c66001585138005613b20015859d800560822001583bb800560b6a001582d9800560b8a001584e68005609b2001583d58005614060015851880056141e001584148005607d6001580e7800560b76001583468005608c60015826f80056071e001580b58005612a6001583488005603ba0015836a8005607ba001580218005600d20015839d8005600ee0015803d800560e460015828d800560e4a0015829180056007604308007c001c001f00090007c0014001f00170007c00bc001f00030007c1704001f001f0007c2644001f01e10007c17d4001f000f000ac00a4002b0a8b000ac148c002b0a27000ac2764002b0b73000ac1044002b0431000ac1054002b0501000ac1d3c002b05b5000ac16cc002b0405000ac0854002b0251000ac0934002b0257000ac1594002b089b000ac0404002b087d000ac1a4c002b014504474003e000a000f80038003e0012000f80018003e0b82000f800f8003e1322000f82388003e08da000f82378003e051e000f831e8003e0862000f82178003e0866000f85b98003e0822000f851e8003e082a000f85228003e0056074e8006c0024001b00070006c002c001b00290006c2a2c001b09d50006c1044001b05c50006c1364001b07ab0006c2c64001b08bb0006c14ac001b01eb04e24002e000a000b80038002e0012000b82e08002e08e2000b82368002e08de000b81478002e085e000b82198002e052e000b826c828f2000700070001c00bc000700050001c0064000700130001c0024000705c10001c007c000709910001c000c001701bf0005c0094001701e10005c17d40017000b0006c00a4001b0a8b0006c148c001b09d50006c18cc001b0a270006c2764001b0b730006c2864001b04110006c1ddc001b04650006c1354001b0a450006c290c001b04150006c25ec001b089b0006c1d3c001b05b50006c16cc001b06930006c0f1c001b08590006c1594001b005b0006c01e4001b01450006c15cc001b00150006c12ac001b042d0006c05ac001b06a10006c073c001b01750006c1c9c001b073b0006c2714001b02050006c01a4001b03dd0006c05a4001b06e90006c1b54001b06d30006c2634001b019d0006c067c001b06890006c1a34001b08d50006c23bc0dc9) (ReplayFast.packedGroup 3 0xb80218002e00d2000b803781c92000700070001c00bc000700090001c004c000709910001c000c001701c70005c18b40017061d0005c1df400170b310005c002c003f001f0012c2754004b0a270012c2764004b0b730012c2604004b07770012c0094004f07970013c1a34004f00270016c1044005b05bb0016c16f4005b04150016c1714005b05b50016c16cc005b097b0016c0114005b00530016c1c24005b06630016c28ec005b00750016c0fac005b04630016c137c005b01cb0016c05ac005b09970016c1a44005b06d502e14009e000a002780038009e003e002780058009e0006002782c38009e0c7a002782578009e0856002783238009e09ae0b648012c001c004b00130012c00bc004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb82088002e08de000b80018002e099a000b82658002e0992000b82e88002e1406000b84a68002e1462000b84e68002e0c46000b80088002e1342000b85248002e0d66000b82f38002e041e000b81328002e055a000b82d48002e122a000b847f8002e03b2000b82e48002e0d9e000b81fe8002e0392000b80b48002e0002000b81548002e114a) (ReplayFast.packedGroup 1 0x2e000a000b80048002e000e000b80108002e0032000b82d78002e08da000b82158002e08e2000b82178002e08ae))))
def a17 : List (Nat × Nat) := [(1,0x40019e022), (5,0x19e09e04300b8044011), (6,0x38019e09c048021805c022), (7,0x2fc95501780b8057029013a099044021c0dc02f01680a401c00c), (10,0x1ae0c905c0264110087)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cb000ac124c002b0495000ac0adc002b02b5000ac2f8c002b004f000ac0174002b005b000ac042c002b012b000ac18a4002b0033000ac16a4002b03b1000ac06f4002b016f000ac05c4002b078303584004600260011801780046002e001182a88004613be001180f0800460bea0011820c8004617ea0011800e800460aca0011810080046091a001185f7800460cde001185f680046028a00118455800460cae0011802e818c2001f00050007c0024001f00210007c00bc001f00070007c000c001f09910007c115c001f04110007c1054001f074f0007c1064001f000b0007c2fd4001f00010007c16bc001f046d0007c10ac001f04710007c10bc001f04c90007c119c001f061f0007c274c001f04910007c131c001f04c50007c0054001f08c70007c1b8c001f01ed0007c066c001f09c50007c23cc001f000f0008c17240023034d0008c1dc40023056d0008c09a4002302670008c09bc0023026b0008c277c002308990008c0bdc002308470008c080c0023011b0008c045c002302630008c189c0023016f0008c060407e1000f80028003e0012000f80178003e000e000f800b8003e0026000f82338003e002a000f84638003e0dc6000f80cd8003e138a000f82638003e0822000f820a8003e0e9e000f85858003e098a000f82488003e08de000f84f98003e03c2000f82fa8003e0832000f85fa8003e003a000f80df8003e078e000f8007800460b7a001180ad800460022001f80eb8007e003e002582dd800961186002584ad8009611ba002582d48009603fa0025841e800960b22002580a280096156e002582988009605760025850380096176a0bd6800fc0064003f002f000fc004c003f01e1000fc17d4003f01bf000fc0f1c003f093d000fc0154003f0723000fc019c0e09001182668004608ce001183d9800460d52054c8007c119c001f00150007c131c001f01e10007c1044001f01db0007c003c0023001102dd400560012001580ae8005603420015800a8007e0dc6001f80d282712002300090008c1334002304cb0008c231c002308c30008c1b8c002306d10008c066c002301690008c2714002306010008c256c002305250008c1b84002303bf04854003e0026000f80ed8003e03c2000f82fa8003e082a000f83a78003e0832000f85fa8003e003a000f82658003e08ce000f80ef8003e127a000f842d8003e0d1a000f80078004600c2001180e08004602ba0011858581ad2001700050005c0024001700070005c0084001700190005c00bc001700010005c16bc0017046d0005c10ac001704710005c10bc0017046f0005c115c001700030005c1334001704c90005c119c001705d10005c253400170a310005c2734001706230005c004400170a490005c2a64001706b30005c179c001702650005c16a4001702ad0005c0774001703890005c0e3c001705c90005c1b2c0017093d0005c0724001701690005c0aa4001700430005c01a4001707250005c01c40e450001800280006005e0001800980006000e0001800480006002e0001800c8000608ae0001820880006082a000183a780006083200018001800060992000182d78000608e2000182178000612fe00018237800060996000184c88000611b6000180058000603c20001800e8000617ea000182fa80006003e0001800080096040e002582488009609260025824a80096055e002581328009605660025820380096178e0025815880096056e0025815a800960b92002584ef8009617c6002581fe80096009e002580818009602160025809f8009607e6002584388009610a200258182800960b5200258318800960d6a002584688009606fa002581bf800960386002583668009603e2073e8000c0014000300090000c00bc000300130000c005c000300190000c001c000309910000c000c000304c90000c16bc000304710000c10bc0003097f0000c002c0003001f0000c115c000304110000c10540003074f0000c106400030bf50000c00740003046d0000c10ac0003046f0000c10340003002b0000c187c000309d30000c27cc000304c50000c1a24000300270000c068400030b570000c1b8c000301f10000c0694000309c50000c061c000300010012c1724004b034d0012c15b4004b02690012c099c004b026f0012c28e4004b026d0012c09ac004b09df0012c0bdc004b00ef0012c2f8c004b07a70012c0774004b010f0012c04fc004b06850012c1cfc004b05a90012c081412690001800480006005e00018003800060026000180f0800060bea0001820880006082a00018265800060992000182338000607fa00018012800060b760001847680006005a000180eb800060002003182de800c602f2003180b3800c60f6a003182e1800c60d82003185a9800c60c2e003180bb800c6035200318347800c60b6a003180e5800c6138e00318026800c611ea003181f9800c60d7a0031803a800c6132e05a88000c004c0003002f0000c0084000300470000c0004006303f30018c01940e3d002d8266800b60996002d8292800b60dc2002d847a8234a004b00090012c0784004b05f50012c0ff4004b04cd0012c119c004b01df0012c0094005b05bd0016c059c005b07b50016c1b04005b0b530016c05a4005b01a90016c1a2c005b06a30363400960026002580ef8009603c2002582fa8009610b60025803280092004f00090013c2e54004f08c70013c2714004f019b0371400960996002582338009603b6002580238009600020025834680096114a002580b481bb2003f0005000fc001c003f0013000fc00bc003f0017000fc0784003f05f5000fc115c003f0411000fc1054003f074f000fc1064003f0bf5000fc0074003f0565000fc11bc003f0201000fc131c003f048d000fc130c003f04bf000fc02dc003f02af000fc0994003f02b3000fc101c003f0bc7000fc0ae4003f02b7000fc1724003f09df000fc19bc003f0be5000fc0ff4003f0145000fc052c003f08ab000fc228c003f0657000fc0c3c003f0631000fc0e040fcd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb80018002e0992000b80008002e1432000b84fd8002e1176000b84e28002e03d6000b82958002e0c66000b84ea8002e07d6000b80b68002e001a000b858c8002e1752000b82388002e08da027e8000c0014000300170000c00bc000300130000c001c000300030000c1324000304670000c2644000305af0000c00a4000304570000c1034000304710000c11b40003046f0000c10440003042f0000c10ac000304150000c25fc0003074f0000c1064000300010005c06fc0017000b0007c0784001f001d0007c2fd4001f05f50007c003c002304050008c0abc002302650008c0acc002304070008c2f1c002305c90008c277c002303c70008c0044002b002b000ac0ac4002b0207000ac2744002b) (ReplayFast.packedGroup 2 0x2e000e000b80048002e000a000b80018002e0992000b80008002e0c66000b84ea8002e07d6000b850c8002e13f6000b82e08002e1176000b84e28002e02da000b80058003e03c2000f82fa8003e001a000f82918003e0862000f8257810b2001b00050006c11c4001b046d02194002e0012000b80038002e000a))))
def a18 : List (Nat × Nat) := [(0,0x678278120022), (5,0x67824010c022), (6,0x2d40270130011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1980048006600060019856a800660ca2001981cb80f3a002700010009c00240027000f0009c25a40027095f0009c0064002700130013c0074004f06450013c007c004f06cd0013c1a9c004f04d50013c137c004f06b90013c05cc0d85001d800080076001e001d8545800760822001d820a800760e9e001d800e8009e16fa060a800ec000c003b000b000ec0004003b008d056e4004e000a001380038004e0012001380058004e00060013800980076002e001d800080076001e001d800c800760042001d80e68007612be001d84b48007603a2001d8237800760036001d820280076103e001d84c380076011a001d804580076010e001d82ba800760e9e001d820a800760822001d82c380076081a001d80128007608ca001d826a8007609ae001d824c8007609b6001d826c80076091e001d857b800760ea2001d856480076003a00278013800a602d6002981c6800a6031a002980c9800a60d4200298461800a6122600298573800a60c1e002984e2800a603e6002981d5800a60dca00298213800a611060029809781dea004f00050013c0004004f000b0013c000c004f00170013c004c004f046f0013c1014004f05750013c1d3c004f04150013c0234004f08cb0013c23b4004f03fd0013c062c004f039b0013c0e64004f03950013c0ffc004f062b0013c271c004f06a30013c1efc004f0bf90013c2db40b35002580048009600060025800580096080a002583e3800960f5a002584e2800960842002581fe8009603de0025831580096069a002582b68009613be0025820d8009603160b7a8010c0004004300070010c00240043095f0010c25a4004301f50010c2724004300150446400660002001980078006612be001984b48006600220019800a800660032001f80018007e0016001f84748007e031a08c4800cc001400330003000cc002c00330001000cc170400330019000fc007c004304ab0010c006c0043008d056e4007e0422001f82168189200330005000cc00040033046d000cc11bc00330983000cc0a2c00330405000cc104400330575000cc1d3c0829001580048005613b600158328822d2002300010008c0024002309690008c1b34002306a70008c13840c0d000f80008003e0006000f80058003e000e000f822b8003e16ba000f82088003e031a000f820a8003e0e9e000f85638182a0017000103ad4000e0eb200018001800060012000184ea800060c6600018005800060992000184fd8000607d6000180008003e02d6000f80b68003e117609c48000c001c000300090000c005c0003002f0000c004c000300190000c0084000300030000c002c000304c90000c28640003000f0000c132c000304670000c276400030a270000c1ddc000309d50000c000400230a5b0008c0db4002309910008c1a44002300150008c07d40023061f0008c27cc002304910008c131c002304c50008c1a24002304250008c109c00230a950008c1024002306d30008c2d34002304010008c105c002301150008c1bcc0023007301f34002e000e000b80048002e0006000b83198002e13aa000b80008002e0016001180088007e16be001f800a8007e0c8e001f826b8007e143a001f81f58007e02d6001f80b68007e117609c4800ac0014002b0015000fc1404003f04af014440056000a0015814a800560956027c8008c001400230011000ac002c002b0001000ac0f84002b0301000ac0884002b0501000ac12bc002b0233000ac295c113900118002800460016001180008004608e2001182368004608de0011813e8004614ae02948005c0024001700070005c004c0017002f0005c000400170a5b0005c000c00170b730005c109c001709d90005c289c0017036d0005c277c001703670005c0c04001709910005c26ec00170a190005c135c00170a450005c13640017064d0005c2a540017000b0008c08cc0023022f0008c08ac00230a630008c08b4002306f30008c10440023010b0008c0514002304150008c2c740e9d000b80048002e000a000b80038002e005e000b800c8002e0042000b80098002e1322000b80008002e14b6000b80018002e16e6000b82138002e06da000b850c8002e148a000b854a8002e06d6000b81b48002e13de000b84f08002e1376000b84ec8002e144e000b83198002e13aa000b81918002e063e000b82378002e16ea000b81688002e05aa000b800e8002e1146000b83408002e00ea000b80e78002e0e62000b80e581a82000700070001c0014000700010001c0f84000703010001c16fc000700030005c13340017000b0008c226c0023064d0008c191c0023028d0008c12bc0501000b80028002e000e000b80098002e0006000b80008002e0c76000b82068002e0852000b82088002e082a000b83a78002e0aca000b85098002e05ee000b82d88002e14b6000b84c88002e08de000b81518002e0922000b82638002e054e000b81528002e0cde012c8001c0014000700070001c16fc000700010001c18ec000700030005c0a34001705010005c12bc001702a30005c295c0859000380028000e0012000380038000e0032000380098000e005e000380108000e00020003831d8000e081a000382148000e08220003820a8000e0e9e0003820c8000e0b7e000381f08000e063e0003818e8000e0602000384c88000e1376000381518000e08de000382558000e1136000383e48000e085a000383168000e0c3a000383be8000e1662000382e88000e0c920003814d8000e16660003814c8000e106a000383798000e0386000380328000e0d4a000380e081c7a000300050000c001c000300030000c1324000304cd0000c00040017064d0005c191c00170a010005c16bc0017042f0005c12bc0855000180038000600120001800280006000600018264800060b82000180008002e13aa000b83198002e1432000b81f58002e0016001180b580046001a00118007800460bea0011829180046086200118257810b2001f00090007c18cc001f09d50007c1334001f04c90007c27341051) (ReplayFast.packedGroup 3 0x2b8208800ae0e9e04148006c0014001b00070006c0024001b00030006c002c001b00010006c0034005701cd0015c004c0057000f0015c1704005701f50015c00640057001d0015c11c40057063d0015c10c40057081f0015c1044005704150015c1d3c005700270015c02340057061b0015c2b1c0057062b01fe4009e0006002780058009e00020027831e8009e08220027820a8009e0e9e002784d38009e0c16002781308009e011e002781e2825ba001b00050006c004c001b000f0006c1704001b000d0013c0074004f00190013c009c005704110015c10540057074f0015c00a4005705010015c12ac086500298000800a6003600298202815d2004f00050013c18f4004f04af04c1400661392))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b0016c021c005b074f0016c14ac005b04150016c0fec005b04110016c194c005b056d0016c161c005b09df0016c1034005b002d0018c18ac07f9002f8000800be0012002f8005800be0006002f8322800be129e002f81c5800be031a09408016c000c005b000b0016c0cbc005b062f02d3400ae000a002b8238800ae08de002b831e800ae0052) (ReplayFast.packedGroup 1 0x370001000dc000c0037000b000dc003c0037002b000dc00740037002f000dc006c005b04050016c00a4005b09870016c0234005b))))
def a19 : List (Nat × Nat) := [(0,0xcf), (1,0xc6), (5,0x46), (6,0x4001c2022), (7,0x13c022), (8,0x4e826813008c), (9,0x40013a022), (10,0x100070837013e08d), (12,0x80038413e091), (13,0x7002700c0022), (14,0x240044010), (15,0x27412208d), (16,0x100070827c13a099), (18,0x15f81c00be04f82680cc06002b012000c004), (19,0x4e013804401c), (20,0x33983800c0022), (21,0x700270044011), (23,0x4f824410e010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x10003c005c000f00070007c003c0037094f000dc236c00370b8f000dc2714003701ef000dc22ec00370025000dc00a40037002b000dc006c003b001d0011c1404004706150011c00fc004706450011c18f4004700270011c077c004709030011c2394004707850011c24dc004704110011c261c0047008d0011c021c004706d90011c0ec400470b850011c1054004701e90011c1abc004705f50011c1d3c004701e50011c0ff40047061b0011400a6001200298008800a6000a00298001800a6001600298000800a6004a00298007800a6129e002982e0800a6139200298579800a6164a002982fa800a60c8a0029800e800a608e20029831e800a6086200298013800a6082200298046800a6082a002981fe800a60e9e0029830d818aa004b00190012c0034004b00050012c001c004b00090012c0004004b00030012c002c004b00110012c003c004b094f0012c2e3c004b09c50012c22ec004b01d10012c2cbc004b01e70012c00fc004b018b0012c0e5c004b03950012c0074004b09c70012c155c004b046d0012c11bc004b09630012c00a4004b081f0012c0234004b008b0012c021c004b074f0012c0094005b04150016c1034005b041102c34007e099a000c800cc132c00190011826480036000a000d80068004600260011800880066003e001982808006600320014800fc0014003f0001000fc0044003f0471000fc0034003f0a13000fc0bdc003f0301000fc298c003f0231000fc1044003f0575000fc1d3c082900118000800460022001f80068007e1426001f817b8007e0c7a001f81498007e0822001f82ba8007e0e9e04148008c0014002300010008c00240023000d0008c004c00230a130008c0bdc002303010008c25a400230011000fc257c003f0015000fc11bc003f04ab000fc0084003f0575000fc1d3c003f0415000fc1044003f040f000fc298c003f0983000fc1914003f001f0016c1b34005b06a70016c1354005b04df0016c1ae4005b0173036140086000a002180008008600060021800480086002a00218237800860026002184af8008612d2002185098008605ee002181188008617020021832280086003e00218481800860d9a002183048008609aa0558800ac0004002b00dd000ac261c05b1001380038004e0002001380058004e0006001385ae8004e0026001580c98005603de09c48008c000c002300090008c0004002309690008c0034002303e90008c2714002301ef0008c004c0023095f0008c00840023001500084004e000e001380008004e0006001380058004e06da001381b38004e06020013817c8004e0542001385ae8004e053e001380c68004e130e001380438004e1206044c8006c0014001b00030006c002c001b00010006c1704001b000f0006c004c001b000d0016c00ac005b001d0016c00bc005b001b0016c1404005b063d0016c10c4005b00270016c1044005b008d0016c1054005b074f0016c186c005b05750016c18ac005b02f70016c2b1407f9) (ReplayFast.packedGroup 3 0xd800d80036001e000d8005800360e9e000d820a81042000f002100034000e00220003800180036007e000c8004c0054000d00018004800060032000180008004e0026002f800882cba003f001f056f4002e00160a628016c004411c9002b83228004a002f00170015c155c0025000f80008003e001e05748014c0e5c00050005828080012004f00010013c0a4c000d002581ca8000a004700010011c08c4000d001d8238800120037046f00024005e138a001780088005e0026001780018005e171e000c8008c004c00230011000bc0024002f000104a74003e001e02f68009c004c000d000f85098001a001703010003c0044000f00050003c002c000f00090003c007c000f000d0003c000c000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x70002c00140013001f0004c000c0013002d000340006000200088002c00ac000d000380018001a0003000500004001e000e000b8005800360046000d820880036001e000d83a781052000f001d0000c0004000f063d0003c009c000f04110003c003c000f074f020a400060002000780018001e0052000780128001e002e000780048001e000e) (ReplayFast.packedGroup 0 0x300030000c0004000b))))
def a20 : List (Nat × Nat) := [(0,0x0)]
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
theorem routePg0 : ∀ i : Fin 1, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1535 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<1) : outRef i%2≠0 → outRef i/2<1535 ∧ newAt (outRef i/2)=i := by
  have h := routePg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<1 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<1 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<1 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<1 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<1 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<1 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<1 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<1 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<1 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<1 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<1 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<1 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<1 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<1 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<1 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<1 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<1 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<1 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<1 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<1 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<1 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<1 → wantedMask (newAt (1344+i.val))=get4 s21 (1344+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<1 → wantedMask (newAt (1408+i.val))=get4 s21 (1408+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 63, newAt (1472+i.val)<1 → wantedMask (newAt (1472+i.val))=get4 s21 (1472+i.val) := by
  unfold wantedMask
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1535) : newAt i<1 → wantedMask (newAt i)=get4 s21 i := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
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
    · by_cases he18_21 : i<1344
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
      · by_cases he21_22 : i<1408
        · have h := newPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h
  have good := allReplay (seedInit f h)
  have rr := routeNew 0 (by decide) (by decide)
  have ne := newEq _ rr.1 (by rw [rr.2];exact Nat.zero_lt_succ 0)
  rw [rr.2] at ne
  have hv : Replay.Sat f (wantedMask 0) := by
    rw [ne]
    exact good _
  change Replay.Sat f 0 at hv
  obtain ⟨k,hk,_⟩ := hv
  simp at hk
