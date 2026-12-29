import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3d0c1b306d01b506d878d1e4078b1e287733d80f513d082cc13602de0b502ce3d40f410984262099c26309901e4160422a15fc57e15f4f4006ac1ac06b81ad05184f005e44ed05dc4ec13ac175066c19c067424706941c60cb42220c983250a7429b082c208081420407341cb056c15a else (if page < 2 then 0x1564b0c288c410103ca8f2944f983dccf4a0c6831f0c6c3360ccc24028e823d28d49fb27a4fa63e5cf8d3dc8f663d24f963dc4f48159456e15b05841608f5513784f43e50f6f3d184c1241cf893df4f6e3d8cf451dec3060c00f7c3d88f4409f07690a102811fdc23708d82351fccf61 else 0x24a4fc43ef8fb13eb0f9a3e40f843dd4f693d68f4c2b2c8ed23a48e62b5c8c723108d02aa08c52344aa92a948cf2a9cfba204c8502164a64215cbc61f64a2b1f5ca292ec8fbd3ec0f743da0f593d2c6e01b746d91a90a981a80a9b1a84a9a3ee45af17dc5f417ccb2e3ed8525156ca26)) else (if page < 4 then 0x3468d163454d143388ce1337ccde33741ef3304cc032fcc953248c913f30fcb3f28fc73efcfaf3e90f9d3e4cf783dacf5d3d3cb4927489cf2738fc93e70f773da8f4e26d49b426ccb443ef097b26849a32698b33269cb352f2cfc83ec8f5b25849602c9495b2c549572570b172ee4f5f else (if page < 5 then 0x2ae8d09341ca0d3a8ca042824999265894a253494c246091b395cd38226c89c229089f227484120f483c3474cfe33f47c51efc7c01f08cc837e4cac37c466d19e067319c066e17285c93460d7c15e8cfb36b8cf936b0cf733d8daa14ec53f14f8d79328cd873280d7a0ef43c60f083c0 else 0x784c7c31dcc7631a0c6739f4f043120c47310cef43bcce693c90c05301cbdf2f70bdd390ce423c84f2a38c0ecd2e0cb7d2e04b802dfcee93b64ddc375cedf3c00edc3724dc33b28dc83708dc73bf8ec82ca8da03688eef3abcb072b40acc2b34ace3590d5e3574d61357ced334ecabc))) else (if page < 9 then (if page < 7 then 0x2c00ae02ac0aa028409f029009e02740a3027009b026009402480913a689e83218c7f31c0c583148c3930c4c2b3078be62f5cbcc2f04bbb2e98b8b2d5cb462cdcb272c6cada2994a2c27789c426a0974257490b23f88d321687fd1f687971bbc6b117e458b15744fb13504170ab8241 else (if page < 8 then 0xed03b80ed83a30df43770d8434c04fc13204dc13e04ec133049c122049811a046c118045811104301100428108041c10404080fe03e00fb03dc0f903d80f503cc0f103bc0ec03b80eb03a80e603940e003600d703580db03540d403680cf03200c4031c0c203040bb02dc0b202d80b1 else 0x2e88b712db8b662bc4af329e8990263898a260094624b8916223c88d222087b21d082f20d083120b882320388051ee475b1d7c75d1d4072e1974662197c65c196464e191863718c862d188c61d18605bf17105c116d85ab16985a1164053714e0529141c4b112cc4a21244480117844e)) else (if page < 10 then 0x1e54a022ed87942804bb42f28bb816285891620b2f28fcb2d13dca0027f84f82c349fd134cae62b904ad2cd049b2c58b0e2bbc2ad07b4a27053412804701130448482110c43508f020c057c0dd02a408e022c17303700a8023008a3ff0ffb3fdcc4030f4bed3168c3c30a4ba530a0ba4 else (if page < 11 then 0x3cccf323ca4ea83a9cdf73c5cf163c50f2c3c8c0013c54f1336d4db236cceff3640ea63a94d913bc0ea43bb8f063bd4ef13484ecb3b1cec528b8a2f3330eb23328e9f3a78e9d3234ecc3acceac33b0ce33380cdc32b8ca73294c9f3274c99325cc94326890a3098c221ff07fb2908793 else 0xe103112ff09542870bb71a44ee408cc0c902e0eda3514d850240e520ce012e3a14cdb02880de039c0cc0348de52de4e5103400ba0cdc14203d0ddb045012d02940d11b686de045401927fc19e393c1410920c142a408c839acd7133c0f1a2a98a9920e48383c6095f3bb4d123960f34)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x3fe8a103fcc9503fc48b33fc07c83fbcfed3fb0c4e2e14b862a18a87266c9222114ff200700273b44a8c284ca112bf4b0413409af079830132381c20a60297097c30a190c524011c3fb00c0da7271802e360c0330c14d323cd8031377c4c337841b12a5011e3c70a952c08e9400f4048 else (if page < 14 then 0x94424600a02cf0bf45c82e50ae122bca8e2eb0aae1830c09300c2d53bb02802e346a22ddc0402a4c9fc284862918001f0107c6ff0164428138c1be06f41ff07ec1f7140c5cd173c541150c33c0cf44333080c1f3084c162e30baa2e40bab2e3cc4130f8c7d31b90002c00b092c04b2b else 0x2490550249c5511548545152454d22ec69322d4dbd353cdba3980e3e3748b823668dbc3738d543984e3f3ce8e773c38dd33cc46c22134847100084c215084a153c7d01f3c3ff1f447c91f38c4f31bc99c2e24c1810083df0ff03da0fbc4053778e7137a4e6e39bce531a0cbfe31ccabf)) else (if page < 16 then 0x36745e117a49c125a89733824d9b3968e5f3678f383558d583568e0d38ac5d217746e81ba46ea1bb8e263564e3d38f06eb23dc9bb36fce5438b0e2d3704e2e39d4d973660d4c3548de837a8c1a2e1cc173744dd037ace553a1899d1a60b8a37b8e563a1ce993c2cf0c3cbcf0d3cc0a3d else (if page < 17 then 0x2aa802b2d8c9cc0c0c5d92204e4117d4eb50940e35303cf0338ecc0231948e232e08e33a2c70d22fc8e801408dd34303bb3594c6b0a282b711603e4150006c0f840372d202b61b04b4a1af09dd19e4053358cd62321441321588ec04006b80c340a6349cd2a1ab867103c82dc02e4d9c else 0x38608911d909c53ff42e0084c55832f03f31aac8ce060031506486df016cd7832d4c9e01a803b1b00d4e2858a0f2c64c8f142441a1acc8fa3180c6d09582e41be0b950fe8c420fe0c5b00e06f92fd8aab2a842e90ba03c400d85df3b546682d1c6672a2402c092c04609508be3190eb0))) else (if page < 21 then (if page < 19 then 0x1bcc2bd1a1c7221c94c7e318833a31303cf27004610f406843534d9623b84631e4477c0ca446017ac0262678c122af4029392ccb4172c4770758d2b19e86d212e0a3c0b8485520ec56134d02f21b38d0e0bbcff412e830c0b60ccf32ec2ec0bb42e30fc8ee02c402752df0d1034d88b0 else (if page < 20 then 0xf70ab036a0dda26dc03f19d003400bc0cb1b4c2c42a2c6d53a30e8f19c8dcd0f58609350467f39e03cc01705fc17ec8a934fc70e3508ee235bc12c322c0fa1fb47f2240cf0f1fb8c8939d03e62308cd50efcd2e28e45f6266003a3cd432812dce451a70d0d2a806aa20e859336946f1 else 0x19d466b35d865718e8d6835a8d7235cc1433b50ed2378cd603664d942decd6b2c7cdb83aa8d740bb899417609cb1048d0f0fb82d93344c0108602300c38e6d06802c803c0edb1f307c40c60c462c3c9d01b304b914786a72ce067b09c424a3414e80326c28534f43fd02040850f74d35)) else (if page < 22 then 0x1808d2f19988db3a54f1900d4d7730003ec0fd0e1405003cd19a83cb38a055c18b06282f9c3bc3490d4b344cadc182860819dcdc60d8cd480cec04d18f8d4736f8604356cca8348c3c80f4cdd519a46760f50de00f88bff019041812908b21c3c7c7211085c253c99a3fe460b2b7cadd else (if page < 23 then 0x23bc32f107069233bc8461a38e661ff87ff187c9da206868f1a307d620407d51a349c91a184da2c20eab207868509d883f2044c4d365404220cc82938dce341aa0c0e2f94ad6210056b2770cd83270d31321004933647211d88a8a39b007031646d8302c6051b9c2af3020f023128d33 else 0x10011bd4801006868b047c2261a0805e)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x19a0c230f900d4031c3b017200e30004b2a37d81aa048487a033c0d5376c5a80528b5b025cd8715d00e502700ff1580baa02c80bd362cb9e2e74ac510ec0e7027c28b0c707023670377342469d19ac0fe0398028192cd560cf47e11b4c3fa1f8003d35b04150aa8c94218cf0b015469c else (if page < 2 then 0x21d42ff35941341a401220c0cc2233b409803f50352db427631c4dcf35a4e1a0c200e40c007ed3730afa0b9870f0fd9035303c5ff1c5c61440d48c11f98c4c219d035045903504a0d83216ce83046806307e87e9016503540d4b9f199c30204987f222d007240d435021e48a640d436d else 0x40d503540d43f332c903540d503540d43ec40d50353008c7340d461e40d503540d503540d503540d503507c5035038903540d481c40d406240d50352068cb040d4c9340d400026e043e40d503540d503540d503535fd03540d503540d503503450353608b9936246972b083d60258323)) else (if page < 4 then 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d448040d503540d503540d503540d503540d503540d503540d485c40d503540d503540d503540d503540d5035217503540d503540d503540d503540d503540d40352ed103540d503540d4817 else (if page < 5 then 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503500f903540d503540d503540d42ef40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d5035 else 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d5035))) else (if page < 9 then (if page < 7 then 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d5035 else (if page < 8 then 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d5035 else 0x40d503540d503540d503540d503540d46b040d503540d503540d503540d46aa40d503540d503540d503540d4afc40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d426b)) else (if page < 10 then 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d4afb40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d5035 else (if page < 11 then 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d5035 else 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d406040d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d5035)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d50351af103540d503540d503540d503540d503540d46a240d503540d503540d503540d503540d503540d503540d503540d5035 else (if page < 14 then 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d472a40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d5035 else 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d5035)) else (if page < 16 then 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d5035 else (if page < 17 then 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d5035 else 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d5035))) else (if page < 21 then (if page < 19 then 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d5035 else (if page < 20 then 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d5035 else 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d5035)) else (if page < 22 then 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d5035 else (if page < 23 then 0x40d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d503540d5035 else 0x103540d503540d503540d503540d5035)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x4a42232803400e006002901300900112805400e006002901300900112805401a006002901300900112805401a00700300148090011a4072029013e701b80bc04f9c05e029013ee02f014809f501680a404b1f08ec7c2331f088c7813c03e010007c03401600747813c05e01f008003e01a00b47813c05e01f008003e01a00747813c05e01f008003e01600747813c05e01f007c0340160074742331d088c7013803c010007403401400647013805c010007403401400647013805c01e008003a01a00647013805c01e007403401400647013805c01e008003a01400646813405a00f00700360120055b01d807c037d807c03600bb603b00e806ed807c03a01bec03e01d00dc642231804c00e004001900b00500111804c016004001900b00500111804c016007002000c80580111804c016007002000c80500111604b015806c01800b804800d5c06e01f00bd700f805c00f5c06e01900bd700c805c00f5c03e01900bee01f00c805fe01900b801e20090018008002200e006002220090028008002200e00600222009002800c002200e00600222009002800c004001100700322009002800c00400110070022100880340133c05e01f007cf017803c0173c05e011007cf00f804401f3405a011006da01d0088036680b401a00bb403a00d005da011006802fa011006802e480a4022009a4032011004c9008802400f48044012007,0x100f0ff90f950f310ecd0e690e3b0e0d0ddf0db20d850d6f0d590d430cdf0c7b0c170bb30b4f0b390b230abf0a5b09f70993092f08cb089d08700842081407e707d1076d070906a5064105dd05af05810553052504f704ca049e043a03d60372030e02aa027d024f022101f301c50197016a013c010f00e200b60088005b002d0000) else (if page < 2 then (0x6102c815c033e40c205902be102c815c093c40a204f008e1028813c023c40c2051027f1028813c09b4f097d3c23f4f088d380dc05e028013c09404600753819c06e02f014009e04a00753819c06e02f013c09404600767814409e00fa204f023803f5813c09600bd605b027812e7813409600bd604f026812f3c18e04f023d7027812408f4109bd0425f41096d0423f4108ed042233b097cec23f3b088ce817403e01e00ec06402a00d4e817407a01f00f007603200d4e817407a01f00f007602a00d7b01d80ac037d80cc05601b9b84666c0b603b00f8070037013005bb80dc04e0179a84be6a11f9a8446680b403a00f006a0320120053b01b80d40672f096cbc2532f08fcbc23b2f088cb815c06e01f00c005e02a0134b815c06e01f00c005e02a0074b815c06e01f00c005e0260074b42532d08ecb42232c05600f006002d01500900192c05601b007803001680a80492c05601b007803001680a80192c05601b00780300168090019ac07602f015eb01680ac017d80b405600bbc05a02b005f602f01680ae5211d,0xc4f0c210bf30bc50b970b690b3b0b0d0af70ae10acb0a670a03099f09700942091408e608b8088a085b082d0817080107eb07d507bf07a90793077d07670703069f063b060d05e005ca056605380522050c04f604920465044f04390423040d03f70393032f02cb02b5029f0289022501c1015d00f900cb009d0070004300160000) else (0xfa07903a80d6e2161b8853ee2141b884eee212fb884b6e2129b8847ee211db88466e2111b803c010007103701b00d0050b803c010007103701b00d0030b803c010007103701b00a0030b803c010007103701a00a0030e206d0348147f81bc09e02fde06b02780bff81bc0d602ffe06f035813f881bc09e02ffe07103780bff81c40de04fe206f033813f881bc0d602fe206f035813eda14bb603b00f806d035019009802ce206d02680b7e81c40da02dfa0710368137881b40d602dfa07103681afc81c40d2029f20710348127881a40ce029e20690338127c81c40d2067b0853ec2141b0847ec211db08466c2111b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020fe05f027807ff817c0ae04fbe05b027807ff817c0b604fc205f027807f0817c0b604fae852eb80dc03e01740b40540260073e81840ba01dfa05d02d8077081740b601dfa06102e816eb2147ac03600f005902b0150090018f206102c8067c81840b2049,0xbbc0b8e0b780b620b4c0b360b200b0a0af40ade0ac80ab20a9c0a3809d40970090c08de08b008820854082607f807ca079c076e0740071206fc0698066a063c060e05e005b205840556052804fa04cc04b604a0048a0474045e044803e40380031c02ee02c0029202640236020801f2018e01600132010400d600c0005c002e0000))) else (if page < 4 then (0x6682b413a08dcd056824411b9a09d0488236b413a091046e6827411a08bad04e82341179a091046822eb412208d045ce824411a08bca055026811c08c045802ac4152091044e48264122089a904c824411352099044821ea4122089043cc8244112087bf85f6fe179bf85c6fe161bf853efe13bbf84d6fe12fbf84b6fe11fbf8476fe119bf8446fc0fe04001fc0f4076037017afc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa171be84befa11fbe8476fa111be03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfa07b0368176f614bbd03e80f807b03901a80b403af606b02d80eff81ec0b603bfe07b03580eff81ec0d605bfe07d03d80eff81f40f605bfe07d03d81aef2171bc8506f2119bc03e010007903b01a00b0038bc03e010007903a01a00b0038f20770348167f81dc0ce037fe077033815fc81dc0ae037fe07903b80dff81e40ee057fe07903b819eea11b,0xbab0b7c0b4d0b1e0aef0ac00a910a620a330a0409ae097f0950092108f208c30894087e08680852083c0826081007fa07e407ce07b807a2078c0776071206ae064a05e605d005ba05a4058e0578051404b0044c041e040803a403760348031a02ec02be02900262024c0236022001bc0158012a00fc00ce00a00072004400160000) else (if page < 5 then (0x1a20cf065813f6c19e0cb045ed833419608be706b831c08fce0d7067831f2418e087023eb832418e047fa05f02f01760b205500ebe817c0bc05d82c813403abe05c02dc1640a604b00dbd817c0b805b82c812c036f605f02e016e0a604b00daf01700b50590290128034f405e02e016a0a404a00d2ec16e0b5059f702f81600af055029811d7c0b005782a814c08e0177702c015e0aa053023805ddc0be05802bc15408e0177702f81600af053023805ddc0be05782a814c08e0177602f01600ad0550290059d80bc05802b415408c0167602f01600ad05202300597a0ad0558236ec15a0ab045d782b415608be805c02c01520a605200a3a01600a90530290110028e805c02a414c0a404400a3a01700b00548290110028b9054829c113620af054829edc15e0a7043da82b41520a5de050027c134096047007b7817c0a004f826812c01ede05f028013e09a047007b7817c0a004f825811c01ede05f027c134096047007b701780a004e826811801cdc05e028013a09404600737413a09b046ee8274136095da05d0270136092045006b6c17609b045ed82ec13e09bdb04f826c117b60bb04e826f6c13a09b045dd827413608bdb04f8274137700a004c825812808800c6c02e014009904b0250031b00b8050026412c08800c6c826412e095b704f825c10fae09f04c825e7c132097043da8274132095b0050024411c08c0440043401600a00488238118010d0058028012208e0440043401600a00488230110010,0x111510e610b710881059102a0ffb0fcc0f760f200eca0e740e1e0dc80d720d430ced0c970c410beb0b950b3f0ae90a930a3d0a0e09df09b0095a090408ae0858082907fa07cb079c074606f0069a064405ee05980542051304e4048e045f0430040103d203a30374034502ef02990243021401e501b601870158010200ac00560000) else (0x2240130007f83e81ec0ee06f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07e8003f41f40f406e02f00f90007e83e81d80dc05e01f3fc1f60db05dfe83ec1d60db8003e41ec0f407402e00f10007c83d81e80d805c01e3e41ec0f40740360170078ff07b839c1aff20f7073835ffc1f20f705bff83e41ee0e7f107703b01d00d005801c2000f107703b01a00b00387f03c01de0ea07302b80dde00ef075039819c0ae0377f03bc1d40e606702b80ddfe0ef06782bfc41de0cf057ff83c41de0e7ff07883bc1d7e20ed06682b7c41da0eb066c001c20de06e03601a0060e106f03701b00d00500182000e106f03701b00a00304001c20de06e03401400608003841bc0d806802800c10107083641a3fe0df06b833ffc1be0db04ff0837c19e09fff070837c19ffe0e106f836f841be0db067fe83841ba09de106e833413bfa0e106e8337f41ba0db04eee836c19a09de106e836c13bfa0e106e836f841ba0db066fd03781b80db06502680b5c20d90648267841b20d704cfc83841b20d7e106c835c193ec0de06c035c18c09602b7803801a20ce06603200a1c00d1067033019009002878034419c0cc06402400a1e00e006883301900900287883841a2091f10688334123c20d10668247c41a20cf048f0834419e091f1070834419fdc0de068033c1940c604777833c19604f,0xf820f6d0f160ebf0e680e110dba0d8b0d5c0d050cae0c580c290bfa0bcb0b9c0b460aef0a990a4309ed09be098f09600931090208d3087c082607cf0778072106f106c2069306640635060605d705a80579054a051b04ec04bd048e045f040903da03ab037c034d02f702a1024b01f5019f01700141011200e300b40085002f0000)))) else (if page < 9 then (if page < 7 then (0xce04c0138030005ae04c00b80300059e04c00780300059c04c0070030005fe04801f8020005f804801e0020005f3048004000b200730080017c0120070008001794120010002f002400c0010002e7024009c010002d7024005c010002cf024003c010002ce0240038010002cc0240030010002f1c18dc7023404103fe07ffd03efd81efe40f3ee077f503af981cfc40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05ddb02dec81675c0afa2051cd026e48126fc07f7a03dbb01ddc80e6dc06f66033b1018d780beb405b5602ba9014d3809e840433e01f9d00ecd806e640332e0179500ac880463401b1600b,0x78c0750071406d8069c0660062405f505c6058a055b051f04e304a7046b042f03f303dd03c703b1039c03870372035d03480333031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0xf807982400f0010fe07282400fc010fc07282400f8010e507002400c0010e50560240058010e50540240050010e504f024003c010e5048004c021fc0f303f0017f80fc073002fc03cc0f0005fe07281f800bf80e503e0017940e6005f3070018000bc00730300017941c0060002ff03380fc04e002f9833809c005ce039813800bc00ce030013800be60ba01d0016e80e603a002f282e8074005e005d0180074005ce05d0138074005f305b00d800b6c07301b00178016c06001b0016d00e6034002ff02b80fc02e002f982b805c005ae03980b800bca0ae01700178015c06001700173815c04e0170016e815c03a0170016d815c0360170017cc15802c002d601cc058005e505600b000bc00ac03000b000b9c0ac02700b000be60a8014001794150028002e702a009c028002ff02780fc01e002fe02780f801e002fc02780f001e002f9827803c0059e039807800be009e038007800bca09e00f00173813c04e00f0017cc13801c002ce01cc038005e504e007000bc009c030007000b9c09c027007000b3c09c00f007000be609800c0016600e6018002f28260030005e004c0180030005,0xd2c0cf00cb40c780c3c0c000bc40b880b590b2a0afb0acc0a9d0a6e0a4c0a1d09ee09bf09830954092508e908ba088b085c082007e407b50786074a071b06df06b006810652061605da059e05620533050404d50499045d042e03ff03c30387034b030f02e002b102750246020a01db01ac017d0141010500c9009a006b003c0000) else (0x1f00f303c0197f81ca0e003f0183f01ca0e003e0183941c00730307c03cc0f0055fc07281f00abfc0f006701f80e004efe07282e80fc03afc07282e80f803ae505d01cc075ca0e005d0180075f80e505b01f006dca0ba05b00e806dfc0e505a01f8069fc0e505701f805df80e505701f005dca0ae03980bb941c00ae03000bb9415c0550177c03cc1580780167f039415807e0167e039415807c0167282b00e602ce507002b00c002ce505d02b007402ce505702b005c02cf807982a00f0028f807981e0047fc0e503f008ff01ca07c011f283800c0023e505700b8047f00f304f01e003dfc0e504f01f803df80e504f01f003df00e504f01e003dca09e039807b941c009e030007b9413c05500f7282d813c03600f7282d013c03400f7282b813c02e00f7282b013c02c00f7282a013c02800f72827804601ef807982700f001cfe07282700fc01cfc07282700f801ce507002700c001ce505d027007401ce5057027005c01ce5056027005801ce504f027003c01cf807982600f0018fc07282600f8018f304c0154031ca09e04c0078031f00f303c004ff01ca07c009f283800c0013e505d00e8027ca0ae017004f9413c01e009f28270038013,0xdd50da60d6a0d2e0cff0cd00ca10c580c1c0be00bb10b750b390afd0ac10a850a490a1a09de09af0973093708fb08cc08900854081807dc07ad077e074f072006f106b50679063d060105d205960567052b04ef04b30477043b040c03d003940358031c02e002a40268022c01f001b401850149011a00eb00bc008d005e002f0000))) else (if page < 10 then (0x37819c04fbc0ce047ee06f033e9033809f4819c08fdc0d2067e606be6067f605b00ddf02d806ee816c037ec0ba05bba05b025df02e816eb811c02fdc0ae047be057023d902b805fb81640af640ae047aa015ba055b2055e6013e605bae013e6057b6057e6055da04d006d2819406a02d013009600ad2059024d1818c06602b012008e006ca005aa0059a00592005cc027b009dc0272c05600b9600d005ce009003ca005a8017400b20059801e3002cc00b6005e005e2c703e046efd6069dfe07c03cc0fc078fc07c03cc0f8078f807983c00f0070fe07e03940fc07cfc07c03940f8078fe07281f80e7fc0f303f0197f01ca07c039fe03cc0f8065,0x7d607b50794077307520731071006fc06e806c706a60685066406430622060105e005bf059e057d055c054805340520050c04f804e404d004bc04a804870430040f03b803a40390037c0368035503430331031002ef02cf02bc02aa02990288027602630251024002300218020001e801ac0170013400f800bc008d005e002f0000) else (if page < 11 then (0x1ee0f3f5079fd83b41d7de0e7063f4839c18fca0a5f5072f68397a41cbe60ebf3073f98397ac1cbce0e5fb06d826f6c19609bdd06d826fec1ba0dbd7063825fdc1ae0c7df06b831f641ae097f706c835f641ae0c7df06c835fcc1b7e60d7db06bee833411bda0dd066f6834419bba0d1066f503381980cb045012ba81b40cc0658228095b20c9044f48364193920c7044f4832418fb20c9063e8832418fcc0d6067032018e086e5066f28327341935608f045d582341173608d045c782341178e0a7043e3825c10f4e097043e3823c10f4e08f043e3822410f4e089043cb822410f16087e6033f6073ea073f606b015ef03580af681ac0979c08e027,0x7dd07c807b30791076f074d07380723070e06f906e406cf06ba06a50690066e064c062a060805e605c405a20580055e053c051a050504f004db04b9049704750453040a03c1039f037d035b0339031702f502ac02970282026d024b0229020701e501c301a1017f015d013b011900f700d500c000ac009800840063004200210000) else (0x5a02400680109702b80ce04701f00c005e00e8003c41dc0e806682c00e17e07f02000fe06e02b813c07c037e3813c093fc0de067e304b80dc06b01780b403fc7073833e5806c01e00c005a024005dd004e007000b740130018002f1c1ae0cfdf067823fcc17c0b805b825bc00b0007883b81d00d00586f027803fa083c81e0070002c001fa0fa07a03b0179d60cd05e02c015a08c045ed0358120010002fb03681ac0be05c02c805e0290138017e81b40d605f02f016402f01680ac00b1c04e01ec0b602000e80178e09e027807800b0007083781b00d00504001c20de06d834019a0a00304001e20ec0740340161b60cf04f013803c0058e01840b602000e806800b7c09e00fd38673002ed02b812404e01700177c1ae09fe406a033015809c005ee0728340160070002f002000c205e02e014006002000880176813c04e00f0016c008003081780b005001058010006102f01700a0020e7067015809c005aa800a00300133815c08f10048013c0600200088030011e20ee0728340161a701ca0058801400600200088038019e00e503869c07281840a204fe800e5037813c05f0007c83941b00b8e5070837c19e092e505802bc15a091045ec4072f1c0ce04fe3815c09f7e01ca0bc058022c059ca0bc05802b411602cd38673072de01f008003c81d80aa038fe07c03dc1e40e606b7602c015a0aa0520233cc167f60f3,0xff30fc40f600f090e980e750e540dfd0dda0d830d510d1f0cfc0cda0c9e0c8d0c430c220be30b990b430b070a8a0a0d09b60979092f08cb0881083807e107c0079b0752073006e8069f062205e6058f053804fc04ca04a90445040903e4038d036b032c02ed02b00274022b021301f001cd01810138011300bc0073002a00150000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x6ec362e730660320098048d34673c900b601b648310e2005700bb1017e6fc02a00517e0ba36a0b03698affdac1f0078e046ed07001837783800c1ac0d360ce02769d067013b2402e8075880168034bf00ac016672324d54043001800955011400a00271819dc602769a02601234e0394098048d8a0fe07901f80c805a02b6c507f01f80e606402b5d00f007503901900a802500adf01f808003e81e80aa03c8d016807401e00d80480152e03700f806002f013003b6c19e0cb064021b201500980448218011980ac04e023411400ccc056024011a08a00647007802000e804c019fc08003f81e80bc04f01f00ec06002f016803a000f2070837019e0a004901c00c004f00f5d005d0260074018aa804f00f803c0096007002000c205e02e013c040011aa811002800c005202000e804401c004eb06d82f81780bb055026afc08003f81cc09e03eaa811002800c005a02000c804401c004f605f02e016e0a604b5540a701b80bc057028013c03e01b00b8038009e00ae04001c40dc06c02800f806002f015003b7817c0a004f825811dbb8d8a0f3aa8110048014006002d014808002200e0024001c20dc06b831c1413403980f007003500a4001e20e106c035c19e0a08c015c0700350100074032008ce60cc06401c40a204fda06b01680ac005e7c0ea07369c07281c40a204fddc6c502d015a000ff07d03b81bc0beaa812e05701b807c03001780b405200e00255402780bc01e004,0x10af109710581040101b10030fde0fc60fa10f890f710f590f340f020edd0eab0e860e610e3c0e170dff0dcd0d9b0d850d6f0d4a0d180cbf0c730c0f0bb80b610b0a0ace0a850a3c09f309a909120887084808090798071806c2067805f805af0515047e043504100383033902ef0298023401e801ac01870148011600cc003f0000) else (if page < 14 then (0xc900bf05781780b8022010007401c00c88014005e02000880380195500dc05e02800bc04001f0088038018004ba011e04f017804402000d005801d2e01d80bc05a0260076e02741340940460073a11c0c1d40e607201935883cc0a98801e20cf05f02c01540a60175f028813fa01c5c0d406680039419e0b0038013ee8027804401e8003b81ca0b00384001ca0d005801c23c05e01f008003e0160076ee36283681ad2c03580f006002d0120033a11c0c1c806a03301936283f81e407e032017c09e01f8003f41e40e407083781a00a00490182aa04b80dc06701f00c005e02d00700137814409fd08d8a0e4070031c0cc064030015808fa70ce604c02477037817c0b0057828013e08e017007ae8038013c060011007b6c19e0aa04f823011600ae406a03301900b405602a00880251703901a80cc0640117203201680ac05402601200240048d81c80b405602a004ac20d603b01780b0057023005ae20c803401600a00490230022c20c803401600a00490230022e208a02500a803400e006002e7608a02500a803400e006002e3e08a02500a803400e006002ed4027013001c00c5a82bf827003969813801cb5057f04c0062d30260031600aaa09204800480215f81240900090042bf1554124012ed474107901cbb41cfc1e4072e860f203974307801c38183a81cc0e403501980c9d08e2e0ea07301a80cdd08e060ea07201a80c9d001d40e6035019ba11c0c1cc0e40330193b483f81f007e03c76907e03e00f8078ed60fe03f76b07e01f3b51d0f6283681ac05a02b6ee36283580adbb81b40d602d015b771b141b405a,0x126c11ec119511081095104b10020fb60f910f2b0f0a0ed80e8e0e5c0e1f0de20d8b0d590d020cb60c500bd20b520b310ab10a7f0a0209b6096008f108a7083807ee078a072606c2065e05fa059605570525050004ce04a9045d041e03ec03ba03880363033e02e50299024d020e01c201830144011f00fa00e200a3007100320000) else (0x1e4072035e406a019bc03e010007d03c81d80b0035e406e019f203900cc201d00cc201f00ce10108067f80fc05ff80bc03fc406202fbd05682768413a091a104f8276fc1760b7bf05d82befc17609fe106f03601a00b1030708284133c20a104ef0828413fc20a1048ff82fc16ffe0bf057c041fe0fdff05f82ee020ff070ff82fc13f0107f83c68008001f00f00700300107d01e80b7101780b710168047d01d80b6e00f004001f40e206e02800b7880c405bc80a4033c80dc053c80d4053880a4023e4072029c405a029e2031014c081f40f30207f03efd01e80ee040fa0618103e81c710178046100e804708084023080640230807c023c40620118002f81780b80580282020b9b9050de82e6fc173720b1c202100ff883b81d80e106782c00e1fe0fa078837819e0be03f71c19e04f,0x9850964094408e008c0089f087f085f083e081d07fd07dc07ba0798077607540732071006c706a506830661063f061d05fb05d805b605930571054e04f704d604b604960476041203f103d103b10391037103500330030f02ed02cb02aa0288026602460226020501e501c501a4015a0144012f011a010500f000cf007900230000))) else (if page < 16 then (0x1720b704cfa02d00efd01e80760407be80e604073620ad054dc82a4133f20b905afc82e416ff20b904cc041fa0f9b10548246c415a091f10588247c41620a9f105882b6100f80770808403b880879010fa02181010d882bc15b620af048df82dc15fe20b1057fe021fc063f80f6f416a09dbd058de82d415b7a0bb056fe82f413bfa0bd056fe82f41774209d04cd0827c13342099048d0827c123620a1bd050c081fc0e302071030c081e40e37e0b704fdf82bc13f7e0a1bf058df82f7f80fc077fc07e01f8103f8186020a18082c6020bd8082fe020f1070c041f20e18083e41e30107e8386020fd078e7832c09e04b,0x77d075b073b071a070506f206dd06bb0699067706550633061005ee05cc05aa0588056605460525051204ff04ec04d704b504930471044f043c0429041603f403df03bd039b037903570335031302f102cf02ad029802830261023f021d01fb01d901c401af019a0179015801360120010a00f400de00bb009800750052002f0000) else (if page < 17 then (0x1c5c1fc0ea07301c40de04faa8110028013c060020008803000900070837019e09f0380182fc0fe04001fc0f206702f00fbf80fe07a03881b80bc02f013003b2405001740b604000e006002000ec041fc0ea073038419c0af05302380dc02e8003c41ca0cf057df01f808003e81cc0b801de3839c1933c05e02e00ec04001f00e80380190007e83d01d80db056c001fe0e5070833c0e1fe0fd07a03b01c20db8003f41f40f407882b6000e506782c00e10007e83d01d80db05e01f2e00f003c81c40dc06702800c34017a0910458223a085c02020f203f01b80ce0500184001fe0eb06d833c17da70b4e0e501176b0bf03f80ec06e030813c05fd042e00f207802000e406e03401400615f812001000274238185c01e00e404001c40d8064028013c061e20cf050024411c08cc7058028012208c0438043c41dc0e80708247f41f40f407603700f9e008003881b80d805c02801340940300064780fe05b027807c03a0110077282840c001e009c001fc0f2050013c06002d00e8047601920a90500264128018aa812e037013c07603001780b40090007f03c814006002780c005a01d008d5409704780dc05e01800bc04001f0070012fc0fe03f81cc0dc05e8f01fc09e01f00d004401dfc08003f81e80dc05e01f00f00700300105f81fc07f03d01d80dc05efe04001fc0f206e02f00f807803701800832402e816c03fde06782bc14009f04d007aaa04400a004f01800b403a0110024001c20de06e033c1230007083781b00cf048f6b07f03e01037007802000fe071036013c023f808003e81d00e206e034017005b7003c81c40dc06c03380c26803b01b80d400b5c08003700f807803701800bc0540290104b815c06e03580f805e02d0074401e00a80480080022005d0056827412208eee05f02bc14c0910475f80fe07603701840bc01fe106782f813e096047007b681ac0bf01b00b800b0005e01f00f0070030010007c03400e8e00ec04001d00d0016e416a099,0x1689163015bd156615021492141f13941357130012dd126d122311d911901146110910b2104e10120f9f0f550f230ebd0e3d0e0b0d710d280cd20c960c4d0bc30b5f0b230ab20a5c09e9096b08de0894083d07b3075c06d206a0064a05d7058d0543051104ad043d03e603a9031f02bb0264022801df0188013200e9006c00220000) else (0x3941780b005682ab1c17c0b005782a810e02ee060f2011df81fc07f03d01c40bc04f01f740381c7813c05e01d807c03a00e8f01840bc03e01d807c01c00bb002000c2057028013c033d00b805802a414808888013c09202900f8046f815c03fd08e060e403881bc0c802f8f017806e02000f801eb810007b03881b80d605001f00bc01d5c08e007b002000c205e02a8082d3027010e01f00d8013701780a004e8268129c7073821ebc11e087aa814e03701ac0bc057028013c05e02b00255409782780dc05e02b814009e03e010007c01c004e004001840bc05802800f807803801800837819e0be04f82681239cc1cc0da06b027012405602467306d015c098048d360f3067015f941ac0ce0435a806f033c16e0a004f826803c018ba009e00f004b801ac0cf02b0134044020bf00ec0520274122071018f4108003941b609d03e74107e03940f9fc07f038816c0a004f010007c02200c8f01780b603b010007c01dc80d606781680ac04d01176a38183c81c8064cf03e81c409e04d02580800230007e83e41d00d805a81e2000e205d027813405e020008f3f07f03f01e407e03e57e08f02480bc03e01d80dc04001f0070012700ac04d0114001ca0cf04881c3a11c5c1d40e603881bc09fd08e060e403881bc0c804fb883f810007f03701780b602000f803ac20fe04001fc0dc05e02d808003e00ed006782c013e0910440042bf058413c092037017806002f010007c01c0049c02b013404401def068833e020de04f825811601ee0617e07f03e01e40e403f81e80e406a032017b781760a004f825811601ed6069b06b813aaa04400e2050027808002200c002440120071028008002200e006580049024009e01f009003c009fc0e2050027808003e01a0088032fc0fe04001fc0f405e02780be000fd07d03b01b80bb03e71c1ae0c9,0x14fa14be1468144313df13c71370130c12b5126c1222120111a8115e10e110c01076102a0fe10fbe0f9c0f0f0e680dde0d950d2f0cf00cbe0c8f0c1c0bea0b940b3b0aef0abd0a4009e90993095408f1089a083707eb075e072f06f20699064005c2054404ee0454041803f603ac031202bc028a021701b3014d00de007a00230000)))) else (if page < 21 then (if page < 19 then (0x2aa839415c092017008aaa04400a004d01800a404001100772808c03fc40dc06c02800f806002f016808e5807d03880c005a023e506782c010207fe82100072836c17607cc400f1072833c160092017004802169c1f00e503c5802aa839412409000864807282f01700b703e80f63c0fe072818407c02000f804f4e0394120010e5070024004201fe505802a4132091f807283641ac098d3817007282000e206e03400c26c0b601f00e006e026009df807282fc06e02f013df8097039417e0b603700dc06002f013580049024009e02f009003e3c05e01f008003e013b002000c205e028013403b55025c06e033813c07c03001780280097e04001fc0dc05b02780ef8183c81e00e40386ee339833809f5f8220090038813c0600200070030009fa0f1072035c19e0b0e3835c10f74013809200e64809d02e805e02d009f801c40dc06102f014009203001000272418e0bf048823b5c18e0be050027c13401eb001f40c205b028013c041bb8d36013de04f025dd008f02780bc03b011007401d7007802000fa071037014005bd80ad055029011802c8f017809e02f010007c035fe0ee06d827c12c08eb882000dc06102b814009e04d010003ac007d03081780a004d0106803241600990488232b810006e01d80e006002f016808001db10ce7bb8d8a0139702b80dc03b01780b401d1e02b80f804001f00c803b30138090046822b4017e0910470223f80fe07103081780ae05002780f803e00e8882000c205e02b814007c01f0077f02000fe06e02f016c07602000f803a000e206e028013c092030014807c023de0df067e102f815e3806102d80ec03a00c8003841b60d806802800c1b80bb050027413408cd706382f814009f0475d82bc15a02e,0x13e213961323130112921248120c11c0114d111b10cf107610120fe00fa40f680f2c0ec60e6f0e230da30d4a0d000ca90c290bd20b930b610ae10a980a750a4309f7097a093e08e80891086c084b07e50781073806e10698061a05c3057a04fd04e504c00469041203d6039a0310029f022201a501830162011800c10078002f0000) else (if page < 20 then (0xfe04f02000fe07a037017809e01f00d0047981ac0cf064031c10c04ffa05f02f01760aa04d7f83e81e20cf04fdf010007d03981b007955025c0ae03700dc06002f0168038009bc0be05b827c13a08e00f55408f02780ae02f010007c03a00e00257e0be82480b805001e00c005202000e804401c0048e017007802000e8016c007103081780b804f0107103701840bc050024808002200ed6069b073813ac008003c81840ae0500104001fe0f607903901bc0cf05f4001fe0fa07903901c20cf05f6f02f814009f04e826411c01e8003fc1c80d7067828013fc80d706782c01400990488042e803c81e20e106782f812402200f67827c12408fd706782ec14009f00f4001fe0e406b833c177a00c905682801240910470042fc04001fc0f2056028012004f018008803a004c900d7067828007402200f62006d833c14009a017008803d8801dc0cf05f02c015409201767824812208fba05a70116782bc12408ff207883bc1c80cff205d02d0166092ef06782bc0e00059f04e826c10dd40e605700b800bd40ae05602ac11402aea05d02b81580ab0157902e816c0b304900cbc81d40e60727502e81580ab04500aa48114086fe07d83c81d40da05d7f03c816204f0168074023d08e060e4037819009e02fde06d028013e09c04b024811c08ad004882381180880085d827c13a09604751027812f629a6c1e60bb04f81c00c005d00ef982ec13e09d01d6c52aa04781e609e02f00ec04001f0070013771a6c1e755009e011007ec5079804ffc1e20e5057d8012207103081580a004f026807f8419e0b00488238119ca0e003881bc0c004fb001c40c205e02e014003fca0b0056827411802cafe0e5058023005802200e7c83941c2099aaa0e50560248058022,0x1404137a132412db129f125511d5117f10ff1058100e0fb70f480f160ebf0e5b0df70d940d3d0cda0c670c380bef0ba50b420aa80a4f09e909830954092f090008c40888084c081d07e10798074f070606d7068e066c062305cd0574050404bb047f045e03eb03af032202fd02cb02a60277020601bd0174011d00d4007b004c0000) else (0x79035819e0bb050027c11c01ef207083741b20cf05f028013e092047007be41e40e407083741b2092e1068833c14007000f5d027807401e8003c81c80e106e833c1900a004c824bc81be0cf04f824bc81c20df067824bfc1e40df067824b620017c41c80d1067f203841a20cfff07203841b80cf05072034419e0918003901c20d70678280133c20de06e03581a00c80500262000e407083781b80cf0500183c81c20df04f824be01b20d606402600b1f80dd06d0330139c80cc0647903681ac092ae04000f807803701800bc054029010003be81760b2055026807588025e10005f02c014007d03881b80a003e01b80c004001de847030bf03f81c808003f81b80da069032017807d7007802000e206e036013c023c20cf05802bc12208cb804782200fe06781fc0fa07a03881780a804f02400f807802000f80463c05701f007c03200e8003841bc0cf056027011a08af9072833c1600709702b80dc03e01d80c005e00e005d3819c06e02f014009e01b005f4238184b81fc0e403f81e80e206e032017807603701800bc01d0007c83d81e80e805c4802000e206e03401840600110060023a11c0c29c0e403881900bc04f025011802200e9602b00d803c01800b400b0007f83f01ec0f207503901bc0da067fc02000f207603881b80b005001c00c00537e01d00b80580298110028bf212e05d02b80e206e03580f801ddac2000f60740360170078ed617e08083f81c208003701ac0bc057ed617e07f02000f406e02f00fac008003081780ae050024808358804ee802b813002e00c5f810007f03d01b809e01fbf05f01fc0fc04001fc0fa07a03701b00bc05cf206782c413e09a00f4b015806c01800b405401d0067103081780b8050027808002200e0067982f81780bb045ff83f41ca0bb91047821e580ac03600f007603001780b40193e092048823fcc1e00700108047621a68aa80cf027001362155019c0540024f02000fe071034013c03e01a008f083701a00cf04f827413208e,0x16cb166815de1588153f151014921456141a13de13c613971368131f12f01299123611d21196114d111110ef10c010360fed0f2c0e850e210dd80cf20ca80c440c080b970b330a650a1b099e090408ad082f07a5074c06d906800600059a0536051e04df048803f003a7034302c7028b025c023a01c9019a015e011200d300630000))) else (if page < 22 then (0xba00d706382c413a086011007bc81c20af050027c12c08ede06382f814009f043807ba1071c2e00f007282000fa07103301680a004f0184001fe0fa07b037817da681cb5f8aa8110048013c092030010007401c00493fd07903c41c80cf05801c22004f02680b404001f008c001c40dc050027813405a01f008c001f20f1077039019e0a9e2c0e4002f203401600ad054828012208e00879037819e0be04f827412408e00f78839019e0a004e824812208e0084001e40f1072033c1600add620d603c81640335c09e017007bc819e0be057027412408e017007ba083c81d80cf05f81c80e1c80cf066024411808700872033c1600a004e824812208e8003c81c20dc06782481230007903901c20d70678280124091046eb102d01580a97401fe0f206b033c13a02200f5d0079036c19e0be050027412402200f79036c19e0be050027c13a09200f4001e40e4070836c19e09db4c0e406782c01400910470184042010e4067832416009d0490246bf039019e0bf0490230024010e1050808803c0100025f908083b819e09e03f80fc03dc80cf06482bc13a092048f203841bc0cf06682c413b69c1b60cf05f028011c08b011007a000ff072035c19e0c605f0246000ff07903b81d40d606782bc14c087f206782f813e096049024411dc80cf05802801240910460043c81c80cf05f02c013e0920488042000e4070835c19209ff206782f814009f04d024811c01e8083c819e09f04d024803dc80cf06482b41400920488042000e4070835c19e0c90504001fc0f203f81c809e03001680740230007883b81d80e406782c00e1ca06a03301900a804c024008800955413c02200f004b4d83f81e407e032004efc82b805d6a4045744150028ba20ac0165a02b806802ec420b601b62105d00eb771ac6d3827804401ed620da02d01535883580ac054,0x150c14a6145013fa1353130912f11264125c120611af113f10e810c310530fe30f730f1c0edd0eae0e3e0de50d8f0d2c0cd50c570c250bbf0b3f0acf0a7809f809a2093c08f3088d083707e1076e070a068c062905c60556050c049c044503e2038b030d02a9023901fa01ae01890171014c012700f800d300ae0096006400320000) else (if page < 23 then (0xce617007803940fa07203700c2aa013c03e00fba057e056823404201f00955407282c415c0ad03e81b805c01fe106782c015a0a0048822efc04001ca0e105f02f01700b005680b3941b603f016007ffc1f20e507082df9416c03a01b00b805992007402e0167283801b60a003c814005801ee846730b80394100079038814007fca0e006d828010007902880b3e01ca0e006d82800c2051016007f941c00db050022410007903081600ae03e016007ee00f004001e40e206e02800a7941c00db05c028011007902c00f8059d08e2e0e504001e40ec07102c0140053ca0e006d82e014008804001e40c003e016007fb59d08e2e17e07f039410007902f015c07dca0e006b027812e079030816007c02c011007f941c00d604f02000c205802b00f804401f00b67307283580adf00e006c8358191ca0d605601580590007282000e006102b80f805802200fd7e2aa039413c09003c81c40c20570280078019ca0ad0508264059ca0e006d826007c02ce820f807281e3801b20d60640263a11c5caa81700a704b81e00e504001b80bc05702800f805e00e0027f83c41ca0e006d82b414007d01674238b83fc1ca06f0164001e20ee07282b7fc1fa0e506d82b6000fe07903701840bc057028007ff41ca0db06781c3a11c5c1ca07f037e7307281840a3ca0db04f80b3f817408003f81e80dc05e01f00f007602a00d7f03941ac0ba05b00ffa81740ac055822b9413e08f043ed82f814009f04b023ba083941b60cf05e02c01035f8aa80e506782f81600ac04f822801e004ea05d02b815608ae506d80b0047ca0db05f0280047ca04ef907b03941c20b8c4057e072822c0e203100276b07703941bc0db03f01f2c007103081780b005001072833c17a070ba00f206d833c17c091045808803d7e02580d005802b012208e03600a80431e03f817803e016008803bb81ca0e105801c3f41f40e5070836fb584001ec0e506c01e3c81c20be050027c12c08e,0x164c15e615b4155b14e81492141213d6139a1351131f12bc124911e6117610d2106e0ff10f710eda0e4d0db60d1f0ced0cb10c750bf70b5d0b210ad80aa60a6a098f091f08d30896085a07ea07ae076f073d070e0677062e05f205c3057a052104940458042903ed03d8039c034302ea0293026401f10171011a00de00a200560000) else (0x2d415fcaaa0fe07283581740b0056824810007d03881b80b403e01e00ec05802a011007c0095541ca0ba01d008bf81e00e505782b415408a03700b8059fc0e505d02000fa06e02d015807c03b015008803e0060027f83941b602e016007f941ac056002f282e80fa07103701ac07c03b0150068017740afc0e505802b411c088016008403f5502e209e037015c0a004f01f008003e004,0x4b20389034a02cd020f01c60197010d008d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1481 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4097 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x100000000008000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000002000400000040120000004000120024000040000005800140480000010
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4098 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4098 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4098 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4098 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4098 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4098 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4098 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4098 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4098 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4098 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4098 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4098 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4098 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4098 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4098 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4098 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4098 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4098 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4098 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4098 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4098 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<4098 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<4098 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 9, refAt (1472+i.val)<4098 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1481) : refAt i<4098 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4098, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1481) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4098, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1481
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x407819f8101e0ad2040785c48101e0c6e040785b98101e165e040782a48101e0ace040782b28101e080e05b9822f816e60cea05b984dc816e60d3e05b9833b816e60cb205b982c5816e616a605b98249816e6150e05b9824a816e6092e05b98599816e616f205b98236816e6039a05b980eb816e603b605b9825a816e608ba05b985bf816e60fb205b98030816e60c42005e822ec19d408bb0677022ec196408bb04b5022ec15a408bb045f022ec1a7c08bb058b022ec124c08bb0a87022ec125408bb0497022ec2ccc08bb08f7022ec2c6408bb0591022ec194c08bb034b022ec290408bb06e9022ec2d1408bb078b022ec2cdc08b904b582c5812d6092604b58543812d6163204b58296812d60a5604b58198812d6166204b58307812d60dc604b58332812d60f1605a08236c2ccc08db07270236c165408db033f0236c15a408db0b190236c18dc08db05670236c159408db0a1d0236c06fc08db019b0236c062c0d310407825a8101e0e4e040782508101e0b2a0407819f8101e0ad20407858c8101e17120407831b8101e16e6040785978101e0a92040782b38101e0aca040784808101e0fa2040782dc8101e16da040782368101e0cb20407834f8101e0b16040785a98101e0926040785438101e092a0407824b8101e166604078203818c6143a063180df818c60336063180c581a62080f0af10203c2c64080f0b6d0203c1964080f0b530203c1644080f06530203c2a24080f06730203c19bc080f04070318c11b40c6303d10318c2df40c6301cd0318c075c0c6301db0318c29140c630631035bc1adc10fb07d9043ec1c5c10fb097105bf41ade163206b785b681ade0cb206b785a981ade0b2206b7832981ade16fa06b782ca81ade067e06b782b481ade0c6e06b782b281ade0a5a06b7829581ade00c206b7802f81ade061206b7801a81ade006606b7831081ade16de06b7832b81ade0c1e06b783ff81ade047a06b783e681ade0c4606b785208161a0b730af102dcc1f440b73072702dcc2c640b730b7d02dcc16540b73033f02dcc15a40b73063702dcc2dcc0b730b2f02dcc15240b73052d02dcc14ac0b73072502dcc067c0b7301d502dcc1adc0b7304a502dcc128c0b7304b702dcc12e40b7304bb02dcc0f940b7305a502dcc2e1c0b73067d02dcc1a7c0b73049302dcc16440b73065902dcc2a1c0b73065302dcc19dc0b73049502dcc19cc0b73049702dcc19bc0b730b3302dcc07040b7301cd02dcc071c0b7301db02dcc23d40b73038f02dcc261c0b7301f902dcc2dec0b7306a702dcc00940b730a4702dcc0cc40b7309bd02dc41ade16e606b7839281ade0e4e06b780cf81ade03aa06b783e881ade163206b785be81ade165e06b7858e81ade0a9206b782ba81ade0ae206b7843e81ade16c606b7849b81ade069206b7849a81ade167606b783c781ade11fe06b782c681ade04a206b7818c81ade0caa06b7818181ade009206b7835b802fa126f0af1049bc2c64126f0b7d049bc1654126f033f049bc15a4126f0637049bc0704126f01cd049bc23d4126f06af049bc261c126f01f5049bc07e4126f0655049bc1a9c126f004904ff421f615e2087d80cf821f60e4a087d8393821f61632087d85be821f606ae087d82ca821f6067e087d82b4821f60c6e087d82d0821f602a2087d847c821f6039a087d80e3821f603ae087d80ed821f603be087d847a821f60c8a087d849b821f60d5e087d84c3821f603f2087d8181821f60d4e087d838b821f60e2a087d807c821f2126f05a1049bc2c64126f0b7d049bc14b4126f052b049bc2154126f09c5049bc124c126f066f049bc2a04126f0673049bc132c126f0677049bc1964126f060f049bc2dfc126f07d9049bc0184126f0621002f412d60e4e04b5858c812d6094204b585be812d60b2a04b5819f812d60ad204b585c4812d60c6e04b585b9812d6165e04b5858e812d6152604b582a4812d60a5a04b58295812d60cd604b584e2812d60cde04b58547812d60ce604b5854a812d60cee04b58480812d60fa204b5832c812d6151204b585b1812d616a604b580cf812d60b4204b58265812d602a204b5847c812d60c1e04b580e6812d603ae04b580ed812d611ea04b585bf812d6130a04b58358812d60fb204b5838a812d603f204b58030812d600be04b581b68188209430af10250c2e2409430b730250c2c740943052d0250c14ac094309810250c25fc094309010250c1f4409430b8f0250c1c94094306d90250c1c9c0943019f0250c0754094306a50250c19ac094309c50250c2d8c0943066f0250c1284096b0673025ac12dc096b04b9025ac19dc096b067d032c40756163201d5857a807560ad201d582598075609a201d5825a80756126e01d5834f80756018201d5824a8075603aa0b8b824b82e2e16660a1c85b1c0d2c16c70b7305b1c2c7416c7054905b1c2c6416c7057105b1c215416c709c505b1c124c16c7066f05b1c2a1c16c7067305b1c125416c7067705b1c23dc16c7065905b1c2d4c16c7059105b1c194c16c702d505b1c21c416c70a4105b1c1c1416c7071105b1c1e4c16c70b4505b1c199416c700fd05b1c2d8c16bd06d9857881b6615ea06d9819f81b660ad206d9834681b66152e06d9824381b660d4a06d9835181b660cd606d9847b81b6610aa06d9824a81b66150e04928250c2bc4094305a10250c1c8409430b1d0250c26040943097f0250c240409430b8f0250c1f44094305950250c0cfc094305690250c2c6409430b890250c18dc09430b730250c2a4c0943066d0250c15d4094305710250c05440943019f0250c12840db301c1036cc0c640db301c7036cc24bc0db30b8d036cc0c0c0db301f1036cc25b40db30717036cc1c540db300f9036cc00540b450637808f81b620803063702004128615e204a1839081286163a04a185c78128616e604a1819b81286172204a183528128609420b8b826682e2a17230af105c8c1c8417230b1d05c8c2e3c1723072505c8c260417230b7305c8c2a4c1723033705c8c15241721) (ReplayFast.packedGroup 3 0x44d833f811360662044d8304811360b3e044d8371811360b42044d83c58199a080f04a10203c1654080f033f0203c15a4080f0b190203c2e24080f06370203c2dcc080f0b2f0203c1524080f052d0203c14ac080f04070226c196c089b03af0226c114c089b0b4f0226c11340c6306730318c1a7c0c6305910318c19dc0c6306530318c19640c63058b0318c124c0c630a870318c12540c6304970318c2ccc0c63046d0318c07340c6301d70318c076c0c6306210318c16e40c63060f0318c12d40c6307cb02d0418860b160621824981886150e062183ec818860e0e062185bf818860cca062183c5821c20b730b7d02dcc01840b730621002f4101e0e4e0407858c8101e0942040785be8101e0b2a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4870229c1a8408a70b730229c2cbc08a70b1d0229c152408a7052b0229c0d2c08a702d50229c21c408a70a410229c2c3c08a70b070229c1c4408a7078d0229c1e4c08a706910229c163408a70b470229c11f408a70b510229c096408a709ad0229c0c2c08a700fd0229c2d5c08a70513010941136092a044d8543811360926044d858c811360b2a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb890229c118c08a70b190229c0cfc08a705950229c15a408a703370229c192c08a705910229c194c08a709c30229c115c08a707d10229c159408a705670229c182c08a7) (ReplayFast.packedGroup 0 0x229c2bc408a7))))))
def a0 : List (Nat × Nat) := [(234,0x1ca0ba04001fc0f403e01e00ec03e013), (512,0x4701ca09c01e008002600c), (515,0x3941b607f03e80b805801f), (550,0x3810394160051), (553,0x3c41ca0db03f00b805801f), (558,0x1e20e505802b810007f02f015c05c01f), (566,0xe847170bf03f81ca07f03e815c07c01f), (592,0x15541ca0db03e80b805801f), (602,0x3398394160051), (732,0x5540a7047813c06e02f015c0a004f01f008003e004), (784,0xce6170072833c15e07d03901b804201f), (795,0x1b141fc0f2032017c09e01f), (876,0x55507f03940fc022), (1179,0xb4c57e2aa03f81ca0b0056827810007f03d01b807c03b016007c024004)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc381818030e16f600c3837d8030e168e00c383538030e051200c384e38030e03c202028055c2bc401570b730055c2c64015705950055c19fc015705650055c159c0157060b0055c15a4015700ab0061c030c020305a10080c031c020304cb0080c1644020306a10080c194c02030b350080c2c3c020304550080c1184020308bd0080c1f7c020302d50080c21c4020309c30080c23dc02030a410080c163402030b070080c1c440203078d0080c1e4c020306670080c1a3c020309ad0080c0964020300fd0080c144c16bd00c7819b8031e0a9200c782ca8031e0ae600c782b88031e0c0e00c785a78031e092a00c7847b8031e117a00c783c1821a201870af10061c02ac018705950061c0cfc018705690061c2c6401870b890061c18dc01870b730061c2cbc01870b1d0061c0cdc018705490061c15d4018705730061c15c4018705670061c1594018700c30063c181c018f0b4f0063c2d4c018f064b0063c2e1c018f04950063c1964018f01510063c1ea4018f04970063c23dc018f06770063c2db4018f08bd0063c19cc018f06750063c21a4018f07b90063c19bc018f07d10063c1e4c018f07e90063c1e14018f058d0063c0944018f09c50063c2d14018f06650063c0c0c018f066b0063c2d9c018f00c70080c1a94020309370080c2df4020306550080c142c020301a30080c23cc0203069f0080c1a64020301cd043c4031e0e0e00c783d48031e163200c782598031e096200c785108031e12d200c784438031e16aa00c782498031e025a00c784b38031e020200c784c78193201870af10061c02ac018705950061c0cfc018705690061c2c6401870b890061c18dc01870b730061c2c7401870a930061c19b4018705730061c15c4018704cd0061c1644018706530061c030c018f01510063c1ea4018f00c700c5c22f40317018b011ec178c047b00e5011ec18bc047b0889011ec2604047b097f011ec1f94047b0597011ec21a4047b09ad011ec1c44047b0793011ec1fa4047b0785011ec2d14047b0b47011ec2cdc047b01e105ad4062e0156018b80638062e117a018b80618062e0f52018b858c8062e02a2018b82ca8062e067e018b82b48062e1712018b831b8062e16e6018b85978062e163a018b82968062e0a56018b80b38062e151e018b832d8062e0ce6018b833b8062e0cb2018b83078062e122a018b82288062e0f0a018b85828062e12e6018b845f8062e06aa018b82278062e0832018b80e08062e039a093280b3c2bc402cf059500b3c0cfc02cf056900b3c2c6402cf063700b3c2dcc02cf057500b3c15cc02cf057100b3c21a402cf07b900b3c1c4402cf079100b3c1e4c02cf07e900b3c1e1402cf058d00b3c094402cf0b4500b3c2d1c02cf09ad00b3c0c0c02cf0b6700b3c2cdc02cf018500b3c2d6c02cf01bf00b3c0bfc02cf01e100b3c071c02cf03f900b3c2594004900c785788031e018600c783d48031e163200c780a88031e099a00c780558031e0b2a00c7819f8031e0ad200c785c48031e0c6e00c785b98031e165e00c7858e8031e0cfe00c782b38031e0aca00c7847b8031e092a00c785438031e092600c7842a8031e0b1600c782d28031e0c1200c783358031e0cb200c783528031e0cee00c785b68031e16fa00c783398031e0cea00c7848a8031e0cde00c7832d8031e0fa200c783338031e126e00c781aa8031e034600c785828031e0d2a00c780c58031e037e00c780e68031e03ae00c7847a8031e0b7200c782108031e16f609868061c1594018705670061c182c018705690061c132c018706a10061c02ac018705950061c0cfc01870b190061c2e24018706370061c2dcc01870b1d0061c15cc018705710061c1a34018703e90061c115c0187048b0061c118c018706d90061c1a8c018708690061c1ee4018709010061c1f4401870b7d0061c23dc0187035b0061c1fa4018707850061c1634018704710061c1134018706910061c11f4018706550061c1c1c018709e50061c04b411e500ab85c4802ae16e600ab8597802ae163a00ab819b802ae163200ab82ca802ae067e00ab82b4802ae0ace00ab82b2802ae094200ab8203802ae0d1a00ab8243802ae0c9600ab8351802ae08a600ab82d0802ae015600c380a78030e029606948055c1684015704870055c15a40157068d0055c1a8c015708f70055c125401570a870055c124c0157058b0055c1964015706770055c19cc0157066f0055c21540157066b0055c115c015704630055c2404015704710055c1f44015703e90055c2bd40157033f0055c2a5c01570b190055c2df4015705950055c18dc015705750055c15c4015701670055c1da4015707bf0055c108c015704650055c1f74015709330055c010c015700670055c031c015700ef0055c02ac018705970061c092c01870b150061c24bc0187030304a4402ae15e200ab82b4802ae120200ab83df802ae137e00ab83d5802ae0f3600ab8386802ae0b4200ab83e8802ae11ee00ab8226802ae092a00ab8543802ae092600ab82c5802ae0cb200ab8392802ae163200ab82c8802ae0ca600ab84e1802ae0ace00ab82b2802ae135a00ab85c6802ae0caa00ab818c802ae049e00ab85c2802ae018600ab834a802ae0156023d82d5808f60cf2023d8075808f6047a04ad82568167e04da059f84468167e0a22059f810381a9a02cf0af100b3c168402cf072100b3c121c02cf056900b3c1a3402cf06a300b3c23dc02cf044d00b3c125402cf0a8700b3c124c02cf058b00b3c196402cf067700b3c19cc02cf066f00b3c11c402cf072500b3c115c02cf03e900b3c2bd402cf033f00b3c2a5c02cf0b1900b3c2df402cf059500b3c18dc02cf057500b3c15c402cf056700b3c159402cf08ff00b3c163402cf025100b3c0c6402cf065500b3c0c0c02cf0b7b00b3c012402cf0b8100b3c2e1402cf006100b3c1a5402cf006700b3c01ac02cf00c700b3c1ad402cf088d00b3c02fc02cf00dd00b3c1a9c02cf064d00b3c07e402cf013500b3c108c02cf005300b3c06b402cd) (ReplayFast.packedGroup 4 0x1870af10061c23ac018704cd0061c2c64018700ab0061c006c0187031d0061c2dcc01870b2f0061c2c74018705750061c15c4018708f70061c1674018704950061c2a1c018704930061c21540187058b0061c16940187066b0061c1964018706a50061c19dc018706730061c19bc0187065b0061c030c0203076b0080c18240203012d0080c0404031707e500c5c1a9c0317071700c5c1bec031708d500c5c0c0c0317009d00c5c0c64125d012d8578804b6099a012d8335804b60d4a012d847b804b6092a012d8543804b60926012d82c5804b60cb2012d82d2804b61632012d82ce804b611d6012d800d804b6063a012d82b3804b60aca012d83b4804b60f7a012d8357804b60cbe012d83ee804b613e2012d846a804b601de012d804e804b6147e012d846b804b612a206948080c2bc4020304cd0080c1a94020308eb0080c2c640203001b0080c0c74020305750080c15c4020308ff0080c0944020303190080c2dec020308d5004e4030e15e200c3847b8030e092a00c385438030e092600c382c58030e0cb200c3833b8030e0ce600c3832d8030e0cde00c382668030e163a00c3842a8030e0cd600c383528030e0b4a00c3858c8030e015600c382ce8030e0b2200c383298030e11d600c3800d8030e16e600c382ba8030e0ae200c382d08030e161e00c383ef8030e0b1e00c383748030e04a200c382268030e135a00c383c98030e0f16))
def a1 : List (Nat × Nat) := [(85,0xe506d80b805801f), (97,0xe800e506d815c05801f), (99,0x1e20e506d81f00ac02c), (179,0x74107f03f41ca0db05682000fe06e02b80b003e00e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5690077c030c01df06a30077c2c6401df05910077c194c01df00ab0077c0c7401df05730077c15c401df05670077c159401df034b0077c055401df01010077c03bc02cf07a700b3c1c8402cf045100b3c1a2c02cf02b500b3c219402cf07a900b3c0b74162500ef8578803be020200ef832d803be0ce600ef833b803be0cb200ef82c5803be092600ef8543803be092a00ef824b803be163200ef8295803be0a5a00ef8307803be163a00ef84c0803be075e00ef8055803be02aa00ef81a5803be0ad200ef8265803be0d3e00ef8475803be003600ef85b9803be165e00ef80b3803be083200ef83ee803be13e200ef85c0803be11aa00ef807782d0202cf0af100b3c040402cf065b00b3c19cc02cf067700b3c196402cf058b00b3c124c02cf0a8700b3c125402cf049700b3c2c6402cf052b00b3c14b402cf060f00b3c2c7402cf098100b3c0ebc02cf00ab00b3c1dac02cf015500b3c0d2c02cf056900b3c132c02cf069f00b3c23ac02cf001b00b3c0c7402cf0b7300b3c159c02cf056500b3c059c0347009d00d1c068c04970b7f0125c05ec049708d70125c1a64049705ab0125c2544049704af00754068e163201a382958068e0a5a01a380808068e0cb601a383398068e0cee01a3832c8068e0c1e01a380558068e02aa01a382658068e0ad201a380618068e0d4601a384758068e0d1601a3845f8068e0fd201a383a78068e0f0a01a385a28068e0d1a01a3859b8114202cf0af100b3c2c6402cf052b00b3c14b402cf010100b3c196c02cf067300b3c19dc02cf065900b3c183c02cf0b1d00b3c260402cf03af00b3c02ac02cf076b00b3c055402cf034b00b3c132c02cf056900b3c030c02cf06a300b3c23ac02cf001b00b3c2dcc02cf0b2f00b3c05d402cf08d500b3c2dfc02cf070700b3c1a2c02cf08bf00b3c1e1408a101018578804060156010183b5804061632010180aa8040601860101847580406099a0101800d80406063a010185b980406165e0101858e804060aea010182b8804060ace010180808059e02ce01a3845e8068e0e4201a380d18092e049602c1832c80b060cee02c1833980b060cde02c184e280b060cd602c1812480b060b1e02c1847f80b0604a202c1818c80b06163e02c1818180b0616f602c1804e80b06014a02c1805080b06014602c1852280b0600be02c1835580b06061202c1801a80b06169202c1833c80b060ec602c183ff80b0612d602c1838980b0605820315835780c5603f20315809680c56004206a68160c2bc4058309ad0160c2c64058305910160c194c0583001b0160c14b40583030f0160c27c4058309190160c27b4058303050160c271c058301e10160c043c058302130160c080c058302c101ef4092615e20249833b809260ce602498337809260ed60249858c8092602aa0249800d809260aea024982b7809260e1a02498194809260ed2024983de809260f7e024984a1809260cbe0249832e809260fba0249847a8092600860249805280926100a02498320809260e660249818a80926049206708127c2bc4049f06770127c19cc049f066f0127c1dac049f0b190127c0554049f031d0127c15d4049f05710127c05bc049f01750127c0274049f03190127c0954049f07690127c1ef4049f09430127c24cc0cbd024b83b58092e1632024b80aa8092e0696024b82b48092e0996024b834f8092e11d6024b800d8092e063a024b82ba8092e0ae2024b82b38092e0aca024b82968092e0a56024b82c58092e0c1e024b85bf8092e0926024b80ba8092e02f6024b85438092e013a024b824a8092e0632024b824b8092e04aa024b83b48092e0f7a024b811e8092e071e024b820e8092e11ae024b851f8092e12a20698811ec05bc047b08eb011ec2c64047b07dd011ec23d4047b03d105c04068e15e201a383b58068e163201a380aa8068e069601a384758068e099a01a382658068e003601a3818e8068e152601a382ba8068e0ae201a383528068e0cd601a384e28068e0cde01a383398068e0cee01a3832c8068e16fe01a380b78068e02ea01a3804e8068e063201a3812a8068e0ed201a383de8068e0d6201a3847a82e3a02cf04cb00b3c15a402cf00c300b3c1a8c02cf0b1900b3c02ac02cf001b00b3c15cc02cf057100b3c2ce402cf086900b3c1a3402cf035b00b34062e0ed6018b858c8062e02aa018b818e8062e0aea018b82b88062e02d2018b80ba8062e1116018b804e8062e0606018b818c8161202030af10080c02ac0203076b0080c2c64020301550080c0d2c020304cb0080c15a4020300c30080c1a8c020305910080c194c020308eb0080c13340203001b0080c2dcc02030b2f0080c2c7402030a930080c19b4020305730080c15c40203052d0080c14ac020307910080c1f94020307f30080c21a4020308bd0080c1c840203012d0080c0404031706a500c5c25b40317066b00c5c1c5c031709c500c5c19bc03170a9100c5c19cc0317090f00c5c19dc0317065900c5c2dfc0317067d00c5c05bc0317017b00c5c22cc0317005f00c5c138c01d5012d8578804b61632012d8296804b60a56012d8307804b601f2012d832c804b60d4e012d833b804b60cd6012d8339804b60cde09c48080c2bc4020307210080c1dac02030b190080c05540203034b0080c15a4020304cb0080c1a7c020308eb0080c13340203001b0080c0c74020305670080c1594020301010096c1a9c025b09670096c0db4025b03f50096c19ac025b04930096c2714025b0a870096c19bc025b04950096c19cc025b04970096c19dc025b06590096c2dfc025b01750096c05ec025b009d0096c1904025b08d70096c01c40d310101858c8040602aa010181a58040611d60101800d804060e2e01018080804b6074e012d8408804b600ce012d80b4804b61226012d8522804b616c2012d81ef804b60706012d84c1819a2020307170080c1dac02030b190080c0554020308eb0080c006c0203031d0080c15d4020305710080c1bec020308d50080c0c0c0203009d0080c0c64125d) (ReplayFast.packedGroup 4 0x30e15e200c3858c8030e015600c3800d8030e16e600c3858e8030e0aea00c382b88030e0ad200c382658030e0b2200c384758030e0ca600c38061803be0d4600ef8077804060b420101859a80406161e0101845e804060202016783ef8059e0b1a016781288059e1482016783748059e1646016784d68059e0606016785a28059e0e22016783c98059e0f16016783a38059e16ce016785a38059e0d1a016780ae8059e166e016780c28059e16b6016780df8059e03c2016780e38059e12ca0167837e80fe2020304cb0080c15a4020306a30080c1a7c02030b190080c196c020306730080c19dc020306590080c162c020304930080c2a1c020304950080c125c0203010100b3c057402cf0b3d03464040615e20101858c804060b2201018329804060996010182b4804060d46010180808059e0cb6016783398059e0cee0167832c8059e1302016782d08059e11d6016780b38068e08a201a385988068e169a01a383c38068e0e8e01a385a28068e166e068c80b3c196c02cf067300b3c19dc02cf065900b3c162c02cf049300b3c2a1c02cf049500b3c125c02cf03af00b3c168402cf0b1900b3c164402cf065300b3c15a402cf04cb00b3c1a7c02cf08eb00b3c006c02cf078b00b3c219c02cf086100b3c229c02cf068d00b3c0c7c02cf03f700b3c11b402cf071700b3c073402cf01d1041a4040606b601018391804060e4e010182288040610ce068c8077c132c01df))
def a2 : List (Nat × Nat) := [(97,0xe506d815c05801f), (150,0x1ca0900388144044012), (197,0xb883941600ad04801c40a003e017808002200e), (286,0x2aa05c41ca0ba04f01b80ae05001f007c03a00e), (292,0x324039417a0b0056827810007102f00f805e01f), (295,0x6480b883941600ad04f01c40bc03e01780b004400e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6582b8801960fca006583aa801960372006584a1801960ff6006580dd80196135a0065846f801960492006584978019611fe00658181801960f36006583de801960f7e0065832f801960cba0065812780196147e0065832a801960d4a006582588019608020065803580192049f07fb0127c1d2c049f07210127c19dc049f00d30127c293c049f07450127c19e4049f077f0127c2dc41689024983a580926063a024982b38092606320249858f80926013a024983de809260e9a024980698092616ea0249819281d120377075500ddc1f940377050f00ddc2ddc119101b983f2806e603f2098680a0c19ac0283071700a0c1f740283084f00a0c1abc028307e500a0c07e4130d00098063800260b2a0009819b8002601860009830380026092a0009847b800260a92000985a78002602020009859c80026117a0009839080026163a000985a9800260cb20009833b800260ce60009833780026138a0009833580026170e000980558002616e600098597800261632000980a080026109e0009807c8002202830af100a0c1dac02830b1900a0c05540283001b00a0c0c740283057500a0c15c4028307e500a0c09240283025500a0c16340283025100a0c0c64028309ad00a0c07e40283009d00a0c237c028300a50496400260202000982ca80026066e00098061800260c0e000982a480026163a000985978002616e60009805580026018e0009824a8002611ee000985a78002616720009845e80026030600098332800260e960009815b800260e42000981ac800260ed60009858c8002602aa000981a58002616a60009832c800260cee00098339800260cde000984e2800260cd6000985c380026003600098296800260a560009842780026049e000983ce800260f5a000983e0800260fe60009833880026121e0009800480506058a0141814980506112e0141817d8050606aa014182b18050605e60141832f805060e4a014180dc805060926014183268050611520141845780506028201bb8459806ee108601bb8187806ee0606022e80dcc2bc403730a2100dcc2a04037306a500dcc1914037301b900ddc06ec106900098578800261632000983b58002602aa000982ca80026066e0009830380026092a0009847b80026117a0009839080026121e000982a48002616a60009832c800260cee00098339800260cde000984e2800260cd60009824b80026170e0009800d80026063a000982b4800260ace000982b280026067200098154800261152000984a1800260c9a000983fd800260926000984f7800261442000985408002610de00098352800260c8a0009834f800260df6000983158002611ca0009800480b06014202c184a881a62049f0b190127c0554049f001b0127c09240495018385788060e0e42018383b58060e1632018380aa8060e16a60183832c8060e0cee018383398060e0cde018384e28060e0cd6018385c38060e169e0183800d8060e022e018383838060e01ea0183844d8060e11c2018385888060e124e018385408060e0926018383268060e13d2018382608060e109e018384af8060e0fca024e8080c2bc4020300ab0080c031c0203076b0080c2c64020301550080c2c74020305490080c030c02030b530080c1964020306770080c19cc0203066f0080c27140203066b0080c1654020303370080c181c020304950080c23dc020304970080c2e1c02030b4f0080c006c0203031d0080c2dcc02030b2f0080c0cfc020305730080c15bc020305690080c159c020305650080c18dc0203064b0080c1ea4020302c10080c20cc020308850080c06fc0203010100c1c1a7c030706a300c1c0d440307066500c1c1c1c030700f500c1c226c030708e500c1c2c440307069900c1c0cd4030701830175c2c0c05d706690175c1c4405d502c1833580b06163202c1800d80b06063a02c182ba80b060ae202c180e880b06013a02c1818c80b06125e02c180c680b060e2e02c183ee80b06109e02c180fc81aba031b0af100c6c0744031b01cd00c6c2554031b06a5041a404061632010182b9804060ade010182b4804060ace010182b28040610660101844280406037e0101834f804060d46010181aa8040606a20101858280406117a010180cd804060d32010180c180406031a01018334804060cf2010183c4804060fda0a388063c030c018f03370063c1654018f033f0063c15a4018f01010063c192c018f05490063c030c018f0b4f0063c1684018f07df0063c2c74018f0b530063c1964018f06770063c19cc018f066f0063c2714018f066b0063c2e1c018f0b190063c02ac018f001b0063c0c74018f0b730063c15d4018f05710063c15bc018f05670063c14b4018f07470063c2184018f0b3b0063c1724018f06530063c2324018f03490063c0cc4018f035f0063c143c018f05150063c1464018f0b830063c031c0583028f0160c092c058307690160c1ef4058309190160c2c7c0b09024b82ba8092e0ae2024b847f8092e04a2024b818c8092e0606002080d1c1c3c0347079f00d1c1eac16e900c780618031e018e01a382a48068e169e01a385b98068e168e01a385a482cfa020305a10080c1524020300c30080c2d3c020300ab0080c0c7402030b190080c0d640203015d0080c059c0203078b00804059e0b42016783ef8059e0ace016782b28059e10c20167816c82cea02030af10080c1654020303370080c030c020306070080c1994020307070080c152402030b4f0080c2dcc02030b470080c2d240203030b0080c1f7c02030b1d0080c2d4c020306590080c19dc020306730080c19bc020309c50080c19ac02030b870080c2c64020300ab0080c006c020305750080c15c40203052b0080c1c440203078f0080c1e1c020308ff0080c1634020302510080c2d4402030b650080c0c64020309ad0080c0c0c020300210080c0784020300ef0080c084c020306530080c147406bd00ef8578803be060a00ef8144803be138e02028010c0c740043084f0010c1c7c004300210077c02840139) (ReplayFast.packedGroup 4 0x66f0004c27140013066b0004c031c0013034b0004c05540013076b0004c0404001303590004c2ce4001308bd0004c1c84001301830004c1994001302b70004c1d2c001301410004c002400cb06ed0032c019400eb084f003ac030400eb079d003ac1eb400eb07c1003ac1fcc00eb0671003ac243c00eb00c5003ac1abc00eb02a9003ac0b1400eb0293003ac225c00eb02fb003ac158c00eb02f3003ac08bc00eb065f003ac0c0c00eb0725003ac252400eb00cb003ac028400eb0169003ac1d1400eb0641003ac01d402c100c58578803160e4200c583b580316163200c580aa80316069600c5818780316113200c583fd803160c9a00c5824980316144200c58352803160c5600c5806580316014200c580b4803160e8a00c583208031600ea01608060c2bc40183084f0060c1d2c018307210060c1dac01830b190060c05540183034b0060c19dc018306730060c19bc0183001b0060c0c74018305750060c15c4018305690060c159c018305650060c068c0183024b0060c062c0183079b0060c0ca4018307690060c1ef4018307bf0060c0584018301630060c250c0183065f0060c19740183013d0060c010c0183024f0060c0274018306410060c0c64018304f90060c24bc018306990060c0c0c0183069f0060c25240183050b0060c1434018300c500604019615e2006580a0801960e42006583b5801961632006580aa801960cd60065833b801960ce6006583378019600360065818e801960aea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x52d0004c14ac00130b730004c02ac0013001b0004c030c001306070004c2d3c00130b530004c2e1c001304950004c1964001304970004c23dc001306770004c19cc0013) (ReplayFast.packedGroup 0 0x130b2f0004c2c74001303370004c152400130b190004c16540013))))
def a3 : List (Nat × Nat) := [(4,0x72836c05801f), (16,0x15f812006e02800f805e02a0100038018004), (119,0x1e20cf0580280122088), (160,0x16981ca0ad016008403e004), (179,0x4001fc0e505702b40e006e), (198,0x15f82fe06e02f00f806002f010007c01c004), (209,0x2fc04001ca0e105802b414202c), (220,0xe5056827412202c), (221,0x1ca0e106b02b412208b), (293,0xafc0e505e02c015a090037014007c02f016008001c004)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x783378001e0d3e000783398001e0cee0007832c8001e0b16000785a98001e0926000782c88001e150e000783298001e092a0007824b8001e00ea000781a58001e114a0007800380196060a006583f2801960372006584e380196082e006580328030e085200c383958030e018600c7855e8031e056a00c780dd8031e050e00c784c68031e135a00c781018031e060600c7817f8031e03c200c782078031e14c200c7839b8031e0eea00c7819c8031e054e00c7821d8031e16fe00c783fd8031e02d600c780b68031e0c2200c780278031e085e00c781838031e0f7e00c781328031e0e2200c783f78031e12c208208061c01d4018700090061c2cbc018700650061c10a40187072b0061c10ac018700070061c06e4018704170061c2c6401870b1d0061c1b9c0187066f0061c19cc018706770061c19640187052b0061c14b40187060f0061c1594018705670061c162c018704930061c2a1c018704950061c125c018705690061c10dc0187069f0061c22940187034b0061c152401870b530061c15cc018705710061c19940187090b0061c1e9c018700c50061c10ec018708690061c030c018f07930063c2dac087100c582c580316092600c58543803160cca00c583ed8031616fe00c580878031602fa01228061c15cc018705710061c1fa410d1006585978019600120065821580196000e006583f28019616320065858e801960dce00658337801960ce60065833b801960cb200658295801960a5a0065803a801960c1e006582b2801960ace006582c58019609260065854380196092a0065824b801960ad20065821b801960d3e00658452801960696006582a48019616a6006582c8801960ca6006581cb801960ae6006582b88019612c6006582078019600ca00c383328030e168e00c383d38030e11e200c383e38030e02fa00c385bf8030e16d200c3821d8030e087200c383f4821a200cb0af10032c271c00cb07e50032c0c1400cb0abd0032c06ec00cb02870032c26b400cb01e301014001e15e20007858c8001e163a000785978001e0012000783738001e0cde000783398001e0cee0007832c8001e0a56000782968001e00ea000783078001e0aca000782b38001e0b16000782498001e150e0007824a8001e092e000782b48001e086e0007834f8001e114a000782a48001e16a6000782c88001e0ca6000782158001e0aea000782b78001e07e60007838a8001e00ca000781898001e0fa6000783eb8001e0e3a0007838c8001e0e360007820b8001e081e0007821a8001e0ed2000784c18001e056a000781548001e0186000782c68001e135a0007800380316085200c580f2803160fe208ee8003c2c74000f0b2f0003c0024000f04030003c2a64000f03970003c10ac000f03f30003c0194000f071d0003c105c000f07690003c1524000f06e70003c19bc000f06730003c19dc000f06590003c2d4c000f00750003c1594000f0b190003c159c000f058b0003c124c000f0a870003c1254000f04970003c15a4000f04370003c1a7c000f08a50003c14ac000f052d0003c183c000f07150003c0c4c000f07d30003c1f5c000f071b0003c10d4000f07190003c103c000f09830003c1644000f06530003c0ad4000f02a90003c030c000f058d0003c1954000f05750003c15c4000f02550003c0c64000f09870003c0c0c000f04390003c1f24000f09950003c0d2c000f08f70003c1a8c000f0b610003c04ec000f01690003c076c000f01990003c008c000f00070062c19f4018b00dd0062c1ae4018b030d0062c2374018b02090062c10bc018b00c50063c1d2c018f043d0063c047416b100c5815480316117e00c581638031602fe00c5819a80642018704390061c10d401870b190061c1644018706530061c1e440187079d0061c1fcc018702c50061c0b1c018704290061c225c018703350061c28bc018703510061c0614018702f9021e401960012006585978019607e60065803a801960e2a0065858e8019608060065854c801961632006584ca801960dce00658337801960ce60065833b801960cb200658295801960a5a00658307801960aca006582b3801960b160065824980196150e0065824a80196092e006582b480196086e0065834f80196114a006581a5801960856006581cb801960ae6006582b88019600ca00c3820b8030e018200c383c88030e0fe600c384348030e085200c3821d8030e0c5600c380b482dfa018304170060c2c64018303f30060c26540183042b0060c0e5c018304370060c15d40183056f0060c02ac0183070d0060c1ee40183043b0060c2dfc018301690060c007c0183062b0060c0bfc018302430214402ae0aea00ab82b8802ae0a5a00ab82c6802ae12320250803ac2c6400eb0549003ac2c7400eb0b2f003ac002400eb06e7003ac19bc00eb0673003ac19dc00eb0659003ac2d4c00eb0591003ac194c00eb042b003ac168400eb07df003ac12d400eb0a41003ac1ba400eb0439003ac1e4c00eb078b05b540196163a00658597801960012006582018019615320065858c8019607e6006584ca801960dce00658337801960ce60065833b801960cb2006582c58019609260065854380196092a0065847b80196092e00658542801960cd6006582b480196086e0065834f801960856006581cb801960ace006582b2801960a5a0065829580196069600658452801960c1e0065838a8019600ca007584c3801d60606007584a4801d602d2007585bf801d608760075845f801d60f26007583f4801d60f0a007585b5810e200cb00090032c2cbc00cb03f30032c1c5400cb0b190032c2c7400cb06e70032c19bc00cb06730032c19dc00cb06590032c14ac00cb052d0032c183c00cb05650032c159c00cb058b0032c124c00cb0a870032c125400cb04970032c15a400cb04370032c1a7c00cb08a50032c0d2c00cb04030032c2a6400cb09950032c23dc00cb042b0032c1e4400cb07f30032c22fc00cb04290032c2dfc00cb01690032c007c00cb097d0032c001c0cf9) (ReplayFast.packedGroup 3 0x2250032c149400cb035504fd4002608720009858c800260a9200098213800260dce00098337800260ce60009833b800260cb2000985a9800260b22000983298002607e60009814380026072e0009855e800260a5600098296800260c1e0009815a80026067a000982c58002609260009854380026092a0009824b800260ad20009821b800260d3e00098162800261042000982ae80026066a000984b0800260012006585ae801960852006583f38258a001303510004c0614001301890004c10f4001304310004c1d4c15ed000785788001e0a920007858c8001e0aea000782b98001e0ad2000782b38001e0aca000782958001e163a000785978001e0012000783738001e086e000781cb8001e0856))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f30032c271c00cb05650032c159c00cb058b0032c124c00cb0a870032c125400cb04970032c15a400cb04370032c1a7c00cb08a50032c001c00cb031b0032c14b400cb04390032c002400cb078d0032c1e3c00cb07910032c1d2c00cb098d0032c10f400cb03030032c047400cb01850032c06fc00cb07990032c18ec00cb01c50032c29dc00cb) (ReplayFast.packedGroup 1 0xcb0af10032c2c6400cb05490032c109c00cb06e70032c19bc00cb06730032c19dc00cb06590032c2d4c00cb05910032c194c00cb))))
def a4 : List (Nat × Nat) := [(3,0x3941b602c), (4,0x2000f807283841b609e04001c403c010), (50,0x5f81f00e5070836c13c09c04001c403c010), (85,0x3941780b0056827012002c), (96,0xce6554078039416009e04e02400dc05001800b004001e), (98,0x33983c01ca0e004001f40e406e02f014006001d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1818d800060ace000182b2800060e8600018000800260cca0009859880026121600098391800260026000981a580026114a0009839c800260286000985bf80026018a000980048014e02ea005380be8014e02e60053820b8014e138e005384788014e081e0053800f8014e00a6006583e7801960fce006582168019608520065830080196123a006580368019614ee006582f780196011a0065804880196043e0065832a8019606060065818c8019604fa01ec8029c2bc400a704370029c109c00a706e70029c19bc00a706730029c19dc00a706590029c001c00a705490029c2d4c00a7058b0029c124c00a70a870029c000400a706650029c004c00a7034b0029c1ce400a70b310029c1c8c00a7090b0029c159400a70b190029c159c00a704950029c125c00a705690029c1a7c00a708a50029c031400a704170029c2dfc00a7017d0029c23c400a7040f0029c007c00a705910029c194c00a700090029c271c00a701730029c050c00a707430029c2a1400a7066b0029c100c00a706a50029c0e5c00a7031b0029c258c00a704290029c007400a7027f0029c01b400a705ef0029c023400a700910029c195400a703030029c0c6400a7021d00f64007e0aea001f82b98007e085e001f81048007e0f86001f840080992003b0af1000ec1d9c003b0305000ec0814003b0203000ec07bc003b01e104d64004e1632001382c88004e0ca6001382d08004e0026001d818f800760e7e001d83a08007607e6001d856d800760512001d816a8169a00270af10009c1684002704370009c15a4002704270009c1b9c0027066f0009c19cc002706770009c19640027058b0009c124c00270a870009c1254002708f70009c1a8c002704970009c2c64002705910009c194c00270a850009c19ac002704030009c1a940027069f0009c0e5c002705670009c1594002700090009c229c002707e30009c0a24002707870009c1d1c002705a70009c10e40027043d0009c0d24002702d50009c06140027042d0009c214c002706010009c1dbc002701d10009c1b5400270813034c4002615e20009839180026121600098213800260dce00098337800260ce60009833b800260cb20009859880026150a000983358002608060009835280026072e00098296800260a56000981f9800260e360009800180026024e0009851180026124e067c8000c2bc400030b190000c1524000304270000c1b9c0003066f0000c19cc000306770000c196400030b530000c1644000306530000c001c000305690000c0cf4000300010004c16840013078b0004c2184001308670004c229c001307ad0004c0c7c001303f30004c18cc001308370004c0aa4082d0001858c800060a9200018213800060dce00018337800060ce60001833b800060cb2000185a9800060b220001832980006056a00018003800060e860001821b800060ad2000182c58000609260001854380006092a0001847b800060d460001824b800060d3e0001819b800060ace000182b2800060a5a0001829580006069600018452800060c1e0001839c800060286000183908000616fe000180b48000603b60001802980006082e000181548000600ca0001821c800060002000983a580026087a0009808e80026030a000985ac80026038a0009855d800260f32000981aa8002605020009853b80026043e02a28000c2bc4000300070000c2c64000305490000c109c000306e70000c19bc000306730000c19dc000306590000c2d4c000305910000c194c0003052b0000c14b40003060f0000c1ce4000301690000c0aa4000300650000c10e4000307590000c05cc000301750000c1594000305670000c162c000304930000c2a1c000304950000c125c000305690000c10dc0003069f0000c2294000302b50000c0cf400030a850000c19ac000304030000c1a94000303970000c0b1c00030ad10000c0024000303350000c2584000309950000c000c000300010009c008c0027000b0009c004c003b05ad000ec19f4003b08e3000ec04e40d7900018578800060f920001821380006150a000183358000608060001835280006072e000180038000606360001829680006003a00018047800060002001f832b8007e0b5a001f82878007e010e001f831c8007e14ee001f810f8241200030af10000c0bfc000304270000c2a140003066b0000c100c000306a50000c2c64000309950000c15d40003056f0000c0004003f04ab000fc10a4003f0641000fc1fc4003f08ef000fc0914003f023f056d4000e1632000384ca8000e0a5a000382958000e0b460003800f8000e0016000380098000e0b5a00038001819f200cb0af10032c109c00cb0a850032c19ac00cb04030032c1a9400cb03970032c2c6400cb05690032c260c00cb07890032c103c00cb0ad10032c0fcc00cb09950032c1c640c49005385788014e084e005383738014e0cde005383398014e0cee0053832c8014e086e005380038014e0e72005382b28014e1632005382b38014e0b16005382498014e150e0053824a8014e092e005382b48014e0d3e005384528014e0696005385bf8014e02e6005380de8014e02da005380b58014e03b6005380ba8014e02d2005383908014e0286005382958014e0a5a005383078014e0a92005385a98014e0b22005383298014e056a005383a18014e06ae005385428014e0cd6005382018014e0d4a005381cb8014e08660053819b8014e067e005381878014e104a005381f98014e157a005384e38014e050e005380328014e06a6005384c18014e0f12005382078014e14c2005383ba8014e0672005382ae8014e0abe005380d78014e036200538029801d6131a007584d1801d60f3a007583e0801d60f9e007583f3801d605fe00758216801d6085200758300801d613ea0075848e801d60e6e00758218801d614ee00758137801d60c2200758131810ba00a7030f0029c0c6c00a703030029c290c00a7008d0029c023c00a70053003ac013c00eb0301003ac02f400eb0647003ac06040c85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4370004c1a7c001308a50004c23dc00130a850004c19ac001304030004c1a94001305730004c15c40013030f0004c1eec001308bf0004c0ab40013035b0004c1e44001307930004c1e14001307e90004c1d3c001308450004c1994001304390004c10f4001303550004c158c0013090b0004c03f4001301850004c08bc001301c50004c2d74001303030004c0764001304290004c2d2c001308f10004c258c081d0001857880006084e00018373800060cde00018339800060cee0001832c800060b160001824980006150e0001824a80006092e0001858c800060a92000185a9800060b220001832980006150a0001833580006080600018352800060ad20001821b800060d3e000181cb80006000e) (ReplayFast.packedGroup 2 0x130af10004c2c64001304270004c1b9c0013066f0004c19cc001306770004c19640013052b0004c14b4001305490004c2d4c001305910004c194c001300010004c10ec00130b350004c183c001305650004c159c0013058b0004c124c00130a870004c1254001304970004c15a40013))))
def a5 : List (Nat × Nat) := [(0,0xe506d82780fa01e), (1,0x19ccaa811007282400a00300168080022004), (4,0xe506d827813a01e), (14,0x1a00b004e826412208e), (15,0x1ca09e04e826406801e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91f0046c124c011b058b0046c1694011b06590046c19dc011b06730046c19bc011b09430046c023401870b1b0061c1874018709d90061c21540187020b0061c083c018705a10061c1aac01870a610061c19e4018707390061c1824018707750061c1de4018702870061c225c0187009f0061c032c018708750061c0d6c0187060504e740236092a008d8543802360926008d82c5802360cb2008d833b802360ce6008d82d2802361632008d83c6802360656008d83ce802360e92008d83d080236011a00c3843d8030e089a00c382238030e088200c382228030e0e7200c380a18030e02ba09788048c2bc40123055f0048c0004012300750048c275c012305690048c152401230a7f0048c0024012300070048c2c64012305710048c159c012305650048c125c012308f70048c23ec012308bd0048c0244018704cb0061c13340187069f0061c1a8c018700c30063c1e34018f032b0063c1e6c018f079d0063c1d24018f07a30063c2b5c018f0ad10063c2c8c018f068d0063c21fc018f034b0063c04b4018f011d0063c1cec018f01db0063c17e4018f01c10063c067c08cd00c385788030e152600c383368030e000e00c383a18030e0ace00c3818d8030e000200c384eb8030e0ad200c382a48030e14fe00c381108030e165200c384d68030e043200c382af8030e14e600c3858c8030e0aca00c382958030e0c3a00c381058030e0a3600c385308030e066200c381428030e14f200c381438030e112e00c3839c8030e028600c383908030e114a00c3839d8030e02d200c380ba8030e02e600c385198030e013e00c383378030e0ce600c385448030e017a00c3818e8030e12ae091c805ec095c1529009f85788027e138a009f84a18027e0cd6009f83528027e104a084e8048c2bc4012300070048c0024012308f70048c22f4012307430048c15a4012308fb0048c159c0123031b0048c0004012300750048c275c012305490048c29fc012302210048c2ca4012309ad0048c08640123055f0048c29cc0123052b0048c2d4c01230b870048c1964012306770048c197c012306730048c19bc012309c50048c250c0123066b0048c02340123061d0048c27640123020b0048c083c0123051b0048c1684012306ab0048c2984012308290048c19e4012307390048c050c012307210048c1dd4012302870048c225c012307790048c213c012307450048c0044012300d10048c283401230257033a4023615e2008d818d802361632008d82b4802360f1a008d83a48023615a2008d843d802360e7209ce803ac2bc400eb0009003ac000400eb0007003ac0cdc00eb0549003ac2c6400eb0595003ac0cfc00eb0569003ac194c00eb08c9003ac0d7c00eb0591003ac2c9c00eb051d003ac181c00eb0b53003ac125400eb0665003ac196400eb08f7003ac1d5c00eb0a5d003ac19dc00eb08bd003ac2bec00eb0afd003ac08e400eb0673003ac1d0c00eb032b003ac1d2400eb075f003ac1e8c00eb0675003ac0c3400eb064b003ac197c00eb0679003ac1d0400eb0083003ac057400eb019f003ac256c00eb00bf003ac0324013d000985788002600020009819b800260a920009858c800260b2a000982b480026001200758009801d60ca600758464801d606be007582c8801d6164e0075828e801d60c0e00758332801d60eae0075852e808e200270af10009c0024002703570009c0004002705730009c15c4002705690009c275c00270aa50009c217c0027079b0009c1eac154d000981ab800260ae6000982b8800260abe000982b182112000300070000c152400030b190000c15cc000305710000c15a4000304270000c1b9c000304370000c19bc0003069f0000c19cc000306770000c196400030b530000c1644000306530000c00040013043b0004c2cd4001307390004c0024002704170009c004c00eb040f003ac01b400eb0435003ac1e1400eb0865003ac00bc00eb075b003ac20f407e5006d858c801b60a56006d8296801b60c1e006d8485801b60f4e006d83ed801b600ca006d80be801b61446006d84a9819f200cb07390032c2c6400cb052b0032c14b400cb060f0032c159400cb05670032c162c00cb04930032c2a1c00cb04950032c125c00cb08a50032c0d2c00cb01610032c058c00cb013f0032c051400cb06990032c04d40cf9001385788004e00120013820b8004e000e0013858c8004e0a92001382138004e0dce001383378004e0ce60013833b8004e0cb2001385a98004e0b22001383298004e00020013821d8004e166a0013839c8004e0a56001382968004e0c1e001382b28004e0ace001382c58004e0926001385438004e092a0013824b8004e0ad20013821b8004e0d3e001384528004e0696001385428004e0cd6001382018004e0d4a001381cb8004e00ca001380178004e0026006d8332801b60852006d83d3801b600a6006d80be801b602c2006d80b1801b6026e006d809f81a6200cb0af10032c002400cb04170032c1dd400cb00070032c2c6400cb05490032c109c00cb06e70032c19bc00cb06730032c19dc00cb06590032c2d4c00cb05910032c194c00cb00010032c10ec00cb0b350032c1ce400cb052b0032c14b400cb060f0032c2a1400cb066b0032c100c00cb06a50032c0e5c00cb04370032c15cc00cb05710032c15a400cb03f30032c000c00cb01270032c014c00cb04350032c1e1400cb08650032c2a7c0879005383d3823c200270af10009c2c64002705910009c194c00270b350009c1254002704970009c001c0027031b0009c15d40027056f0009c14b4002703050009c271c002707e70009c00bc002706650009c004c00a706570029c16b400a7050f0029c078c00a7000d0029c18ec00a708ef0029c1c3c040d002f815a800be054e002f83c28208a0027002f0009c238c002700070009c1ce4002705650009c2c64002705670009c22940027034b0009c15240027090b0009c1e9c002708f10009c03fc0027017d0009c1afc002701610009c058c002704f50009c04fc0d31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x41f0006c2a1c001b06070006c1a7c001b07430006c125c001b08f70006c124c001b06a30006c2154001b066b0006c1a94001b06550006c0034010f00870048c18ec012300910061c16840187084b0061c27e4018703f90061c1a34018709a90061c0474018709750061c2ccc0187019f0061c1e6416590091833280246150e009182498024606360091858c8024606960091839c802460c12009184c580246028600918390802460e76009180b98285a011b0af10046c0004011b02210046c26b4011b02190046c158c011b055f0046c01d4011b09d70046c15a4011b05490046c29fc011b0a730046c0024011b00070046c0c6c011b0b190046c1654011b052b0046c0244011b04950046c2a1c011b) (ReplayFast.packedGroup 2 0x1b0af10006c0004001b00750006c275c001b05690006c1524001b0a7f0006c0024001b00070006c0c6c001b03370006c2c64001b05950006c19fc001b052d0006c0c34001b05630006c0884001b02190006c0234001b04430006c1994001b04090006c11e4001b047b0006c0f7c001b06670006c11ac001b))))
def a6 : List (Nat × Nat) := [(0,0x72836c13c01e), (4,0xfd072836c0c001e), (6,0x1ca0db050026c0c001e), (9,0xfd072836c19e01e), (23,0xfd070836c19e091), (41,0x5800e206102b814009e019), (50,0x1d08ce617007282000e202d), (54,0x3a119cc1ca071030815c05a01d), (58,0xe506d83380c001e), (79,0x174022009c048014009e0300168088024004), (94,0x17e41dc0be055029811c02e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a1007dc088401f7061d007dc26b401f70b29007dc146c04bd00918296802460a56009185a980246121600918493802461446067c8046c2bc4011b065f0046c2504011b06a5041c4006615e20019806180066000e0019839c800661632001980048006601ea001981a5800660e76001980b98006612ee00198549800660286001983a180066037a001984fb800660002001984eb800660ad2001982a48006614fe0019853980066066e001982ca800660fb6001983b8800660032008d83038023616a6008d824a802360cb2008d847b802360cee008d8351802360ce6008d8337802361286008d8565802360432008d8563802360d1a008d841380236118e0090800cc2bc400330009000cc1dc4003307db000cc1c6c003300c3000cc001c00330739000cc2c64003300f5000cc0d2c0033073b000cc05cc00330977000cc2a4c0033066d000cc050c0033031b000cc1d0c00330a33000cc06f4003309f7000cc076c00330175000cc0004003309d7000cc15a400330549000cc29fc00330567000cc13340033090b000cc03ec00330493000cc2a1c00330495000cc23dc003306a3000cc02340033066f000cc19cc00330a89000cc04c400330a95000cc040400330083000cc20e400330a0d000cc0064026b0957009ac26d4026b06a5009ac0c0c026b06c9009ac1ab4026b0207009ac0784135901318578804c60012013183ed804c60f9201318000804c613ae013182b4804c614e60131818e804c60f4201318366804c6158e0131816b804c60846013180cf828920203091d054a4023615e2008d8003802360286008d83a1802361632008d80048023601ea008d81a5802360e76008d80de8023613ee008d82b4802360e72008d80ba8023602e6008d84bb802360636008d8519802360fb6008d82668023601f6008d824980236150e008d824a8023611ee008d8351802360ee2008d83e4802361526008d80008023613ae008d82a48023614fe008d8539802361286008d8565802360432008d834680236104e008d84638023201f70af1007dc000401f709d7007dc15a401f70549007dc29fc01f70007007dc2c6401f7058b007dc215401f70659007dc19ac01f706af007dc19dc01f7065f007dc1a9401f70219007dc20e4139500c385788030e000200c384eb8030e0ad200c382a48030e14fe00c380098030e14e600c380048030e000e00c3819b8030e0b2a00c382228030e117a00c385498030e11ee00c3824a8030e150e00c383038030e092600c382c58030e10aa00c3832c8030e0cee00c383398030e0cde00c3807d8030e01ae00c383ed8030e0ee200c383578030e043200c385658030e158e00c384138030e118e00c2807dc2bc401f70013007dc102c01f70445007dc22f401f708f7007dc125401f70a87007dc124c01f70855007dc19ac01f706a5007dc162c01f70659007dc19dc01f703e7007dc000401f70007007dc0c6c01f70b19007dc180401f70675007dc272c01f707a1007dc0884164100d784858035e11ee00d7824a8035e150e00d782498035e163200d7807a8035e0e7200d781a58035e0ace00d782b28035e0a5600d7807e8035e0c9a00d7806b803ee144600fb849f803ee01f6010180988040602fa0101835d8040601d6010180b180406026a0101828181a5201fb00f5007ec1ce401fb034b007ec24a401fb014500b1401d6163200758004801d601ea00758003801d60e720075819e801d600020075819b801d60a92007582ca801d60a5600758387801d60626007583b2801d60f66007583d7801d61686007582cd801d600ea00fd8222803f6117a00fd81f3803f6084200fd8209803f607f600fd847b803f60ffa00fd824a803f6150e00fd8303803f6092600fd8478803f610aa00fd8093803f6025600fd80068209200eb0b19003ac03d400eb0007003ac1ce400eb034b003ac0c6c00eb0549003ac1d0c00eb0143003ac1cec00eb0169003ac05b400eb017d003ac05cc00eb0977003ac28cc00eb0011003ac19ac00eb06af003ac213c00eb000d041240046138a001184b7800460cde001184f2800460ce6001185a9800460cb206768006c2bc4001b066b0006c1abc001b06a50006c004408010009857880026000200098003800261632000980048003600ea000d8006803f60f2600fd83d6803f60eca00fd83ab803f60f5e00fd841f803f60dd200fd820f803f6088600fd8332803f608f600fd81ef803f6131600fd81fc803f6025a00fd81a5803f60e7200fd8543803f60e4200fd839d803f6092600fd80b4803f610aa00fd8412803f60cd606a48006c2bc4001b00010006c01d4001b09d70006c15a4001b0a730006c0024001b05490006c2c64001b05650006c159c001b060b0006c29fc001b000d007ec2a9401fb0a19007ec08d401fb0827007ec1ba401fb0749007ec1e8c01fb00c7007ec030c01fb0721007ec1ea4115900c7858c8031e02a200c780aa8118a01870af10061c001c018707390061c0cac018703370061c2c64018705650061c159c0187060b0061c1654018705690061c030c018f04450063c1184018f08bd0063c102c018f03e70063c11bc018f04690063c22b4018f08f70063c1254018f0a870063c181c018f04930063c17e4018f08550063c0744018f066b0063c1a94107100c380038030e0e7200c381a58030e065600c3858c8030e0ad200c380a18030e012200c382238030e090e00c381f48030e08c600c3836c8030e08e200c383468030e010600c383008030e0d4600c3830f8030e11ee044c8048c001c012307390048c0d2c0123032b0048c152401230b190048c023401230b530048c1964012306770048c197c012306790048c19cc012306750048c067c0123095b0048c2564012301750048c0744012309310048c1bb40381008d858c802360996008d808e80236010e008d82fc802360382008d80cf8119a010f07390043c0d2c010f0b190043c0744010f01db0043c2dfc010f09310043c1964010f00e50043c19dc010f065f0043c24740ce9) (ReplayFast.packedGroup 3 0xfb847b803ee117a00fb8351803ee168a00fb85ac803ee03b200fb8048803ee11e200fb83ed81aca01870af10061c19dc0187065f0061c19e4018706730061c1bbc0187073d0061c19bc01870a2d0061c0c74018707410061c020c018709430061c1f6c10290019800980066003200c383c9801d200330af1000cc2c6400330009000cc03d400330007000cc1ce40033034b000cc0004003309d7000cc15a400330a73000cc0c6c00330549000cc159c00330a7f000cc030c00330743000cc050c0033073b000cc05d400330177000cc05f400330173000cc25dc00330a33000cc006401f70091007dc196401f70677007dc19cc01f7066f007dc271401f7066b007dc023401f70675007dc272c01f7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc384308030e148200c383888030e0f1a00c383c98030e154a00c383a38030e163600c385638030e0c3a00c3853f8030e044200c385498030e135a00c385948030e041600c382888030e0a3600c381078030e165600c38061803ee0cb200fb82c5803ee16a600fb825a803ee092600fb8265803ee121600fb8543803ee0d3e00fb824a803ee092e) (ReplayFast.packedGroup 1 0x6615e200198009800660002001984eb800660ad20019853980066001200198003800660636001982a4800661632001982b7800660ace0019800c8030e0b42))))
def a7 : List (Nat × Nat) := [(4,0x72836c0c001e), (6,0x5a62aa84701ca09c01e00b4040011), (8,0xb4e16007c03941ac0800308140044020), (12,0x3941b60cf05802000dc01e), (58,0x10007e03941b60a104001c40dc01e), (67,0x5fc1ca0cf05d02b810007d03901c40dc02d), (70,0x1920afc13a09702e80dc04f01800bc05a004), (72,0x6730b003941ac08003e81840a0020), (99,0xfe07282b80e206f), (107,0xe800e504001c40dc06102b80b404000e), (126,0x10007103701840ae04f02680b404000e), (128,0x17e425c0ae03700ec05a00e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25a803ac2bc400eb0019003ac000400eb0011003ac005c00eb09d7003ac15a400eb0a73003ac2c6400eb06d3003ac0d2400eb0009003ac0cf400eb0549003ac159400eb052d003ac14ac00eb09ad003ac18fc00eb09fd003ac088400eb0283003ac286400eb08d1003ac1ba400eb034b0148401b615e2006d8008801b6002e006d8000801b613ae006d82b4801b614e6006d8571801b60032006d8009801b61632006d82ef801b60692006d8004801b6067a006d8003801b60a92006d8295801b60416006d828d801b6041e006d85a1801b600da007582d0801d610c200758438801d60e12007583d6801d6063e0075850c801d60fc2007582cd801d614fe0075858d801d60ac600758549801d60c0a00758595801d601220075832c801d60cee0075832f801d60cf200758339801d60cea0075839e801d60cde00758338801d60106007584a1801d60fb60a528036c0d2400db00070036c152400db0b190036c15a400db05670036c1ce400db01510036c053c00db014b0036c055400db006d003ac203400eb0ab1003ac096400eb03fd003ac108c00eb07ad041e401b6000e006d819b801b6067e006d82b4801b60882006d833a801b608be006d822d801b6080a006d820d801b60cee006d834f801b60d8e006d80368196200330af1000cc004400330017000cc004c00330001000cc275c00330569000cc29cc00330b19000cc177c003306d3000cc0d2400330009000cc0cf400330007000cc0c6c00330549000cc159c0033052d000cc14ac0033078d000cc1e4400330793000cc2a9400330ac7000cc29fc00330b25000cc158400330221000cc2ca4003309ad000cc2bec0033020b000cc14440033051b000cc083c00330283000cc098400330019003ac0a4400eb0305003ac081c00eb0303031d4006615e2001983c9800660f1a0019858d800661526001983c8800660e2200198003800660a92001982b7800660f0e001983a380066165600198048800660cb20019833b800660cbe0019833c800660ce6001984e4800660e7a0019833780066145a001983a0800660106001984a1800660fb60a52800bc2c64002f06d3000bc0d24002f0009000bc0cf4002f0001000bc0cdc002f0549000bc1654002f033f000bc15c4002f056f000bc15a4002f052d000bc14ac002f0653000bc2324002f035f000bc1644002f0b27000bc1474002f051f000bc2d4c002f00fb000bc24ac002f0659000bc192c002f0677000bc0544002f015d000bc1684002f06e5000bc0b84002f0675000bc1e34002f080d014a400460002001182a4800460022001783298005e1192001781af8005e164e0017828e8005e002e001983c6800660f260b24800bc0004002f0549000bc0044002f08c9000bc2c9c002f0653000bc0d7c002f051d000bc03ec002f0569000bc1654002f0337000bc2c64002f0591000bc181c002f0495000bc23ec002f0b53000bc1964002f0677000bc19cc002f066f000bc2714002f066b000bc2e1c002f051f000bc1454002f0009000bc0cf4002f0007000bc15cc002f0571000bc14b4002f052b000bc0064002f00c3000bc1684002f0739000bc03d4002f0297000bc005c00eb0b25003ac1eac00eb00750098c0d5c10bd0017833b8005e0ce60017858c8005e0ade001783858005e0ebe001783d08005e0f460017848b8005e145a0017832f8005e0cea0017833c8005e109e0017839a8005e002e0922807dc1e7401f707ad05924030e069600c382a48030e119200c383298030e06be00c3828e8030e000200c385938030e001200c3819e8030e0ae200c382b78030e0ace00c382b28030e0a5a00c382958030e0b9200c383728030e066200c3814a8030e0f5e00c385928030e0e9200c383d080b6200330569000cc165400330337000cc2c6400330653000cc164400330607000cc1254003308fb000cc152400330b53000cc196400330677000cc19cc0033066f000cc27140033066b000cc2e1c003308c9000cc0d7c00330515000cc147400330001000cc2c9c00330009000cc0cf400330567000cc15940033052d000cc14ac00330313000cc1c6c00330b25000cc213c0033079d000cc1d24003307a1000cc245c003302d9000cc0cc400330297000cc0d2c0dc9001185788004600120011819e80046000200118003800460a920011858c800460ad2001182958004614e6001184eb8004600260011800c800460e12001183c8800460f3a001183d680046063e0011850c80046163600118563800460c3a0011853f80046061a00118110800461526001184d680046041600118107800461686001182cd800460186001182d08004601ea0011807d800460cb2001185a98004609960011834f8004600da00118032800460d5e001183598004602fa001183b88004201f70af1007dc2c6401f705a1007dc03d401f7033d007dc001c01f70337007dc152401f7033f007dc19dc01f7065f007dc20a401f70679007dc19cc01f7073d007dc19bc01f709c5007dc250c01f706ab007dc1f6c01f70779007dc1d1401f700cd007dc04bc01f70179007dc200c01f70053007dc24c401f70161007dc230c01f70475007dc102c01f70483007dc122401f7013903614030e15e200c3800c8030e0f2200c383848030e0a5600c382a48030e001200c3819e8030e000200c383d68030e0ad200c385398030e13ae00c383ce8030e0c3a00c3850c8030e044200c384d68030e041600c385a18030e0b3600c381078030e163600c385498030e0ac600c3853f8030e158e00c3818f8030e002600c380038030e10e200c383f08030e13f200c385958030e012200c3832c8030e0cee00c3832f8030e0cf200c383398030e0cea00c3839e8030e0cde00c383388030e010600c384a18030e0fb608148048c2c64012305690048c162c01230b530048c2cc4012304930048c132c0123090b0048c2a1c0123069f0048c1254012304970048c23dc012308bd0048c1a8c01230b450048c2d64012301d90048c0244018708f10061c1f6c0d65) (ReplayFast.packedGroup 4 0xb00010002c25ec000b05490002c2d4c000b06590002c19dc000b06730002c19bc000b09c50002c19ac000b0b870002c1f8c000b084f0002c1c5c000b07cb0002c19d4000b076d0002c1f84000b06710002c1654000b03370002c181c000b04950002c23dc000b00090002c1e44000b07090002c0cfc000b05690002c1fd4000b07230002c1ca4000b07270002c1994000b0b450002c192c000b09830002c166c000b0b170002c2dc4000b06ab0002c0cd4000b03510002c19e4000b002b0002c00140023006f0008c00ec002300b9005b400260f82000983c8800260ae6000982b88002610be08bc8000c1524000300010004c0024002300110009c0d6c002707a70009c168400270013000bc194c002f08c9000bc005c003300c3000cc0d7c00330b27000cc147401f5001385788004e0012001380088004e0f4e001382d08004e0f2a001383918004e06b6001380008004e0ad2001385398004e002600198430800660916001983ce800661432001982b181c0a002300010008c2c6400230011000cc005c003300190036c01b400eb079d003ac1d2400eb07a1003ac031c0dd1006d8578801b60032006d8000801b60022006d800b801b613ae006d82b4801b614e6006d81a4801b6000e006d818d801b61632006d82b3801b600ea006d8287801b600da0091807d80246125600918118802460dd200918063802460446009180aa802461652))
def a8 : List (Nat × Nat) := [(0,0x3941b601e), (2,0x1e20e506d82c4102056), (4,0x741072836c16207c), (125,0xdb058827c12c08e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91818d80246067e009182b9802460ae2009180158024601d20091818280246022e0091831b802460cca00918432802460eaa0091845e802461092009183a1802460606008e8007c2bc4001f031d0007c0cdc001f0b190007c194c001f05910007c1524001f08c90007c0d7c001f05150007c147c001f05190007c2e1c001f0b530007c1964001f06770007c0004001f097b0007c19cc001f066f0007c2714001f066b0007c0014001f003b0007c01b4001f00130007c05ec001f01db0007c0d2c001f050f0007c17dc001f05930007c001c001f031b0007c1654001f033f0007c15a4001f05670007c14b4001f050b0007c131c001f04d10007c13cc001f0a1d0007c2a6c001f06a50007c192c001f00f30007c22a4001f0b7d0007c1954001f07510007c0374001f000f0048c097c0123053f0048c03a4012308430048c0c64012309af0048c0cec012303390048c0bcc0123021f01514021615e2008580008021612f6008582a4802161632008582c88021616a60085832c802160cee00858339802160cde008584e2802160cd6008582ca80216066e0085830380216092a0085824b80216170e008582c980216000e008582b4802160ace008582b2802160cea0085800d802160eda008580aa80216102600858301802160d32008583528021609a2069e8009c0d2c002705950009c181c00270b190009c004c010b06750042c0554010b0a4b0042c058c010b007504274004e0696001382ca8004e0c0e0013824a8004e092e0013858c8004e0ace001382b28004e0026008584278021600ea008580b18021606920085843f802160ea2080c803ac0cc400eb00f5003ac080c00eb07550332401b60b2a006d819b801b60c0e006d824a801b611ee006d819f801b60ae6006d82b8801b60ad2006d83d3801b60e42006d83d4801b60cca006d845e801b610ca064a801dc165400770337001dc2c6400770591001dc181c00770495001dc125c00770549001dc2e1c007705f7001dc164c00770001001dc25ec00770007001dc0cfc00770569001dc159c00770565001dc04fc00770145001dc1a6400770a9b001dc131c0d3d0013858c8004e01f20013818e8004e0696001382ca8004e067e001382b48004e103a001380b18004e0c96001381a48004e0ea202588002c0004000b097b0002c1524000b0b190002c194c000b05910002c2d4c000b06590002c19dc000b06730002c19bc000b09c50002c19ac000b05950002c0cdc000b06070002c1254000b08f70002c2e1c000b08c90002c0d7c000b051f0002c1454000b05930002c001c000b05690002c1c24000b031f0002c0024000b07430002c0014002705a10009c1c84002701430009c006400270013001dc19d4007707cf001dc213c007700f9001dc00ac00770169001dc06d400770af9001dc27dc0d3d002b8578800ae0002002b858c800ae12f6002b82a4800ae0b22002b85a9800ae0cb2002b833b800ae0ce6002b8337800ae138a002b8335800ae170e002b8427800ae002a002b838b800ae0bee002b8003800ae15da002b830c800ae0c9a002b8352800ae144204928009c1524002708c90009c194c0027035f0009c14540027051f0009c2c64002705910009c2d4c002706590009c19dc002706730009c1c24002700190009c001c002705950009c0cdc002706070009c1254002708f70009c0024002700050009c1684002701430009c1c84002707430009c0c7c002700010009c25ec0027066f0009c27140027066b0009c2e1c0027050f0009c0c740027001b0009c1db4002701550009c004c005706790015c00440057006f0015c1c1c005707730015c026c005706650015c1aac005701750015c260c005701650015c04ec1689001385788004e0aca001382b38004e000a001382d08004e1632001380aa8004e063a0013816d8004e0a92001384648004e0ca6001381af8004e0a2a0013828f8004e0b22001385a98004e0cb20013833b8004e0ce6001383848004e0032001380038004e0b2a0013819b8004e0c0e0013824a8004e11ee001380048004e0286001383908004e0e860013818f8004e0f5a001383ce8004e0f22001380008004e12f6001383378004e138a0013828e8004e0ad2001381918004e04d2001381368004e0026002b8383800ae0ee6002b83ee800ae0cca002b8355800ae042e002b84a1800ae1306002b8104800ae0b0e002b84df800ae06b2002b815b800ae05e602fa8009c0d44002705a10009c2c64002701550009c00040027076d0009c1654002703370009c181c002704950009c23dc002700130015c005c005702e505a2400660aea001982b780066048a0670800bc04ec002f072f000bc0594002f017903a24004e0002001383b68004e16320013800d8004e12f6001382a48004e16a60013832c8004e0cee001383398004e0cde001384e28004e0cd6001385c38004e066e001382ca8004e067e001382b48004e0c6e001383258004e031a01be8002c001c000b05950002c0cdc000b0b190002c194c000b05910002c181c000b04950002c23dc000b00090002c1d0c000b031f0002c1e74000b07090002c0004000b097b0002c1524000b0b530002c1964000b06770002c19cc000b066f0002c2714000b066b0002c2e1c000b08c90002c0d7c000b051f0002c1474000b050f0002c0cfc000b05690002c1f84000b07cb0002c1f8c000b06710002c19d4000b084f0002c006c000b076d0002c1c5c000b00050009c0044002703230009c09a4002703510009c004c002f02e5000bc18dc002f064b000bc0574002f018d00df4004e00020013838b8004e000e001382ca8004e066e0013858c8004e0b22001383038004e092a0013847b8004e0012001383a18004e063e001382fb8004e0a92001385a28004e0e5e001383a28004e0196001380cb8004e15da001382c48004e0c9a001385408124a00230af10008c19dc002306750008c19e40023006f0008c1cd400230a530008c1d14002300850008c0354002306550008c25740d49) (ReplayFast.packedGroup 4 0x89828c80226170e008985a9802260cb20089833b802260002008984bd802260ce60089833780226138a0089833580226000a0089801d8022600da008980098022602ea0089804280226001e0089834f802260d320089818e8022602e6008980be8022602f6008980b48022611ee008982fb80226000e0089818d80226067e008982b9802260ae20089804480246144200918249802460c1200918326802460056009184548024601b60091857580246131e009183b38024601d2009183328024610920091831b8024610ca00918181802460ea20091845e8024604be009183a1802460632008e8044c2bc4011300050044c00040113097b0044c152401130b190044c194c011305910044c2d4c011306590044c19dc011306730044c19bc011309c50044c19ac01130b870044c1654011303370044c181c011308c90044c0d7c011305190044c14540113050f0044c1a94011306550044c0224012300f90048c01d402590089858c802260ace00898329802260b26008982ca80226066e008982c8802260c0e0089824a80226092e008982b2802260ad2008982a4802261192008981af802260a2a0089828f802260a32008985c38022616a60089832c802260cee008980008022612f600898339802260cde008984e2802260cd60089800280226007600898036802260026008980ba80226010a00898007802260d3e0089834c8022601c200898003802260112009180b98024602f6009180b48024611ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x89858c802260ca6008982c9802260b2a0089819b802260b220089830380226092a0089824b802260aca008982b4802260a92008984648022606be0089828a802260a3e) (ReplayFast.packedGroup 0 0x2260ace))))
def a9 : List (Nat × Nat) := [(2,0x72836c19c0b1), (7,0x72836c19c0af03981c40dc030), (8,0xc9057e05b02b811408001f00f006002d014808001c004), (9,0x1880afc17007282c014c08e04402000e206c02d0158060004), (11,0x3c010007903881b80d803e01e00c0052020), (12,0xbf00e505c0298110028), (21,0xe384401ca0db0480140060029), (29,0x1c7072836c0e206d), (54,0xe506d82040e2056), (58,0x6ef058024411c088038814409e010), (66,0xe384b81ca0db05701c4060029), (68,0x72836c19c07103700c005200e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x138123819c2001f00050007c0004001f097b0007c1524001f0b190007c194c001f05910007c2d4c001f06590007c19dc001f06730007c19bc001f09c50007c19ac001f05950007c0cdc001f06070007c1254001f08f70007c125c001f0b870007c2324001f035f0007c1464001f051f0007c1474001f050f0007c164c001f00070007c0c6c001f033f0007c15a4001f05670007c003c002705a10009c004c005706370015c192c005707970015c00ec005706750015c0214005703490015c0224005706e30015c02940057002b0047c097c011f03190047c26bc011f09730047c0244011f07430047c1c9c011f00a10417400ae15e2002b8000800ae0b2a002b819b800ae1632002b8329800ae0b22002b8303800ae0a92002b85c3800ae12f6002b85a9800ae0cb2002b833b800ae0ce6002b8337800ae138a002b8335800ae001e002b82d0800ae000a002b8044800ae0dc6002b8052800ae0662002b801d800ae0cea002b819f800ae0ad2002b8009800ae0c96002b83cb800ae0c6e002b83e6800ae0ec2002b833c800ae0cbe002b8047800ae109e002b8015802de002a00b78033822aa011f00070047c1524011f0b190047c194c011f05910047c2d4c011f06590047c19dc011f003b0047c19d4011f07610047c197c011f073d0047c1f34011f06790047c1cd4011f079f0047c0004011f05950047c0cdc011f06070047c2e1c011f097b0047c19cc011f066f0047c2714011f066b0047c003c011f05a10047c0014011f00890047c1b8c011f00a50047c0cc4011f08c90047c0d7c011f051f0047c1464011f00850047c0d24011f033f0047c15a4011f00130047c192c011f06370047c1254011f08f70047c1454011f050f0047c17dc011f031b0047c14b4011f03050047c0a3c011f02070047c1994011f03030047c023c016f08bf031d402960e0e00a5838b802960cca00a581478213a014305690050c159c014305650050c142c0143019b0050c1a7c0d310091833b80246064a0091839a802460e660091833c802460cba00918131809b2011f07270047c1e5c011f07450047c20bc011f08d30047c033c011f012f0047c142c011f04d30047c2554011f09270361402260a9200898464802260ca6008981af802260a3e0089828c80226000a008980078022600760089858c802260b22008985a9802260cb20089833b802260cea008980428022606920089800080226067e008982ca802260ad20089819b80226002600898325802260f2e0089831b802260b420089830380226092a0089847b802260a3a00898003802260aca008983888022606b6008983c6802260f16008983c1802260f0e0089833280226117a008985a2802260b0e00898383802260e86008984158022604d206788042c1b94010b078d012c400ee0002003b819f800ee1632003b8329800ee0b22003b82ca800ee0ad2003b819b800ee0026003b8325800ee0f2e003b831b800ee001e003b82d0800ee000a003b84bd800ee0a92003b85a9800ee0cb2003b833b800ee0ce6003b8337800ee138a003b8335800ee0c0e003b824a800ee11ee003b85c3800ee1192003b81af800ee0a3e003b828e800ee0a1e003b8003800ee0ace003b82b2800ee063a003b800d800ee02ba003b816c800ee0dca003b8583800ee0e22003b81ad800ee0f1a003b83c1800ee0f0e003b8332800ee117a003b85a2800ee0b0e003b8383800ee0e86003b8415800ee04d200108009c2bc40027000f0009c1684002700050009c00040027097b0009c152400270b190009c194c002705910009c2d4c002706590009c19dc002706730009c19bc002709c50009c19ac002705950009c0cdc002706070009c1254002704970009c2e1c002705930009c001c002705690009c159c002705650009c1d1c002709910009c1b94002706750009c0d240027001b0009c1db400270013001dc180c00770813001dc1a9400770699001dc13440d3d001385788004e0002001382a48004e1632001383298004e0b22001385a98004e0cb20013833b8004e001e001382d08004e13220013833a8004e0eda001380028004e0e8e001383718004e0662001383728004e0692001384bd8004e0ce6001383378004e138a001383358004e170e001382ca8004e066e001383038004e1192001382878004e014a001380508004e01e2001380158004e051e001383328004e022e001383838004e125a001384aa8004e147a0013835281952001f00050007c0004001f097b0007c1524001f0b190007c194c001f05910007c2d4c001f06590007c19dc001f06730007c19bc001f09c50007c19ac001f05950007c0cdc001f06070007c1254001f04970007c2e1c001f08c90007c0d7c001f05190007c147c001f05150007c159c001f05650007c00ec001f006d0007c004c001f01750007c0214001f031d0007c003c011303490044c21fc01130751012c4003e15e2000f83298003e066e000f858c8003e0b22000f82a48003e1192000f81af8003e0a2a000f828f8003e0a32000f85c38003e16a6000f832c8003e0cee000f80008003e12f6000f83398003e0cde000f84e28003e0cd6000f80028003e0076000f80368003e0026000f80ba8003e010a000f818e8003e02e6000f80be8003e03b6000f80b48003e0b2a000f83038003e092a000f847b8003e092e000f82fb8003e0b26000f81ae8003e067e000f82b48003e0ace000f82b28003e001e0089834f802260d32008980448023e01c6008f82e18023e002a008f83178023e0056008f83528023e1442008f82498023e0c9a008f84548023e131e008f83b38023e0cca008f84248023e0606008f8047802460c9600918439802460f2e009180e080246033608be8047c0c74011f00050047c1654011f03370047c2c64011f06530047c1644011f06070047c1254011f08f70047c1524011f08c90047c0d7c011f05190047c147c011f00070047c0c6c011f05730047c15c4011f07510047c2194011f025f0047c22f4011f03190047c1d0c011d) (ReplayFast.packedGroup 4 0x6dc2bc401b70677006dc19cc01b7066f006dc166401b70785006dc208c01b702b3006dc250c01b709c5006dc1aac01b70775006dc0ce401b709c7006dc1d5401b70305006dc15a401b7052d006dc14ac01b70675006dc2bf401b707cf006dc292401b706e7006dc080c01b70303006dc18ec01b702ff006dc1bfc01b7086b006dc143c01b70525006dc197c01b7063d006dc097c01b707b7006dc09040e2500d5824a8035611ee00d581a580356000a00d580008035612f600d5800380356163200d582b48035609e200d5809b803560d4600d5805b80356117a00d5805c8035602c200d5807a80356018600d580178199201870b190061c03e4018703f10096402e60ae600b982b8802e60f4e00b983d4802e60cca00b9843281a32016f034b005bc1c84016f014300b240286000200a183b680286163200a1800d80286000a00a1838080286000e00a182b3802860aca00a18320802860be600a1803881a62011f06750047c0974011f02590047c1d84011f031904d74002e094a000b80058195201130af10044c1a9c011309a30044c080c011303030044c1d9c0c75003b8578800ee0626003b838b800ee040606a68015c0c64136d000f818e80962000b00070002c1524000b0b190002c194c000b08c90002c0d7c000b05910002c1454000b051f0002c2d4c000b06590002c19dc000b06730002c0014001f00130007c1cb4001d001382ba8004e0ade))
def a10 : List (Nat × Nat) := [(2,0x3941b60ce), (5,0x55404500b402200d), (7,0x1dc0be05802bc14c08e), (9,0xbf00e50580298110028), (21,0xea05702b015608a), (29,0x2bf034016008e044008403e012), (66,0x7703941600af05302380e002e), (68,0xafc0d006602c015808e0450220024010), (71,0x62007703a81600ac053023811402e), (72,0x192017c0bb0530258072029), (80,0x74238b84b81ca0db03700c005e029), (82,0x1bbcafc0f1068808403e004), (91,0x5c00fa07103701a006002d), (92,0x1dacdde0fd072836c102071), (97,0xe504801c40a2022), (106,0x6ef0b803941b6071037019c060029), (109,0xc900fd07283841a00cf056026012c09102f00b804400e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf10019c2484006707970019c07340067011f0019c2554006706a50019c0544006707a90019c0c740067014b0019c0cb4006701db0019c071c0067034b0019c19b40067054d0019c152c006705690019c012c006700430019c1a1c006706b10019c233400670ab90019c03cc006706a90019c22240067088b0019c13141039002980a8800a6023e002983d4800a6063a002980a5800a60f2e002984aa800a60622002981ac800a6069a002982a5800a60ad2002985be800a6122200298030800a600be002984cc800a6009200298184800a61242002982d6800a60cb200298473800a60052003380198060e0cf20183845b8060e0f9a018382f28060e0d86018383ff810420297014b053640606028a018183cc8060606b2018182b6806060ad6018182b4806060ed601818045806060d360181843c8060603b6081880bcc2bc402f3056900bcc05b402f30aad00bcc2a8c02f301fd052b405de0afa017782c0805de06b6017783d4805de10c6069c800ac005402ef083100bbc073402ef011f00bbc15ac02ef056900bbc15b402ef06f300bbc1a2402ef014500bbc0c4402ef035900bbc15f402ef058100bbc27fc02ef050700bbc1a6c02ef01bf00bbc13d402ef087900bbc280c02ef066900bbc1a7402ef07e90431405b60a9a016d82a5805b60bae084e80b2c15f402cb057f00b2c19a402cb02ef00b2c14e405d90161857880586135a0161846c80586063a01618373805860f420161812f8058604b60161847e805860a36016181af805860ca601618486805860c3a01618118805860eca016181868089a029f0af100a7c26b4029f08d900a7c0c74029f054d00a7c152c029f099300a7c1a94029f065500a7c052c029f031300a7c1c5c029f077300a7c2dec029f05d700a7c0e1c029f01e101034052e0bc6014b81888052e0f32014b81ac8052e0b06014b82a68052e0afe014b82a58052e1222014b802f8052e0d0e014b81848052e006a014b80168052e0796014b84038052e070e014b83ff809aa028b056d00a2c15ac028b056900a2c17d4028b0505034d404ee06b2013b82b6804ee0ad6013b82b4804ee0386013b80e0804ee09f6013b828281a6a0273056d009cc15ac02730569009cc12140273068d009cc1a240de5013582be804d60b0201358098804d60fd2013583dc80bda0263056d0098c15ac026305690098c12040263068b0098c1a240de5012f82c1804be0b02012f85288197a01cb030f0072c135c01cb04d5002a4038e15e200e381578038e056200e382a28038e0a8e00e381978038e0a5200e382b68038e0ad600e382a68038e0a9600e382b48038e084a00e382248038e08ee00e381f58038e08fe00e383348038e082a00e382068038e091e00e383fd8038e0d1200e383ba8038e0de600e3824a8038e132e00e3836f8038e0cf600e383278038e0cb200e3833b8038e0ce600e383378038e138a00e383358038e0d4a00e385028038e057600e384868038e0bce00e3815c8038e140e00e3821f8038e092200e385be8038e0f2e00e383938038e01c600e581ff8039601ca012f8033804be15e6012f818f804be0e2a012f854e8123201cb07970072c1dd401cb054d0072c152c01cb08410072c246c0d0500cb83988032e0e6e00cb84768032e019607448071c2bc401c703eb0071c11dc01c7054b0071c153401c7056b0071c15a401c7047f0071c15b401c706690071c1a2401c706f30071c125401c706df0071c103401c704490071c265c01c7067b0071c196401c706770071c19cc01c7066f0071c271401c7066b0071c1a9401c70a050071c0c1401c709a30071c263401c70abf0071c0bfc01c701eb0071c18f401c707090071c0c7c01c707e50071c1f3c01c7044b0071c143c01c705110071c116401c705e5000840386066a0a5a8069c295c01a702a505304034615e200d18198803460eaa00d1806e8034606be00d183298034614e200d1841180346067200d18410803460aaa00d1814d80346053a00d1814f803460ca200d1807280346138e00d184cf803460da600d183768034611f600d1847b803460a9200d18182803460a5a00d182b3803460ae200d182ba80346117a00d1845380346168a00d1852c803460e4200d181a5803460c1e00d1830480346101e00d1832c80346092600d1833b80346144200d18339803460cde00d18460803460cb600d184e280346028600d183a1803460d5600d183bb8034601a200d3833a8034e15fa00d383e78034e149200d383738034e040600d380f78034e0ee600d384d68034e0a7a00d380f18034e050600d383388034e05ae00d3809d8034e002e00d3840d8034e0f2e00d382848034e0d1a06a28068c2bc401a306770068c19cc01a3066f0068c271401a3066b0068c1a9401a3065b0068c271c01a307550068c0c7401a300cf0068c273401a308c50068c202401a300830068c247401a309230068c1e7401a300a905854033e0ee600cf83b68033e0e8a00cf80678034601a200d3806980386146608348066c2bc4019b05690066c2954019b06770066c19cc019b066f0066c2714019b07550066c2c64019b099f0066c1bb4019b03310066c159c019b05650066c14b4019b07850066c0374019b035f0066c194c019b09c70066c0394019b05990066c2084019b08230066c033401c3029f0070c155401c303390070c0acc01c3065b0070c1aac01c309430070c1f9401c307750070c2ddc01c3098d0070c14f401c309a50070c0c0c01c302830070c1b9c01c3086b0070c2db401c3065f0070c0c7401c30a11016e403760aa200dd82ab81732019b0af10066c0c6c019b07850066c19dc019b06730066c19bc019b09c50066c1d54019b0b190066c1bb4019b03310066c0394019b05990066c2084019b08230066c0a7c019b029d0066c1554019b03390066c0acc019b06ab0066c2d14019b09430066c1dd4019b07770066c1ff4019b00db0066c0c74019b09230066c2734019b076d0066c1d14019b00cf0066c033401bb00d3006ec27b41069) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4502e24012e0f4e004b807a8012e022e004b84c48012e11e2004b808582b32009304a30024c1294009305a901b34010e15e20043818282a8a006b065b001ac1cf40125003383b58027200370af1000dc006c00670b7d0019c2a54006706a50019c19bc006709c50335400a615e2002980a8800a6023e002980e6800a60f520029818e800a60296002983cb800a612aa00298196800a6152600298336800a60622002982b5800a60a9a002982a5800a60ad200298014800ce0d4a00338335800ce138a00338337800ce0ce60033833b800ce0cb200338019800d600c200358031800d6111200358184800d6157200358467800d6006a004380168010e1516004383568010e0f9a004383ff817920067) (ReplayFast.packedGroup 2 0x8bc178c022f04a3008bc1294022f0367008bc03dc004900f3825c803ce096e00f3833a803ce0cee00f3832c803ce0d9e00f38249803ce150e00f3824a803ce078200f381df803ce0d3e00f381de803ce097a00f38328803ce077200f381ae803ce0be200f382d581a4a00c7))))
def a11 : List (Nat × Nat) := [(10,0x70307e83cc15a08003f819009e03e015807c034011), (13,0x15c04f011007c02400f), (20,0x17f079833c1920af03f81c40c804f01d808804001f), (25,0x9702b80e206e01f00bc05400e), (26,0x2fc04b015803b01800a804800c), (33,0x1c80cf06482b4140091), (36,0x8802b812004f01800b8040005), (37,0x6b10b001c40c2054027807c03a019), (49,0x4700c205b010007c03a005), (101,0x10004f02480f8078029010007c032011), (102,0xe826482aa03f41e00e507083681220800370144060022), (103,0xaa80ac04001b80d805e01e00e006002f016807c03200e), (104,0x70308003f01e40e5070835c122051), (105,0xe407083781b60d60680320140098), (110,0x2000e106b834018e0a0), (112,0xf806c8358190098), (113,0x2000f807983841be0dd0680334130078), (114,0x238055010007403400c), (121,0xae02b813805c005), (139,0x8802b812006102780b8040005), (151,0x64807982a813403a), (152,0x38183f01e607c), (154,0xe060f9079837015a07c), (156,0x38183f81e607e), (157,0xe0617e07982000fe07a032017807c02b), (162,0xe060f303f81bc0c802b), (165,0x4781e608003f81b80bc03b017008003e005), (167,0x3629740afc11e07982c015e0ad04502000fe06e02f00ec03e00a), (176,0x5d006d02e81600af055022804401e), (178,0xed61000798324170078), (182,0x2bf03cc120010), (187,0xe860fd07982b410207f), (188,0x15f81e60cf05802b4140010), (192,0x38183cc10007f03c81c40d806402f00ec05e02b)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3181e0800c6077e0031834f800c6152a00318337800c6077a0031825e800c6093e0031804a800c60062010f83c88043e0f3a010f83d68043e0f82010f818f8043e0fca010f83f38043e0fc6010f832d8043e0ce2010f84a68043e0f4e010f84518043e01ea010f805d8043e02de010f80be8043e02e6010f8087804460e0e011183ed80446159205ec8087c2bc4021f07a70087c242c021f033d0087c12f4021f08b50087c178c021f049f0087c0484021f01230087c1374021f03390087c03fc021f0a330087c1f14021f07fd0087c1b84021f0ac902f6403fe068e00ff809f803fe028600ff834b803fe0d1600ff817880bd20177094d005dc23dc0177069f005dc058c01770851005dc04fc01770137036d400c6012a00318485800c6067a00318079800c60b2200318329800c607820031825e800c6077a0031825c800c6096e0031833a800c60cee0031832c800c60d9e00318249800c6150e0031824a800c6116a0031854a800c60cde00318253800c60946003180c5800c6015a0031850f800c601fe00318018802ee0ee200bb801e802ee025200bb8478802ee024a00bb807a802be15e200af84e3802be060a00af825e802be116a00af84a6802be15de00af8345802be021e00af82f6802be0ece0ae08018c2bc400630a950018c19bc006303bd0018c03cc006305910018c194c006300ad0018c287c006303050018c0f040063049f0018c00c4015f002d0057c0ed4015f06e70057c1e8c155500ad83d880542012b00f3004ac1644012b0653004ac12dc012b04b9004ac19d4012b0677004ac1964012b08cd004ac0f04012b04bd004ac0ef4012b06cf004ac124c012b0a87004ac1254012b08b5004ac0efc012b069f004ac2a54012b066f004ac178c012b04a3004ac1294012b0367004ac03dc012b071b004ac0094012b0127004ac0624012b018b004ac23c4012b09e5004ac0df4012b0669004ac0254015b065b0056c02b4015f094d0057c1e1c15bd00ad8578802b6097a00ad845a802b601ee00ad838d802b6024e00ad82c8802b60ca600ad80c5802b613ca00ad8334802b60fd600ad8485802b60b6600ad826c802b609b600ad82d8802b6038e00ad80b4802b601da00ad8264802b611ee00ad82f1802b6097200ad824f802b6093600ad81a5802b6114600ad838a802b6146a00ad8426802b60f0200ad8281802b6098600ad81a3802b60db600ad80a4802b6028e00ad8087802b6035a00ad82f6802b60ed200ad83da802b6015a00af8195802be0e2600af8564802be101608588056c071c015b090b0056c0ccc015b05e30056c127c015b09130056c2b2c1449009581e080256097a009581de8025609720095825b802560cea0095833b802560cb2009583678025609260095854380256092a0095845a8025601e6009581b38025601ee0095838d80256094a00958251802560bc60095801280256024e009582c8802560ca6009580c4802560316009584f2802560cd200958485802560b660095826c80256066a009582d8802560672009580b48025601da0095805780256012a00ad802c802b6119a00ad8264802b6077e00ad834f802b6097600ad8254802b6094e00ad824d802b6063600ad839f802b6032200ad81a5802b6114600ad851b802b6146a00ad8426802b60e7600ad81a1802b60f0200ad8281802b6098600ad81a3802b60d1600ad834b802b6022600ad8178802b60fd200ad8088802b6110600ad8422802b6116200ad8187802b60ffa00ad81db802b6069e00ad8546802b600ae00ad8049802b6017600ac80c8c0c6c032304bd00c8c22d40323094d00c8c29ac032309c100c8c2bbc0323078700c8c0b7c0323068b00c8c0d1c0323074305194062e0e46018b83d38062e0d16018b857782532031304a500c4c0d9c031304a300c4c1c6c031305e300c4c03cc031300f700c4c00940313009500c4c01fc031304b900c4c12dc0313067500c4c19dc0313065900c4c1b3c0313049300c4c2a1c0313049500c4c0f04031303bf00c4c1a7c031303bd00c4c2a54031304bd00c4c12a40313031f00c4c06240317094d00c5c1f7c031707e100c5c196c0317067100c5c062c032307f500c8c1fe40323007b00c8c01dc032306dd00c8c13e40db5018b85788062e152a018b825c8062e096e018b833a8062e0cee018b832c8062e0d9e018b82498062e150e018b824a8062e0782018b81de8062e0312018b84a68062e0fbe018b832d8062e0f3a018b83c88062e094a018b81b38062e0946018b838d8062e0bc6018b80798062e01ee018b80128062e024e018b80338062e1216018b82c88062e0ca6018b84668062e097a018b845a8062e0b66018b84f28062e09ba018b83348062e03160191842b8064614de019184d88064605c609e280c5c2bc4031707ad00c5c1e74031700f300c5c16440317065300c5c12dc031704b900c5c19d40317067700c5c1964031708cd00c5c2a540317066f00c5c0f04031705e300c5c127c031703c300c5c26a403170b0900c5c2b240bd90189818f806260f3a018983c880626094a018981b38062609460189838d806260bc6018980798062601ee0189801280626038e018980b480626024e01898076806261216018982c8806260ca60189825b8062609720189833a806260cee0189832c80626119a01898264806260d9e0189824980626150e0189824a806260782018981df806260d3e018981de80626097a0189824d806260696018983d3806261146018984f58062616220189842680626146e0189826d8062609b201898075806260f02018982818062609860189834b8062603560189842b8062607860189852680626105a018983cc8062606aa018980d6806a2030704bd00c1c12a4030704a500c1c1b740307013f00c1c05cc1099015185788054614ca015184e380546060a01518556805460406015180f08054603d2015184d68054603e60a56808fc2bc4023f09c7008fc1f8c023f084b008fc03bc023f01e1008fc07a4023f09ad008fc07cc14ad) (ReplayFast.packedGroup 3 0x10f802d8043e0eee0038804ac2bc4012b00f3004ac1644012b0653004ac0f04012b04b9004ac12dc012b0675004ac19dc012b0659004ac1b3c012b0493004ac2a1c012b0031004ac1994012b0a71004ac0ef4012b0a69004ac2334012b04bd004ac1254012b08b5004ac2a54012b066f004ac129c012b04a3004ac1e44012b07ad004ac1d74012b0ac5004ac1b5c012b02c5004ac172c012b0335004ac250c012b068b004ac0ce4012b0a7b004ac295c012b07fb004ac19a4012b02a1004ac287c012b0775004ac1ddc012b09ed004ac016c007100318578800c601e6003182c8800c60ca60031825b800c609720031833a800c60cee0031832c800c6119a00318367800c6092600318543800c6092a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10f82c88043e0ca6010f81de8043e0782010f83678043e0926010f85438043e0062010f83328043e158a010f84a18043e14e2010f85348043e097a010f824a8043e116a010f82538043e0946010f82e68043e14be010f836b8043e0b96010f819a8043e0672010f853d8043e0d16010f852b8043e0cd2010f83fd8043e0542010f84f68043e143e) (ReplayFast.packedGroup 1 0x10f85788043e152a010f83378043e096e010f825c8043e0cea010f833b8043e0cb2010f84668043e01e6))))
def a12 : List (Nat × Nat) := [(24,0xae030815c05c005), (74,0xb1057015c05c005), (86,0xe406782c0132091), (87,0x1c0cba00f2072033c16009103801840ba005), (93,0x7030b803c81e00e404001c80dc06402800c005a029), (127,0x3b59d08e0610007203701b60bc03881b40c802d), (135,0x40015c0a002b80b8040005), (143,0x1e20e40678280132091), (193,0x74238183c01c808003881ac0a004f01e00c005a005), (197,0x3b59c0c1e40e406782c0102061)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6590073c1b3c01cf04930073c00b401cf0a810073c152401cf05bf0073c03d401cf07a70073c0f0401cf03bf0073c1a7c01cf04bd0073c0ef401cf0a870073c125401cf08a30073c0d2c01cf003d0073c194c01cf08f70073c01ac01cf08510073c0c7c01590095808a8025602f6009580be8025601d6009582738048a00f30af1003cc12ec00f304b9003cc12dc00f30675003cc19dc00f30659003cc1b3c00f30493003cc00b400f30a81003cc152400f305bf003cc03d400f304f7003cc140400f100318578800c6097a003181de800c60782003181df800c60d3e0031825c800c6096e0031833a800c60cee0031832c800c60d9e00318249800c6150e0031824a800c6097600318016800c61502003182a4800c60b7e0031801e800c60ca6003183ad800c600620a62803cc2bc400f303c1003cc0efc00f3069f003cc12f400f303bd003cc12e400f304b7003cc19d400f30677003cc196400f306cf003cc124c00f30a87003cc125400f304bb003cc00b400f30a81003cc152400f305bf003cc228c00f3034b003cc00f400f30653003cc23dc00f30a95003cc12a400f304a3003cc1e9c00f3006b003cc02b400f3031f003cc1f9c00f30851003cc19c400f30171003c401ae15e2006b83d3801ae0782006b81df801ae0d3e006b825e801ae077a006b825c801ae096e006b833a801ae0cee006b832c801ae0d9e006b8249801ae150e006b824a801ae0976006b8016801ae1502006b82a4801ae0b7e006b8451801ae0946006b8252801ae06ce0069838a828da00bf075b0531400f606be003d81ae800f60b26003d813c81a4a00630af10018c1d6c006303c10018c0efc0063069f0018c12f4006303bd0018c12e4006304b70018c19d4006306770018c1964006306cf0018c124c00630a870018c1254006304bb0018c00b400630a810018c1524006305bf0018c228c00630acd0018c22d40063049f0018c2a540063066f0018c27140063066b0018c1c440063035b0018c1e34006307910018c1e14006307890018c1d2c0063068b0018c19a4006303c30018c0674006301190018c00c4007b0345001ec04f4007b00df001ec26c4007b003d002fc20b400bf0a1d002fc253c00bf0351002fc061c00bf06e7002fc0edc00bf03b5002fc297400bf020d002fc224400bf0b01002fc188c00bf051704d6400f615e2003d81a5800f60bc6003d824e800f603ae003d80ed800f61496003d8353800f6015a003d8329800f601ce003d813c80d7a00630af10018c12ec006304b90018c12dc006306750018c19dc006306590018c1b3c006304930018c00b400630a810018c1524006305bf0018c2b34006303c30018c046400630a870018c1254006303c10018c0efc0063069f0018c0ef4006304bd0018c1b6c006308930018c164c006301c70018c194c006300ad0018c0d9c006307150024400b60782002d825e800b6077a002d825c800b6096e002d833a800b60cee002d832c800b60d9e002d8249800b6150e002d824a800b6116a002d81df800b60d3e002d82f1800b60946002d8252800b601e6002d82c8800b60ca6002d8018800b60cca002d804a800b6005a003d81ad800f60f16003d83c4800f60e96003d84a6800f60cd2003d81e1800f61146003d808e800f6007a005f802f801a6015a006981b3801a60e2a0069807c801a6004e006980b4801a6038e0069842e801a6144e06da802fc00f400bf00f3002fc12e400bf04b7002fc19d400bf0677002fc196400bf06cf002fc124c00bf0a87002fc00c400bf0665002fc00b400bf074b002fc0f0c00bf011d002fc0f0400bf04bd002fc0ef400bf0495002fc22d400bf0789002fc19a400bf0185002fc0efc00bf069f002fc1e2c00bf094d002fc228c00bf035b002fc0ccc00bf0a95002fc19bc00bf04a7002fc128c00bf0a1f002fc2b7400bf0777002fc00e400bf01c9002fc065400bf0a27002fc064c00bf0133036d400f615e2003d8016800f60f26003d804a800f601e6003d82c8800f60ca6003d854a800f60cde003d81de800f6007a005f84e38017e015a005f85698017e143e005f83ba8250a007b03c1001ec0efc007b069f001ec12f4007b03bd001ec12e4007b04b7001ec19d4007b0677001ec1964007b06cf001ec124c007b0a87001ec1254007b00f3001ec00c4007b0665001ec00b4007b078b001ec2534007b08a3001ec1d2c007b03c3001ec0474007b035b001ec22d4007b0789001ec19a4007b0185001ec1f24007b01bf001ec071c007b07d9001ec178c007b04a3001ec1294007b0367001ec03e40045002d8578800b6012a002d825c800b6096e002d833a800b60cee002d832c800b60d9e002d8249800b6150e002d8018800b60cca002d8079800b60b22002d8329800b6119a002d824f800b6152a002d8337800b6138a002d8335800b6077a002d81e0800b6093a002d8562800b61286002d8016800f60eea003d838e800f606fa003d805681a9a005b0af10016c03cc005b05910016c194c005b03c10016c12e4005b04b70016c19d4005b06770016c1964005b06cf0016c124c005b0a870016c00c4005b06650016c29c4005b03bd0016c29a4005b0a950016c19bc005b049f0016c129c005b04a30016c043c005b07550016c1d6c005b07570016c287c005b06e70016c23ac005b002d001ec017c007b003d0034c0cd400d302cb0034c0ce400d5005f824f8017e152a005f83378017e0dce005f82f18017e00d2005f80208017e00be011183e38012200d70af10035c2a5400d7066f0035c12e400d704b70035c19d400d706770035c196400d706cf0035c124c00d70a870035c00c400d706650035c043c00d7075b0035c287c00d7049f0035c1d5c00d706e70035c00b400d708eb0035c1d5400d703670035c1e7c00d708cd0035c03cc00d705910035c194c00d703bd0035c0f0400d70ac50035c250c00d704bd0035c125400d708b50035c178c00d7055d0035c0a9c00d709e10035c1a2c00d703c30035c1fec00d70b090035c01ac13d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x25832c800960d9e002582498009609760025801680096159a00258540800960a92002582df80096097a0025854380096092a002581de800960782002581df800960d3e0025803c800960db60025806f80096007a00258329800960d260025813b800960062002581dd8009601ea002583d380096022a002584518009606160025845a80096152a00258337800960bc60025824f8009609460025824c80096094a002581b380096004a0105803580416142a010580338041601da0105809380416038e01058084804160216010582758041609d20105807580416024201058345804160bda0105825f80416066a010583da80416020e0105808280446031e0111807380446078601118537804460e9e011184ee8044605d20111814c80446061206f88073c0d64038900798578801e609760079825c801e6096e0079833a801e60cee0079832c801e60d9e00798249801e6005a00798540801e60a92007982df801e60062007981dd801e601ea007983d3801e6159a0079808a801e60782007981df801e60d3e0079825e801e6077a00798543801e6092a00798451801e6007a00798329801e6152a007982f1801e6094600798252801e600f200e7804a8039e01ce0111809b804460ce2011180878044606ce0111801280446142a011180768044609ce00ea8087c1f9c015900f3808a803ce03ae00f380ec803ce01d600f382738048a01cf0af10073c12ec01cf04b90073c12dc01cf06750073c19dc01cf) (ReplayFast.packedGroup 0 0x9615e20025825c80096096e0025833a800960cee))))
def a13 : List (Nat × Nat) := [(18,0x2b813209003880b8040005), (22,0x57015c05c005), (24,0x38415c09903880b8040005), (30,0x1d08e061c7072035c0c804f), (47,0x2000e4070835c19e099), (52,0x9004001c40dc0680308044018008), (53,0x2b8120071034018405c005), (60,0x2b813207103380b8040005), (74,0x5c41c008003701840b6050027811804000e), (115,0x5f810007f03d01d80dc05e), (121,0x5fc1c008003701840b6050027811804000e), (135,0xe406782a4132091)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a7003cc129400f3030f003cc1fec009d0059845a801660d16005980e580166036e0059850d80166027a08928013c2bc4004f04b90013c12dc004f06750013c19dc004f06590013c1b3c004f04930013c2a1c004f04950013c0f04004f03bd0013c00c4004f094d0013c12f4004f03bf0013c1a7c004f04bb0013c00b4004f0a810013c1524004f05bf0013c00f4004f06530013c1994004f0a710013c29a4004f0acd0013c2a54004f066f0013c178c004f049f0013c129c004f04a30013c1294004f02c30013c2084004f02cb0013c1d64004f07570013c0d9c004f03390013c250c004f06e70013c1c54004f0027002cc011400b30059002a400c615e20031825e800c6077a003181e0800c6077e0031834f800c609720031825b800c60cea0031833b800c60cb200318367800c6092600318543800c6092a0031825d800c6005a00318540800c60a92003182df800c6007a00318329800c60cca00318538800c614d2003181a5800c61382003183c5800c60062007981e1801e60092007984a3801e60e0a0079803c804260c2601098165804260eb2010982a28296200f30af1003cc1e2c00f30a71003cc152400f3029b003cc154c00f30a57003cc0b341461004985788012614e200498534801260f3a004983ae801260aa609e28018c2bc4006304bd0018c0ef4006303c10018c0efc0063069f0018c12e4006304b70018c19d4006306770018c1964006306cf0018c124c00630a870018c1254006304bb0018c00b400630a810018c1524006305bf0018c00f4006306530018c199400630a710018c29a4006308b50018c0d64006300310024c207c009307270024c0a740093068b0024c1d74128d00318578800c6097a003181de800c60782003181df800c60d3e0031825c800c6096e0031833a800c60cee0031832c800c60d9e00318249800c6150e0031824a800c6097600318016800c61502003182a4800c60b7e0031801e800c60ca600318566800c6116a0031854a800c60062004980e380126039e004980ef8012600f20049818f801260fc60048803cc2bc400f3078b003cc270400f3034b003cc29c400f3049f003cc19bc00f309c5003cc19ac00f3049d003cc251c00f30705003cc2b7c00f3068b003cc0d1c00f3065b003cc067400f30743003cc28cc00f301b1003cc1cfc00f30339003cc208c0d4d00318578800c6097a003181de800c60782003181df800c60d3e0031825c800c6096e0031833a800c60cee0031832c800c60d9e00318249800c6150e0031824a800c6097600318016800c61502003182a4800c60b7e00318083800c6159a0031808c800c606b20031801e800c60ca60031845a800c6152a00318337800c6093e00318018801e6128e00798345801e6033a0079850e801e6144a007981958276200630af10018c12f4006303bd0018c0f04006303bf0018c1a7c006304b90018c12dc006306750018c19dc006306590018c1b3c006304930018c2a1c006304950018c12ec0063002d0018c2a04006305490018c16fc006301070018c2b34006301190018c00f4006306530018c2a540063066f0018c178c0063049f0018c1e740063031f0018c1f8c006309d90018c0124006303110018c1e5c00630a1d0018c019c006304ef00304009615e20025825e80096077a002581e080096077e0025834f8009609720025825b800960cea0025833b800960cb2002583678009609260025854380096092a0025825d80096005a00258540800960a92002582df80096007a0025832980096004a003184a6800c6006200798332801e60f16005e8018c2bc4006304b90018c12dc006306750018c19dc006306590018c1b3c006304930018c2a1c006304950018c0f04006303bd0018c00940063094d0018c12ec0063002d0018c2a04006305490018c16fc00630acd0018c0efc0063069f0018c12f4006301150018c01e4006307ad0018c0c7c006307e30018c0124006300670018c0414006301c70018c0f0c006301070018c1e540061010782fa8041e02ae06da8082c2bc4020b04bd0082c0ef4020b03c10082c0efc020b069f0082c12e4020b04b70082c19d4020b06770082c1964020b06cf0082c124c020b0a870082c1254020b04bb0082c00b4020b0a810082c1524020b05bf0082c00f4020b06530082c2b34020b0a950082c19bc020b05e30082c127c020b07470082c274c020b03b70082c2774020b08b90373401e615e20079825c801e6096e0079833a801e60cee0079832c801e60d9e00798249801e6150e0079824a801e60782007981de801e6004a007984a6801e6097a007981df801e60d3e0079825d801e6005a00798540801e60a92007982df801e6007a00798329801e6159a0079845a801e6015a007984a3801e606ce0079808b801e60d160079807b801e6024e09388018c2bc4006304bb0018c12e4006304b70018c19d4006306770018c1964006306cf0018c124c0063002d0018c2a04006305490018c16fc00630acd0018c04540063033d0018c2a1c006304950018c0f04006303bd0018c00940063094d0018c12f4006303bf0018c1a7c0063003d0018c194c006308b50018c127c00630a950018c19bc006309c50018c19ac006305e30018c1274006303590018c253c006303b70018c00c400f3089f003cc287400f304e9003cc067400f3062d003cc1a2c00f306a7003cc1f8c128d00318373800c60f6609d48012c2bc4004b04bd0012c0ef4004b03c10012c0efc004b069f0012c12e4004b04b70012c19d4004b06770012c1964004b06cf0012c124c004b0a870012c1254004b04bb0012c00b4004b0a810012c1524004b05bf0012c00f4004b06530012c2b34004b0a950012c0d2c004b08a30012c00c4004b03bb0012c0454004b07a70012c03d4004b00790012c1a4c004b06db0012c09dc004b00250082c02b4020b010f0082c1e44020b079d0082c0c7c020b07e50082c19c4020b0ab30082c196c020b03c30082c060c020b00bb0082c0684020b07c50082c076c11f1) (ReplayFast.packedGroup 3 0x19d0088c0edc02230a1d0088c27540dcd002785788009e0782002781df8009e0d3e0027825e8009e077a0027825c8009e096e0027833a8009e0cee0027832c8009e0d9e002782498009e150e0027824a8009e0976002780168009e1502002782a48009e0b7e002780188009e129a002784518009e007a002783298009e0cca002785388009e14d2002785668009e116a0027854a8009e0cde0027824f8009e094a002780138044606b6011183c6804460f26011183c2804460f12011183a5804460592011183458044607860111819c80446033a0111808c8044600b20111803c804460bda011181588044614ae011185608044606ce0111807c804461176011183738042615e2010984eb82b8a00f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x69f0088c12e4022304b70088c19d4022306770088c1964022306cf0088c124c02230a870088c1254022304bb0088c00b402230a810088c1524022305bf0088c00f4022306530088c199402230a710088c2b34022308b50088c2a540223066f0088c127c022307590088c0ac402230a5f0088c299c022307850088c0f0c0223068b0088c253c0223) (ReplayFast.packedGroup 0 0x88c2bc4022304bd0088c0ef4022303c10088c0efc0223))))
def a14 : List (Nat × Nat) := [(18,0xae04c80b8040005), (19,0x3601600ae03000b8040005), (24,0x1e20ae03000b8040005), (36,0x10007f83c81c80e106b833c162060), (44,0x38184741fc0fc07c03c81c808003f81e80e407103701900bc05c), (60,0x23807d02e008003a005), (130,0x11e07f83c415c0a002f00b8040005), (131,0x1d08e060e403f81bc0c804f), (132,0x3c81bc0cf05f027c13a01e), (136,0x17e06682b813a080037018005c005)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b81de8016e077e005b85438016e092a005b85668016e004a005b83378016e143e005b80208016e009e005b801c8016e022e005b80338016e0f5a005b808a8016e0f2a005b83d38016e0786005b80828253200af0af1002bc12ec00af04b9002bc12dc00af0675002bc19dc00af0659002bc1b3c00af0493002bc00b400af0a81002bc152400af05bf002bc009c00af03c1002bc2a5400af03bd002bc0efc00af0a87002bc125400af0acd002bc009400af066f002bc287c00af0041002bc013c00af0039002bc045c00af0067002bc1eb400af0115002bc1a7c00af04bd002bc228c00af0107002bc253400af010501e1400fe063e003f83c8800fe0e12003f825e800fe116a003f847b800fe0d3e003f82f1800fe0952003f8251800fe01d6003f801f8015e10a2005783f08015e0ce20057839b801da007f0669001fc0d0c007f04f7001fc28a4007f02e70349400e6063e0039819e800e6097a0039834f800e6007a00398329800e6116a003982f1800e6095200398253800e60946003983f1800e60fca003983f3800e6129a0039832d800e60ce200398451800e60f4e0039807a800e60e6e0039805d800e602d6003980b8800e6012a0039801c800fe007e0057803b8015e01b20057827b8015e0206005781848015e0d26005783348015e05ce02988027c2bc4009f031f0027c12ec009f04b90027c12dc009f06750027c19dc009f06590027c1b3c009f04930027c00b4009f0a810027c1524009f05bf0027c2b34009f00270027c0454009f04bd0027c0ef4009f03c10027c0efc009f069f0027c2a1c009f04950027c00f4009f06530027c2a54009f066f0027c178c009f049f0027c16f4009f02bf0027c1b9c009f03c30027c1e5c009f07950027c041c009f089f0027c2284009f00570027c1f8c009f07e50027c1f9c009f094d0027c196c009f06710027c03d40175004185788010609760041825c80106096e0041833a801060cee0041832c801060d9e0041824980106005a00418540801060a92004182df80106159a0041801380106022a0041854a801060cde0041801280106143e0041825e80106077a004181e080106077e0041834f80106150e0041824a80106007a0041832980106116a004182f180106093e004180c5801060082004f82de8013e057e004f83738013e0786004f83cb8013e020e004f844f8013e00ae004f802a8013e1286004f80858013e009e0062802bc2bc400af049f002bc2a5400af066f002bc1b9c00af04bb002bc12e400af04b7002bc19d400af0677002bc196400af06cf002bc124c00af002d002bc2a0400af0549002bc16fc00af0acd002bc009c00af0115002bc0cf400af05e3002bc0d9c00af0117002bc18b400af0067002bc13ac00c100418578801060782004181de8010609720041825b801060cea0041833b801060cb2004183678010609260041854380106092a0041825e80106116a004181df801060d3e0041825d80106005a00418540801060a92004182df80106007a0041832980106004e004180c580106159a0041808a80106067a0041854a801060cde0041801280106143e004182f180106094e004182518010600620041802a8010606ce0041808b8010601ee004180208015e01da005780938015e0b66005783168015e1272005780818015e09ce005783458015e0cd2005784a38015e0fd2005784a68015e00d60057851a8015e06860057806c8015e09ee005784588015e0d26005785468015e05ce005783be8015e053200578184800fa00ab0af1002ac271c00ab07670569400c615e20031825d800c609720031825b800c60cea0031833b800c60cb200318367800c6092600318016800c61502003182a4800c60b7e00318566800c6004e0031808a800c6152a00318337800c6004a0031850f800c6097a003181de800c60782003181df800c60d3e00318543800c6092a0031801e800c60ca600318252800c6128600318085800c6009e00318484800c6076e0031801880112009f04bd0027c22d4009f018b0027c0cf4009f00970027c04ac009f09eb0027c0494009f094d0027c040c009f09c10027c251c009f06690027c1a2c009f07870027c2ba4009f07fb0027c2b7c009f0a9d0027c19c4009f065b0027c0d1c009f072d05194011615e2004584a18011602160045824f80116094e0045825180116094a004582e28011600c60045802780116061a00458373801160fee004584eb801160ebe0045801f80116061202308018c2bc4006300270018c12f4006303bd0018c0f04006303bf0018c1a7c006304b90018c12dc006306750018c19dc006306590018c1b3c006304930018c2a1c006304950018c12ec0063002d0018c2a04006305490018c16fc0063003d0018c194c00630acd0018c2a540063066f0018c127c006300410018c016c006301170018c1714006300630018c0c34006306e70018c1d7c11a1002785788009e097a002781de8009e0782002781df8009e0d3e0027825c8009e096e0027833a8009e0cee0027832c8009e0d9e002782498009e150e0027824a8009e0976002780168009e1502002782a48009e0b7e0027801e8009e0ca6002783328009e14d2002785388009e0062002783ae8009a00630af10018c0f04006303bf0018c1a7c006304bd0018c0ef4006304b90018c12dc006306750018c19dc006306590018c1b3c006304930018c2a1c006304950018c12ec0063002d0018c2a04006305490018c16fc006300310022c2534008b08a30022c1994008b0a950022c19bc008b00250022c287c008b003d0022c194c008b0acd0022c22d4008b049f0022c129c008b04a30022c0cd4008b029d0022c0a6c008b06690022c295c008b07a50022c1ddc008b00390022c0724008b005b0022c0444008b09430022c044c008b03b70022c0154008b0045002bc1b9c00af075704ea401560ba20055825380156094a0055802a8015e00ae010d80868048609ca012183e2804860d1601218512804860f0a09d28089c011c1005) (ReplayFast.packedGroup 3 0x39844f800e6022e00398373800e6138e0aae8012c2bc4004b04bb0012c12e4004b04b70012c19d4004b06770012c1964004b06cf0012c124c004b002d0012c2a04004b05490012c16fc004b0acd0012c009c004b01150012c0cf4004b0a950012c19bc004b0025001cc287c00730a87001cc1254007303bf001cc0ef4007303c1001cc01040073031f001cc013c00730039001fc0d9c007f0117001fc03dc007f007f001fc03b4007f0127001fc05a4007f0057001fc016c007f05b7001fc16cc007f04e7001fc040c007d005b85788016e0976005b825c8016e096e005b833a8016e0cee005b832c8016e0d9e005b82498016e005a005b85408016e0a92005b82df8016e004e005b81e08016e152a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39833a800e60cee0039832c800e60d9e00398249800e6150e0039824a800e6097600398016800e61502003982a4800e60b7e0039801e800e60ca600398012800e60aa6003982a7800e60f22003983ce800e613c6003981e1800e6020e00398013800e60f2a003982aa800e6159a0039808a800e6152a00398337800e60bc60039824f800e6024e) (ReplayFast.packedGroup 0 0x398578800e6097a003981de800e60782003981df800e60d3e0039825c800e6096e))))
def a15 : List (Nat × Nat) := [(18,0xd805700b8040005), (19,0xae03000b8040005), (24,0x3781600ae04e00b8040005), (28,0x2c20b105700b8040005), (34,0x5d008e04601bc0cf05d827013006102d8080032005), (42,0xe406782c013a091), (137,0x23805b01d808003a005)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e90035c0a7c00d70a830035c194400d702c90035c067400d701190035c0ce400d702b10035c221400d708770035c295c00d701df0035c06cc00d701b10035c05fc00d7013d0035c17fc00d706db0035c082400d700710035c20ec1521006785788019e093e0067838b8019e093a006783538019e0cd6006784e28019e0cde006780128019e150e0067824a8019e097a006781b88019e0d3e006784748019e06ee006781ba8019e0fb2006783eb8019e0fa6006783e48019e0626006782f18019e09760067852a8019e1502006781548019e030a006784758019e0592006780df8019e066a006780e88019e03ba006783208019e0326006783bd8019e09f2006782ff8019e0db6006781048019e14560067810f8237200730313001cc12ec007304b9001cc12dc007300390033c19bc00cf06730033c19dc00cf06590033c1b3c00cf04930033c1bc400cf005b0033c018400cf07dd0033c1c5c00cf07730033c0d8c00cf03790033c00fc0159006185788018614e20061818980186093e006180308019e0e3a0067838c8019e0d5e006781c48019e06f2006784eb8019e0082006783c68019e0466006781068019e04160067852a8019e156a09ac8030c2bc400c30a690030c29c400c303130030c015c00c3004f0030c1dd400c303890030c0d8c00c309d70030c009c00c3089d0030c2aac00c302050030c1e3400c305cd0030c2b3c00c3053b0030c034c14a9005b825c8016e096e005b82958016e0a5a067c802bc2bc400af0a71002bc29a400af004f002bc0d8400af037b002bc271c00af0027002bc227400af0aab002bc081400af078d002bc173400af0acf002bc14ec00af00d3052a4013e15e2004f85388013e093a004f824f8013e007e004f80568013e0d4e004f81b28013e0cd6004f84eb8013e0082004f83c68013e0466004f81068013e0416004f852a8013e156a09ac8020c2bc400830a690020c29c4008305cd0020c0b14008302a1053a400fe15e2003f8534800fe14e2003f83c8800fe0eba003f8162800fe05420a74801cc2bc4007307d9001cc1f5c007307d5001cc0c4c007304a9001cc12740073049f001cc129c007304a3001cc1294007309c5001cc250c0073066b001cc1f7400730775001cc1c74007306e7001cc17ac007306a7001cc0aec007309d7001cc0a1c0073002d001cc15a40073054b001cc15fc0073054d001cc160c0073010f001cc02b4007303a9001cc1c2400730791001cc1e74007305d5001cc0b1400730235001cc01ec00730339001cc0c34007300810028400b615e2002d8143800b613ae002d815d800b6004e002d84c6800b6113a002d8056800b603c2002d8000800b6135a002d852a800b60a46002d8106808e2004f0af10013c275c004f02bb0013c1e44004f079d0013c1d74004f0a7d01624009615e20025825e8009609760025825c80096096e002581e0800960cea0025854a80096077a002581df800960cee00258337800960d3e0025832c800960d9e0025824980096150e0025824a80096005a00258540800960a92002582df80096007a0025832980096004a002781898009e004e003983c8800e60072003f8332800fe14e2003f802f800fe1542003f850f800fe14ae003f83ba800fe156e05ec801cc2bc4007304bd001cc0ef4007303c1001cc0efc0073069f001cc12e4007304b7001cc19d400730677001cc1964007306cf001cc124c00730a87001cc1254007304bb001cc00b400730a81001cc1524007305bf001cc00f400730653001cc127c00730a95001cc19bc007309c5001cc19ac0073049d001cc00e4007f06a7001fc271c007f0027001fc1e74007f0025001fc1c1c007f07db001fc2b640bd900398578800e6004e003983c8800e6004a0039825e800e6077a003981e0800e6077e0039834f800e609720039825b800e60cea0039833b800e60cb200398367800e6092600398543800e6092a0039825d800e6005a00398540800e60a92003982df800e6007a00398329800e60e360039838c800e60cca0039802f80df2004f0af10013c0094004f03130013c12f4004f03bd0013c0f04004f03bf0013c1a7c004f04b90013c12dc004f06750013c19dc004f06590013c1b3c004f04930013c2a1c004f04950013c12ec004f002d0013c2a04004f05490013c16fc004f003d0013c194c004f0a950013c19bc004f049f0013c009c00730665001cc29c400730031001cc0d9c0073071d001cc1c6400730717001cc17b40073037d001cc1b9c00730a63001cc1e34021100318578800c6152a00318337800c6015a0031802a800c6143e003183ba8250a004f0af10013c0094004f03130013c12f4004f03bd0013c0f04004f03bf0013c1a7c004f04b90013c12dc004f06750013c19dc004f06590013c1b3c004f04930013c2a1c004f04950013c12ec004f002d0013c2a04004f05490013c16fc004f003d0013c194c004f049f0013c2a54004f066f0013c2714004f066b0013c1274004f071b0013c1dc4004f06a70013c276c06f90025857880096097a002581de800960782002581df800960d3e0025825c80096096e0025833a800960cee0025832c800960d9e0025824980096150e0025824a80096097600258016800961502002582a4800960b7e0025801e800960ca60025856680096116a0025801380096022a00258012800c6066a003182a7800c60072003180c5800c60062003f802a800fe06ce003f808b800fe01ee003f8093816ca00730af1001cc12ec007304b9001cc12dc00730675001cc19dc00730659001cc1b3c00730493001cc00b400730a81001cc00940073054f001cc154c00730335001cc1524007305bf001cc2b3400730027001cc0454007304bd001cc0ef4007303c1001cc0efc0073069f001cc2a1c00730495001cc00f400730653001cc127c00730a95001cc19bc007309c5001cc19ac0073049d001cc1e440073079d001cc278c007303c3001cc1e5400730039001fc16cc007f00f5001fc03dc007f094d001fc1f8c0d4d) (ReplayFast.packedGroup 3 0x390033c0c4c00cf006b0033c015400cf049d0033c127c00cf07170033c1dcc00cf06a70033c0d8400cf066b0033c019c00ff09c5003fc124c00ff066f003fc170400ff0673003fc19640ced006b8578801ae14e2006b83c8801ae156e006b8562801ae14ae006b85508295200cf0af10033c12f400cf0a870033c125400cf08b50033c1dcc00cf07170033c29a400cf0a710033c009400cf00390033c1f5400cf07d30033c0c4c00cf05e30033c12ec00cf049d0033c127c00cf003f0033c010400cf00ad0033c1e3c00cf078b0033c1e1400cf07890033c1d2c00cf06a70033c0dc400cf036f0033c1a2c00cf03750033c0ddc00cf066b0033c1a7c00cf08e90033c271400cf00670035c152400d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6770040c1964010306cf0040c124c010303a30040c0d94010307d90040c1f4c010305e30040c12ec010304a30040c1294010305b50040c2a0c010300f90040c0674010301190040c008c010301c70442401fe15e2007f8534801fe14e2007f8084801fe0f1a007f8562801fe058a007f852a801fe0562007f85548295a00cf0af10033c009400cf) (ReplayFast.packedGroup 0 0x10304b90040c12dc0103049f0040c1b9c0103066f0040c19cc0103))))
def a16 : List (Nat × Nat) := [(18,0x2b805c005), (19,0xf2070834019e0b1050027c0c001e), (22,0x1e40e1067828013e099048818003c010), (24,0x39019e0b0057024405c021), (28,0x38419e09c03000bc042005), (31,0x7903901c20cf0588280132060), (32,0x8003c81c80e10678280132060), (39,0x1e40e4070833c1400990300078020005), (43,0x1e40e4070833c14006000f0060020005), (45,0x19cc1ca005), (48,0xf2072038419e09c030008403c005), (51,0xf2072038419e0ae030008403e005), (53,0x3c81c80e106782c414009d), (63,0xf2072038419e0a004f82740c001e), (64,0x1fc0da04f02400fa071017808403c005)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x718038803e6152200f98076803e613ae00f9807b803e6151200f98041803e6012600f98054803e601d600f9848e803e609fe06f6807bc275414fd00ed81b2803b6021e037a8075c009401d705e30075c12f401d706930075c1b6c01d705f10075c204c01d7015b0328401c60fb2007183e4801c6004a007182f1801c6097a00718254801c6094600718252801c600e200eb801c803ae0ca200eb81ae803ae0be200eb82fe81a4a01b30af1006cc1f6c01b3071b006cc1c1c01b30313006cc127401b3049f006cc271401b306e7006cc17b401b3066b006cc275c01b30a73006cc1a9c01b30ac3006cc1e74021100778578801de0722007781b8801de07360077802a801de14e6007783ce8042200e307d90038c1f2400e300250038c178c00e304bd0038c12a400e304a30038c129400e309a70038c00e400e306410038c204c00e30071036d400e6062e003983ec800e60fae003983ea800e6014e00398054800e600f60039836e800e600e206da8011c1f64004707d70011c1f54004707d30011c0c4c004700250011c29b40047067f0011c178c004704bd0011c12a4004704a30011c008c00730667001cc1994007303df001cc0f8c007303e1001cc2a1c0073069f001cc124c007305c1001cc196400730677001cc19cc0073066f001cc019c00730701001cc269c00730039003bc1f7400ef0717003bc1dcc00ef05ed003bc0dac00ef0381003bc015400ef011f003bc043c00ef07e5003bc253400ef0671003bc0eb400ef00d9003bc029c00ef00a9003bc05d400ef00770075c28cc01d7015f005d403660fb200d983e4803660c8200d982f98036600e206da801cc2bc400730a6d001cc19fc00730023001cc199c00730665001cc0f7c007303e3001cc0f840073069f001cc019c00730a87001cc124c007305c1001cc196400730677001cc19cc0073066f001cc0c4c0073049f001cc1b2c007309d7001cc29cc00730039006cc0e3401b30775006cc1c7401b30381006cc0dac01b300ad006cc1e7401b30233006cc083401b3020b006cc295401b30b0d04d64019e150e0067825b8019e0972006783278019e14da0067825e8019e0ca2006784478019e13ce006781ae8019e0d0a006782d581a4a00730af1001cc008c0073049f001cc199400730a87001cc124c007305c1001cc196400730677001cc19cc0073066f001cc1b2c007303e3001cc29cc00730109001cc1d7c007303cf001cc12f4007303df001cc29b40073067f001cc199c007308b5001cc1d240073068d001cc1e8c007303c7001cc1e740073078d001cc0f840073069f001cc1f64007307d3001cc1f2400730025001cc178c007309a7001cc00e400cf05490033c1a0400cf01190033c069400cf094f0033c18d400cf01d10033c196c00cf0a3b0033c2b7c129900398578800e60046003981f1800e607c20039834f800e6004a0039825e800e614da0039833f800e60cce003981ef800e6134e0039824f800e60cca00398543800e60926003982e0800e60cb20039833b800e60ce600398337800e60d9600398539800e60212003983ce800e600aa003981b5800e60e32003981c0800e60ebe003981e7800e6116a003983a4800e60d1a003983d1800e6078e003984eb800e60fb2003983e9800e60f9200398189800e60bc60039824d800e614aa00398342800e60432003982fc800e60472003980e8800e604160039804e800e6123a003984d6800e606320039832d800e603ea06c88011c2bc4004703130011c0094004704bb0011c127c004700390011c008c00cf05690033c1bc400cf0a690033c124c00cf05c10033c196400cf06770033c19cc00cf066f0033c271400cf066b0033c019c01b3039d006cc0aec01b309d7006cc025c01b3016d006cc1c6401b305eb006cc280401b309df006cc0ac401b3078d006cc295c01b302a102e64025e15e2009784eb8025e0576009785348025e060a0097802a8025e0f22009783ce8025e156e009781628025e046a009784dd8025e04560ad48033c2bc400cf04bb0033c1bc400cf04930033c170400cf06590033c19dc00cf06730033c19bc00cf05830033c153400cf05810033c15fc00cf054b0033c15a400cf07d90033c1f5c00cf07d50033c12a400cf04a30033c129400cf07170033c1dcc00cf03730033c17ac00cf09c70033c015400cf080f0033c043c00cf07090033c1e7400cf07c10033c0ecc00cf03a90033c174c00cf05d50033c024c00cf0099003d4008e15e2002380128008e0072002381898008e093a0023824f8008e14e2002380118019e00b60067832c8019e0cee006783398019e0cde006784e28019e0cd6006780338025e0d4e009784e38025e050e009784078025e075e009780408025e0ee6009781c18025e003a009783c88025e0eba009781628025e053e009781548295201030af10040c016c010306590040c12dc010304b90040c1934010304930040c2c64010305730040c15c4010305670040c1f64010307d30040c1f24010303130040c178c010304bb0040c127c010300010040c0e5c01030a550040c2a0c010301090040c2754010309cd0040c1e340103079b0040c1d24010309ab0040c176c010303e90040c0f9c010301190040c067c0c69006785788019e14e2006781898019e0e320067838b8019e0706006780008019e072e0067852a8019e13ae006780848019e041a0067814f8019e0e16006783c68019e042a0067811c8019e045202c68011c0094004700390011c1f64004707d30011c1f24004703130011c178c004704bb0011c12e4004704b70011c127c004704a30011c12940047006b0011c0154004700670011c01fc004706e70011c0d9400470a850011c19bc004707190011c1aac004706730011c0104004706770011c1e2c004707850011c1e240047074b0011c1964004703990011c0e840047039f0011c0e8c004706cf0011c054c004704930011c0204004705490011c171c00470a810011c03e40047011d0011c061400470023004bc071c037d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10580398041601660105840b804160bfe010581048041604760105813380416064209b28039c009400e704b90039c12dc00e706730039c19dc00e706590039c1b3c00e704930039c2a1c00e704950039c12f400e708e90039c1f6400e707c90039c178c00e70a2b0039c190400e70073036d4040e06c60103805680de201f30af1007cc29cc01f309d7007cc1e8c01f309f3007cc2aac06c500718578801c609720071825b801c600460071806c801c60cde00718339801c60cee0071832c801c60d9e00718249801c6150e0071824a801c60e0e0071838d801c60fb60071803b801c60d3e007183b8801c60fb2007183ea801c60f9200718189801c6004a007182f1801c6095200718252801c60636) (ReplayFast.packedGroup 2 0xf98578803e6004600f9806c803e60cde00f98339803e60e0e00f98189803e613ae00f9807b803e6151200f98539803e600e200f98547803e60e3600f983ed803e600ee00f9834f803e60ee200f983f9803e601f20105854580416020601058084804160ed20105802a804160e16010583c68041606c20105856f8041606de))))
def a17 : List (Nat × Nat) := [(17,0xcf0570180042005), (28,0x3a11c0c25e0e403200bc05a0290120084018008), (51,0xe84703377039009c005), (56,0x3c81c80cf05700b4042005), (57,0xe845f909703901740ae03880dc042005), (59,0x79039019e07300f0070020005), (64,0x1e40e506f033c13a02f016808403c005), (75,0xe4070833c14009f04e82440c001e), (108,0x17401e40e40678184042005), (117,0xe84703097039019e0ae03300f805a005), (118,0x72033c15209e00f0060020005), (123,0x3c819e0bb050027c11c01e), (124,0x79039019e0ae054827c042005), (129,0x72033c16009c00e0060020005)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa381898028e0b2200a382c98028e0b9e00a383ee8028e0e0e00a383b98028e00ee00a380518037e03f600df80f78037e14ae00df813a826b201470af10051c024c0147035f0051c028c01bf0a57006fc220401bf0531006fc14cc01bf007b006fc295401bf079104834028e15e200a3825e8028e097600a3824e8028e093e00a382538028e051600a381588028e013200a3852a8028e066e00a383638028e070a00a3830a8028e078a00a383e18028e0412022c804cc15440133055701644024e06ba009381af8024e14da0093825e8024e07c20093834f81b4201030af10040c1f94010307690040c07e4010308490040c26b40103007b0040c295c010300730040c17640103021d0040c26c401030279052a401ee0a6e007b82988080200ef0af1003bc194c00ef0593003bc12f400ef0943003bc0e4400ef066f003bc1a7c00ef0673003bc1b6c00ef0677003bc125400ef094b032c401ce15e2007383b4801ce045e007382ec801ce0556007384d8801ce04f20a548026c2bc4009b00c90026c02a4009b00470026c008c009b06530026c0d74009b035f0026c1f64009b07d50026c0c4c009b0a6d0026c12ec009b04a90026c1294009b03450026c1b74009b09b10026c21b4009b08db0026c09e4009b0a570026c26b4009b0a550026c07cc009b03370026c013400e700510039c164400e705cf0039c2b3400e706850039c1f7400e707070039c124c00e706650039c170400e702a50039c196400e706770039c19cc00e7066f0039c196c00e705ed0039c1da400e7021d0117401460626005181ca801460756005183ee801460716005183b480146043a00518155808ba009b0af10026c008c009b06530026c011c009b03450026c26c4009b08db0026c26b4009b086d0026c295c009b01f30026c0d74009b035f0026c09e4009b0a550026c0c4c009b04b70026c12e4009b064f0026c282c009b02210026c013400a305910028c279c00a303ab0028c2a1c00a307e50028c081400a3028b0028c150400a306650028c1f6c00a3038b0028c1da4045d004d8578801361416004d8011801360ca6004d802380136068a004d84d88013611b6004d84d68013610da004d852b8013603e6004d81ae8013606be004d813c8013614aa004d813d801360936004d81108013603da004d818c801360622004d819b8013609e6004d83ea801360fa6004d83e4801360626004d80128013614da004d82f1801360976004d824e80136159a004d8342801360d82004d824980136092a004d82e0801360cb2004d833b801360ce6004d832d801360fca004d812680136040a004d832f801360662004d814580136051a004d833280136129a004d83ed8013611ca004d8026802fa008f0af10023c008c008f06530023c0d7c008f07d90023c1f54008f07d30023c1f24008f00250023c12dc008f04b90023c193c008f0a6d0023c178c008f04bd0023c12ec008f04a70023c1294008f054b0023c1604008f054d0023c15ac008f056d0023c160c008f06f10023c186c008f08cb0023c0f6c008f04930023c1254008f060d0023c164c008f05c10023c1a6c008f06590023c037c008f015b0023c19dc008f06730023c19bc008f00710023c0ecc008f07e50023c01cc008f009d0023c028c008f00c90023c03c4008f01d10023c01dc008f039d0023c282c008f007b0023c011c00a303270028c1ef400a3026f0028c266c00a30a130028c0c3400a309430028c0144010309ad0040c1f6c010304e50040c2674010305150040c01d401d1004782a68011e0a960047825b8011e0972004783278011e1196004783068011e07b60047806f8011e0bc6004781ea8011e034e0047805f8011e09da004780238020601d2008181c9802060662080e803dc29b400f7061b003dc125400f7075f003dc1d2400f703d5003dc253c0271007783f2801de093e0077825d801de0de200778249801de0b820077832c801de0cee00778339801de0cde007784e2801de0cd6007782a6801de0a960077825b801de097200778327801de119600778306801de07b6007782b5801de0ca6007781af801de0626007782f1801de093a007783b9801de0236007785bd801de070e00778074801de109200778198801de124a052e8039c2bc400e707e50039c127c00e704bb0039c1bc400e704930039c170400e706590039c19dc00e706730039c19bc00e709c50039c19ac00e705830039c160400e703130039c127400e703190039c022c00e7012f0039c0f5400e707bd0039c09c400e7075f0039c1b9c00e707dd0039c2dec00e703930039c212400e7021b04d6401c60fb2007183ea801c60f9200718012801c60bc600718254801c6094a0071836e801c6015208128011c1f64004707d70011c1f54004700250011c12a4004704a30011c1294004700230038c1c6c00e307db0038c1dc400e300710039c15a400e7054b0039c15fc00e705810039c153400e705830039c0e4c00e703730039c0e1c00e700550039c043c00e707090039c1e7400e707c10039c1f9400e703a90039c175400e703b30039c01ec00e705d30039c0264012500718578801c60046007183ed801c60e3600718383801c6004a00718038801ce071e007381cb801ce06da00738539801ce0102007380dc80eba00e30af10038c008c00e3071b0038c1c1c00e303130038c127c00e300d90038c01c400e70a8f0039c01cc00ef0365003bc2a1400ef09c7003bc1f94158500738578801ce00460073806c801ce00e200738547801ce0ee2007383ed801ce0e36007384eb801ce00e600778532801de0fca007784078040a00e70af10039c008c00e700d90039c03e400e70a910039c1c1c00e703130039c275c00e700f70039c29cc00e700710039c2a3c00e7066f0039c19cc00e7071b0039c1f6c00e700770039c1a7c00e707d90039c1f5c00e700250039c12a400e704a30039c0d8c00e701090039c1e3400e7079d0039c1e8c00e70adf0039c2a2c00e7036f0039c01bc00e700730082c029c00f5) (ReplayFast.packedGroup 3 0x7d803e802ce0cc200b38331802ce074a00b382e0802ce150200b383f3802ce0cb200b38481802ce04e600b384a2802ce0cee00b383cd802ce0ebe00b3852b802ce135a00b38339802ce079a00b380f9802ce0bb200b3832d802ce01060034801cc02cc00730653001cc0d740073035f001cc0c4c007304b7001cc12e40073064f001cc12f4007304bb001cc12a4007304a3001cc1294007300a3001cc0e54007303d9001cc198c007307dd001cc1dcc0073069f001cc2a1c0073038b001cc0dfc00730495001cc0204007306db001cc0eac007305ab001cc00e401bf0a81006fc0e9401bf0551006fc156c01bf01e7006fc1fc4042500a385788028e0ca600a381ae8028e06be00a383eb8028e0faa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb3819b802ce092a00b3852a802ce129600b38481802ce0cb200b383af802ce0e9200b3832f802ce129e068c8053c0f640b75007d8578801f61416007d8054801f6014e007d8329801f606ba007d81af801f6096e007d825c801f60c9e007d825d801f60952007d8251801f6094a007d81a0801f60b56007d827b801f60a02007d82c9801f61362) (ReplayFast.packedGroup 1 0xb38578802ce014e00b38573802ce0dd600b38329802ce06be00b3825e802ce097600b3824e802ce093e00b3834f802ce0d8e00b38351802ce0db6))))
def a18 : List (Nat × Nat) := [(17,0x6782b8042005), (28,0x4bc1e40e4067027812206a0178084020005), (35,0x3cc1c80ae0488084020005), (38,0x12f07202b812206e0358084020005), (40,0x1b60ce066827811808b02700b0042005), (56,0x15c06e03580b4042005), (57,0xf2072033418e0b0056828013a09a046022c08e01c), (59,0x79039019c09c035013c038005), (61,0x32418e0b00500244118010), (62,0x9783c81c80ce050027c12206701c00c005e005), (64,0x1e40e406382b414009d048811c038010), (73,0xe383c81c80e003301800ac005), (76,0x3841b80d7068031c140060), (81,0x4d01e40e4067027812206a0278084020005), (83,0x19c06a033015809c005), (89,0x2fc0f2072033814009f04702000e406e03501980ac005)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3984d6800e6092e0039834c800e602b600398038800e6075e003983f2800e603e2003980dc800e60b0a003982c6800e6071e00398293800e60f36003983ee800e6120605ce801bc2bc4006f0023001bc194c006f04bd001bc12ec006f04b9001bc12dc006f049d001bc127c006f0037001cc0da400730373001cc1a9c00730371001cc16440073066b001cc1a7c007309c5001cc19bc00730673001cc19dc00730659001cc1b3c0073094b001cc124c00730495001cc00f4150100378578800de004600378329800de06ba003781af800de0fb2003783e4800de062600378012800de096e0037825c800de0c9e003782f1800de097a0037824d800de008e0037801c800de0bfa0037801b80146066600518265801460b220051852a801460d3e0051833180146150e0051824a801460db6005183498014610da0051846d801460aee005182bc8014614ae005184d68014600a2005d8505801760216005d81108017607ba005d80518017602b2005d818c8027200a301f30028c008c00a306530028c0d7c00a307c90028c0c4c00a300250028c178c00a303950028c014400bb07dd002ec1c1c00bb0813002ec0e2c00bb03d7002ec053400bb0159002ec043400bb08470239400de15e20037801c800de008e00378011800de0ca6003781ae800de06be003783ec800de0f9200378189800de004a003782f1800de09760037824d800de006e005d81a28017601d2005d84d8801761026005d804e8017610da005d846d8017604f2005d82d7801760632005d80458017614ae005d84d68017614aa005d85408017603e6005d8249801760b82005d832c801760cee005d832f801760ce6005d8112801760cde005d832d801760146005d83f2801760f7a005d85058017604a6005d82e7801760a8a005d83ee80176045e05ec801bc2bc4006f05e3001bc0094006f0023001bc194c006f035d001bc1f64006f07c9001bc00e4006f05fd001bc011c006f035f001bc0c4c006f04bd001bc12ec006f049d001bc127c006f049b001bc029c006f004d001bc026c006f009d001bc0c64006f0037002ec173c00bb0a0b002ec017400df0a550037c2a0400df03370037c124c00df06c70037c170400df06590037c19dc00df06730037c01bc0107051d0041c26b4010702210041c028c01070a570041c21b4010705370041c14c40107093d0041c26c40107085b0041c2744010706290041c0ec40107008301e94028e03e600a3813d807b200df0af10037c282c00df07c90037c009400df05e30037c00e400df07d90037c027400df03190037c026c00df00230037c194c00df035f0037c0c4c00df0b250037c03ec00df079b0037c1d7c00df093d0037c1e8c00df03d30037c295c00df03c90037c247400df006f0051c0ec4014706710051c2b94014701fd0051c150c04a5005d8578801760ca6005d8053801760b9e005d85058017606ba005d81af801760626005d813980176128a005d82ab801760ab6005d84818017614ae005d84d6801760472005d83ce8017603e6005d84dd80176040a005d803b801760516005d83ed8024a006f0af1001bc0444006f00a7001bc2b9c006f06eb001bc194c006f035f001bc1f4c006f07c9001bc29b4006f05e3001bc12f4006f049d001bc127c006f0499001bc0c44006f0773001bc18dc006f00a3001bc02c4006f01d3001bc0454006f04cf001bc0cdc006f06c5001bc1a8c006f0a55001bc1a34006f0a25001bc156c006f01bf001bc13bc006f005d001bc02d4006d011583e9804560f920115853680456097a0115825d80456093a0115824f804560d8e011583138192a02230af10088c029c022306530088c0d7c022303130088c042c022305cf0088c1f74022307070088c01dc022300930088c1d2c0223010d0088c295c022308810088c14c4022305330088c241c14a9010d8578804360e96010d8145804360562010d806e80436058a010d815b8295202170af10085c282c01bd00f58578803d606be00f58198803d601ea010b80498042e0e96010b806e8042e14aa010b815b8172a020b0a0f0082c1454040500f982ee803e60e8e00f98078803e605a600f98168826c201e305fb0078c01f401e3057704d84013615ce004d83758013606be004d81a48013602ba004d80aa801360bba004d83f180136009a00f181f6803c60e8e00f18054803c614ae00f182fd803c600fa00f182bb826c2015305310054c14d40bc1007d83f1801f6051a007d816680b7a009b0af10026c2b9c009b06eb0026c1774009b07e30026c0d74009b035f0026c12f4009b04bb0026c1274009b049f0026c1b1c009b06a30026c0cdc009b068d0026c2954009b07470026c09cc009b05570026c1564009b02790026c0bf4009b0a570026c26c4009b057b0026c0a3405bd00398578800e6008e00398573800e6004600398329800e606ba003981af800e60fb2003983ea800e6062600398012800e614da0039825e800e6015200398026800e609fa0039803e800e601d20039801c803c60dd600f18053803c6141600f180ae803c601be00f18324803c60d1a06a28074c0d1401d3015b0074c16bc1361007d8329801f606ba007d827e801f60692007d81af801f6096e007d825c801f60c9e007d825e801f60952007d8252801f60996007d82c8801f60d3e007d8330801f60cc6007d82e0801f6150e007d832c801f6092a007d833b801f60db6007d8349801f611d2007d8339801f60dba007d8436801f60aee007d84a6801f60cb6007d852b801f6051a007d83f1801f6059e02e08026c2bc4009b01d10026c011c009b00230026c194c009b035d0026c0d7c009b07d90026c1f5c009b07d30026c1f24009b03130026c0094009b004d003ec00e400fb0a0b003ec01f401d300df0074c02cc01d304e10074c137c01d305910074c06fc07b900b38329802ce06be00b3806f802ce014e00b38059803a60c4e03ec806fc2bc401bf0311006fc1d2401bf0903006fc295401bf02bd006fc2bec01bf0235006fc08841359) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x23001cc194c0073035f001cc0c4c00730025001cc12e4007304b7001cc127c00730565001cc159c00730569001cc2c640073064d001cc0f940073005b001cc00140073038f001cc0e5c00730593001cc124c0073069f001cc196400730a55001cc2a1c00730677001cc251400730495001cc19cc007309ad001cc26ec00730497001cc19bc0073093b001cc1a6400730aff001cc1e6c0073015b001cc01c40b1d00378578800de004600378329800de06be00378189800de004a0037825c800de096e0037801b800e60aca003982b3800e60ad2003982b8800e60aea0039858c800e60c9a003981f2800e606da00398002800e60b2600398249800e60d3e0039852a800e6150e003984a2800e6092a) (ReplayFast.packedGroup 2 0x4785788011e0ca6004781ae8011e06be0047813c8011e1362004781a28011e128a004784d68011e04e60047852b8011e0ab6004782ab8011e0aa2004781998011e0b26004782e78011e00ee004780498011e112a0047815880b1a00730af1001cc00dc00730717001cc1c740073))))
def a19 : List (Nat × Nat) := [(27,0x570084020005), (28,0x7282b8042005), (35,0x1e40e406b83381400600278078038005), (38,0x71c1e40e404881bc0d406602b013c05e005), (62,0x4001e20ee0758334122070), (81,0x6d833415409a048823811600a), (84,0x2000f1077032418e0b0), (89,0x2fc0f2072033814009f04702000dc06a033015807c005), (111,0x1fe0f2063828013e08e), (120,0x2000f207883b81c80cd06382c0122070), (122,0xe383fc1e40e406682800e206602b014409e005), (124,0xe820ff079039019a0c705802440e0005), (130,0x34018e0b0050024410e010), (133,0x1fe0f2063828013e091), (134,0xff079038419a0c70500274122060)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x518038801460766005183b480146096e0051825c801460c9e00518465801460a96005182a6801460c1a005181ce8014607c6005181ae8014606be005183ec801460faa005183e4801460bc60051828c801460a3a0051813a8014613420051852b8014607aa005181588014603fe005180d38014601160051811780146013a0051818680146019200be8023c2bc4008f06530023c0d7c008f04bb0023c011c00a30a550028c014400df05910037c164c00df05cf0037c2a0400df00930037c124c00df0a5d0037c170400df06590037c19dc00df06730037c19bc00df05ed0037c17ac00df02190037c0aa400df005d0037c01bc010709ad0041c14640107051d011c401be03ee006f8290801be14ae006f84ef801be0a62006f8299801be0f1a02c2802ec08bc00bb06f5002ec1e3c00bb079b002ec0b1c00bb0211011b4014615e2005180238014614aa005183298014606ba0051825b8014609720051832780146097a0051825d8014607b2005183318014607ae005181c58014606fe005181ca801460d3e005185438014615020051852e8014605520051810c80146092a005182d5801460d26005184368014611b60051852b80146135a005180fb80146045e0051837a801460f1e005183cd80146058e00518108808da008f0af10023c194c008f035d0023c0d7c008f02730023c2514008f05570023c156c008f0a570023c26b4008f00470028c0f5c00a3038b0028c0e5400a302b10028c22540c2d) (ReplayFast.packedGroup 2 0x37c074400df013d0037c253c00df0a090037c0fbc00df07df0037c1d1c0b910051801b801460e3a005181898014600460051838d801460e320051838b80146007200518023801460726005183298014607b6005182c980146097a005182b6801460ad600518536801460c360051824a801460d36005180128014602b6))
def a20 : List (Nat × Nat) := [(35,0xf2072033814006000f0070030005), (40,0x57021c042005), (46,0x7083781b80a004f8274134099046018003c01c), (55,0x12f07983b01d00d005682000fa06e03681ac0b604f01d8084022005)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1481 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1481 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1481 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1481 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1481 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1481 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1481 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1481 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1481 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1481 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1481 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1481 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1481 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1481 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1481 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1481 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1481 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1481 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1481 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1481 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1481 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1481 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1481 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1481 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1481 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1481 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1481 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1481 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1481 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1481 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1481 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1481 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1481 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1481 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1481 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1481 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1481 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1481 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1481 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1481 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1481 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1481 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1481 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1481 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1481 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1481 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1481 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1481 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1481 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1481 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1481 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1481 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1481 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1481 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1481 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1481 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1481 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1481 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1481 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1481 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1481 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1481 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1481 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1481 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 53, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1481 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4149) : outRef i%2≠0 → outRef i/2<1481 ∧ newAt (outRef i/2)=i := by
  by_cases he0_32 : i<2048
  · by_cases he0_16 : i<1024
    · by_cases he0_8 : i<512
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
            · have h := routePg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
      · by_cases he8_12 : i<768
        · by_cases he8_10 : i<640
          · by_cases he8_9 : i<576
            · have h := routePg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := routePg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
          · by_cases he10_11 : i<704
            · have h := routePg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := routePg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
        · by_cases he12_14 : i<896
          · by_cases he12_13 : i<832
            · have h := routePg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
          · by_cases he14_15 : i<960
            · have h := routePg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
    · by_cases he16_24 : i<1536
      · by_cases he16_20 : i<1280
        · by_cases he16_18 : i<1152
          · by_cases he16_17 : i<1088
            · have h := routePg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := routePg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
          · by_cases he18_19 : i<1216
            · have h := routePg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := routePg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
        · by_cases he20_22 : i<1408
          · by_cases he20_21 : i<1344
            · have h := routePg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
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
      · by_cases he24_28 : i<1792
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
            · have h := routePg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
        · by_cases he28_30 : i<1920
          · by_cases he28_29 : i<1856
            · have h := routePg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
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
  · by_cases he32_48 : i<3072
    · by_cases he32_40 : i<2560
      · by_cases he32_36 : i<2304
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
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
        · by_cases he36_38 : i<2432
          · by_cases he36_37 : i<2368
            · have h := routePg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := routePg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
          · by_cases he38_39 : i<2496
            · have h := routePg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := routePg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
      · by_cases he40_44 : i<2816
        · by_cases he40_42 : i<2688
          · by_cases he40_41 : i<2624
            · have h := routePg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := routePg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
          · by_cases he42_43 : i<2752
            · have h := routePg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := routePg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
        · by_cases he44_46 : i<2944
          · by_cases he44_45 : i<2880
            · have h := routePg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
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
    · by_cases he48_56 : i<3584
      · by_cases he48_52 : i<3328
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
      · by_cases he56_60 : i<3840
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
        · by_cases he60_62 : i<3968
          · by_cases he60_61 : i<3904
            · have h := routePg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
            · have h := routePg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
          · by_cases he62_63 : i<4032
            · have h := routePg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4149 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4149 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4149 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4149 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4149 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4149 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4149 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4149 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4149 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4149 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4149 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4149 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4149 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4149 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4149 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4149 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4149 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4149 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4149 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4149 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<4149 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<4149 → wantedMask (newAt (1344+i.val))=get4 s21 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<4149 → wantedMask (newAt (1408+i.val))=get4 s21 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 9, newAt (1472+i.val)<4149 → wantedMask (newAt (1472+i.val))=get4 s21 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1481) : newAt i<4149 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
