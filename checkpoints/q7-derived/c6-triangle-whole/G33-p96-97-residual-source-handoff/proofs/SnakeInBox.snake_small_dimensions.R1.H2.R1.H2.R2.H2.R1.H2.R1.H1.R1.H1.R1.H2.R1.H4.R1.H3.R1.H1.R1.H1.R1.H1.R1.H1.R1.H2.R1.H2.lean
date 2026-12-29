import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0xc6c3164c052ed0aa45720ac02ac09d867e09cc27219ec27019e026f4bb01f315c41f607d41c516c41c307085ad07041c016b05ab06fc58107901e607b420f0d9c1b809ac2680d883610d8026509902f50bb82ed0bb025b096425809582550950220085c21608541a806941a206841a0 else 0x4c9d31a4c2134f4c9931919946631a0934e4c18592165930515e05772460b3d4d093344c8d3174c112f1246c3480d0836b0db13224c592f00b189060b382cb0be49ca09fc9cb09f89c709ec9c64c0c1fa240c1fd07f0223244c1d224d81d124c01ce24bc9114c513024bb83140c54324) else (if page < 3 then 0x26a49ad33309a826b09ab33293784d493294c7130a4bdc85721588263570823357c82f2090d5e1cf8d04340c73b380cd02193c64e331c64d1950ddc33104b012bcd5512a8cbe12b0cf633d53510d58370324cce13380c8f0dc82860a14cdf0a08cd93360c9607681d5321135a4d41338 else (if page < 4 then 0x31a0c674e213864e0936e4cb131f4c34c533148c513140c40310ce0930fcc423110e0b3b5d3854db53544c7930c2f70bd92f60bd22f50de52f44de42f54de82de13804db13674d4d3494ced31d4c2d2f82c60b1d2c68afc2bdcaf935c0afa2920a422940d0b2904a4f3424a4e34209aa else 0x440cc3030d8c312eecbc22d94b6e2afd1bb28c8a2a264899b264c9941fac7f11fb9074438870f1c4c712414067219d110e442910918c863143850003ff45a416950e6437d0de434445f11984623fd8ff50d6835c41bd06e413104d41290023ff0ff93fe138a4e253834dbd3564cb4c6a))) else (if page < 7 then (if page < 6 then 0x3e692ab3e0920c3de4f783ddd2034a68f5e47e51fc4a54f343cacf2a3bb51d747592773b851c14988ec53b0d1a24698e7f39d8e7539d127c4a5913b3854e14449912544a912444a525b37f8df337c50fb43f923d43f523c375d094425d258426d26741a8d7b3610d7a3620cef32dd225 else 0x10cc472109c4030fe43ea0f183b10e7838b05d416e0584155060412b04840f203780b64890c833ee4fb43e1cf643cfcef43b94ecc3a28e33387ce0c37e8dec3684d133338c773178c452fb4bd62cccb0829449ae23f886f20c873f1a2465716f058c12d43780bfc22c3ebcfad3eb0f9b) else (if page < 8 then 0x27749d8262898525ec97225b095f254c94e1f3c7c41ef48081ecc78e1e1c7761c147001be46f51bac6e51c646de1b486cd1b206c21ad46ab1a5462818906211874619184c60e18e460717f85f917d45f117a85d017105601568556153452f14a4523145c50b13f84ed115444f112843a else (if page < 9 then 0x4ef53b93e20f683d34f473c30f073c0cefe3aa4e60396ce543938e4838fcfa63714f953708dbe3c70db939ecdb23504c223044c093008c352fdcba52e7cb992e4cbc02df0b5a2d58b542d48b502d34b4a2aa8aa52a7ca992a40a882b74a7e29a0a53287ca0f282ca0328bc9fb27a49e2 else 0x458d16242e50353f7cce83b54ed324f0ebd24e8ebb3a84e9a3a64e971a20e0216ec5b8326c58b36f0dad36ac55d1520e0a151cde7377854636ecdaa0bec22b08a4cc13300228322cc89321c15a04f4d073324cc332f452713884d3134825a095c1c406e41a706900bf028809f4f013be)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x39bd1e40dcc6381c6018544e885c32682900104d6e35752be45ed29c45992804a31046441117a45e517845dd11844551164a7d0ef43b123048bd0ed4a3d22e4a350d74a212854a0d2904a11282417105b49792574164cd1403100b490123a402522948a122731f525a48ed23545b5164 else 0x2c4b139a10a809407931fcc343477d26649950994504fc339c457a082820b08242e80b982e748d02a742c50a31278bc62c4907931902d2120c347436106544fc1f84afcdd148790a742b50a506b4cc22f2c18332fcebe11a8817090526e45100a346d91e50dd10db3ffd17511b1147) else (if page < 13 then 0x1c6c71a18ec63a00200243be0f413d00f423ac8eb3202c80a3dc0fb33e88dd836a00003764e004efccbb4eeccae32f0cf14ef0bc34edcbc530dd3b62b893b52b913b426753b3251c99f28d93b24ec53b04ebd3ae4e44f8d3df4e3a3a04e0133c8c392dc4a383a58da74ee12643548cb1 else (if page < 14 then 0x47fd20047988132c08d11213cf25427071d3ea829621402bc3628a430a38cd70cfc7113748d540dc47540aecade0c7117c45bce6a0b408293560cb01d208732dac00d26e0194248466b07dc59d0b842de081820508002030810249091024606641953640c8231c0b3c26c4e2d218857f else 0x3104ce22dd4b7328f472e2dd064a2dd864b2f1c81a193063f19086452ba0ae92bb48182b9911f421511c47d11d144d10f5447913042251f6474d2dc4b752084acd1354b5484528e44a328f8a3c19209a6269c9a22690e853df8fa330e8e863ce84a5121048012484a73edd13e481114b))) else (if page < 17 then (if page < 16 then 0x1ca872f1cc4c5c28cd19a43d919f46811f343e508c4238b282c9cb31424519d46f071f1c9086821a486e423d1d0473cc752ca4be4315d12147b91e746f51be448d0f143c9083422114a4530f3b3a0d13345351e84854c3c2f38f7f2074e87454d1e948612234ac12b14b4d2b24b5117d else 0x49acf300a851de1cb0d0e1cad2b448e0cff0b047e507a8d7c450033a256cb1c45cccf4340004c0c810430b5101319906b345d0d0f21390900a882d5122047d1d1877e1d1cf1f121c2631238f20201484438901b011f83010c20fb80c1030724088390d300c020b832143dd1ec43e0b6c) else (if page < 18 then 0x41746473318e6d355c84121081dd194463e0a51084379872312d85d415c087b21f032b45c0a7b449ce5e12710860d38f730d3436a0edc3503ea0f0e461cf1e21e4c3d35d087a0eac4640ed43f71c9c74d3ef82b83544af51ee0c123194f2109e872139f513d2b651d8459d11b3bdd045 else (if page < 19 then 0x4a2883f2024deb2f2916b39c8f1b3a202741c500990260bba00d506645c899a39e4e7a264510f28c056e28c510845d84a1214cacd15bd16e45c500d11b8adc4044c5f37683263ab8260194900f19412810cb105f4180bbd125082b089c1c8076c85f165cff0215100e433c1b10c6858d else 0x4f18ccd11f0d12212097139b00723cf833645b11010ca8fa745a0d5045a4bc8018516a39e080d3c74ec8377c86b)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0xc8939907d0a254e8c5792bd53a308403632b94ff130782f13d143564978cb22bbc9c330ac35319fcd4715f49d30c3048a43e873235013a301111e41b806d82bdc2bb07dc042166006e01941aa0db08690bb117f0d7803d0000c832ca0d7041bc37b11e104e496c98c49a10fe3980064 else 0x4e8d3a34e8d3a3208d3a345293a309b13a34e8d3a34e8c3323f553a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8cc324e8d3a34e8d3a34e8d3a34e8c2974e8d3a34e8d3a34e8d3a3266033b0f493a311a13a34e8d0434e8d3a31fb44fc4e8c7ee4e8c578) else (if page < 3 then 0x4e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a32bc13a34e8d3a34e8d3a34e8d3a34e8d3a33a953a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8ca304e8d3a34e8d3a34e8d3a34e8d3a34e8d3a3 else (if page < 4 then 0x4e8d3a34e8d3a34e8d3a30cb13a34e8cf394e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a32b9d3a34e8d3a3 else 0x4e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a3))) else (if page < 7 then (if page < 6 then 0x4e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a3 else 0x4e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a3) else (if page < 8 then 0x4e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a3 else (if page < 9 then 0x4e8d3a34e8d3a34e8d3a34e8d3a34e8d3a33de53a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a3 else 0x4e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d1574e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a3)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x4e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a3 else 0x4e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a3) else (if page < 13 then 0x4e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a3 else (if page < 14 then 0x4e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a3 else 0x4e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a3))) else (if page < 17 then (if page < 16 then 0x4e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a3 else 0x4e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a3) else (if page < 18 then 0x4e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a3 else (if page < 19 then 0x4e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a3 else 0x4e8cca04e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a34e8d3a3)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x47813c05e01f008003e01600747813c05e01f007c0340160074742331d088c7013803c010007403401400647013805c01e008003a01a00a47013805c01e008003a01a00647013805c01e008003a0140065b01d806c0176c07601f00ddb00f806c017d807c03600bb603b00e806fb00e806c017d807c03a01bf807403600b8c84463009801c008003201600a00223009802c00e004001900b00523009802c00e004001900b00223009802c00e004001900a0022b80dc02e007ae03700f805eb807c02e007dc03e017003d701b806402f5c032017003ee01900b801eb807c032017dc03e01900bfc032017003ea01d00c805620090018008002200e00600222009002800c002200e00600222009002800c00400110070022100880340133c05e01f007cf017803c00f3c05e00f005de01f007802e780bc02200f9e01f008803ef00f804401f7804401e00bf804401e00b9a02d00e8036680b402200d9a01d0088036d00e804401b3405a00d005cd00e80340176807401a00b9a011006802ed0088034017d008803401724052019004c9014804401324032011004d20190088026480a4012007a4032009003c9008802400f48044012007c8044012007,0xddb0d770d130cfd0ce70c830c1f0bbb0b570b290afb0acd0aa00a720a450a1809ec09d60972090e08aa0846081807ea07bc078f07610733070606d806ab067f065205ee058a052604f904cb049d046f0442041403e603b9038c03600332030402d602a9027b024d022001f201c50199016b013d010f00e200b400870059002c0000) else (0x28211fa08476821199d84be7611f9d8476740ba03d00f807803b019006a740ba03d00f807803b015006bd80ec06601b9b84be6e1199b02d807c03801b80c804c0169b02d80ec03e01c00dc04c0169a8466680b403a00f00700350190052680b403a00f00700350120053a80e406a025ec06e035019cbc25b2f094cbc23f2f08ecbc2332f088cb815c06e01f00c005e02a0134b815c06e01f00c005e02a0074b815c06e01f00c005e0260075e02b013803f1017809c01f2d08fcb423b2d088cb015803c01800b40540240064b015806c01e00c005a02a0124b015806c01e00c005a02a0064b015806c01e00c005a0240066d01680ac01bb407a02d015eb01780ac017ac07602f015f602f015802f580bc05a02bbc05a02b005f602f01680ae521199402a007003001480980480089402a00d003801800a404c0249402a00d003801800a404c0089402a00d003801800a4048008d20290128027480c4052025ce02f013801f380dc05e027dc05e027003e701780a404f780a404e007dc05e029013ea02d01480963e11d8f84663e1118f027807c02000f806802c00e8f02780bc02000f806802c00e8f02780bc03e010007c03400e,0xd9e0d880d720d5c0d460d300d1a0cb60c520c240c0e0bf80b940b300b1a0ab60a520a2409f709e109cb09b5099f09890973090f08ab0847081a07ed07d707c107ab074706e3067f061b05ed05bf059105630536050804db04ae0498043403d0036c030802da02ac027e0250022301f501c8019b016e01580142012c00c800640000)) else (if page < 3 then (0x3881a4092029f207103480a7c81c40d2049d206702480a7c81a40ce029e206903380a7881a40ce049b0853ec212fb0847ec211db08466c2111b0038010006102f01600a0020b0038010006102e01600a0020fe05f027807ff817c0ae04fbe05b027807ff817c0b604ffe06102f807f0817c09e01fc205f02d813fe81840ba01dfa06102e8137e81740b604dc205d02d8077e81840ba05bc205d02d8137c8164092019c20590248067c81840b2049b20570248067081640ae019f206102c815f081640ae049e205102780470814409e011e2061028813e8813c092011c205102781268813c09a011e205102781370814409e04da784be9c06e02f014009e04a023003b3c09e047007e7817c09e047cf037813c0979e05f027812f3c09e04b023e7814409e00fd604f025802ed813c09600bd605b027812e7813409600bd604f026812ed813c09a04bcf063813c08f8e04f023801e7812408e007ae04f024811e82135a084be82129,0xb3a0b0c0ade0ab00a820a540a2609f809e209cc09b609a0098a0974091008ac087e0850082207f407c60798076a073c070e06e006b206840656062805fa05cc059e05700542051404e604b8048a045c042e040003d203a4038e032a02fb02cc029d026e023f021001e201b401860158012a00fc00cd009e00700042002c00160000) else (if page < 4 then (0xbf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe85e6fa171be8586fa141be847efa11dbe8466f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3f81ec0b603bfe07b03580eff81ec0d605bfa07b02d80efe81ec0d603bfe07d03d80eff81f40f605bfe07d03d81aef2171bc8506f212fbc8476f2119bc03e010007903b01d00d0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038fe07702b80dff81dc0ce037fe077033815fc81dc0ae037f2077033815ff81e40ee037fe07903b815fe81e40ea035b88586e2141b884eee212fb884b6e2129b88476e2119b88446e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c3f81bc09e02fde06702780bf781ac09e02ffe06f035813f881bc09e02ffa06d02680b7881b409a02dfa07103680b7e81c40da04dda06b02680b7e81b40d602dfa06d0358137881b40d602de206d0358137c81a4092029,0xc100bac0b480b320b1c0b060af00ada0ac40aae0a4a09e60982091e08f008c2089408660838080a07dc07ae07980782076c0756074006dc0678061405e605b8058a055c052e050004d204a4048e04780462044c04360420040a03f403de037a031602b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0x7d02f81780bb05902a81357c0bc05d82c815409a01d7d02f81780bb05902a8075f40bc05d82c815409a01d5f02e016e0b2053025806dec0be05c02dc1640a601b5e02e016a0b20520250069e80bc05c02d41640a401a7702c015e0aa053023805de20ed05882b7b01780b005682a814802cec05e02b41540a404600b2e01600a90530290110028e805c02c01520a605200a3a01600a90530290110028e805c02a414c0a404400a37814009f04d025811c01ede05f028013e09a047007b7817c0a004f825811c01e9f04d825c11f4209f04d825ef014009d04d025011801cdc05e028013a09a0460073701780a004e825011801cdd04e826c11b7409e04e026c12408a00d6d02e813809b0490228035b60bb04f826f6c13e09d04ddd827c13a09bd805c02801320960440063601700a004c8250110018d905c826412f7209904b82266412e095044eb0278130097049021802dac0b604f025c12408600b6b82dc13e097d704f826412f6e09f04c825ed413a09904ae8028012208e0460220021a00b0050024411c08c0086802c014009104702200214209104682264411e08d044d7027812008f045021801d9c0ae04f023c1140860076782bc12208fcf04f824411f620ad04882373415a091046e6827412208dc90548264113920a9048822724132091044d48264122089bf85f6fe179bf8586fe141bf84befe11fbf03f810007f03d01d80bc03e,0x103f0fe90f930f3d0ee70e910e3b0de50d8f0d390d0a0cb40c5e0c080bb20b5c0b060ab00a5a0a0409d509a6095008fa08a40875081f07c9079a076b073c06e6069006610632060305ad0557052804f904ca049b044503ef0399036a033b02e5028f02600231020201d301a401750146011700e800d200bc00a60090007a00640000)))) else (if page < 7 then (if page < 6 then (0x10007e83e81d80dc05e01f3f41ea0ed06efe03ec1e40ea06d02e80f5fe0fb06d82ee000f907b03d01b00b803c4001f20f607403601700788003e41e80e806c02e00f1f20f707482e7e41ee0e906cfc03dc1e40e606b02d80edfe0f706b82dffc1f20f705bff83e41ee0d78003c41dc0ec07403400e10007883b81d80d005801c2000f107703a01a00b00387f03c01de0ea07302b80ddfe0ef06782bfc41de0cf057ff83c41de0cffc07803b41d40e406601b3c41da0cd056fe83c41da0cdf807803a41cc0e406401a3e01d20e60720320150068f10748324153f20f107482a6000e106f03701b00d00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500183841ba0d9068f0837c1ba0d9ff06f836c13ff80e006e83681a809c02e7e03801ba0d406602700b9fa0dd0668277841ba0cd04efe83741b609ddd06d833413bc20dd06d8277841ba0db066fd03781b80db06502680b5f00e006c83581a80c802c7c03641ac0d406402600b1c20d90648267e41b20d704cfc83641ae0c9e106c835c133c20d906b8327d81bc0d806b831812c056e10688324123c20d10668247c41c20d1066f8834419e091e106f834419fdc0de068033c1940c604777833c11e04fef067831c09f9e0cb047813fbc19e0cb027f603701a00cd0650230099d00d8068032418c0880246b833c1920c7,0xfc10f6a0f3b0ee50eb60e5f0e080db10d820d530cfd0cce0c9f0c700c190bc20b6b0b150ae60ab70a880a320a0309d4097e092808f908ca0873081c07c5076e073f071006e1068b0635060605d705a80579054a051b04c5046f041903ea03bb038c035d032e02d802a9027a024b021c01ed019701680139010a00db0085002f0000) else (0x1c00a30480180021aa0a304800428c12005500857028c12002e00856028c12002c00854028c12002800851827812001e00851827012001c008518260120018008518240026010fc05181f000bf00a303c0017c0146070002f0028c0c0005d50518016d8146036002da028c068005a304f007800b4609c00e00168c120010002f1c18dc7023404103fe07ffb03dfb81dfc40e3de06fed036f481a7840c3be05fdd02eed816f640b3ae057d1028e68137240937e03fbd01edd80eee40736e037b1018d780beb405b52029a3011d080867c03f3a01d9b00dcc80665c02f2a01591008c7803e3401b120098003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f4001fa0fa07a037017807c,0x8a108650836080707cb078f0753071706db069f06700641061205e305b4059205630534050504d604a70491047b04650450043b0426041103fc03e703d203bd03a80393037e03690354033f032a0315030002eb02d602c102ac02970282026d02580243022e0219020401ef01da01c501b0019b01860171015c010500ae00570000)) else (if page < 8 then (0x1680ac05180d00595c0ac05180b8059f80a805181f0051f00a805181e0051e00a805181c0051c00a80518180051500a302a80a2e81500a301d00a2d01500a301a00a2b81500a301700a28c13c07300f5182780ca01ee005182780c001ed5051827803d4609e02a807ad014609e01a007ab814609e017007ab014609e016007bf814609c03f0073f014609c03e0073e014609c03c00728c13807300e5182700ca01ce005182700c001cd505182700394609c02a8072e814609c01d0072d814609c01b0072d014609c01a0072b814609c0170072b014609c0160072a014609c01400728c13c09c00f0073f814609803f0063f014609803e0063e014609803c00628c13007300c78028c13007000c5182600ca018e005182600c0018d505182600314609802a8062e814609801d0062d814609801b0062d014609801a0062b81460980170062b014609801600628c13c09800f00628c13809800e0063e0146078009f8028c0e0013a3032804f80146060009db028c06c013b405180d00275c0a3017004eb014602c009d4028c050013a304f00780274609c00e004ff014609003e0043e014609003c00428c1200730085182400ca010,0xda10d650d290ced0cb10c750c390c0a0bce0b920b560b270af80abc0a8d0a5e0a2209e609aa096e093208f608c70898085c082d07fe07c20786074a070e06d20696065a061e05e205a60577053b050c04d004a10472043603fa03be03820346030a02ce029f0270024e021f01f001c1019201630134010500d6009a005e002f0000) else (if page < 9 then (0x1ac0d3b978c97fc0fc05181f80f9f80f805181f00f1f80a303e01cfe0146078039ff03c014607e0387e03c014607c0387c03c014607803878028c0e6070fc05181f00cbfc0e005181f80c1f80e005181f00c1f00e005181e00c1c00a30398183c01c00a30380183801460650307f035414607efe05181f80abf80d505181f3f014607c02afc028c0f0055f006a828c0e1e00a30380157801aa0a303070028c0c0055fc067028c0f804efc05d028c0f803af005d028c0e003aba0518194075c00ba0518180075aa0ba05180eae814605501d5b028c0e6036f005b028c0e0036b6051819406dc00b6051818006daa0b605180dae816c0a301d00dbf01680a303e00d3e01680a303c00d2d014607301a7802d014607001a5a028c0ca034e005a028c0c0034b40518154069f80ae05181f005df00ae05181e005d5c0a303980bbc015c0a303800bab81460650177002b81460600176a82b814602eae051815405d740ae05180e805d680ae05180d005df80ac05181f0059e00ac05181c0059580a303280b3801580a303000b3541580a301656028c0aa02cba056028c07402cb6056028c06c02c,0xd250d0d0cf50cb90c7d0c4e0c1f0be30ba70b6b0b3c0b0d0ad10a950a590a2a09ee09bf099009610932090308d408a508760847081807dc07a00764073506f906ca069b066c0630060105c50596055a051e04e204b304770448040c03dd03a10365033602fa02cb028f0260023101f501b9017d0141011200d600a70078003c0000) else (0x29c1474a0a3a3049d1822e8c10fec0d604bf606f035fb03681afb819c04fdc0de067d2067013f7034819fa8197681975819738197d816c0377c0ba05bee05700bd7023805fb815c08f5402bd40ab740ab640abcc0276c027cc0b75c027cc0af6c0af54027cc0ab5c0ab3409600dd2049004d1024802748144093640a204992047004e9024811ec812408f44092047ca0059a005ca04dca049aa0499a049cc027b009dc0275009d600d005ec01a00b9c02e0078e00f003ce009003dc012007a8017400b2005e046efd886b1,0x6560641062c0617060205ed05cc05ab058a056905480527050604f204de04ca04b60495047404530432041103fd03e903d503c103ad039903850371035d034903350321030d02ec02cb02aa0289026802470226020501e401d001bc01a801940180016c0159014701350123010300e400c400a30083006400520041003000180000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x2000e106f036c1a00cd0500182000f107603a01a00b0be04f007ea82e014009904b0063541780a004e8268039a70ce6005df06b827ec008003081780b80500106702b811e20050018008002200e0064b815c072037019007c03b01b80c005e0220090038009c7033813f8e057027f4038b83a81cd5f8147fc0fc07d83c81d40daec05e02c015a0a3fc07c03d41e40e406a7f03e01ee0f2073035bb01600ad0550290119f40be05d82c815409af3051f5828f9c147ca0a3fb06d826f6c19609bdd06d826fec1ba0dbf706b825f5c18e097f706b831f7c1ae0c7d906b825fdc1b20d7d906b831f7c1b20d7d504afa8357741abb20d5db06bed83575c1abda0cd046ee833411bda0dd066ee834419b9a0cb046f503681980cb045012ba4192089d90648227a41b20c9e906883272418e089e9064831f641920c7d1064831f981ac0c8063821808daa0cdd5064e68326cc147560a3,0xa960a3209e809c7097e0935091008ee08970876081f076d074a072706f506dd06940658060f05c6057d0534051f050a04f504e004be049c047a04580436041403f203d003ae038c036a03480333031e030902f402df02ca02b502930271024f022d020b01c201a0017e015c013a011800f600d400b200690054003f002a00150000) else (0x320150098048011004801400600269a028813c0230007903841b80d0050027c1240608003e41e40e407083781ba0cf050024b7012807c03001780b403400e006002fc81c00d406782f81760a004f823811406001b007bc81ac0d406782f81760a004f823803d2e03700f806002f013003a000f107703a01c80d406782c3c41c80d4068833f901c20d4068833f901a80d10678246000e407083781b80d406782836c19e0cb064021a000e407083781b80d406782800c1a809c04c0254124014c805402401120860046402a01300890430023201300900448218011980ac04e023411400ccc04e024011a08a0066602b012008d0450033901a80cc06447007802000e804c019f20f207203841ba0d906a024a000f207203841ba0d406783201400990495801c008003081780b804f0100046f00f804001fc0f206802c00e006f70078033c100071032813c061a20cf047df810007f03d01d80ae03e9601940780300168032c008003e81840bc04f0100074023e00ae04001c40dc06c02800f806002f015003b7817c0a004f826812dbc0be050027c12c08e8003841b80d706382823005701c00d404001d00c80239f03a81cdbb8d8a05a02b4001fe0fa077037817d0007d83dc1e40f107083781a80cf050024bc81c20df06a033c125e40df06a033c13e0928802400a0030014808002200e003f10288126fc0fe04001fc0dc05702780f806fb101a8005e3813c093fc0de0678003841a00cf06482c014009104600438c12e03701ac05e02d00fd702280dc04a01f00c005e02a00d003801800be3835c19fc20de06a8340141e005f007683a81c80cc0564001e20ee0740340161bc09e00ff605f02e016e0b204b6d82d8130097044ff03f01f00f207803901479e0cd058028013a0910470042000e106f03601a00a0,0x14a61437140513941316129a11f61179112210be10821046100a0fa60f6a0ef90eb00e670e1e0dd50d8c0d430cfa0ccb0c810c1e0b930b220ab10a4d0a2b09d4098a09190882083907f007a60742071d06eb06a1061605cd0584051304f20481045c04390418039a034302ac0289024d023c01f301a90188013f010300ad004a0000)) else (if page < 13 then (0x5aa2c082700396a0afe09c00e5aa2c082600316a0afe09800c5aa04902401140860090040014006002580049022810c0120050018009da8e7e0f207801c80e1da8e820f203976839f83c80e5d0c1e4072e8471707503980d4066e800ea07301a80cd748b5209e00f5d02d3827803dda41fc0f803f01e3b583f80fddac1f807cddc6c506b015b771ac41a8054ddc0da06b01680adbb01ac056ddc6c506d016b761b174e19cc190048d3865fd380cc0640130091a68190048d3867306601334d19cf25188416c036c94623c900b601b64a31082e8075920c43888bf20ae0176222fde2005700bb1017e6fd1744150028bf45d3bf40ac05400b00517e0150028bf45d105600b2fc1746e916aee816a6d41606d315ff4c192f6907f03f00fc07ced60f803c71607203800c8060e046ed07001837603680b5a6819804cc900ba01d62005a00d2fc02b0059c58dda0e40326c434d83500a99c8c93c606771809da68098048,0xb0f0add0aab0a790a4709c70961091508e308b1088c0840080107cf079d075e0739071406e206b00671064c061a060205d005b8057905540522050a04d804c0049b04690451041f040703e203ca039803800341031c02ea02d202ba02a2028a0272025b021c01f701b801860161013c011700f200cd009b00690051003b00250000) else (if page < 14 then (0xbd05cdf82e6e41638404201fed617e07f01d80dc06102f00bfa083f01e00d50368136c007d03081700b60500278083c41dc0ec070833c1600708003841aa0cf048c7813c05e02d813c05e02000f8077fc1f40f106f033c17c07eb805b02780f005e02000f807401c00cb002000c205c02d814009e0209601ac09a02f0168074019c7067813fa083a81aa0cf05182440e406d02680b620050017808002200e00679035419e04e026812fd00f007603201780b404c00edc04e826812808c00e6ec02d015af814409f3c09600fba009e011007a3805b02580f004001d00678833c17c0b005782a814c02e8f017807c02000f805801dd00e2e0a3d606703201470007e83c81c80e106f03401400920304b00d604d01e00c005e02d0066ec02f813c03fbc0a204fd386730260122d383c81c00df06a033c12406002a008803d888b4e0e0057018005c022d880b405180d3901680ac05401100480140060024bc1d407a03701b00d604a0157302180ec06e034019c08c02600b00380100079783980ec06e034019c08c0269783680f405e02e016c09401ad606401d80d005e02c015c0a004902300580112f06b01d80bc05802b811802d6106601b00b805002681280192f06601b00b805002681280197106401a00b005002481180116106401a00b005002481180111906401a00b005002481180112f06401a00b005002481180114106401a00b005002481180112f045012805401a007003001711045012805401a00700300171f045012805401a00700300172f043011804c016007002000f11043011804c016007002000f1288160d806801600a10287c20c60237c03a305f00fba21bc82c8065bc0d341600aa01800aa2583780bd920bec140020be8128014,0x13f413df13ca13b51394132e12e2127e122811eb117a112410a810440fed0fca0f4a0ef30eaa0e480dff0dda0db90d980d660d0f0cac0c550c300c010b830b1f0aed0acc0a9a0a0d09b40982091308af081807b4075006b9065505f1058d052904c5046103fd0399033502d1026d020901a50159012700f600c5007a005500240000) else (0x17c07e02000fe07d03a01700779e0cb027812fe80f406be4072035f406a02df406a01df4076035e406a019bc03e010007d03c81d80b0035e406e019f203901bfe03700ff901c8066100e8066100f806708084033f80dc05ff80ec05ffc07e02ffc05e01fe2031017de82b413b4209d048d0827c13b7e0bb05bdf82ec15f7e0bb04ff08284133c20a104ef0828413fc20a1048ff82fc16ffe0bf057c041fe0f98083fc1fbfe0bf05dc041fe0e1ff05f827e020ff078d0010003e01e00e0060020c405e02dc405a011f407602de2031016f202900cf2037014f901c80a7101780a7880c405302079030c081f40f30207f03efd01e80ee040fa0618103e81c710178046100e8046100c8046100f8047880c4023f80f8078028c1030005f02f01700b0050404173720a1,0x93d08d908aa0889086808480828080807e80784076407430723070206e206c206a1068106610640062005ff05dd05bb0599057705550533051104ef04cd04ab048904670444042103ff03dc03ba039703400320030002e002bf029f027f025e023e021d01fb01d901b70196017401520132011200f200d200b10075002b00150000)))) else (if page < 17 then (if page < 16 then (0xf405a01df407601dfa03d00ec080f7b01720ad0550290059620ad054dc82a4133720b7054fc82e4153f20b905bfc82e4133620a9048d882b4123e80c79018c080c7c4162091f105882a7c41620ad8403e01dc202100ef2021f404302021b10578246fc16e0aff105882be0407ff80c7f01cfe03dbd05a8276f41760b5bd058de82d415b7a0bb056fe82f413b4209d04cd0827c13342099048d0827c123620a1bd050c081fc0e302071030df82dc13f7e0a1bf058df82f7f80fc077fc07e0378103f81e7f80fc03f0207f030c0414301058c0417b0105fc041e20e18083e41c30107c83c6020fd070c041fa0f1f405f82d41640a4,0x7a007800760073f072a06e106bf069d067b06590637061505f305d105be05ab0596057405520530051004ef04dc04c904b404920470044e043904260413040003de03bc03a7038503630341031f02fd02db02b902a4028f026d024b0229021401ff01ea01c901a8018601650143012d0117010100eb00c800a50082005f003c0000) else (0x3fc1f40f807903c41cc0de06b033e000ff07883a81d00e406d835019e0cc03844009e04d017808002200c8003e41e20ee072035019e0c905876b07f01d80dc061027813405e01de825f808083c81460720368137b584041e2067030813c09a02f00eff03f01f00f207803a81cc0e4e3833c193d40d6067019c0b4056026e781c40dc06c030817009e04d0178080019e40d406782f814009f04d024811c01e9801e00e003a0190098030011a00cf064831c1600a0048813e000e4070835c1a80cf0648283b5992025c0d705902980dc030017809804400ec900b901b00a3a085c01e40f004001c80dc06802800c3681ac0d4051ec406a013809baa056026d80049022810c04f009004401e0048f02780bc02f010007c03400ef1067828012208e04664809602f413a06c01800bc019aa0ba04f026c1159202740ba01900bc05a01ad5051827412202c00e4041c20d5051f4106a82f015a0aa05201b409b6003881840b805b028013c041e20ee074038416009188014009e02f0100044019e008003881b80d805c02801340940300064001fc0f206a01fc0e404f01800b403a0118e016c05a01d00a004781035014206002d01580a802200f5f02c01460a1047018005c01ee2c0e406a02840c806002a008803d0007e83c41dc0e406a034018e0af0384001fc0f2050018009e03001680740232e03f813c06002f01680380171c02a80b403a0118003f41e20d0067833415e070de05d828013e09a04b007bf810007f03d01b80bc03e01e00e0060020bf03f80fe07a03b01b80bd2e08802b812006e02800c005e029008803800f1c02e00b403a014008c400a0029010006402200e88014005a01d008803bb583f81f00818f02780fe04f00f806802200e88014006002d00e804401d2805401a006e03001480980495c08003700f807803701800bc0540290104b815c06e03580f805e02d00746016c0a304c008002c005bf01fc0ec06e030817803f0005e01f00f0070030010007c03400eb905a8266e416e0b5b905b826754146034,0x173e16ce164315ec157b150814a2142f13cc13a9135312c9124c11e911861122108810560fd60fa70f750f530ee00e7c0e330dcd0d910d380cef0cbf0c590bf50bac0b550acb0a4009f60983092008ad082f07b1074d071006ac065605cc057504dd0493043c03f203c0035c030502a1021701b3015c010500880066004400220000)) else (if page < 18 then (0xf206a033c17c09f04b024812208ed3409c0308164044019e3815c0930007203841bc0db06a034018e0a003069a030814409fc007103081780b005001f00f00700300107002000c205e02c014007c03c01c00c0041c702b801f3997401b60cf05f027c13808602b81340336007001840ae050026808003a019e82110067832417c0a3048014004001100700337819e0be04f8268123d041f40de05f028c0ee06702bd801c006102d81600a004f010007724037819e0b804e821806c01e00c004ad4037819e0b7050027c13401e00c6ec009f2035819e056026808bc81c80d6067815809a0228f01780b603b010007c01d0107203841a80cf066028f10040419e0a302780ba000f207203841b60d40678277a083f01e40e003e01833c0fa0710278134096020008d6828c13a0918003881b80d605002680f8076030017803ba083e0146078e2e16107f028c10005e02780bc05a00ec400f106782c01540a6027807c01f7401b60d0067832416009d048808803c010e2e16107f028c10005e02780c005e00ee820fe05181fb9f83f81e40f003f01c3fc1e20cf05782a814dd041e00a30384e015809a022bf03f810007f03701780b603be8471707503980e206f027f2033c138056026808a000e406b835019e0a304e01c40b604d00e00434019e0b004f8244110010bf00d0048823011002c0110078021780b0051824011802c00872035819e09c02b013404401dba00f206a033c17c0a004d024811c02200f6b02d8130097049021b901c009c02b013404402000e8033581a6c1ae04ebf03f810007f03d017809e02fff07d03801bc0cf05181c00c001eff07903bc1c80cf05d01c00757e07f02000fe079033817807d0007883b01a00cf05781c25c06e01f00c005e026005e480a002e816c08001c00c004001d8003841b80d7068033c192060fe07903c01c80e106f034019e0cc05182833c15e0a305080ba000f107703a01a00affd07882b4147f80dd06d035019809ce8210007f83f41e40de06e834019e0be05801c80e1780b005682a814808c,0x1778170816bc1699161b15e9155f14d514b2142513b4131a12d1126b11fa117a110710ef10a610500ff90fa20f560ef20ea60e430e140d8a0d580cd80c650bd80b580b260ada0a910a5f0a3009cc0973092a0892083c07c9077307100683063a05ca0598053404c4046103fd03a6034f02dc027801ee01b20168013900f000490000) else (if page < 19 then (0x1bb8d8a0d5fe078038014606e030015809e03e01e00ec0700300106c4051827803da70ce61c7067815fb59d08e2e17e07f028c0fe06102b813c07c037ce057828e000e106d83601a00a00307803381920a30387f03c0146081030e4805f028c03e01b005ee036817e0af051828013c09d0460073a003381900a302a013c009e00ce064028c0e006602a01200099201ec0a304b00db3814601200500135c18e0be050027c11d9cc19c0a3c906382c01520a3014700338146060d360e006a028c0c17e01d00b00518220051b40bd056828c1377e019a0bc057828c059b40ce051804efc03341780b005180b3681740a304e026f8183c81c80a3e00518278042011ddc69c33985801b40d406601c40c204f0105e02ec1600af051824005dbb8d360da06a004f5419c0c7051f1c1b40d4066028eb0138090046822ac0028c12409000871817c0b005782a814602eda04f02701360920455f81fc07f03d01c40bc04f01f6ee358815a3c09e02f00ec03e01d0076c406a01963c06102f00f807601f007002ec0080030815c0a004f00ce602f417608d0456c40b003500e206102f0130033b10ce60d4a704780dc05e02d814009e04601f008003e00ecf06682c013a0910476803241600a9050024411dec0b7059029812c03688013c09202900f8046f815c03f7004001c40a004901800bc0131e02f00dc04001f003d7023801ec008003081780aa0209b02d80fe07901f00dc04c016d0058028012208c0445800c205e02a8140041980ac0480234115b80bc0500274134094dd811e02f00ec04001f00d803800fbb023c04f01f008003e0160074600b00490148080032016,0x12dd12b8120711d5119610fc10da10831047100b0fbf0f420ee90e790e3a0dfe0db50d900d470d180cd90c8d0c510c050bd60b8a0b4e0b1c0ae00a5309fd09be098f0952091608d70880083707d307ae0757073206ce0677063b05d505b0051804cf0479043003e603c50361031702f602ac024801ff01b50179013000bd00570000) else (0x37703801b40d603f81840b005602800ec04001f00771c1e20d4057828c093e20af0518042bc14604dfe07c01fc0f207603401840bc05802780f80700208003c41d20de06803301460a003000a2000de06a828c140060c9011e05d02d814605e02780f804001f00257828c0e3b1414607103081780ac04f02680c004000edb05d82c4147760b1051826bf810007f03701780b603b010007c01dbb41fc0a303f6f82c015e0a3dd80d4067813a020b0057828f7605f81fc08003f81b80bc04f01f00ec06fd04c900cd05f82bc14605e028013c0920370180048022004df05f02bc147e00e105882bc146060af051807b7683c0146070e847172fc02b01500a303881b40d3840be057a304e02400c2021,0x87207cb078107520730068c060e05c40537051504880459042a03ad037b034c031a02ea025d019c016d0124010200d0005d003c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1242 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5062 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104400000000000000000000080000002014100000800000180004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5063 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5063 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5063 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5063 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5063 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5063 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5063 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5063 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5063 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5063 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5063 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5063 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5063 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5063 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5063 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5063 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<5063 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<5063 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<5063 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 26, refAt (1216+i.val)<5063 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1242) : refAt i<5063 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<5063, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1242) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5063, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1242
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15780ab81116134a044580438111602da04458485811160c1204458309811160c02044584a981116123604458396811160c5a0445801d811160612026680cbc052c032f092500cbc181c032f063d00cbc18d4032f097500cbc13fc032f07cb00cbc1404032f032500cbc1b34032f07cd00cbc1904032f05a100cbc24bc032f015900cbc26bc032f099300cbc268c032f02db00cbc09bc032f05c500cbc2254032f079f00cbc265c032f08bb00cbc26b4032f098900cbc222c032f055300cbc1544032f054f00cbc065c088b05230222c254c088b05e70222c1cb4088b04690222c2564088b06190222c0e5c088b01610222c1804088b05fd0222c263c0ac9019784ba8065e05b6019783e58065e1326019781928065e0a020197827f8065e04de019782e28065e1112019784cb8065e135a019784458065e0a9e019783098065e0ba6019784ac8065e0a2e02c480a5c1f2c0297099300a5c25d4029709a300a5c0c940297050100a5c13fc029702db00a5c09bc029705c500a5c22540297088900a5c265c0297088b00a5c153c0297055500a5c252c0297065300a5c052c032f061700cbc178c032f02c500cbc148c032f051702e94052e0aaa014b82a78052e1296014b82418052e03da014b83368052e0ca6014b826c8052e0ce2014b82808052e09fe014b84ba8052e1176014b84cc8052e02b2014b84d78052e0f96014b84c98052e1346014b81928052e05b6014b81378052e0b8a014b844a8052e061a014b83668052e0e9a014b83e68052e0f3e014b81988052e135a014b84c48052e0636014b84458052e0296019782228065e087e019783088065e0866019783058065e0cb6019783038065e08fe019783248065e0a460197816a8065e0a4e019782018065e0e5a0197841d8065e0796019784b58065e04a6019782968065e062e0197832e8065e102e01978101825da0297054f00a5c15540297094b00a5c120c029701ed00a5c194c029704d900a5c19c40297098900a5c05640297050100a5c13fc0297097500a5c22ec0297099900a5c0584029709af00a5c1c2c029702db00a5c1f2c0297099300a5c0c940297026f00a5c17140297088900a5c0d14029706cd00a5c1f340297033100a5c26b4029709a300a5c065c029704bd00a5c196c0297047f00a5c052c095308290254c174c095306490254c21e4095306070254c186c095306410254c1dac095301b90254c04f41355019782808065e09fe019784ba8065e1176019783298065e1332019783ca8065e0686019782aa8065e0a9e019784a58065e0906019780f68065e0cda019784c48065e02b2019780b08065e135e019783858065e0f96019781928065e05b6019781378065e043e019782e28065e061a019784c98065e0d9a019784d18065e0636019784458065e0aa6019782a88065e09f2019784998065e0cba019782d88065e08fe019782968065e11b2019784cd8065e0296019780b68065e032e04a982ce812a6105204a98443812a60b9604a98335812a6121204a9819f812a6029a04a98305812a612d603d280f6c132403db04c502d84052e0a9e014b83298052e1312014b80ac8052e0a02014b827f8052e12ea014b845d8052e1332014b80b08052e0f2a014b82358052e03b6014b838b8052e03da014b83058052e0c9e014b823e8052e135e014b809b8052e0686014b83858052e0f96014b84c98052e1346014b81928052e05b6014b81378052e0b8a014b844a8052e061a014b83668052e0f9a014b83cf8052e0662014b84d68052e0636014b84458052e0aaa014b84a58052e0906014b82b18052e029604a98320812a60c8a04a98303812a60c6a04a98324812a60d7a04a98314812a60a4604a98293812a612a604a98312812a60e5a04a9841d812a60cfa04a984b5812a604a604a98296812a6062e04a9832e812a6102e04a9809d812a602da016480a5c15540297065300a5c13640297067100a5c19b40297099900a5c1e540297034300a5c05840297070b00a5c153c0297094b00a5c120c029701f300a5c05b40297020300a5c172c0297097700a5c052c0b6101f3818d807ce00fe01f3846c807ce00a605b080f6c056403db098900f6c26bc03db070b00f6c1f2c03db099300f6c25d403db09a300f6c0c9403db050100f6c13fc03db02db00f6c09bc03db05c500f6c225403db034700f6c1b3403db074d00f6c1f3403db033100f6c26b403db04a900f6c128c03db04e700f6c1af403db01ed00f9c181c03e701f304d2413660aa604d982a8813660a9e04d98364813660c1604d982708136609c606688235c155408d705530235c154408d7054f0235c11ac09b3065f026cc11dc09b3060b026cc19c40ac9015984c480566135e01598385805660f96015984c98056612ea015984d180566064a015982808056609fe0159816d8056604de015982e280566112a01598186805660d9a015983a6805660662015984cb805661176015984d6805661116015982a7805660aaa015984a5805660906015982a9805660aa2015983018056606ae015981aa805660b2a01598437805660b2601598300805661362015984ca805661062015982e980566133201598291805660bce015984ac8056602b204d983ca81366122204d9832d813660c1204d9823f813660cba04d9835e81366098a04d9826c813ce0ade04f3826b813ce0c0e04f38365813ce0c2204f38101813ce0b8604f38405813ce09e609b380ed826ce0cd209b3832f819c2122307950488c1344122304d30488c24441367043f04d9c115c136701f703bf426c60a1209b184bf826c60c9a09b18240811fa0b27097502c9c16540b27035502c9c26240b2709af02c9c1c2c0b2707cb02c9c0c940b27050102c9c13fc0b2702db02c9c09bc0b2705c502c9c0c340b2706cd02c9c1d340b27099702c9c264c0b2708bb02c9c222c0b27054f02c9c15540b27094b02c9c120c0b2708fb02c9c12b40b2704ab02c9c195c0b27099902c9c26c40b27052b02c9c164c1367044104d9c26cc134d) (ReplayFast.packedGroup 3 0x9930079c265c01e703310079c1e7c01e707cd0079c1d3401e7026f0079c0c3401e709af0079c1c2c01e701590079c04dc01e705310079c14cc01e705350079c200401e7045d0079c10d401e704410079c213401e709a70079c241c01e700dd0079c1dcc01e701610079c1e5401e703cf0079c24c401e700630079c03dc01e7016d0079c03cc029705bf00a5c0d3c02970301022c404de02b2013784c4804de135e01378385804de12ea013783e5804de064a01378280804de09fe0137816d804de04de0137810f804de061a01378366804de0e9a013783e6804de0f3e01378198804de0dfa013784d6804de09fa013780a5804de0b4201378492804de0c0e0137831e804de0c6a013780cb804de026e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf7837c803de124a00f78303803de0c7a00f7831a803de0c5200f78312803de0c4600f784d6803de0c0200f781b3803de073600f7827d803de09f200f7827b803de007600f782b6803de000a00f7800a819d201e709890079c0c6c01e703250079c25d401e7088b0079c140401e704f90079c13fc01e707cb0079c1b3401e702db0079c22ec01e7) (ReplayFast.packedGroup 1 0xf78396803de131200f784ba803de134600f78079803de08a600f784c3803de132a00f78016803de061e00f78228803de0ca600f78304803de11ee))))
def a0 : List (Nat × Nat) := [(121,0x3c415e0a3), (123,0x2200af051818405a011), (246,0x1bb8d8a073), (249,0xddc6c508f017807c03b01b808003e00e), (565,0x37683f014607c), (620,0x1d00dda0a3), (1240,0x6ee06a8320098048)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x739031f4038e085a00e382aa8038e0d6e00e383298038e09b200e383388038e0c1e00e3831e8038e0c0e00e384af8038e0a9e00e382148038e0c1600e383368038e0e3600e383d08038e0f1a00e382a98038e0aa200e381a28038e030200e380be8038e02ee00e3835e8038e085600e383358038e05c200e380c38038e05b200e380f48038e03ae0660804ec1c6c013b0767004ec0c54013b00e1004ec0b04013b04fb004ec153c013b0555004ec173c013b033b004ec0cfc013b0331004ec154c013b0551004ec158c013b01b7004ec027401c7067d0071c0f5401c703d30071c189401c7066d0071c18a401c706350071c18f401c706070071c249401c706530071c182c01c700e30072c1c8401cb07310072c074c01cb01f50072c071c01cb01eb0072c079c01cb01770072c13c40cd500e382b18038e01c200e3833e8038e0c4a00e383148038e0c6a00e3831e8038e0c0e00e384af8038e0c8e00e382a78038e0aaa00e384a58038e090600e381e68038e0cb600e381608038e09f600e382e78038e067600e383d18038e0f4200e3837e8038e09fa00e382a88038e09fe00e3827b8038e078200e381338038e04ca00e381848038e0a3600e381a28038e0ba600e381538038e0bb600e381688038e0a4600e382928038e113e00e381878038e045600e381a58038e051a06f08070c153c01c302b50070c0abc01c305d30070c0a7410b5009d80db802760e36009d83b380276062a009d82818027609fa009d82a7802760aaa009d82ae802760f02009d819f802760f42009d83cf802760662009d83c6802760082009d80718027600ae009d802d8027601ca009d8390802760e62009d80828027603a6009d807080276013a01c68072c126401cb048b0072c0c2401cb04850072c010401cb033f0072c1e8c01cb07a10072c1bf401cb054f0072c155401cb094b0072c120c01cb04fd0072c13ec01cb04f90072c13fc01cb04f70072c099c01cb062d0072c0fcc01cb06350072c196c01cb063d0072c11fc01cb06070072c193c01cb095f0072c11f401cb06430072c18e401cb06330072c189401cb06230072c19d401cb00e50077c1af401df06490077c003401df05250077c243406e900e5818c803960e3600e5818f803960a9e00e5845880396003600e5826d8039600e200e580e781dba01c703190071c06dc01c7071b0071c140c01c705010071c03ec01c7007b0071c039401c701cd0071c07bc01c707310071c01d401c700e30077c071c01df01eb0077c079c01df07570077c0c5c01df03450077c0d3c01df00ef00a1c0d1c0287057d00a1c09e4088d009b83d18026e0f42009b81988026e0f1a009b837e8026e01e6009b82a78026e0aaa009b84a58026e0906009b82818026e09fa009b827d8026e09fe009b820c8026e0c6e009b820b8026e082a009b831e8026e0cb6009b83038026e08fe009b84af8026e0bd6009b82d58026e0d8a009b81628026e0bc6009b82118026e0676009b82e78026e0842009b82ae8026e0e36009b83c08026e0822009b83bc8026e0ef6009b80db8026e026e009b81d28026e0286009b82e98026e0ca2009b815a8026e078a009b83b28026e0082009b804d8052e07da014b81338052e04ca014b81848052e068a014b802b8052e039a01c6804dc1de401370011004dc026c00ad014380798050e074a014382108050e0822014383bc8050e082e014382a78050e0aaa014384a58050e09060143820a8050e0cb60143823f8050e0c9e0143823e8050e0c860143831d8050e06760143831b8050e0c7a014383038050e12be014382f58050e124a014383d18050e0f42014381988050e0f1a0143828b8050e10c60143828c8050e10b60143832e8050e12ae014384698050e078a014383b28050e00820143804d8050e00ae0143802d8050e0016014380238050e06f20143845680f7a01370779004dc03ec013700e5004dc073401370731004dc03840137009b00e3404de0f46013783c6804de0aaa0137827d804de0a9e013781528173201ef0919007bc05740b6100f38280803ce0aaa00f3827d803ce0a9e00f38192803ce12ea00f38445803ce134600f38079803de08a600f784c3803de0ca600f784ca803de124a00f78371803de0c0e00f7831e803de11aa00f7807b804de08c2013784c5804de0bd6013782d5804de0bc601378362804de1272013782fc804de0e7e0584807bc04dc01ef09a3007bc03cc01ef0453007bc261c01ef0653007bc249401ef0607007bc18f401ef0635007bc18a401ef0625007bc188c01ef0975007bc265401ef06e3007bc262401ef06c1007bc0d9c01ef0325007bc154c01ef0551007bc16cc01ef0501007bc155401ef04fb007bc13fc01ef06f9007bc03dc0287093b00a1c1f3c0287021f00a1c24e40287026f00a1c0cc40287073f00a1c1f340287074d00a1c0d24028708bd00a1c25bc0287043b00a1c111c028709a500a1c080c1321013784ba804de134601378079804de08a6013784c3804de132a01378371804de064a01378280804de0f3e013783de824e201ef09a3007bc03cc01ef0453007bc114401ef0987007bc194c01ef0609007bc25d401ef0995007bc23dc01ef0989007bc1be401ef0343007bc0c9401ef0925007bc181c01ef063d007bc235401ef0635007bc26b401ef0601007bc184c01ef06c1007bc254c01ef00f7009bc059c026f013700a1c0cc4028707c900a1c1e5c0287076900a1c26340287016500a1c11cc0287043b00a1c050c029702dd00a5c0c0c029702e90237404de134601378079804de08a6013784c3804de0ca601378492804de0c0e0137831e804de0c6a013784d6804de08a201378304804de0c26013784a9804de01ee01378043804de1312013784ba804de132a01378016804de061e0137837c804de0c5201378312804de0c4601378360804de06ce013781cd804de06360137827d804de09f20137827b804de01020137818b804de026e014b82238052e125a014b8482819d2026f0325009bc26741289) (ReplayFast.packedGroup 3 0xef81a5803be0a4600ef8292803be113e00ef8378803be051a08508071c193c01c7047d0071c183c01c7063d0071c181c01c7095f0071c153c01c704290071c1adc01c706530071c182c01c704d90071c155401c7042d0071c19b401c7035f0071c109401c703930071c1c6c01c707670071c1e8401c7079f0071c0cc401c705530071c154401c707210071c1cc401c701010071c040c01c701d30071c07d401c700e30077c072401df00ef0082c19ac020b00e50082c07a4020b03470082c0624020b055f01ff403be0e4200ef8190803be0ece00ef818f803be0a9e00ef8049803be09da00ef80de803be014200ef8449803be116200ef8008803be000e05fe8072c075c01cb01dd0072c22fc01cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d83c0802760582009d819d80276067e009d83d1802760f42009d837e802761296009d8241802760aa2009d827f8027609ee009d804e8038e084a00e383078038e0cb600e3831e8038e08fe00e383038038e0c8e00e384af8038e01c600ef81f7803be04ce00ef8132803be061200ef828d803be068a00ef8168803be0ba600ef8153803be0bb6) (ReplayFast.packedGroup 1 0x276062a009d8070802760a06009d827e802760a9e009d827d802760aaa009d82e7802760aba))))
def a1 : List (Nat × Nat) := [(77,0x5f828c0c002e), (78,0xfc07083741b20d405f828c0fa07901e00bc040019), (112,0x1c20dd06c835014609d), (114,0x3a09928c420bf05181f40f606b), (121,0x15e0a3), (123,0x6ee362817c09e01f), (155,0x7083741b20d406782fc146099)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa782868029e0a4205d2804fc0274013f0605004fc0d5c013f07a3004fc1e34013f02c5004fc25cc013f053f042d402760f46009d83c6802760aaa009d827d802760a9e009d82f5802760b5602c48003c0cfc000f009b0003c1e8c000f078d0003c153c000f05550003c252c000f04830003c140c000f04fd0003c13ec000f05630003c0cec000f05cf0003c0afc000f02c10003c1b14000f055d0003c1e04000f00e10003c001c013b009d004fc0eb4013f03b3004fc0e7c013f0679004fc0e9c013f065b004fc1894013f047f004fc18a4013f064f004fc18d4013f047d004fc18f4013f0607004fc2494013f0653004fc1364013f060b004fc0ee4013f03bb004fc1fec013f0643004fc18e4013f0563004fc19e4013f0625004fc18a4013f0635004fc1554013f03b7004fc19b4013f07a1004fc1e7c013f0331004fc1bf4013f04fd004fc154c013f0551004fc13fc013f01b7004fc027c014f071b0053c1de4014f00a70071c071c01c7076f0071c0d1401c704e90071c19ac01c700e50071c07ac01c701f50071c1cc401c707210071c09940c6500a780e98029e03f600a783988029e03ce00a783978029e068e00a782af818aa013f03bb004fc06dc013f07d1004fc1f64013f03a1004fc1d2c013f07a5004fc1cd4013f03ab004fc0ea4013f03bd004fc06ec013f077f004fc07ec0edd009d814f80276054a009d809b81b1a000f00e10003c140c000f04fd0003c153c000f04fb0003c1554000f05cf0003c1574000f07810003c0cec000f033f0003c001c013b07d1004ec1d8c013b0765004ec0efc013b03c7004ec0f64013b03d7004ec1d2c013b07a5004ec1cd4013b01b7004ec0f2c013b03c9004ec0f6c013b01bb004ec1dfc013b01fb03b74001e062a000780708001e0a060007827e8001e0a9e0007827d8001e0aaa000782e78001e0aba000783c08001e05820007819d8001e067e000783d08001e0662000783c68001e0aa6000782a88001e0b660007804e8001e073a0007823c8001e08ea000781b48001e07ae000782178001e0cde000783fd8001e0082000783b88001e014e000783908001e013e000781a28001e000e00e3802b8038e01f600e3803d8038e0e6200e380388038e00ea00e383898038e0e3200e383838038e092600e383318038e05c200e3816c8258a000f08c90003c1364000f06530003c2494000f06070003c18f4000f06350003c18a4000f06250003c188c000f04550003c1824000f03d70003c0da4000f039d0003c0c7c000f04fb0003c13e4000f04f70003c0c24000f00110003c002c000f00070071c180401c703850071c19d401c708590071c22dc01c7001b0071c159c01c700710071c181401c7008b00774027e0e42009f84648027e09b2009f83298027e124a009f83038027e0c7a009f831a8027e0c52009f83128027e0c46009f822a8027e0c12009f81eb8027e0082009f81b48027e073a009f819d8027e0f42009f827d8027e09f2009f827b8027e0a9e009f80718027e0ba6009f83098027e0a32009f82878027e013e0101800580406000e010181c2804060cea0101800d8040600e2010180458040601de010181ab8181201df06530077c249401df06070077c18f401df06350077c18a401df031f0077c153c01df09950077c22c401df08ad0077c00cc01df06d10077c246401df006104294027e0ee2009f80208027e062a009f83d08027e0f3e009f827e8027e0a02009f802b8027e013e00ef803d803be011a00ef8038803be0c1a00ef81858220201c707710071c1e8401c7079f0071c141401c7094f0071c192c01c7008d0071c0044013d00a7819d8029e0f4600a783d08029e0f1a00a7837e8029e09fa00a782a88029e09fe00a7827b8029e0a9e00a781fc8029e04ce00a781328029e061200a7828d8029e068a00a781688029e0ba600a781538029e0bb600a781a58029e0a4600a782928029e0a7200a781878029e05c600a781158029e06ae00a783018029e051a0604804ec0c54013b04fb004ec153c013b0555004ec173c013b07a3004ec1e84013b06fd004ec13f4013b0551004ec13fc013b04f7004ec0274014f046b0053c038c014f09950053c029c01df03fb0077c099c01df02650077c0c2401df051b0077c0d1401df02d10077c174c01df05db0077c0d2c01df05230077c149401df06f10077c0a3410a100a7804e8029e08d600a780718029e132a00a783298029e124a00a783038029e08ae00a783048029e01c200a781ec8029e0a0600a7827e8029e0a9e00a7827d8029e0aaa00a782e78029e0aba00a783c08029e086200a783ba8029e08ee00a7832f8029e0ce200a782a98029e0aa200a782d98029e0cde00a783b38029e058200a783d08029e0f3e00a781988029e0f1a00a7818f8029e0a0200a783908029e014e00ef81a2803be030200ef80be803be02ee00ef8300803be08e200ef8334803be066a00ef8458803be05c200ef80cc803be110a00ef816c803be0a9200ef82a3803be0c3a00ef83cc803be02be00ef8412803be03c600ef813c8184201c704770071c155401c7065f0071c19c401c7036b0071c115c01c706050071c112c01c703570071c143c12d100a782358029e0ca600a784928029e0c0e00a7831e8029e0c6a00a7822b8029e0c1200a7819d8029e0f4600a783d08029e0f3e00a783c68029e09fa00a782808029e0aa600a7827c8029e0a9e00a784ca8029e014e00e381918038e04d600e384408038e129e00e381a38038e05ae00e381858038e0bae00e382e98038e069600e381878038e0a2e00e3828c8038e05c200e38146808a2014f03d90053c0104014f07a30053c1e84014f078d0053c13e4014f040f0053c0234014f009f0053c0044014f000b0053c1804014f064b0053c0e1c014f03350053c0094014f05d902cd4027e0642009f818a8027e00ae009f80538027a013b00e1004ec140c013b04fd004ec153c013b04fb004ec1554013b05cf004ec1574013b0781004ec027401c707fb0071c1dec078d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd70072c04a4124500e383d18038e0f4200e38187808a2014f04fb0053c13dc014f0313011b4027e0aa6009f82a88027e0aca009f845c8027e0aaa009f83368027e10ba009f80d08027e02ea009f80c1819aa013b0721004ec13ec013b093b004ec03cc013b0553004ec1544013b04f9004ec13dc013b01a5004ec06bc013b0821004ec032c013b00cd004ec19d4013b0093004ec02cc0cd5000783d18001e0f1a000782aa8001e09f60007800380276013a009f804f8029e058e00a782d58029e0a6e00a783028029e0d8e00a7828780d5a013b07a3004ec1e34013b054f004ec17ac013b0605004ec0d5c013b05b7004ec14340d8d000782a78001e000e009d804e8029e0c0a00a781ab8029e013e) (ReplayFast.packedGroup 2 0x20b019d0082c1cbc020b00370082c18f4020b06350082c18a4020b06250082c188c020b031f0082c140c020b05530082c1544020b04fb0082c13e4020b04ff0082c13dc020b082d0082c1664020b08610082c19d4020b00990335404060f460101818d804060e96010184a68097a01cb))))
def a2 : List (Nat × Nat) := [(3,0xe106a02fc146060), (78,0xe847172c005c4146090037014007c02f014804801c004), (79,0x1c5c2e00f005182000e406e0280134060029), (83,0xd605b028c13c097), (113,0xd005f824411c088), (114,0x4bc0dc05e02d814009e04601f008003e00e), (119,0x37604781a80d006782c014609c048822009a02f010007402000b), (128,0x6f036817e0a304f827012c08e), (130,0x1dace84717324071825c0d705181fc09e02f016807c024004)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d10053c0584014f030b0053c0184014f00d70053c1a54014f00cb0053c02bc014f00970053c110c014f074f021b401a60a9e006982aa801a6129600698003801a60c2e006984ad801a6132a00698089801a607ce00698360801a601360069801b801a602ba00698231801a60cda0069822f801a60c32006980a5801a60aa6006982a8801a60aca006984ac801a60c8e00698303801a60f3e00698198801a601e600698281801a60a0200698055801a6003a00698066801a60bee00698102801a6062e00698035801a600d200a7830a8029e088600a782968029e0e7200a783a78029e04f200a780538065e117e019781a78065e026e082280c1c153c0307055500c1c252c0307000700c1c185c0307095b00c1c2654030703e700c1c1b040307009b00c1c00dc0307015d00c1c118c0307066d00c1c117c0307061900c1c052c0307095900c1c191c0307060700c1c18f40307063500c1c154c0307055100c1c1594030707a300c1c1e840307033100c1c0264030705f100c1c035c030700d900c1c036c0307020500c1c0564030707d100c1c1f4c0307076300c1c1f640307018300cbc0ec4032f03d100cbc174c032f061300cbc0844032f08cd00cbc038c032f090d00cbc1834032f028d00cbc0c2c032f018900cbc02ec032f00a900cbc110c032f073900cbc1d3c032f08bf00cbc1904032f01c300fe406260f42018983c680626068e018980c88062605c608b880c3c1e7c030f050300c3c1404030f032d00c3c1ce4030f027900c3c22fc030f034f044e4056607ce015982a7805660aaa015984a5805660c2e0159804d8056610a60159848a80566120a0159821b805660e9e0442805ec153c017b0555005ec252c017b0007005ec185c017b095b005ec2654017b03e7005ec1b04017b009b005ec00dc017b037f005ec2564017b0647005ec181c017b063d005ec18d4017b0629005ec1894017b0623005ec0d94017b0397005ec13ec017b04f9005ec13dc017b0159005ec035c017b00d9005ec05b4017b00bd00c3c19d4030f018300c3c214c030f091500c3c2414030f043700c3c1d3c0885018383d08060e0f3e018380038060e12b2018383238060e0c0e0183831e8060e0c6a018384a78060e0a9e018382aa8060e12960183830b8060e12b6018384ca8060e07ce018383608060e01360183801b8060e02ba018383d18060e0662018383ea8060e0ec6018383ec8060e0762018381e88060e02860183810b8060e062e018381288060e121a0183803e8060e045e018381848060e041e018382488060e084e018383168060e011a00a4805ec026c017b07a1005ec1e7c017b0007005ec2564017b0647005ec181c017b063d005ec18d4017b037f005ec05b4017b094f005ec02b4017b0323005ec0cd4017b03e7005ec0564017b00db005ec035c017b054f005ec1554017b094b005ec185c017b095b005ec2654017b06c1005ec00dc017b015d005ec118c017b066d005ec117c017b0619005ec052c017b07a3005ec0cc4017b00f3005ec13e4017b0119005ec05dc017b0081005ec165c017b07d3005ec1d8c017b07d9005ec0c2c017b03b1005ec0f44017b0251005ec2434017b022b005ec08bc017b020f005ec0a24017b0427005ec18b4017b0285005ec0234017b0347005e405de062e017780308050a02db000700b6c0f9c02db015900b6c035c02db054f00b6c155402db094b00b6c185c02db095b00b6c265402db06c100b6c026c02db003700b6c118c02db066d00b6c117c02db061900b6c052c02db095900b6c191c02db060700b6c18f402db063500b6c18a402db062500b6c188c02db036500b6c0e5c02db079f00b6c0cc402db050300b6c140402db055300b6c13ec02db04f900b6c13dc02db05d300b6c184c02db011100b6c058402db08cd00b6c183402db00ad00b6c062c02db06b300b6c0d3c02db017700b6c214c02db016d00c1c0c5c0307067500c1c01a4030702790221405de02b20177806d805de02ba01778003805de0136017783d1805de0f42017783e9805de0ec601778361805de076201778185805de0422090c80b6c214c02db007f00b6c137c02db0051036b405860a9e016182aa80586129601618003805860c2e016184ad80586132a016181f3805860d820161804d80586006e016184ac805860c8e01618303805860c7a0161831a805860c5201618312805860c46016181b280586072e0161819880586063e0161827d8058609f20161827b8058607a20161845b805860fb2016184298058600fe016180308058600a2067480aec001c02bb095900aec191c02bb060700aec18f402bb063500aec154c02bb055100aec153c02bb045f00aec186402bb056500aec026c02bb07a100aec1e7c02bb06fd00aec13f402bb04ff00aec1d5c02bb072f00aec1c8402bb08b900aec253c02bb03f500aec174c02bb02cd0132405660a9e015982aa80566129601598003805660c2e015984ad80566132a0159804d80566006e01598231805660cda0159822f805660c32015980a58056612b201598323805660c0e0159831e805660c6a015982a9805660aa2015982b2805660dc6015983d0805660f3e0159837e8056609fa0159827f805660b32015984a7805660ba6015980ab805660eae01598390805661172015981fa80566059a026480abc026c02af054f00abc155402af094b00abc001c02af061700abc256c02af099500abc118c02af066d00abc117c02af061900abc052c02af095900abc191c02af060700abc18f402af063500abc18a402af062500abc188c02af036500abc0e5c02af033100abc03cc02af04fb00abc13e402af04f700abc033402af00cb00abc02c402af00b300abc110c02af067500abc1d3c02af009503204052e0aa6014b82a88052e0332014b80cd819aa028707a300a1c1e7c028703d100a1c085c04a5013781a6804de03860964808ac0814022b019d008ac0d44022b0553008ac02b4022b01e1008ac0454026f06b3009bc24d4026f0347009bc0b8c1171) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa780798029e0aa600a782a88029e09f600a7827c8029e09ee00a781f38029e006e00a783608029e017a00a783358029e030600a7833a8029e00d200a783008029e0c2600a784a78029e02ee00a780558029e019a00a7806b8029e01b200a780408029e0faa00a783b18029e0fb200a781d88029e07a200a7810b8029e121a00a781848029e041e00a783168029e012600a780bc8028200d3054f0034c155400d3094b0034c001c00d306170034c256c00d309950034c026c00d303e70034c00dc00d3015d0034c118c00d3066d0034c117c00d306190034c052c00d307a10034c1e7c00d303310034c03cc00d304fd0034c140400d304f90034c044c00d300690053c1024014f08cd0053c2204014f) (ReplayFast.packedGroup 2 0x29e000e00a781bf8029e02ba00a7804d8029e0a9e00a782aa8029e129600a7830b8029e12b600a784ca8029e08c600a783368029e08be00a7830c8029e029600a784ac8029e0c8e00a783038029e0c7a00a7831a8029e0c5200a783128029e0c4600a781b28029e072e00a783d18029e0f4200a783cf8029e0662))))
def a3 : List (Nat × Nat) := [(52,0xd405f828c13c091033818009a00b), (83,0x6e03501a00bf05182780c0010), (138,0x1d0425e10007703401600a303f81ac0bc05b02780f805e02d), (155,0xc900a304b01fc0ee067), (161,0xe006e033417e0a304d02440c001c), (165,0xe8471705181bc09e02f), (171,0x97035017e0a3035818006000e), (172,0x23c0e005f828c13c06002f008001c007), (174,0xd405f828c0c0031), (176,0x8f035017e0a304f02700c004d), (182,0xd4068033017e0a304f02440d6060), (195,0xe8217e05f82ec14609a040017809e02f), (196,0x3a083b81a00bf05181b409a02d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b81b2801ae09f2006b827b801ae00ce006b833a801ae0a9e006b82aa801ae1296006b830b801ae12b6006b84ca801ae000a006b81bf801ae0bd2006b83d0801ae0f46006b8024801ae0a4a006b8115801ae043a006b81f3801ae0d82006b819f801ae0562006b815b801ae0c2a006b8233801ae00d600a7808b8029e0d5a00a780ef8029e03b200a782218029e0e7204688033c153c00cf05550033c252c00cf00070033c185c00cf095b0033c265400cf00050033c0dfc00cf05e90033c1e8400cf07a30033c012400cf05250033c08ac00cf021d0033c0f9c00cf06c10033c0a3400cf090d0033c0c2400cf09590033c141400cf064b0033c036400cf00d70033c026c00cf03970033c0d9400cf06470033c181c00cf063d0033c18d400cf06290033c189400cf06230033c05dc00cf015d0033c154c00cf05510033c117c00cf06190033c159400cf078d0033c056400cf07d50033c1d8c00cf03b10033c083c00cf062d0033c024400cf00a10033c0d1400cf017f0033c0b8411710005804d80016000e000581cb8001606ca000582a7800160aaa000584a5800160c2e000584ad80016132a000584ac800160c8e00058303800160c7a0005831a800160c5200058312800160c46000580bb8001602ba00058231800160cda0005822f800160c32000580a5800160aa6000582a8800160aca000583d0800160f3e0005827d8001609f20005827b80016061e000582fe8001600ce0005828280016129e000583258001602860005806880016040a0005808f80016002a0005833a80016000a00a7801d8029e0fa200a784a48029e0e6a00a78053822fa0287009b00a1c001c0287039700a1c0d940287054f00a1c15540287094b00a1c185c0287095b00a1c26540287095900a1c191c0287060700a1c18f40287063500a1c18a40287062500a1c188c0287017700a1c05740287046300a1c19b40287045f00a1c18640287014b00a1c0cc4028700f300a1c154c0287055100a1c13ec028704f900a1c13dc028700cd00a1c032c0287015700a1c02ac0287066b00a1c02640ce9006780038019e12b2006782a78019e0aaa006784a58019e0c2e006784ad8019e132a006782fe8019e0136006781cb8019e06ca006783238019e0c0e0067831e8019e0c6a006783148019e0c4a006783118019e02ee006780ae8019e08c6006783368019e08be0067830c8019e0296006782a98019e0aa2006782b28019e0f42006781988019e0dfa006780798019e09fa0067827f8019e0ba6006783098019e00ce0143808f8050e0196014380ab8050e0cd6014380498050e07ea014380378050e0a360264808fc0344023f0205008fc15b4023f07d1008fc2524023f0735008fc22fc014f03510053c0cc4014f074b0053c1e94014f06110053c1904014f05a30053c2644014f015b036b401be0f42006f837e801be09fa006f827f801be04ce03f48033c1e8400cf079f0033c13f400cf05010033c0c2c00cf00230033c220408110049804d80126000e004981cb8012606ca004982a7801260aaa004984a5801260c2e004984ad80126132a004984ac801260c8e00498303801260c7a0049831a801260c5200498312801260c46004980bb8012602ba00498231801260cda0049822f801260c32004980a5801260aa6004982a8801260aca004983d0801260f3e004981988012601e60049818f8012609f60049827c8012609ee004981bf80126014e004983a5801260f4a0049839a80126115a00498308801260c820049845f801260ad6004980768012600ce0049805480126015e004984a7801260cea004980248174a00cf00f30033c026c00cf031f0033c001c00cf03970033c0d9400cf03310033c256400cf06470033c181c00cf00a70033c1e9400cf06410033c057400cf074b0033c184400cf04630033c117c00cf054f0033c155400cf094b0033c185c00cf095b0033c265400cf066d0033c186400cf014b0033c18f400cf06350033c18a400cf06250033c188c00cf01770033c15ac00cf00ed0033c0dfc00cf07a10033c1e8c00cf021d0033c08ac00cf08ad0033c0c2400cf05530033c154400cf05650033c1cd400cf08bf0033c13ec00cf05a90033c1e7c00cf04f90033c13dc00cf006f0033c19d400cf00490033c174c00cf064b0033c253c00cf05830033c149c00cf072b0033c0f4400cf00bd003340126000e004984ac801260c8e00498303801260c820049804d80126012a0049831e801260c6a00498314801260c4a00498198801260f1a0049837e801260ac600498108801260a360049828c8012604260049833c801260c5a00498393801260092011f80738047e121e011f81a68047e05ea04648037c03cc00df009b0037c0c7c00df00070037c0e5c00df03650037c0cc400df09590037c191c00df06070037c029c00df07a50037c190400df015d0037c1d2c00df06110037c118c00df045f0037c153c00df05550037c252c00df06170037c256c00df09950037c19b400df06190037c052c00df063d0037c18d400df06290037c189400df06230037c05dc00df056b0037c081400df00f90037c0dfc00df07a10037c1e8c00df021d0037c08ac00df030b0037c154c00df05510037c159400df07350037c22fc00df04f90037c01bc023f0699008fc047c0287011300a1c26440287061300a1c1fe40287052700a1c02f401e1006f8003801be12b2006f8323801be0c0e006f8053801be0e96006f8308801be0636006f81bf801be0c7a006f831a801be0c52006f82a7801be0aaa006f84a5801be0c2e006f84ad801be0f42006f818f801be062e006f8032801be00de014381e88050e02860183830a8060e118605d280bbc13ec02ef04f900bbc13dc02ef003500bbc00cc0ce90067818d8019e09f60067827c8019e09ee0067807c8019e01e20067818b8019e00ce01778032805de04be0177836b805de0cea01778189805de020e0177804a805de006a0692805ec1e7c017b078d005ec0d3c017b01db005ec0bfc11a1) (ReplayFast.packedGroup 3 0x6b83b1801ae0762006b8108801ae01c6006b8486801ae051a006b8185801ae049e006b80c4801ae030e006b805d801ae015206108033c035c00cf00050033c153c00cf00070033c256c00cf037f0033c17a400cf00490033c026c00cf03970033c0d9400cf05550033c252c00cf06170033c265400cf09590033c191c00cf06070033c18f400cf06350033c18a400cf06250033c188c00cf01770033c1e8c00cf07a10033c13ec00cf04f90033c13dc00cf05250033c08ac00cf021d0033c0f9c00cf06c10033c019c00d706750035c01ac014f03d10053c1f64014f00610429401ae09f6006b8003801ae12b2006b8323801ae0c0e006b831e801ae0c6a006b8314801ae0c4a006b8311801ae072e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x698323801a60c0e0069831e801a60c6a00698314801a60c4a00698311801a602ee006980ae801a60aa6006982a8801a608be0069830c801a60aca00698231801a60cda006983d1801a60f420069827d801a609f20069827b801a60636006980b6801a602c200698335801a6119a00698034801ae0c1a006b833a801ae02b2006b83e8801ae0fa6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6982e9801a6040a0069806d801a601ae00698002801a612b6006981bf801a60bd200698024801a60136006981cb801a606ca006982aa801a612960069830b801a6132a) (ReplayFast.packedGroup 0 0x1a6000e006984ac801a600ce00698309801a60a9e))))))
def a4 : List (Nat × Nat) := [(2,0xd405f828c0c0011), (36,0x3701a80d005f828c0c0010), (51,0x25e0d406682fc146060), (52,0x4bc1a80bf05181800bc01f), (55,0x1c00bf05182200c0028), (94,0xe820f207603801b80bf03f81ec0c003b), (161,0x25c0d405f828c0c002d), (187,0x160014604f017804801e004)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab0030c1a5c00c303170030c019400c3027d031f4012e0ade004b804c8012e0002004b802581a4200a307110028c01bc00a3052d0028c01ac00a3054f0028c174c00a3086f0028c180c00a307ad0028c1eac00a304fd0028c140400a304f90028c1d0c00a300690028c220400a307490028c1d1400a3031d0028c155400a3094b0028c120c00a305630028c1d6400a300610028c014400ff03cd003fc19f400ff039f003fc026c00ff0625003fc15b400ff0629003fc021c00ff0635003fc18f400ff0607003fc249400ff065d003fc03dc00ff0047003f401860e92006183a280186063a006182a7801860aaa006184a58018609060061830680186074600618202801860c6a0061804d801860c7a006182b6801860c0e0061804380186124a0061832e8018601ee00618023801fa00a307590028c1c4400a3006f0028c14b400a3006b0028c153c00a305d30028c21bc00a306030028c0ccc00a307490028c1d1400a3031d0028c001400a305550028c252c00a304830028c0c7c00a304fb0028c13e400a304f70028c1ffc00a3008b0028c174400a3082b0028c196c00a3047f0028c193c00a3047d0028c190c00a306390028c18c400a306270028c026c00a3081b0028c021c00a300a70028c129c00a308a70028c246400a308530028c01fc00a300610028c0144018700470061c19ec0ce900a780358029e0a9e00a782aa8029e129600a782418029e0cb600a7823f8029e0ba600a781998029e0f5600a7818e8029e000a00a782818029e0a0200a783008029e0c9200a783048029e0c0e00a7807b8029e126200a784298029e0c2200a7818b809f20137054f004dc15540137094b004dc120c0137065b004dc11fc01370749004dc1d0c013707ad004dc0c7401370701004dc13f401370563004dc13fc0137012f004dc1b54013705fd004dc192401370609004dc181c0137065d004dc18f401370635004dc18a401370625004dc19e401370047004dc1b2c01370087004dc00fc01370309004dc002c0137026703164022e0ffe008b83ac8022e0e22008b83a28022e0e86008b83d58022e063a008b80798022e063e008b82818022e0a02008b80458026e00f2009b806a8026e0186009b840a8026e007e009b843d8026e0b82009b835f8026e0daa009b82428026e019a009b80658026e1262009b84298026e0156009b82468026e062e009b824d8026e0bfe009b813e810fa00df006b0037c153c00df05d30037c21bc00df06030037c1eb400df07ab0037c13f400df05010037c13e400df07430037c01a400df08810037c0ccc00df05550037c13ec00df05ab0037c17ac00df07450037c0c7400df07930037c001400df094b0037c120c00df031f0037c158c00df085b0037c0ce400df088f0037c24cc00df08b10037c0cfc00df08850037c11fc00df06490037c180400df06070037c250c00df063d0037c18d400df06290037c183400df06250037c1b4400df06230037c19f400df093b0037c1ffc00df06e90037c195400df06150037c24bc00df05a10037c182400df04d90037c182c00df04bf0037c20ac00df066d0037c19c400df00790037c035400df08eb0037c041400df01390037c220c08b5006b8002801ae01e6006b827e801ae0a02006b827d801ae09f2006b8294801ae0a62006b8297801ae0a56006b8284801ae0a0e006b820b801ae1002006b8227801ae0d8e006b8423801ae0dde006b81be801ae00d6006f8161801be0592006f818e801be0f56006f83d6801be0e8e006f83a2801be0e92006f81a0801be079e006f849b801be00d2006f81f2801be075e006f83ba801be00ce006f8440801be0056006f8020801be00c6006f8498801be080e006f8045801be003e00768035c113c00d705290035c141c00d706c70035c211c00d706ef0035c0df400d708010035c03cc00d704170035c142400d7052b0035c001400d704fd0035c140400d704fb0035c13e400d703370035c0a4400d709a70035c0c7400d707ab0035c1eb400d707470035c1d1400d707490035c0f3c00d709370035c0f9400d703af0035c1dd400d7002b0035c010400d700670035c018c00d700690035c220400d704070035c206c00d7001f0035c01e400ed006981858175a00cf05030033c140400cf027d022040126005600498388801260a0e00498261801260dda0049842b80126010e004984d880126001a003a8003c14ac000f05290003c195c000f04c3030a400160f1a000583d180016000a000782948001e0a62000782978001e0a0e000784d38001e089e000781618001e052206c68002c026c000b07a30002c1e84000b079f0002c0cc4000b00f30002c153c000b05550002c252c000b04fd0002c1404000b05530002c1544000b00070002c256c000b09590002c185c000b03970002c118c000b03650002c117c000b09950002c191c000b066d0002c1864000b06070002c18f4000b06350002c18a4000b06250002c188c000b014b0002c0574000b01770002c00140093037f0024c17a4009300670024c012400d300cb0034c055c00d301430034c19ac00d304090034c253c00d300930034c220400d305d30034c0fd400d3006f0034c0894123d006782a98019e0aa2006782a78019e000e0067822f8019e0c32006782b28019e0aaa006784a58019e0c2e006784ad8019e132a006783608019e07ce0067839a8019e117e006780af8019e02b606d68024c153c009300670024c174c009302050024c0014009300070024c256c0093037f0024c17a4009300490034c026c00d305550034c252c00d306170034c265400d304630034c19b400d3045f0034c186400d3014b0034c154c00d305510034c159400d306710034c256400d306470034c181c00d307a10034c0cc400d3078d0034c1bf400d300690035c0f9c00d7074b0035c1e9400d707350035c22b400d706110035c190400d708bf0035c146c00d705190035c264400d707190035c1ea400d707990035c206400d708d10035c22e400d702f30035c0bf40af9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x51827c801460e8600518034801460e92005183a2801460f5a005183d580146063a00518079801460aaa005184a5801460906005182a9801460aa20051827d8014609ee00518037801460a5a005180288018606e2006181b7801861276006181c0801860706006181b68018606f6006181ac8018606e600618454801860c4600618336801860cb6006183ac801860e5e006183128018608fe00618314801860c9e0061831a8018608fa0061831e801860c8600618303801860c7200618492801860c9200618318801860ca60061832e8018601ee00618313801860c16006180238018602960061836580186018a0061806b801860dca00618066801860196006183358018601560061804c819da00a3006f0028c0cf400a3006b0028c153c00a305d30028c21bc00a306030028c1eb400a307ab0028c13f400a305010028c13e400a307430028c01a400a308810028c1d2400a307450028c0c7400a300050028c155400a3094b0028c120c00a305630028c188400a3031f0028c140c00a305530028c154400a304fb0028c13dc00a300510030c0efc00c303a10030c199400c3038b0030c0fa400c303e30030c0fac00c3035d0030c0f7400c306290030c20cc00c308370030c196c00c3066d0030c18d400c3047f0030c18f400c3064f0030c181c00c3047d0030c192400c306430030c21ec00c306390030c030400c306310030c1b9400c306670030c19ac00c306230030c012c00c306750030c044c00c3) (ReplayFast.packedGroup 0 0x14600d6005182a7801460ba600518437801460c06))))
def a5 : List (Nat × Nat) := [(2,0x2fc146060), (3,0xdd80d5), (36,0xddc0d504f02400bc05b028013c05e02000f8074032011), (37,0x111043019c0ae02f00c804401c007), (40,0x1c20cf066028c14209c03000bc01c00c), (51,0x1aa0be05e028c13403a), (52,0xcc04e024011a08a), (53,0x354146060)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f802f8007e08fe001f83278007e08fa001f83218007e000a001f80798007e003e004b80258022e129e008b831a8022e0c76008b831e8022e0e22008b83038022e124a008b835e8022e0086008b80998022e0ada008b80438022e00f2008b81ee8022e00de03a2803cc1eb400f307ab003cc13f400f30501003cc09ac00f305270440401be063a006f83ac801be00fe006e8025c01ac009700510025c0cd40097001f0025c1d24009707450025c1d0c009707ab0025c0c74009707010025c153c009705550025c252c009704830025c017c0097047f0025c00140097031f0025c140c009704fd0025c158c0097072d0025c012c00f30607003cc18f400f30635003cc18a400f30625003cc1b4400f3067d003cc19e400f307ff003cc002c00f3003f003cc01e4011700830045c01dc011703110045c01040117027303074020e0a06008382808020e062e008380318020e04fa0610803fc246400ff00470365401860f5a006183808018609fa0061827f8018604ce062c8005c1eb4001707010005c13f4001704ff0005c0c240017000b0030c099c0c59005f832d8017e097a09328025c15540097054f0025c252c009704830025c01ac009709250025c07b40097066d0025c194c009707430025c13e4009703230025c24f40097072d0025c0144009703350025c007c009704f70025c1d14009700f30025c088c009705050025c13ec009705ab0025c17ac009707490025c0c74009707930025c0014009705530025c15440097064f0025c1af4009705750025c11f4009704a30025c1284009706430025c182c0097065b0025c18e4009706310025c010c009706e30025c04cc0097056d0025c021c0097005f0025c01e4009700c10025c03440097007f0025c0ce4009704c70025c041c0097085b0025c142c009705e50025c0ab40097028f0025c0a14009702c90025c0d24009703470025c0cec009700610025c020c009703bf0025c0e84009706670025c1ffc009706230025c02ec009700ab0025c02b4009706750025c012c0cd5008382aa8020e0a9e008384a58020e0906008380f68020e0cda008383d58020e063a008383808020e01e6008382818020e0a02008382a98020e0aa20083827f8020e01ee008382cc8020e0eb2008384298020e0cd6008380668020e0196008383658020e062e008380548020e012e008381898020e04fa0083813b810ca00c304f70030c13e400c307450030c1d0c00c300f30030c088c00c307490030c1eb400c3031d0030c001400c3054f0030c155400c3094b0030c120c00c308350030c0e9400c300470030c003400c300610041c1f1400b1007f83a2801fe0f56007f818e801fe01e6007f82a7801fe0aaa007f84a5801fe0906007f8281801fe0a02007f827d801fe09f2007f832e801fe0b62007f8296801fe126e007f803f8020e01ee0083846c8020e00de0083813e8104a00ff0749003fc1d1400ff07ab003fc1c0400ff0503003fc13f400ff03bf003fc0e8400ff0839003fc0c4400ff0041003fc09cc07c1006f827d801be09f2006f82a7801be0aaa006f84a5801be0906006f832e801be0a5a006f849b801be0b62006f83d5801be063a006f8281801be0a02006f807b801be11b2006f8376801be04fa03ca8021c191c008706030021c227c00870979032e4007e0e92001f83a28007e0e86001f83d68007e0f56001f818e8007e01e6001f82a78007e0aaa001f84a58007e0906001f827e8007e0a02001f827d8007e09f2001f82b18007e09ee001f82438007e0616001f84408007e00ca001f831a8007e0c7a001f83038007e0c8e001f84928007e003e004381e28010e079a004381c48010e073e004381df8010e0786004383888010e0cb6004383ac8010e002a0043823f8010e0c9e0043835e8010e08fa004380068010e0c860043831c8010e0c62004383138010e0cfe0043833a8010e0086006f8030801be0c06006f844f801be12f2065c800fc2494003f0647000fc121c003f00f3000fc153c003f0555000fc252c003f0483000fc13ec003f04f9000fc13dc003f001f0037c004c00df03fd0037c0f7400df03a30037c101400df038f0037c1c4400df07590037c196c00df047f0037c193c00df06bd0037c11f400df000d0037c190c00df06390037c18ac00df06250037c188c00df06750037c010c00df00610037c180c00df089f0037c25e40cb90061807b8018602660061836580186010e003a8028c1d0c00a307ad0028c1eac00a3006b0028c153c00a305550028c252c00a304830028c13f400a305010028c13e400a305630028c174c00a300690028c21bc00a308810028c180c00a3002d0028c014400c300610037c019400df06350037c18f400df06070037c01bc00ff0021003fc007c00ff0649003fc101400ff065b023f401be0ac6006f8032801be0c6a006f831e801be0c0e006f82a7801be0aaa006f84a5801be0906006f81e6801be0786006f832d801be0046006f823f8192200cb06290032c183400cb06250032c007c0cf90061827c8018600d2006183d6801860f56006182a7801860aaa006184a58018609060061827d8018606e20061849d8018606f60061845480186004a00618311801860cb6006183128018608fe00618314801860c920061831a801860c0e063c8016c1d14005b07430016c00b400c3002f0030c00dc06e5002d8186800b60f5a002d8002800b601e6002d841a800b6005a03788028c01ac00a3054f0028c174c00a3086f0028c180c00a307ad0028c1eac00a304fd0028c140400a304f90028c1d0c00a300690028c220400a307490028c1d1400a3031d0028c001400a300f30028c155400a3094b0028c120c00a3031f0028c140c00a304f70028c088c00a300510030c18dc00c304150030c20d400c303c50030c0de400c303a50030c0ff400c3063d0030c196c00c306070030c11fc00c309250030c192400c300f70030c04bc00c308b70030c206c00c300470030c021c00c300830030c24c400c303170030c09f40825) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f82418007e00d6001f802f8007e08fe001f83278007e08fa001f83218007e0c72001f83188007e0c4e001f80028007e01e6001f82a98007e0aa2001f827d8007e09f2001f827b8007e003e004b81bc8012e06de004b849d8012e0702004b81c18012e06da004b81ac8012e06e6004b83118012e0cda004b83ac8012e0c4a004b83148012e0c6a004b831e8012e0c0e004b84928012e0ca6004b80218012e0c16004b83718012e0296004b80378012e01ae004b80258022e0e5e008b82cc8022e0196008b80668022e0cd6008b804c8022e015606768025c01e406ed001f80288007e066a001f83a48007e0e8a001f83d68007e0f56001f818e8007e0a9e001f82aa8007e1296001f82418007e00d6) (ReplayFast.packedGroup 2 0x2781aa8009e091e002782c88009e01e60027818f8009e0056002780138012e083e004b820a8012e0836004b81c88012e0bfe004b847d81ad2006305910018c03cc006304fb0018c13e4006304f70018c0de40063036d0018c0dcc00630031033b4007e00a2001f83a48007e0e8a001f83a18007e0a9e001f82aa8007e1296))))
def a6 : List (Nat × Nat) := [(5,0xbf00a30508064022009), (15,0x38419e0a305082700c000e), (19,0x71c14605a026007c02200f), (22,0x1c20a3050818009e00f), (24,0x16a814609e048004001e006), (33,0x1bb8d8a6b034e19cc19e04e), (40,0x38419e0cc0518284138060), (47,0x1bb8d620d4), (48,0x5f80518284110028), (50,0xbf057f056027002200d), (60,0xcd056828c14202c), (63,0x4780ae03e010007c03200e), (65,0x192017c0bc051807c03a01b)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f805d801be0152006f813e8110a00c3006b0030c256400c306470030c181c00c3063d0030c18d400c305530030c154400c3054f0030c117c00c306190030c159400c304630030c155400c303470030c21d400c301910030c0b8c08c10051827e8014609fe005181fa801460fd2005181078099a0097031f0025c03cc009705630025c18840097054f0025c15540097094b0025c120c0097006b0025c017c0097047f0025c193c0097047d0025c190c009706b90025c0e5c009703650025c256c009706170025c2654009709590025c191c009706070025c18f4009706350025c18a4009706250025c188c009701770025c13f4009704ff0025c0244009704910025c0fd4009709030025c1fa4009707630025c099c0097020f01d8400c601e6003182a9800c60aa20031827d800c609f20031827b800c6019a003182f8800c60b3200318055800c60cd60031804c819d2005706c10015c191c005706070015c18f4005706350015c18a4005706250015c188c005701770015c13ec005704f90015c13dc005705fd0015c25240057002b0018c021c006300d10018c240c006308530018c17c4006304910018c25b40ce9002b8187800ae0d82002b831e800ae0c6a002b8314800ae0c4a002b8311800ae02ee002b827d800ae09f2002b827b800ae0ada002b801d800ae003e002b833a800ae0916002b8246800ae1206002b806b817c2003f00f3000fc25b4003f0495000fc0204003f00d70066400060c8e00018303800060c7a0001831a800060c5200018312800060c460001827d8000609f20001827b80006001a000180008007e0c02001f800b819d20017054f0005c15540017094b0005c120c0017006b0005c017c0017047f0005c193c0017047d0005c190c001700050005c03cc001705630005c18840017031f0005c1c040017031d0005c007c001707530005c1d1c001707510005c1ed40017037f0005c1ae40017095b0005c2564001706170005c0f9c001703b10005c1c440017002b0005c191c001709950005c1d64001706070005c17f40017063d0005c00a4001706350005c240c0017000b0018c021c0075001f83d68007e063a001f83808007e0a9e001f82aa8007e1296001f82418007e00d6001f802f8007e08fe001f83278007e08fa001f83218007e01e6001f82b18007e0c42001f818f8007e09fa001f827f8007e09ee001f800f800c60d72003184ad800c612b20031830b800c6072e00318231800c606ca0031822f800c60c8e003184ca800c60cda0031830c800c60c0e003180a5800c60c7a0031831a800c60c5200318312800c60c46003180bb800c60062004b81f38012e0f5e004b83d98012e06fe004b81d88012e0e22004b82fe8012e0016004b801d8012e01a2004b802580146007e005181fa8014600c200518132801460a3605da8025c007c009700310025c0f9c0097031f0025c03cc009705630025c18840097054f0025c15540097094b0025c120c0097006b0025c017c0097047f0025c193c0097047d0025c190c009706b90025c1eac009707010025c0014009705030025c1404009704ff0025c1d740097075f0025c110c009704370025c09f400970257013b400fe01e6003f8066800fe005a05f08018c0c7c006300f30018c158c006306210018c153c006305550018c252c006304830018c01ac0063005f0018c11fc0063064f0018c11f4006306430018c007c006306b90018c0e5c006303650018c256c006306170018c2654006309590018c191c006306070018c18f4006306350018c18a4006306250018c188c006301770018c117c006306190018c118c0063066d0018c052c006303d10018c1eac0063031d0018c00140063031b0018c1d64006300830018c1b04006308530018c021c006300d70018c00c4007f037f001fc1c44007f05fd001fc0334007f05f1001fc00ec007f002d001fc0c2400c100318035800c612b200318323800c60c0e0031831e800c60c6a0031818f800c601e6003182b1800c60c42003182a7800c60aaa003184a5800c609060031802f800c608fe00318327800c608fa00318321800c60d72003183d6800c60f560031827e800c60a0200318018800fe0e5e003f8390800fe0812003f8030800fe044e08808018c0c7c006300f30018c158c006306210018c153c006305550018c252c006304830018c01ac0063005f0018c11fc0063064f0018c11f4006306430018c1ae4006307590018c0e5c006303650018c256c006306170018c2654006309590018c191c006306070018c18f4006306350018c18a4006306250018c188c006301770018c117c006306190018c118c0063066d0018c052c006306e30018c1eb4006307ab0018c13f4006305010018c154c006305510018c13ec006304f90018c13dc006300cd0018c17c40063002d0018c0184006302270018c2204006304090018c1664006300ab0018c19ac00630099033a400b60aa6002d82a8800b609f6002d827c800b609ee002d8049800b60122002d8335800b601660674800fc1eb4003f07ab000fc0c74003f0701000fc0014003f00f3000fc0c7c003f04fd000fc1404003f04fb000fc158c003f0743000fc1d14003f0749000fc007c005b095f0016c181c005b063d0016c18d4005b06370016c18a4005b06250016c1b44005b06230016c19f4005b06790016c1d64005b00830016c24ec005b000b0016c1c44005b002b0016c00a4005b00850016c021c005b003f0016c0c2c005b08810032400a60a060029827f800a6062600298022800a604ee0640800fc1d14003f0743000fc1eb4003f054f000fc1554003f094b000fc120c003f006b000fc017c003f047f000fc193c003f047d000fc190c003f0639000fc18c4003f0627000fc0014003f04fb000fc13e4003f04f7000fc0144003f0335000fc007c0053030d0014c16440053002d0014c180c005303550014c16540053048f0014c216c0053033d0014c00c4005300270014c20d40053038b0014c199c005300290025c188c0ce9) (ReplayFast.packedGroup 3 0x6d818b801b600da006f803780216061200858108802160d26008580848192a00db03170036c06bc00db05530036c154400db05650036c191c00db06070036c13dc00db07df0036c267400db08b90036c184400db006d0042c1b5c010b09130042c1a4c010b00090042c1804010b012d004f401be06fe006f8466801be0812006f8035801be0a9e006f84ad801be0bd2006f84ac801be0c8e006f8303801be0aaa006f84a5801be0c2e006f84ca801be063e006f8079801be0ac6006f8310801be0906006f802f801be08fe006f8327801be08fa006f8321801be0d72006f8005801be000a006f8281801be0a02006f8486801be0452006f8185801be042e006f8146801be0c26006f8030801be109e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d81cb801b606ca006d8231801b60cda006d822f801b60c32006d84ad801b60c2e006d84ca801b60dc6006d80a5801b612b2006d8323801b60c0e006d831e801b60c6a006d8314801b60c4a006d8311801b602ee006d81f3801b6000a006d8015801b606fe006d8466801b60812006d8018801b601b6006d806b801b60d82006d827b801b600fa) (ReplayFast.packedGroup 1 0x1b6063e006d8079801b60ac6006d8310801b60a9e006d82aa801b61296006d8241801b600d6006d802f801b608fe006d8327801b608fa006d8321801b60d72))))
def a7 : List (Nat × Nat) := [(0,0x34d028c0320120088034012004), (5,0x28c142060), (15,0xc900be05182780dc05e01f00c005e02000f803801a00b), (20,0x192017c0b8051807c032017), (21,0x1bb0d340e005f028c13c06e02780f806002f00f8048022004), (22,0xe847172c0028c05e02b014809c024004), (24,0x1d08e2e5800e304b814606e01f00c005e02d00f804801c004), (31,0x74238b960025c0a303700f806002f014804801c004), (37,0x23c0e005c028c12206001f009c03e007), (40,0x3801700a304c82440c0028), (48,0xee07003401600a3036818009a02d), (54,0x1c00a304f027413208003000f8078030014809802c007)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6070012c18f4004b06350012c18a4004b06250012c188c004b01770012c002c004b04f70012c0c2c004b022b0012c08b4004b07e70012c0c24004b04090012c1a4c004b00250014c04240c010013818f8004e01e6001382b18004e0c42001382a78004e0aaa001384a58004e0906001380358004e00be0013823f8004e0c9e0013823e8004e0c860013835c8004e072e001381b28004e12b60013830b8004e132a001384ac8004e0c8e001383038004e0c7a0013831a8004e0c52001383128004e0c46001380bb8004e09f60013827c8004e09ee001381bf8004e0bfa001382b68004e0b4e00138009819d2003f031f000fc03cc003f0563000fc1884003f054f000fc1554003f094b000fc120c003f006b000fc017c003f047f000fc193c003f047d000fc190c003f06b9000fc0e5c003f0365000fc256c003f0617000fc2654003f0959000fc191c003f0607000fc18f4003f0635000fc18a4003f0625000fc188c003f0177000fc117c003f0619000fc118c003f066d000fc052c003f0005000fc0f9c003f06c1000fc007c005303d10014c1f640053002d0014c00a4008b003f0022c035c008b06ed0022c240c008b06d70022c0c4c008b00530027400a6000a0029818f800a601e6002982b1800a60c42002982a7800a60aaa002984a5800a6090600298035800a600be0029823f800a60c9e0029823e800a60c860029835c800a6072e002981b2800a608c600298336800a608be0029830c800a612b200298323800a60c0e002984ad800a60c2e002984ca800a602960029831e800a60c6a00298314800a60c4a00298311800a602ee002981f3800a60d820029800f800a607a200298016800a60fb200298015800a606fe00298371800a609fa0029827f800a607ea00298028800a60fd200298132800a604ce002981d8800a60a3600298184800a60052004582e9801161206004580448011601ae00458018801160812004584a7801160f7600458213801160ee20045802080172005b07d90016c18f4005b06350016c18a4005b06250016c188c005b00f30016c154c005b05510016c13ec005b04f90016c13dc005b06ff0016c020c005b00810016c035c005b00cd0016c17c4005b003f0016c217c005b00950016c025c005b06750016c02cc0cd5001f80028007e063e001f80798007e0ac6001f83108007e0a9e001f82aa8007e1296001f82418007e00d6001f802f8007e08fe001f83278007e08fa001f83218007e0d72001f84ac8007e0c2e001f81cb8007e06ca001f84ad8007e132a001f822f8007e0c32001f82318007e0cda001f80a58007e07ce001f80158007e06fe001f83238007e0c0e001f831e8007e0c6a001f83148007e0c4a001f83118007e02ee001f83718007e119a001f82048007e0062001f806b8007e0096001f800f800b607ea002d842f800b60fe6002d81d8800b60ec6002d80228240a003f0005000fc0c7c003f00f3000fc158c003f0621000fc153c003f0555000fc252c003f0483000fc01ac003f005f000fc11fc003f064f000fc11f4003f0643000fc1ae4003f0959000fc185c003f0397000fc0d94003f095b000fc2654003f045f000fc1864003f0463000fc19b4003f014b000fc0f9c003f002b000fc0dfc003f08cd000fc1024003f06e3000fc191c003f0607000fc18f4003f0635000fc18a4003f0625000fc188c003f0177000fc00c4003f00d7000fc012c003f007d000fc109c003f0777000fc1bec003f032b000fc036c003f00d9000fc1b04003f04fb000fc13e4003f04f7000fc0234003f0061000fc0244003f008f000fc00b4003f0675000fc10dc003f00bf000fc200c003f001f0042c1d8c07610061819080186081200618035801860a9e006184ad8018606fe006182f4801860aaa006184a5801860c2e006184ca8018612b20061800580186014a006180518018606120061825c80186121a00618114801860c020061818580186051a00618030802e200fb031f003ec03cc00fb0563003ec188400fb054f003ec155400fb094b003ec120c00fb006b003ec017c00fb047f003ec193c00fb047d003ec190c00fb06b9003ec0e5c00fb0365003ec256c00fb0617003ec265400fb0959003ec191c00fb0607003ec18f400fb0635003ec18a400fb0625003ec188c00fb0177003ec201c00fb0805003ec0ec400fb0641003ec1d8c00fb004504814012e063e004b80798012e0ac6004b83108012e0a9e004b82aa8012e1296004b82418012e00d6004b802f8012e08fe004b83278012e08fa004b83218012e0d72004b81cb8012e06ca004b82318012e0cda004b822f8012e0c32004b84ad8012e0c2e004b84ca8012e0dc6004b80a58012e12b2004b83238012e0c0e004b831e8012e0c6a004b83148012e0c4a004b83118012e02ee004b81f38012e000a004b80158012e06fe004b84668012e0812004b80188012e0252004b806c8012e01ae004b83608012e09f6004b827c8012e09ee004b8025801f60cea007d84b6801f60156007d8040801f600fa008583ea802160ec60085818980216076200858028802160642008580278021600a60085836b80216022e0085834c80216003a008583008021600da0085803780216011e00a08037c12c400df04b70093401b6095e006d825a8049a009f00050027c140c009f04ff0027c09dc086d004b818f8012e01e6004b82b18012e0c42004b82a78012e0aaa004b84a58012e0906004b80358012e00be004b823f8012e0c9e004b823e8012e0c86004b835c8012e072e004b81b28012e08c6004b83368012e08be004b830c8012e12b6004b830b8012e132a004b83718012e0296004b84ac8012e0c8e004b83038012e0c7a004b831a8012e0c52004b83128012e0c46004b80bb8012e07ce004b80028012e0056004b81bf8012e119a004b82048012e0062004b806b8012e0096004f8027801b61206006d83e8801b60fa6006d83b1801b60762006d803680142009f00050027c140c009f04ff0027c0c4c009f004f0037c09dc086d) (ReplayFast.packedGroup 3 0x4830004c017c0013047f0004c193c0013047d0004c190c001306b90004c0e5c001303650004c185c001309950004c2564001306470004c181c0013063d0004c18d4001306290004c1894001306230004c05dc001304f90004c13dc001300910004c0094001300290004c1a4c001303090004c0024005b022d0016c1804005b03350016c22b4005b07e702ec400a606320029818f800a60a9e00298084800a612260029845081802004b006b0012c153c004b095b0012c17a4004b030f0012c0c7c004b00f30012c158c004b06210012c1554004b094b0012c120c004b005f0012c11fc004b064f0012c11f4004b06430012c1ae4004b03970012c0d94004b06170012c2654004b09590012c191c004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x25827e800960f7a002583f3800960812002583ff8009601560025803b80096017e0025818880096011a002581398109a0013006b0004c256c001305550004c13ec001305a90004c002c0013031b0004c00140013021d0004c096c001303130004c153c001305e90004c0c3c001303190004c0c7c001300f30004c158c001306210004c252c0013) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x25818f8009601e6002582b1800960c42002582a7800960aaa002584a5800960906002580358009600be0025823f800960c9e0025823e800960c860025835c800960a06) (ReplayFast.packedGroup 0 0x960632))))))
def a8 : List (Nat × Nat) := [(4,0x25e0e0051827c122060014808003a007), (9,0x110070028c12006001800a404001d), (15,0x1c00a304f018007c030), (18,0x4b02380e005c02c414609103000c005202000e806801800b), (20,0x69a070028c09e0470100074018007), (39,0x1c00b805182580c0036), (54,0xa701b80d205e027812809200e), (55,0xa701b80bc04f025012401c009)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1580a58005612b200158323800560c0e0015831e800560c6a00158314800560c4a001583118005602ee0015801f80056035e0015806c8005601a2001581908005609f60015800f800560b520015818d8005600160015827c8005609ee001581bf800560bfa001583868005607620015847180056011e0015800a800960cea0025800180096007a0025805080096003200258309800960c020025828280096095e002580c0800960bbe002583498009608ca002581898009600aa002581218009605460656800cc0c2c0033095b000cc01ac0033054f000cc15540033094b000cc185c00330995000cc2564003305fd000cc0c7c003300f3000cc158c00330621000cc120c0033005f000cc11fc0033064f000cc11f400330643000cc1ae40033045f000cc186400330463000cc19b40033014b000cc13f400330501000cc008c0033009f000cc102400330755000cc1f6c11010015818f8005601e6001582b1800560c42001582a7800560aaa001584a5800560906001580358005600be0015823f800560c9e0015823e800560c860015835c8005612b200158323800560c0e001584ad8005609f60015800f800560b52001581cb8005607a20015827b800560636001580048005606fe001583868005611c6001580478005607620015830b80056132a001582fe800560fa6001583e88005606ca00158231800560cda0015822f800560c32001580a5800560c7a0015831a800560c5200158312800560c46001580bb80056007e001580d78005601b60015806c8005601a2001580058005609f20015800a80066007a00198007800660c020019819a8006602260019804f80066003200258204800960baa00258055800960bee0025805f80096062e0025804680096084e002583e080096045e0254800cc0cd400330205000cc154c00330551000cc153c0033045f000cc186400330565000cc0c7c003300f3000cc158c00330621000cc15540033094b000cc120c0033006b000cc017c0033047f000cc193c0033047d000cc190c003306b9000cc118c0033066d000cc256c00330617000cc26540033014b000cc002c00330005000cc13f400330501000cc0c8c00330755000cc1f6c00330887000cc09ac00330705000cc119c00330347000cc1ccc003306a5000cc22fc003305a3000cc053c0dad001583ea800560642001580358005612b20015827e800560a02001581858005600720015800a80066002e00198050800660812001983008006602fe001983aa8006608c2001984408006604da02688004c0c7c001300f30004c158c001306210004c153c001305550004c252c001304830004c01ac0013005f0004c11fc0013064f0004c11f4001306430004c1ae4001303970004c0d94001304630004c19b40013045f0004c18640013095b0004c185c001309950004c052c001309590004c191c001306070004c18f4001306350004c18a4001306250004c188c001301770004c00fc001300d10004c13ec001304f90004c13dc00130009000cc0f4400330013000cc0dfc003305fd000cc15b40033003b000cc169c0033000f000cc19d40033001703004004e063e001380798004e0ac6001383108004e0a9e001382aa8004e1296001382418004e00d60013802f8004e08fe001383278004e08fa001383218004e0d72001381cb8004e06ca001382318004e0cda0013822f8004e0c32001384ad8004e0c2e001384ca8004e0296001384ac8004e0c8e001383038004e0c7a0013831a8004e0c52001383128004e0c46001380bb8004e007e0013807c8004e09f60013800f8004e0b520013818d8004e0016001380028004e119a001384748004e043a001382048004e062e001381238004e048a0013812d8004e10b60013830a8004e0c220013811a8004e0a8a001380548004e0e56001380788004e0c82001381a78004e03ca001384088004e08d2001381a980c1a0013031f0004c03cc001305630004c18840013054f0004c15540013094b0004c120c0013006b0004c017c0013047f0004c193c0013047d0004c190c001306b90004c0e5c001303650004c118c0013066d0004c117c001306190004c256c001306170004c26540013014b0004c2564001306470004c181c0013063d0004c18d4001306290004c1894001306230004c05dc0013003f0004c03440013001f0004c002c001304fb0004c13e4001304f70004c004c0013030f0004c17a40013021d0004c002400330675000cc00940033030b000cc0064005b022b0016c1f9c08110025827d80096072e002581b28009600d6002584ac800960c8e00258303800960c7a0025831a800960c5200258312800960c460025827c8009609ee0025800f80096063e00258079800960ac600258310800960a9e002582aa800961296002582418009600be0025823f800960c9e0025823e800960c860025835c8009608c6002583368009608be0025830c8009612b60025830b80096132a002580a58009602ee0025801f8009601a2002580098009600120025833a80096000a002582d48009611d20025818b80096043a002582f480096061e0025818c8009601b60025806a8009606360025800580096004a002d8115800b6005a0045810c801160c260045845b8011602260045819c801160d32004582f980116015e06108016c0c5c005b031f0016c03cc005b05630016c1884005b054f0016c1554005b094b0016c120c005b006b0016c017c005b047f0016c193c005b047d0016c190c005b06b90016c0e5c005b03650016c118c005b066d0016c117c005b06190016c256c005b06170016c2654005b014b0016c2564005b06470016c181c005b063d0016c18d4005b06290016c1894005b06230016c05dc005b003f0016c13ec005b001f0016c16a4005b05530016c1544005b05650016c0014005b04f90016c1024005b05d90016c17dc005b05050016c0474005b01170016c0464005b064b0016c1b5c005b06150016c19ac005b054d0016c024c005b01790016c239c0d5d) (ReplayFast.packedGroup 3 0x625000ac188c002b0177000ac00fc002b00f9000ac13ec002b001f000ac16a4002b031b000ac154c002b0551000ac1594002b000b000ac0014002b03d1000ac0054004b08cd0012c23a4004b021d0012c1024004b03170012c091c004b02450012c096c004b085b0012c1854004b06110012c1514004b00a90012c03c4004b034f0012c077c004b01e50012c2344004b04690012c1cec060d001581e8800560012001583ea800560fa20015818f8005601e6001582b1800560c42001582a7800560aaa001584a5800560906001580358005600be0015823f800560c9e0015823e800560c860015835c80056072e001581b28005608c6001583368005608be0015830c8005612b60015830b80056132a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d3000ac0c7c002b00f3000ac158c002b0621000ac153c002b0555000ac252c002b0483000ac01ac002b005f000ac11fc002b064f000ac11f4002b0643000ac1ae4002b0397000ac0d94002b0463000ac19b4002b045f000ac1864002b095b000ac185c002b0995000ac052c002b0959000ac191c002b0607000ac18f4002b0635000ac18a4002b) (ReplayFast.packedGroup 0 0xac0024002b))))
def a9 : List (Nat × Nat) := [(4,0x7002e014606001f00c0052020), (9,0xe0051827412206001f00c0052020), (10,0x7002e014606001f00c005201c), (12,0x5c01c00a304e82000c004d01800a402200d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53823f8014e0c9e0053823e8014e0c860053835c8014e072e005381b28014e12b60053830b8014e132a005384ac8014e0c8e005383038014e0c7a0053831a8014e0c52005383128014e0c46005380bb8014e09f60053827c8014e09ee005381bf8014e0bfa005380278014e06120053801d8014e007a005383868014e092a005381d88014e0cea0053810a8014e0d26005380848192a009f095b0027c01ac009f054f0027c1554009f094b0027c185c009f09950027c2564009f05fd0027c0fd4009f05530027c1544009f045f0027c1864009f05650027c0c7c009f00f30027c158c009f06210027c120c009f005f0027c11fc009f064f0027c11f4009f06430027c1ae4009f04630027c19b4009f014b0027c13f4009f04ff0027c099c009f02610027c1fd4009f07dd0027c0d14009f04090027c22e4009f085d0027c068c009f07d10027c02dc107d001580288005601a20015800f80056063e00158079800560ac600158310800560a9e001582aa800561296001582418005600d60015802f8005608fe001583278005608fa00158321800560d72001581cb8005606ca001584ad800560c2e001584ca8005612b200158323800560c0e0015831e800560c6a00158314800560c4a001583118005602ee0015821b80056009e0015811a8005604620015800a8014e0762005381bf8014e0bfa005383868014e107e00538000800ea00a3031f0028c03cc00a305630028c188400a3054f0028c155400a3094b0028c120c00a3006b0028c017c00a3047f0028c193c00a3047d0028c190c00a306b90028c0e5c00a303650028c256c00a306170028c265400a309590028c191c00a306070028c18f400a306350028c18a400a306250028c188c00a301770028c117c00a306190028c118c00a3066d0028c052c00a300cd0028c17c400a300450028c00b4009d004b827e8012e0ac6004b827f8012e107e004b801d8012e00ca004b81848012e0fea02668022c007c008b031f0022c03cc008b05630022c1884008b054f0022c1554008b094b0022c120c008b006b0022c017c008b047f0022c193c008b047d0022c190c008b06b90022c0e5c008b03650022c256c008b06170022c2654008b09590022c191c008b06070022c18f4008b06350022c18a4008b06250022c188c008b01770022c117c008b06190022c118c008b066d0022c052c008b00050022c140c008b05010022c154c008b05510022c13ec008b04f90022c13dc008b00cd0022c17c4008b002d0022c10dc008b02350022c216c008b00450025c19ac009700990025c19d4009700ab0025c02bc009704090025c110c009707b90025c092404f90045818f8011601e6004582b1801160c42004582a7801160aaa004584a5801160906004580358011600be0045823f801160c9e0045823e801160c860045835c80116072e004581b28011612b60045830b80116132a004584ac801160c8e00458303801160c7a0045831a801160c5200458312801160c46004580bb8011608be0045830c8011608c60045833680116029600458002801160a060045828080116101e0045805880116081200458221801160f7200458124809f2005b05530016c1544005b04fb0016c13e4005b04f70016c0254005b00970016c19d4005b00b30335400960012002581fa8009600d6002584ad800960aaa0025827d80096003e002582d48009606360025818f8009601e6002582b1800960c42002582a7800961296002582418009600be0025823f800960c9e0025823e800960c860025835c80096072e002581b2800960c2e002584ca8009612b200258323800960c0e0025831e800960c6a00258314800960c4a002583118009602ee0025822f800960c3200258231800960cda002580a580096001600258002800960aa6002582a880096061e002582f48009611d20025810e8009600a2002583f480096062e0025848f8009604b6002581d880096115a00258115800960ba600258325800960626002581848009606160025810c800960812002583ff80096002a0025829680096046a0025830a800960c82002583b680096004a002d82f8800b6101e002d804b819aa004b07650012c0c64004b00d30012c0354004b01290012c0164004b00730012c1b3c004b04b30012c12b4004b04dd00934005600d6001582a78005612b6001582f480056003e0015810e80056061e00158005800560012001581fa800560fd20015811580056123e001582e9800560432001582048005609fe0015827e8005604ca001581a280056115a00158184800560aaa0015827d800560b520015818d80056000a0015812d800560626001584ac800560c96001580288005607620015818f8005601e6001582b1800560c42001584a58005609060015802f8005608fe001583278005608fa00158321800560d72001581cb8005606ca0015830b80056132a00158323800560c0e0015831e800560c6a00158314800560c4a001583118005602ee0015822f800560c3200158231800560cda001580a5800560a060015827b800560cae001582f980056114600158083800560282001583088005606520015813a800560152001581a680056019a00158354800560daa069c8004c01ac0013095b0004c1554001304fb0004c007c001305a90004c0c6c0013031f0004c03cc001305630004c18840013054f0004c252c001304830004c017c0013047f0004c193c0013047d0004c190c001306b90004c0e5c001303650004c185c001309950004c2564001306470004c181c0013063d0004c18d4001306290004c1894001306230004c05dc0013045f0004c1864001304630004c19b40013014b0004c002c001300050004c00fc001300ed0004c0024002b07d5000ac0054004b070f0012c1d94004b037f0012c0ec4004b08e90012c0874004b025b0012c0c4c004b02310012c08cc004b06410012c216c004b06570012c023c004b00e70012c1534004b034d0012c06fc004b01c50012c1194004b04690012c1cf4060d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4f81b28013e0c8e004f83038013e0c7a004f831a8013e0c52004f83128013e0c46004f80bb8013e08be004f830c8013e08c6004f83368013e0016004f80028013e09fa004f82808013e005a004f80298013e009e00558189801560612005582dd8015600760055801e801560e1e005581858015607a200558122801560c2200558054801560812005583fa801560eaa08808012c0024004b03f50012c007c004b095b0012c002c004b006b0012c153c004b030f0012c17a4004b021d0012c1fa4004b0025002ac247c00ab022b002ac0f4400ab021702e94014e035e005380688014e07ea0053818f8014e01e6005382b18014e0c42005382a78014e0aaa005384a58014e0906005380358014e00be) (ReplayFast.packedGroup 2 0x13e12b6004f80358013e0a9e004f82aa8013e1296004f830b8013e132a004f84ac8013e06fe004f82fe8013e035e004f80688013e07ea004f827d8013e0b52004f818f8013e01e6004f82b18013e0c42004f82418013e00be004f823f8013e0c9e004f823e8013e0c86004f835c8013e072e))))
def a10 : List (Nat × Nat) := [(4,0x3801700a303000f8060029), (10,0x3801700a303000f806c030), (18,0x3801700a3048818007c030), (22,0xe847172c0028c06e02f015809c024004), (34,0x4b81c00a304b818007c030), (37,0x17e02200b8054828c138090028013c06002f014008002200e), (39,0x4bc1c00b8051827c12006001b80c0056028), (40,0x4b81c00b8051818007c030)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf83038003e0c7a000f831a8003e0c52000f83128003e0c46000f80bb8003e08be000f830c8003e08c6000f83368003e0296000f81fa8003e10be000f83f98003e0762000f80008003e01a2000f80668003e005a05f08001c17f4000706470001c181c0007063d0001c18d4000706290001c1894000706230001c05dc0007014b0001c13ec000704f90001c13dc0007003f0001c000c001f000f000bc0344002f0675000bc1804002f0017041f4005612b600158035800560a9e001582aa8005612960015830b80056132a001584ac800560bfa00158187800560012001581958005609f60015800f800560b520015818f8005601e6001582b1800560c42001582418005600be0015823f800560c9e0015823e800560c860015835c80056072e001581b2800560c8e00158303800560c7a0015831a800560c5200158312800560c46001580bb8005608be0015830c8005608c6001583368005602960015800580056000a0015827e800560a020015827c8005609ee001583e8800560e1a001581d8800560fe600158401800560fd600158403800560c5a001583208005608ca0015821380056007e0015804e80056011e001580688005601b2001580e880056002a0019801e8006606120019800180066001e0019833a800660c020019832580066066a0019808980066013e0019800c80096068a0025840980096011a00258204800960fee0025844380096068e00258233800960d4a002580a780096036e0025836b80096037e01ca800cc17b400330703000cc1bec0033031b000cc17bc0033028b000cc0a3400330283000cc08fc04b5001580358005612b200158323800560c0e0015831e800560c6a00158316800560e1e001581e8800560fa20015801c8005600320015805080056030206008004c007c0013031f0004c03cc001305630004c18840013054f0004c15540013094b0004c120c0013006b0004c017c0013047f0004c193c0013047d0004c190c001306b90004c0e5c001303650004c256c001306170004c2654001309590004c191c001306070004c18f4001306350004c18a4001306250004c188c001301770004c13f4001304ff0004c0024002b03f5000ac0144002b00d1000ac0094002b037f000ac17f4002b0055000ac0004002b03b1000ac08cc002b085b000ac0054009f02650027c099c009f00530027c146c009f03090027c08ec009f05d30027c00ec009f003d0027c1c3c009f030b0027c0f44009f02b1036c4005600d60015802a80056003e0015818f8005601e6001582b1800560c42001582a7800560aaa001584a58005609060015802f8005608fe001583278005608fa00158321800560d72001584ac80056072e001581b28005612b60015830b80056132a001580288005601a2001580128005606fe00158000800560762001581198005610b60015800480056002a004f8027801860bfa006180d78018601b6006181fa801860c8e00618303801860c7a0061831a801860c5200618312801860c46006180bb801860aa6006182a88018608be0061830c801860aca00618005801860f7a006183fa801860fba006182048018611720061840a8018607a200618030801f6133a007d8308801f60e56007d8011801f60dbe007d801e801f60176007d83e8801f60322007d848b818020047030b0011c008c00fb0253003ec0ac40c25000182fe800060c8e00018303800060c7a0001831a800060c5200018312800060c46000180bb800060e1a0001841f800060002003a8030c0c7c00c300f30030c158c00c306210030c153c00c305550030c252c00c304830030c01ac00c3005f0030c11fc00c3064f0030c11f400c306430030c1ae400c303970030c0d9400c3095b0030c185c00c309950030c256400c306470030c181c00c3063d0030c18d400c306290030c189400c306230030c05dc00c300250030c0dfc00c305fd0030c014400c300d10030c002400c303f50030c1fd400c304090030c205400c303d10030c1f7400c307910030c015400c3001f0030c005400c3004f0030c03e400c304fb0030c16a400c3045f0030c186400c304630030c19b400c3014b0030c001400c303170030c091c00c302450030c216c00c306150030c184400c303390030c08cc00c305450030c1cac00c303b10030c03c400c3076d0030c1c3400c3034f0030c079400c3030704be40156003e005580048015600a20055800a80156004a005580278015612b600558035801560a9e005582aa8015612960055830b80156132a005584ac8015606fe005582fe8015601f2005580688015607ea0055827d801560b520055818d80156063e00558079801560ac6005583108015609060055802f8015608fe005583278015608fa00558321801560d72005581cb8015606ca00558323801560c0e0055831e801560c6a00558314801560c4a005583118015602ee0055800580156000a005582dd8015604b60055818b80156051a00558029801560f22005583fa8015608120055840a8015607a20055812380156048a0055830a801560c22005583958015601e2005581a78015603ca005582d7811a200a703170029c007c00a700090029c014400a700150029c009400a7004f0029c256c00a7006b0029c153c00a705550029c252c00a706170029c265400a709590029c0dfc00a705fd0029c06bc00a700f90029c034400a703f50029c13ec00a705a90029c0c6c00a7031f0029c03cc00a705630029c188400a704830029c017c00a7047f0029c193c00a7047d0029c190c00a706b90029c0e5c00a703650029c191c00a706070029c18f400a706350029c18a400a706250029c188c00a701770029c154c00a705510029c117c00a706190029c159400a704630029c19b400a7014b0029c13f400a704ff0029c099400a702670029c0d1400a703090029c00ec00a707d10029c1f4c00a7070f0029c217400a703d10029c0d2c00a702470029c091400a706150029c184400a700f10029c0d3c00a701e50029c226c08d1) (ReplayFast.packedGroup 3 0xf30001c158c000706210001c153c000705550001c252c000704830001c01ac0007005f0001c11fc0007064f0001c11f4000706430001c1ae4000703970001c0d940007095b0001c185c000709950001c2564000706470001c181c0007063d0001c18d4000706290001c1894000706230001c05dc0007045f0001c1864000704630001c19b40007014b0001c0c3c000705fd0001c00540007000f0001c00fc00070003000bc03440075000f81878003e0012000f818f8003e01e6000f82b18003e0c42000f82a78003e0aaa000f84a58003e0906000f80358003e00be000f823f8003e0c9e000f823e8003e0c86000f835c8003e072e000f81b28003e12b6000f830b8003e132a000f84ac8003e0c8e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf82a78003e0bd2000f84568003e0aaa000f827d8003e0b52000f80058003e0636000f80028003e043a000f812d8003e047a000f81848003e09ee000f81908003e0bba000f82828003e0c26000f80228003e01a6000f81d88003e0656000f818f8003e0026000f81e88003e116e000f82da8003e0672000f82138003e100a08a28001c0c7c0007) (ReplayFast.packedGroup 0 0xf80358003e12b2000f80048003e0df6000f80018003e06fe000f800f8003e12b6))))
def a11 : List (Nat × Nat) := [(0,0x1a682200a3048013c06002f00c8048022004), (1,0x1c00a303000f8060011), (4,0x1c00b8051818007c030), (7,0x38014606001f00c0052020), (17,0xd340db05e028013a09a016807002200d)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x258362800960ba600258070800960a2e0025823580096110a0025845b8009605c2002582be800960a920025843e800960a8e002581a480096068e002582ab8009613320025831f8009602be002580dc8009603b6002580fe80096041a01e8800fc01ac003f0015000fc005c003f063d000fc181c003f0925000fc194c003f04d9000fc1554003f0003000fc1e2c003f04fb000fc002c003f054f000fc257c003f05ab000fc179c003f05f9000fc2324003f034b000fc252c003f0483000fc017c003f047f000fc010c003f07e3000fc1f84003f0327000fc1f1c003f064f000fc11f4003f0503000fc13fc003f0295000fc1604003f06c5000fc15fc003f0523000fc0cec003f046b000fc216c003f0655000fc1bc4003f057d000fc14f4003f053b000fc0d24003f02d9000fc0d14003f0999000fc056c003f01d9000fc07fc003f020b000fc1724003f091d03224005e01e60017827d8005e0c6a0017831b8005e0c52001783888005e0c4a00178311824ea002b0327000ac01ac002b00f3000ac153c002b0015000bc174c002f0017000fc004c003f0019000fc181c003f063d000fc18d4003f0637000fc1cbc0c1900198001800660f16001981a5800660016001982a7800660aaa001984a5800660906001980358006600be0019823f8006609f6001984928006612be00198021800660b56001982f3800660a4600198292800660de20019814682142002f0003000bc01ac002f054f000bc0054002f05d3000bc0a5c002f030f000bc0c9c002f000b000bc03cc002f04fd000bc1404002f0555000bc13ec002f04f9000bc13dc002f0017000cc1d5c0033072f000cc1c840033040d000cc0fdc00330219000cc003c00330881000cc15640033030d000cc1e3c00330523000cc0b1c003305fb000cc16ac0441001780358005e0a9e0017800a8005e0ba6001781938005e0006001780058005e0aaa001784a58005e09060017802f8005e08fe001783278005e08fa001783218005e01e60017827e8005e0a020017827d8005e0c6e0017831d8005e083a0017831e8005e0e52001783038005e07fa001784a78005e12be0017810c8005e0f1e001782d58005e0bc60017829181562002b00f3000ac0054002f0019000bc1074002f0017000fc2334003f072901fe40066002a001980018006605320019828280066064e001980058006600d60019827e800660aaa0019827d8006609fe001982a7800660eae001983908006612e2001981fb800660b560019846b800660426001982c0800660a2e0262800bc0054002f0003000bc0a64002f0505000bc0c9c002f000b000bc153c002f0555000bc252c002f0483000bc01ac002f005f000bc11fc002f0005000bc03cc002f04fb000bc18dc002f041d000bc18f4002f071f000bc181c002f03ed000bc2494002f095f000bc247c002f0043000bc16ac002f08d7000bc178c002f088d000bc0a34002f06c5000bc2214002f0547000bc0d440609001580018005605320015818780056064e00158005800560a9e001582aa800561296001582418005600d60015802f8005608fe001580798005609f6001583c580056002a001783908005e0c6e0017831e8005e0c0e001784928005e12be001780218005e0b56001782c08005e0a2e0017828c8005e108200178146808a2002b0003000ac1e2c002b0299000ac1414002b030f000ac002c002b054f000ac1554002b094b000ac120c002b006b000ac017c002b047f000ac13ec002b0009000ac18b4002b0635000ac18f4002b0607000ac2494002b095f000ac010c002b05ab000ac1604002b09a9000ac1464002b0841000ac0a3404510009827e8002609fe0009810980026059a02628001c153c000705550001c252c000704830001c01ac0007005f0001c11fc0007064f0001c11f4000706430001c03cc000705630001c18840007031f0001c1ae4000709590001c191c000706070001c18f4000706350001c002400070003000ac0c9c002b0757000ac1c44002b072f000ac1c84002b0461000ac0dfc002b0409000ac0fd4002b0013000ac174c002b0213000ac0b3412ad0013827e8004e0a020013810c8004e05aa05588007c08ac001f091f0007c08640ba5000980358002612b200098323800260c0e000982268002612b60009818f8002601e6000982b1800260c42000982a7800260aaa000984a58002609060009802f8002608fe000983278002608fa00098321800260d720009800580026000a0009827d8002609f2000983ac800260eb6000983ae800260ebe000981f3800260d76000982348002608860009821b800260bea000980048003e0b76000f84b28003e0492000f81758216a0013006b0004c0014001305030004c1404001302350004c09640013085b0004c0be40aad000380358000e12b2000384ad8000e0016000380028000e0aaa0003827d8000e0a9e0003800f8000e0636000382d48000e0012000381958000e0df6000380018003e06fe000f82f48003e043a000f84568003e04b6000f81848003e0626000f811e8003e008a000f81d88003e01a6000f80078004e07ea001383f78004e123e001382328004e0ba6001383258004e1242001380a38004e07a2001383b280162001f006b0007c256c001f05550007c13ec001f001f0007c16a4001f000b0007c0c6c001f00050007c000c001f037f0007c0874001f025b0007c0114001f00f90007c036c001f00090007c1bec001f054f0007c17a4001f08ad0007c08f4001f03b10007c08ac001f030b0007c0c24001f08e90007c0c5c001f09590007c191c001f06070007c252c001f06170007c0c7c001f00f30007c158c001f06210007c120c001f005f0007c11fc001f064f0007c11f4001f06430007c1ae4001f04f70007c0c84001f05dd0007c1414001f06130007c003c002707d30009c1d94002703d10009c2334002702470009c0914002704090009c1854002706110009c02a4002700f10009c02ec0027034f0009c0794002701910009c226c08d1) (ReplayFast.packedGroup 3 0x85d0006c0034004b01a5001d4007e0aaa001f82a98007e0aa2001f82a78007e0e6e001f83c28007e0f120870800ac01ac002b00f3000ac0054003f0017000fc18f4003f0607000fc2494003f0653000fc007c004b09870012c1d5c004b070901bc4007e0a9e001f80358007e0006001f800a8007e002e001f831e8007e0c0e001f84af8007e0bd6001f84928007e0ca6001f826c8007e0aaa001f827d8007e0b56001f84a58007e0906001f802f8007e08fe001f80218007e0fca001f83f08007e064e001f83e38007e0016001f83278007e08fa001f80028007e063e001f82818007e0a02001f82a98007e0696001f83c58007e0bce001f819f8007e0bf2001f84648007e003e00258324800960b02))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f70006c0e44001b05750006c13e4001b064f0006c11f4001b06430006c18ec001b06290006c1894001b06230006c2154001b05510006c154c001b01ed0006c19b4001b06530006c261c001b041b0006c182c001b08b30006c04e4001b04d90006c17e4001b08c90006c1b14001b07070006c0054001b06510006c1734001b017b0006c0e94001b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x95f0006c16ac001b054f0006c007c001b05e70006c17ac001b05810006c0384001b03c50006c1c3c001b094b0006c120c001b005f0006c11fc001b09250006c010c001b) (ReplayFast.packedGroup 0 0x6c03cc001b03790006c01ac001b00030006c002c001b05550006c13ec001b))))))
def a12 : List (Nat × Nat) := [(1,0x380146060), (4,0x3c41920b0054828c122028), (6,0x19cc1e00c805182400c002e), (7,0x1c80d406802c015a0a9050024411c010), (9,0x1e20cd05802b4146091), (10,0x28c0c0031), (11,0x310028c120031), (12,0x19cc1e20cd058028c122060), (15,0x8083c01c20a3)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47f000cc010c0033064f000cc11f400330005000cc0c7c00330503000cc140400330553000cc0064004305d30010c1924004308850010c145c004308b70010c1524004305470010c21f4004305570010c26640043063f0010c1e740043015f0010c06e4004301db0010c1c5c004302010010c0834004301e90010c0d1c004301930010c15f4004307db0010c1f7c06ed001982aa80066000600198006800660f160019827d800660016001982a7800660c7a001983038006612be00198035800660b56001982f3800660bf2001981a5800660bd6001982a8800660a0a00198291800660032002181718008605ca002183ee80086068a02ce800cc01ac00330003000cc002c00330555000cc13ec0033063d000cc181c0033095f000cc16ac0033054f000cc00340033078b000cc179c003305eb000cc1604003300e1000cc0064004303710010c1414004305cd0010c0dbc004307650010c2494004306530010c1364004305f90010c2324004307670010c1b140043046b0010c1fec0043094b0010c120c0043005f0010c11fc004300430010c1944004304a30010c182c004301ed0010c19b4004300f30010c0de40043014b0010c0cec004302a70010c14f40043057f0010c19540043071b0010c0054004300050010c0a34004302d90010c16e4004309990010c0dcc004307970010c056c004301d9041240066001a0019831e800660c0e001983ef80062001b05550006c000c001b006b0006c13ec001b063d0006c181c001b095f0006c16ac001b054f0006c17ac001b094b0006c120c001b005f0006c11fc001b09250006c010c001b000b0006c0014001b04f70006c007c001b05e70006c1604001b06c50006c17e4001b033b0006c1614001b03510006c00340043030f0010c0084004b05050012c1494004b05cd0012c0a9c004b053b0012c0c0c004b028d0012c08b4004b022b0012c0c24004b07e902ee40086061e0021803580086000600218005800860aaa0021827d8008612be002182d5800860a9e002182f3800860bd6002182c08008601c200218362800861296002182418008600be0021823f80086124a0021802180086000a0021827c800860ba600218442800860a32002182a3800860b5e0021814680086045a002181148008606160021810d81762001b006b0006c18f4001b06070006c2494001b06530006c1364001b05550006c000c001b001f0006c13ec001b000b0006c153c001b095f0006c16ac001b05e70006c17e4001b08c90006c17ac001b06c50006c11ac001b07070006c1604001b00e10006c261c001b094b0006c120c001b005f0006c11fc001b00430006c0054001b064f0006c11f4001b00050006c140c001b05010006c0034004301950010c0084004b03710012c1fec004b0025001cc1414007302a5001cc192400730885001cc0dbc0073012d001cc063400730549001cc151c00730767001cc1d94007301a1001cc155c007301b3001cc18fc0073075d03984009600d600258492800960ca60025827d800960016002582aa800960006002584af800960b56002582a7800960bd60025800f800960d8a00258235800960bce002582c08009601c2002581b8800960ff6002584a58009609060025802f8009608fe0025802180096130e0025800680096032a002582fc800960b0a002581a88009609b200258464800960e0e0025819d8009603da0025800a80096000a00258328800960b9a00258153800960b4a002580bd8009606de0025829e800960a760025842e800960ece002583b2800960606002580d9800960e6200258146800960eb2002582dc80dca0043054f0010c15540043094b0010c120c0043063d0010c181c0043095f0010c01ac0043005f0010c11fc004309250010c010c004306530010c261c004301950010c13ec0043000b0010c000c004305ab0010c17ac0043001f0010c1b14004305e70010c17e4004305850010c0d44004304d90010c23240043046b0010c1c1c004305810010c03840043033b0010c0cfc004301ed0010c0054004300050010c140c004304fd0010c1404004305530010c13e4004301390010c0084004b05050012c15fc004b05230012c1494004b06510012c1734004b02a70012c05ec004b053d0012c14ec004b085d0012c0c0c004b03070012c07e4004b028d0012c0d3c004b05b90012c0bec004b09370012c0cb4004b099d0012c09f4004b05590012c0cbc004b07bf0012c07a4004b01eb0012c063c004b01b701ff4008600d60021831e800860c0e00218492800860ca6002184c3800860a9e002182aa800861296002182418008612be0021802f8008608fe002180218008602720021801780086032a0021827d80086001600218001800860b56002182f580086003e00218362800860bce002182fc800860b0a002181a88008609b2002184648008608d600218383800860b0200218070800860676002180f6800860cda002182ba80086002a002183278008608fa00218321800860c7200218318800860c4e002180028008601e60021818f800860a0600218280800860aa6002182a88008609f20021827b800860ba60021832480086110a0021815280086094a0021845b80086031a002182a4800860a8e0021830580086098e002180d0800860aae0021818380086035e002180ea800860c7e002181a6800860eba00218465800860b7a002182f8800860cd60021805780086013200218275800860cea002180e4800860ece067a8006c01ac001b09250006c194c001b04fb0006c002c001b05550006c000c001b095f0006c16ac001b054f0006c17ac001b001f0006c1b14001b046b0006c179c001b05f90006c1c1c001b05810006c0384001b033f0006c261c001b094b0006c120c001b01ed0006c19b4001b005f0006c11fc001b00430006c0054001b00f30006c154c001b05510006c106c001b03790006c182c001b01390006c22cc001b03c50006c1c3c001b000d0010c1414004306490010c0634004300210012c233c1079) (ReplayFast.packedGroup 3 0x21800280086063e002182818008609fa00218280800860aa6002182e9800860c9200218442800860a2e0021845b800860a92002182a38008610fa002182ab8008613320021831f800860f3a002180af800860372002180ed800860e2e0021810080086041600218106800860ede002180f480086068e002180c9800860afa0021837d800860f7a002183ed8008604e203fe800cc01ac0033063d000cc181c00330925000cc194c003304d9000cc155400330003000cc00340033078b000cc13ec0033000b000cc153c0033095f000cc16ac003305e7000cc17e4003308c9000cc17ac003306c5000cc11ac0033071b000cc1604003300e1000cc0cfc0033034b000cc252c00330483000cc017c0033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x218492800860ca60021826c800860aaa0021800180086001a002183c58008609f600218005800860a9e002184af800860b56002182f3800860bf200218464800860bd6002183628008608d60021838d800860aba002182c08008601c20021819d80086067e002181a5800861296002182418008600be0021823f800860086002183278008608fa) (ReplayFast.packedGroup 0 0x8600d60021831e800860c0e))))
def a13 : List (Nat × Nat) := [(6,0x31083c0146060), (12,0x310828c0c0010), (16,0x3108330146060)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x501000cc155400330553000cc13ec003304f9000cc158c0033054f000cc0094003305d3000cc0064007b0021001ec17ac007b05ab001ec179c007b0581001ec1b14007b057f001ec0cfc007b05f9001ec148c007b0525001ec0ad4007b05cd001ec0cec007b0707001ec216c007b0585001ec1564007b067d001ec19e4007b0595001ec14f4007b053b001ec0d44007b060d001ec1d94007b0603001ec0c0c007b0307001ec1ffc007b028d001ec0d3c007b05b9001ec0bec007b0937001ec1b44007b032d001ec09f4007b0759001ec1efc007b060f001ec1dc4007b0041001ec1cc4007b00fb001ec03f4007b0057001ec207c007b0309001ec08a4127500258012800f6001a003d831a800f60c52003d8312800f601e6003d831b800f6002a003d8001800f60016003d8035800f6000a003d818f800f60a06003d8280800f60aaa003d82a8800f609f6003d82b1800f609fe003d827b800f60a9e003d8282800f60072003d8301800f60c0a003d82f5800f60b56003d8431800f60bce003d82c0800f60d8a003d842d800f6067e003d82fc800f6055e003d8152800f60a32003d819e800f60a92003d82a3800f60cfa003d833c800f612ae003d82ab800f60eca003d8393800f6008a003d801d800f60b1a003d82be800f610fe003d81a4800f6051a003d81a3800f60ab6003d8452800f60636003d83ac800f6118a003d801e8011e009e004783298011e11be0047836b8011e125e004782d08011e124a004782628011e008e0051803f801460c0e0051811c8014601ae00518308801460ad609648027c1364009f09990027c1e641191003d8079800f6001a003d831b800f60eb2003d831a800f60c52003d8312800f60ac6003d833e800f60eca003d800a800f600d6003d82a7800f60aaa003d84a5800f60906003d818f800f60e62003d807f800f603ea003d803f800f61162003d832b800f60cba003d8309800f608d6003d8304800f609a601e6801dc13ec0077000b001dc153c0077006b001dc000c007705eb001dc1554007705ab001dc1b140077000d001dc18d400770629001dc189400770563001dc216c007705e7001dc0abc0077067d001dc140c00770547001dc001400770501001dc152400770557001dc011400770727001dc1d9400770581001dc0cec007705f9001dc03cc00770637001dc00540077031f001dc161400770707001dc0d4400770307001dc16bc0077034d001dc0a34007708a5001dc1d6400770037001dc00ec007b0731001ec03fc007b003d0027c01fc009f017d0027c195c009f08c9026c401160ff6004583fe81122007b00ff001ec074c007b007f001ec0724007b0657001ec232409b1003b82aa800ee0a9e003b84c3800ee1132003b8238800ee0d82003b838b800ee00c60808801cc141400730003001cc002c0073006b001cc0d5c0073093f001cc143c0073050d04b9400960006002580058009600d6002582aa8009609f600258012800e60a2a0039828b800e60a22003982c0800e606ae003982d581812004b03450012c000c004b000b0012c01ac004b05550012c1544004b04fb0012c153c004b00190012c0b44004b00210012c16ac004b05f902f34008600d6002182a7800860ba60021800180086001600218302800860d8e002180108009606ae00258290816da0033006b000cc153c003305d3000cc000c0033000b000cc1554003304fb000cc0d2c00330295000cc0084003305ab000cc0064004b05e70012c0b64004b0523017140086000600218005800860c0a002183638008606ae0021829f800860a720580800cc000c00330295000cc0d2c0033000d000cc18d400330629000cc189400330623000cc00540033000b000cc01ac003304fd000cc140400330555000cc13ec00330563000cc153c003305ab000cc179c0033057f000cc148c00330525000cc0ad40033085b000cc1564003306f1000cc19f400330595000cc183400330603000cc20bc0033028d000cc21441275000d8001800360016000d82a7800360aaa000d84a5800360906000d80358003600be000d823f800360c9e000d823e80036000a000d82818003609fa000d8280800360aa6000d82a88003609f6000d827c8003609fe000d827b800360c7a000d830380036124a000d84af800360ca6000d8021800360bd6000d82d58003609b2000d8006800660696001983c5800660bce001982c0800660d8a001982fc800660676001980708006608d600198464800660e360019800c80086061e00218010800960a0a002582bf800960a46002582e680096054e0025832a800960a7a00258012800e60de2003982be800e6069200398146800e605b2003981a2800e60b72003984cc800e60ac200398167800e6126e003980ad800e60642003982ab800e60c7e0039845a800e604160039801c800ee04ce003b81848176a0073032b001cc1fc4007305c9032240096001600258035800960aaa002580018009609f60025831e800960c0e002584af800960b56002582a780096001a002583c5800960bce00258010800960a4600258282800960bf2002581a5800960bd6002582a8800960fba00258012800e605ca003981a280b3a004b006b0012c18f4004b06070012c2494004b06530012c1364004b05550012c000c004b000d0012c1e2c004b04fb0012c002c004b054f0012c257c004b05ab0012c179c004b05f90012c2324004b094b0012c120c004b005f0012c11fc004b064f0012c11f4004b05030012c0014004b05eb0012c1604004b00210012c1414004b05cd0012c0cec004b02a70012c14f4004b053b0012c1bec004b05890012c1914004b076b0012c1ef4004b057f0012c1954004b00190012c1b14004b046b0012c1c6c004b00e10012c010c004b00150012c1404004b05530012c13e4004b03490012c0a34004b02d90012c16e4004b09990012c1584004b09370012c056c004b079b0012c0764004b027f0012c07fc004b063f0012c081c004b07170012c1cc4004b070b0012c1c3c077d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5f9001dc17ac00770581001dc003400770635001dc18a400770625001dc158c0077085b001dc15fc0077003b001ec174c007b02a5033c400ee0676003b8001800ee003e003b800c800ee0df6003b8006800ee0c6a003b8035800ee09fa003b827f800ee062a003b8153800ee0a2e003b801c800ee0a32003b8301800ee0076003d8130818b2004b03510012c000c004b001f0012c0064004b00050012c1554004b05530012c13ec004b04f90012c14b4004b053b0012c24dc004b03070012c2674004b034f017d4007e0f16001e800cc003400330635000cc18a400330625000cc188c003300f3000cc18dc00330015000cc000c0033000b000cc01ac00330005000cc0c7c00330503000cc13f40033) (ReplayFast.packedGroup 2 0x25800180096003e002580058009600d600258002800960aaa0025827d800960a9e002582f5800960bce002582c0800960bf200258070800960b0a002581a8800960076002582ca800960a7a0025829d80096004a003d8301800f60606003d8146816e200770555001dc000c0077001f001dc13ec0077000b001dc153c0077006b001dc179c0077))))
def a14 : List (Nat × Nat) := [(6,0x1884146060), (12,0x8002c0146060), (15,0x4041c20a3), (16,0x1000670320146060), (18,0x1f80f006f033c146060), (28,0x1c70800324146060), (34,0xfc05d028c07a01d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3001dc260c00770171001dc082400770051001dc193c0077047d001dc194c007704d9001dc19c400770553001dc154400770715001dc00ec00c3063f0030c00f400c306f70030c266400c304d70030c070400c3075b0030c07fc00c301270030c13d40cd5003b8001800ee1306003b8263800ee0a9e003b82aa800ee1296003b8241800ee12fe003b82f6800ee0696003b8104800ee02de003b802f800ee08fe003b8327800ee08fa003b8321800ee0c72003b80f6800ee0cda003b8329800ee01e6003b83ae800ee00aa003b8315800ee0fb6003b802b800ee05b2003b801d8018605c6006182f780186007e0061816a801860c66006181668174a00af0003002bc1c5400af0999002bc076c03fd005583ae801560e5e005580548033200a700030029c153c00a705550029c252c00a704830029c14ac00a7005f0029c11fc00a700510029c15d400a706530029c11ac00a707170029c0cf400a705b10029c260c00a701ed0029c126c00a7064f0029c11f400a706430029c18e400a705ed0029c14b400a7034b0029c154400a704f70029c1f5c00a700630029c054c00a705710029c059c00a7016f0029c07dc00a701e90029c0d1c00a704e50029c0b8c00a702e50029c182c00a707ad0029c0c9c00a707db0029c1f7400a707df0029c014c00ab030d002ac049400ab028f002ac14440a15005380018014e0fae005380798014e00a6005581bc80156102a03fc8029c155400a7066d0029c03cc00a7031f0029c1d7400a7014b0029c15ac00a700cd0029c02a400a7062b0029c0ddc00a703dd0029c100400a7062f0029c189400a7081d04704014602560051809881af2009f07d70027c054c009f01e90027c07c400e90047801e8011e067a004782968011e05b2004782aa8011e0aa20047827d8011e09f20047827b8011e0a9e004782d78011e10fe004783d08011e0e6a0047843c8011e0bca004781558011e062e024c801ec0d44007b0739001ec0be40dd50039816c800e601e6003981e2800e60a9e003982aa800e6129600398241800e600be0039823f800e60c9e0039823e800e60c860039831c800e60c6200398313800e60cfe003982b1800e60cfa00398312800e60076003981ea800e60cda003981e9800e60c520039831a800e60c7a00398303800e6124a00398329800e60c16003980a5800e600060039819e800e60b62003984c1800e609b2003981ec800e60e2a003981c4800e606b6003980bb800e60a5a003981a8800e60696003981a1800e609fa0039827f800e60e2e003983ae800e6007a0039801c8011e0f3e004783de8011e0dd6004782f78011e05c6004781a78011e0a9a004781a28011e009e004780288011e0e62004780238014e0c66005380108014e04ce005381668014e07ae005381848014e0ca20053800c8014e027a005380988014e0d4201648028c0d1c00a3075d0028c1c5c00a306290028c18d400a3063d0028c181c00a300030028c1c5400a3064f0028c11f400a306430028c18e400a300f30028c040c00a301f50028c033400a301e90028c02a400a301510028c18ac00a302d503244013e0006004f837c8013e004a004f812e8199a007b00f3001ec0f14007b054f001ec1554007b094b001ec120c007b005f001ec11fc007b064f001ec11f4007b0643001ec18e4007b0631001ec189c007b067f001ec158c007b067d001ec1894007b003b001ec0f4c007b0629001ec18d4007b063d001ec181c007b0925001ec194c007b060b001ec0f54007b066d001ec0e24007b035b001ec0d34007b0003001ec1544007b032b001ec1bec007b05ef001ec0d14007b02f1001ec0bb4007b03d7001ec1fc4007b013d001ec0724007b03c1001ec0744007d0039816c800e601e6003981e2800e60a9e003982aa800e6129600398241800e600be0039823f800e60c9e0039823e800e60c860039831c800e60c6200398313800e60cfe003982b1800e60cfa00398312800e60076003981e9800e60c520039831a800e60c7a00398303800e6124a00398329800e60c160039826c800e60712003981ea800e606b600398001800e6007a003981e0800e6008e0039801c8013e0df2004f84c08013e0cce004f83ef8013e0e6a07048023c1c94008f07230023c1914008f02e90464400f6069a003d816c800f60aaa003d82a8800f60a9e003d83ee800f60042003d8382800f60e8202ec801dc153c00770555001dc252c00770483001dc017c0077047f001dc193c0077047d001dc190c00770639001dc13ec00770327001dc1cbc00770721001dc1c44007705ef001dc18ac00770633001dc24ec007702cd001dc004c0ba5003983ae800e60c520039831a800e60aaa00398336800e60c860039831c800e601e60039818f800e60e6200398081800e60ad60039801f800e60c8a00398319800e60e82003983ee81c12004b00030012c1be4004b09810012c08740ccd002183ee80086059605ee800fc18f4003f0611000fc1904003f0635000fc18dc003f060f000fc0374003f062d000fc023c003f06db03064006600be0019823f80066124a0019832880066020e05b0800ac1544002b04f7000ac04340a15000d80798003609f2000d827b80036061a02228005c145c0017033b0005c14ec001702ef01544001606960005819f8001605720005815d800160a46000582a38001605c6000583d0816ba000705550001c13ec000705630001c153c000700050001c01ac0007000b0001c000c001b00150006c003400330635000cc18a400330625000cc188c0033001f000cc0064004300210012c17ac004b05ab0012c179c004b05810012c1b14004b00e10012c00940073067d001cc1f6c007307df001cc18340073093b001cc00e400770603001dc20bc00770351001dc0b64007706eb001dc16b40605003982aa800e6000600398035800e609f600398010800e60b56003982a7800e60bd60039800f800e60016003981ab800e60b2a0039847c8216a004300030010c007c004306050010c00e40041) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf3001dc158c007703c5001dc19f4007703d3001dc19fc00770625001dc182c00770177001dc18a40077014b001dc18d400770061001dc18ac00770887001dc11ac0077003b0031c1ccc00c707870031c1bdc00c709990031c06e407ad006182aa801860a9e006184a5801860906006180f6801860cda006180a580186000600618296801860cba006184c18018602de006184bf8018600be0061823f801860c9e0061823e801860ca6006180798018600aa0061831f80186007a006184cc801860f2a08c6801dc18a400770635001dc15540077054f001dc252c00770483001dc07b40077066d001dc052c0077052d001dc1974007704c7001dc25fc0077005f001dc11fc00770575001dc05dc0077) (ReplayFast.packedGroup 2 0x1dc000c0077054f001dc15540077094b001dc120c0077052d001dc197400770983001dc131c00770209001dc25fc0077005f001dc11fc00770575001dc193c0077047d001dc190c00770639001dc18c400770627001dc07b400770653001dc136400770671001dc19b40077))))
def a15 : List (Nat × Nat) := [(1,0x146060), (2,0x4001fe0fc07883b81c00de06e83501a009c), (5,0xf707483801b20d4), (6,0x51827812008f), (10,0x1ac0cf064031c14604f), (12,0x1bb8ce60d4064016809e047), (15,0xc900ba05b02d015c0ac05401e807800e), (16,0x8003e41e20ee072035019e0a9), (18,0x1748b520cf051827011e021), (28,0x8003fc1f80f707883781b60d4068033c1460a004e013c07601c), (29,0x1b14ce616107883781b60cf051827009e01c), (30,0x1fe0f106f036c19e0bb), (35,0x4001fe0fa07883781b80db06a033c14609c), (39,0x3f013808003e81e80d806101e0074034014), (40,0x69c33981840a204f), (41,0xd8a67308003f01e20ee06f036c19e0ca051826810007a02780ec03a01b), (42,0x4b815c06e01d80bc05a00e), (43,0x6ed0bf03f814607d037017807c03b), (48,0x71736298842c20f106f036c19e0a302780bc05a00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8780018021e01e60087818f8021e0a5a0087819c8021e046a008782a28021e04660087832a8021e116e008783228021e0cf6008780a48021e119a008780458021e0ebe008780478021e0ec2008783158021e0c7e008783958021e0152008780678021e1022008783568021e06a6008783ca8021e069e00878183822fa0107002f0041c162c0107057b0041c00dc010705910041c0c34010700030041c03cc0107054f0041c15540107094b0041c120c0107031f0041c13ec0107097b0041c01f4010706070041c18f4010706350041c18a4010706250041c188c010701770041c24ec0107049b0041c1274010704c10041c131c010707af0041c0204010706090041c23dc010700830043c14b4010f09510043c0494010f05e90043c021c012f0505004bc184c012f08b7004bc2334012f060d004bc1cbc012f008b004bc1844012f084b004bc1d74012f00a9004bc03e4012f00cf004bc0234012f08ff004bc08d4012f0641004bc023c012f038d0048c1fa4123d008d83d7802360c7a008d831a802360f42008d83d280236123e008d832080236011e062c8045c1554011704fb0045c1d2c0117024504344021e09f60087803e8021e0c0e0087831e8021e0c6a008783148021e0c4a008783118021e1276008782a78021e0aaa008784a58021e0906008780408021e0a5a008784a88021e0bd2008784bd8021e0ae6008783428021e0982008783048021e0f5e0087846f8021e093a0087824c8021e092e008781868021e00060087818f8021e0a06008782808021e0ac6008782e98021e066a008780438022e0e96008b84348022e11fe008b84b08022e048a008b829e8022e046a008b81198022e0cfa008b83208022e0cf2008b82f08022e0fae008b83af8022e11fa008b83b68022e0d02008b83478022e00b6008b83418022e0d1a008b80758022e02d2008b830f8022e0d16008b80748022e124e008b83448022e018e008b80648022e130e008b83ef81a1a010f054f0043c1554010f094b0043c120c010f00810043c174c010f04fb0043c18f4010f06350043c18a4010f06250043c188c010f093b0043c14b4010f09510043c17a4010f07af0043c126c010f04f90043c13dc010f00870045c21a4011708ff0045c092c011702330045c160c011702170045c1fa40117022d0045c0c240bb9008382a78020e0aaa008384a58020e0906008380408020e11be008381cc8020e0c16008382668020e0cda0083827d8020e0c7a0083831a8020e0c52008383128020e0c460083849d8020e0f5e008382638020e093a0083824d8020e0996008382b18020e09ee0083842d8020e0106008b82828022e0d8e008b82f28022e0bd2008b80428022e010e008b84348022e0a92008b81238022e0cfa008b80448022e0c1a008b83f38022e0432022a8044c1844011307fd0044c000c011307d70044c153c011305550044c252c011304830044c0204011305e90044c0cd4011308df0044c12740113049b0044c1cbc0113084b0044c03d4011301b10044c17440113030b0044c2144011302850044c261c011303470044c1e9c0341008783088021e09f60087831e8021e0c6a008783148021e0c4a008783118021e1276008782a78021e0aaa008784a58021e0906008780408021e0bd20087824e8021e0936008780018021e0ac6008783cf8021e0f42008784a78021e1242008781158021e1096008783958021e0cfa008781858021e01ea008783eb81742010b074b02f94020e10b60083827d8020e0c7a0083831a8020e0c52008383128020e0c460083849d8020e0f5e008380018020e063e008382aa8020e0aa6008382a88020e0a9e008382e98020e0c260083845b8020e11b6008384368020e119a008381238020e0c0a008383358020e0c1a008381ab8020e0316008383978020e0a26008382868020e01c6008381148020e04ba008383ef8020e133e0083815e8020e130e008384b78020e1096008380d880682010304c70040c132c010305290040c14ac0cb1007d8240801f608fe007d8492801f60a12007d8283801f60c92007d824f8194200eb04cb003ac131c0b61006b8329801ae0aa6006b82a8801ae0aca006b82aa801ae0a9e006b84a5801ae0906006b80f6801ae0ce2006b8104801ae0006006b837b801ae1332006b83ad801ae0f2a006b80ff801ae00c6006b8235801ae110e006b81a6801ae12fe006b802f801ae08fe006b8327801ae08fa006b8321801ae0c72006b8318801ae0c4e006b8336801ae02de006b827d801ae09f2006b827b801ae00ea006b832e801ae0b62006b8265801ae116a006b80f0801ae0cd6006b8277801ae112e006b80e1801ae1192006b8035801f60e5e007d8463801f61126007d8186801f60b22007d801b801f6006a007d8017801f602ee007d833b801f60c46007d83a9801f60fbe007d8312801f60cce007d82c1801f60c52007d82d4801f60ba6007d831a801f60502007d8150801f60c8a007d811a80a6a00eb0653003ac154c00eb0551003ac159400eb0555003ac153c00eb094b003ac120c00eb01ed003ac19c400eb0209003ac000c00eb06f7003ac266400eb075b003ac1e5400eb01ff003ac018c00eb046b003ac1edc00eb0887003ac1e0c00eb034f003ac0d3400eb097f003ac017c00eb047f003ac193c00eb047d003ac190c00eb0639003ac18c400eb0627003ac19b400eb06e3003ac05bc00eb04fb003ac13e400eb04f7003ac0ce400eb04c3003ac131c00eb01c1003ac06e400eb01c5003ac216c00eb066b003ac232400eb02b3003ac078c00eb02ff003ac0b4c00eb05d3003ac01ac00eb08c7003ac166400eb0591003ac00cc00eb0035003ac00bc00eb0177003ac19dc00eb0623003ac1f7c00eb0667003ac21e400eb05a9003ac091c00eb02870155401ae0a06006b827f801ae0802006b8201801ae0e9e006b83f6809d200c705550031c153c00c7094b0031c120c00c701ed0031c19b400c705530031c154400c701d90031c075c00c705b10031c07040cd5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5f004dc11fc0137064f004dc11f401370037004dc190c01370639004dc18c401370667004dc0c340137057b004dc1b4c0137058b004dc00bc01370033004dc258c0137011b004dc13dc013704fb004dc00d4013704f9004dc189c01370677004dc021c013707a5004dc191401370653004dc136401370735004dc22fc0137063d004dc181c01370505004dc1924013701ed004dc19c401370003004dc0c7c0137067f004dc22c4013701c5043b4021e0a9e008782aa8021e1296008782418021e12fe0087802f8021e08fe008783278021e08fa008783218021e0c72008783118021e0c4a008782f48021e0c62008783338021e0f5e008780488021e0c66008783148021e0c6a0087831e8021e0c0e008782828021e0c92008783138021e0006008781a18021e09f60087827c8021e10d20087847f8021e0626008780438026e10b6009b832e8026e048e009b833f8026e0fae009b804b8026e0612009b81088026e0cf6009b809f8026e11da009b83938026e02d20058804bc1ebc012f08ad004bc08b4012f07e7004bc0c2c0bb10087827d8021e0aaa008783118021e0a9e008784a58021e0906008784bf8021e00be0087823f8021e0c9e0087823e8021e0c860087831c8021e0c62008783338021e0f5e008784348021e062e0087847f8021e0c4a008782f48021e0122008783198021e0e42008783148021e0c6a0087831e8021e0c0e008782828021e0c92008782d48021e0c4e008783298021e09b2) (ReplayFast.packedGroup 1 0x4dc16440137054f004dc15540137094b004dc120c01370083004dc01d401370177004dc188c01370625004dc18a401370635004dc25fc0137))))
def a16 : List (Nat × Nat) := [(49,0x1c5cd8a0a303f81f40f6077), (53,0x38b9b142c20fe078833c14609d037017809e02f), (58,0x1bb8d8a013), (62,0xd88673), (64,0x1bb81aa013), (65,0x6c4051813c05e00f), (66,0xf206b035019e0bb050027c11c01e), (67,0x1b14b020cf06482f814609104701b80bc05002500bc03c010), (68,0x324037019e0cd06502e81460a004882380dc05001780b403a013), (69,0xd406782ec1460a004f827411c01e), (70,0x648068032417e09f048823805e027), (72,0x1a00c9054828012208e), (75,0x1a00cf066027c1380910470228110010), (77,0x1920a304e013c05e00f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63d004ec181c013b0651004ec04ec013b05b1004ec05341085008780018021e0fae0087818c8021e0a9e008782aa8021e1296008782418021e0ac6008783148021e0c1a008783128021e0ffe0087833c8021e00e6008784958021e029a05b0801bc000c006f0653001bc261c006f0135001bc1e9c006f0195001bc1554006f054f001bc252c006f0483001bc07b4006f066d001bc1364006f064f001bc11f4006f0643001bc18e4006f01a1001bc2174006f05c7001bc182c006f00370043c2614010f06510043c18d4010f0607031e4020e0006008383eb8020e0686008382a78020e0aaa008384a58020e0906008384728020e02ca008384c1816c2006f0003001bc1e9c006f0553001bc1544006f0173001bc19ac006f0035001bc05fc0c5d003583ff800d6015a003580c2800d60176003580d680682006701350019c1e9c006703430019c067c006701b50019c1a8c0067012300b2400be1202002f80bf800be034e019e8008c000c0023054f0008c15540023094b0008c120c002304fb0008c13e4002304f70008c0c34002305910008c00dc002300330008c00d40023002f0008c020c002306530008c25fc002300750008c017c002309630008c05dc0023047f0008c04940023011b0008c188c0023064f0008c18940023047d0008c18a4002306430008c18d4002306390008c18f4002306310008c181c002306270008c199c002306770008c17a4002300870008c19440023009b0008c19fc002307d70008c02740023067b0008c0514002300a30008c18cc002300110052c1774014b00e30052c22b4014b08ff0052c1f7c014b03130052c261c014b09010052c05fc0d3d00a380018028e0b2200a382a78028e0aaa00a384a58028e090600a380418028e00ea00a380bb8028e0c4600a383128028e0c5200a3831a8028e0c7a00a383038028e12fe00a3802f8028e08fe00a380438028e0ca200a383278028e08fa00a383218028e0c7200a383188028e0c4e00a3804e8028e0cf600a380a28028e061a00a3801b8028e005e00a380198028e12c600a383338028e09ee00a3827d8028e006a00a3827c8028e0cee00a3804d8028e0cfe00a383eb8028e0bd200a383d78028e023600a380928028e0ca600a3826c8028e0af600a3827e8028e09fe00a381908028e0fd200a384568028e001e00a381848028e0c5600a383978028e0ffe00a38051802960dfa00a58198802960e6a00a583d28029604ca00a5845f802960c8a00a581a2802960f2a00a583b6802960d3607308051c0c24014707e90051c0c84014700030051c18f4014706070051c153c014705550051c252c014704830051c25fc0147005f0051c11fc014706510051c05140147064f0051c11f4014705030051c13f4014704fb0051c13fc014708ff0051c0c4c014700a30052c1914014b02350052c1fc4014b065d0052c0994014b02750052c0d14014b034d03554028e062600a381848028e000600a383eb8028e068600a382a78028e0aaa00a384a58028e090600a381948028e0eda00a382c38028e00b200a3832a8028e02d208e4804ec00cc013b0591004ec153c013b0555004ec252c013b0483004ec020c013b0075004ec258c013b097f004ec13dc013b04fb004ec00bc013b0035004ec13e4013b005f004ec11fc013b064f004ec11f4013b0643004ec18e4013b0631004ec189c013b0677004ec17a4013b0177004ec188c013b0037004ec199c013b0625004ec0274014706330051c083c014707e90456402760006009d82a7802760aaa009d84a5802760906009d80418027612fe009d802f8027608fe009d83278027608fa009d8321802760c72009d8318802760c4e009d82c88027600ea009d80bb80276061a009d801b80276005e009d80198027612c6009d8311802760cce009d827b8027609f6009d801a8027609f2009d833b80276010e009d804d802760cfe009d83eb802760ba6009d82f4802760f5e009d8312802760c52009d831a802760ca6009d826c802760b16009d8079802760e42009d804e8028e066200a383d08028e0e6a00a383d28028e0e9600a381158028e117e00a383228028e0c7e00a3810c8028e0f2a00a383fe8028e0c5600a3805482042013b0721004ec000c013b054f004ec1554013b094b004ec120c013b0083004ec25fc013b005f004ec11fc013b064f004ec11f4013b0643004ec18e4013b0631004ec189c013b0591004ec01d4013b0177004ec0c34013b0037004ec00bc013b0033004ec258c013b0623004ec199c013b04f7004ec13ec013b0035004ec13e4013b0677004ec021c013b009b004ec19fc013b07d7004ec1894013b0629004ec18d4013b063d004ec181c013b0651004ec17a4013b07af004ec16a4013b011b004ec194c013b04d9004ec15ec013b0343004ec21a4013b08ff004ec08cc013b0231004ec216c013b065d004ec0214013b0015004ec1914013b054b004ec04ec013b063f004ec1d7c013b0725004ec0a3c013b07fd004ec23d4013b08f3004ec261c013b0795004ec0b64117d009b82a78026e0ba6009b82f48026e0f5e009b82aa8026e09f6009b827b8026e0b06009b810b8026e0f42009b83f48026e045a009b84348026e11fe009b81848026e048e009b82ee8026e0466085a8043c00cc010f05910043c153c010f05550043c252c010f04830043c020c010f00750043c258c010f097f0043c13dc010f04fb0043c00bc010f00350043c13e4010f005f0043c11fc010f064f0043c11f4010f06430043c18e4010f06310043c189c010f06770043c17a4010f01770043c188c010f00370043c199c010f07af0043c1894010f06290043c18d4010f011b0043c194c010f04d90043c162c010f06d30043c15ec010f030d0043c000c010f00f30043c0244010f06330043c1c84010f0087004dc0cc401370735004dc1e940137074b004dc038c013708bf004dc19140137063f004dc084401370795004dc19ec01370761004dc026c013b08cd004ec18ac013b072b004ec02a41021) (ReplayFast.packedGroup 3 0x7a1001bc0c6c006f0003001bc153c006f0555001bc252c006f0483001bc0c7c006f04fb001bc13e4006f0563001bc0c64006f07d7001bc025c006f0505001bc1424006f005f001bc21a4006f08ff001bc11fc006f0317001bc0c4c006f0037002dc01f400b70607002dc18f400b70635002dc18a400b7062d002dc183400b70625002dc1ffc00b70679002dc1c9c00b70087002dc01dc00b7007b002dc016c013b04cf004ec182411f9008783de8021e0df6008782818021e09fa008781888021e0082008781398183a006f0003001bc1f5c006f054f001bc1554006f094b001bc120c006f0653001bc261c006f07a7001bc04d4006f00370043c06a4010f01b50043c020c010f0087004ec18d4013b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x317003dc091c00f7024f003dc111c00f708f7003dc184c00f70615003dc015400f7010f003dc055400f70149003dc05bc00f706ad003dc1bcc00f7034f003dc0bfc0cbd005b82a98016e0aa2005b80ca8016e0332005b80cd8016e11720668801bc0c3c006f021d001bc1ebc006f022d001bc0c2c006f07e7001bc1fa4006f07df001bc0c9c006f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3003dc03cc00f70553003dc154400f705b3003dc155400f704fb003dc114c00f70987003dc114400f7046d003dc19cc00f70869003dc022c00f70653003dc182400f7) (ReplayFast.packedGroup 0 0x3dc016c00f7031b003dc004400f7))))))
def a17 : List (Nat × Nat) := [(8,0x51813c05e00f), (23,0x7802000e206e02c01400920300148080032016), (25,0xf006783200e206e03401840b004f02480c0040008), (26,0x7802b010007103701ac0a003001780b403a00c), (27,0x34019e0b1051827c130091044013c05e01d), (45,0xf005181bc09e02f), (61,0x2000f0076033c1980be05e028c14009f04e823811a07002780bc05a020), (65,0x362858014608002c014009e01d), (67,0xc400b10518074032015), (77,0x1a80cf064028c13e09d048823803c010)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d8001801760f4e005d83ab801760f5e005d8079801760a06005d82808017609f2005d804e801760c22005d83a58017600ba0087842d8021e0d8e008781248021e0a0a008782898021e04fa008784948243200bb00f3002ec1d5c00bb0003002ec1e9c00bb009d002ec184400bb074b002ec18f400bb0635002ec18a400bb0625002ec158c00bb0573002ec150c00bb0541002ec16ec00bb0965002ec091400bb075f002ec023c00bb067d002ec17c400bb07ff002ec040c0e6100378008800de000600378079800de0ac600378193800de0fbe003783f4800de0fce0037802d800de006e005d83028017612be005d81ab801760ad2005d82cf801760c0e005d84a0801760c7a005d831a801760c52005d8316801760c1a005d8312801760cf2005d83b0801760e4e005d802e8021e0f4e0087804e8021e0c22008784cf8021e133a0087842d8021e048a008782a18021e0a820087833e8021e12ca008783ff8021e0ebe008780478021e0e6200878081817c200bb0367002ec114400bb097104b3400de0fbe0037802d800de0fce003783f4800de064e003783d0800de0f220037837d800de0f5e00378008800de000600378079800de0aa6003782a8800de0b660037818f800de0aaa0037827d800de09ee003782a7800de043a0037801b801760612005d82ee801760a0a005d8283801760a36005d828c8017611fe005d818980176010e005d84c38017607ee005d82288017608da005d833980176081a005d81da801760ca6005d8393801760ec2005d803e801760c12005d8303801760c26005d802e8024e00aa0093804e8024e01a60093838e8024e12de0093802c8024e0c360093809f8024e05ea0093817382372010f054f0043c1554010f094b0043c120c010f07e90043c13dc010f03090043c1774010f05070043c017c010f047f0043c13ec010f07a10043c0874010f08ff0043c1ebc010f031b0043c21a4010f05050043c1f7c010f005b0043c1f9c010f03270043c0044010f00030043c0c7c010f01350043c01ec010f005d0043c181c010f007d0043c1924010f06530043c07b4010f04a50043c182c010f00870049c0eac012700850049c09140127033904584021e00060087809a8021e0f4e0087810e8021e0fd2008783ef8021e064e008783d78021e06360087818f8021e0aaa008782a78021e0ec2008780528021e11620087819c8021e1256008780428021e036a0087804f80fc200bb0313002ec1e8400bb04fb002ec155400bb031b002ec21a400bb0327002ec000c00bb0563002ec18f400bb0611002ec18d400bb0085002ec091400bb0629002ec18b400bb0235002ec189400bb0641002ec19e400bb067d002ec1d7c00bb008f002ec1c9400bb0761002ec021c00bb05f1002ec034c00b9007b8001801ee0f4e007b8079801ee0ac6007b83ae801ee00f6009383038024e0c7a0093831a8024e0c52009383168024e0c1a009383128024e00aa009383958024e0cf2009380818024e0ec20093839381cc200f7075d003dc000c00f707a7003dc153c00f70555003dc252c00f70483003dc13dc00f70309003dc177400f70507003dc017c00f7047f003dc141400f700f3003dc154c00f70551003dc01f400f70649003dc194c00f701ed003dc129400f708cb003dc19b400f7060b003dc19ac00f7007b0049c02a40127019102de401ee0006007b83d3801ee0a9e007b82aa801ee1296007b8241801ee09ee007b8184801ee0bba007b8283801ee00be007b823f801ee0c9e007b823e801ee0c86007b831c801ee0746007b8317801ee0e4e007b804f801ee02ea007b8049801ee035600a0801bc0874006f07df001bc016c006f07e7001bc1fa4006f0327001bc1e84006f07af001bc0c6c006f030f001bc0044006f0003001bc153c006f0555001bc252c006f0483001bc13ec006f022d001bc0c2c006f0037003dc01ec014f06350053c18f4014f06070053c01f4014f06530053c25fc014f01ed0053c261c014f005f0053c21a4014f08ff0053c1e9c014f01350053c11fc014f03130053c193c014f047d0053c190c014f06390053c029c015f063f0057c02b4015f03c30057c102c015f03a30057c18bc015f02170057c091c015f060b0057c1d84015f06490057c027c015f01b504a3402b60eba00ad82a7802b60aaa00ad84a5802b6090600ad803e802b612fe00ad802f802b608fe00ad8001802b60ca600ad84c3802b60f4e00ad80f6802b60cda00ad8079802b60aa600ad82a8802b600aa00ad8054802b60e5600ad82de802b601b600ad80d7802b60b8200ad80c8802b6030a00ad80cf802b60c1600ad835e802b602e6066a8053c153c014f05550053c252c014f04830053c01f4014f097f0053c017c014f047f0053c000c014f06530053c261c014f07a70053c1e84014f04fb0053c0c6c014f08690053c0c9c014f07910053c267c014f00850053c0914014f06550053c0e7c014f03c10053c22bc014f07610053c1af4014f01450017401ee043a007b83ef801ee00b6007b83f3801ee0fd2007b8193801ee0f7a007b83d0801ee0f22007b83d7801ee0022007b8001801ee01e6007b82a9801ee0ac6007b82a7801ee0c52007b8316801ee0c1a007b8312801ee0cf2007b833e801ee0ec2007b8393801ee042e007b82c7801ee00f600a783d38029e013a00a780528029e0aee00a7812281102014b021d0052c0c9c014b07a10052c1ebc014b031b0052c0c3c014b00030052c153c014b05550052c252c014b04830052c13ec014b005f0052c21a4014b008b0052c026c014b047f0052c091c014b06110052c0ccc014b085b0052c181c014b03390052c2494014b06bd0052c16c4014b015504d04028e000600a3809a8028e0f4e00a3818d8028e0a9e00a382aa8028e129600a382418028e02de00a380d78028e125600a380d08028e033e00a384998028e032200a380bf8028e08fe00a383248028e0c9a00a383038028e0a0e00a3804581842013b075d004ec0154013b072b004ec040c0e61) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5d84af8017606ae005d81aa801760ace005d82cf801760c0e005d84a0801760216005d831e801760c6a005d8314801760c4a005d8311801760cf2005d83b08017600ba00778316801de12ba007782e9801de0d8e00778296801de0ae6007782a1801de0a82007784a8801de12ca007783af801de0eda00778043801de013a00778308801de104e0077818b801de048a0077833e801de0ffe00778398801de01fa00778081801de036600778066801de034200778055801de016e0077833a801de091200768043c1834010f094f0043c1e7c010f095502dd401760006005d83b08017612be005d8303801760c7a005d831a801760c0a005d81ab801761282005d83d3801760eae005d83d7801760636005d818f801760e4e005d802e8021e0c1a008784668021e116e008783008021e010e009382968024e0ae6009382a18024e127e009384a78024e0f3e009384aa816ea010f095f0043c181c010f063d0043c18d4010f06290043c1894010f05630043c1834010f08cd0043c19f4010f06230043c1814010f03570043c2504010f030f0043c000c010f03430043c153c010f05550043c252c010f04830043c0c7c010f065d0043c195c010f06c70043c24bc010f05a10043c1824010f05130043c182c010f04d50043c1344010f04bf0043c1304010f04cf0043c22ac010f066d0043c058c010f030b0043c05bc010f016b0043c00fc010f07c30038401760c0a005d81ab801761282005d84af801760c0e) (ReplayFast.packedGroup 1 0x5d800180176026a005d83d3801760eae005d802d80176006e005d83d7801760636005d80088017601e6005d827d8017609f2005d82b18017609ee005d82a7801760c0a))))
def a18 : List (Nat × Nat) := [(27,0x6802c414609f04c024409e02f), (46,0x1e00d0067028c13e09804881c409e02f), (61,0xf005602a014609804481c40dc05001d80c005e00e), (78,0x15c08003700ec07003001780b404000e), (81,0x12f078033c1980a3050027c13a08e03881b809e03a01800b4052019), (86,0x19cc1e00a3037014007603001780b401c00c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7781a9801de0f2a0077838a801de10fa047a802ec159c00bb0605002ec000c00bb013f002ec260c00bb0761002ec0d0c00bb04f7002ec184400bb0449002ec181c00bb0715002ec014400bb0649002ec23cc00bb03310477401360c52004d8312801360ac6004d830680136119a004d833e801360cf2004d801b80136063e004d8281801360a02004d8197801360ffa004d83ba801360ff6004d84a7801361002004d80268017600ba00778443801de08d60077822b801de089200778329801de0c12007783a5801de04fa00778309801de04920077845b801de09860614802ec153c00bb05d3002ec1ebc00bb031b002ec0c7c00bb0555002ec261c00bb0451002ec25c400bb0447002ec194c00bb0609002ec087400bb0085002ec184c00bb0339045b401360f5e004d818d801360a9e004d82aa801361296004d824180136063e004d81a58013600ba004d803980136009a0077810e801de010a0077832e801de11b60077821f801de0c120612802cc0cbc00b30347002cc02d400b3055f0306401360f5e004d802e80136043a004d818780136006e004d8456801360612004d80398013600ee004d803e801360c0e004d8001801360ec2004d809a801360f4e004d83ab8013600b6004d800880136027e004d84958013602de004d80b480136036a004d80cf80136068a004d8043801360c82004d83b680136009a00588043c0c3c010f08ad0043c0c24010f04fd0043c13fc010f04f70043c1e94010f00830043c141c010f05dd0043c0c84010f07f101324020e0c7a0083831a8020e0006008383b08020e061e008384568020e06120083810e8020e0f5e0083818d8020e01e6008382aa8020e09f6008382a78020e010a0083847f8020e0c22008381898020e00aa0083802c8020e0c1a008383938020e001e062c803bc000c00ef0761003bc04d400ef07a7003bc1d5c00ef031b003bc004400ef054f003bc155400ef094b003bc120c00ef0503003bc13ec00ef04ff003bc13dc00ef0653003bc25fc00ef065d003bc136400ef05a9003bc260c00ef013f003bc24ac00ef0169003bc06d400ef05c7003bc182c00ef08c1003bc1cd400ef025b003bc0c4c00ef08a3003bc016400ef0329003bc0cac00ef0767003bc09d400ef02e90464401ce061e0073801b801ce00ba00738456801ce0612007383d7801ce043a00738115801ce00060073809a801ce0f4e007383ab801ce00b600738008801ce0a9e007382aa801ce129600738241801ce0a520073819c801ce00be0073823f801ce010e00738189801ce046a00738039801de00ee008383b08020e0106008f83038023e00fa008f82d88023e02aa008f84d08023e0c92008f835e8023e0432008f803d81002010700030041c1d84010707a70041c1d5c0107030f0041c13f4010705010041c158c0107054f0041c18f4010706410041c18d40107075f0041c1db4010706290041c1834010706250041c23340107000f0041c19f40107062d0041c023c010705f10041c040c010701af0041c2244010701a10041c1ee4010703470135401de063e007782b1801de0a9e0077833c801de074600778312801de119a0077810c801de0c5200778458801de0c6a00778324801de0c0e063c8039c00dc00e7005b0039c017400e700870039c08d400e703130039c153c00e705550039c252c00e704830039c14a400e7005f0039c11fc00e7064f0039c11f400e703390039c1ebc00e7030f0039c087400e7022b0039c0c2c00e708ad0039c0c2400e700030039c04d400e707a70039c1d5c00e7031b0039c004400e7031f0039c13ec00e700770039c18d400e7063d0039c191400e706070039c01f400e700ad0039c16c400e7063f0039c055400e7074b0039c022c00e708690039c22c400e703170039c1af400e7007b0039c0e7c00e707d70039c1ffc00e7014d0039c1b9c00e7016b0039401ee0686007b83b0801ee0eda007b80a2801ee02ca007b80b48016200ef0323003bc00dc00ef005b003bc017400ef0087003bc08d400ef0313003bc01dc00f70573003dc0ce400f70529003dc1ebc00f7030f003dc087400f7022b003dc0c2c00f708ad003dc0c2400f70003003dc04d400f707a7003dc1d5c00f7031b003dc004400f700f3003dc0c7c00f70555003dc154c00f70551003dc13ec00f704f9003dc158c00f7054f003dc18a400f70625003dc188c00f70679003dc1d8400f7007b0041c22c40107067d0041c1764010707ff0041c00d40107051f0041c0a3c010702df0041c1cd4010708690041c0c5c010700830049c181c012706410049c1d7c0127076d0049c024c012b010303984020e0006008383b08020e0a9e008382aa8020e1296008382418020e0a520083802f8020e08fe0083819c8020e00fa0083835e8020e0b62008380a28020e029a008380418025602d600728049c1ffc012700f30049c1554012705530049c1544012704fb0049c13e4012704f70049c153c012700cd0049c17c4012700ab0049c024c012b0641004ac0d84012b0439004ac0e54012b043d004ac181c012b0675004ac19b4012b007d004ac0264012b066b004ac182c0ca5009380018024e0ec20093827d8024e09f20093827b8024e0eda0093804a8024e10ce009383988024e0cea0093807d8203200f70563003dc18a400f70625003dc19e400f70323003dc00dc00f7005b003dc017400f70087003dc08d400f70529003dc0c3c00f708ad003dc087400f70003003dc04d400f70757003dc1ebc00f7031b003dc004400f70583003dc022c00f7009b003dc024400f7062d003dc01ec012704330049c028c0127075f0049c023c0be10087803b8021e0ae6008782968021e0a520087810e8021e0f5e008781878021e01e6008782aa8021e0aa6008782a88021e09f60087827c8021e11fe0087839a8021e02020087816f8021e0b06008781478021e0efa051c803bc15cc00ef052d003bc14a400ef021d003bc1ebc00ef031b003bc0c3c00ef0865003bc150c00ef0961003bc026c0201) (ReplayFast.packedGroup 4 0xef03af003bc000c00ef0857003bc260c00ef0459003bc1c5400ef0151003bc15c400ef01f7003bc153c00ef0555003bc252c00ef0483003bc25fc00ef007d003bc181c00ef063d003bc18d400ef0629003bc189400ef0623003bc001c00ef04d9003bc131400ef0671003bc19b400ef04a5003bc182c00ef0529003bc141c00ef06c7003bc020400ef0801003bc0d8c00ef00f3003bc105c00ef0535003bc14cc00ef0509003bc14bc00ef0553003bc154400ef04fb003bc13e400ef04f7003bc1a9c00ef01e7003bc1b7400ef06d3003bc047400ef0113003bc048400ef0111003bc06dc00ef0675003bc21ac00ef066b003bc232400ef0453003bc21cc00ef0099003bc1fac00ef02f7003bc0bcc00ef0579003bc090400ef034d003bc0d1400ef0313003bc0c240d61005d8098801760956005d81aa8180a009b030f0026c00dc009b05670026c1814009b08ad0026c0874009b00030026c158c009b06290026c1894009b06790026c04fc009b09830026c0ce4009b060d0026c221c009b08cd0026c013400bb0761002ec1ebc00bb031b002ec004400bb0343002ec153c00bb0555002ec252c00bb0483002ec017c00bb05d3002ec216c00bb0085002ec003c00bb047f002ec146c00bb062d002ec1c8400bb0727002ec017400ef075d003bc01dc010707310041c23cc010700fb0041c040c010706bf0041c0144010705f10041c181c0107008d0041401de0006007782a9801de0a9e))
def a19 : List (Nat × Nat) := [(38,0xbf00f106a03401980a304f826012207002b813c05e02c), (44,0xbf00b005181b407a02b), (46,0x1840a2049), (57,0x1e00d7068028c13e09804881c409e02f), (59,0x7e03541460a0036014009a03c010007403000c), (61,0x13008003081780a004901b806402c008)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x66d000ec000c003b0983000ec13ec003b04f9000ec13dc003b04bb000ec0074008306750020c23c4008309130020c180c008300110020c052c024d001b80018006e10ae001b84c18006e08b2001b838a8006e02a2001b82b88006e02e2001b82a78006e0aaa001b84a58006e0906001b84bf8006e00fa001b83038006e0c7a001b831a8006e0c52001b83128006e0c46001b82628006e0cda001b80038006e094a001b83058006e0102001b81b18006e01e6001b820b8006e09f6001b827c8006e09ee001b80208006e0976001b800d801c60cea00718478801c6122600718301801c60022007180a58049a008303190020c000c008308570020c260c008304590020c1c54008301510020c15c4008302090020c020c0083016b0020c2004008300710020c010400ef03af003bc1ec400ed0083822c8020e0a9e008382aa8020e1296008382418020e12fe0083803e8020e0c0e0083831e8020e0c6a0083842b8020e098a008380038020e09b2008382948020e0a0e008383638020e0aa60083837a8020e01060087837081832010705290041c141c010706c70041c0a4c0107018d0041c215c010704c50041c153c010705550041c252c010704830041c25fc0107007d0041c181c0107063d0041c18d4010700070041c1364010708750041c0d1c010700030041c260c010700f30041c105c010704fd0041c1404010707e70041c2114010707b90041c1104010702e30041c1d74010703490041c0b6400ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b80038006e094a001b83058006e0102001b84008006e06c6001b80798006e082e001b82818006e0a02001b82b18006e0106001b80f38006e03d2001b81a78006e00360041833e80106109200418466801060e5e0041800e80106109e0041805c8010601760041806f80106015200418398801060c2200418198809ea003b0555000ec1314003b) (ReplayFast.packedGroup 1 0x6e0aaa001b84a58006e0906001b84bf8006e00fa001b83038006e0c7a001b831a8006e0c52001b83128006e0c46))))
def a20 : List (Nat × Nat) := [(13,0x2fc17c0a705002580fc072035414609104001f40b80570280134078020), (14,0x38b960029c0a302b814009a02f016804801a004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1242 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1242 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1242 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1242 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1242 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1242 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1242 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1242 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1242 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1242 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1242 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1242 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1242 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1242 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1242 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1242 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1242 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1242 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1242 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1242 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1242 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1242 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1242 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1242 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1242 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1242 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1242 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1242 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1242 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1242 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1242 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1242 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1242 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1242 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1242 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1242 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1242 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1242 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1242 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1242 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1242 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1242 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1242 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1242 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1242 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1242 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1242 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1242 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1242 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1242 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1242 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1242 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1242 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1242 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1242 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1242 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1242 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1242 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1242 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1242 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1242 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1242 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1242 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1242 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1242 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1242 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1242 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1242 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1242 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1242 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1242 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1242 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1242 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1242 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1242 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1242 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1242 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1242 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 35, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1242 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<5027) : outRef i%2≠0 → outRef i/2<1242 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he39_59 : i<3776
    · by_cases he39_49 : i<3136
      · by_cases he39_44 : i<2816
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
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
      · by_cases he49_54 : i<3456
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
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
        · by_cases he54_56 : i<3584
          · by_cases he54_55 : i<3520
            · have h := routePg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
          · by_cases he56_57 : i<3648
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
    · by_cases he59_69 : i<4416
      · by_cases he59_64 : i<4096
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
      · by_cases he69_74 : i<4736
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
        · by_cases he74_76 : i<4864
          · by_cases he74_75 : i<4800
            · have h := routePg74 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
            · have h := routePg75 ⟨i-4800,by omega⟩
              rw [show 4800+(i-4800)=i by omega] at h
              exact h
          · by_cases he76_77 : i<4928
            · have h := routePg76 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<5027 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<5027 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<5027 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<5027 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<5027 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<5027 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<5027 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<5027 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<5027 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<5027 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<5027 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<5027 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<5027 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<5027 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<5027 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<5027 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<5027 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<5027 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<5027 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 26, newAt (1216+i.val)<5027 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1242) : newAt i<5027 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
