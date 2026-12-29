import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x6f41be07041e1078079f1eec7b606247b50198f9c3e3cf800b742de0bc42e50b7c5183e38f7f09b85a80ad01ee08e45a908d8235169c5a61694f7e06d41b606dc517146417c145451405e019f06801a209481ad0d3422b0d1434400782b50ab42ab085821308401d60754163057415c else 0x2a08fd23eb8f880ce833e28b0a2a29b4a240d58a270d4c24b29b0a6728b41940640a1b3f44fc73e1cfd03f18fac3e1858d2048596165058e16ac5aa141451d3e107a424e8fc33ee0fa93e7cf830c543210c6cfa83e78f820a287960a2c2940a342901e888270adc82809088262094f81) else (if page < 3 then 0x2fc89423ff0ff63facfe63f88fd43f28fbf3ec0fa43e28921246091d24688f723e0ada2418ad9210c88821f488722188052028a5e2020fea3f4cfaf3e247011c2c7081c106cc2b206c82b2c6d71b24acd2b28f9b3dec5d6175c61e186c61a2d845842964582295843c10ecabf10d8438 else (if page < 4 then 0x3510d431fc8cf133b869b1a605f017bc5a23500d3d34f0d3b1598dd933a4ce8374cdc60f883eb3414d3134bcd2a349cd24348c1f93359004400d0023ffcff73fb8fe93f5cfcd3eccfa63e34a07280ca0228050013f589e927a09d6276cb662768b652da0c0440009972650b48263cb4a else 0x9301ea066ccbc32e8cb932a0c963250ec53b1cec63b2cece3d1cc8b3220c843ab8f373a9cc48305ce8b3a28f2739e4f123d9cbfb2edcbb62ed4e163854e142d74df137bcf312bf4afe36bcdad3c64d812bbcae82baca7b353ceff28e49ca25f497f252c9523a808d821b8868351cd45))) else (if page < 7 then (if page < 6 then 0xf683d70f1c3bf0ec43a50e1037d0db413504c412f04a413a04dc13304c01230488120049410a03b80e703600c50290ee12868ccb3314cb33260c773174c213040c052fd0bdf2f10b792da8b5a2d38b0d28449f827749a724f8931242088b20c07c21c686d918805b214904430d642bf else 0x5f416f059015f03880ab024c09008bc17605940e102a809140d103340bcc9a31f4c7a2e8cba02ca0b26270c9c126f89b326b0979258494923048bf22b08a522648921fa07e61f507cb1a2c68819d866c198465d194c5de17485d017345c516e04e013784db12f04b4126048a11ec3dc) else (if page < 8 then 0x34c8d3034a4d263488cea3370cdf24f4c65318882b20bca7620b8c0220b4c002ff87c11efcbed1e08c032fb85b116c0b6416bcb6229c4b60148c52028c85212d04b232c644c81318b4213142bd0aec1e907a0a5a294c127046810e2a2410d29544ad11c046208a4217084820e063c17f else (if page < 9 then 0xcb4a54293c6b607f40c702d4d8b0254ebb0d6012c3b3c0d338c8e9a034435705140a604c87050064a310694e9805102533148eb32b00dbe3d68ad82b248653d609e33cf4f2f3da0e443d5cf553d4cf563d50f523d00ddf3770eed3bb0ddd3cc8f33359cd663c40a643c44efb3520d3f else 0x40a48e640a07f5409d0254090cc7325d023408101c405d016404d011404100e403100a40190053238bbc2ef4000255487240a801b0098f172af0a4629100052cc0db908302992790e3d19a431f109c43037d09fa00b8d8a0c80d7600c0e340118ac43d70ac52cd4ace3b6c049105c167)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x206881b206481820708172050815142c2a2082820105641570554b052854a14277ca0b27bc99c26649252088b842e0c7b31e68c0d30387101c3c70e30704f306c834214b05f317d456915ac35e1180c23317cc5e3180be32f24bfc2fa0c7f31f0cc132c50362cf4b5e40c8a432930983 else 0x3a1cf773de0ec03d34e203dc06ed21ec87410b087a220887815dc8001ffc80132c8bc0315842e10a041a3ae8e363a706ae0a48c3b17d8cb609686fc2bc02e02204abe0d54be52b80633311c02331042e60a3cbc62ea8ac3193cc4e07e844c1cd805b002045e117445301ec015002c816) else (if page < 13 then 0x26789f03830e9d39d4e763838e783af8de43794d923670e3538dcc582ef8c553878e1d38e0e9e3b409d22620c901b00bc138ece9f3b44ee03d28f4b3db8f4c3dbca6f256c879183057815e49841af057a15b857223a48ea23b46ba23a0e0b3834d97381cea93a18e1f379ce0a386cda0 else (if page < 14 then 0x1be826732b44103a980710c74b7b0c882c71bb0b7d28406a109400530b30db033282cb182492008640fa0ca40a935b8da31b5811f1a648d60bbc953181861027d499d269886f3948de8395ce583dd8da23690929249c93036a0e5639d05f81c4c7151c64e53369ce841af4a0f1c5892a else 0xbcc21e1604d030bec9e210786d3060c19505dc15b1ac803b1ba8d9624b4cf83280caf0bc02fa2f38c9b1c98c332b7487c1be02ff0bf890d012c5f93c6c6ab1a4857102206912ae404723c460f09e09e6280031e3a24d382a0cc4d3d0cc40329c2ed2458bec0c387d11cf0050354880d))) else (if page < 18 then (if page < 16 then 0x2198df21c78c590ed48c71b60cc332901fc02b4c8c0fd41ac0fd86b02544ccc271848c192caf2274c8f43140e7c00a45f1128c1df1a888111bf44e31640a6e17f42ca0bd4883219c5891054d8c1be4e1c0c1428135b43283b082ea34546cd31ac3030be4f223554d9a39849f940d4ba6 else (if page < 17 then 0xcf0a041390ca51b3cb6b1a8c2803b28181285c01a1b08ae237d404106700cb0cb060803346fe23cc2d52aecd7d1c00631361c6a801786240fb8d851cf4d883c9012b33448232080cd21ec0f4e3338ebd10482970c68d1b087025835c8a6b0d1c3313a34a0d26806c4354c6d2315cc5b else 0x3b702253d64dc330f8418086814239c4652275064e3088a781ca8d902920b0f18bce13199069e2f2841130f4c3811108e5255073e1fd096026089d040c46322c4866034b0db736fcdc00518f1a3c20f1836b8e052dbcdc10cdc3300c0032510f8d540bb09eb30fceb603c02383af06c7)) else (if page < 19 then 0x3c587f0018c8b62ce86e1328c6a90ca8422016488a36c405521cc86b21b0d020bd044b2c300601adcb0b1af848d1cec6ca1c8811e08c4061248c34f0b889fd2cf0c8d15d06d03130c202c1c729164cb5b347cd192ae86a532647030fa80943124b2a0b00c460c58d730a146290b84cc9 else (if page < 20 then 0x26b80f203241b0045c1400ff40a81c7cd49050425e0ff86e3067419e04f833203d809823fc27203a41a306901a803d02911b901c01a5c0c804fcce00328cfe0380d9b2eb411d1a74e09050cbac2eac0f336640b603306a40338d950a383230d20de02c287201ca0c5c21dc2ae3478d7f else 0x10391ae413c06c40e818c00f504f40dc0cbc0db03780b903dc0ba)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3fe4c1e3fe4d5f1bbcceb3fe4bf008746043fe4ff9181c0320fc4ff93fe46a335ac6643fe4ff901d00d41a08e421bfc6f33fe468b3960ff926c8d0b3fe412134f41da38a458a048c12404f4ff93fe4bf60ab471221406af340841b1c44ff93fe4ff900000e303480c40aac0c8215401c else 0x3fe4ff93fe4ff93fe4c1a22140183fe4c4e3fe4686193cff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff913ecff92d584712670ff93fe46f73fe40e43fe4d1a0f40ff93770ff9377cff909cc6a811c8cf40f240513fe469218086f43fe4ff93fe42df07209c83fe4c4b3fe4ff93fe46f9) else (if page < 3 then 0x3fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe42d53fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff91a28c5c3fe4ff93fe4ff93fe4ff9 else (if page < 4 then 0x3fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff90b58ff93fe4ff93fe4ff93fe4ff93fe4ff92f84ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff90b20ff93fe4ff9 else 0x3fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff9))) else (if page < 7 then (if page < 6 then 0x3fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff9 else 0x3fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff9) else (if page < 8 then 0x3fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff9 else (if page < 9 then 0x3fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff9 else 0x3fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff9)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x3fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff9 else 0x3fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff9) else (if page < 13 then 0x3fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff9 else (if page < 14 then 0x3fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff9 else 0x3fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff9))) else (if page < 18 then (if page < 16 then 0x3fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff9 else (if page < 17 then 0x3fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff9 else 0x3fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff9)) else (if page < 19 then 0x3fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff9 else (if page < 20 then 0x3fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff9 else 0x37e4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff93fe4ff9)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x2500a801c00c00520260120022500a803400c00520260120022500a803400e00600290130023480a404a009e4052025004e9014809c04b9c06e02f013e701780a404f780a404e007dc05e029013c9014806401a00a004a02200247c23b1f08cc7c2231e04f00f804001f00d005801d1e04f017804001f00d005801d1e04f017807c02000f806801d1e04f017807c02000f805801d1e04f017807c01f00d005801d7c03e01b00bc742331d088c7013803c01000740340140065d01e80740377403a01b006c6813405a01d00700360120055b01d806c0176c07601f00ddb00f806c017d807c03600bb603b00e806ed807c03a01bec03e01d00dc642231804c00e004001900b00500111804c016004001900b00500111804c016007002000c80500116407201900bd701b807c02f5c03e017003d700f806402fb807c032017f806402e007880140060020008803801800888024006002000880380180088802400a003000880380180088802400a0030010004401c00c8802400a0030010004401c0089e02f00f803e7807c01e00b9e02f008803e7807c02200f86023009801c00800340140049a02d00e8036680b402200db403a011006cd01680340176807401a00bb402200d005c9014804401324032011004c9014802400f48044012007c8044012007,0xf1a0eb60e520dee0dc00d930d650d370d090cdc0caf0c4b0c350c1f0c090ba50b410add0a790a1509e709d109bb0957092908fb08970869083b080d07e007b207840757074106dd0679061505e705b9058b055d0530050404a0043c03d80374031002e202b40286025801f401c60198016b013d011000e300b500870059002c0000) else (0x71028813c09b4f097d3c23f4f088d380dc05e028013c09404600753819c06e02f014009e04a0076781bc09e047cf02f813c08f9e05f027812f3c09e04b023e7814409e00fcf028813c08f4409e047007eb027812c017ac0b604f025eb02781340979e0c7027811f1c09e047003cf024811c00f5c09e049023d0425f41096d042233b097cec25b3b08fcec2233a05d00f807803b01900a80353a05d01e807c03c01d80c80553a05d01e807c03c01d80c80353a05d01e807c03c01d80a80353a05d01e807803b01900a8035ec07602b00dfa03b015806e6c0b603b00e006e032013005bb80dc04e0179a8447a80d4066025ec06e035019cbc25b2f094cbc23f2f08ecbc2232e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d2d08fcb423b2d088cb015803c01800b40540240064b015806c01e00c005a02a0124b015806c01800b40540240064b015806c01e00c005a02a0064b015806c01e00b40540240064b015806c01e00c005a0240066d01e80b404bb407a02d015da02b0128037580ec05e02bd602d015802f580ec05a02bd602f01680ae52111,0xd3b0d0d0cf70ce10ccb0c670c030bd40ba50b760b470b180ae90abb0a8d0a5f0a310a0209d309a509770961094b0935091f090908f308dd0879081507b1074d06e906bb068e062a05fc05e605b8058b0575055f05490533051d04b9045503f103db03c503af034b02e70283021f01bb0157012900fb00ce00a00072004400160000)) else (if page < 3 then (0xfe07903b819ee80f403e01d40e406402a00d2e2161b8853ee2141b884eee2137b884bee212db884a6e211fb88476e2111b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030de06702780bf781ac09e02ffe06f035813ff81c40de02fe206f035813ed80ec03e01b40d406402600b3e81c40da02dda06b02680b7e81b40d602de206d03580b7881a4092029f207103480a7c81c40d2049e206903380a6c2141b084bec211fb08446c00e003081780b80580280082c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280083f817c09e01ffe05f02b813ef816c09e01ffe05f02d813ff81840be01fc205f027807ff81840be04fc205f02d813eba11bae8436b80dc03001740b40540260072b80dc03e01740b40540260073e81840ba01dfa05d02d8077081740b601dfa06102e816fc81840b2019f206102c8127081640ae019c205902b81278814409e011c20510278047881840a204fa204f02480468813c09a011,0xc700c420bde0bc80bb20b9c0b860b700b5a0b440b2e0b180b020aec0a880a2409c0095c092e090008d208a40876081207e407b60788075a072c06fe06d006a2068c06760660064a05e60582051e04ba048c045e0430040203d403a60378034a0334031e02ba0256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (if page < 4 then (0x1d60ad055822eec15a0ab045f402e01600a905302900516e0af053821ebc1520a7043ef02f814009f04d023803dbc0be050027c12c08e00f6e02f014009d04d0230039b80bc050027412808c00e6d02e813809b0490228035b60bb04d822eec13e09b045ed827413608bbb04e826c117b00b8050026412c08800c6b82dc13e097d704f825c10f6e09f04b821f5c13e09904bda8274132095b0050024411c08c0440043401600a00488238118010b104882341135e09f047822ebc12208f045e682b411a08bad04e82341175a091046822e7412208d045e502a813408e046022c01532091044821efe17dbf85e6fe171bf8586fe14fbf8506fe13bbf84befe12dbf847efe11dbf8446fc0fe04001fc0f407603700fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafc0fe03f81e80ec06e02f00fafa171be84bef80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3d81ac0b603bfe07b03580eff81ec0d605bfa07b03580efe81ec0d605bfe07d03d816ff81f40f606bbc85c6f00f804001e40ec07403400e2f00f804001e40ec06802c00e3f81dc0ce057fe07903b80dff81e40ee057,0xd6d0d3e0d0f0cb90c8a0c5b0c050baf0b590b030aad0a7e0a4f0a2009f1099b096c093d090e08df08b0085a080407d507a607770748071906ea06bb066506360620060a05f405de05c805b2059c05860570055a0544052e04ca04660402039e03880372030e02aa027c024e022001f201c401960168015200ee008a005c002e0000) else (0x11600b89004c3801e000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fd0007e83d01d80dc05e01f3f81f80fb07903a817407afc07d83c81d40da05d01ebec1d60db05dff83ec1b60bbfd07d836c177fa0fb07582effc1fa0fb05dff83f41f60db8003e41ec0f407403600f10007c83d81e80e805c01e2000f907a03a01b00b803c7f83dc1ae0b7ff07c83dc1affa0f907a82d6000f107703b01d00b00387f03bc1d40e606702b80ddfe0ef06782bfc41de0cf057ff83c41de0cfed075833415be20ed0758337f41e20ed075fd03b81d80eb06502a80d50007083781b80d80500182000e106f03701a00a00304001c20de06c0340140060fd070837413bfa0dd06d8277841ba0db04efd03781b80db06502680b5f20e106c8267841b20d704cfc83841b20d7e006883381980c80480143c01a20ce0660320120050f1068833c123c20d10678247c41c20d1067f703781a00cf065031811dbe0d1067813f4419e0c7027e8833c19604fec06e034019a0ca04601336c19e0cb045ed833c19a0cbd7063821c08ff40be05e02ec15409a01d5f02e016e0b2053025806dec0be05c02dc14c09601b5e02e016a0b20520250069e80bc05c02d41640a401a5d82dc16a0b3ee05f02c015e0aa04700bbb01780b005682a814802cec05e02c015a0a404600b3ac1760ab045dd82bc15608b,0xfc10fac0f970f820f2b0ed40e7d0e260dd00d7a0d4b0d1c0ced0cbe0c8f0c600c090bb20b5b0b2c0afd0ace0a770a2109f209c3099409650936090708b1085a080307ac077d074e071f06c9069a066b063c05e6059005610532050304ad047e044f042003ca039b036c033d02e70291023b01e5018f0160010a00b4005e002f0000)))) else (if page < 7 then (if page < 6 then (0x1f80e504801f0021f00e504801e0021ca0e00480180021ca09002a80439417409001d00439415c09001700439413c09000f00439413809000e0043941200130087f03f00fc07c002ff03e00fc078002ff01f80e6005fe07801f80e0005fe07281f800bf80e503e0017e01ca078002f281cc00bfc0e003f018000bf80e003e018000be00e0038018000bca0e003000179417403a002f282b0058005e505400a000bca09e00f00179413801c002f28240020005e3831b8e046808207fc0fffa07dfb03dfb81dfc40e3de06fed036f581af9c0cfca065e1030ee81776c0b7b2059d702be88146fc07f7a03dbb01ddc80e6cc06762031af017d680b6ac0574e027a1010cf807e7403b3601b9700bc880463c01f1a00d,0x89d0861082507e907ba077e0742070606ca069b065f062305f405b80589055a052b050904cd04910455042603f703c80399036a033b030c02f602e002ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x13805c00f3803c00f1c012007b802400f28016a005d002c8016600b9801ec00f180166005b002f16381f02377eb034eff03f01ca07e03e7f03e01ca07e03c7e03e01ca07c03c7f03941c007e0307e03941c007c0307f03940fc055fc07281f00abfc0e505d01f8075f80e505d01f0075f00e505d01e0075ca0e005d0180075ca0ba02a80ebf01ca0b603e00db941740b601d00dbf81ca0b403f00d3f81ca0ae03f00bbf01ca0ae03e00bb941c00ae03000bb9415c0550177282e815c03a0177282d815c0360177f039415007e0147e039415007c0147282e815003a0147282b815002e0147f039413c07e00f7e039413c07c00f72838013c06000f7282780aa01ee505d027807401ee505b027806c01ee5057027805c01ee507002700c001ce505d027007401ce505b027006c01ce5057027005c01ce5054027005001ce504f027003c01cfe07281f8027f80e503e004fe01ca078009f282e8074013e505b00d8027ca0a8014004f9413c01e009f28270038013fe07282400fc010,0xbd50bb50b950b740b550b420b300b1f0b0e0afc0aea0ad90ac60ab40aa30a8b0a730a5b0a1f09e309a7096b092f090008d108950859081d07e107b20776073a06fe06c20686064a061b05df05a30567052b04ef04b30477043b03ff03d003940358031c02e002a40268022c01f001b401850156012700f800c9009a006b003c0000)) else (if page < 8 then (0x2ac11e08b9b047822eac11a08b9b046822e3c11a08ba704b821e9c1120878b043f3019fb039f7039eb02580afd81ac057ec0d604bde06b015fb03781af681ac057ec0da06bde06d035f7033809f4819c04fdc0d2067d6023e606bd6067f605b00ddf02d806fd817c0b7740b601bf605d02ddd02d812ef81740b7dc0ae017ae04700bf702b811ec815c02fdc0b2057ea055ba055b6013ae013b6057aa013ba04d006cd02580374812401364092009d2059024e9028812728016a801668016a813648016a81273009ec0277009ec01e00b9600d005ec01a00bf006802e3809c00f1c02e007,0x71e06fc06da06b80696067406520630061b060705f305df05be059d057c055b053a051904f804d704b6049504740460044c0438041703f603d503b40393037203510330030f02ee02cd02ac029802840270025c02480234021301f201d101b0018f016e015a01460132011e010a00f600e300d100bf00a0007f0060004200210000) else (if page < 9 then (0x25c0ae033811c07c030017803b88144093c702781278c12e03701ac05e02d00fd602280d804a01e00c005a02a00d003801800bba009c00e0016e80260030005df067823fc00bfc0fb075035c175bc09e00fe820f207801c000b0007e83e81e80ec05e71c13c04f00f0016000e106f03601a00a08003c41d80e806802c36c19e09e027007800b7c09e00fd38673002f002000c205e02e01400600200088016000e506c02e00f0005b002000c205e02c01400415500140060026702b811e2009002780c00400110060023c41dc0e506802c34e039400b1002800c00400110070033c01ca0708003e41ca0e106b82e34e03940c2051027f283841be0cf0496c4072f1c0ce04fe3815c09f7e01ca0bc058022c059a70ce60e5be03f010007d03d01c40b604d01e7f03f01f60f2075036bf81f00f707903981adf60ed075f28297d41cbda0e5e9072f98397ac1cbce0e5fb06e836fdc1ae097d7063825fdc1ae0c7df06b831f641ae097f706c835f6c1afda0cd046ee833411bda0dd066f5036819c0cc065812b9419bca0c9cb055822eac13608b,0xc8e0c2a0c090be60b8f0af80ac60a940a720a610a250a0409c5097b093e08f408aa08610840081b079e075406fd06cb06aa0646060a05e5058e056c052204e304a7048f046c044903fd03d80367031e02d502b3029e02890274025f024a0235022001fe01dc01ba0198017601540132011d00fb00d900b7006e0059004400220000) else (0x648310e2005700bb1017e6fc02a00517e0ba36a0b03698aff35c2000809ae0fa03d4d6257cac242c84224c48206c46205c0a1f1f4437be786efbd0d4f741a6e98325bf05ab7d0b4fb583e00f1c08dda0e00306ef07001832402e8075880168034bf00ac016672324d54043001800955011400a00271819dc602769a02601234e0394098048c805402601200440120050018009b141fc0f203f01900b40568003e41e40e407083781ba0cf050024b7012807c03001780b403400e006002e5807b03580f006002d0065f01f808003e81e80aa03cac0540296000f2070837019e0a004901c00c004f00f4b80fe04f01f00c005e02a0075801c008003081780b804f0100046e008003f81c40d004f0180047ac1b60be05e02ec15409abf02000fe07302780faaa04400a0030016808003201100700134419e08ff005702000e206e036014007c03001780a801dbc0be050027c12c08eaa8110048014006002d014808002200e0024001e20e106e035c14155009e0110078013398330190071028813f9f03a81cda701ca071028813f771b140b4056de05f027c001fe0fa077037817d55009e02f007801220050027813406002d010007c023100480140060029010004401c007,0xe230e0b0de60dce0da90d910d790d610d3c0d170cff0ce70ccf0cb70c9f0c870c700c590c420c2b0c140bfd0be60bc10b8f0b6a0b450b200afb0ae30ab10a7f0a690a530a2e09fc098d093408b6083a07e3078c076a06df067b060a05a6055005060486046403cd038402f702ad026e022201fd01be018c016b012100e200710000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x17107501e80dc06c03581280557d07501e80dc06c03581280556107501e80dc06c03581280553b07501e80dc06c03581280557f07501e80dc06c03581280552f07501e80dc06c03581280551107501e80dc06c03581280551f07501e80dc06c03581280551f06b01d80bc05802b811802d7106601b00b8050026812801971045012805401a007003001711045012805401a007003001771043011804c016007002000f2f043011804c016007002000f1f043011804c016007002000f1208160d002840c1f0832818c04a02340a1ef832818c04a0237bc39f05f02f007c03cf8874a0be01f7c03a305e00f3a41bd82e0071cf0dd4170038dd869a0b00186f435105500aa4311241bc05e90844706f017b50193829804da90ca414802495c48507601b24383b00d9940bfc140020c985fa0a00106482fb05000826b12b41dc06ebf85aa09400a5a808e044003801169023801d6a013809800e0062d415fc13801cb4c09c00e5a82bf8260031698130018afc09204800480215f8aaa09200976a39f83c81e007203876a3a083c80e5da0e7e0f203974307901cba11c5c1d40e6035019ba11c0c1d40e40350193a01c5c1d406ae80717073019bb483f81f007e03c76907e03e00f8078ed60fe03f76b07e01f39f1c5f771b141ac056ddc6c506d016b761b1739833019004c02469c339832009192016c036,0xfad0f490ee50e810e1d0db90d550cf10c8d0c290bc50b610afd0a990a3509d1099f0953090708bc088b085a082907f807c7079607640732070106d0069e06790648061705e605b405830545052104e204b0048b0459043403f503c303770345031302ee02a20256022401f201b30174014f012a011200e000ae0096005700250000) else (0xff05f82be020ff07cc041fe0fdff05f82ee020ff070ff82fc13f0107f83c68008001f00f00700300107d01e80b7101780b710168047d01d80b6e00f004001f40e206e02800b7880c405bc80a4033c80dc053c80d4053e40720298103f81f6040fa0618103e81c710178047080840230807c0230105cdc8286e41638404201fac03601700a004d02500f006002d0150033c41dc0ec070833c1600708f02780bc05b02780bc04001f00eff83e81e20de06782f80fd700b604f01e00bc04001f00e80380196004001840b805b028013c041c7067813ee8047813c05e01100800340160075c00e206e03601a00a002dbe051027cf025803fa01c5c0d406680039419e0b0038013ee8027804401e8003b81ca0b00387203201680a804c024008803e01700900280090007283401600708f017807c02000f805801d2c03580f006002d0120033a11c0c1c806a0330192000fd07903901c20de0680280124060de051027f7037817c0b0057828013e08e017007a000ee07283400e1b60cf055027c11808b0057203501980c805a02b0150044012b681c80d4066032008b901900b405602a01300900120027202d01580a8022009002800c004bd81c80b405602a004aea07202d01580a80128681c80b405602a004a4a06402a0130090004ae808802400a00300121a022009002800c0049683a80f406e03601ac09402a,0xfcc0faa0f870f640f420f1f0efd0eda0e830e620e420e220e020d9e0d7d0d5d0d3d0d1d0cfc0cda0cb80c960c760c550c350c1f0c0a0bf50bd40b4a0af40a830a2d09b1094d092a08b70860083f081e07ec07a207700733069d0660060905b2056604e804c7044a040d03b7034802fe028f022001d6018c014200f800ae00640000)) else (if page < 13 then (0x1f80e7f01ede82d413b7a0b1bd05a82b6f41760adfd05e8277f417a0adfd05e82ee8413a099a104f826684132091a104f8246c41437a0a18103f81c6040e20618103c81c6fc16e09fbf057827efc1437e0b1bf05eff01f80eff80fc06f0207f03cff01f807e040fe061808286020b18082f6020bf8083c41c30107c8386020f9078c041fa0e18083f41e39e0cb027812ef80fc04001f40f407903600d7d01a80b7d01a8077901a8067901b8067c80e406ff80dc03fe40720198403a0198403e019fc06e02ffc07602ffe03f017fe02f00ff101880bef415a09dbd05d82768413a091a104f8276fc1760b7bf05d82befc17609fe105082678414209de1050827f84142091,0x81d080a07f707d507c0079e077c075a0738071606f406d206b0068e067906640642062005fe05dc05ba05a50590057b055a0539051704f604d404be04a80492047c04590436041303f003cd039e033a031a02fa02da02ba0299027902580238021801f801d801b70197017601540132011000ee00cc00aa00880066004400220000) else (if page < 14 then (0x5800e206102e016c0a004f0104400a004f017808002200cfd07d03d01d80dc03e4001fc0f2050013c06002d00e8046000fd07c83b01b80b5aa812e037013c07603001780b40092e03f81b806002f013003afc0fe03f81cc0dc05e9701fc0dc03001780a801d1e03f813c03e01a008803bf810007f03d01b80bc03e01e00e0060020bf03f80fe07a03b01b80bd9201740b601fef033c15e0a004f826803d9806b02e013c09a04a016808002200e006554088014009e030016807402200488014005a01d008803a000e106f036019e091ed60fe07c02062005001800b403a0110077802000fa07a03881b80d605c02800c003b7003c81c40dc06c03380c2f014007c030016807c034011007002e6803b01b80d400b2e05701b80d603e01780b401dca0bc05d80c4022005ee05f02bc14c09104777033c17c0af0550246fc07f03b01b80c205e00fdf81fc0e003981b80bc005e106782f813e096047007adc15e0aa054823805d0005e01f00f0070030010007c03400ef405f82d41640a401a7a02d00efd01e80760407be80e604073d80b905682a814802cb105682a6e4152099b905a82a6e416e0a98083f41f3620a9048d882b4123e80c79018c080c7c4162091f105882a7c41620ad8403e01dc4043e808604043620af054d882bc123e20b1057fe03b00fc080fff010fe031,0xf630eff0ea80e5f0dee0da40d310cda0c900c390be20b580b010acf0a7909ef097c093208e808b6085f07d5077e070206c50661061805cf0586052f04d80482043903bc037303530332031d030a02f502ac028a026802460224020101df01bd01aa019701820160013e011c00fc00e900d600c1009f007d005b003b002600130000) else (0x23c09e02f00ec03e01d0074780c205e01f00ec03e00e005d8010006102b814009e019e805c02c01520a404453823c06e02f016c0a004f02300f804001f0075f01f808003e81ac0b804b01e44009e049014807c0237c0ae01f8f017806e02000f801eb811c00f1e030817809e03e00f805800f780b004f01f00e004001f00c802000f5c08003f81d80dc04f01f00c005e02600fd5409782780dc05e02b814009e03e010007c01c004e003881840bc05802800f807803801800837819e0be04f82681237e01d80a404e82440e2031e3833c10fd042000e506d82740f9d041f80e503e7a02f01700b604a01f008003e01a0074780bc05b01d808003e00eed470307903900c9cfc1fc0fc07901f80f938056026808a000e506782440e1d08e2e0ea07301c40de04fb801fc0e204f02680b6c0071030816c09e04d0105c41fc08003f81b80bc05b010007c01d6107f02000fe06e02f016c04001f0076c50b083f81e40f007202000e206402f01680ac05002780f80616001ca0d706702400240100027102d813c05e02a00f8077bc1a20cff003881b00c205c028013c05e02000fc041bc09f04b022c03ddac2020f107001b80c205c02d808003e019aa81c706b813c009bc0bb050027c12c08b00f6b034d835c09d600124090027807c02400f0025f81fc08003f81e80bc04f017ff02000fe06e02f01700b604a01f00ec03b3807d03081700b6050027808003a01a0065f01f807d03d01c40d805c01e5f81fc08003f81e40ce05e01f7f01fc0f4071037017805e0260074001e20e506782be020de057827c13408bafc100072814409e04d8003fc1ca0e106781c3fc1fa0f407603841b700072833c1600708003f41e80ec06d82f00f93c06702f014009e04a01800bc04001f00d003ae00f003c81c40dc06702800c3b597e0172071034819fb5992025c0e506b833c14006e01800bc04c02200764805c80d8051a70b4e0e501157e0480040009e20cf050024411c08c97033c09e04b01f00c005e02a,0x16d2167b161715c0157714df147b1431141013c613a5134112c5123b1194110a10c1106810450ff90fc70f4b0ef40eb50e690e3a0dfd0da40d5a0d030c850c070b390ad30a7e0a5c09df0995090808c90873084107db077706ed066305ff059b052b04ee04a40458040e03c503880331029a023601ea0143011100df00ad00640000)))) else (if page < 18 then (if page < 16 then (0x7282c015a09d04600b3e41ca0e104cd5507282b812402e01172835c16209d04081c6c0039419c0900268043b81760b0057823811602eddc6c503f817c03fca0cf05802040ffd042000e506d82ec0f9940bb055027412208e045802b94160091014006000b69c1f00e503c5802aa83941240900085702400fe06102780f806002f013008002200e00469c0728240021ca0e0048008403f8801ca0bc05c0250069900a8048022410d9201f40be05e02a813a08b01d4780bc03e010007c0279202740ba04f00bc05a01eb002000c205e02a8142fc08003f81b80b604f01ddf81fc08003f81e80c204f017f0307903c01c8070fd07883901ae0cf056d7e08802400e204f018008001c00c0025d004e02480399202740ba01780b4027e007103701840bc05002480c0040009d706382f814009f04d007a7405b01f00f00760320155800fa06102d814009e020ddc69b009fa02f01700b604a01f00f007602a00d6f027812ee8047813c05e02d813c05e0220100076b80dc05001d80c005e02d00e804401d74023c09e02f00ec04401d0075c01e008003e81c40dc050016f602b41540a404600b23c05e02780bc04001f00d5800fa06102f013c03a011ef067823ec007d03081780a004d0107f835c17c0b805b829813f5c08003700ec07003001780b404000ef005602000e206e035814006002f0168074019a00c9054828012208e9702b80dc03b01780b401dfe0f106f036c19e0bb8f015c07c02000f806401d9809c0480234115bb8d8a05f027807f771b140e71104001840bc05702800f803e00efe04001fc0dc05e02d80ec04001f00777837c19fb80bb050027413408cd706382bc14009f048f282f01600ad0555f81fc07f03d01c40bc04f01f740381ec507f03800fc060,0x142b13e213b31367131e12d2127c123d120111b51152110910d7108b0fe70fb50f790f2d0ef10e8b0e410de80d9e0d470ce30ca40c5b0bdb0ba90b5d0ae00a8a0a3309dc09b7093b091a089a081d07b70753070a06b3065c063a05e3058d05100479043003d90390033902fd02be0299022801ab0189014000f700bb0057003f0000) else (if page < 17 then (0x5380f606b02f014009e04600776b0bf03f810007a037017807dac40270007e83b01d60dc05d81f2fc08003f81e80dc04f00fdf82f80fe07e02000fe07d03d01b80d805e02e79033c16209f04d007a580ac03600c005a02a00e8033fc1fa0e505dd102780dc06002f010007c00fee0c8063821808d550100071036014009e03b01780180099202020ee049023807e01fe606b033c1900c7043013fe817c0bc05d82a813555025c0ae03700dc06002f01680380092006b01800b404801d0088038018008ac036017006002d010007400bd40ae03d01b80d806b02500ec06002f0077802000fa07103701ac0b605001800763805c01e008003a005b001c40c205e02e013c041da42fc0fe07e02000f807a030813c05fc40dc06102f0140092020008803b581a6c1ce04eff07d03b819e0be057827c11d6004001e40c20570280082e803c81e20e106782f812402200f67827c12408fd706782ec14009f00f5f808003f81e40ac050024009e03001100740099201ae0cf05000e804401e8083c419e09204882300219e092048823ee8169c0459e0af049023fc81e20ef072033fbc19e0af03800167c13a09b0437502e815c0ac05580aba81740ae0558228055cc0ae054029c10dcc0b6057029c10c026f207503981c92408a0437f03ec1e40ea06d02ebf81e40b102780b403a0119602b00e206b01e00c005e02d0064b80ce03e01800bc04c00ede06d028013e09c04b024811c08acf057013c06002f016808003e01d007002f8013c09c04001840bc05001e00c005e02000f80740340190070032ec13e09d04b023a8813c09755009e011007d841fc08003f81b80ce05e01800bc01dfe0f107282bee007103701b00a003fb801c40dc06c02800e6c009103881840ac050027813403fc20cf058024411c08cb001c40c205e02e014003fdc0e507003781ae0cf05802040fc071ed60f60728360102071,0x15a7154314dd14c5146e1417137f133612d212a3124112051185112c10d6108d100d0f900f2d0ea30e260ddc0d850d050c960c640c010baa0b370b080abf0a2509cc09750946092108f208b6087a084b080207b9077d0734070506e3069a064405d3057c050c048203aa036e034d031b029d026e022401da0169012000c9004c0000) else (0x2000ff07d03d81bc0bea701c40d605e028013c08c00e005e9a072c9fe83c81e20e406782c00e110027813405a02000f8046f014007c03b01800b403e011007002f8b039000b0007903c41c80cf05802b6b813c02e00f76b35885f82020fd03f81b80a803bf206782f815c09d049023805c01ee820f2076033c17e0720386b0072033009c04cb4e0e506d01680450007903841b80cf04902473983c81cc0c804e01980c805602a01235881680ac054ba00f206782f814009a049023804401e8003c81c80e106d833c13b7e42020ee06782780fe03f00f4041e40cf04f826812401edda10007e03c81a00cf05802040fe0720380192000fe07901fc0e406402780b403a0118003c41dc0ec072033c1600708003c41d60e40678334160070aaa09e01100780257e415c02ebf20b401a5a90115d105400a2e816c03a01b62105b00db1082e8075bb8d6369c13c02200f6b106d01680a97409e01d007bc81bc0be05b828013e092047022fc81be0cf04f824bc81c20df067824bfc1e40df067824b620017c41c80d1067c041fe0dd06d0333901c20d1067f2034419e091fc06e836819809ce006e836819809c02e7903681ac092b883f810007f03701ac0bc050027811807c00ee8470309703900fe07b03b81b80c803e01800bc01d1f04001fc0dc06b02780c005e01f0074001c40dc06b02f014009e04601800ac01d7007802000e206e036013c023c20cf05802bc12208c8f015c07c01f00c803af807d03d01d00e206c01e7c839419e0b00384001f20f607a03a01712c05601b00780300168016580ac03600f006002d00d802ff01f60f207503681750007f03d01b80c205e02e014009e01f,0x132612dc126b1253124b11f5119e112210fd10a6107710040f940f3b0efc0ebd0e660de60db40d340cdd0c770c200b860b080aa40a400a0109dc09b7099f097a094b0926090108e908b70885085607e607aa076e0732071a06eb06ae067f0650061405cb059c0504045d03df035502f102a8025e020701cb0181012a00c6007d0000))) else (if page < 19 then (0x3941b60cebf00e50580298110028dde57e078834404201f0027703941600af05302380e002ee506d82040e2056f004001e40e206e03600f80780300148083a083941b60b103e72836c03d7e425c0ae03700ec05a00eb4c55508e039413803c016808002374022009c048014009e0300168088024004e846730b80394100071016fe83841b60cf048e732aa04401ca09002800c005a0200088013941b602ce505e02c015a09c04800b39415a09d04880b3c419e0b005002441115502e20e505d02780dc05702800f803e01d0077282400e2051011004b810394160051aa814e08f02780dc05e02b814009e03e010007c009e20e505802b810007f02f015c05c01fce60e50580147a11c5c2fc0fe07281fc0fa05701f007f9417408003f81e807c03c01d807c0275541fc0e503f008b6283f81e406402f813c03f5541ca0ba01d008b941ac056002f282e80fa07103701ac07c03b01500680175502e209e037015c0a004f01f008003e004ce617007803940fa07203700c2aa013c03e00f9e040017807c03c01c00c004001f00b003bb59d08e2e17e07f039410007902f015c07d9cc1ca0d602b74107c03940f155013c080030815c0a004f01f007c0330007f03c81b80c205e02b814003ffa0e506d833c0e1d08e2e0e503f81bf3983940c2051d38160072826010006102b808bf817408003f81e80dc05e01f00f007602a00d7283800fe05f02d7502e81580ab04566028413e08d04572813ae8039413c01eed60ee07283781b607e03e5800e206102f01600a0020f2070836c19e0a004e8244116010ac04801b0078030016808002200e002f2833c17a070ce60e502ac780fe05e00f805802200eee07283841600709702b80dc02f015009801de40e1057828013e0960475f809602b00d802a0108032e8037814009d04b023810c02200f4780bc02f010007c02c00ef006e836c13a081,0x15861564151814bf145c142013961357133512dc126911dc1183114710ba1098104210060fbd0f230eda0ea80e010d840d520cd20c550c160bbd0b7e0b4f0ac50a3809d209a0091608890857082507a5073506f906ba06880622058b054f051304d704c20490043703e0037002f302c4029f0248020c01b5015f01060093003c0000) else (if page < 20 then (0x5e80f807b03901a80b403abf00ae03700ec05a005c900ae055822c0dc05e00f807400b3005701f00e004001f00c805001c008d600f2072033c12204e002ff839015c005e406782b41400910087202f01700b505802b814c06e01f00ec050011002e48079033c14003f017808bac19a0bc05802b4117ac41c80ae002f703901bc0d706782c01400910080032000f207883b81c80cf0580280122010be03f81f807f03e81e80f206e02f01700b202f01680822002f010004401c00c00478024010007103701b009e030010004401c00c00472033815c005ed612d07f02000dc06b02f00c005e00ebf012c05601f40e2030002dd00e3835c17608b0278078020005ed617e07f01cc0e204f017dd008e036c17609b016808002800c8882b815806e01800b4054005bf057e09782c4076030017809004001200700300115f8220090018008002400e0060022bf044012004f018008002400c0047032fc04441e40e406682c011607301e00ec06002f002df809602b00760300178090019dacc4014005c82a40e203e01c00c005a020ed664809403d817c0a805302580e20300178090011bc09f04d025811c01ebc03b010007c03a005f307202b800ba00a9050024411c087d605b01f00ec05402000e80174013e0910460222b8042005ff079031c14009f048f083701ae0d006382800c1c707903901c0066030015800be40cf05d828013e08e00f7903901c20cf058828013b9cc1ca0058003c81c80e10678280132060f2072038419e0b105002640c15c02e002f2033c16009d048dd008e04601bc0cf05d827013006102d80800320058e016c07602000e8017c81bc0cf05f027c13a01e8e01f40b802000e80179019e0b004c8246fc04b015803b01800a804800c9702b80e206e01f00bc05400eae027808803e012007f203841bc0db06b03401900a004c70308003f01e40e5070835c122051e826482aa03f41e00e507083681220800370144060022e504801c40a2022ed66ef07e83941b6081038dc00fa07103701a006002daa808a016804401bd40ae05602ac115dc0be05802bc14c08e,0x17f3179c175016dd1660160715d8158f14eb149214491417139a131c126a1213116f114010c010670ff40f9b0f280ec40e1d0daa0d370c830c1d0b900ae90aa00a580a2909e0097e0942092008d70881081d07c70771074c06e80685066306270580053604e00496045a03f40390034702d7026401b00174011b00c4008500490000) else (0xed674038b9c08ddc6c532417401fc0f2072033c15c0ac050024812208e03f81c40dc06402780e805e02d0110016b810007f03701a40ce04f01f00c005e01fe820e40570280122005a803f81c40dc06701800bc0520240070022fc02b815808003e81c40dc03e0148016e803c819e0bb050023804401ee2e0fe07901bc09e02f002f7839015c091002f022e8046014209102b808003e005e847030a083f81c808003f81ec0dc06402f00f806002f00776b2e8047c1fc09c03701780b603e010007c00b7401fc09e04e01fc0e205e02d813c07c02f0100016e8047013802d010006800bd04bf012c07e03c81e00ac03900c000bc80b405601d0070036005,0x7e8067e05f405a8051e049e043803df03a30330026f01d5012e00d500550000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1295 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4153 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank) i else 0x8000000000100000000008000040000400000000020000000000000000000000000000001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004004001000008000000050010006400080024010000080000400a00400000020
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4154 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4154 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4154 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4154 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4154 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4154 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4154 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4154 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4154 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4154 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4154 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4154 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4154 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4154 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4154 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4154 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4154 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4154 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4154 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4154 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 15, refAt (1280+i.val)<4154 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1295) : refAt i<4154 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he15_18 : i<1152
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4154, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1295) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4154, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1295
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf8451802be115e00af850f802be134a00af84db802be09ee00af84fa802be13ee00af81b4802be13de00af841e802be050a00af84f9802be099200af8478802be142200af84fe802be099a00af8509802be143200af83c1802be015e00d580bf80356115600d581b0803560f2600d581ce80356129200d582f6803560a1a00d58237803560be200d5806a806de01ae01b780db8083e110e020f80518083e056e020f81078095e0a4a0257834d81712041f04c90107c17b4041f03730107c2084041f09db0107c16c4041f02ed0107c0f64034901ef847c807be115e01ef8451807be107a01ef8142807be09ee01ef81b9807be03de020f84cc8083e13d2020f82398083e113a020f82f18083e1322020f83cf813e203df02af00f7c13dc03df06a500f7c269c03df04f900f7c178c08e5008d847c80236134a008d84db80236137e008d84ef8023613d6008d81af8023608b6008d82638023609fe008d827d8023609ee008d84fa8023613ee008d85078023606d2008d84f780236107a008d81428023613e6008d82648023611e2008d85088023613fa008d8266802361426008d850c802360f06008d80578023602fe008d84558023606c2008d83c980236073a008d84a4802360bda008d8451802361076008d8286802360a0e008d82378023606ee008d81b88023606e6008d8268802360b3e008d82e5802360c8a008d832a802360cf2008d834d802360d4a008d8278802360a4a008d827c80236095a008d829d80236020a008d850a8023609d6008d8274802360ac2008d8271802360ab2008d81e1802360a56008d8046807be03a601ef82f0807be0bba01ef82ef807be0a0201ef8265807be041601ef8107807be041a01ef80ec807be08ea01ef83d0807be0b6201ef850b807be05da01ef812b80baa03a7028d00e9c24ec03a7076300e9c050403a703b90245402360d36008d833c802360b96008d81b48023609f6008d827b802361076008d84db8023608de008d81bb8023606ea008d81b8802360d6a008d835d802360c62008d80468074e0aaa01d382978074e099601d381568074e09ba01d380ec8074e0a8e01d380f78074e0a8201d380e9814e60a72053681e1c23e40787078301e1c22ac0787050701e1c13440787010501e1c0d840787039d01e1c26fc078709f501e1c25240787028d01e1c2694078705ed01e1c23c407870a1101e1c0d9c0787036901e1c27ac0787035f01e1c116c078704c701e1c13fc078704fb01e1c13dc0787083b01e1c13cc0787052701e1c26dc0787046f01e1c178c0787093301e1c122c0787014101e1c0234078703c701e1c0f0c0b7f07ad02dfc1c440b7f00ad02dfc1b3c0b61008d808280236134a008d82f680236136e008d823780236026a008d839c80236027e008d804680292028306bf00a0c17c4028303c700a0c05040269059f847c8167e11e2059f82868167e1156059f83c98167e0a42059f82f68167e050a059f81b38167e06d2059f841d8167e09e6059f82938167e08de059f81ba8167e06e2059f81b98167e1346059f84cc8167e08ea059f82398167e0d76059f825a8167e020a059f82928167e037e059f84f38167e0c76059f82b78167e022a059f808c8167e0916059f82898167e0c4a09f882b7c22ac0adf046f02b7c0dcc0adf085702b7c16fc0adf006902b7c223c091504b58146812d6126604b5840c812d60082048a80dfc23dc0a49017f8455805fe06c2017f83c9805fe11e2017f8286805fe0a0e017f80bf806fe09a201bf832f806fe0c9201bf82ec806fe0a4a01bf8176806fe0d3608f680bfc23e402ff06b700bfc1acc02ff02c500bfc228c02ff028500bfc0da402ff083b00bfc22ac02ff046f00bfc0dd402ff037100bfc0dcc02ff02af00bfc22bc02ff09a900bfc090402ff047300bfc0ab402ff09f900bfc122c02ff050b00bfc16fc02ff09e900bfc26b40a5d00af847c802be143200af83c1802be13be00af8451802be13ea00af84df802be115600af8283802be0a2200af8057805fe058a017f82ed805fe0c92017f8287805fe09a2017f84578167a015f08f90057c2874015f09f50057c1444015f0a190057c1e0c015f03610057c22ac015f039d0057c26fc015f09df0057c27ac015f09f70057c0da4015f035f0057c116c015f04c70057c13fc015f04fb0057c13dc015f083d0057c0a14015f09f30057c1324015f09a50057c23c4015f0a110057c27f4015f04cd0057c284c015f09490057c17b4015f09ef0057c283c015f09b70057c141c015f04510057c16c4015f0a1b0057c05fc015f00af00dfc1344037f069b00df41146134a045182f68114608de045181bb8114606e6045184ee811460d9e045180418114603660451804b8114607ba087c8057c1444015f08ab0057c0e74015f09490057c0a14015f09f30057c1324015f05ed0057c23c4015f0a110057c13dc015f046f0057c0ddc015f03710057c05fc015f02d90057c06fc015f06a50057c13e4015f00710057c1bcc015f00af003e406fe0a2201bf8146806fe115601bf8237806fe06d201bf84d1806fe133201bf823a806fe08e601bf80c3806fe082201bf8284806fe141207b680c3c142c030f079900c3c00bc030f045100c3c0614030f010d02b7405fe11f2017f8451805fe050a017f8455805fe08de017f81ba805fe06e2017f81b9805fe115e017f80bf8061e0c8a0187831e8061e1332018784f48061e09a6018782398061e0a1601878312827e202ff08f900bfc22bc02ff02af00bfc144402ff09a900bfc090402ff023f00bfc11cc02ff04b500bfc0aa402ff04d300bfc189402ff072300bfc05fc030f01bf00c34287e11f20a1f81578287e0c72059e850ec23e4143b09f5050ec1444143b0a19050ec1e0c143b0361050ec22ac143b039d050ec26fc143b09df050ec27ac143b09f7050ec0da4143b035f050ec116c143b04c7050ec13fc143b04fb050ec13dc143b083d050ec0a14143b09f3050ec1324143b09a5050ec23c4143b0a11050ec27f41439) (ReplayFast.packedGroup 3 0xaf0028c143c00a305110028c1adc00a306a10028c186400a30a110028c281c00a3048b0028c133c00a301050028c1d0400a304550028c215400a301110028c0ab400a30051006ac134c01ab07ad006ac1bdc01ab016b006ac0adc02c100af8283802be0ea600af81b0802be09a200af83c9802be091600af8292802be022a00af83db802be027a08548046c0a14011b03690046c27ac011b035f0046c116c011b04c70046c13fc011b04fb0046c13dc011b083b0046c277c011b09bf0046c27cc011b04c90046c0234015f00af006ac1aec01ab052f006ac26b4134500af847c802be137e00af84ef802be13d600af81af802be08b600af8263802be09fe00af827d802be141e00af8046802be03de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51830c8014608e60051823a8014611e200518508801460a1a005182378014606ea005181b8801460d6a0051835d801460c5e005184fc801460992005182658014611de005180578014600a200d583e78035606c200d5824580356141207b68028c11d400a306b90028c0da400a3039d0028c22ac00a308f10028c143400a305ad0028c252400a3) (ReplayFast.packedGroup 0 0x1461156005181ce8014606d20051827d8014609ee005182d6801461292))))
def a0 : List (Nat × Nat) := [(40,0x31004001fc0f2072038019e0b004f027013004f01e80bc040005), (70,0xe40570280122005), (160,0xe004001840bc05b02800f8078038018008003e00e), (195,0x3771b141ac07f03381840bc03e010007c03200e), (223,0x76a39f83f41e40e406782c00e4070), (233,0x1bb8d8a0e004001c40c205e02800f8078038018008003e00e), (552,0x1dac1fc0ae05602000dc06b02f00f805a005), (602,0x3771b14aa80e004e02000c205e028013c07c03c01800bc04001f00e806401c00c), (695,0x1bb80b804f01f00f005e02000f8074032005), (1295,0x3f41e40e407083781a00a0)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67832b8019e09fe0067827d8019e097e006784278019e0e5e006784728019e0eba006784148019e113a006784138019e13da006784e48019e099a006780f58019e040604a28019c23e4006700330033c0aec00cf03730033c0dc400cf046f0033c269400cf09b70033c0da400cf09eb0033c0d7c00cf045b0033c131c00cf04ff0033c13ec00cf04f70033c20ec00cf04f30033c0d9c00cf002f0033c14a400cf09e30033c06ac00cf01670033c04ec00cf00a90033c015400cf00650033c175400cf09f50033c26fc00cf08f10033c22ac00cf05070033c0e7400cf039b0033c284400cf01090033c028c00cf00a50033c0a4400cf00670048c16b4012309490048c0244015f052b0057c19b4015f06070057c11d4015f00350057c1b14015f05c30057c2784015f015f0057c147c015f03df0057c0f5c015f05a10057c1654015f079102684024609fe0091827d8024609ee009182d68024612920091848180246050e009183d6802460cae009182e68024610760091844780246005a009182808024604220091815e80246011a0091825b802460f6e009181e3802460a5e0091842a802460c0a07808046c198403490067847c8019e06d20067841d8019e09e6006781b38019e0a52006780848019e0576006783238019e11e2006784558019e0a0e006782378019e073a006781cc8019e06e2006781b98019e0c1e006783018019e08ea0067801a8019e13c2006780af8019e056e006781ef8019e07ae006782d88019e0072006782508019e0a3e006784688019e0b26006782d08019e02a6006782688019e0232099a801cc1444007302e90291400d60cc20035832f80b72006708f90019c1994006706470019c2694006703690019c27ac0067035f0019c116c006704c70019c13fc006704fb0019c13dc0067083b0019c13cc006703670019c00bc006705290019c1754006709f50019c277c006709bf0019c26dc0067046f0019c00d400670033001cc16b40073066b001cc183c00730603001cc11cc00730475001cc00e400cf08370033c23bc00cf08cf0033c132400cf02b70033c1aec1229003981b9800e606e200398237800e613c6003980d5800e6027600398455800e60f9e00398173800e605b2003981b0800e6020e00398324800e6024a003983e8800e60ef60039809a800e6078a048a801ac23e4006b0665001ac191c006b0373001ac0dc4006b046f001ac2694006b09b7001ac0da4006b09eb001ac0d7c006b045b001ac131c006b04ff001ac13ec006b04f7001ac20ec006b04f3001ac0d9c006b002f001ac14a4006b09e3001ac02a4006b05d5001ac277c006b09bf001ac23c4006b0395001ac0e64006b04bd001ac12fc006b084f001ac2394006b02c7001ac20a4006b047f001ac2334006b0469028b400ce11f200338146800ce0cca00338331800ce0cae003382e6800ce06e6003381b8800ce08de003384d2800ce136e003381b4800ce13d6003381af800ce08b600338263800ce09fe0033827d800ce09ee0033841d800ce09e6003381b3800ce005e00338294800ce13c6003380d5800ce027600338054800ce00ca003382ea800ce13ea003384ef800ce137e00338478800ce0a1a00338455800ce073a00338508800ce129200338051800ce014a003383d6800ce120600338148800ce052600338144800ce050e0033801c800ce0a5600338336800ce0c0e0033823a800ce0d8a003383bf800ce099a00338431800ce057e00338019800d60a0200358108800d6057a003580d1800d60a220035816e800d6037e003583d580bb2006700b90019c00cc006b01a3001a400e6050e00398144800e605260039832b800e60b9a00398237800e60736003981b3800e6111e00398016800e60a0200398108800e6057a0039801a800e6034a00398378800e60dd2003982ed800e6079a003981f3800e6017e003982c6827fa006b0665001ac198c006b0657001ac191c006b08f1001ac1434006b08ab001ac11bc006b039d001ac1444006b02e9001ac12dc006b02e7001ac06fc006b02ab001ac1d54006b0837001ac233c006b04cd001ac0854006b042f0219400be13ea002f84f5800be06be002f822d800be098e002f827f800be09f6002f827b800be13be002f84df800be11e2002f84db800be134a002f8455800be0a0e002f8237800be073a002f81cd800be06ee002f81b3800be06d2002f81b9800be1146002f84fb800be141e002f8508800be011a002f8323800be0cca002f8300800be0c22002f8334800be0cce002f823a800be08e6002f82d6800be0c32002f84a4800be00a2002f8017800d605760035847b800d611de00358467800d609920035815b800d60bda00358048800d6014200358058800d60362003583db800d6111e00358367800d6014600358362800d6096e003582ca800d611a6003581ec80692005f08f90017c22ac005f039d0017c0da4005f06670017c16b4005f09490017c1864005f06690017c11cc005f06110017c11d4005f06010017c0d9c005f083b0017c13cc005f05270017c141c005f046f0017c0dcc005f00af0017c185c005f002f001ac1d4c006b0361001ac1344006b065f001ac04140969002f830b800be1156002f81ce800be06d2002f82d6800be1292002f830c800be08e6002f8478800be1422002f8237800be0736002f81b3800be06ea002f81b8800be0a22002f8330800be140e002f8017800d60916003581b0800d6099e00358082800d60e820035822a800d6007200358481800d6006a006782f88019e0dd6006781f68019e0a3e0a0a801cc144400730661001cc185c00730619001cc05ac007301af001cc225c0073015f001cc275c007301a5001cc0f540b29002f83cc800be005e00398033800e6035e0039801c80356076e01a48057c0da4015f06670057c16b4015f06190057c19a4015f04730057c1844015f04750057c1804015f08ab0057c11bc015f07cf0057c0b64015f03610057c15bc015f01150057c122c015f07990057c019c1419) (ReplayFast.packedGroup 3 0x6490048c1b1c0123089903e84019e11f2006782d68019e108e0a128019c23e4006703730019c0dc40067046f0019c2694006709b70019c0da4006709eb0019c0d7c0067045b0019c131c006704ff0019c13ec006704f70019c20ec006704f30019c0d9c0067002f0019c14a4006709e30019c0274006700550019c00f4006705d50019c27d4006709df0019c26fc006703950019c0e64006704bd0019c22ac0067039d0019c0ddc006703750019c019c006700330048c19fc012306190048c18740123061b0048c16b4012304cd0048c14440123066b0048c183c012306030048c22c4012307530048c11cc012300370048c0b74012303610048c0434012309a102454019e11f2006783328019e0cc6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaf828f802be00ca00af8481802be051a00af809d802be01f200af8054802be0baa00af82e1802be0f5600af8048802be077a00af81df802be077200af83c8802be01ee00af8363802be123200af809c802be058a00af81f4802be007200af8176802be05ce00af8156802be0a3200af8123821e2012309490048c122c012304b70048c0d840123) (ReplayFast.packedGroup 1 0xaf8083802be06e600af81b8802be08de00af84f1802be035600af8455802be073a00af84a4802be11e200af8508802be0d8a))))
def a1 : List (Nat × Nat) := [(23,0x7202b8122005), (25,0x7202b8142005), (26,0xfe07002040e2005), (28,0x74107f03c80fc005), (51,0x17401e40cf05d828004401e), (70,0xbf03f80fe07603881b80bc03e), (72,0xe846c50bf04b81fc0f207201b80c806102d015809e03e01800bc03e00e), (87,0x3f81e40e407002ec0c204f01f00bc05602000f8074022005)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3584d2800d606e200358237800d6136e003581b4800d606be0035822d800d6098e0035827f800d609f60035827b800d6107600358279800d606ce00358017800d60a52003584f1800d6013a003582ea800d61392003580ff800d611ca003580e6800d60b2e0035822f800d6053e003584fa800d6056a00358478800d6015200358019800d613de00358163800d608fe003582d8800d6007200358155800d6035600358065800d6073a003581cd800d6014a0035801a80166077a005982ca8016607da005981f58016607de005983788016603520059802c801b60d6e00c4801ec194c007b065504f6400d611f2003583ae800d6104e003581b9800d606e200358237800d613c600358032800d60baa003581b4800d609ee0035841d800d61156003581ce800d60736003581b3800d6121e00358031800d60ee2003583f9800d602520035805e800d6007e003582ca800d606c2003584d8800d60a5e003584d68272a005b08f90016c0da4005b09a50016c26fc005b09df0016c27ac005b035f0016c116c005b04c70016c00cc005b09ef0016c0dcc005b03710016c11bc005b09b70016c13fc005b04fb0016c13dc005b083b0016c13cc005b03670016c00bc005b05290016c278c005b01ab0016c02a4005b009d0016c00f4005b00d30016c0194005b05d50016c27d4005b08f10016c22ac005b039d0016c0ddc005b0a110016c028c005b00a50016c0a44005b002d001ac2724006b0089001ac01b4006b0501001ac02bc006b05ad001ac2524006b077f001ac1d54006b0035005bc14bc016f08a5005bc22bc016f00b9005bc02dc017f07ad005fc240c017f04b7005fc00e4017f00bd005fc0a1c017f02a7005fc16c4017f05f1005fc2274017f02b3005fc2364017f0641005fc18f4017f029d005fc10c4042100b78376802de017e08768057c23e4015f08470057c22c4006d006d847c801b606e6006d81bb801b6134a006d81b8801b608de006d84db801b606d2006d84f5801b606be006d822d801b6098e006d827f801b609f6006d827b801b61076006d8279801b606ce006d8017801b60a52006d84f1801b6013a006d82ea801b6005a006d84e4801b6137e006d84ef801b60066006d84f7801b60152006d8478801b613ea006d8508801b60146006d8148801b6016e006d8036802be0da200af827c802be099600af8355802be0d5e00af833b827c2006f08f9001bc196c006f0499001bc22cc006f01dd0413400d6011200358478800d61422003581b9800d606e200358237800d613c6003580d5800d600ca00358455800d6073a003584a4800d60eaa003583d6800d6017e0035801a800de10ee0037816e800de096e0037808381e42006b06c5001ac147c006b02c5001ac00d4006f00370057c0b9c009b06970477400de115600378283800de073a00378324800de034600378268800de07b205a08016c23e4005b03730016c0dc4005b046f0016c2694005b09b70016c0da4005b09eb0016c0d7c005b045b0016c131c005b04ff0016c13ec005b04f70016c20ec005b04f30016c0d9c005b002f0016c14a4005b09e30016c02a4005b09bf0016c277c005b00330016c27bc005b05d50016c23c4005b09f50016c2844005b00a50016c0a4c005b00a30016c0a44005b01ab0016c059c005b009d0016c00f4005b00650016c22ac005b039d0016c1334005b00670016c2524005b07ad0016c240c005b02890016c00b4006f06c5001bc147c006f00370026c00d4009b004d0057c1924015f05db0057c0354015f02d90057c0b6c015f0655047b4013611f2004d84fa80136136e004d84df8013613be004d84f58013606be004d822d80136098e004d801780136134a004d81b48013609fe004d827d8013609ee004d841d8013609e6004d81b3801360a52004d82ea8013606e6004d81b88013608de004d84f180136007a004d80b3801360356004d80198013611e2004d8508801360152004d84f780136014a004d8051801360522004d82668013600ca004d8033801361156004d81ce801361292004d8481801360f5a004d814480136005a004d801b80136006a004d835b801360d8a004d807c80136013a004d81cd801360732004d81bb8013606ca004d8288801360072004d816e8013605ce004d83a980136020e004d8057801360bb2004d81b080136009a010985008042605da01098285804260eee010983e68042608fe01098264804260b4605b0806ac1adc01ab08ab006ac141c01ab039d006ac0ddc01ab0373006ac192401ab05db006ac134401ab02d9006ac0b6c01ab066f006ac23dc01ab0863006ac1a5c01ab0267006ac132401ab05a3028d400de06e6003781b8800de08de003784f1800de035600378455800de073a003784a4800de11e200378508800de0d8a0037828f800de0152003782ea800de0a0e0037801b803560f0200d582688035610ee00d5844c80692006f0373001bc0dc4006f046f001bc278c006f01ab001bc22ac006f039d001bc2524006f08f1001bc2844006f06c5001bc0194006f07ad001bc04ec006f0107001bc02bc006f0135001bc1e44006f03c70500400b611f2002d81b4800b609fe002d827d800b609ee002d8033800b60526002d841d800b609e6002d81b3800b60a52002d8478800b608de002d81b8800b606e6002d8452800b6115e002d805c800b6005a00378320800de0c860037831f800de0c7a00378431800de057e0037843b800de007200378173800de05d600378084800de13c200378387800de07be05b08016c0abc005b02870016c0da4005b04ff0016c13ec005b04f70016c019c005b03750016c0dc4005b09a90016c08fc005b04730016c0aa4005b002d001bc00dc01ab0501006ac0a7401ab062d006ac183401ab04cb006ac082c042500b98157802e606ea00b981b8802e6058a00b98359802e6135200b9811f802e608e600b98154800da009b02890026c04ec009b03ad0026c0ee4009b07910026c013401730139005cc176401730121005cc0ab40235) (ReplayFast.packedGroup 4 0x2d847c800b6072a002d81cc800b6097a002d81b2800b6137e002d84ef800b613d6002d81af800b608b6002d8263800b6005a002f825f800be109e002f8397800be11ca002f83ae800be1052002f844e800be0432002f8413800be056a002f8155800be005e005982668016604da005980f58016604060059801a80166048a005983d4801660f1a005980e280166081a0236801ac0aac006b0219001ac103c006b040b001ac0714006b0471011b400ce056a0033841b800ce049202448017c23e4005f09bf0017c27d4005f03950017c0e64005f04bd0017c27ac005f002d0017c213c005f08290017c0ad4005f08f10017c11bc005f09a50017c0dcc005f03710017c26dc005f03690017c0d7c005f045b0017c131c005f04ff0017c13ec005f04f70017c20ec005f04f30017c0d9c005f002f0019c14a4006709e30019c02a4006705d50019c277c00670033001ac27bc006b04bf001ac0b1c006b047f001ac16c4006b0039001ac1d74006b0827001ac1cbc006b089d001ac2394006b0219001ac0274006b0377001ac2724006b01ff001ac092c006b01cd001ac00d400b302b9002cc055c00b30245002cc11a400b3041f002cc22a404390035847c800d6005a003584df800d613d6003581ca800d607320035825e800d60e5e0035844e800d613be003581b2800d6097e003583ae800d6104e00358427800d61052003581b9800d606ee))
def a2 : List (Nat × Nat) := [(22,0x39015c005), (25,0xfa07903c41d60e406783341940aa), (26,0xfa076836c19e0cd055026811600a), (27,0x1e40de05b828013e08e), (30,0xeb06682fc15a08b), (38,0x2000f2078839019e0ad), (87,0xf206782dc14009f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x675005fc10e4017f0645005fc115c017f0413012f401ce005a0073848f801ce134a007380ae801ce135600738263801ce09fe0073827d801ce136e00738169801ce00e600bf84fe80b520173042d005cc10a40173029503d7401ce11f200738223801ce0c2e007381cd801ce072a007381cc801ce0976007381af801ce116e00738212801ce113a0073848f801ce02ba007381b4801ce135600738263801ce09fe0073827d801ce09ee0073841d801ce09e600738216801ce084e00738237801ce06ce007381b8801ce06e60073805c801ce057e0073805e801ce10de00738172801ce025600738330801ce0e5600738390801ce035600738148801ce00e200738039802fe139e00bf8168802fe0e1200bf8352807ea017b02d3005ec111c017b02df005ec1094017b0395005ec0e64017b04bb005ec0d7c017b08bb005ec0d84017b0783005ec148c017b09ab005ec131c017b04ff005ec13ec017b091f005ec10ac017b0427005ec0b8c017b0a03005ec175c017b0151005ec05bc017b0165005ec0584017b06d5005ec1c34017b0105005ec24d4017b04cf005ec18f4017b0231012e402e611f200b98169802e6088e00b98212802e6113a00b9816f802e6072a00b981cc802e6097600b981af802e6117600b981b0802e60f0600b98291802e6135600b98263802e609fe00b9827d802e6123e00b98215802e6085200b98213802e6080e00b9805c802f602de00bd805e802fe05c600bf82eb802fe02a200bf84c3802fe0bce00bf836a802fe0e1a00bf8082802fe126a00bf8267802fe0c7a00bf811880972017b029f005ec0b04017b066f005ec119c017b06fb005ec1904017b0639005ec0ab4017b07db044f402e6053e00b9827f802e609f600b98501802e613b600b98337802e608ce00b9837d802e60c8200b9831c802e6055a00b983ed8227a016f039b005bc0e54016f0399005bc00b4016f04bb005bc0d7c016f006d005bc22dc016f091f005bc2694016f015d005bc0da4016f09ab005bc131c016f04ff005bc13ec016f04f7005bc20ec016f04f3005bc26dc016f046f005bc0d9c016f0371005bc0dcc016f0293005bc0fec016f00bd005bc07f4016f00b9005bc0b4c016f02bf005bc17b4016f09d3005bc278c016f09cf005bc028c016f0447005bc02dc017f0265005fc0b94017f061b005fc04ac017f04a9005fc06cc0f0900bd81fd802f6052600bd8016802f6135600bd8263802f609fe00bd827d802f6084600bd816a802f6106200bd84fe802f6015600bd8223802f6122600bd834b810e20157002d0055c26ac015704c70055c13fc015704fb0055c27f4015709a50055c1874015703690055c13dc0157083b0055c13cc015709b70055c11bc015703770055c0d9c015703710055c0dcc015706170055c2654015700ab005ec2744017b099f005ec1ffc0a5d00b9847c802e607f600b981ff802e6080200b98149802e6073600b981ca802e6073200b98016802e6097600b981af802e600da00b9845b802e6123e00b984d2802e602ba00b981b4802e6135600b98263802e609fe00b9827d802e609ee00b9841d802e609e600b98215802e6085200b98212802e6136e00b98237802e606ce00b981b8802e606e600b980fe802e605a600b982f6802e613a600b984f1802e6139e00b98051802e6088e00b9805b802e6058200b98337802e608ce00b98437802e60df600b98162802e60c8200b98323802e60c7200b98172802e6055a00b9846d802e605ae00b98098802e60e860854805bc00b4016f0447005bc2694016f02d3005bc17b4016f091f005bc0574016f0395005bc0e64016f04bb005bc0d7c016f08bb005bc0d84016f0783005bc26ac016f04c7005bc13fc016f04fb005bc0b7c016f0425005bc11bc016f02e3005bc280c016f05d7005bc0544016f00b1005bc05bc016f0165005bc0f5c121500a3847c8028e057600a3841f81d3200db002d0036c247c00db09a50036c057400db03690036c26ac00db04c70036c13fc00db04fb0036c13dc00db083b0036c13cc00db03950036c0e6400db04bb0036c0d7c00db08bb0036c0d8400db07830036c0b7c00db04250036c26dc00db046f0036c0d9c00db03710036c0dcc00db04110036c258c00db09710036c251400db02950036c17b400db09fd0036c186400db07710036c0b5400db01eb0036c016400db002f0036c0a4c00db03ff0036c27ec00db03fb0036c029400db09d30036c14bc00db00b10036c273c00db06110036c1e2c00db023b0036c1c0c140500598016801661356005982638016609fe0059827d80166123e005984d28016602ba005984b18016613fa0059816a8016612e20059830c801660bda0059814a801660822005984a28016606d20059827b8016610760059827980166072a005981cc801660976005981af801661176005981b0801660f06005981b180166084a0059816f801660a3e005984db8016608de005981b38016606e2005981b98016604d6005981348016605ca0059817180166030a005982ed80166129e005983b380166035e005980d580166036200598038801660f32005984e78016614060059834d81faa005f09710017c1864005f09630017c17b4005f02950017c1044005f09450017c0e54005f03990017c12ec005f035f0017c22ec005f03610017c1e0c005f03630017c26ac005f04c70017c13fc005f04fb0017c1094005f02df0017c147c005f042b0017c10a4005f002f002cc0aec00b300590036c218c00db06410036c17e400db04670036c1fbc00db02e50036c280c00db01b104a7401660576005984b8801660c32005984b1801660bda0059814a80166123e005980ae80166072a005981cc801660976005981af801661176005981b0801660f06005984d580166098e0059827f8016609f60059816f80166084a00598237801660c8600598337801660fde00598501801660bae005980a8801660162005980b78016602ca005981eb8207a005f04290017c1094005f09130017c239c10c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x670062c0b94018b02d70062c0b8c018b04330062c04b4018b018f0062c1cac018b01130062c1f6c018b01ad0062c266c059900bf834b81e1a00e708f90039c0e6c00e703950039c0e6400e7002d0039c12ec00e7035f0039c22dc00e704250039c227400e7091f0039c269400e7015d0039c0da400e709ab0039c131c00e704ff0039c13ec00e704f70039c20ec00e704f30039c22ec00e703610039c1e0c00e7042d0039c10ac00e704290039c109c00e709b70039c11bc00e703670039c0dc400e703730039c111c00e706170039c01cc017f0295005fc02e4017f06b1005fc0724017f01cb005fc273c017f0959005fc0b34017f0055005fc059c017f070f005fc267c017f0935005fc0b54017f) (ReplayFast.packedGroup 2 0x62c0b54018b02df0062c1094018b04290062c0e54018b03990062c12ec018b035f0062c22ec018b03610062c1e0c018b02bb0062c239c018b09130062c0e6c018b08b70062c26ac018b04c70062c13fc018b04fb0062c13dc018b091f0062c108c018b03690062c0b14018b06470062c17cc018b063f0062c18dc018b))))
def a3 : List (Nat × Nat) := [(23,0x1f40e506d833c1760aa04d019c05e005), (44,0xfb06d82b80ce005), (54,0x1b60cf057022c0ce005), (57,0x3c01b40ae055022c0ce005), (81,0x1e20e50678244118010), (85,0xae05682300e206e02d80ec054005), (91,0x19e0ae055822c0ce005), (92,0x7282b415408c), (94,0xfc07803941ae0ac037019c060005), (95,0xf107282f015a0aa), (98,0x4041e20e506d033c15408b01d00bc040005)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d830c801b6025a006d823c801b6015a006d8058801b60366006d83d6801b60136006d81e6801b60d6e006d82f7801b610fa006d843781d6200b30083002cc17b400b3091f002cc056c00b305bb002cc25c400b30479002cc02c400b3009b002cc025c00b305ef002cc052c00b3092f03ac400be005a002f84d5800be098e002f827f800be09f6002f827b800be123e002f8211800be136e002f84d2800be08de002f81ba800be06e6002f80ae800be00da002f8038800be0822002f84b1800be12e2002f802c800be128a002f814a800be13fa002f8146800be0c32002f83b8800be1306002f816a800be005e00738144801ce13aa007380348017a00e303690038c00b400e309ab0038c131c00e304ff0038c13ec00e304f70038c20ec00e304f30038c26dc00e309a50038c11bc00e303770038c0d9c00e303710038c0dcc00e300730038c111c00e306170038c02dc00e300c50038c1a8c00e306af0038c273c00e302d10038c020400e30071003ec050c00f900c5847c8031606d200c584d280316005a00c5821280316135600c5826380316016e00c583328031613de00c5833c803160c8a00c5803980316088e00c5830b80316073600c581ca80316073200c5825d8031606be00c5845b80316113a00c5848f8031602ba00c5827f8031609f600c5827b80316085600c5821480316136e00c582378031605a600c5805e8031613fa00c581608031608ce00c5816a80316108200c581398031604ca00c5814680316025a00c581568031605ca00c58503803160cc200c5840880316047a00c5842a80b5a016f08f9005bc2694016f002d005bc01cc016f0447005bc185c016f039b005bc0e54016f0399005bc12ec016f035f005bc22dc016f0425005bc2274016f091f005bc0574016f0367005bc0da4016f09ab005bc131c016f04ff005bc13ec016f04f7005bc20ec016f04f3005bc149c016f08bb005bc0d84016f0783005bc26dc016f046f005bc02dc018b02950062c27f4018b00bd0062c0b54018b066f0062c21bc018b02e50062c186c018b012b0062c1984018b00c5006ac210401ab0745006ac286c01ab04a5006ac057c01ab0529006ac263401ab0105016b4031605ca00c5848f8031602ba00c5821680316085600c5821480316084e00c58237803160b9a00c583238031608ce00c5815f803160e4200c581488031600e200c580fd80b42016f09a5005bc00b4016f0073005bc111c016f0617005bc0e6c016f0395005bc0e64016f04bb005bc0d7c016f08b7005bc01b4016f091f005bc0574016f0369005bc26ac016f04c7005bc13fc016f04fb005bc13dc016f083b005bc13cc016f042d005bc10a4016f0423005bc101c016f09b7005bc11bc016f0367005bc0dc4016f0373005bc0b4c016f00c5005bc0a4c016f082f005bc02dc01ab0675006ac081401ab0921006ac247401ab0619006ac1cf401ab0995006ac14bc01ab00a9006ac1844139d00c5847c8031605a600c581cd80316072a00c581cc80316097600c581af80316116e00c5848f80316085a00c5821480316084a00c582038031606e600c583d780316040e00c58321803160c2a00c5833a803160ce200c5816680316114200c583cb8031605aa00c581718031611c200c5802180316022e00c5816b80316020a0726805bc0da4016f09a5005bc00b4016f0425005bc26ac016f04c7005bc27bc016f02d3005bc01cc016f0447005bc185c016f039b005bc0e54016f0399005bc12ec016f035f005bc22dc016f006d005bc247c016f015d005bc13fc016f04fb005bc13dc016f083b005bc13cc016f0423005bc26dc016f046f005bc0d9c016f0371005bc0dcc016f0293005bc20bc016f0995005bc019c016f00a9005bc1cf4016f09cf005bc257c0a5d0073847c801ce0736007381ca801ce073200738016801ce0976007381af801ce116e00738036801ce104e0073848f801ce134a007380ae801ce06d2007384d5801ce098e0073827f801ce09f60073827b801ce107600738279801ce05be00738212801ce1176007381b0801ce0f0600738291801ce0846007384db801ce08de007381b3801ce057600738489801ce00e600b78169802de0d2e00b7805f802de0e2a00b78149802de105e00b782e7802de058a00b78323802de0be600b7831f802de0c6e00b78033802de05ca00b7816b802de05c600b78096802de031e00b78395802de0e8600b78089802de026e00b780d7802de0e6a00b78253802de055200b78481802de0a5600b78294802de050e00b780e18078a00e708f90039c0aec00e7039b0039c0e5400e703990039c00b400e704bb0039c0d7c00e708b70039c109400e7089d0039c247c00e709a50039c057400e709ab0039c131c00e704ff0039c13ec00e704f70039c26dc00e7046f0039c0da400e705ed0039c27f400e702d50039c01cc016f088b005bc1c54016f02e1005bc0b14016f0647005bc17cc016f063f005bc18dc016f0067005bc0b94016f02d7005bc0b8c016f012d005bc063c016f072b005bc1d0c016f0113005bc04dc016f01c104f2401ce123e007380ae801ce06d2007384d5801ce098e0073827f801ce09f60073827b801ce107600738279801ce05be00738212801ce072a007381cc801ce0976007381af801ce1176007381b0801ce0f0600738291801ce08de007381b3801ce06e2007381b9801ce0cca0073834d801ce0d32007384e7801ce05a200738054801ce00e2070a8036c23e400db002d0036c247c00db09a50036c057400db03690036c26ac00db04c70036c13fc00db04fb0036c13dc00db083b0036c13cc00db02df0036c109400db03950036c0e6400db04bb0036c0d7c00db08bb0036c0d8400db07830036c148c00db09b70036c11bc00db03670036c0dc400db03730036c01b400e7089d0039c02dc00e700730062c0aec018b09130062c02fc018b02d30062c17b4018b09fd0062c031401ab05af006ac1d3401ab0665006ac1a6401ab09cf006ac0b4401ab00a9006ac01c40e15) (ReplayFast.packedGroup 3 0x6d82d6801b6108e006d814a801b6084a006d833a801b61426006d8332801b60cce006d83078258200b308f9002cc00b400b3091f002cc269400b30425002cc0b7c00b3051f002cc108c00b30421002cc0e5400b30399002cc12ec00b3035f002cc22ec00b30361002cc0d8c00b3002f002cc147400b3015b002cc16ec00b30369002cc26ac00b304c7002cc13fc00b304fb002cc13dc00b3083b002cc13cc00b30783002cc148c00b309b7002cc11bc00b3039b002cc0ddc00b30367002cc0dc400b30373002cc0b4c00b305ed002cc27f400b30083002cc0b5400b309d3002cc273c00b3083d002cc016400db08b70036c01b400e305ad0038c199c1425006d8041801b60bda006d848f801b602b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b70038c247c00e304250038c0b7c00e3051f0038c108c00e304210038c22ec00e303610038c0d8c00e3002f0038c147400e3015b0038c0da400e309ab0038c131c00e304ff0038c13ec00e304f70038c20ec00e304f30038c26dc00e3046f0038c0d9c00e303710038c0dcc00e309bb0038c029400e3052f0038c02a400e3095f04e7401b611f2) (ReplayFast.packedGroup 1 0x38c269400e3061d0038c0e6c00e303950038c0e6400e3002d0038c12ec00e3035f0038c016400e302950038c258c00e3))))
def a4 : List (Nat × Nat) := [(23,0x6782b80ce005), (44,0x6782b8158005), (54,0x17401ca0cf05d82b404401e), (56,0x19e0ae01d80c0054005)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b1002cc149c00b3091f002cc109400b302ab002cc227400b30733002cc130400b30485002cc09fc00b30453002cc020c00b3015b002cc0f4400b305ed002cc02a400b301b3002cc016400db02810036c01b400e70073003ec1c1400fb0013003ec008400fb0011003ec040c00fb0959003ec16d400fb0107003ec14bc00fb04bb003ec111c00fb035f003ec22ec00fb0361003ec133c00fb0783003ec181400fb063f003ec1c6400fb0495003ec148c00fb023d003ec144400fb0759003ec176c00fb01950395401ce015a0073848f801ce01c600738041801ce02b6007381e9801ce084a00738211801ce050a00738051801ce088e007380a5801ce0aea007381e4801ce079a007383d6801ce0b5a007383338019a00db08f90036c03f400db00ad0036c13dc00db03d30036c20ec00db04f30036c0ec400db05270036c247c00db04250036c0aac00db089d0036c1ccc00db04c10036c038c00db04230036c09f400db037b0036c0de400db00010036c052c00db05750036c0f2400db03cd0036c21fc00db05b90036c0a9400db09b904ac4016611f2005980588016601520059827b8016607a60059841d8016609e6005981d8801660a4e0059848f80166084a0059815580166113a00598399801660982005982428016604fe00598229801660106005982f68016600b2006d8000801b61042006d80a5801b60f96006d80368025a0003027d0000c13cc0003042d0000c109c000304470000c01c4000307050000c000c000300010039c13e400e7052b0039c1ab400e7069903bc401c6088e007183a6801c60d36007183238257200b308f9002cc06cc00b300b1002cc02a400b303b1002cc0f4c00b3083b002cc13cc00b30083002cc17b400b3091f002cc10fc00b302b1002cc109400b309e3002cc273c00b3083d002cc016400e3006d0038c208400e300950038c12c400e304470038c1d3400e3014d0038c028c00e302c50038c190400e306470038c17cc00e306370038c0fe400e308db0038c252400e3072b01ae401b6015a006d848f801b601c6006d81e9801b61076006d8041801b602b6006d8212801b60846006d8047801b60d76006d82ba801b60a5e006d81e4801b6079a006d8308801b60f5a0066802cc026c00b30097002cc1aec00b3014b002cc14bc00b30447002cc071c0145002f847c800be06e6002f81b8800be06ee002f81ca800be0732002f81cd800be08de002f84d2800be136e002f8016800be0842002f8211800be084a002f848f800be0976002f816f800be1356002f81af800be0a3e002f8263800be1176002f827f800be06c2002f827d800be06c6002f83c1800be09ee002f8291800be005e005982608016612fe0059816480166058e0059821e80166113a0059845b80166042e0059828e80166104e005980ad8016600b2006d8169801b60bda006d84fe801b60106006d816a801b613a6006d84f1801b613b2006d830c801b6025a006d8367801b60162006d804d801b60d6e006d82f7801b608a2006d843781d6200b308f9002cc00b400b3091f002cc269400b30425002cc0b7c00b3051f002cc108c00b30421002cc0e5400b30399002cc12ec00b3035f002cc22ec00b30361002cc0d8c00b3002f002cc130400b3043d002cc147400b3015b002cc25fc00b3089d002cc0b2400b302c7002cc085c00b30827002cc0e6c00b308b7002cc0da400b309ab002cc131c00b304ff002cc13ec00b304f7002cc20ec00b309b7002cc0a5400b300590036c0b5400db061d0036c022400db09bb0036c14bc00db06150036c072c00db04390036c02ac00db069702234016611f20059814a80166005a0059821280166005e005984bf80166113a005982608016605920059816380166042e005984138016608360059820c8016606d2005984d580166098e0059827f8016609f60059827b801661076005982798016605be005981ca8016607320059825d8016606be0059845d8016606c2005983c1801660a460059821080166136e005984d28016608de005981bb8016606ce005981b88016606e60059833a8016603fa0059821c80166017e0059832a80166053200598351801660d5e0059822380166139e0059841680166010209c48017c00b4005f09ab0017c131c005f04ff0017c13ec005f04f70017c0e54005f03990017c12ec005f035f0017c22ec005f03610017c0d8c005f04250017c0b7c005f051f0017c247c005f04230017c1084005f09b70017c2694005f046f0017c0e6c005f03690017c0dd4005f03730017c00bc00b3051d002cc056c00b300590036c0a5400db09630036c22dc00db00710036c0b5400db06750036c01b400e7028d0039c186400e7012d0039c01cc00fb095f003ec1a8c00fb02cd003ec1e1c00fb05c3003ec010400fb0293003ec01a400fb00ad003ec014c00fb06a10052401ce11f2007381cd801ce072a007381cc801ce005a0073825d801ce06be0073802c801ce052a007384b1801ce116e0073848f801ce06d2007384d5801ce098e0073827f801ce09f60073827b801ce00e20073816a801ce00da00738096801ce134a0073830c801ce051a0073833a801ce084a0073844e801ce05be0073828f801ce084600738210801ce1176007381b0801ce06c600738017801ce0a3a007380ad801ce107600738216801ce0852007384db801ce08de007381b8801ce06e600738165801ce0d9a007384f1801ce00ca00738054801ce0b8600738052801ce0a5e00738149801ce07be00738103801ce017e00738223801ce0ff209e08038c23e400e3039b0038c0e5400e303990038c00b400e304bb0038c0d7c00e300590038c0a5400e309630038c22dc00e304250038c0b7c00e3051f0038c108c00e304210038c22ec00e303610038c0d8c00e3002f0038c147400e303690038c26ac00e304c70038c13fc00e304fb0038c13dc00e3083b0038c13cc00e309b70038c269400e303670038c187400e300890038c26ec00e300710039c14bc00e705d50039c257c0a51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x91f0036c16ec00db03d30036c20ec00db04f30036c020c00db015b0036c17b400db04250036c00bc00db00a50036c11e400db06850036c16b400db00670036c07a400db08730036c235400db06670036c183c00db07150036c1c1400db07c90036c0aec00db098b0036c00440f410059847c8016609ee005981e9801661076005982798016601060059848f8016602b60059813f80166085a0059821380166084a0059801780166076200598155801660a4e0059844e8016608a600598242801660e66005982608016600b2006d8485801b608f2006d8148801b600de006d82d6801b600ce006d827c801b603d2006d8439801b60b9a01fa802cc23e400b304f7002cc0f4c00b3083b002cc13cc00b3) (ReplayFast.packedGroup 2 0x3ec0aec00fb04f7003ec20ec00fb04f3003ec247c00fb042d003ec109c00fb0705003ec262c00fb0893003ec058c00fb0021003ec1adc00fb027d003ec026400fb0779003ec01e409f10073847c801ce107600738279801ce0cce00738307801ce0e0a007384c5801ce0dbe07c88036c23e400db))))
def a5 : List (Nat × Nat) := [(0,0x2fc16981ca0cf038002400e004), (23,0x15c005), (44,0x17e01ca0bb05702b011606b02d80bc05a020), (54,0x2e804b81ca0cf05d82b815808b03580bc05a00e), (56,0xe50678244110070), (57,0xba0110072828413e071016808801c004), (62,0x17e02e012c08803941700b005602400e206e03600c005a02a011008001c004)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x758260801d6059200758163801d6042e0075820d801d6082e0075848f801d608760075823d801d607a600758462801d609ea00758141801d608de00758399801d60102007583a7801d600ea009b83fb8026e0032009b80368026e106609c2803ac23e400eb091f003ac130400eb043b003ac0f4c00eb047b003ac109400eb097f003ac227400eb046f003ac1ccc00eb0081003ac1d3c00eb0075004dc108c01370407004dc16cc01370409004dc0a0c013702c9004dc0b1c01370217004dc209c0137027f004dc026c0157020103f64026e11f2009b848f8026e0982009b821d8026e07a6009b823d8026e084a009b84bf8026e113a009b82378026e0e66009b80408026e0e9e009b83088026e0506009b81428026e00ea009b83458026e0592009b81638026e042e009b84138026e038e009b80ea8026e00f2009b80368026e029e009b81cb8026e01ce009b822e8026e08d6009b82d98026e04fe009b806e8026e07a2009b821f8026e0846009b84a38026e010a009b82f48026e0d0e009b80448026e11c6009b82848026e0b1e009b82798026e071e009b81c88026e0192009b80668026e02ea009b83ec8026e0d1e009b83498026e12f6009b80b08111a011306870044c0664011300490044c15e401850081847c80206080e00818202802060976008182828020606be008182638020610f60081827f802060a4e0081827d8020609e60081827b820ea00f3066703c4401d611f200758260801d6123e00758212801d612fe0075844e801d608de00758399801d608ba00758235801d60b6600758141801d6059200758163801d6042e00758413801d608360075820b801d607a600758462801d609ea00758211801d60842007583fd801d601060075800f801d60036007583f3801d600da00758333801d6136a0075839b801d600b2007580f9801d604a6007584a5801d6128e0075832a801d60b5600758330801d6032e007580a5801d60aee072a8036c0c14119500598304801660cce01f28001c13dc000703d30001c20ec000704f30001c247c000704250001c00bc00070003002cc007c00b3001b002cc16b400b30067002cc199c0e090003847c8000e00b20003827b8000e07a60003841d8000e09e6000380418000e123e000380ad8000e07e20003813f8000e0bda000382128000e005e000380368000e015a000380548000e0162000380b88000e0102000380338000e0c32000380448000e0c8a0003833c8000e00060075834d801d60d4a007583a6801d609f2007580a5801d601360075824d801d602c60075835b801d60cc2007582eb801d601320075803c801d600ea00ab8015802ae08a600ab84a5802ae0a4e00ab843780c3a005700ad0015c247c0057002b0055c1594015700f10481400ae11f2002b83a6800ae0cbe002b8330800ae087e002b8158800ae084a002b8018800ae005600ab8245802ae12ee00ab825b802ae0a5600ab8267802ae113a00ab8456802ae045200ab81198118a0137014b004dc18640137019f004dc02b401370083004dc247c0137015b004dc0f44013703d3004dc0ac40137042b004dc10a401370423004dc11f401370815004dc16d4013700ff004dc15d401370903004dc1f64013702bf004dc16a401370467004dc0ecc013703b5004dc0d44013705d7004dc17bc03350003847c8000e0caa000383228000e0b96000381e98000e084a0003827b8000e00ce000380b88000e01520003841d8000e09e60003848f8000e02b6000381f88000e04fe000382f68000e0842000382038000e080a000380178000e0e0a0003847a8000e0136000382238000e0d320003827c8000e105a000383b98000e0976000382828000e06be000382638000e11760003843d8000e0a4e000382298000e092e000380378000e000600ab8152802ae01d200ab8083802ae10da00ab82b2802ae0b3200ab8267802ae0a0200ab8143802ae005600ab83c6802ae049a00ab8231802ae042200ab8295802ae046a00ab8209810c2013708f9004dc13cc01370705004dc19e4013703d3004dc247c01370425004dc0aec0137014b004dc262c013707cb004dc224c013706df004dc0a040137052f004dc0794013707f9004dc07c401370901044e4022607a6008982128022609ee0089802c8022600da00898056802260152008980588022602e2008980408022600ce008980d9802261076008982798022601060089848f8022602b6008981f88022604fe008982f680226084200898017802260112009b83828026e011e009b815d8026e0296009b84c58026e1126009b803e8026e02c6009b80108026e0d6e009b813e8026e0132009b803c8026e09f2009b84be8026e0d52009b8148820aa011f08f90047c00bc011f07050047c1864011f091f0047c10fc011f02b10047c1094011f04470047c16bc011f05f30047c18fc011f09490047c240c011f07d90047c149c011f04530047c00c4011f037f0047c0de4011f048b0047c12dc011f07e502674022611f2008981e980226084a00898033802260106008982f680226123e0089821f80226056200898142802260112008f82238023e1226008f83a68023e0146008f81628023e0c82008f82f98023e0c6e008f81408023e07f6008f81fc8023e038e008f84318023e1292008f83e48023e057e008f84388023e0e56008f80a680d72011308f90044c20f4011302850044c020c0113091f0044c056c011305ed0044c0aec0113014b0044c0224011f01610047c0a94011f01d50047c0a04011f01c70047c21c40f910089847c80226107a008982f6802260d6e008983f8802260cbe008982eb8022610420089814080226100e008981ab8022610de03548040c13dc010303d30040c20ec010300830040c247c0103015b0040c17b40103043f0040c00bc010305cd0040c191c010306650040c1c54010302bb0040c052c010300730040c2474010306190040c01f4010306010040c19a40103052b0040c223c0103048b0040c133c010301050040c197c0935) (ReplayFast.packedGroup 3 0x127005fc203c017f04cf005fc08b4017f060504d9402de11f200b781e9802de123e00b78260802de08f600b78040802de029e00b7804e802de015600b784a3802de015200b78070802de00ea00b78212802de12fe00b7844e802de059200b78163802de042e00b78413802de052a00b7804a802de0cfa00b7805b802fe0ff600bf80ad81b3a016f091f005bc108c016f0297005bc182c016f0201005bc218c016f02bf005bc15cc016f02b9005bc0554016f0209005bc1a24088d00ab814a802ae010a00ab82f480252013708f9004dc10940137097f004dc2274013704c1004dc0b24013702c7004dc085c0137041b004dc105c0137006d004dc20cc13850075847c801d6084a007584bf801d6113a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d3005bc2314016f04f5005bc10fc016f02b1005bc101c016f0405005bc0204016f07e7005bc053c016f00e1005bc17ac016f0101005bc004c016f009b005bc1744016f08f5005bc1b8c016f009d005bc03e4016f02ad005bc02ac016f0947005bc184c016f01e5005bc02dc017f0083005fc0f8c017f07fb005fc03d4017f0795005fc2524017f) (ReplayFast.packedGroup 1 0x16f08f9005bc01d4016f0425005bc25fc016f089d005bc1304016f02c9005bc0b1c016f0217005bc209c016f091f005bc11ec016f))))
def a6 : List (Nat × Nat) := [(1,0x17e01ca0cf05d82b815808b03580bc05a020), (21,0x5a609784001ca0cf050024410c08102d00bc04c02000f8038010007), (44,0x37817609f04b024411c01e), (54,0x555072827804401e), (58,0xe506701ac05a00f), (60,0xd706382bc13e091), (64,0x5550728130090022), (68,0x3a817406e03601ac0b604a01e00ec05401f), (71,0x15f823c0e506782c015c090038016806002f010007c01c00a), (77,0x15541ca0ce04e823804401e), (85,0x4b00d806b01d80c005a00c), (91,0x2aa839419c09d04802380d602d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b80ba8016e01ce005b81d48016e00b600f58096803d6033200f5802481eea00b702a5002dc0f4400b703d3002dc247c00b7043f002dc238c00b70509002dc163c00b704f3002dc0e3c00b7038d002dc018c00b7005b007ac1a3c01eb097b007ac122401eb01610223403c60d0e00f181e8803c607a600f18074803c60b1e00f181c7803c6072200c88074c1a1c01d301990074c0124018500bf847c802fe00a600bf8013802fe00ea00bf8212802fe12fe00bf844e802fe098200bf8164802fe058e00bf810b802fe104e00bf848f802fe087600bf8211802fe080e00bf81b9802fe073600bf8017802fe089600bf84d5802fe00f200bf81af802fe098e00bf8167802fe11ba00bf8071802fe081200bf805f803a6018a00e98073803a6099a00e98067803a6010a00e982f4803a6033200e98024803a60d0e00c28062c073c018b027f0062c08040fd900bf847c802fe07a200bf8212802fe089600bf81af802fe117600bf81b0802fe0f0600bf8291802fe06c600bf84d5802fe098e00bf827f802fe09f600bf848f802fe073600bf8260802fe087600bf846e802fe01c600bf84bf802fe113a00bf8164802fe005e00bf803c802fe059e00bf8096802fe0c2200bf8163802fe042e00bf8413802fe039e00bf8142802fe038e00bf8345802fe03aa00bf8152802fe0a3e00bf8216802fe085200bf8340802fe0d3a00bf83af802fe088e00bf8407802fe05ca00bf8496802fe032a00bf807a802fe0372087c8029c23e400a700270029c01d400a704250029c25fc00a7089d0029c130400a702c90029c0b1c00a702170029c209c00a7027f0029c247c00a700dd0029c10ec00a7047b0029c0f4c00a7074f0029c12ec00a700810029c0d7c00a704530029c0dcc00a703750029c0ddc00a7039b0029c00bc00a702cd0029c237400a700790029c1aec00a702cf0029c1a5400a700410029c04b400a70053005fc01a4017f009f005fc017c017f068102d14009e11f20027803a8009e084a002784bf8009e113a002782608009e0592002781638009e042e002784138009e04fe0027848f8009e01ba0027821d8009e08f6002781e98009e118a0027827a8009e016e002782f58009e01d200278013802fe0e9e00bf8040802fe08a600bf81b8802fe06ee00bf842f80b32016f08f9005bc1094016f097f005bc2274016f02cb005bc0bbc0e7d0027847c8009e084a002784bf8009e113a002782608009e0592002781638009e042e002784138009e016e002781ff8009e07fa0027803a8009e04fe0027848f8009e01ba0027821d8009e07a20027828f8009e07a6002782f58009e01d2002780628009e0c26002780788009e08a6002781b88009e06ee002781cd8009e005e002782258009e017e002783058009e06be002782e88009e10c60027845d8009e11ba0027801380426057e010981b080426025a0109804e804260356010981b1804260f06010982d1804260a460109833e804260d6e010982f78042605c6010984378042605ca01098496821f201e308f90078c031401e306130078c0f4c01e300e90078c17ac01e304250078c25fc01e3089d0078c130401e302c90078c0b1c01e302170078c209c01e300b70078c0fdc01e303fd0078c0a2c01e300750078c247c01e3047b0078c10fc01e304290078c109c01e304070078c101401e300810078c053c01e300e10078c040401e300f10084c1b8c021304490084c0ab4021300f90084c059c021301f10084c191c021306650084c183c021306050084c01b40213022f0084c169c021304610084c0554021301610084c03d40213065f0084c133c0f2900f1847c803c6084a00f184bf803c6113a00f18260803c6059200f18163803c6042e00f18413803c6083600f1820b803c6051e00f182e8803c60e62006c8062c0f4c018b00e90062c17ac018b00c50078c027401cd00e9847c803a6084a00e984bf803a6113a00e9848f803a6098200e9823d803a606e600e98009803a6010207328073c23e401cf04250073c25fc01cf089d0073c247c01cf04c10073c11ec01cf03d30073c035401cf07330073c020401cf09470073c053c015500d581bb8035605aa00d582f48168a018b08f90062c17ac018b00b70062c01d4018b04250062c25fc018b089d0062c1304018b02c90062c0b1c018b02170062c209c018b027f0062c247c018b00dd0062c11ec018b03d30062c031401ab05d1006ac23d401ab0081006ac114c01ab0373006ac0dc4004d00c5847c803160bd600c582128031612fe00c5844e80316098200c5816480316058e00c5810b80316104e00c581fb8031607fa00c5803a80316123e00c5823d8031607a600c5805f803160e6600c5804080316128e00c5803680316029e00c5807080316020200c5804280316002600c5822480316051600c5814a80316051e00c58348803160f8600c583298031603e200c581568171a017f002f005fc074408c900b7847c802de00ea00b78212802de12fe00b7844e802de098200b78164802de058e00b7810b802de104e00b7813f802de123e00b7806e802de083600b7820b802de07a600b7814a802de016e00bf8229802fe06e600bf81b8802fe06ee00bf84d5802fe059600bf8263802fe0bd600bf827f802fe09f600bf827b802fe017e00c5816a80316010a00c584cb80316013a00c5801380316051e00c582e882412017f08f9005fc0f44017f0425005fc25fc017f089d005fc1304017f02c9005fc0b1c017f0217005fc209c017f027f005fc247c017f00dd005fc02dc017f0453005fc112c017f035f005fc22ec017f0361005fc1e0c017f0523005fc0d8c017f039b005fc10ec017f08dd005fc0b2c017f05eb005fc00bc017f0377005fc0dc4017f0373005fc106c017f051f005fc205c017f0613005fc0794017f060b005fc0804017f02cf005fc218c017f05d1005fc04b4017f02bf005fc113c017f009d005fc06ac017f05a3005fc19f4017f06b7005fc17bc017f02e3005fc21bc017f02e5005fc24b410f9) (ReplayFast.packedGroup 3 0x749007ac063401eb0447007ac0c3c01eb069b007ac18dc04a900e781618039e0bf200e78453809e2019f02bf0067c0f4c019f04070067c0664019f01950067c251c019f094b0067c0794019f078b0067c17e4019f08a7013c4016e11f2005b82118016e080e005b84bf8016e123e005b81e98016e0982005b823d8016e084a005b844e8016e017e005b83998016e0102005b80708016e0812005b80a78016e072e005b81648016e058e005b810b8016e104e005b80138016e00a6005b80e38016e0c22005b81428016e00ea005b813f8016e01ba005b821d8016e039e005b83458016e00f2005b80628016e0136005b80ea8016e128e005b80428016e0bd2005b83438016e01e2005b80668016e019e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x270067c014c019f01c70067c1844019f027f0067c0374019f04190067c105c019f043b0067c0f44019f04290067c109c019f04230067c1084019f04070067c1014019f00d10067c05c4019f05750067c0afc019f00cf0073c237401cf058f0073c0d7c01cf05030073c131c01cf07c70073c079401cf078b0073c039c01eb094b007ac094c01eb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x97f0067c2274019f00bf0067c1ccc019f07fb0067c020c019f015b0067c11ec019f00810067c0384019f014f0067c0e5c019f02c90067c0b1c019f02170067c209c019f) (ReplayFast.packedGroup 0 0x67c23e4019f03d30067c1304019f091f0067c1094019f))))))
def a7 : List (Nat × Nat) := [(19,0xe506702400d602d), (41,0xe506702700d602d), (45,0x1ca0ce05781ac06002d), (91,0x5800728338120010), (95,0xe506701ac05a005), (98,0x1940bb057827412208b), (103,0x25e0e506702b80d602d), (106,0x96039417406b01800b4018005), (116,0x9d02e80d605b01e00ec05401f), (120,0x9d02e80d605602a00f007602a00f802800c004)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1981118006601da001980cb80066041200198200800660e3a00198036800660ba20019800c8039e129200e784a68039e10ee00e783758039e0a4e00e780d58039e0bba00e782798039e004200e7841d8039e04fa00e783bc8230a01bb08f9006ec0f4c01bb0947006ec231401bb04f5006ec1f9c01bb00cf006ec021401bb0027006ec0f4401bb0425006ec052c01bb00dd0073c0b0c01cf08ad0073c17fc01cf00e70084c0b140213065d0084c175c021302750084c03b4021302590084c2274021309770084c246c021303af0084c148c021305270084c1e0c021304f30084c0d84021307070084c22ec06bd00ed847c803b60fd200ed8186803b609e605268073c23e401cf00270073c0f4c01cf09470073c021401cf08c50073c13d401cf07e70073c052c01cf00dd0073c17fc01cf04250073c22b401cf098b0073c0aec01cf00cf0073c014c01cf08390073c17a401cf02950073c247c01cf08930073c05ec01cf016f0073c025401cf00130073c020401cf00e70076c0afc01db01930076c121c01db084d0076c17f401db05f70076c17ec01db006d0076c0d6401db07e10076c0d5401db010f0076c049c123100e7847c8039e02ea00e780b38039e02ee00e781e98039e118a00e7827a8039e0fce00e784a38039e123e00e782168039e084e00e782118039e0afe00e780638039e0b6600e780718039e072200e782938039e09e600e7841d8039e11c600e784b88039e0ba200e783b98039e0be200e780108039e118600e7814e8039e04fa00e7834681de201bb02bb006ec0f4c01bb091f006ec108c01bb094b006ec065c01bb0661006ec224c01bb01bd006ec15fc01bb00ef03c24033e010a00cf80138033e07a600cf848f8033e084600cf81288033e049e00cf84a58033e088e00cf80cb8033e0cc200cf80a58033e112600cf80de8033e0afe00cf807781e1200ef08f9003bc014c00ef0027003bc20e400ef03d3003bc251c00ef0085003bc0a1400ef068b003bc016c00ef0447003bc052c00ef00770067c0944019f078d0067c1cec019f00bf0067c01b4019f06670067c1964019f01f50067c0fe403a900bf81e9802fe129600bf83f8802fe032e00bf848f802fe084600bf8073802fe10ee00bf840a815da00ef08f9003bc009c00ef005b003bc111c00ef014b003bc1a2c00ef0285003bc014c00ef0839003bc0f4c00ef0947003bc17a400ef0085003bc0a5400ef091f003bc10b400ef0427003bc037c00ef00bf003bc037400ef0891003bc0a9400ef0223003bc039c00ef05ff003bc03d400ef00ed003bc058400ef027d003bc05dc00ef0175003bc05bc00ef01d7003bc026400ef05cd003bc0a3c00ef0611003bc033c00ef0779003bc17c400ef00c3003bc01dc0213003f018a403b611f200ed8013803b607a600ed84a3803b600a600ed8345803b600b600ed8223803b6029600ed806f803b601ba00ed8152803b601ce00ed848f803b6044600ed805f803b6112200ed8142803b6107200ed82f4803b6010a00ed81e8803b6052a00ed8158803b60d9600ed8148803b601ea00ed80b0803b602ea00ed80bd803b602de00ed8074803b6110e00ed804a803b601da0109815f80426032601098243804260bfa010982fd8042606b2010981aa8042606a201098187804260b920109842580426024e0109848c804261012010980878164201db03d30076c251c01db01750076c03a401db03f10076c09fc01db03d10076c247c01db04230076c15fc01db00c70076c030c01db05b30076c03b4021303a70084c0e440213003f0084c0204021300170084c0e4c021305830084c16240213003102b3403d611f200f58161803d6084a00f58162803d60cbe00f582eb803d6100600f58243803d606aa00f581318227201cf04470073c0f4c01cf091f0073c10fc01cf02b10073c109401cf094b0073c252401cf01970073c1fc401cf07850073c06f402c100df847c8037e0d1600df841c8037e052e00df82128037e00da00df84588037e0cce00df832c8166a01bb08f9006ec009c01bb005b006ec111c01bb014b006ec1a2c01bb0285006ec014c01bb0839006ec021401bb03f1006ec0f4c01bb091f006ec10fc01bb02b1006ec109401bb0423006ec02fc01bb01d5006ec191c01bb0657006ec1b2401bb0403006ec033c01bb00dd006fc252c01bf0949006fc1e1401bf07f1006fc06f401bf0577006fc205402c100dd847c80376123e00dd821280376080a00dd816180376115a00dd81128037604ea00dd806f821aa019f08f90067c195c019f06470067c0f4c019f04250067c0afc019f01970067c252c019f08ad0243402fe11f200bf8013802fe00b600bf8223802fe029600bf8345802fe00a600bf841c802fe052e00bf81e9802fe123e00bf821f802fe056200bf8212802fe050200bf81fd802fe015600bf8104802fe036200bf82ff802fe129600bf84a4802fe032e0784803ac0a1400eb0611003ac071c03a9005b83458016e049e005b81158113200a708f90029c009c00a703d30029c231400a704f50029c0a6400a705e50029c17ac00a704470029c1f9c00a7024f0029c08ac08990027847c8009e07a60027848f8009e087e002781588009e084a002782118009e080e002782608009e12fe002781648009e058e0027823d8009e08760027844e8009e01ba0027810b8009e104e0027813f8009e004e005380298016e017e005b83998016e0102005b81cb8016e01c2005b82048016e00ea005b80e78016e018a005b802d8033e013600cf84a38033e0d0200cf834e8033e0d4200cf82f28033e010a00cf80788033e088e00cf80da8033e101e00cf84a58033e129200cf80ac8033e032e01a6803ac23e400eb04c1003ac247c00eb0425003ac25fc00eb089d003ac02fc00eb0733003ac009c00eb0053003ac184400eb00750067c0b24019f02c70067c085c019f08270067c106c019f04170067c0f4c019f07fb0067c056c019f00cf0073c1b3c01cf079d0073c186401cf09470073c1cc400d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5e9000cc021400330027000cc2314003304f5000cc247c00330425000cc108c00330839000cc006400a702a30029c1a0c00a706510029c1a1c00a7094b0029c25c400a7006d0029c22b400a7080f0029c094400a7099d0029c213400a704470029c037c00a702bf0029c052c00a7098b0029c203400a707e70029c05a400a7057f0029c25b400a700e304714006611f20019802980066004e0019841c80066052e001981e980066128e001982f480066118a0019827a80066123e0019821f8006605620019821680066084e001982128006600ee001983f380066019e0019806e80066088e0019834480066101e0019838f80066089a00198445800661296001982e780066058a0019832080066054a) (ReplayFast.packedGroup 2 0xef08f9003bc230c00ef0307003bc20ec00ef04f302934014e11f20053848f8014e07a6005384628014e09ea005383f38014e0036005382f68014e052a0053815d8014e0296005384c58014e1042005384498014e0b6e005380098014e0d1e005380408014e074a0020800cc23e4003303d3000cc251c0033))))
def a8 : List (Nat × Nat) := [(12,0x2aa83941740af04581b80d602d), (19,0x7283380d602d), (41,0x2aa85c025811007282400e206e03580f005e02d), (45,0xf1072833c15e091), (58,0x1a00b004e824411c08b), (59,0x55507282a0050022), (95,0xaaa0fe078039419e0b003701b00d603e01d80c005401f), (110,0xaaa0e505d02bc12007103701ac07c02d), (118,0x2aa83e01ca078), (122,0x1fe0ee07283801bc0cf05f02c0102071)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b10052c0cfc014b09490052c065c014b06610052c1e14014b01bd04b44012611f20049827e8012609fe0049826380126086e004981af801261176004981b0801260f060049819b8012606720049801780126004e004981e880126123e0049821f8012605620049821480126084a004982238012611ce0049805280126067e0049832880126032e0049806580126127a004984a48012601e6004982678012608820049831f80126044e004983a6801260e2a0049817a801260cca00498411801260ba20049812080126062e004981568012604720049845b8012601c60049802481d5a01e7043f0079c0ac401e704250079c247c01e709490079c24f401e7028d0079c194401e704370079c0d7c01e7092b0079c192401e705c90079c21dc01e7078f0079c06bc01e701b90079c255411b900cb847c8032e067e00cb83288032e09fa00cb827f8032e098e00cb821b8032e06be00cb84648032e09ee00cb819c8032e07a600cb848f8032e084a00cb84b88032e11da00cb84248032e116e00cb84588032e133a00cb819d8032e01c600cb80918032e062e00cb83248032e022a07288052c23e4014b03d10052c1094014b04290052c009c014b04fd0052c13fc014b04c70052c10dc014b035f0052c22ec014b03610052c1e0c014b08e70052c111c014b03370052c17a4014b00850052c0ce4014b002f0052c247c014b02c30052c22b4014b024d0052c17cc014b07190052c09d4014b074d0052c1c54014b05990052c0cec014b02f50052c1994014b02990052c0a94014b049d0052c174c014b09650052c0194014b00cb0052c03e4014b00a50079c25c401e708ed0079c07cc01e7041d044e40296051a00a583438029601d200a580938029612aa08dc8008c23e4002300190008c0fc40023027f0008c009c002303d30008c0a540023091f0008c10a4002304250008c108c002304210008c1014002302b90008c11ac002301590008c03cc002301550008c1674002304890008c1ee4002303e30008c0f6c002303e10008c111c002309130008c150c002300a50008c00bc002308c90008c20c4002303370008c0cfc002304530008c13dc002305e90008c22b4002305f30008c1c640023083b0008c15340023074d0008c1c54002305990008c0cec002300010008c139c002302f50008c1954002306650008c0a64002306990008c08840023021f0008c1274002305d30008c00840023055f0008c20b4002307dd0008c01940023009d0008c155c002305370008c0254002304e10008c135c002302810008c00440213054f0084c14fc021301c50084c0c5c021305490084c0a24021308330084c23a40213037f00304029611f200a5848980296088e00a5848f80296085200a5821280296084600a5841c802960d1200a58407802960e3e00a5802d802960a6a00a5848680296089a00a581a7802960c8200a58323802960c6e00a581808029609aa00a581ab80296044600a5811080296043e00a582f480296041200a58138802960bd600a582e980296080200a58277802960a7a00a5838e8029609da00a5826c80296065600a582a2802960aa200a58343802960a9600a5826f8029609ca00a582ae8156a003308f9000cc0f4c0033091f000cc0064014b01590052c0554014b015b0052c252c014b04470052c203c0ff50019847c8006607a6001984a3800660bd20019804280066123e00198013800660b76001982128006608460019800c802960ff600a582f6802960c3a00a5802980296014a0109823c804260d9e010983808042612e2010980368042601d60109844e8042611620109806f8042602ea01098073804260576010980a58042602c2010982bc80426058a01098330804260cba0109815f80426129601098076804260bea0109812c823fa01cf08f90073c0a1401cf04250073c111c01cf074d0073c028c01cf03f9046a4037e11f200df82128037e107a00df84588037e0cce00df801b8037e07a600df84a38037e085a00df82158037e019200df82938037e09e600df841d8037e11c600df827b8037e033200df83e08037e09f600df80618037e053600df845f8037e051200df80598037e0ec200df835e8231a014b08f90052c009c014b00190052c014c014b083d0052c0f4c014b09470052c1fec014b061d0052c108c014b02950052c0214014b08310052c17a4014b027f0052c2314014b091f0052c02b4014b00d10052c0324014b05270052c13cc014b07070052c20ec014b035f0052c13dc014b04fb0052c13fc014b04c70052c2444014b00a5006fc238c01bf08dd006fc25c401bf021b006fc1dc401bf028d006fc007c01bf077f006fc14c401bf01c7006fc079c038900a5847c8029607a600a584a380296010a00a582f48029601a200a58064802960a4e00a58279802960e0e00a581af80296117600a581b0802960f0600a580138029607a200a5848f80296085200a5821280296084600a5807180296033200a58074802960aea00a580618029600da00a580a580296051200a584588029611ce07608029c23e400a703d30029c251c00a707fb0029c187400a705ed0029c17a400a700850029c009c00a708c50029c13d400a703d10029c247c00a704290029c109400a707e70029c006c00a700a50029c02a400a700b10029c034400a701710029c014c01bf00c9006fc149c01bf04f3006fc1c1c01bf035f006fc22ec01bf0361006fc1e0c01bf08e7006fc002401bf0971006fc01b401bf08e3006fc22c401bf099d006fc066401bf0531006fc010c01850009847c8002607a6000984628002609ea000983f380026123e000982e88002611ea000980048037e020600808064c0e3c0193039100644033e0a6200cf82968033e106600cf80ed8270a001308f90004c111c0013091f0004c0f4c001308c50004c13d4001307e70004c006c001305ed0004c009c0013042d0004c109c001306fd0004c0084001300130004c09f4001300810004c0024019f00770067c1a64019f07790067c173c0b5d) (ReplayFast.packedGroup 3 0xcb82d28032e0d1e09688044c247c011304230044c038c011100a5847c80296066e00a5800c80296002200a5802480296014a00cb82fb8032e004e00cb82208032e055e00cb83438032e123e00cb849e8032e051a00cb80a58032e0bca00cb827e8032e09fe00cb82638032e086e00cb81af8032e084600cb814a8032e010a00cb84188032e0bd200cb84648032e09ee00cb819c8032e04fe00cb81e98032e02d600cb80ba8032e02de00cb82bf8032e0f6600cb80618032e01d200cb804a8032e0c6a00cb818b8032e051200cb845b8032e050200cb83028032e047200cb80e28032e093a02408052c1a1c014b04fd0052c13fc014b04c70052c1094014b03d10052c147c014b091f0052c10fc014b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa580428029604fe00a580178029608a600a5819c802960a3e00a5849e802960d0e00a5804480296116e00a5846e80296006200a583b6802960ee200a580658029610fe00a580798029612d200a580b580296014a010983b580cea01e704fd0079c13fc01e704c70079c10dc01e7035f0079c22ec01e705d70079c2624067900cb807d8032e02f2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa5826380296003200a5800880296009200a5824880296029600a581e880296084a00a5821b8029606be00a5845d8029606c200a583c1802960a4600a5819b802960bd2) (ReplayFast.packedGroup 0 0x296123e00a5820380296080a00a5827e8029609fe))))))
def a9 : List (Nat × Nat) := [(4,0x555088039412007003580bc05a01f), (8,0x39417408b03781ac05c02d), (12,0xaaa0e505d022c0d602d), (36,0x55407282e815c07003701ac05c02d), (41,0x2aa83941740ae04801b80d602d), (68,0x1ca0ba03701b00d605b01e00ec05401f), (82,0x7282e815c08b03580b805a01f), (100,0x4e817403e01e00ec054013), (103,0xb5057f06f035c13e08e0430078038018), (111,0x2aa84e81ca0da06782e813e09103580f807802a), (115,0x39419e09f048822c0e001e), (121,0x1dac1ca0db05702040e202e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11b815f8046e032e011b80c98046e0a22011b83ac8046e115a011b82ff8046e04a2011b82fd809da0223091f0088c108c022300e30088c06640afd0109847c804260086010982f280426004e010980528042610720109800c80426084a010981e8804260a3e010981e980426123e0109820380426080a0109816a8042606160109826680426117a010982638042609f6010982488042612d20109827b8042602ce0109808480446123a01118458804460cb2011184ce804460636011184b5804460dc201118345804460cce011183b0804460b36011181fc804460e7601d48084c23e40213091f0084c1094021300310084c2274021302a70084c0d1c021304cd0084c131c021304370084c0d7c021308dd0084c038c021308bb0084c010c021303d10084c147c021309690084c05ec021301790084c059c021304070084c1014021304910084c09fc021300190084c0b54021304530084c1794021300270084c0294021308390084c0044021303cf0084c0ac4021304210084c24f40213012d0084c043c021300f70084c1a2c021300db0084c1414021308df0084c2024021301c70084c201c099d0031847c800c60086003182f2800c6004e00318052800c6107200318008800c60032003181f8800c604fe00318212800c607a20031828f800c6123e00318210800c6080e00318202800c60822003184b8800c6043600318432800c6127a00318084800c606c2003183c1800c60a46003180188044605aa011182668044608a601118263804460922011184b480446126e011180b380446037a011180bc8044602f6011183b8804460eda0111843f8044601ee0111843b8044601c201118288804460a0a011184568044604a20111811280446021e0111811480446099e011182e480446021601328087c1334021f04c70087c0b54021f02f70087c174412c9003181e8800c6084a00318084800c606c2003183c1800c60a460031848f800c60032003184b8800c6127a00318146800c6055600318208800c60086003180a5800c60bca00318052800c600220031813f800c6004e0031828f800c6052a00318215800c6085200318203800c6080a00318042800c60bd200318343800c6021e0031827f800c6098e00318488800c6135600318248800c612d20031849b800c608a6003180b5800c6037a003180bc800c60342003180b7800c60ee200318018804460eda011184ad8044612820111843f80446012a0111807b804460ed6011182e88044610ee0111843e8044605020111807080446099e01118086804460e2e0111800b804460e4a0111808f80446055a011c8087c23e4021f03d10087c1094021f01090087c0d84021f07830087c148c021f091f0087c0064021f09710087c24f4021f028d0087c010c021f014b0087c1794021f02bb0087c009c021f00a50087c20e4021f00110087c0f4c021f04fb0087c13dc021f083b0087c043c022301610088c0a940223098b0088c16d4022301050088c1a2c022304cf0088c01d4022308070088c14bc022302810088c1dfc022300a100554043e12e2010f83438043e0bd2010f80428043e0296010f82f28043e004e010f814a8043e123e010f80de8043e02ea010f80d08043e02de010f804a8043e0132010f805a8043e021a010f80cb821da021b08f90086c1094021b05110086c22b4021b0251048d402d6050200b581e9802d609f600b5827b802d6107600b58216802d6085600b58160802d6032600b58446802d60e4a00b58063802d6018600b5805a80436055a010d8027804360536010d8144804360996010d8297804360cf6010d80f8804360b9a020c8084c23e40213091f0084c0064021309710084c24f40213028d0084c1044021300430084c052c021305e50084c0aec021300270084c0294021308390084c0044021303f10084c09fc021303d30084c0a540213043f0084c22ec0213050b0084c1e540213035f0084c1c1c0213044b0084c10dc0213048d0084c114c021304c70084c0584021300310084c1db4021304cd0084c05ac021301bd0084c05e40213016f0084c2254021305e90084c1a1c0213077f0084c16940213087f0084c02540213076b0084c14bc0213028f0084c1744021308770084c0a04021307e30084c1a2c021308070084c01d4021301d70084c0d5c0213073b0084c09f4021305ff0084c159c0213029104c04010e0296004382f28010e014a004380088010e0032004381f88010e04fe004380138010e07a2004381e98010e052a0043848f8010e087e004382168010e084e004381628010e0d0a004383478010e0d660043835b8010e0cc20043832f8010e0cba004382eb8010e01960043845d8010e06be004383838010e08960043821b8010e091a004382298010e098e0043827f8010e099a0043827d8010e010a0043827b8010e008601098284804260916010984b8804260ee201098018804260eda0109814680426127a010984a08042600ba010982db8042601420109807d80426012a0109807b80426074e0109825d804260292010981d080426074a0109827c804260ed2010982b1804260d1a0109829580426052201098356807ea008708f90021c247c008704250021c108c008700e30021c0664008700890021c15e40087091d0021c030c008708b10021c19640087099d0021c010c0a5d00cb847c8032e085600cb82148032e084a00cb81b08032e099e00cb83c18032e088200cb82918032e126a00cb83ac8032e0a2200cb838b8032e0bfe00cb81288032e113a00cb812c809d2014b08f90052c0044014b00190052c009c014b04250052c0f44014b051f0052c247c014b04230052c101c014b04050052c13f4014b03390052c0cdc014b04ff0052c0214014b05e90052c131c014b04370052c0d7c014b00490052c052c014b04910052c0294019709710065c23b4019708b70065c211c019700e30065c06640197057f0065c15e40197080d0065c25a4019700c30065c1984019700430065c0cfc019703170065c17d411d1) (ReplayFast.packedGroup 4 0x16708f90059c0424016705e90059c0214016700310059c010c0167014b0059c1794016702bb0059c0294016700110059c00640167027f0059c009c016703d10059c0f4c016702950059c247c0167043f0059c1094016704230059c0584016701bd0059c05d40167018b0059c05ec016701a10059c05bc016708870059c114c0167036d0059c0444016705090059c0d84016707830059c148c0167011b0059c15fc016700ef0059c0384016700c70059c1444016705ff0059c22b40167025100594031e058600c7832881e12016708f90059c10940167043f0059c1424016703610059c1e0c016705230059c20e4016704230059c1444016700b30063c0b04018f04af0063c09bc018f08b70063c2134018f035f0063c16b4018f04370063c13dc018f04c70063c13fc09f500b3847c802ce084a00b3821f802ce0a1200b381b0802ce0f0600b38291802ce0a2200b3844e802ce0eb200b382fd802ce04ea00b3815e802ce04b600b3820e802ce04b200b380598031e064a00c783ea8031e0d8604ce8059c23e4016704250059c10fc016705090059c0d84016707830059c148c016704d30059c2274016702a70059c0ac40167042b0059c22dc0167058b0059c16440167035f0059c0514016704370059c131c016706e70059c1404016700c70059c02cc023f0629008fc05f40311011b847c8046e07a2011b82128046e0a46))
def a10 : List (Nat × Nat) := [(24,0x72836c17408b03881ac05c02d), (33,0x7282e811608103881ac05c02d), (82,0x3941740ae04581ac05c02d), (89,0xe505d022c0e206b02800b805a01e), (90,0x18802f813a07282e80fa07103601ac07c03c01d80a804a00d), (99,0x5f80fe07a038817809e03b), (101,0xdde100072833c15e07e03e01e00e4060), (132,0x7282e811607103580e805c02d), (134,0x1dac1ca0db06782bc0fc07c), (135,0xaa811007282e812005001d00c005a01f), (136,0xb883940dc06c035816c07602a), (141,0x1d041ca0cf05781ec0d603b)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12182118048601c6012180cc8216a023f027f008fc247c023f043f008fc1424023f048b008fc25c4023f0597008fc1dc40ec90109847c80426004e0109802e804260e2a010980a58042600220109800c80426123e0109814b80426005e010982428042602b6010982f68042607a60109821180426102a010984a88042613160109808280426091a0109826380426107a010981af80426099a0109845d804260bd20109837a8042610b601098267804260162010982588042605020806802ec23e400bb0011002ec006400bb091f002ec0a5c00bb002f002ec121400bb0083002ec056c00bb05ed002ec009c00bb03d3002ec109400bb02c5002ec190400bb0647002ec0174021309510084c131c021304ff0084c27bc021304cd0084c13ec021306cf0084c17a4021304f70084c02b4021300d10084c20ec02130109008fc25c4023f07d7008fc2274023f0847008fc22c4023f099d008fc1264023f0037008fc14bc023f01db008fc1404023f052b008fc188c023f062b03d14042611f2010981e98042612a2010982638042609fe0109827d8042609ee0109841d8042609e60109826680426123e010982da80426054a0109814b80426005e0109813f80426051a010983bf8042601d2010983e480426014a010984c5804260e0a010982e88023a014b08f90052c20f400e9005d847c801760c8e005d8162801760b9e005d8008801760032005d848f80176052e005d801780176090a005d80418017602b6005d82f680176004e005d82dd80176052a005d808480176051a005d823c801760c32005d8058801760366005d8032801760be6005d831f801760c6e005d831d80176014a005d802e8047e107a011f83818047e0502011f80e38047e0156011f843880c6a021308f90084c191c021302c50084c0044021300190084c247c021302970084c00bc021304850084c056c021305ed0084c009c02130109008fc20f4023f011f0090c1874024306f50090c0194024300b10090c06cc024305f30090c18fc024306370090c1c0c024300a50090c0a040155011f847c8047e004e011f841e8047e0c8e011f81628047e0022011f800c8047e123e011f814b8047e005e011f82428047e084a011f845a8047e1162011f80738047e006e011f815d8047e1182011f830f80192021308f90084c191c021306410084c09fc021300190084c0044021302970084c00bc021304530084c0db40213091f0084c12140213015b0084c17b4021300270084c0f4c021304250084c0424023f08bd008fc22d4023f04fb008fc211c023f08b1008fc2674023f0037008fc13dc023f08c1008fc25ac023f00a90430404260c8201098162804260b9e0109848f80426052e0109801780426090a010980ad804260bda01098013804260c3a0109837a804260152010980d98042600ca010982f9804260c7e010980598042601f20109818080426032e07d0807cc174c004500b382f6802ce052e00b3817d802ce0f6a00308052c1084014b04230052c123c014b04250052c0f44014b05210052c247c014b03dd0052c0534014b085301aa4019601060065848f8019602b6006582f680196052e00658223801960296049a8018c23e4006304250018c0c9c0063031d0018c22c413390011847c8004600320011801380046123e00118008800c6014a0031841c800c600620065822380196049e0065834480196101e0065838f8019600b60065844580196121a00658226801960b9e00658162801960c820065831b80196054a0065811180196041200658200801960e3a0065802e8019606460065819580196064e006581678019605e60065832880196032e00658092801960926006582e9801960046006580d58069a00bb091f002ec24f400bb07e1002ec017400cb034f0032c0bdc00cb034d0032c063400cb00230032c06ac10ed005d83f080176087e005d815880176084a005d848f801761292005d849e801760d0e005d802e80196004600658032802ce01f200b383aa802ca01f300f90084c01940213091f0084c24f4021307910084c0b5c12a9002382f58008e085a002382138008e0046010980108042606e60109813e80426092e010984b2804260ef2010982638042609f20109827f813ea016705eb0059c1a1c016705e90059c1f840167043f0059c0ac4016704250059c247c016709490059c0f440167048b0059c12dc016704cf0059c065c016708770059c2534016708810059c06ac016701bb0059c0ecc016700230059c120c016700210059c04cc016703730059c0e8c0b21005d83f080176087e005d815880176084a005d848f801761292005d83f18017605f2005d81808017605fa005d817d8017606be005d83c780176126208dc8021c136c008704df0021c154c0087069f02a8400c611f200318013800c6014a0031841c800c600220031800c800c604fe003181e8800c607a60031814a800c6123e0031821f800c6084a00318211800c60576003182f2800c6029600318021800c60062005d844e80176054e005d808480176010a005d82f4801760166005d814680176127a005d8343801760112005d8471801760a12005d82798017606c2005d83c1801760236005d808f8017602c2005d80b58017602ce005d80ba8017602f6005d80b7801760afe005d8061801760192005d8443801760156005d80778017601c2005d801f8017608a6005d8090801760e0a005d82e88017600ba012981bc80082024308f90090c0a04024308390090c0a140243068b0090c005c024308070090c1624024307d502674047e051a011f81e98047e123e011f82118047e054a011f84c58047e102a011f82da8047e0d16011f82b88047e0efe011f803a814ba016708f90059c009c016700a50059c20e4016703d30059c247c016704070059c1014016700b3008fc262c023f0105008fc1244023f048d008fc1a2c023f04c7008fc0d7c023f04ff008fc22ec023f04fb008fc133c023f04f7008fc1104023f0601008fc201c023f091d008fc0fe40dc9) (ReplayFast.packedGroup 3 0x821008fc0d24023f0285008fc20f4023f0229008fc0a04023f060100ea4019611f2006580a58019605760065848f80196052e0065801780196090a006580ad801960bda006580138019607a2006581e980196052a00658212801960bd20065830e801960dea006580328047e0152011f80588047e0d1e011f832f8047e0cba011f82eb8047e1042011f81408047e0242011f808f804a606c201298267804a60f0601298220804a60a460129849a804a60eb2012984c4804a60ffa01298471804a6113a01298295804a609e601298118804a6093e0129836e81c1200fb0295003ec13ec00fb04f7003ec20ec00fb04f3003ec1c1400fb0497003ec01f4025309c7027c40486123e012180ad80486052e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x27003ec1c5400fb0109003ec019400fb04cd003ec131c00fb0437003ec0d7c00fb08bb003ec0d8400fb0783003ec148c00fb08bd003ec052c00fb091f003ec00bc00fb0485003ec056c00fb05ed003ec147c00fb03d3003ec035c00fb00a9003ec02c400fb0171003ec203400fb0969003ec202c00fb068f003ec1adc00fb065f003ec01f4023f) (ReplayFast.packedGroup 1 0x3ec23e400fb03d1003ec109400fb0019003ec004400fb0423003ec0a5400fb0297003ec020c00fb0831003ec017400fb))))
def a11 : List (Nat × Nat) := [(8,0x1ca0ba04581ac05c02d), (17,0x15502200e505c02c0120050016808002200e), (24,0x3941c00cf05f018003c01c), (33,0x1cf0d341700b0), (46,0x4041ca0ba058022c0d602d), (50,0x15502000e5055022c0e206b02800ec05e02d), (62,0x4bc1ca0ba058022c0d602d), (82,0x1a00cf058027412208b), (89,0xe5070033c17c09003701800a003b01780b403c00e), (124,0x15502200e505c02c012006102800b402200e), (132,0x3941740b004581ac0a202d), (144,0x7281b00d605b01d80c005e00e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65826680196098e0065845e8019609f6006584138019604f60065822980196010e0065802e80196123e006580aa80196029600658032802ce05ee00b382f2802ce057600b38013802ce12d200b3849f802ce0cc200b3832f802ce0cba00b381a6802ce069e00b381a4802ce069600b384b3802ce115a00b3836e802ce0462089c8053c23e4014f005d0053c052c014f091f0053c0554014f05e50053c0f4c014f09470053c0044014f08270053c09ec014f02d50053c114c014f00e50053c021c014f02950053c10ac014f04290053c108c014f016f0053c15fc014f00950053c0afc014f02a10053c17bc014f046701a640196123e0065820380196080a00658248801960bca0065815d80196052a0065824980196130a006580328029e089200a783478029e120e00a780b78058200cb05e50032c0a5400cb009d0032c059c00cb00950032c1adc12d1005d847c80176099a005d826380176086e005d81af801761176005d81b0801760f06005d81e980176117a005d827d8017609ee005d841d8017609e6005d84a3801760022005d84138017604f6005d816a8017608a6005d80138017607a2005d848f801760852005d821280176088e005d82d7801760e9a005d8473801760e3e005d814c8017605ee005d827e801760926005d84c2801760032005d802e801960dfa00658087801960db2006582e98019610920030802ec247c00bb015b002ec039400bb0087002ec009c00bb05bb002ec109400bb00a9002ec15a400bb0479002ec0a2400bb0873048e40066123e0019820380066080a0019838d80066020605048008c009c0023091f0008c101c002304050008c0174002306450008c019400230011000cc1334003304c7000cc12440033074d000cc0bdc00330103000cc04040a09001180328004600ba00118322800460b960011800880066052e0019801780066123e001980ad800660bda0019800c8029e004e00a781e98029e0c3a00a7837a8029e036600a780378029e098e00a7827f8029e09f600a7827b8029e107600a782798029e0e3600a78053802ce0f0600b381b0802ce117600b381af802ce091a00b3825d802ce0e9a00b3808181c12014f091f0053c0194014f08150053c0174014f06790053c1914014f00110053c0064014f02970053c00bc014f04850053c056c014f05ed0053c10ac014f04290053c108c014f00a70059c216c016702bf0059c064c0167046703ac4029e11f200a780328029e054a00a7802e8029e0cf200a783228029e004e00a782158029e085200a782128029e084600a780a68029e029600a784b98029e0eb200a782238029e0b3200a7844e8029e08ce00a78126811b200df091f0037c16d400df02a50037c0f4400df042b0037c109c00df04250037c101c00df04050037c10dc00df04910037c0d7c00df04470037c166400df08bb0037c093400df03610037c1e0c00df05230037c144400df01970037c069c00df06e90037c1b6c00df02bd04444019600ba0065832a801960c8a006580088019600320065848f80196052e0065801780196090a0065813f8019608a60065821180196052a00658041801961062006580ad801960bda006580138019607a2006582128019600de0065830e801960dea006580328029e036600a782238029e0e9a00a7834c8029e014e00b3827b802ce09f600b3827f802ce098e00b38488802ce086e00b381af802ce117600b381b0802ce0f0600b38291802ce016600d7846e8035e116e00d784b88035e12e600d781468035e0ee200d780c98035e0eca00d783478035e0fc200d7838c821f2016700190059c00440167027f0059c0a5c0167002f0059c114c0167005d0059c19540167006f0059c108c016702950059c020c016708310059c1914016700650059c111c016700270059c1d34016706990059c029c016704f70059c13ec016704ff0059c131c0167091f0059c056c016705ed0059c1bd4016700fd0059c03440167061d0059c17a4016704850059c101c016704050059c038c016701990059c0484016700c30059c053c016703cb0059c1414016700db007b4029e11f200a7848f8029e02b600a782f68029e052e00a780178029e0dea00a780548029e090a00a780138029e07a600a782128029e107600a782798029e0e0a00a7803e8029e0ba600a782e88029e109200b2803ec259400fb0481003ec131c00fb04f9003ec13fc09f5006f847c801be00ba006f8332801be0caa006f8322801be0b96006f813f801be0032006f8008801be052e006f8017801be08a6006f81b6801be123e006f80ad801be0bda006f8013801be084a006f81e8801be0a3e006f8266801be117a006f8263801be09f6006f821b801be09ee006f81af801be1176006f81b0801be0f06006f8037801f60152007d80b8801f600fa00a780878029e0e9a00a7834d8029e12d200a7849f8029e0cbe00a7832e8029e12e600a781a48029e069600a782228227200fb08f9003ec0f4400fb0425003ec10dc00fb035f003ec22ec00fb0361003ec1e0c00fb0523003ec009c00fb051f003ec0f4c00fb091f003ec25c400fb091d003ec227400fb0847003ec22c400fb099d003ec126400fb096b003ec105400fb041d003ec1d3400fb080104b4401be11f2006f845e801be09f6006f827b801be00ba006f8332801be0022006f800c801be123e006f814b801be005e006f8242801be02b6006f82f6801be004e006f82dd801be084a006f823c801be10c2006f848e801be0686006f8423801be11620036802ec23e400bb0011002ec006400bb091f002ec0a5c00bb002f002ec121400bb027f002ec114c00bb0423002ec0a5400bb0083002ec20c400bb015b002ec17b400bb0027002ec16ec00bb0425002ec017400df07150037c042400df00650037c22f400df04fb0037c13dc00df007d0037c11e400df06cf0037c029c00df08610037c1bbc00df09710037c247400df02a30037c0a4400df006f006bc0d0c01af034f006bc227401af032f006bc1aa40f49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9710032c005c00cb04790032c1a1c00cb02850032c1fec00cb00dd0032c1c7c088d005d847c801760022005d84138017604f6005d81e980176123e005d821180176080e005d820280176128e005d816a80176068e005d82668017608a6005d826380176010e005d807280176086e005d81af801761176005d81b0801760f06005d802e8019602aa006580a5801960922006580328029e02f200a782bf8029e014e00d7815f8035e001a00d781c28035e001e00d7818d8035e0a0a00d780598035e0eb200d780c88035e116e00d7846e8035e12e200d7806c8035e0ee208fc8059c10ac016704290059c19cc08cd0065847c80196084a006581e8801960a3e006580088019607a6006584a38019605aa) (ReplayFast.packedGroup 2 0x60c23e4018304250060c0a8c0183061d0060c1944018307fb0060c252c018302510060c22b404ed00a781c78029e072200c08032c23e400cb03d30032c004400cb03730032c130c00cb00810032c0e4c00cb02810032c017400cb08270032c09ec00cb091f0032c009c00cb05bb0032c21ec00cb08b70032c160c00cb))))
def a12 : List (Nat × Nat) := [(8,0xe505d022c0d602d), (12,0xce657e08003940a2011), (46,0x2000e505d01ac07402d), (50,0x6b109704001ca0ba03701ac0b404c016807001a00a), (55,0x19cc2fc100072833c17006e035814407c03b), (62,0x554088039415009002800c005a020008803800e004), (83,0x4e817407a01e00ec054013), (89,0x10007e83e81ca09d), (96,0x2aa84001f40e506780fc076022)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f90027c0f4c009f00270027c0054009f00110027c0174009f00850027c17a4009f00170027c00fc009f05e50027c0124009f014b0027c209c009f027b0027c0a54009f091f0027c10fc009f04230027c013c00a708bb0029c142400a7035f0029c038c00a701990029c044400a7044b0029c160400a705790029c203400a704530029c22140185004f847c8013e09f6004f80a58013e0bca004f815d8013e010a004f82f48013e002e004f84138013e04f6004f80138013e07a6004f814a8013e123e004f82118013e06c2004f83c18013e009e005382678014e0cbe005380b08014e02de005384438014e08a6005384348014e01ca0053827e8014e0236057e8027c23e4009f04250027c2274009f04f70027c20ec009f083d0027c0aec009f08270027c1104009f06010027c2384009f06dd0027c08a4009f023d0027c26f4009f02310027c1054009f02330027c1f24009f04f90027c24d4009f081d0027c14ac009f065d0027c16b4009f06230027c1a1c12e90049847c8012605760049848f80126084a0049820380126080a004982488012613160049823e8012601fe0049808280126091a00498263801260102004981af801261176004981b080126099e004983c18012608820049836e801260eb2004984b380126113a004984c68012604620049832e824d2007f08f9001fc0044007f005d001fc0214007f05e9001fc005c007f0015001fc209c007f027b001fc009c007f091f001fc1094007f0447001fc16bc007f074d001fc1c7c007f05cb001fc0a64007f002f001fc014c007f0453001fc0124007f00e5001fc1214007f061d001fc1bd4007f00d1001fc06cc007f004f001fc2614007f003f0032c12cc00cb006f0032c0a2400cb00450032c131c00cb087303eb4013e0e9a004f84898013e0856004f82148013e0fc6004f817c8013e05fe004f81af8013e125e004f82338013e116e004f815f8013e009600c2801fc23e4007f091f001fc16bc007f0299001fc111c007f071f001fc00bc007f06f5001fc02a4007f061d001fc1214007f0827001fc09ec007f0453001fc1994007f0655001fc1094007f0985001fc1bf4007f07b5001fc12cc007f05d3001fc1744007f0289001fc00c4007f0873001fc12ac007f0329001fc08f406250017847c8005e004e001781e98005e052a0017848f8005e0572001782358005e02aa001780ad8005e0b3a001781ed8005e0b32001782238005e0b5e001783a68005e044e0017838f8005e0d320017814c8005e005e0017817a8005e0676001783fd8005e065a001782e98005e130a0017824b8005e013a0094800ac23e4002b005d000ac0044002b0827000ac09ec002b0027000ac0f4c002b091f000ac1094002b0423000ac0b04002b0015000bc220c002f0971000bc1a1c002f0017001fc11ac007f0155001fc056c007f059d001fc1224007f0447001fc16bc007f074d001fc1c7c007f0299001fc00bc007f02f5001fc1fec007f08f302294005e11f20017802e8005e0582001782128005e08460017800a8005e1106001784b88005e0d0e0017820f8005e0556001780a68005e0326001782f48005e010a001780088005e104e0017813d8005e004e001781e88005e052a0017848f8005e01fa0017815d8005e0bca001782eb8005e02120017800b800fe127e003f80b0800fe098e003f840a800fe09fe003f82c0800fe0afa003f82bc800fe016a0098800bc0a04002f0373000bc175c002f0687000bc064c002f02c1000bc0f4c002f091f000bc0ac4002f0423000bc05d4002f01a1000bc15fc002f00a7000bc030c002f0725000bc12bc002f0815000bc16cc002f00ef000bc0e24002f00e1000bc1614002f0583000bc00fc002f04b9000bc0474002f00170027c172410a10015802e800560326001582f480056010a0015800880056004e001581e98005601ae0015807e800560576001582f2800560bae001580848005606e60015803280056002a004f80068013e0986004f80608013e0102004f823e8013e0bce004f836b8013e02ea004f80278030a00cb08f90032c017400cb00270032c035c00cb00fd0032c042400cb05e50032c0aec00cb03d10032c019402030101008fc24fc023f07c9008fc131c023f04f7008fc13fc09f500fd8013803f6088e00fd807e8047e0e3e002e8084c0534021301930084c17a4021300850084c0a540213091f0084c108c021302bb0084c1794021305d70084c02540213016f0084c16040213081500b04040611f2010180138040601ae010180a68040600ba010180c980406010a010181e88040607a60101848f804060846010181b9804060502010180328040601fa0101815d804060bca010182eb80406130e0101849f8040602c20101844980406073e0101826380406054a0101840a8040613160101807f8040609fe010182ba80406107a010183088040601020101837a8040603aa01018345813f201fb08f9007ec053401fb005d007ec064c01fb0011007ec209c01fb027b007ec009c01fb091f007ec108c01fb0447007ec16bc01fb074d007ec1c7c01fb0299007ec014c01fb0049007ec114c01fb0485007ec039410b500d7848f8035e057200d780ac8035e02aa00d780ad8035e0b3200d782238035e0b5e00d781118035e0e3e00d7832a8035e090e033e8032c23e400cb03730032c053400cb005d0032c064c00cb00850032c004400cb08270032c09ec00cb00270032c247c00cb04230032c019401af0985006bc114c01af00e5006bc15fc01af0155006bc056c01af0447006bc1d3401af071f017a4019611f20065802e80196010a006582f4801960326006580ba80196014e006580138019607a60065848f801960a4e00658279801960e0e006581af8019601820065806180196070e006580328035e088e00d783a68035e0e3e00d783fd8035e02b600528032c068400cb01710032c053400cb005d0032c064c00cb02c10032c17a400cb00850032c247c00cb01550032c1c9400cb01110032c0ea400c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1110032c012c00cb05790032c203401850053845d8014e06be005382f28014e0576005382f48014e052a0053848f8014e087e005382088014e12e2005382858014e051a005383438014e127a005380228014e0f2a0053823b8014e001e0053825d8014e01b20053807b8014e01f6005380bc8014e00be0053834780582009f08f90027c13ec009f04f70027c00fc009f014b0027c1794009f00150027c0174009f00110027c209c009f027b0027c009c009f091f0027c10fc009f042b0027c10a4009f004f0029c25c400a707130029c259c00a7093d0029c19cc00a707c90029c014c00cb07950032c049c099d0053834a8014e051a005384e08014e0efe005382298014e014200538006802aa009f) (ReplayFast.packedGroup 2 0x32c23e400cb03d30032c009c00cb00150032c004400cb005d0032c021400cb05e90032c005c00cb003f0032c179400cb00490032c052c00cb08270032c09ec00cb091f0032c10fc00cb04230032c1d6400cb02e30032c1e0c00cb04530032c0d8400cb00e50032c014c00cb05090032c066400cb))))
def a13 : List (Nat × Nat) := [(10,0x2000e505d01f40d602d), (11,0x80039411406f03580f005a02a), (31,0x2000e505d01c00d602d), (36,0x100072833c0f80710370144060022), (39,0x6202aa04001fa0e505d02440d602d), (41,0xddc554072836c11407103701b00a004a01d80b405400b), (50,0x15502000fc07282e80d602d), (132,0x7281f40e206e03580ec05a00c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96f001fc0a5c007f0839001fc094404110025848f8009610ee002583e98009612e208e2800fc23e4003f04fb000fc13fc003f04c7000fc0074003f03d3000fc251c003f0015000fc1914003f0641000fc0b14003f0295000fc108c003f0011000fc248c003f0027000fc1094003f03d1000fc147c003f01b3000fc06f4003f096f000fc25a4003f0297000fc20e4003f0447000fc093c0411001d847c8007607a6001d84a3800760bd2001d804280076002a001d816280076084a001d81e8800760a3e001d848f800760846001d82d98007608d6001d822e80076003a001f80c98007e029a001f82bb8007e0afe001f82bc8007e014e001f82938007e09e6001f83838007e1076001f81af8007e09ee001f845d8007e09f6001f81b08007e09fe001f83c18007e098e001f82918007e12d2001f82238007e0be6001f84a58007e0ca2087c800ec23e4003b091f000ec1174003b046b000ec0f4c003b0947000ec17a4003b0085000ec0054003b02c5000ec005c003b04f3000ec149c003b038f000ec0c3c003b05fb000ec252c003b0651000ec065c124d001781628005e084a001781e88005e0a3e001781e98005e0e0e0017841d8005e06be0017827b8005e11760017827d8005e06c20017827f8005e0f06001782638005e0a46001783ac8005e12220017831b8005e0bf6001782238005e1296001784b48005e037a08ea800ac23e4002b0011000ac209c002b0027000ac0f4c002b0425000ac0174002b0085000ac17a4002b0015000bc005c003b003f000ec0aec003b05e5000ec052c003b0025000ec0074003f0045000fc0a0c003f001f0027c149c009f04f30027c1c1c009f035f0027c22ec009f03610027c1e0c009f07590027c018c009f09710027c01b4009f004f0032c227400cb08b10032c077c00cb028904e14018e11f2006381e88018e084a006381e98018e0a4e006382798018e0e0e006381af8018e1176006381b08018e0f06006382918018e08de006384628018e09ea0063848f8018e0d0e006380448018e0e5a006384c98018e11c6006380868018e0d1600638161802fa003f08f9000fc247c003f05b3000fc11bc003f0283000fc209c003f027b000fc0f4c003f08fb000fc108c003f038f000fc0eac003f03af000fc21ec003f07bd000fc0c3c003f035f000fc0d84003f0437000fc1e0c003f04c7000fc13fc003f004f000fc03c4003f001f0031c15e400c7011b027e4013e11f2004f84138013e084a004f82118013e12e2004f80368013e113a004f84588013e03be004f84e18013e03da004f80598013e133a004f82fa82092008b08f90022c0074008b00250022c00fc008b014b0022c1794008b00110022c0174008b00850022c17a4008b00170022c0054008b00270022c0114009f04f30027c149c009f036700274011600ba00458042801160bd20045800a8011600220045800b80116007e004582f2801160296004581e980116004e0045802480116004a004580228018e123e006382118018e1076006384718018e09ee006380718018e0332006380448018e0222006380908018e0af2006380368018e101a006384648018e01be00dc8027c23e4009f04250027c0f4c009f00490027c0114009f089d0027c0a9c009f08270027c09ec009f04230027c0e3c009f030f0027c013c00c7006d0031c211c00c708b10031c077c00c709c30031c07b400c700b30031c267400c705f504124013e0756004f81c68013e071e004f815d8013e051a004f83438013e01e2004f80668013e02ea004f80318013e0d1e01608022c23e4008b02bb0022c25c4008b06870022c0114009f04f30027c149c009f03af0027c0324009f09770027c05d402c10045847c8011612e2004581468011608220045815d8011607a6004584628011607a200458212801160e0e0045841d8011606be0045827b8011611760045843d8011609f6004581b0801160a4e0045827f801160f0600458263801160a46004583ac801160eb60045849b80116131200458298801160ee2004580b08011602d6077e800ec23e4003b0025000ec0f4c003b0027000ec0054003b0011000ec0174003b0085000ec17a4003b0017000ec00fc003b05e5000ec0124003b014b000ec2314003b0295000ec247c003b036f000ec0394003b006f000ec149c003b04f3000ec1c1c003b08e3000ec0d7c003b0971000ec22ec003b001d0022c0114009f03610027c11dc009f07830027c0034009f075b02984009611f2002581e980096004e0025800a8009600220025802e80096010a002582f480096002e0025801f800960bca002580248009602960025815d80096104e0025813d80096052a0025848f8009600ca00258027800960132002580128028608a600a181b78028600de00a184718028609e600a1829480286092600a184c280286012a00a1804e8028602de00a183e5802860d1e01608012c0f4c004b00270012c0054004b00110012c0174004b00850012c17a4004b00170012c00fc004b05e50012c0124004b03730012c0dc4004b046f0012c0b2c004b00d50012c027400490099848f802660856009982148026612e20099838980266127a0099833980266013200a182618028606e600a181b88028606ee00a181658028610be02cc804cc247c0133093d004cc17a401330085004cc0a54013300e5004cc011401330477004cc26140133000d01784013e11f2004f80328013e07a6004f80138013e002a004f80088013e00ba004f80428013e0bd2004f800b8013e007e004f82f28013e0092004f80a58013e0576004f84138013e04f6004f81e88013e123e004f82128013e009e0099827f80266098e009984888026613560099821b8026608a6009981af802661176009981b0802660f06009982918026600de0099845b8026611ba009984b88026612ce009984c4802660ee20099834380266127a009982678026602c2009980b581df200df091f0037c039400df04230037c066400df01110037c012c00df05790037c20340185) (ReplayFast.packedGroup 3 0x193000ec17a4003b0085000ec0054003b02c5000ec009c003b03d1000ec247c003b08fb000ec1094003b0423000ec0074004b04f30012c149c004b07bd0012c029c004b03610012c06d4004b01750012c15e4004b07830012c2054004b00ef0012c148c004b001f0012c17cc004b094b0012c194410f9001f83d88111a003b08f9000ec0074003f03d3000fc251c003f0015000fc1914003f0641000fc0b14003f0295000fc108c003f0011000fc248c003f0027000fc1094003f03d1000fc147c003f0707000fc20ec003f035f000fc13dc003f08bb000fc13ec003f0361000fc13fc003f0783000fc131c003f0523000fc007c004b0025001fc1444007f05f3001fc111c007f0969001fc05c4007f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f9000bc0054002f02c5000bc0f4c002f0947000bc0214002f05e9000bc0094002f001d000bc005c007f04f3001fc149c007f03b1001fc0e3c007f030f001fc17ec007f0639001fc252c007f0651001fc065c007f092504934009607a60025848f8009602b2002580aa800961296002582f98111a003b08f9000ec0534003b03d3000ec251c003b) (ReplayFast.packedGroup 0 0x2f))))
def a14 : List (Nat × Nat) := [(10,0x10007282e80d602d), (11,0x55507282e80d602d), (15,0xb803c01ca08003e81b80a002d), (55,0x7282e80e206e03601ac0b605001e00ec05400b)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x110022c0f4c008b02950022c247c008b043f0022c108c008b001d0022c02c4008b019f0022c15d4008b00e50022c0254008b00e30022c130c008b02810022c122c008b08e30022c133c007f05d9001fc0674007f02ad001fc0464007f052f001fc07940f15001d801780076123e001d824280076002a001d8013800760b76001d823c8007610c20320800bc23e4002f002f000bc247c002f07fb000bc0cf4002f033b000bc0bd4002f0335000bc0cb4002f031f000bc17bc002f05d9000bc124c002f05d3000bc1784002f0627000bc125c002f00d302f84005611f20015800880056004e001581e980056123e0015821480056084e00158212800560572001582358005602b2001580aa8005602b6001582ce80056088e0015800a8005e115a001784378005e0f36001782fc8005e0be60017838c8005e04ea001784078005e113a001782cc8005e04aa001783a68005e04b60017820e8005e005e001783fd8005e067a001784648005e06760017824e8005e0cca0017814c8005e0d320017817a8005e066a0017824c8005e0bde0017827b8005e0bb20017827c8005e0ba6001782f08005e0b5a0017824b8005e0c4e00178069817c2002b08f9000ac247c002b0155000ac111c002b03db000ac0f8c002b059d000ac056c002b0159000ac11ac002b02b9000ac0044002b0027000ac0f44002b03d3000ac0a54002b043f000ac141c002b0421000ac108c002b048f000ac1094002b094b000ac1444002b033f000ac148c002b0839000ac1c7c002b0689000ac016c002b0783000ac173c002b063f000ac18dc002b07f5000ac0c04002b04d1000ac1d44002b05eb000ac2614002b00f9000ac17bc002b009d004a40046004e0011814a80046123e001182118004600220015849180056002a001783208005e0c8a0017800b800760572001d80ac8007602aa001d80ad80076088e001d82f980076089a001d819f80076093a0208800bc23e4002f0017000ec0054003b0641000ec0b14003b0011000ec209c003b027b000ec009c003b091f000ec108c003b001d001fc17cc007f05f7001fc17ec007f0447001fc1794007f014b001fc00fc008b00850022c01140097004b0027c0424009f03730027c114c009f00e50027c0e1c009f000d0027c15fc009f09430027c007c009f06870027c04140061004b82238012e123e004b82118012e06aa004b81718012e020a004b82298012e02c2004b8072815fa008b08f90022c00fc008b00850022c0054008b001d0022c17cc008b04470022c052c008b05fb0022c17dc008b00170022c0044008b08270022c09ec008b091f0022c10fc008b03e50022c064c008b01990022c0d54008b07590022c0b8c008b01050022c1e0c008b04530022c0d84008b00530284400fe11f2003f800a800fe003a003f82f9800fe088e003f80a5800fe0bca003f82fd800fe0bee003f82fe800fe002e003f8162800fe0022003f8413800fe04f6003f81e8800fe123e003f8211800fe05aa003f81a3800fe099a003f81a6800fe0696003f81a4800fe08a6003f8263800fe127e003f8082800fe010e003f8072800fe086e003f80bd800fe0afe003f81af800fe0322003f845b800fe11ba003f84b8800fe0b92084a800ec23e4003b0017000ec0054003b0647000ec1904003b02c5000ec0044003b0827000ec09ec003b0027000ec247c003b0425000ec0074007f003f0022c0634008b004b0022c0b54008b04530022c021c008b00450027c21dc009f09710027c22d4009f089d0027c211c009f08b10027c077c0931004b800e8012e007e004b80c68012e029a004b800a8012e058a004b80138012e123e004b82118012e010a004b83288012e008a004b80d38012e0b6a004b80778012e0afe004b800f8012e0fa6004b831f82492008b001d0022c00fc008b018d0022c0534008b05ef0022c005c008b00110022c0a54008b091f0022c108c008b01b10022c15dc008b00e50022c130c008b03730022c0ddc0125003f847c800fe003a003f80a6800fe0bde003f8160800fe002e003f800a800fe0c8a003f8321800fe058a003f82e7800fe0022003f8413800fe04f6003f81e8800fe07a6003f848f800fe087e003f8158800fe084a003f8211800fe069e003f8172800fe0a22003f8042800fe0326003f8229800fe0a46003f8072800fe0f06003f82bf800fe0af6003f82be800fe06c2003f84ab800fe033a003f845d800fe003e003f81af800fe0c7e003f831d800fe0e0e003f821b800fe0f02003f81ad800fe098e003f8089800fe0232003f8319800fe09fe003f825b800fe0a5e003f81a0800fe0fbe003f80ec824a2003b08f9000ec005c003b0015000ec0044003b0827000ec09ec003b03d1000ec247c003b043f000ec1094003b001d001fc0d3c007f035d001fc0b94007f0511001fc0214007f05e9001fc18dc007f0639001fc114c007f0523001fc111c007f0781001fc0394007f0783001fc052c007f0105001fc0d84007f0053001fc01bc0a11001d847c80076002e001d800a800760c8a001d8162800760022001d84138007604f6001d82128007607a2001d828f80076123e001d821180076004a001d800e800fe05aa003f81a3800fe099a003f81a6800fe08a6003f8263800fe0c6e003f831c800fe0d4e003f8043800fe01ca003f821b800fe12a2003f8223800fe0692003f81a5800fe06be003f80a5800fe12d2003f82bf800fe032a003f845b800fe11ba003f8498825c2004b091f0012c10fc004b012f0012c04ac004b048b0012c2494004b03610012c18e4004b075903c14007611f2001d80cb800760ca2001d82f480076010a001d800b80076002a001d8162800760022001d84138007604f6001d821f80076124e001d80d380076035e001d800e800960c7e0025831b8009606aa002583ac8009605c6002583c18009608a6002581b0800960716002583be8009612e20025802581422003b01bd000ec247c003b0423000ec111c003b05e5000ec052c003b0161000ec20540aed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d812f80d62002f08f9000bc0aec002f0011000bc009c002f03d3000bc247c002f0429000bc109c002f0425000bc0b0c002f08ad000bc21bc002f079b000bc17e4002f05f3000bc1704002f0719000bc0934002f0275000bc203c002f089d000bc1664002f0255000bc1d34002f02bf000bc096c002f041d000bc00bc002f02a5000bc1274002f0665000bc0a64002f0699000bc1264002f0017000ec0024003b0485000ec0074008b00450025c02a4009703550025c0bfc009703310025c174c092d0009800a80026123e00098013800260b76000981e98002600da000980048012e015204788022c23e4008b014d0022c17bc008b00830022c1094008b089d0022c0a9c008b002f0022c0054008b) (ReplayFast.packedGroup 2 0x8b07590022c1e0c008b03610022c22ec008b035f0022c0aec008b091f0022c16bc008b074d0022c1a64008b02ff0022c0cc4008b05d10022c23d4008b0773025d40076087e001d815880076084a001d848f800761292001d81ae800760856001d82138007610ee001d837480076058a001d83f8800760c9a001d815e800760b96))))
def a15 : List (Nat × Nat) := [(4,0x2aa839413c09003801ac05e02d), (8,0x7282e80d602d), (10,0x7281bc0d602d), (11,0xff07883940d602d), (14,0x17e07f03f01ca0cf03e01e80dc01f), (18,0x10107281fc0f805f), (31,0x2d305f01f80bb050023011607d03d01b00c203c), (34,0x11008003f01e20e506781f005a01f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b90031c0bcc00c704f30031c124c00c706f90031c006400c7052f0031c125c00c7023d0031c174c064d004f847c8013e004e004f815d8013e004a004f80098013e0c6e004f838f8013e005e004f82128013e0852004f81608013e1226004f82158013e0e26004f844e8013e002e004f800a8013e0022004f848f8013e009e006384228018e065600638029823b2009f00270027c18dc009f071f0027c00bc009f02bb0027c247c009f05af0027c0a64009f042b0027c10a4009f02c10027c244c009f02730027c0ab4009f04670027c0afc009f074d0027c0094009f00170027c0054009f05bb0027c0f4c009f02950027c10fc009f02b10027c1094009f04790027c2524009f08c90027c0bd4009f04fd0027c0cfc009f04f70027c210c009f04ff0027c20ec009f03170027c131c009f04f30027c08f4009f00190027c0cec009f0649044040096123e00258323800960cca05ae8009c23e4002700170009c0aec002700150009c0044002700270009c1084002704230009c123c002704250009c0f44002705210009c247c002700130012c013c004b035d0012c1d64004b02e30012c014c004b07830012c0cf4004b08390012c1c7c004b06890012c093c004b005b0012c25e4004b060b0012c1fd4004b05cf0012c18fc004b063b0012c009400c709570031c113400c702ff0031c209c00c703550031c144c00c702230031c124c00c701f90031c0fd400c700f90031c0d1400c704990031c06ac00c701830031c1b1c0651004f847c8013e0026004f800b8013e0576004f800a8013e0022004f814f8013e004e004f81e88013e07a6004f848f8013e0852004f82128013e0846004f80a68013e009e006384b88018e00ce0063844e8018e09ee006384208018e108a006382638018e059e006381958018e064a0063821b8018e031a006382ed8018e06be0063845d8018e116e006381b08018e01c6006380958018e0f06006384738018e00a60063818f8018e10720063838f8018e0d12006381278018e04120063846b8018e0526006382bb8069a00a705ed0029c020c00a7048503774013e029a004f82f78013e002e004f815d8013e002a004f848f8013e004e004f82dd8013e07a6004f821f8013e0562004f82128013e08f2004f84a48013e009e005380298018e0bb60063802e8018e0356006380e08018e033a006382578018e00c6006580178019609fa006584648019609fe0065827b80196098e0065841d8019609e600658032802160b5e008583a68021605320085817a802160ba20085800c8259200cb04fd0032c13fc00cb04c70032c10dc00cb035f0032c176c00cb06450032c18fc00cb09530032c0cec00cb0113046e4018e11f2006380d58018e123e0063849e8018e002a006380088018e004e006382118018e10720063838f8018e0d12006381278018e00b6006383058018e0412006383fa8018e0b9e0063831f8018e089a006381498018e0fc2006381528018e0aee006380118018e01ca006381658130a00a708f90029c247c00a7093d0029c005c00a700150029c004400a700270029c0f4400a704250029c108c00a702e50029c144400a7033f0029c148c00a708390029c1c7c00a706890029c093c00a7005b0029c182c00a707830029c082400a707f50029c18fc00a703010029c255c00a702930029c130c00a709850029c1f8400a705eb0029c039400a7057302244013e11f2004f848f8013e127a004f800b8013e0022004f80138013e07a2004f821f8013e0a0e004f81588013e084a004f80c88013e031a004f825b8013e0a22004f819f8013e0a46004f841c8013e0e3e004f83448013e049e004f802d8013e0f06004f83fa8013e058a004f831f8013e0c76004f81808013e12ae004f84c28013e0fc2004f82688013e06b6004f82f58013e0892004f809d8212a002700170009c0aec002700150009c0044002700270009c0f44002703d30009c247c0027043f0009c0ac4002704250009c02b4002700a90009c02c40027013f0009c067c002701b30009c012c002705ef0009c05340027004f0009c16bc0027074d0009c1c7c002702990009c1a640027002f0009c014c0027093d0009c2524002700630009c06440027018d0009c12c4002703110009c0d4c002703010009c0cfc002703330009c002c002700130032c174400cb07730032c16a412050063848f8018e127a006380178018e029a006380d98018e01520063800a8018e08460063802e8018e06020063819f8018e0666006382e88018e01060063824b8018e102a0574802ec176c10ed0053847c8014e029a005380d98014e002a005380088014e004e005381e98014e123e005382128014e0846005384b88014e00ce0053844e8014e09ee005384228014e1192005381958014e01060053830d8014e031a005382ed8014e0aea005380778069a009f08f90027c0a7c009f03d30027c247c009f04250027c0b14009f063f0027c18ec009f004f0029c25c400a7089d0029c210400a708450029c131c00a7032b0029c0c9c00a703250029c10dc00a7018d0029c049400a7035f0029c21d400a70113045b4013e07a2004f848f8013e084a004f80278014e06be0053845d8014e06c2005383c18014e0a46005382888014e031a08768027c247c009f043f0027c0ac4009f04250027c013c00a708770029c067400a707810029c0d6c00a701130029c172400a704430029c212c096d004f848f8013e087e004f81588013e084a004f80c88013e031a004f825b8013e0f02004f81ad8013e0b92004f82218212a009701b30025c02a4009700170025c0054009700110025c009c009704210025c108c0097048f0025c1094009703d10025c1484009703d30025c247c0097043f0025c0ac40097035d0025c1d64009707830025c0d84009708bb0025c0d7c009704370025c131c009704ff0025c13ec009704f70025c019c009709490025c192c0097001d0025c06540097048b0025c0114009702c50025c18ec009701a50025c06040a25) (ReplayFast.packedGroup 3 0x8583748021609e60085832680216057a0085812f81fa200fb08f9003ec247c00fb093d003ec109400fb0407003ec101400fb06f9003ec174400fb08f5003ec019400fb0107003ec040c00fb04bb003ec141400fb035f003ec131c00fb08bb003ec13fc00fb04cf003ec13ec00fb023d003ec13dc0f91006582248019600fa006580058114a00c708f90031c013c00c700a90031c009c00c702bb0031c009400c700130031c18dc00c7071f0031c00bc00c7091f0031c16bc00c706990031c0a6400c704250031c10a400c702c10031c244c00c7042b0031c1c4c00c7089d0031c1d3400c702730031c005c00c700110031c0a7c00c703d30031c019c00c708410031c211400c708c30031c131c00c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13800b8004e12260013800a8004e123e0013821f8004e0562001382158004e0852001382138004e084a001380098013e0582004f831b8013e08ce004f81398013e0b5e004f83a68013e0e3e004f815f8013e0b96004f814c8013e0d32004f80178013e009e006380548018e036600638031801f61292007d803e802160602008583828021610ee) (ReplayFast.packedGroup 0 0x4e004e0013815d8004e004a))))
def a16 : List (Nat × Nat) := [(9,0x55407883940d602d), (18,0x72833c142070), (37,0x9783f01e20e505001f00d602d), (41,0x55409701fc0dc06b02780bc05a004), (46,0x5f80fe07d03d01b809e01f), (50,0x2aa04401ca0a8048014006002d010004401c004)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66f0042c1c4c010b02730042c2274010b023d0042c0a9c0e9d007d8212801f60a46007d83ac801f610de05108009c0024002704470009c052c002705e50009c0054002700110009c0f4c002700210009c012c0027001300b04012e123e004b823e8012e01fe00808010c23e4004306610010c175c0043094b0010c21bc0043030f0010c1d64004305270010c1e0c004304f30010c0d84004307070010c22ec06bd0013847c8004e00260021800480086088e0021800a8008600220021848f80086004e002182dd80086084a002181e8800860a3e002181e98008602d6002180b38008602e2002180de8008602de0021823c800860ff60021841c80086009e002180108012e0586004b83308012e0262004b83258012e10ee004b815f8012e07ce004b80c68012e032a004b8025801f60fb2007d8293801f609e6007d8383801f61076007d8471801f606be007d827b801f60822007d845d801f609f6007d81b0801f609fe007d81b1801f60f06007d8263801f60a46007d83f7801f60eb2007d849b801f60d4e007d849c803b2009708f90025c004c009700090025c111c0097014b0025c1794009700270025c0f4c009708c50025c13d4009702950025c10fc0097042b0025c10a4009706910025c1a54009705d10025c1724009700950025c1f9c009702810025c201c009703550025c133c0097031d0025c1bec0097023b02844008611f2002181e9800860026002180b380086002a0021848f80086004e002182dd8008602e20021823c800860ff6002180278008600220021800480086088e002180a5800860042004b83058012e1072004b80b78012e0bca004b814a8012e1296004b81288012e1302004b81048012e0fea004b8025801f60526007d8413801f60bee007d81f9801f600fa00858348802160ba2008583f080216012a008581408075a00fb08f9003ec0f4c00fb0015003ec004c00fb091f003ec009c00fb05bb003ec05c400fb0479003ec1fec00fb094b003ec094400fb0839003ec004400fb060b003ec059c00fb004f003ec260400fb07f5003ec209c00fb01f7003ec01dc00fb0009003ec111c00fb014b003ec012c00fb05fd003ec03b400fb05dd003ec0a4400fb016d003ec179400fb0147003ec01ec00fb03f3003ec17dc00fb02c5003ec082400fb0293003ec21bc00fb0021003ec05bc00fb017b003ec231400fb04f5003ec0a5400fb0063003ec1f9c00fb01d7003ec0a0400fb0095003ec17bc00fb0355003ec049c00fb084b003ec1f1400fb080900404013e11f2004f84628013e09ea004f83458013e0d1a004f83f38013e00ee004f82e88018a009708f90025c0f4c0097094b0025c1094009708ad0025c1fec0097060b0025c0944009702750025c121c0097026b0025c22740097025b0025c20e4009709810025c1fd4009708270025c09ec009701f70025c012c00ed0021847c8008607a6002183fd800860c160021841c80086084a00218323800860cca002180108013e1296004f81288013e1302004f83fa8013e104e004f813d8013e03f2004f80fb8013e00ee004f84568012e11f2004b841c8012e0c16004b81e98012e1296004b81288012e1302004b81488012e02e6004b81e88012e123e004b82128012e0846004b800d8012e090e004b813a8012e01ca004b80718012e01c2004b81358012e057a004b80408012e113a004b81ca8012e0726004b81538012e04b2004b82c78012e01da004b82ee8012e071a004b81c88012e017603088010c23e4004306630010c0a3c004306470010c06f40043016b0010c0f4c0043091f0010c10ac004304290010c1984004301310010c192c004308770010c1f64004302bf0010c0634004305270010c119c004307590010c13cc004307830010c1c1c004303610010c22ec06bd0013847c8004e0012001382238004e0296001382f28004e002a001380088004e004e001381e98004e118a0013827a8004e07a20013848f8004e0562001382128004e0846001384b88004e00da0013844e8004e108e001384588004e0c12001384ce8004e054e001384228004e0e9e001383238004e051e001383328004e0cce001383358004e0c06001380408004e1316001383f38004e00260021800b8008602c2002180b380086000e002182d9800860036002184a58008611a2002182988008606060526800dc0a5c00370251000dc121c00370209000dc0afc0037029302bf4005e0cc2001784018005e04a2094a8009c23e4002703d30009c2314002704f50009c01b4002700110009c009c002704250009c25c40027089d0009c2114002706670009c1f9c002700090009c111c0027098b0009c0a9c002706090009c22c40027099d0009c1d3c002700810009c19ac0027028f0009c052c002705e50009c00540027091f0009c1fec002700830009c006c002700070009c02a4002701670009c203413290007836c8001e004200078003814ca001308f90004c0044001300270004c0f4c001304250004c0aec001300250004c004c00130009000bc01b4002f084704d74002611f2000981e980026002e00098009800261296000980138002605760009801280026002a0009848f800260b760009814680026009e00098162800260c6e000980048012e00b6004b83fd8012e08f2004b80d98012e0096007d80c6821da001308f90004c004c0013028d0004c013c0013063b0004c03b4001306370004c18fc001306450004c0b14001303d30004c005c0013094b0004c192c0013043f0004c0ac4001304250004c247c001309490004c0aec001300150004c0044001300270004c2314001304f50004c1f9c00130009003ec1f8400fb05eb003ec1fec00fb0839003ec093c00fb0979003ec1fd400fb0827003ec07e400fb01f7003ec01dc00fb05dd003ec018c00fb00d3003ec06ac00fb05f1003ec069400fb05ef003ec060c06890063848f8018e11ea006383b980202009f08f90027c004c009f02bb0027c009c009f03d30027c1d34009f071f0027c00240ff5) (ReplayFast.packedGroup 3 0x9382638024e09fe0093827d8024e0126009983378026610de009983898026604e60099828a80266113a0099811e80266046200998222802660a5e0099836e802660b9a08428049c23e4012703d10049c00440127007d0049c1e0c012703610049c22ec0127035f0049c10dc012704c70049c13fc0127044b0049c009c012704410049c004c012700150049c247c012705bb0049c1084012704230049c123c0127043f0049c1094012707510049c0d64012705f90049c02240127089d0049c142c012709710049c09ac012707710049c0a340127093d0049c09dc012707650049c094401270479027e402260856008982138022604b20089811880982010b08f90042c10ac010b04290042c1094010b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9380138024e0842009382118024e091e009382128024e07a2009382908024e07a60093814a8024e087e009382838024e123e009382158024e0852009380b08024e101a009381628024e0d1e009383308024e0cbe0093832e8024e0bae0093803e8024e0f06009381b08024e09a20093845d8024e0882009381af8024e0e0e009382258024e086e) (ReplayFast.packedGroup 0 0x24e11f2009380048024e088e009380a58024e0bca0093800a8024e0022))))
def a17 : List (Nat × Nat) := [(3,0x2d404401380980480140092030016808002200e), (4,0x7883940d602d), (9,0x2aa83940d602d), (11,0x15541ca0e006f035c19e0b005782040e2022), (13,0x2e210007f83a81bc0cf05f02c015e08e03701b00d604a), (16,0xaaa0e505d82040e2022), (37,0x55507281c40a2022), (39,0x2aa84401ca0b105780b404401f), (49,0x555088039405a029011008003e011), (62,0xe820e505d81f80f8072), (66,0x8003f41ca0e105d81f009a022), (68,0x4001fe0f907283841ae078), (73,0x17007281ac0a002d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd81af80036116e000d8071800360322000d842c80036086a000d8392800360afe000d828280036055a000d81e0800360226000d804180036010e000d80188003608a6000d82fb8003611c2000d806d800360142000d8249822520017091f0005c002c001b012d0006c1dc4001b000d000dc13fc003704c7000dc244400370437000dc237406bd000d847c80036123e000d800580036024e000d821f800360f2a000d8267800360bee000d80138003601de000d800a800360006000d80b8800360b76000d823c800360022000d82fc80036084a000d845680036052a000d800480036088e000d80a5800360bca000d80b7800360bde000d8443800360342000d81e9800360846000d827e800361072000d800d800360d16000d8050800360ba2000c8005c23e4001700270005c0054001700090005c111c0017014b0005c000c001700110005c17e4001701710005c247c001705bb0005c11e40017006b0005c175c001705ef0005c05bc0017017b0005c1794001702950005c002c012706450049c191c012705f70049c024c015b00a90056c0a14015b083d0056c131c015b04ff0056c13f4015b02510056c1b24015b06cb0056c1fd4015b02930056c209c015b00950056c0fcc015b028100eb4002e11f2000b80138002e002a000b80048002e088e000b80a58002e0006000b80088002e0bf2000b80b88002e123e000b82dd8002e08f2000b80358002e084a000b84568002e052a000b82f28002e02de000b82f78002e110e000b82eb8002e02f6000b80098002e0846000b8005802b6012600ad841e802b6015200ad8263802b609fe00ad827e802b604a200ad8345802b6003600ad83fa802b601ca04c28054c247c015304070054c1014015309110054c10dc0153035f0054c22ec015304cf0054c1724015307a70054c1154015307bf0054c14140153010b046e4024e004e0093800a8024e0012009382238024e0296009380018024e0022009382fc8024e02e20093848f8024e0b760093823c8024e00d60093814a8024e0bca009380b78024e0bde009384438024e0bae009380bd8024e080e009382028024e0fc2009380068024e09fe009382638024e12220093821b8024e012600a981af802a605f600a983d3802a608aa00a983df802a60a0a00a9808582372001b08f90006c009c001b00150006c0024001b04470006c052c001b00030006c0044001b05f90006c05c4001b091f0006c16ec001b04790006c01ac001b00130006c24f4001b01670006c1794001b03d30006c13ec001b04fd0006c13dc001b08390006c0944001b083b0006c13cc001b07050006c1f2c001b00650006c2614001b068d03fa4002e004e000b800a8002e0012000b82238002e0296000b80018002e0022000b82fc8002e02e2000b848f8002e0b76000b823c8002e00d6000b80098002e127a000b814a8002e0bca000b80b78002e0bde000b84438002e0342000b80b38002e02d6000b81e98002e001a000b80508002e0ba2000b82248002e092e000b80498002e00ca000b8005802a6098e00a98229802a609fe00a983b7802a609fa00a98384802a60d1a00228050c23e4014302af0050c17e4014304250050c22b4014302c10050c2314014307050050c0bd4014304f30050c0944014304870050c09d4014302bf0050c09ac014307250050c2274014308e30050c0ab4014301170050c104c014305310050c18140485009380018024e02ce009380098024e0012009382238024e0bca009382e882592001b08f90006c009c001b00150006c0024001b04470006c052c001b00030006c0044001b05f90006c05c4001b091f0006c16ec001b04790006c01ac001b00130006c24f4001b04250006c22b4001b02950006c1794001b016f0006c17bc001b08870006c175c001b02c10006c0684001b01790006c2384001b06dd0006c0ab4001b07750006c1c94001b00f70006c0afc001b04b10006c23fc001b02770006c104c001b02510006c2274001b04fd0006c2324001b02390006c13fc001b04f70006c1f24001b04c70006c0034012709370049c1db408a5006b847c801ae084a006b8456801ae07a6006b848f801ae0846006b8203801ae080a006b840a801ae0922006b84c5801ae020a006b8246801ae098e006b841e801ae06be006b827f801ae1176006b827e801ae099e006b8345801ae0bee001a8001c23e4000700130001c0024000704470001c052c000705e50001c0054000700110001c009c000703d10001c0f4c000702950001c247c000704250001c101c000704050001c024c000705b50001c03ac000704910001c262c000701050001c1234000704c70001c0d7c000704ff0001c22ec000704fb0001c0d84000704cf0001c13dc000707830001c1104000706010001c20ec000705230001c019c000700490001c0b04000705ef0001c01ac000708e10001c263c000702ad0001c22740007041f0001c08e40007052f0001c1a540007085d0001c0274000705110001c17e4000702770001c0944000704fd0001c206c000700030261402760582009d8161802760c96009d80c6802760f0a009d80e081c9200d708f90035c0f4c00d700270035c005400d700090035c111c00d705e50035c024c00d700490035c17bc00d702c10035c052c00d700990035c059400d704250035c247c00d704070035c101400d704910035c131c00d704ff0035c13ec00d704f70035c004400d7098b0035c041400d7048d0035c0d7c00d708bb0035c133c00d706010035c019c00d703d10035c0d8400d707830035c148c00d7083d0035c03fc00d7047d0035c16d400d702950035c0ac400d7042d0035c191400d705f70035c18f400d708070035c144400d709350035c0a0400d7064b0035c063400d701470035c1e1400d701b10035c070400d708870035c168c00d704af0035c18cc00d70587003540126123e004982468012606be0049845d8012606c2004983c180126020a00498267801260092009d831c81d62013302c5004cc175c0091) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd842c81f22001708f90005c0a54001700090005c111c0017014b0005c1794001700030005c05bc001705ef0005c221c001701670005c004c001700110005c0a7c001700270005c0f4c0017091f0005c10940017000b0006c25c4001b089d0006c0034003704c7000dc13fc00370841000dc13ec003704f7000dc20ec0037091d000dc13cc00370073000dc199c0037081303824003611f2000d80058003612e2000d8008800360bf2000d814a800360012000d8223800360296000d82f2800360006000d80b7800360bde000d8443800360bae000d8160800360342000d800980036002a000d80138003607a6000d848f80036084a000d821180036080e000d8202800361222000d821b800360922) (ReplayFast.packedGroup 2 0x3611f2000d81e880036084a000d8288800360a46000d83c18003606c2000d845d8003606be000d821b80036098e000d827f8003609f6000d827b80036123e000d822380036091a000d82eb80036087e000d84b8800360656000d8284800361162000d830480036133a))))
def a18 : List (Nat × Nat) := [(1,0xb803940d602d), (5,0x1fe0e503f01f40d602d), (6,0x3f81e00e506782ec0fc07d03701ac06001e), (36,0x72833c0f80710370144060022), (76,0x72833c1020710370144060022), (78,0xfe07d03881b00d605e02e013c07801f), (80,0x17c08003fc1ca0e106782ec12007e03e81c40d803c0170088020004), (84,0x6730b003941c008003e81780a001f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e50030c012400c3091f0030c004c00c3093d0030c003400c304c70030c189c00c305010030c1a0c00c3067f0030c003c00c3012d0030c05e400c300e30030c03dc00c301710030c16ec00c304790030c13fc00c304fd0030c20e400c304fb0030c0a3400c3016d0030c05ac00c3014b0030c108c00c304070030c130c00c304530030c080400c300db0030c0e0c00c303810030c0dec00c306c10030c12ec00c300610035c13e400d703cd0035c0f1c00d7007f0035c15fc00d7008b02b64003e11f2000f80138003e002a000f80018003e02e2000f848f8003e0b76000f80028003e08f2000f80088003e0012000f82238003e0016000f81e98003e0bca000f80248003e0026000f849e8003e001a000f82638003e09fe000f827e8003e1072000f80b78003e0296000f81e88003e052a000f821f8003e00d6000f833e8003e0c96000f803e8003e0f06000f81b08003e1176000f82848003e0916000f83ca8003e06be000f8007801ce0c6a00738072801ce07d200738261801ce012a007380f5801ce0402007381408071200d708f90035c004400d700150035c002400d704470035c000c00d7000b0035c0f4c00d700270035c179400d700490035c001400d7091f0035c004c00d7093d0035c003400d704c70035c13fc00d704fb0035c13dc00d7028d0035c0f4400d7043f0035c141c00d704250035c01ac00e7007d0039c1e0c00e703610039c22ec00e705090039c122c00e707950039c0d7c00e709410039c0a3c00e706910039c1a5400e705d10039c172400e7000f0039c1f2400e707e30039c134400e700e50039c245c0985006b80bd801ae037a006b848f801ae087e006b8215801ae0852006b8161801ae0cc2006b8098801ae10ee006b8046801ae1136006b815f801ae0776006b8245801ae06c2006b83c1801ae0eb2006b8337801ae08ce006b837d801ae0c72006b8156801ae100a04ce8006c06f4001b03d10006c247c001b09110006c10dc001b035f0006c22ec001b03610006c1e0c001b007d0006c0b0c001b06610006c04c4001b064b0006c21dc001b008d0006c226c001b01950006c0eec11b90005847c8001607a60005801380016002a0005800480016088e000582f280016001600058024800160006000580bd8001602f2000580b680016037a000580b8800160026000580a58001600220005848f8001608460005820380016080a000584b880016001a0005819480016064a000582d68001610de0005827b8001606560005827d800160cc2000580298001609fe0005846480016098e0005841c80016086e000581af8001611760005845b8001601c6000580ca800160256000582bf80016034e0005814980016010e0005833f800160d06000583278001608a60005845f800160d820005846180016000a006b8282801ae0e8e006b8267801ae0c7200848002c036c000b01490002c001400d700f70035c0df400f5000d847c80036084a000d84b880036113a000d81e980036004e000d800a800360012000d8223800360bca000d8005800360092000d80018003602ce000d8009800360022000d848f800361162000d830480036133a000d8422800360cce000d8147800360c06000d8006801ae098e006b827f801ae09f6006b827b801ae0f92006b84b5801ae0dc202ee8006c0f4c001b00270006c0054001b00090006c111c001b05e50006c002c001b00490006c000c001b017b0006c059c001b00130006c247c001b09110006c10dc001b09650006c0d7c001b02fb0006c0bc4001b08b70006c197c001b011502de4002e11f2000b80018002e02de000b80d08002e037a000b80b88002e0026000b80048002e088e000b80a58002e0bca000b800a8002e0022000b80138002e052a000b848f8002e084a000b82118002e0582000b82f78002e0bae000b84438002e0016000d816180036031a000d80298003610ee000d839280036095e000d84b880036113a000d821980036001a006b81af801ae1176006b845b801ae01c6006b8095801ae022e006b8089801ae0afe006b80d3801ae099e006b8149801ae010e006b8151801ae0c9e006b8261801ae0036006b818c801ae062e006b8189801ae03c2006b841c801ae0c060908800dc184c003701e504314003611f2000d821280036002a000d800180036037a000d848f800360012000d8223800360bae000d800580036031a000d843b8003612e2000d844e80036052a000d80a5800360bca000d80b7800360bde000d84438003602ce000d8009800360022000d814f80036004e000d81e980036086e000d82638003609fe000d84208003609f6000d827b80036123a000d8039800360cce000d840981f8a001708f90005c0a54001700090005c111c0017014b0005c1794001700030005c05bc001705ef0005c221c001701710005c004c001700150005c00440017091f0005c009c001705bb0005c0f440017043f0005c0ac4001704250005c002c001b05110006c148c001b07830006c0d84001b08bb0006c0d7c001b000d000dc24f400370949000dc11e40037033f000dc20e40037001b0035c142400d7048b0035c003c00d706350035c039400d703e90035c130c00d700950035c080400d701eb0035c0a040389000f848f8003e0012000f82238003e091a000f814a8003e0296000f82f28003e0006000f80b78003e110e000f80bc8003e0026000f800a8003e01ee000f83b68003e01b2000f82628003e08a6000f825d8003e07e2000f80438003e110a000f8007811da0037043f000dc0ac400370425000dc247c0037000b000dc009c00370011000dc005400370009000dc111c003705e5000dc003400370949000dc004c0037093d000dc0f4400370511000dc148c00370783000dc0d84003708bb000dc0d7c0037048d000dc0a540037014b000dc000c0037016f000dc17bc00370887000dc175c003702c1000dc068400370179000dc108c003700e3000dc064400370435000dc03dc0037057f000dc12ec003700db000dc021c08a5) (ReplayFast.packedGroup 3 0x6180b8801860b76006180028018608f20061800880186001200618223801860016006181e9801860bca006180248018600260061849e80186001a006182638018609fe0061827e801861072006180bd801860296006181e880186052a0061821f801860a0e00618211801860cfa00618341801860c960061803e801860f06006181b0801861176006181af8018600c2006b813f801ae010e006b8023801ae08ee006b82bf801ae0502006b84c2801ae078a006b83f1801ae0dfe006b8345801ae100e04d08030c23e400c303d10030c004400c3000b0030c001400c3064b0030c01f400c307830030c0d8400c308bb0030c0d7c00c300150030c002400c304470030c000c00c303d30030c009c00c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4fb0023c13dc008f083b0023c05c4008f05bb0023c11e4008f04fd0023c20e4008f028d0023c05ac008f036b0023c09fc008f00870023c011c00d706d30035c131400d7005f0035c15ac00d707e30035c0a3c00d706210035c0a0400d7068b0035c14ac00d701c300eb4018611f20061848f80186001e0061807180186004e0061800a801860006) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe30023c0f4c008f00110023c0054008f00090023c111c008f00030023c002c008f00270023c1794008f00490023c004c008f093d0023c0034008f04c70023c13fc008f) (ReplayFast.packedGroup 0 0x8f08f90023c0184008f00050023c247c008f000f0023c04b4008f))))))
def a19 : List (Nat × Nat) := [(2,0xe503580b403c004), (5,0x7281f40d602d), (6,0x19cc2e20e505d81f00e206e035814003e00e), (7,0xe5035816805a004), (13,0x1f40be05d82a813a08b), (35,0xd380e503580b4016004), (48,0xe503580fc05a004)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4470005c20d40017092f0005c1c7c0017080f0005c0b8c001708670005c253c05c90009814580026000a0009814680026123e000982128002605be0009828f80026084600098210800260006000982258002606be0009845d8002606c2000981b1800260a3a0009821e800260982000981b4800261356000982638002609fe0009827d8002609ee0009841d8002609e6000983c180026005e000982378002606ce000981b88002606e60009814a80026025a00098020800261382000985028002605aa000980348002600aa0009804f8002600be00098340800260c96000984e68002600fa0009802d8002613b604468002c23e4000b002f0002c247c000b04250002c0b7c000b051f0002c108c000b04210002c000c000b044b0002c0d7c000b08bb0002c0d84000b03630002c1474000b043d0002c1304000b08390002c0da4000b09ab0002c131c000b04ff0002c13ec000b04f70002c20ec000b039b0002c0dd4000b03710002c25c4000b02cf0002c2274000b08b70002c22c4000b06590002c2674000b052f0002c0014001308410004c02bc001304990004c1404001302870004c076c0013052b0004c188c0013062b0004c267c00130057001d4001611f2000581b4800161356000582638001609fe0005827d8001609ee0005841d80016005e00058167800160cb20005848f80016084a0005816f800160a3e0005821180016084200058001800160896000581af800161176000581b08001606c60005828e80016087a00058260800161162000584ce800160a5e000581cd8001612e20005845b8001609e6000581b380016051e00058012800160c0600058333800160bca0005816b80016131600058294800160cbe0005809180016022a04588001c0a540007091f0001c1094000703d30001c009c000700110001c0054000700090001c111c000705e50001c052c000700030002c059c000b01bd0002c05bc000b000b0002c0124000b00050006c0dcc001b03710006c0ddc001b046f0006c26ac001b08870006c0b8c001b00970006c131c001b06910006c1adc001b06bb0006c21bc001b03e70006c13fc001b00290006c0b34001b02e50006c13ec001b02cb0006c21dc001b04f70006c184400cd00058005800160006000580de8001600120005822380016002a000580088001607a20005848f80016000a000d800780036001a001381af8004e1176001381b08004e0f060013803e8004e0cc2001380ca821da001b08f90006c0184001b00150006c247c001b00130006c0014001b093d0006c0f4c001b00270006c0024001b04470006c1794001b000b0006c0124001b000f0006c04b4001b00030006c05e4001b00e30006c03dc001b03ad0006c05c4001b05bb0006c11e4001b00110006c0034008f04c70023c13fc008f04fd0023c20e4008f016b0023c011c00d704c30035c114c00d700db0035c0e0400d704bb0035c169400d7074f0035c174400d707e30035c1a2c00d700c50035c087c00e9) (ReplayFast.packedGroup 3 0x7c10a4001f02e30007c09a40df5000d8002800360736000d82258003606be000d846e800360ee2000d848f80036084a000d816f800360a3e000d8211800360842000d8001800361176000d81b08003606c6000d828e80036087a000d8260800360f06000d84d580036098e000d827f8003609f6000d814a80036035a000d804f800360016000d815d800360bca000d83a58003613b6000d85018003600fa000d8437800360c96000d80c280232001708f90005c0e6c0017044b0005c0d7c001708dd0005c22dc0017002f0005c20e4001708bb0005c0d84001703630005c26ac001704c70005c1094001702df0005c147c0017))
def a20 : List (Nat × Nat) := [(1,0x3940d602d), (2,0x7280b403c005), (4,0x1ca05b016808003a005), (5,0x5f81ca0cf038016803e005), (6,0x23a0e505d816805a005), (7,0x3d01ca0dc06d82ec0f8005)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1296 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1296 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1296 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1296 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1296 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1296 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1296 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1296 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1296 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1296 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1296 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1296 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1296 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1296 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1296 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1296 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1296 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1296 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1296 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1296 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1296 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1296 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1296 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1296 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1296 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1296 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1296 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1296 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1296 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1296 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1296 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1296 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1296 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1296 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1296 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1296 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1296 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1296 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1296 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1296 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1296 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1296 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1296 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1296 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1296 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1296 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1296 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1296 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1296 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1296 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1296 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1296 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1296 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1296 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1296 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1296 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1296 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1296 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1296 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1296 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1296 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1296 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1296 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 57, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1296 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4089) : outRef i%2≠0 → outRef i/2<1296 ∧ newAt (outRef i/2)=i := by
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
            · have h := routePg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4089 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4089 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4089 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4089 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4089 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4089 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4089 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4089 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4089 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4089 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4089 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4089 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4089 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4089 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4089 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4089 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4089 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4089 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4089 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4089 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 16, newAt (1280+i.val)<4089 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1296) : newAt i<4089 → wantedMask (newAt i)=get4 s21 i := by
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
    · by_cases he15_18 : i<1152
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
