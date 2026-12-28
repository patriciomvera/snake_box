import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

namespace C6Carry
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
    let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x13a89cc4e49a2138ca7c3ec1f510fa4291d92c49594a7860c57718a8c3256329d14f156854866213489a0cbe65d32e09965381ec0f795a8b2a5680c216603785932c90190ad21dd0ef0a103cc35612f89786a234f12d89685c22df127893449824b10c884041c19b else 0x249b23892acc76634b6254c3471afb17d8ba36162e09f44f627a65889dd956caa0e9b19039ec5a62c31598a931597b4b5e5952b8952cc3e6132f596b4a90c846433239910cc72d52bc9678b3eb152ce9570ae08f12522c4c66c3309694b1a5402b91608af057c8f0) else (if page < 3 then 0x5772b6da80acf6a134f5a7ee9a50ca89d9b8a18512b365d3093e4c1261993898464d4ca26372f89754b665992a741ea0d5068808407a015a5e81140334c5b5ed2b4073749a5c72138cb354e3ecd438f37419a663a31a325cc70dac64a127092e4966669264930d24 else (if page < 4 then 0x84fbe5612044f22a9145f6b00381c8d2606902b814c03e0150078033f51f82fb77db3e19f0af840c64cde66731f98d4bf25bb2d061db0e5871332610b039820c136eab049828dd774eccc65b72a95d62e9574edb45d44cc26532eb96d4b365772a86b2abb55e4aef else 0x7d44309800c06601b009720b94854468167ca9555aaa5953ea9954bc0e206d037504a8153351608aec571f6096c4ba25b52e0fa38a33e89f3e7d23e99fb4fb27d63ea40ce0610323799bdcded0928651958cae658866bfb21970c8863987cc36fbc2c64299f32f98))) else (if page < 8 then (if page < 6 then 0x7acbd15e851bd8e0c6f23872569403ce2492f1f8d546b235724478cca05d691888c6c61e31cea68b945f24271568ad38e9c7ee3c71db7d1be70f587c43d24450f7928438a1c30e68704395b96d676b4c1520b105782d486643102568d352dab4d496aa477dab0cc0 else (if page < 7 then 0x1bc05d42c814f0a004c41d40d60bd04fc25e0ae8eab14def0f737b23d1de48f1b7803ae9d56e9e7493a21c9cdfd6f5b761b90dba6ccb5c99c6c9d623b0c182abc05842b754509aa4c3a4611b284b4091c88cda63b2d215d0aae49e1b28bc844a1da7b73db1ed6f5a else 0x6752fd17dcbea5ed9479792bc35bdae316de5165af2d5d6a0aad5322970a10a4951ea8d13c69c14b913c0aa654f2a214dca588a744f94049c24e837c1b389a66bd35a9a94986423224111087c43921910a484446020b10107f63e61eb8eb476639e1c590087f43f0)) else (if page < 9 then 0x4f7a7a13c89dc50427513849bb4b425912b89554a625cd28e93a4992474f487a83d09e9cf3c7a63cb1d94e967c53db9ec8f587a53f79e68f0a7803ac9d3cd406e93721b24df868f2eb1808b6a5b8783bd3de2a53670b94e9c68e0829c94cdb22d8129c342d9f8cf4 else (if page < 10 then 0x12709283640f005b82681304ec136898c1333719b84dba6db369716381d4b6a6052ba97d4bca3951826b124af1178739c9cc6e2a70f3861c24e097b33655b24d8e76fb625c80d8268b3449a18d0567eb3d59d6bf95f22f5580abca5c42e156ecb6a5caad7d6a29fc else 0x464a309182e86741b999cbce5c65b99accd4dd165ab73cb40c6b6349685b5ac682b9b5f5af65472993758a62db66d714c1b16d7c6bd0bc19aecae6540890446c98110b16d8b2c570c50551b0a13766c333c26cc99646a1f50e251126592f097626213009744a6251)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x846422e11524391fc22646923280cc062421017905c82602d1fd64fb281942fcc7e5c7c9f931da8ecc761f01236908c8323db1e7892448624111f84041d20e70727efbf55fa2fa57ce3e69f18f8a7c3c1e5fe2fe67cebe5162cf0b782b2e9d2ec6e636b1b11e8e5f else (if page < 13 then 0x9838dc6c459931083602feaa154a050506c83a6350a1586926d69f34b64d926e8972eaa499122801430e3392888b1c59a4fd27c93d45263cb1e48f1c4e64d726988f44b625912b89549a24cd0d6869c80a4a30d4927c9361591e28f0c2b647d1e084bc8d6467070 else 0x14c0b161310220d20a8e5130fc02720a8df2d040a439d9b3726f46e368a39f06d02a8fd60cb06e23d069865245d1801f41a0308883d1f95e2cc925cf2bd112aeb85ac05f555cc8f3f0ba15ecb08d912c47643f03c04dc73236d1685510d8c2bd114894c409c7d104)) else (if page < 15 then 0x9adcd6a6af3559a24d06680f3d7023919c8edce6bab391a3cd1f661b02568ca0f72db5de6d003590ab485902c7f3b1802c934e2f8343070fb721790b41661fcf7f7beb8e4ac620310208085b62d916c4799ef629c254b5340a446c244123c61ed5084d2b9e0762ff else (if page < 16 then 0x6fbba34c808427a09bf8dfa6ff312188c01002425d3af9e04f01781b9e1cf2e9572939f50da7f13f83cc1ee4f626d036a5aecd786d0b6a9b9b36f645cdad8fcc8c6614db17313675cd301e6cd36555ccd912ed36349125e141b3629b0cd826bf35e0133dd66bb35c else 0x157b671568d2a186c4be4742c415eb9406a1125719a02cfa2c8014a2d0094e07443121850bc067259003012408f044820c1040194cb9950ca66523269930c9c2d016a8b3040223c11d88f5ac0d6f6b6b295946c406143099618b0a5d92c4531498957cabe1bb6df8))) else (if page < 20 then (if page < 18 then 0x5611ff15770dc86f411a1b51a58c143c1c830ec824c61251b263878a09542c48c50aa88d42662f4bfa5f89169794bebd8c91c46f24511ac8f849087dc4223611b18cb9fddc86aa0773c0990b282f157356c500ca918420e05ea6f572c01cd548da36918029cf4737 else (if page < 19 then 0x945c13209cafd5834144e047078a7c5a609f1818c02e74ffec45423abf976ec2986ec6622df0df8b846de165044824441e212efd72443be1dd10a8ccc719818ba179fa001c991108cd47263a9260941c9898c0a14388ad24c60b47318ae70ffc62731518b557aabe else 0x2f449d98acc46689db0094d387e7a934c91128830bd7c8e4e5423a91dc8e6ae150937b866e76823c1d85dc47ec41209fd88c7ee17a07a85f705d7bb8bdc9362fa3f1c1fcfb881b155095017010a05a410a03d04d4081f546240c885bad04e1a71238a30b977d152)) else (if page < 21 then 0x69d20ac6443212298c0c5fc04d5809fd862c71b90d408c8ac31872a91700b2d2014419285ed1f03cea0dc0a70783ef0ab5dc626f536a830e08a556692a221f4aaf55834f1cacab37bd47da18a28c8c4b9ee002ee88c7c7a8f9aaea38081503c640a87ea4d90e0af1 else (if page < 22 then 0x5712c0d55908563d41f571a4588003f3611cf920d52a95f6301a317401192ce3569349943ac096822ae89684f8264f34719045588982055f5485742c0a4462881616541d46391267e73968f8647d40a3d4208e482799bd9dda67e089dbb810aac0d6a2215942e341 else 0x1375605aff585e000406200caed23146d0c8d1b061d3f5b4da038b9223f18f901a64156c0bf0648c4422fb6ec63edb24140d603ae1c26cc07046401ae581079c7d43256b220a464cda70ea20f093a1d984144ea0ec1b57d7421036eb39419213cfd004b)))))
    (v >>> (13*(i%64))) &&& 8191
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
    let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x82238b90d71687394f1a0d33c69e3317e78d3c67444f1a78d3c69e34405bfa56c41fcf090133c6033cf1a0ccbca9e308d278d28a6a819194cee656ed000599a8316f58b00c7b17201aa1212e232619b3fc46eee6c1bb11f00e516a93945ade3ad1273c3cf901a061 else (if page < 2 then 0x887cf1a78d1089e34f190393c6807cf1866847b13a0ca8132bba1994f1a78d3c604c30b1060fbb48031d1f4f0878b64f190e33c69e3404532256e8b49c508daceb76408f678c7f716bbc5cfd2590615c47455ef1b3cf45944c01906efab3678c4935e423ee78d3c6 else 0x9e3381e78c85e9e34f1a78cab39e34f1a78d3c69e34f1a370bb49e33fce78d3c69e34f194e33c69e34f1996b3c6408cf1a78d3c6242cf1a78d3c69e34f1a78d3c69e30c4678cc2e9e34f18cb447a9e34f1a78cbb89e34f18ca53c69e34f1a78d3c69e34f186673c6)) else (if page < 4 then 0x9e34f1a78c07a9e34f1a78d3c69e32d8e78d3c69e3009678d3c69e328c678d3c69e328c22dd171806cf1a78c46e7ab2b8678d3c68d3cf1a78d3c69e3498e78d3c69e34f1a78cadc8d4cf19b4d3c69e34f1a78d3c69e34f18ca70be9e34f1a78d3c69e34f1a78d3c6 else (if page < 5 then 0x9e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f19deb3c69e34f1a78d3c603dc48278d3c69e34f19d5c99a717cf190a6e79050cf1a78d3c618945da78d3c69e34f1a78d3c673d4f1a78d3c69e3128678d3c69e34f1a78d3c69e34f18adf010 else 0x9e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c653d4f1a78d3c69e34f18c933c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c6))) else (if page < 9 then (if page < 7 then 0x9e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c6 else (if page < 8 then 0x9e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c6 else 0x9e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c6)) else (if page < 10 then 0x9e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c6 else (if page < 11 then 0x9e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c6 else 0x9e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c6)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x9e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c6 else (if page < 14 then 0x9e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c6 else 0x9e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c6)) else (if page < 16 then 0x9e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c6 else (if page < 17 then 0x9e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c6 else 0x9e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c6))) else (if page < 21 then (if page < 19 then 0x9e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c6 else (if page < 20 then 0x9e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c6 else 0x9e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c6)) else (if page < 22 then 0x9e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c6 else (if page < 23 then 0x840cf190433c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c69e34f1a78d3c6 else 0x13c6)))))
    (v >>> (13*(i%64))) &&& 8191
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x1ac07602b005f602f015802f580b405600bd603b01680afb01680ac01729088ca015006801c00c00520260044a015006801c00c00520240046901c80a4013b80bc052027d405a029012c7c23b1f08cc7c2231e04f017804001f00d005801d1e04f017807c02000f806802d1e04f017807c02000f806801d1e04f017807c02000f805801d1d08cc742231c04e00f004001d00d00500191c04e017007802000e80680291c04e017007802000e80680196c07601f00ddb00f806c017d807c03600bb603b00e806ed807c03a01bec03e01d00dfc03a01b005c642231804c00e004001900b00500111804c016007002000c80580116407201900ad901c806402fc806402e0158b02580ac03600c005c024006ae03700f805eb807c02e007ae01f00c805f700f806402f1404a015006801800a8048009a807403201588024006002000880380180088802400a002000880380180088802400a0030010004401c00c8802400a0030010004401c0089e02f00f803e7807c01e00bbc03e00f005cf017804401f3c03e011007de011007802fe011007802e680b402200db403a011006da01d006802e6804401a00bb402200d005f402200d005c9014806401324052011004d2019008802648044012007,0xe590e2b0dfe0dd00da20d750d5f0cfb0c970c690c3c0c0f0bf90be30bcd0b690b050aa10a3d0a270a1109ad094908e508b70889085c082e080007d307a70791072d06c9069b066d064005dc05ae05800552052504c10494043003cc0368030402d602a8027b024d021f01f201c60198016b013e011000e300b70089005b002e0000) else (0xa204f02480470814409e049a204f02680478814409e04dc205102781369e11fa784469c0ce03701780a004f025003b3c09e047007e7813c096047be04f025811f3c0a204f007d1027812c08fac0b604b005eb027812c0176c09e04b005eb02d813c0973c09a04b005eb02781340976c09e04d025e3813c08e007c7033813c08f8e049023801f1c0ce049023e3815c092047c7027812408f5c09e049023d0427741096d0423f4108ed0423341088cec26f3b09acec25b3b08fcec2233a03d00f807803b01900a80353a05d00f807803b01900a80353a05d01e807c03c01d80a80353a05d01e807803b01900a8035d80cc05601b9b847e6c0b601f00e006e032013005bb80dc066017ee03901b805fb80e406e033e406e03300bcd016803c01c00d406402400a720350198057901a80cc04b3205901c806c0340198088025d80dc06a0339702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e96847e5a11d968446580ac01e00c005a02a0120032580ac03600f006002d0150032580ac03600f005a02a0120032580ac03600f006002d0120033680f405a025,0xce00cb20c840c560c280bfa0be40bce0b6a0b3b0b0c0ade0aaf0a810a530a2509f709c9099b096d093f091008e108b208830854082507f707e107cb07b5079f07890773075d07470731071b070506a1063d05d905750548053204ce04a004720444041703b30386035902f502c80264020001ea01d401be015a00f60092002e0000)) else (if page < 3 then (0x2e00f004001c40d806802800c3f81bc0d602ffe06f035813f881bc09e02ffe071037813f881bc0ce04fe206f035813ff81c40de06be206d02680b7e81c40da02dfa0710368137681ac09a02de206d03580b7881b40d604dfa07103681aed00e803c01a40cc06402400a3881a4092029f207103480a7c81c40d2049e206903380a7881a40ce049b0853ec2141b084b6c2129b0847ec211db08446c00e004001840bc05c02c0082c00e004001840bc0580280082c00e004001840b80580280083f817c09e01ffe05f02d807ef816c09e01ffe05f02d813ff81840be01fc205f027807ff81840be04ffe06102f815f0817c0ae04fc205f02d807ff81840be05bc205f02d813fe81840ba01dc205d0268077e81840ba04dfa05d02d8077e81740b604dc205d02d8077e81840ba05bc205d02d8137c81840b2019c20590248067c81840b2049c205902b8067c81840b2057c205902b8127881840a2011e205102680470814409a011e206102881378814409e011c20510278047881840a204f,0xbe60b820b540b260af80aca0a9c0a6e0a400a1209e409b60988095a092c08fe089a086c083e081007e207b4079e07880772075c07460730071a06b6065205ee05c0059205640536050804da04ac047e0450042203f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (if page < 4 then (0x35c13e09904bcf826412e087b504e826412ba00b004882381180880086802c01400910470230021a00b0050024411c08800850824411e089a1048823c11bde0cf057823f3815c090047822810c00ecf057827c11f9e0af048823ebc13e091047e682b413a08dcd056824411b9a09d0488236b413a091046e6824411a08bb90548264113920990488226a4132091044e48244112087a9048822410f32091044821f1814c096047022010e006bf85c6fe161bf8506fe13bbf84b6fe11fbf8476fc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa161be03f010007d03d01b00b803cf606b02d80eff81ec0b603bfe07b03580eff81ec0d605bfa07b03580eff81f40f603bfe07d03d816ff81f40f606bbc8586f211fbc8446f00f804001e40ec06802c00e3f81dc0ae037fe07703380dff81dc0ce057fe07903b80dee2161b8853ee2129b8847ee211db88466e2111b803c010007103701b00d0050b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030,0xc920c630c340c050baf0b590b030ad40aa50a760a2009f109c2099309640935090608d708a80879084a081b07ec07bd078e07380722070c06f606e006ca06b4069e063a05d60572055c04f804ca049c046e0440041203e403b603880372035c034602e202b402860258022a021401fe01e801d201bc01a60190012c00c800640000) else (0x6b833c18e087fa05f02f01760b2055026af81780bb05902a813403afa05f02f01760b205500ebe817c0bc05d82c813403afa05f02f01760aa04d00eaf81700b7059029812c036f605f02e016e0b204b00dadc1660a704bfe83d417a0b5f405e02e016a0b204a00d2f81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eee05f02bc1540a604700bbbc17e0af047d782ac14e08fef05882bc11fd80bc05802b41540a40167602f01600ad0550230059d40ba05602ac14408a0157582ec15e0abeb05782b4157760af05682afa01700b00548298148088b805802a414c0a404400a3a01700b00548298148028e805802a414c0a404400a3a01700b00548290110028e7057829c10fce0b7057829edc15e0a7043d782a414e087be050027c134096047007b7814009f04d025811c01ede05f028013e09a04b007b7817c0a004f826811c01ede05f028013e096047007b7817c09f04d025811c01edf04f826c11f3e09b04b823e8413e09b047de028013a09a04a0230039b80bc050027413408c00e6e02f014009d04a02300397a09d04d8256f417609d04ddd027813809b0490228035b409e04e026c12408a00d6d02e813809b0490228035b60bb04f826eec13e09b045ed82ec13a09bdb04f82741377609f04e826f601700a004c8258128018d805c02801320960440062e4132095044eb02d813c097049021802dae0b704f825f5c13e097043db827c12e087,0x1163113410de108810320fdc0f860f300eda0eab0e7c0e260dd00d7a0d240cce0c780c220bf30bc40b950b3f0ae90a930a640a350a0609b0095a090408ae0858082907fa07cb079c074606f0069a064405ee05980569053a050b04b5045f040903da03ab035502ff02a9027a024b021c01ed01be0168011200e3008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x2000fd07a03b01b80bc03e7f03f01f60f207502e80f5f80fb07903a81b40ba03d7f83ec1b60bbff07d83ac177fa0fb06d82effc1fa0fb05dff83f41f60dbff07e83ec1d70007c83d81d00d805c01e3e41ea0e906cff03dc1e40e606b02d80edfe0f706b82dffc1ee0e705bfc83dc1ce0b7ff07c83dc1aff00f507903901a80b403a4041fe0f1077ff03c01de0ea07303380ddfe0ef06782bffc1de0eb057f883bc19e0afff07883bc15ff80f007683a81c80ac0367883b419a0adfd07883b415bfa0ed0758337c41d20c9054fc83c41d20a9e106f03701b00d00500182000e106f03701b00a00304001c20de06c03401400608003841b80d806802800c1fc0e006f83681ac0ce02f7f03801be0da06b02780bdfe0df067827ffc1be0db04ff0837c19e09fff070837c19fc20df06d827ffc1c20df06dfe837419a09de106e833413bfa0dd06d8277741b60cd04ef083741b609dfa06f03701b60ca04d016bc01a20ce0660320120050f0070034419c0c80480143841a20c9048f8834419a091e10688334123c20d10678247c41c20d1067f0837c1a20cfee06f034019e0ca063023bb81bc0d0067832811c04eef067823c09fde0df067813f3c18e08f027f7833c18e04fef06f833c18fde0cf065813fb01b80d0066832811804c,0xed20e7b0e250dcf0da00d710d420d130ce40cb50c5e0c2f0bd90baa0b7b0b4c0b1d0ac70a970a410a1209e309b40985092f090008d108a20873084407ee0797074006e90693063d060e05df05b005810552052304f404c504960467043803e2038c0336030702d802a9027a024b021c01c601700141011200e300b4008500560000) else (if page < 7 then (0x1460900098043f814607e002d181cc00bc00a303000173814604e002dd028c074005a304f007800b4609c00e001794126005ce049813800b7409301d00168c120010002f1c18dc7023404103fe07ffd03efd81efdc0efea075f1038f781bfb40dbd606be9034f3819f840c3be05fdd02eed816f640b3ae057d502ae881473409b92049bf01fde80f6ec07772039b1018d780beb405b5602ba9014d3809e8c047420219f00fce80766c037320199700bca80564c027220118f007c68036240130e0078003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f4001fa0fa076037017807c,0x769073a070b06e906ba068b065c062d05fe05dc05ad057e054f05390523050d04f804e304ce04b904a4048f047a04650450043b0426041103fc03e703d203bd03a80393037e03690354033f032a0315030002eb02d602c102ac02970282026d02580243022e0219020401ef01da01c501b0019b01860171015c010500ae00570000) else (0x3381260550277e02e812607c01d7c02e812607801d5d024c0e603aba0498194075c00ba03000e80277409302a80eb3817409302700ead812607301b7282d8126036b6049819406dc00b603000d80276c09302a80db3816c09302700dae816c09301d00db9415c09301757024c0ca02ee0057024c0c002ee0057018005c013ce057024c09c02eba057024c07402eb6057024c06c02eac0498194059740ac04980e8059ca0a804980a380150060014004ff814607e009fe028c0f8013f005181c0027c00a3030004f3814604e009dd024c074023b604980d8047580a3016004f8013c06000f004e8c13c01e009f2827012601c9c0498194039c009c03000700279c09c04981380397409c04980e80395c09c04980b8039c00980300060027c00d50480180021fc0a304801f8021f80a304801f0021f00a304801e0021460900398043c014609003800428c12006500870028c1200600086a828c120010a30480154021740a304800e80216c0a304800d8021580a304800b0021500a304800a0021c009e048018003c010a304f024003c010a304e0240038010a304c0240030010ba0498240074010b6049824006c010ae049824005c010,0xdae0d7f0d430d070cd80ca90c6d0c3e0c020bd30ba40b750b390b0a0ace0a920a630a3409f809bc09800944090808d9089d086e0832080307d407a507760747071806e906ba067e064f062005f105b50579053d050104c50489044d041103d503a6036a033b02ff02d002a10265022901ed01b10168012c00f000b40078003c0000))) else (if page < 9 then (0x56028c0e602cf0056028c0e002cac0518194059c00ac0518180059aa0ac05180b2b01460550165d02b014603a0165b02b01460360167f02a014607e0147e02a014607c01454028c0e6028f0054028c0e0028e0054028c0c0028d5054028c051500a302a80a2e81500a301d00a2d81500a301b00a2b01500a301600a3f81c009e03f018003de60e004f018003dc009e039818003dca0e004f018003dc009e032818003dc00d504f018003dc009e030015403dc00ae04f018005c01ee005402780c002800f7f028c13c07e00f5182780e601ef005182780e001ea304f019403dc00a304f018003daa0a304f007a8c13c05500f5d028c13c03a00f5b028c13c03600f56028c13c02c00f54028c13c02800f7002b81380600170073f814609c03f0073f014609c03e00738014609c03000735414609c00e54028c13802800e7002b81300600170063c014609803800638013c09803000780314609e04c0078031f009303c01cff01ca09303e72824c0e7fc0e003f0180027c00930398183cc1c0060009f28380126060e004981940c1ca0e0030004f800ca060009fe024c0f8055e004981800abc00d5030004f3812607302767024c0ca04ee0067024c0c004e,0xdef0dc00d840d550d190cea0cbb0c7f0c430c070bcb0b9c0b600b240af50ac60a8a0a4e0a1209c9098d0951091508d9089d0861081807cf07930764072806f906bd068e065f062305e705ab056f052604ea04ae04720443040703be0382033902fd02ce029f027d0241021201e301b401850156012700f800c9009a006b003c0000) else (if page < 10 then (0x6c01a00bf006802e3803c00f28016a005d002c80163009c600b9802ec00bc58e07c08ddfb10d63ac0d3b978c97fc0e507001f80c1fc0e003f01940c1fc0e005701f80c002ef307002b80c002ef007002b80e006001772838015c06001770035415c0600177002e815c06001d00bb8016c0ae03000d805dc00ae056018005c02ce005702a00c002e0147f028c0fc073fc05181f00e7fc0a303f0197c0146070032ff038014607e0307c038014607803070028c0e6060f0070028c0e0060e005181940c1fc0d505181fbf814607e02afe028c0f8055f805181e00abe00d505181c3c014607002af00354146060e005181800abfc0ce05181f809df80ce05181f009d9c0a3039813bc019c0a3038013b3814606502770033814606002767028c0aa04efe05d028c0fc03af005d028c0e003ae005d028c0c003ad505d028c075740a302a80ebf816c0a303f00dbf016c0a303e00dbc016c0a303800db8016c0a303000db5416c0a301b5b028c0aa036ba05b028c074036fe056028c0fc02c,0xbe30bc40ba60b850b720b600b4f0b3e0b2b0b180b060af50add0ac50aad0a950a7d0a410a0509bc0980093708fb08bf0876082d07e4079b076c073d070e06df06a30667063805fc05cd059e056f0540051104e204b304840455041903dd03ae03720343030702d8029c0260022401f501c6018a014e011200d600a70078003c0000) else (0xe6023d6023ce023e6067d6067e6065d6065ce065f605b025df02d806ee816c037ec0ba05bba05b025df02e816eb811c02fdc0ae047be057023d902b805fb81640af640ae047aa015ba055b2055e6013b6013e605bae013e6057b6057aa013e6055b6055ae055ba04d006ed02e8136e81340974a06501a80b404e026012f4812401364092009d2059024c902380274812408f64092047a2049023d180cc056027012008e006ca005ca0559a005ca04daa04d92005ca0499a049ac0472808f3009ec0277009d40272c01e00bac01e00bd803c0172c01a00bac01a00b,0x6d806c406b0069c068806740660064c0638061705f605d505b40593057205510530050f04ee04cd04ac049804840470045c044804340420040c03f803e403d003bc03a803870366034502ee02cd02ac028b026a02490228020701b0019c018801740160014c01380124011000fd00ea00d700c500b300a100800060004100200000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x79824f6c127ae093f306bed835f54127b60d5d706af6833411bba0cd046f6837419ba20cd046f6834419bba0d1066e6832c11bda0cd065f503381980cb045012ba81b40cc0658228095d40da067032c11404ae9064822764192089e906c83272418e089e9064831f641920c7d1064831f981ac0ce064031c10dca0d5e5066ea8337541939a0c9b3051d5828e9c1474a0a3b3049cd824e5c1272a0939b047822e6c11a08b8f046822f1c14e087c704b821e9c12e087c7044821e9c11208797044821e8c1274608b93045d1821e4c10fcc067ec0e7dc0e7ec0d604bde06d035f7033811f7819c08fa40ce047ca025da065,0x77f076a07550740072b0716070106ec06d706b506930671064f062d060b05e905c7057e053504ec04ca04a8048604640442042003fe03b503a0038b03760361034c03370322030d02f802e302ce02b902a402820260023e021c01fa01d801b601940172015d01480133011e010900f500e100cd00ac008b006a0049002800140000) else (if page < 13 then (0xbe05e028c13403a002c001c20de06d834019a0a00305f027803ff810007f03701840bc05702800f8040017d505c028013209600c6d035813801c002e9c33980179c18e0be05802bc11c02ebe05802bc14608e0176d035819c04e002d8010006102f01600a0020b002000c205e02e01400419c0ae04788014006002000880380197e07f02000fe07a03b013c07db101cbc7033813f8e057027e9c3398397a01c5c1d40e6afc0a3bc03e010007903b0154071fc0fc07d83c81d40daec05e02c015a0a3ec05802b41540a40467d02f81760b2055026bcc167f60f3eb06582afec1d60abfb07783afec1da0ebef07683af9c18e0a7f7073831fbc1ce0c7e9073831f9414bea0e5ed072f903a81cc0e405179828fac147ce0a3e5051f583979c1cbf60db04ded832c137f60db065fd837c1b7ba0db04dfd83741b7be0dd06deb831c12fee0d7063ef835c18fb20d704bfb83641afb20d7063ea8257741abb20d5f206d03581a8092,0xb2c0ae30a7f0a5e09d4098b094f092a08d4088b084f07f807a10780072906c506ad068a06670642061005f805a10558051c04d3048a04750460043e041c03fa03d803b6039403720350032e0319030402ef02b3029e02890274025f024a0235021301f101cf01ad018b016901470125010300e100bf009d007b00660051003c0000) else (0x1c008003081780a004902380c00400110064b00ca03c01800b4019bc0be050027c134096de05f028013e09604744008e0300100044018007ac04e01b00b803c01800b405402000e8068019bb8d8a0f38003841b80d70638282aa013c02200f0027f038010007f03d01b80c205e02e016007c020d8809c0498073c01260700276d03580b4056002e9a032e9a02af3e075039aaa008f771b140b40568003fc1f40ee06f02fbc81c20df06a033c12555009e02f0078012d012003400879037c1a80cf04f824bfc1e40df06a033c12510028013c09a030016808003e0118802400a0030014808002200e003cb815c03e01800bc04600ece049824002110048012408e030010004401d7c0a0049823803d9c093035019809dca0ce049df02e016e0a6049e782f814009300f6c504981cf881440937e07f02000fe06e02b813c07c037b802000e206e03280c25c0ae03700f806002f011d7024c0fe071037f382f812604e01b6c406a00176202b812602ee3813c0933c09300f7f037819ff812607eddc6c5049f1c1ce0cfff07903bc1c80cf05171c1ae0cfdf067823fc00b0007f83f41d60de06782fbf81f60ea06b82ebc01da0ea07203301590007883ac1a00be05802bc11c02ede04f007f4107903c00e0005f2077839019e0af0517f03f01f00f207803901470007083541a00a08003841bc0d50500182000e106f03601a00a0,0xff90f6f0f250edc0e930e3c0da50d800d360cf70c600c2e0bff0bc30bab0b930b6e0b560b240ada0a910a520a2309da0991092008af0858082907c50789074d072b06ef06b3068e066d05fc05b2055b051f04e304be048c046904470426040403df03bc03730350032e031d02c6028a024101d001af0170012700d10094004a0000))) else (if page < 15 then (0x4ae243cac242c86225c82223ee834dd3064ba50c8fb583e00f1c581c80e00320183811bb41c0060dde0e00306ec06d016b5883581a805602a6c406a03380a804ed6069b067013b4e833809da6819804cc900ba01d62005a00d2fc02b0059c58dda0e40326c434d83500a99c8c9355011400a00271819dc602769a02601234e0394098048e006f033c17c0a004f8268124060017007b20150098048011004801400600269a028813c0230007903841a80d006382f814009f04902280c10007c83c81c80e106f037419e0a00495f01f808003e81e80aa03cf206b035019e0be05d828013e08e00f7883901a80d1067f203841a80d1067f203501a20cf048c001c80e106f03701a80cf05075833c1960c8051021a8813e09d04d821a000e407083781b80d406782800c1a80b404c0254124014c805402401120860046402a01300890430023201300900448218011980ac04e023411400ccc04e024011a08a00656027012008d0450033901a80cc0645102481140868e00f004001d0098033e01c80c005d02d01580980128003c81c20df067828012404faa804f00f803c0091c04e017007802d0100074034011b0038010006102f017009e020008dc010007f03881a009e030008cf02000c205e02b814007c02000f806401d0207be0cf065031809fec0be05c02dc14c096b803c019e080038819409e030d1067823f8010006102f0140092047018008002200e,0x1063104b1033101b10030fec0fd50fbe0f990f5a0f280f030ede0e9f0e600e2e0e090de40dbf0d9a0d750d430d110cf90cc70cb10c9b0c760c440bba0b4b0b190a810a0309ac092f08f308b7087b081707ce0792072106d8068f064605fd05b4056b052204f304c4047a041803b4037503040293022f01a50159011000ac008a0000) else (if page < 16 then (0x48422383780bd2b09060e80346480a004d00800359102800413542000fa04001ead5160413801cb5057f04e0072d302700396a8b0209800c5a82bf82600316a81240900450218024010005001800960012408a043004801400600257e2aa8248025d041e40f003901c3b51d041e4072ed073f07901cba183c80e5d08e2e0ea07301a80cdd001d40e6035019ba01c5c1d406ae8470307303900cc064e80717073019ae8169c144022ba45a904f007ae8169c13c01eed20fe07c01f80f1dac1fc07eed60fc03e6c506d03580b4056ddc6c506b015b5883681a805a02a6ee35883500a9bb81b40d602d015b7603580adbb8d8a0da02d6ec362e9c3398320091a70cbfa701980c802601234d0320091a70ce60cc02669a339e4a31082d806d928c4792016c036c9462105d00eb2418871117ef1002b805d880bf37e8ba20a80145fa2e9dfa05602a0058028bf00a80145fa2e882b00597e0ba3748b57740b536a0b03698aff5f8114086005001800935c2000809ac4af9a84ad,0xbbb0b890b570b190af50ab60a840a520a2d09fb09c9094908e308b108720840080e07e9079d075e072c06e006ae067c064a061805d905b4058f0550051e04df04ad046e0449041703ff03cd03b503760351031f030702d502bd02980266024e0236021101f901c701af0170014b0119010100e900d100b900a10055003000180000) else (0x23805b02580f004001d0066ec02af8833c17c0b005782a814c02ee801c707203240c8056027c780bc03e010007c02c00ee80717051eee36283681ad7a09603e80fc07c03d81c80b403c01800b40192c03580f006002d0120033a11c0c1c806a0330193771a6c1a806402a013c098048011004401fac0ce064028e000fd07903901c20de0680280124060dd805f027807f78140093047007b4e19cc0980488003881b80a004901800a40400110066c405a028c069c80d406603201680ac054011004b901a80cc06402a013009002200251c0e406a03301900453303901a80cc06401145c0e406a0330190045c80c805a02b015009804800900129607202d01580a8012c8054026012004401200500180097b03201500980480025a40c8054026012000947032015009804800245c0c8054026012000915032015009804800251c04401200500180097f07501e80dc06c03581280557d06d01e80bc05c02d81280357106d01e80bc05c02d81280356106d01e80bc05c02d81280351d06d01e80bc05c02d81280351106d01e80bc05c02d81280351f06d01e80bc05c02d81280352d06601b00b805002681280197106601b00b805002681280191106601b00b805002681280197f06401a00b005002481180111d045012805401a007003001711045012805401a00700300171f045012805401a00700300171208120d806801600a112881a0d002844620483400a10307c60ca0254081ef8328095ef0e8417c03ef8874a0bc01e7bc3a105e00f3a41bc82e016403801974037505c02c8070032e806ee0b801c74037705900cb781a682c01540300156ec34b05802a806002add869a0b00186e834b05800c243111c1bc0dc02f01724311241bc05e,0x13ca1373135b12f8129f1248122311f11159110210b610290ffa0f7c0f4a0f0e0edc0e5f0e2d0dbe0d4f0d050cbb0c710c020bb80b490aff0ab50a6b0a2109d7098d092908c5086107fd0799073506d1066d060905a5054104dd0479041503c9039703650333030102d0029f026e022301d801a70176012b00e000af007e00320000)))) else (if page < 20 then (if page < 18 then (0x7f01f80bff017807f880c405f7a0ad04ede82ec13b4209d048d0827c13b7e0bb05bdf82ec15f7e0bb04ff083781b00d005881838414209fe10508247fc17e0af8083fc1fb0107f8387fc17e09fa0020007c03c01c00c0041f407a02dc405a011f407602db803c010007d03881b80a002de2031016f202900cf2037014f2035014e2029008e202d014f101880a6040fe07dc405e0118403a011c2021008c2019008c201f008f10188046000be05e02e01600a0b9050de82e6fc173720b1c202100ff883841bc0d50680183b81760af056823805de20ee076038419e0b0038678288124091047f6b2e804001ec0ee030817c09e022b002000c205c02d814009e0208e01700b603b0100074019c7067813e20050014808002200e00679035419e04e026812ee8047813c05e01100800340160075800e206102f01700a0020b805001800b403a01a008803b7013a09a04a0230039d08e060ea07303900c9d00d360e406a031c0e406603201580a804c024011c044004c400ee06782f81600aa051024805dbb00b4056be051027f903901a80c705101c80cc06402a012008e022009002800c004e80717035019ae8027804401e,0xd870d660d460d250d030ce10cbf0c9d0c7b0c590c370bee0bcc0baa0b880b650b420b200ac90aa80a880a680a0409e309c309a30983096309430922090008e008c0089f087f085f083e07f407df07ca07b507a0077f073606ed0697065b05e80584052d050a04b3046a03f703a0033e02f502a901e801750150012f006400320000) else (if page < 19 then (0x8083f41f3620a9048d882b4123e80c604063e20b1048c201f00ee10108076c415e0a9b105782b6c415e091bf05b82bfc41620affc076037fc07601f8101ffe021fc063f80e7f01ede82d413b7a0b1bd05d82b7f417a09dfd05e82b7f417a0bba104f826684132091a104f8246c41437a0a18103f81c6040e2061bf05b827efc15e09fbf050df82c6fc17bfc07e03bfe03f01bc081fc0f3fc07e01f8103f8186020a18082c6020bd8082fe020f1070c041f20f18083f41c3960c7025811fd01a80b7d01a8077d01d80d7901a8067901b80d7901b8067c80e406ff80dc03f080740330807c03384042019fc06e02ffc07602f,0x78c076907470725071206fd06db06bb069a067806560634061205f005d005b0059b058805750562054f052d051804f604d404b20490046e044c042a0415040003de03bc039a03780363034e0339031802f702d502b40292027c02660250023a021701f401d101a20182016201420122010200e200c100a100810061004000200000) else (0xafc0900080013681ac0d4051ec406a013809bae0d402d013809baa056026ea833c146091017007ac00248114086027804802200f0024001c20d506782800c004fd505d027813608aee06782bc14009f048823810e04f01764809d02e806402f016806a020e106a828fc41dc0e80708247f41f40f407603700f90007f03c81a807f039013c06002d00e80477684001f80f206a034019e0b004081fc0e40700324001fc0f2050013c06002d00e8047081780aa05001680740230007f03c814007f02780c005a01d008dc01e007f038819c0a00490185c00fe071037014009a030016df81fc07f03981b80bd2e03f81b806002f015003bf81bc0cf051828013407e017007a3805501680740230007903981c00d006782f813c092038018005c01e8003f41e20d0067833415e070de05d828013e09a04b007bf810007f03d01b80bc03e01e00e00600208001f00f0060029010006402200e00664805d02d807fbc0cf057828013e09a00f4400a0029010006402200e88014009e02900f80440111002800b403a0110074001c20de06c033c123dac1fc0f8040c7813c07f027807c0340110075c01e008003f81c40d804f008c400a0030016807402200ecf05c827c12601eb1049d7824c12201ea001fc0e203e01e00e00520208e02700b803b010007c03a00cbc05001f00c005a01f00d004401c00b8c02d8146098010005800b7e0a301d00b800b1007802a01200200088016b413a093048f702f815e0a6048823bb819e0be05782a81237e03f81d80dc06102f007f8419e09f04d025811c01e8002f00f8078038018008003e01a00747007602000e806800b720b504cea828c069e80b403be80ec03bf407a01d8101ec080e6e416a0a9,0x13ac137a134b131912dd12bb127211ff11a8116c10ef10961066102a0fe10f560eaf0e3e0de90d6b0d070ca30c590c020b920b550ab00a4c09f6096c08ef08bd0867081007b9076f072506f3068f062b05d405980583055404f0048c041003b9037d032602f702ae0265020e01b8013b00f100cf00ad008d006d004c003700220000))) else (if page < 21 then (0xe8470307201c40de064027d800e206102d813c09a020b883f810007f03701780b602000f803ac20fe04001fc0dc05e02d808003e00ed006782c013e0910440042c207f038813c09a020008803b300d805c027813409402d010004401d5f812604f008803c009888ba20f2072033c17c0b0051024811c071018d800e206102e014009e02000fcf01e80c205c02d814009e04a010007c03400eb002000c205e02e014003bde0d1067f903c41c80de06a033c1940c6051023b901a80cf058028814009204882300211e04f017807602000f807401dc0c1e40f007201c00c9600aaa0a304902400217481c20a2050808803c0100026b034d835c09d1004801c40a00200088038019fc08003f81e80dc05e02e016c09403e00d5c02800b403a01a008803b8e0d7064c001fc0e506a0330138093030016c03d6003f81c40c205c02d81400415f811408602380ac01e004ff070827c127fe0cf049824403dfc0bc05c02d812807602000e8032000f1076034019e0af0384b80dc03e01800bc04c00b8083c81e20ea072034019e0cc06482bc1240700175f807602f01760b005782900599202800ba05b020007003001000777684001c80d706a033c1920af05181900c002ee801c707203580ac04d8003f81e40f107403981c80e106d83601a80d0067024810c02efe07903c01c80e106f034019e0cc05182833c15e0a305080bbb815e0aa053028405dd08e061c707203240c804fe060f2072028c0c90107702bc14602ece04f024011e08a04371c1ce0c9ff07582ec1640af04d4f01780b803b010007c03a00e0064001e20ee074034015fc5c2000fd07903ac1c80d406782c00e40700335e02c015a0aa0520232000e506782c00e10007c83c41dc0e406a033c1920b0e3833c193e40d406782f814009f04d024811c01eb803c00f2071037019c0a0030b001c40c2050027813404001f00ed7e049813c05e00f0024c00f007001d00c804c018008f207503981c80d6048015809a0108003901c20d706a033c1920a0c900b901b00a34e169c1ca022e8217007903c010007203701a00a0030,0x17e4178b173416b6163815e2157e150114b5141b13b7132012c912a7122a11ad114910fd10b1104b10190fb50f2b0ed60eb30e350dd10d780d490d0d0c9e0c470bf00b4b0ae50a7209d8098c08c0083607fa07b10758071906dc06930670062705b7056d04d3048a044d03dc03b9033c02d80267021b01b8014800e400b200800000) else (if page < 22 then (0x1b141d60cd057824c1220710330138061c707f83ac19a09304881c4063c7073033415c093017730338190093ce609302a01300916e0af054824f6202d8126036e406782bc14009304882300219e0af0518244119980ac0480234115b80bc0500274134094af047821f7604780bc03b010007c03600e003f9039019e0be05782b414409201779039019e0be05802bc144092048823811a089f206a033c17c09f04b024812208ed3409c03081640440198003c81c80e106b835019e0a0049024411bc702b8126000e407083781b60d4068031c140060d34061028813fa01c0c1c9c702b801eaa022810c004de06782f813e09a048f6b0bf03f80d606102b813c06fb40d605180d3941ac0ce04367306b8338093a6c1a80ce051813b39871c1a80a304e013c091bb0027cf8147c00d6067815809a02201071c19e087e406b033c0ac04d0117903901ac0cf02b0134045fc07f038816c0a004f010007c02200cf405e02e016c09403e010007c03400ef2072035819e0560268088041fc07f03e81c40dc05e02e016c0a004d0250033f41c209d049c780bc05b01d808003e00e8083901c20d40678330147b40ba04f026c12408aed470307903900c9d041f80f204f01f003dfc0e206c02d015809e04d011007c0230007f83901ac0cf02d015809a02201074107e03c812607cad05182741239e071030817009e04d0168080023d041f00a303c74107f028c0fdcfc1fc0f207801f80e1e40db06a033c17c0a2050027c13a09200f7f83c419e0af055029ba083c01460709c02b01340457e07f02000fe06e02f016c077d08e2e0ea07301c40de04fe406782700ac04d0115c00fe071027813405bd08e2e1700a7028c10007103701780a004f026812806000e,0x13e1136112fd12b312841245121611e411811145110910c0109e102b0fbb0f240eb40e680ddd0dba0d3c0d0a0ce50cc20c900c470be10bb20b830b510b120ab90aa10a890a330a1009c7097108f408780815077e074f06f806a10658061905cd055104d30494046503f503c30391034502bb02720240021101ad0154010b00c10000) else (0x3621740aaa1c707903901c00da06b035018e0a204c024c10c080038818409c04c02380f804001f00cec4075833415409301e80ef2402f81780aa04980eb2403ac15e0ab01eec4067024c09d30093038818409e01fd8809301f807e6c03e01b80c804c01900b6c433983538183c81c8023b083f812608003701780b602000f803b62824c0473009300c40419e09300f6c5049817c09f9e0cd058027412208ef605b82c814c09601b44009e049014807c0231e064024c12205e02b80f804402000f806af815c03f3a01f00f007602300d74238183900e206f03200bec20bc05c02b813809804982400e206e0308140044020008803a200ae04e026012609003881840a002e010003a000fe05e02d8138093048013c07f5f81260900085e010007903b01940b16103701780ae050027812807c02000f803b3983680ca057bc83f810007f03b01840bc05802780f80415f812604f00f803e4c0c20078003881b80c205e02d813c094049010007c00fb141260558f017806e02000f801e3c08003881b80d005e02e816c0a004f023008003e00ef803c00f5c09304801c40631004801c40c2030010004401c008fe05f02f017009304800e806c02e00858010007f03701840bc057028013408c03e010003ae008003881b80ca050b882000fe06e03081780ae05001f0083d81c40dc06102f016c08c0200076b1049815ab811c00f6004001840bc0550105c01000710328184023c7033801ff81f00be05c02dc127dc0be05802bc1540a68003fc1ec0e406782f813e093a803401780a004f01f00e005202000f804400fa00b00500244118088ff07c82dc1271e030817809e03e00f805800f8801fa0f904980d2c006102f01540a0020b604e026012606102c80d8045fe0cf05f02bc12601eafc09300f804401e004,0x1492134f12f612aa126b123911f011be1167114211101092106d104b101b0fe90fa00f570f0d0e820e610e170dbe0cf20c5a0be90bb70b6d0ae20ab00a2509e609c4092d090808be080c07ed07b1074006c3061e05d4055604e704c204a10457040d03ea03a1035802f4025d021401e50181014200f80095004c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1469 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask : Nat → Nat := fun i : Nat => if i<4981 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank) i else 0x10000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000004001104500080000000040108004100020002000050804000000182000000
noncomputable def wantedMask : Nat → Nat := fun i : Nat => (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4982 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4982 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4982 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4982 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4982 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4982 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4982 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4982 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4982 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4982 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4982 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4982 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4982 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4982 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4982 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4982 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4982 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4982 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4982 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4982 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4982 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<4982 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 61, refAt (1408+i.val)<4982 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1469) : refAt i<4982 ∧ rawSeed i=rootMask (refAt i) := by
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

theorem seedOk (f : Nat → Bool) (h : ∀ j<4982, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1469) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4982, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1469
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cb82ff80b2e0b3a02cb83d180b2e0f4e02cb83ce80b2e0f3e02cb84b480b2e15ea02cb835780b2e0f2a02cb831780b2e11a202cb846380b2e11ba02cb819a80b2e16e602cb85ba80b2e04c602cb81aa80b2e05ae02cb854481a8a057701a3015dc138c0577014d015dc1d3405770365015dc17fc057705b7015dc1674057705fd015dc16d4057705fb015dc01240577004f015dc0144057701e5015dc149405770697015dc19b405770673015dc19d40577036b015dc21dc0577069f015dc1d4c057708f7015dc00bc0577062f015dc1f5c057707a7015dc161c057708f1015dc2d94057702f7013b40796034601e583a68079606ca01e58189807960b3a01e582cc807960b2a01e582fd807960f0e01e58420807960f1201e58293807960fa601e582b8807960f2201e58426807960f3a01e5855c807960f4601e583b1807960f5a07528018c0d94006303670018c0c7c006309050018c2cec006303130018c17fc0063059d0018c17d4006305990018c17f4006305950018c2b6c0063003100f2c199c03cb006100f2c21dc03cb069700f2c141403cb078700f2c221403cb078900f2c2d0403cb07d300f2c1d4c03cb079100f2c1e8c0f3901a382fa8068e0bfa01a382fd8068e0ece01a382a381f0a018706c10061c0dbc01870b7b0061c2d8c0187031f0061c24140187093f0061c2cec0187034b0061c1664018705950061c17ec01870a030061c1e24018707870061c030c0347074900d1c041c03470abd00d1c00c40347070b00d1c141400c100c382cc8030e0b2a00c381b78030e167600c385b18030e140600c383c48030e0f0e00c3832d8030e0ea600c383128030e0c4600c385bd8030e0d4200c382738030e09d200c382ff8030e0d7600c383ef8030e063e00c384828030e127e00c381ab8030e0bfa00c382fd8030e0d7200c380678030e0a5a00c380688030e0f8e00c383ee8030e009e00c3802f8030e00c200c3800e8030e005e00c381f08030e0f4e00c3857a8030e079e00c384638030e030200c382c5805fa007b06c1001ec2414007b034b001ec17ec007b0113001ec045c007b0b21001ec2af4007b04e303a4400ee16c6003b8482800ee0696003b82fd800ee028e003b8089800ee022e003b8590800ee09c6003b801d800f60d82003d855e81d22007705fd001dc17ec00770905001dc051c00770113001dc1f1c00770b21001dc045c00770119001dc1d3400770365001dc2dec007706a1001dc139c00770b63001dc2cdc007706bb001dc0c7c0077093f001dc2cec0077034b001dc17fc0077059d001dc17d400770ad5001dc1f8c00770771001dc068c00770669001dc0cf40077010d001dc041c00770af7001dc1d2c00770753001dc1d8c007707a3001dc28540077079d001dc1c7400770791001dc1f4c00770789001dc2d1c007701e5001dc1fc400770049001dc030c0077003b001ec245c007b0987001ec2c241539003b801d800f20187059d0061c1654018705ff0061c1d340187069f0061c18bc01870a150061c1cc4018705f50061c1c74018705fd0061c17ec018708fb0061c2bf40187079f0061c0aec018706890061c07a4051d003d82cc800f60b2a003d84c9800f611ba003d834b800f60186003d83c3800f609fa0052801dc0c7c0077003b001ec00f4059700610165c01a400a9002b8489800ae005602cb846e80b2e0186005480f2c1e8c03cb079d00f2c241403cb093f00f2c26b403cb05b100f2c16d403cb031d00f2c267403cb08f500f2c078403cb0b5b00f2c1d6403cb022700f2c0c3c03cb08d300f2c0cd403cb08f700f2c255c03cb075d00f2c1d6c03cb005100f2c244c132501a3808c8068e0d7601a382ff8068e0d4201a382738068e15aa01a383f18068e0ee201a382fe8068e0bf601a380898068e0f8e01a385908068e022e01a383a68068e06ca01a385bd8068e16c601a3859b8068e063e01a384828068e127e01a381a58068e0b6201a382ce8068e0bea01a382ca8068e0b6a01a381a38068e023601a3808e8068e023e01a382b58068e16fa01a3857b8068e0e9601a3854e8068e0ea601a383b18068e12fe01a383d18068e0d3e01a3850a8068e0f3a01a385848068e0c5e01a3838e8068e0e6201a383c88068e122601a381658068e0fa601a383c48068e0fe201a385a38068e112201a384a88068e117201a380f28068e0bd201a381808068e0eb201a383218068e05de01a3848c8068e057601a384c98068e061e028e80a3c1d34028f036500a3c2dec028f05ff00a3c1aec028f07df00a3c1a84028f04e700a3c2d8c028f0b3700a3c24fc028f0b3b00a3c0d2c028f059d00a3c17d4028f059900a3c17f4028f059500a3c19ac028f014700d1c0cf40347010d00d1c041c034706b900d1c0d1c03470af700d1c1d2c0347075300d1c1e8c0347079d00d1c1e44034707d300d1c1e2403470b4700d1c2df40347054700d1c199c0347056100d1c1f0c034704e300d1c1d8c0347074900d1c1a7c03470a1500d1c2b540347062f00d1c1f5c0347071d00d1c1cc4034707e300d1c14940347078700d1c2dfc034707f100d1c01140347012900d1c2d5403470a9d00d1c023c034701a305a2c0b2c168b0b4505c0c0a041703077105c0c0c34170301e305c0c2c241703075905c0c245c170308d3037e42dfe0b620b7f82da82dfe063a0b7f80f08224216fb059d05bec2d8c16fb0b3705bec2bdc16fb075305bec1e8c16fb079d05bec1e4416fb07d305bec1d2c16fb034705bec1d3416fb05b105bec17d416fb05fd05bec16d416fb05fb05bec2c8416fb07c705bec138c16fb076305bec047c16fb074905bec285416fb07f105bec1c7416fb01e1044842dee0bfa0b7b82fd82dee0abe0b7b809781f1a16f30b6f05bcc1d3416f3036505bcc0d9c16f30b6105bcc241416f3093f05bcc0d2c16f305ff05bcc167416f305f505bcc166416f305fd05bcc165416f305fb05bcc198416f306ad05bcc27ec16f30b6905bcc2b4416f3075305bcc1e8c16f3079d05bcc1e4416f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2bb81ef80aee075a02bb818780aee14fe02bb808f80aee169a06688077c00c401df06a70077c2d8401df09050077c24fc01df05b30077c16d401df01130077c03bc05770365015dc1d340577074f015dc040405770b5d015dc1af4057702b9015dc291c05770b03015dc19ac057708f3015dc08bc05770149015dc0c3c169500ef859b803be034600ef82ff803be0d7600ef83ef803be0d4200ef8273803be006200ef8333803be01de02bb83a680aee15b602bb80a980aee160602bb820180aee0ec602bb83eb80aee144a07b080a9c1d3402a705ff00a9c1aec02a707df00a9c1a8402a704e700a9c0f7c02a703d900a9c1a7c0fad00ef82af803be16c200ef8089803be006200ef8353803be120a00ef849f803be020200ef832e803be0cd600ef83a7803be029200ef80778054e0d7a015385238054e16060153847982d2a00630b610018c2414006305ff0018c1674006305fd0018c2dbc0063074d0018c0d940063003100a9c0cdc02a7095b00a9c257402a708fd00a9c24b402a7090b00a9c258c02a70b6d00a9c1a8c02a706af00a9c1a8402a706bb00a9c2cdc02a70b6300a9c2dec02a704e700a9c1f7c02a701a300a9c13a402a704e300a9c054c05770adb015dc044c05770667015dc1584057707d5015dc1f8c057702bb016bc18bc05af07d7016bc00ec05af0b4103a940aee127e02bb81f080aee07da02bb83a480aee15ea02bb858680aee020e02bb81e780aee0ee202bb833580aee02ba02bb80d28067a02a701a300a9c138c02a704e900a9c1d3402a7036500a9c0d9c02a7090500a9c24fc02a7034b00a9c0d5c02a705fb00a9c030c02a7062500a9c1b0402a7003d00a9c2af402a7074900a9c1ae402a7052d00a9c034402a7066b00a9c1f7402a7019500a9c05fc02a7058b00c04030e034600c383a68030e06ca00c381b38030e0bfe00c382ce8030e0bf600c383178030e007600c383a98030e0f5a00c383b18030e156e00c3857b8030e0a3200c3806881f5a007705b7001dc16d4007707a3001dc1d7400770a2303cf400c616de003183a6800c606ca003181b3800c6063e003185b0800c6120a0031859d800c60bfe003182ce800c60b32003182fe800c60b2a003182fd800c616f200318350800c60d760031859b800c616c600318273800c60fbe003185bd800c60076003180a6800c602a6003180e5800c6032a003180d1800c609c600318061800c6006202bb83e380aee057602d7828d80b5e0a3202d7806880b5e0fae02d7834f80b5e0ec602d783d680b5e0ea602d783d180b5e0f3a02d783c880b5e0fa602d783c480b5e0f0e02d7802780b5e00be02d7803080b5e061e02d7800e80b5e005e02ca815dc068c057701cb015dc054c0577014d015dc0c7c05770905015dc24fc05770b3b015dc17ec057702bb016bc017c05af0061016bc0c3c05af0697016bc00bc05af01e5016bc007405af02cb016bc1d4c05af07ad016bc2bdc05af0ab903b140b2e120a02cb849f80b2e135a) (ReplayFast.packedGroup 2 0x2bb82fe80aee0bf602bb807780aee0f8e02bb82ff80aee0d7602bb83ef80aee0d4202bb827380aee16c602bb801880aee0d4e02bb85b080aee120a02bb849f80aee0b6602bb82da80aee0e9a02bb83a780aee020202bb85ae80aee135e02bb835e80aee057202bb852380aee160602bb84a180aee11e602bb811780aee0702))))
def a0 : List (Nat × Nat) := [(21,0x27010005c01f00f006a0300100074034019), (24,0x9804981c40c201f), (29,0xc900ff075824c07402e), (30,0x1ca0930308164044019), (97,0x3a11c0c1fe0e6072024c0ac05402700e805c022), (119,0xd8a0ff07202f813009303881840ae02e), (163,0xd8a16004981c40c205802700f804001f), (169,0x1b141c80ae049819809c02e), (209,0x1ac4126054), (242,0x1c809302b015009c048011002800c004), (349,0xd8a1c607f839017c09804981c40c202e), (357,0x19202fc140072024c11c07103081780b604e01f00d805c019), (1469,0xd8a093030817c08e01f), (1471,0xdc0668274126091)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef8187803be01de011983178046605ca0119835780466077e01198579804660706011980808046616ba011980bc80466160a011985a6819aa01df00310077c1a9c01df05b30077c0cdc01df05b50077c033401df08ff0077c1a8c01df02b90077c08bc01df030f0077c2d7c01df05ff0077c167401df069d0077c0c1401df06bd0077c23cc01df09430077c291c01df09af0077c240401df09030077c0cb401df0b610077c241401df093f0077c0d2c01df05f50077c0bdc01df06950077c0f0401df075d0077c0ebc01df03850077c0fe401df03f70077c0f8c01df03fd0077c1d4c01df010d0077c1f7c01df0b0d0077c04a401df0b690077c0fec01df06a10077c046401df04e70077c050c01df0b4f05a64033612ba00cd819b80336006200cd83538033616c200cd848280336127e00cd81a580336135a00cd82ff803360b6600cd82ce803360bea00cd82da80336019a00ef8351803be126200ef8499803be01de014b84d78052e16be014b835e8052e1286014b84a38052e11e6014b85958052e021a014b80a5805760d12015d80f580576045e015d81308057604c6015d81a48057602ba016183178058604a201618127805860eba016181d78058607f2016181f98058607a2016183a9805860346016184f180586002201618271805860e9a016181b280586142a0161837f81eda02bb06a300aec24c402bb033700aec08fc02bb0b4903574052e0bfe014b82db8052e0b66014b82ce8052e0b6a014b81ea8052e07ae014b81388052e162e014b813b8052e04f6014b81718052e0c8a062e8077c1d3c01df00ef00a5c1aac0297014b01ec403be0e9e00ef81b2803be0d4600ef8499803be126200ef819b803be0bfe00ef82ce803be01de015d8350805760d76015d859b8057616c6015d8273805760fbe015d80d1805760296015d8201805760ec6015d83578057607e2015d83d6805760c5e015d857c805760fae015d83a98057604a2015d82e0805760cce015d85ba805760ebe015d847b82a2a029705fd00a5c17ec0297065d00a5c05840f8d00ef8351803be0d4e00ef81a5803be0b6600ef82fa803be0bfa00ef82da803be0bf600ef85b4803be15e600ef85b8803be0ea600ef809a803be0eba00ef815e803be139200ef8117803be116a00ef84a1803be0d7e00ef812d82dd2019b095d0066c0cdc019b00310066c2d84019b09050066c24fc019b0b3b0066c0d2c019b03570066c17fc019b059d0066c17d4019b05990066c17f4019b05950066c17ec019b00ef0066c1ab4019b0b690066c1aac019b07530066c26ac019b0b030066c1e8c019b06c90066c1d3c019b0b710066c1e74019b010d0066c0d9c019b03650066c1974019b00d50066c1e44019b014b0066c1efc019b04e70066c2d9c019b0ad50066c1f4c019b07890066c1e1c019b0a710066c033402bb075500aec155402bb054300aec148c02bb055300aec1f7c02bb07e300aec050c02bb07d700aec21b402bb0a7f00aec055402bb019500aec18ec02bb063900aec038c02bb018300aec03c402bb08a300aec058c02bb08e3054e403360bfe00cd85b380336066e00cd8581803360e9e00cd81b38033606ca00cd8066805760cba015d84d5805760d92015d84ae805760d4e015d8482805760b6e015d82d9805760b3a015d82da805760dca015d83a5805760f62015d854580576001a015d851680576144a015d8479805760cca015d83ef805760c5e015d811a805760292015d8511805760692015d8335805761386015d808c80576161a041e80a5c0d9c0297036500a5c03340297065d00a5c0434029705f500a5c2da40297075300a5c1e8c0297079d00a5c25740297090500a5c24fc0297035700a5c17fc029705b700a5c1674029705b500a5c17ec0297054100a5c15340297012b00a5c1d540297019300a5c1d2c029707b100a5c05240297019500a5c28dc02970a2500a5c1f8c0297062f00a5c288c029709c300a5c2c3402970af500a5c1dc40297079500a5c0574029709bf00a5c1a34030100ef819b803be006200ef85b0803be0bfe00ef82fe803be0bf600ef859b803be16c600ef80d1803be01de014b83e38052e0576014b81b38052e06ca014b80b08052e029602ef83cf80bbe07b202ef80a980bbe0f4602ef855b80bbe01a202ef857b81d4a0297095900a5c0cdc029706a700a5c24140297093f00a5c2cec0297034b00a5c16cc0297059d00a5c16640297059500a5c16d4029709ab00a5c2c0c029706c900a5c1d8c0297036d00a5c0434029707ad00a5c1d4c029707a300a5c1e740297079100a5c1f4c0297078900a5c1e1c029702ef00a5c0d240297056500a5c15b40297023500a5c23cc029703b100a5c2b7c0297000900a5c050c0297014b002940bbe021a02ef84ae80bbe066e02ef835380bbe120a02ef849f80bbe032602ef80a480bbe05de036b83a580dae1516036b800680dae11e6036b833280dae061e06c48177c0d2c05df06c70177c13f40dfd019384828064e127e019383358064e112a0193808b8064e0236074a80b0c2cdc02c301a300b0c138c02c306a100b0c139c02c30ad500b0c17fc02c306bb00b0c1f7c02c306a700b0c241402c3093f00b0c16c402c305b500b0c040402c30b5d00b0c227402c302d700b0c26ac02c306c900b0c058403270b1b00c9c0654032708a100c9c0d1c0327011d00c9c047c03270a9d00c9c0ed40327095100c9c23cc15d50161844e805860d92016182ff805860fbe016180d18058609c60161816b8058606ce016181b28058601aa016180668058602020161856a8058612ba0161819b80586120a0161849f8058606ae016184d6805860bea0161853f80586145a016183eb8058610da0161838e805860c6e016183388058601be0161819d80586061e016180788058601e6016180aa8058603260161852b80586137e016183358058614020161827a805860232016184248058205af0367016bc0d9405af00cd016bc1e7c05af03df016bc1e8c05af0a2d016bc1edc0ea5) (ReplayFast.packedGroup 5 0x17d85a3805f61492017d8362805f610c6017d84f3805f60d46017d819b805f60692017d8374805f6035e017d80be8090e12820243847d8090e037a024380e682802045f0b370117c068c045f04e30117c17fc045f06bb0117c1f7c045f06a10117c139c045f05b30117c16d4045f030f0117c0f84045f012d0117c054c045f02d70117c2cf4045f074f0117c26540d4d012d81f0804b60bea012d81a6804b6025a022f83a6808be07b2022f850a808be15f6071c8096c16cc025b05b50096c0c3c025b065f0096c2cf4025b074f0096c26540d4d0093818f8024e115a009380268017a00fb0031003ec1a9c00fb0b3b003ec17fc00fb05b3003ec167400fb05f5003ec166400fb05fd003ec165400fb05b5003ec17ec00fb0349003ec04d400fb0133003ec04b400fb023f003ec1b9c00fb07bf003ec198400fb0b69003ec2dc400fb04e7003ec033400fb0753003ec2d9c00fb07a3003ec1e7400fb0791003ec1f4c00fb0789003ec1e1c00fb0093003ec24e400fb093b003ec23b400fb0237003ec1aac00fb06b1003ec1d7400fb030f003ec23ec00fb007d04e94024e0bea009385b48024e0ea6009383538024e0b66009382da8024e046a009381178024e159e009384a18024e061e009380f58024e0d56009385978024e0d62009380498090e06520243803e82dd20123032d0048c1674012305990048c1654012300910121c2904048706b30121c1a5c048707870121c1f4c0f11023f82fe808fe0bf6023f8099808fe025a07c680f6c16dc03db05b100f6c09ac0eb50179859b805e607e60179858e805e60816017985bb805e60372073c8089c24140227011300bcc04c40cd5016183a7805860bfe016185798058607d6016181f78058607ca01618350805860fbe016185168139a02bb032701214052e1642014b82718052e0bea014b85b48052e10c2014b85b182a2a01df030d0077c23dc01df0953039140336006200cd84d6803360bfe00cd82ce803360b3200cd82ca80336066e00cd8066803be065a00ef847f803be120600ef8480803be0d4600ef80778052e0e9e014b81b38052e0232014b83178052e15f2014b82e08052e0ba6014b82e68052e01aa014b80948052e1286014b847b8052e12a6014b83628052e061e014b80f68052e161e014b818681c8a01ab074f006ac0d9401ab0367006ac17fc01ab05f5006ac1d7401ab03f1006ac0fe401ab03f7006ac1d4c01ab00d500a5c1f7c02970b6900a5c1f5c029704e70350404a60b6e012982da804a605ee0276808cc0d9c023305b7008cc16cc023305f5008cc2894023306af008cc18ec0233063d008cc1c74023306a9008cc2d640233033b008cc0f9c023307a7008cc2bdc0ea500ef8066803be11fe00ef8351803be120600ef8196803be066e00ef8018803be0d4e00ef85b0803be120a00ef849f803be0bfe00ef82d9803be0b3a00ef82da803be135e00ef85af803be0d7a00ef815c803be148e00ef8589803be128600ef8479803be045e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa4b0067c0d9c019f06570067c1c6c019f09ad0067c17fc019f05f50067c17f4019f05fb0067c0c3c019f0ac90067c2dc4019f03ff0067c1014019f07610067c1004019f06c30067c1a84019f01a30067c1ed4019f03510067c139c019f07630067c1384019f062f0067c2b54019f07ad0067c1ea4019f0a250067c18e4019f06370067c18f4019f07530067c1e84019f071d0067c1ec4019f07a30067c1e64019f05290067c033c02fb052d00bec1f1c02fb017d0121c1e7c048702610121c0994048709390121c24ec048708ef0121c094c048706a70121c2c0404870b470121c0a64048701e300fb405f609de017d82ff805f60cae017d834b805f6061e017d800e805f6002e017d8353805f614b6) (ReplayFast.packedGroup 0 0x67c1a5c019f074d0067c0d94019f04fb0067c1e1c019f))))
def a1 : List (Nat × Nat) := [(62,0x4b813009303f81c40c205f), (72,0x5d0097024c0dc03e01800bc04c006), (73,0x8f01840bc03e01d807c01c00b), (102,0x1c809804981c40c203f), (103,0x2bf0338114086033018009c00f), (106,0x1cc0e406702e812603a), (119,0xcc05e82ec11a08a), (137,0x58010006102b814009e019), (140,0x38e0e707202f8126036), (148,0x3fc1d60be05e02ec12603a), (150,0x15f81c20ae049819c05c00f), (165,0x67304e024c0ac048), (174,0x1d00b805802a4148088), (176,0x1c80ce06482d8126036), (188,0x7e03ac19a0ba055024c10007a03081780aa020), (201,0x34d05800e206102f016c0a0019), (246,0xc400f405e02e0126034), (279,0x1b14afc0e1057024c05c00f), (287,0x6c504981fc0c205f), (363,0x7423819a7038e0e4057024c09e02e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6250091c1d24024705dd0091c1f6402470a8b0091c025c024700a50091c2ab4024706a30091c10740247092d0091c04fc024709410091c06a402470121052a4033e0d4200cf82738033e0bfa00cf82fd8033e0f8e00cf859b8033e0cae00cf85908033e09c600cf81878033e135a00cf83a68033e06ce00cf834b8033e003a00cf85808033e168e00cf80598033e0f6e00cf83a98033e0f4600cf83ce8033e0f2200cf83e98033e11ce00cf857c8033e052e00cf80fb8033e063e00cf82ff8033e0bea00cf83178033e0e3a00cf856a8033e0d1200cf855b8033e0e6200cf85ad8033e0bde00cf80f18033e051e00cf812d8033e04c600cf84228033e012e00cf83f88033e069200cf81288033e007200cf83518033e0366075c8059c239c016705d30059c0a7403e9001d83538007611d2001d849d81b12002f09ad000bc195c002f0697000bc0c3c002f001d000bc005c016700a30059c2d1c01670a5b0059c2be4016705d30059c0a7403e90085834b80216141a0085859e8021614e2008585a3802161356008581ee80216045e06aa801bc195c006f071b001bc17fc006f05f5001bc17f4006f05fb001bc1a5c006f074d001bc0d94006f04fb001bc1e1c006f04ef001bc033c006f069f001bc00dc010b04170042c1dac010b04130042c1044010b07df0042c21cc010b062f0042c1f5c010b09fb0042c0d44010b076d0042c093c0f7900378067800de0d2e003783a6800de06ca0037827d800de0f0e0037832b800de0e3600378187800de01460037801b80216003a0085811781aaa006f030f001bc195c006f071b001bc033c006f00a3001bc1d34006f069f001bc1a5c006f0365001bc13ec006f0787001bc1414006f0509001bc13f4006f04ef001bc292c006f05ff001bc17f4006f05fb001bc00dc010b05c70042c1894010b06610042c106c010b05dd0042c1a84010b07df0042c139c010b04e90042c1f54010b07dd0042c025c010b06a30042c24b4010b00850059c1074016701a70059c2314016700a50059c05c4016701630059c20fc016701bd0059c2d4c0167013f03e340296083600a584d6802960bfe00a5850c80296124207e48042c1a8c010b06610042c0c3c010b00a30042c26b4010b05fd0042c17ec010b0aad0042c2474010b03b70042c2864010b09410042c05c4010b00850052c1f1c014b055f0052c1584014b05630052c25cc014100a382d98028e0b6a00a384ca81a9a0143031f0050c24b4014300610050c070c03750097834b8025e061e009781598025e11ca009785818025e05b2009785808025e051e0097814b82d1a010b09ad0042c2474010b0a190042c2ab4010b035f0042c18cc010b06310042c171c010b05f50042c1a5c010b030f0042c0d84010b09410042c05c4010b01af0042c293c010b092d0042c2c04010b013f0042c2d1c010b0a550042c239c010b02970042c07dc010b03470042c1c8c010b094f017f400de0e9a0037850a800de0d3e003781b2800de09f6003784d6800de0bfe003782fa800de0bfa003782da800de0bf60037832b800de0d2e00378187800de0e6e00378317800de0e3a00378344800de06a200378398800de067600378147800de06920037815a800de056600378353800de0d4600378496800de1602003785a3800de11ce00378578800de16b6003780fa800de0bda003782f7800de03c600378042800de16d200378375800de0ea6003784b9800de0f46003783fd800de0f3a003783ba800de0eb2003784c5800de0486003780e2800de09ce003780e3800de10a60037842a800de10ae00378127800de0f7a003783df800de0a4e003783ab800de0a5200378296800de11060037812d800de128200378469800de01360037854e800de013e00378199800de036600378057800de00720037805b800de006e0097804b80182013f05b7004fc16d4013f075d004fc23bc013f0251004fc253404f5009b84698026e1316009b80b68026e024606f4804bc16dc012f09ad004bc201c012f080d004bc0d7c012f091d004bc0afc012f0785004bc1e0c012f077f004bc1dec012f0821004bc2074012f0097004dc22c401370935004dc25a401370301004dc205c013707a7004dc1914013700a3004dc204c1015009781af8025e065a009784d68025e0bfe009782fa8025e04c60097840c8025e0c8a0097840d8025e13ca009781808025e0fee0097840f8025e06b2009781368025e05be009781758025e0f02009783fe81de2006f06a7001bc1bac006f0973001bc0c4c006f05b7001bc00dc012f0061004bc01a4012f00c5004bc015c012f08dd004bc026c012f00a1004b400de061600378189800de0b6600378052800de006e009f85798027e0632009f857a81c9a007307a3001cc1e7400730759001cc234c007306a3001cc25040073098b001cc1a9c00730973001cc24b400730313001cc16cc007300b3001cc06fc007301c3001cc0724007301c1001cc0184007308dd001cc015c0073009f001cc00e4006d025b84d68096e0bfe025b845381f92049f053f0127c2b6c10b101c782fe8071e0bf601c782a68071e0a9207be80e2c0d44038b09ad00e2c17fc038b0ad500e2c21b4038b07df00e2c1644038b058f00e2c164c038b00b300e2c229c14bd00b383d1802ce0f3a00b383ac802ce0d4600b382ff802ce0b6e00b382da802ce128200b38469802ce037e00b380e2802ce038e00b38043802ce0166024f80b68093e0eba024f854e8093e11de024f81288093e129a027a8121c148c048707550372405f60bfe017d82fa805f60a82017d82a6805f60eaa017d83ef805f60dca07d68042c1d34010b0a150042c17d4010b071d0042c1a7c010b09ad0042c17fc010b05fd0042c17ec010b06a10042c1aec010b04e70042c1f7c010b04e90042c2b54010b07d70042c1604010b05830042c0ed4010b03d30042c25cc010b098b0042c021402fb008f00bec023402fb0b5500bec014c02fb07c700bec048c02fb0a9d00bec247402fb0a1d00bec234c15fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x5583f3801560e2600558377801560dae005584ff80156003a005582268015614ee0055849b82b3a006f0595001bc2aec006f074d001bc00e4006f0085001bc0c24006f030f001bc073c006f0037002ac09fc00a900858278802160fce06de802ac00e400ab076b002ac1a5c00ab030f002ac1bcc00ab07c5002ac152c00ab07e7002ac1c4c00ab06ef002ac1b5c00ab09ff002ac007400ab044d002ac29dc00ab09370570400e60d2e00398203800e60fce00398389800e60dde0039836b800e608a2003981d4800e609a6003984b5829da006f0697001bc0c3c006f0b69001bc1d4c006f07a3001bc1e74006f0791001bc00dc0073079f001cc006c007306d7001cc0084007309ff001cc1f9c00730881001cc105400730a77001cc24dc15c10037834b800de061e00378196800de003a003784ff800de003200378440800de12760037837c800de128a0260800ec0c44003b096b000ec07d4003b093904cd4005e0cae0017838d8005e0bf6001782fe8005e0bea001780428005e0e9a0017801b8005e06ce001781b28005e01a20017800b800760802001d83b5800760812001d850a8007610e6001d83aa81ec2002f0657000bc1c6c002f074d000bc0d94002f0667000bc2c84002f04e3000bc1ed4002f04e1000bc1ea4002f07a1000bc1e64002f0697000bc2c64002f0787000bc1414002f0589000bc0d9c002f00d1000bc161c002f0577000bc15c4002f0579000bc15ec002f034d000bc26b4002f05ff000bc17d4002f05fd000bc17ec002f030f000bc005c003b012d000ec007400730b01001cc2d1c007308e7001cc02cc00730af9001cc1ec4007307b7001cc0a5c00730753001cc07dc007307a3001cc1e7400730791001cc1f4c00730039002ac2db400ab0755002ac198400ab0541002ac155c00ab0555002ac18bc00ab071d002ac1a2400ab07bf002ac1cc400ab0b5b002ac17bc00ab01e3002ac0a3c00ab04e7002ac025c00ab07f1002ac1d6400ab0349002ac2b5400ab06a3002ac25cc00ab098b002ac096c00ab0941002ac0154019f01c100dd400e60cae0039838d800e6164200398271800e6061e003984d6800e60e9a003981b3800e60d2e0039800e800e61602003985a3800e60166003983db800e60ea6003983d1800e60f3a003983c8800e60fa600398473800e615f20039814b800e603ee0039818f800e60f0e003983da800e609c2003983d4800e60f42003983cc800e6002e00398282800e60a120039827e800e606ca00398525800e60bfe003982fa800e60bfa003982fd800e60d420039859b800e60f8e00398273800e6024600398317800e60e3a0039856a800e60d120039855b800e6019e00398398800e616b6003982f7800e603c600398147800e604b600398422800e611ca00398477800e60fe2003981a4800e60072013f8351804fe0366075c8091c1a84024704e70091c13a4024705fd0091c17ec024707c70091c0c3c0247001d0091c2c84024704e30091c171c0247) (ReplayFast.packedGroup 2 0x2ac0c3c00ab0037002ac169c00ab0291002ac2aec00ab074d002ac1dac00ab0595002ac1a5c00ab0055004bc17dc012f0203004bc1eec012f054f004bc1f9c012f0713004bc1bbc012f06d7004bc0e34012f001d0226401560ed60055834b80156061e00558439801560f8a0055830f801560a96))))
def a2 : List (Nat × Nat) := [(11,0x57e04502180c000f), (14,0x3b81a00af053024411c088), (27,0x2bf03b81c00de068033c14c096044021c0c000f), (28,0xafc0e006a834019e092044018009e00f), (42,0x36295f81dc0e006f034019e0a6044021c0c000f), (66,0x15f8124023), (77,0x2b013807d038816c05a02a010007403400c), (79,0xc900fd07582bc12603a), (80,0x1fc08003f81d80dc05e010007c034016), (81,0xe1067824c11c01e), (82,0xe820e5070833c126070), (89,0x3841920c7058024411c010), (190,0x1c0cd880e6072024c0cc05b), (227,0x1bb8126073), (289,0x1b101a8065), (295,0x1c703901a80cc06402b8130044004), (301,0x3a083b81d80e1067824c0e4070)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b001bc1f9c006f06ef001bc27fc006f0947001bc1b5c006f059f001bc0c3c006f0037001cc07dc00730039002ac172400ab04d5002ac24ec15c100398187800e6002e003982ca800e60b3e0039855d800e60e9a0039834b800e60036003983f3800e60dae00398377800e613fe0039801b800e603a6003980e8800e6128e003980ea800e60ea200398282800e6063e003982d1800e60d1a003983b5800e60cae0039801c80156066e0055849d80156127a0055846f8015611da005582698015600aa006d83cf801b6084e006d8265801b6099e006d826d801b60e3a006d811b801b60f46006d8468801b616b6006d82f1801b603c6006d810c801b60ea6006d8219801b614ca006d8266801b6068a006d85b4801b61212006d84c5801b609ae006d836e801b61352006d84a0801b6039206b6801cc00dc00730ae1001cc2b8c09a50037849b800de12d60037826982b820037059f000dc168400370abb000dc1d3400370595000dc195c0037030f000dc103c00370415000dc101c003706d3000dc00dc0037001b001cc0f6c00730689001cc24ec007306f9001cc251404c100378203800de082a00378207800de0b3e00378185800de0b2a0037832b800de0d2e00378187800de13fe003780ea800de128e003780e8800de03a600378570800de0e3a003781d5800de079a0037849b800de11da003785ad800de11a200378531800de07ea003781d9800de061a003784c48282a004300170010c2aec0043074d0010c1dac004305950010c195c004306970010c0c3c004300390010c00dc0043028b0010c008400db031f0036c01cc00db07e70036c153c00db050f0036c143400db05110036c152c00db040f0036c105400db06dd0036c1a2400db069d0036c2da400db03db0036c106400db07530036c006c00db08ff0036c1e8c00db09ff0036c29dc00db00cf0036c1e7400db09470036c24dc00db097b0036c25f400db01fd0036c080400db02030036c1e5400db07590036c1cec00db03ab0036c0fa400db006d004bc27ac012f00bd05b5401ce0b2a0073855d801ce0e9a00738010801ce063e00738145801ce007200738346801ce0ed60073832b801ce0d2e00738187801ce0dde0073836b801ce13fe0073853b801ce019e007384a3801ce126e007384ba801ce12d6007384bd801ce12fa007380fe801ce040200738101801ce0e8e0073826b801ce09b2007383cf801ce09aa00738266801ce099600738213801ce099e00738300801ce04220073839d801ce0f460073834e801ce119e007381a2801ce086600738268801ce0ea60073826d801ce1212007384c5801ce12ca007385b4801ce1352007384a0801ce0dba007380e481ada004306570010c1a5c004300210039c1f9c00e707130039c1b5c00e704590039c115400e7068902264008607760021820780086082a00218010801ce0d1203da801bc005c006f0abb001bc1d34006f067b001bc1654006f0697001bc0c3c006f00370039c0c9400e70073004bc0c7c012f0021004bc1c4c012f0019004bc1f9c012f09ff004bc143c012f050d004bc1444012f03db004bc08ec012f023d004bc25ac012f03cd004bc0fa4012f01f5004bc233c012f090b004bc0c84012f00a7004bc02a400c10073800b801ce006e007382d4801ce064a007382ca801ce1576007383a6801ce007200738074801ce0ed600738042801ce0cae0073834b801ce061e0073804b801ce08b2007381dd801ce089e0073822b801ce08aa00738229801ce1102007383f3801ce0f82007383ef801ce0f2200738377801ce0dae007383a8801ce09c6007383ce801ce13fe00738226801ce09fa007383da801ce0f460073811d801ce047a00738120801ce12d600738270801ce0ea600738225801ce0f5600738317801ce03f2007380fa801ce0f52007385b4801ce119e00738494801ce1272007384a4801ce11ea007383dc801ce0d1e007384e6801ce15ca007384cc801ce14de00738211801ce0e46007383b6801ce0c8e007382e0801ce0fae00738148801ce0f6e007380ac801ce0da200738003801ce08b6007380398048e032209d8804bc16a4012f05a5004bc1654012f0abb004bc1d34012f0039004bc1dac012f0657004bc1a5c012f030f004bc025c024702910091c033c0247001b0091c1bbc024707e70091c153c024705510091c152c02470ac10091c0f6c0247040f0091c10540247040d0091c1f7c024706dd0091c1db4024702410091c24ec02470b690091c223c024706f90091c1d4c024706470091c2514024707a304454033e0d2e00cf81878033e13fe00cf853b8033e128e00cf849b808c2012f0039004bc1a5c012f0055004bc1b4c012f0415004bc1f9c012f06ef004bc27fc012f096b053b400de002e003782ca800de1576003783a6800de00720037834b800de061e0037801b8025e00aa0097800e8025e13fe0097800c8025e0dde009783f38025e07760097820a81b4a00ab0055004bc1a5c012f04d9004bc0f6c012f06d3004bc1f9c012f07130226401560d2e0055836b801560042005583f38015607760055820a81b4a006f0017001bc1654006f0abb001bc1d34006f0039001bc1dac006f0085001bc1a5c006f030f001bc00dc00ab05a7002ac0a4400ab0055004bc2da4012f0753004bc1e8c012f079d004bc1e44012f00970067c2204019f02030067c033c0247079f0091c006c024706d70091c27fc02470a770091c1f9c024709470091c24dc0247054f0091c152c024702330091c187c0f7d00cf800b8033e006e00cf82ca8033e157600cf83a68033e007200cf802a8033e16d200cf83a98033e0f4600cf83ce8033e0f2200cf80428033e012e00cf84408033e040600cf81878033e0b4e00cf81488033e0cae00cf834b8033e065a00cf800e8033e127600cf84ff8033e04c200cf812f8033e0dde00cf84a28033e12da00cf81948033e0c8e00cf81298033e0fce00cf820a81cea012f0697004bc0c3c012f0021004bc0064012f079f004bc007413fd) (ReplayFast.packedGroup 5 0x1c900eec236403bb01d300eec18b403bb062b00eec18a403bb059b00eec165c03bb062700eec128c03bb037700eec127c03bb049b00eec2b1403bb03c300eec1f7c03bb076500eec1ec403bb07b900eec1b1c03bb00d100eec034c03bb075700eec022c03bb07e900eec1f7403bb007b00434075606ce01d580e9807560f5a01d585638075615860ac480e9c18a403a7059700e9c17c403a705c302e5407460c4e01d184fe8074614a2071c80e7c0c340e3d01c5847780716066601c584a98071612da01c5812680716032201c580e28073e0b2e01cf82dd8073e0b3601cf82dc8073e0b7e01cf83378073e0ca201cf858a8073e143601cf813c8073e04f601cf80f78073e061a01cf82f78073e0c4201cf80e780746144e01d1810781c82039f059b00e7c2a6c039f01e7005e407260b3601c982cb8072606d201c9852e82b42038b095300e2c25b4038b024d00e2c06fc038b08ef00e2c069c038b019100e2c0cac038b033300e2c2b94038b074f00e2c0d9c038b017100e2c1c6c038b01c500e4c0954039301c900e7c16bc039f027500e7c1904039f062f00e7c18e4039f063d01334072612da01c984a980726065601c9812680726038a01c9812a8072611de01c980d380726032201c980df8072615ca01c983a78072606ce01c98454807260ce201c9831f818ba038b08ef00e2c254c038b024d00e2c0644038b096d00e2c069c038b01bf00e2c2b94038b074f00e2c0d9c038b017100e2c1c6c038b033300e2c16ac038b05ad00e2c22a4038b067100e2c09d4038b06430317406fe065601bf8318806fe0c6a025680d4c1d3c0353074d00d4c16ec0353066f00d4c0a34162901a781998069e0c9201a78325809e20323033300c8c16d4032305b7013d405c615d2017182d4809a202c7096d00b1c254c02c7032b00b1c18c402c70635051e404fe0a26013f828a804fe0eb2013f846c804fe002200888096c0cb4025b08c303654048e13120b508090c17c4024307350090c17ec024308a50090c298c024301f50090c0764024301d10090c1c74024301dd038d403a60be200e9839a803a60bf600e98452803a60bf200e984b5803a614c600e98571807d2019f057f0067c1f7c019f057d0067c15ec019f04e90067c2d9c019f06230067c18940fb900bd818d8086a01530a910054c1cbc0153020303004029e02420aae804bc0854012f0239004bc09bc04f500738196801ce12ce068e8036c05dc00db094100de4015609d20055856a801560c460055831281962007307b9001cc1db40073076b001cc1bcc007307cb001cc137c007304dd0552400de09ca0037836e800de0f8a003782a0800de0be207c08010c25cc14c1001b800b8006e0042001b82cf8006e1576001b83a68006e0b2a001b834b8006e061e001b800d800de0fce00378377800de0dae003784ff800de128e0037801b800e609b20039849d800e613da0039814581be2006f0697001bc005c006f0abb001bc1d34006f0595001bc0084006f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x201804580806011a020184dd80806139e02018081808060eaa02018162808060f720201825c808061456076c80fec0c8c03fb062d00fec18ac03fb062900fec189c03fb06fd00fec021c03fb0a2b00fec01ec03fb04e700fec07e403fb076900fec1eec03fb075700fec1d5403fb07dd00fec150c0fbd01f982a0807e60a9a085880eec167403bb) (ReplayFast.packedGroup 0 0x2018316808060c4e))))
def a3 : List (Nat × Nat) := [(13,0x2bf03801a00cf04f82280c000f), (16,0x47813c05e01d807c03a00e), (27,0x1bb8d62056), (28,0x6c507f03800fc060), (42,0xe80703), (54,0xbf03f80fe07a038817809e03e), (57,0x4001e20eb06802f815e08e), (75,0x5f02f01760b7055029c14009f047022c07401e), (83,0x3f80fe07d03881b80bc05b028013409400c), (84,0x79035019e0be051028013e09d04d825c12401e), (94,0x1b409e04e026c12408a), (103,0x1c0c1e4023), (116,0xe406b833c17c0af0510280122010), (144,0xe406b833c1600a20500264122010), (145,0x27403e01d808c03a01a), (150,0x25c03e017808c02200e), (159,0x17e02580ac01e008c03a011), (177,0x5f807282ec15e0ad), (184,0x31c17c0b005782a810e02e), (200,0xbe05e02ec154093), (211,0xf305f02f01760aa), (212,0x71817c0b005782a814602e), (223,0xe505e02c015a0aa), (226,0x5d82bc15a02e), (228,0x5800518248120010), (231,0xac04e024011a08a), (232,0x1c706d03501980a3), (233,0x6a833818e0a3), (234,0xce61c706b833814609c), (238,0x160019c0c806382b0146090036013808e03c016808001c00c), (252,0x3501980c805b0260120044004), (254,0x34d84b01b40d4056028c0d806602601200780300168030016004), (256,0xd3612d06f03701b00d4068028c14004f016807402200e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6380e48018e038a006380ee8018e0e9a006382cd8018e128a006381998018e11de006382df8018e0b7a0063813c8018e04f6006383108018e0636006383a78018e03d60063810d8018e0402006384938018e0c4e006384fe8018e0e3a006385038018e04560063834c8018e04b2006381878018e065e006384578018e004a006380328018e0116006380a48018e045a0063811e8018e0f3a006383d18018e0ea6006381208018e042a006384da8018e00c6024d802f809360902024d8485809360606024d8173811c2048309fd0120c0d040483062d0120c189c048304430120c111404830a2b0120c139c048300370120c138c0475006384fe8018e0682006382df8018e0c5a006382dd8018e0c4e006384d28018e00c6024184ac8090612160241818b809060dfa02418139809061456024182458090609ce0241801b8090609c6023a811ec249c047b0627011ec2514047b0333011ec23bc047b05bf011ec16f4047b0279011ec09ec047b0621011ec27f4047b0a07011ec259c047b032f011ec22bc047b0323011ec0714047b0791011ec2204047b0215011ec08a40eb1023b85b4808ee0f5e023b853e81eea045b01890116c0194045b09670116c249c045b06270116c2514045b03330116c23bc045b05bf0116c16f4045b02790116c09ec045b06210116c27f4045b0a070116c08ac045b032f0116c0c6c045b062d0116c18ac045b06290116c0714045b04410116c12e4045b04790116c12f4045b04bb0116c1dbc045b02150116c26d4045b07df0116c1964045b0a870116c2694045b04c10116c1f8c045b09610116c0bcc045b08d503e4408ae0206022b8082812ea045303230114c2204045303330114c16fc045305bd0114c09e40453027b0114c18840453031b0114c18b4045305bb0114c189c045300650114c022c045301490114c26d40453005f0114c225c045309590114c242c045303170114c1bf4045302730114c28ac045307a70114c122c0453048f0114c1224045304e70114c1d4c045301050114c0bcc04530a6d0114c2da40453048d0114c04740f75021583138085610ca0215809b8085609720a388100c0c74040306050100c1714040306070100c2bb4044501dd84b38077612de01dd84a280776066601dd8477807760b7e01dd82de8077604f201dd813d807760c4201dd818d807760b3a01dd82cd8077603ba0201834d8080603d6020184fe80806043602018302808060b8a0201830380806063a020185768088a03bb036500eec0d9c03bb059d00eec072403bb030f00eec0cbc03bb094500eec249c03bb031b00eec166c03bb065700eec165c03bb0a2700eec074c03bb01fd00eec08b403bb022b00eec083c03bb09fd00eec074403bb01cf00eec294403bb060900eec075403bb033b00eec1d4c03bb07a300eec1e7403bb079100eec1d6403bb079500eec1e3403bb000b00eec1fcc03bb01dd0100c23040403098b0100c0804042b0029010ac0164042b0711010ac0d1c042b0281010ac1bc4042b033d014f40806128a020184578080606160201800180806041607ec8046c0ccc011b08ef0046c16fc011b05bd0046c09e4011b027b0046c1884011b031b0046c0d74011b062d0046c1674011b059b0046c195c011b05bb0046c165c011b06270046c0714011b066f0046c06a4011b0b150046c0c3c011b03670046c0d94011b03550046c07bc011b0a270046c08b4011b02290046c083c011b01cf0046c074c011b09fd0046c0744011b0a510046c0754011b07530046c1e8c011b079d0046c1e44011b07590046c1e34011b078b0046c1fcc011b01c90046c2304011b098b0046c2364011b00110046c0774011b01fd0046c08dc011b00d30046c08e4011b023b0046c0164011b008d0100c1b1c040306fd0100c1ec404030a2b0100c2b14040302150100c139c0403065f0100408ee06ce023b81b2808ee03fa023b832b808ee03a6023b84fe808ee03aa023b83a9808ee0f46023b83ce808ee0f22023b83c6808ee0fe6023b8008808ee11b2023b84c5808ee1182023b80e8808ee0676023b8528808ee0c5a023b8315808ee0c52023b82cd808ee0c4e023b8388808ee139e023b81a3808ee0502023b819e808ee1376023b8045808ee0dfa023b8515808ee09ce023b810a808ee0f62023b8354808ee01a2023b8251808ee0eca023b83ef808ee0f72023b83dd808ee0eae023b843f808ee0fba023b803d8209a042b0627010ac18b4042b0011010ac262c042b08d9010ac0cec042b0347010ac0a04042b033d010ac26ec042b008b010ac1bf4042b0a2b010ac139c042b02150562408e60b3a023980e4808e60022023984c5808e61182023982cd808e60b2e0239811c808ee0e3207e88069c074c01a700d70069c034c04770ac503d8408e60b3a023980e4808e611b202398316808e60b36023982cb808e60c4e0239802c808e6011a0239837b808e60d8e0239837e808e60fd2023983d8808e61456023982738080a046f08c1011bc13cc046f04f7011bc00a4046f0059002b408be0c5a022f8315808be0c52022f8313808be09d2022f8515808be0aea022f82b9808be0fbe07dc810ac0cec042b0347010ac1554042b0281010ac1d54042b033d010ac1eec042b09bb010ac0384042b0565010ac03cc01e10201800880806131602018460808060c5a02018315808060c52020182cd808060c4e020180298080614a6020184438080601ce0201841b808061052020183b4808060f760201803d808060eae020183aa808060fba020182a181f7a03fb062b00fec166c03fb091b02ed4077606ce01dd80e98077603a201dd82f5807760bce01dd81a9807760b3a01dd80e48077611b201dd84c580776118201dd819d8077613fa01dd83048077614a201dd81b2807760c5a01dd82cd807760b2e01dd83138077603ba01fd8354807f60cbe01fd806b807f60f6201fd8100807f60dfa01fd8041807f6145601fd8273807f6040601fd827c807f603fa07e88101c153c040705450101c1eec0ea9) (ReplayFast.packedGroup 5 0x6382df8018e0b7a0063813c8018e04f6006383108018e0b3a0063818d8018e0436006381008018e00c602298005808a6045e02298012808a6048202288126c2514049b09270126c0aac0e6502418032809060666024182df809060b7a0241813c8090604f6024183108090613fa0241818d80906157e02418316809060482024d822280936136a024d809e809361526024d84d2809360606024d8173809361216048a8114c0194045303330114c16fc045305bd0114c09e40453027b0114c1884045309fd0114c0c6c045306270114c18b40453022d0114c139c045303230114c18ac045306290114c1da4045307bb0114c1d5c04530b690114c1964045307530114c1e8c0453079d0114c1e44045308810114c26d404530a950114c0c0c0453060b0114c1a040453076d0114c04dc0451024180c4809060666024182de809060b7e0241813d8090606360241813c809060c4202418117809060016024184fe8090606ba02418191809060b36024183138090601c2024184138090600f6024181208093616d2024d83a9809360f46024d83ce809360f22024d844080936027a024d841a809360452024d81a381cca0483062d0120c1534048307df0120c189c0483022d0120c139c048303230120c18ac048306290120c1ee4048300ff0120c1d5c048307530120c1f7404830a870120c1e8c0483079d0120c1e44048307950120c2204048301590120c04f4048301810120c25841349022f8005808be0c4e022f8316808be045a022f8273808be0886022f8121808be0986022f83dd808be020a022f852b808be027a022f80c4808be134a022f84b081c12045b0a2b0116c15c4045d00ff83dc803fe001600ff81a0803fe0c5a00ff8315803fe0c5200ff82cd803fe0c4e00ff801b803fe0f7600ff8271803fe0a9a00ff8070803fe0f6e00ff83ef803fe0a3200ff807f808b60eae022d8012808b60cb2022d80c4808b6104e022d83f1808b6151a022d803d808b6150e022d83ee808b61422022d84ec808b60ee2022d854a808b605c203028031c27f400c703410031c18b400c7062b0031c18a400c706270031c1d6400c7045d0031c11f400c704370031c11fc00c7047b0031c1e7400c701050031c1f7c00c70a2b0031c1e8c00c704e70031c1d4c00c700370031c2da400c704e30031c1ee400c707bb0031c1edc00c707570031c04f400c70b570031c057c00c70a870031c019400c701890031c060400c70961002f400360666000d8477800360b7e000d82de8003604f2000d813d800360c42000d80e2800360b36000d804680036128a000d82ce800360636000d80ee800360e9e000d80f5800360436000d81008003613fa000d81a0800360392000d8493800360c5a000d8313800360e3a000d850380036042a000d8031800360016000d8006808b60eb2022d823d808b60f3a022d8515808b60f46022d8273808b60ea6022d801b808b609c607ae810ac22ec042b08bf02204018e011a006384b38018e0b3a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd819780036128a000d849380036115e000d81998003611de000d82df800360b7a000d813c8003604f6000d8310800360636000d82ce800360b36000d831380036038a000d80e48003603ba000d83a6800360e9e000d834c800360e06000d80f5800360436000d810080036001a006382e08018e049a006381158018e042a006382cd8018e0666) (ReplayFast.packedGroup 0 0x36011a000d812c80036061e000d84b38003612de))))
def a4 : List (Nat × Nat) := [(6,0x58005e02ec15e0a3048023c05c00b), (70,0x2f01760b0057828c12002e), (105,0x19c0c8063828c08e007), (127,0x6ee36299cc2000f007703781b40d706402f814609002780c005a02000d004401c00b), (254,0x1b40ce065831c146047), (256,0x3541780ac050027412008a), (257,0x6ee34d83681a8013), (266,0xe00518278042011), (277,0x1e00e0051814409e011), (278,0x38183c81c80a3), (279,0x7803681a80cf051827812006502780c005a02000d004401c00b), (283,0x13809001e00c003a01a0088038018005), (284,0x58006d03501900a3048011c05a01d007002800c004), (285,0x1bb8d386730b003681a80cc038818409e020), (286,0x5f8088835019e0c905e02ec1620af051827809e02e010004401c00c), (294,0x7203841bc0d4067833416209d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2190117c1e34045f050f0117c1e2c045f02290117c1974045f00d70117c1f14045f06ad03f4408a60e9e022981b3808a603a6022981b2808a60c4e02298316808a6045a02298273808a60b3a022982cd808a60b2e022981bb808a60936022983f4808a60eca0229858f81f12043f074f010fc0d9c043f01d3010fc1eb4043f0ac30562408660b76021983a78086606ce02198314808660b2e021982e5808660ba2021984aa808660b72021982e98086611660219812580866066a021982ce808660b360219832b808660f22021983ca808660f1a02198464808660f16021983f98086603920219800880866046e02198031808660a960219856981fa200c7074f0031c0d9c00c706290031c165c00c705cb0031c170400c701d30031c189c00c7062d0031c08b400c704e70031c0c8c00c70a8b0031c1ef400c707c50031c1d7c00c7076d0031c1d5400c70ac50031c040c00c7055504494012e1276004b83a78012e06ce004b80e98012e0c4e004b83168012e045a004b82738012e0b3a004b84fe8012e0682004b83078012e0c26004b801b8012e09c6004b80da8012e0ea6004b83d18012e0f3a004b83c88012e0f1a004b83c58012e0392004b80258018e12860063837d8018e01fe006383ac8018e11b20062807fc254c01ff08f9007c4018e06360063819a8018e0b3a0063805c8018e0e9e006381b38018e06ca006380e98018e13fa006385288018e01a6006382cd8018e0b2e006383138018e0c5a006381168018e09ce006381a08018e006e006382718018e036a006383a98018e0f46006383ce8018e0f22006383c68018e0f16006383f48018e03920063807f8018e043e00628025c1674009700b90025c1d3c009703670025c0d94009701d30025c27f400970a510025c034c0097059b0025c165c009706270025c18b40097022d0025c139c009703410025c00dc009704e30025c06d4009707530025c1e8c0097079d0025c1e440097078d0025c1e2c009707e90025c0724009706130025c183c009701d10025c24ec0097004b010cc23cc043306fb010cc0c6c0433020f010cc1d74043301d5010cc2364043308d70031407560eb201d584b680772036b074f00dac2944036b0ac703db402e60e9e00b981b3802e603a600b984fe802e614a200b98313802e60c5a00b98116802e609ce00b981e1802e6040600b9835481ec200c7074f0031c0d9c00c701d30031c189c00c7062d0031c08b400c704e70031c18ac00c706290031c13d400c704f30031c13e400c705250031c1ab400c703770031c0dec00c703750031c1ee400c707bb0031c197c00c707df0031c1d5c00c707dd0031c01e400c701b50031c21bc00c7008b0031c02e400c700290031c257c015d004b83a78012e06ce004b81b28012e03a6004b84fe8012e14a2004b80698012e0c26004b83078012e03a2004b849d8012e063e004b83138012e0c5a004b81168012e09ce004b82ce8012e0cae004b80ea8012e0ea6004b83d18012e0f3a004b83c88012e0f1a004b83c58012e0fe6004b80e48012e00c6004b83ae8012e1312004b807c8012e046a004b84a28012e03ba004b811c8012e11b2004b807f8012e0d5a004b802581eea03bb05b900eec16f403bb075900eec095c03bb05ef050d403fe0b3a00ff83a7803fe06ce00ff80e9803fe13fa00ff80ea803fe0ea600ff83d1803fe0f3a00ff83c8803fe0f1a00ff83c5803fe039200ff832b803fe0fe600ff81b2803fe14a200ff8069803fe002200ff811b808e201f3059d007cc166c01f3031b010c4018e0b3a006383a78018e06ce006380e98018e13fa006380ea8018e0ea6006383d18018e0f3a006383c88018e0f1a006383c58018e03920063832b8018e0fe6006381b28018e14a2006380698018e065a006382df8018e0b7a006381998018e038a006380468018e04f6006383ac8018e065e0063818d8018e1316006380088018e046e02388006c0ccc001b08ef0006c16fc001b05bd0006c09e4001b027b0006c1884001b059b0006c165c001b000d0031c1e2c00c7078d0031c1e4400c7079d0031c1e8c00c707530031c018c01f3074f007cc289c01f30367007cc083c01f301d3007cc075413f9006380068018e0f16006383c68018e0f22006383ce8018e0f46006383a98018e011a0063812c8018e061e006384b38018e12de006381978018e128a006384938018e0666006384778018e0b7e006382de8018e04f20063813d8018e0c420063818d8018e06ba006383138018e0c5a006381168018e09ce006382ce8018e0b36006380e28018e0d32006380f58018e0436006381008018e13fa006385b48018e06820063834d8018e0f760063801b8018e0e9a006380708018e09c6006383da8018e09c2006383d48018e0f42006383cc8018e0f26006383cd8018e0fa200638031803e6073e00f9807f803e60d7200f9807c8218201ff0629007fc023401ff0967007fc0e7c01ff062b007fc0ccc01ff08ef007fc16fc01ff05bd007fc09e401ff027b007fc188401ff01c5007fc166c01ff0945007fc167401ff031b007fc086c01ff0201007fc27f401ff069b007fc1d3401ff062d007fc189c01ff022d007fc139c01ff0b69007fc1eec01ff054d007fc1f7c01ff07b9007fc0e7401ff0757007fc2a1c01ff0659007fc04f401ff0341007fc00dc01ff04e3007fc0cbc01ff0927007fc0d7401ff00ff00eec170403bb024d00eec1edc03bb039b00eec057c03bb08ad00eec29ac03bb011d00eec24fc03bb03a500eec060403bb02f300eec29ec152900ff8313803fe0c5a00ff8116803fe09ce00ff81a0803fe006e00ff8271803fe0d3600ff83a6803fe16d200ff83dc803fe0e3a00ff83d7803fe147200ff8456803fe02360a6a8031c189c00c7062d0031c08b400c704e70031c27f400c703410031c00dc00c704e30031c1a6c00c7074d0031c2da400c707bb0031c038400c707b90031c22ec00c700ff0031c08bc00c705c10031c281c00c70a390031c1ebc00c7022b0031c046c14d5) (ReplayFast.packedGroup 5 0x4b83148012e0b3a004b82cd8012e0b76004b82cb8012e0096009d82fb802760b96009d82e0802760ba6009d82e8802760b9e009d82e680276015a009d832e8027601ae009d83e2802760d5a009d85b4802760ea6009d83d1802760f3a009d83c8802760f1a009d83c5802760392009d83f4802760a8a009d83aa802760ebe009d85458027611e6009d810880276013a016981de805a612da0169847c805a6162a0169812b805a61436016981aa805a606a601698186805a60176016980b4806b6078a01ad8152806b6056202c480b4c1d3c02d3036700b4c18a402d3059700b4c17dc02d305cb00b4c170402d3062b00b4c166c02d3062700b4c18b402d3022d00b4c139c02d3065d00b4c1f1402d301d300b4c151402d3075500b4c1d7c02d3065f00b4c1ef402d3024300b4c1d5c02d3055100b4c1f7c02d307dd00b4c036c02d305df00b4c1d0c02d3034500b4c22fc02d3089b00b4c03cc02d3082d00b4c03c402d3034700b4c049402d3034900b4c04d402d302a300b4c0f2402d302f101e5402ee0b7200bb82dd802ee048a0794804ec1d3c013b05f7004ec02b4013b065d004ec0c8c013b0367004ec18a4013b0597004ec172c013b05c1004ec189c013b062d004ec08b4013b04e7004ec1f14013b01d3004ec1674013b06ad004ec0d94013b00d7004ec166c013b0b69004ec1d4c013b07a3004ec1e74013b0791004ec1e34013b078b004ec1fa4013b0545004ec1d54013b075f004ec2a2c013b0211004ec23cc013b031d004ec197c013b07bd004ec090c013b0757004ec18ac013b0551004ec1f7c013b07dd004ec036c013b01c9004ec0cac013b0aed004ec027401770169005dc089401770347005dc0a9401770a73005dc22fc0ed9009d8056802760e9e009d81b3802760c52009d82cb802760b96009d82e68027603a6009d8316802760b3a009d82cd80276124a009d84a180276013a00bb810c802ee069607408056c1d3c015b03670056c074c015b0ac50056c0f0c015b02290056c1eb4015b078b0056c1d4c015b078d0056c1e8c015b079d03c84027612ae009d847b8027612a2009d82dd802760e9e009d81b3802760c52009d82cb802760b96009d82e88027612aa009d82dc802760ba6009d8459802760496009d819a8027603a6009d81b2802760c4e009d831680276045a009d8273802760c56009d82ce802760b36009d832e802760cbe009d806b802760f7a009d83e2802760d5a009d85b4802760486009d842e802760ea6009d83ab802760f46009d83ae802760f3a009d83c8802760f2a009d83c680276119a009d8035802760f16009d83f4802760a16009d8287802760aa2009d8288802760792009d83ef80276013a00ad83ee802b6017600ad803c802b6035a00ac810cc1d3c04330367010cc18a404330597010cc172c04330339010cc074c04330365010cc189c0433062d010cc08b4043304e7010cc16740433059b010cc087c04330753010cc1e8c0433079d010cc1e440433))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8f3004ec0d2c013b02a5004ec0ac40589004b849d8012e0e9e004b81b38012e03a6004b81b28012e0c4e004b83168012e045a004b82738012e0646004b82dc8012e0b7a) (ReplayFast.packedGroup 0 0x13b))))
def a5 : List (Nat × Nat) := [(6,0x5e02ec15e0a3048023c05c00b), (37,0x33815e0a304f824001c00a), (49,0x70035819c0a304e015806002d00e806802200e), (78,0x1c20db06c034013e09d), (86,0xd6067028c09c00a), (92,0x6d0338146013), (93,0xbf00e8058028c110028), (124,0xda05d028c13809b), (127,0xda05e82b414609b), (218,0x34e19cc1ae0ce), (234,0xbf00cd05e02bc14602c), (238,0xbf00cd05e02c014602c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298025800a60e9e002981b3800a612de00298120800a610d200298313800a60c5a00298116800a609ce002981a0800a6006e00298271800a6036a002983a9800a60eba0029803b800a611ae002983d1800a611b20029849d800a60b7a002982dd800a6162a002982fb800a604320029811c800a6117e00298309800a60c1200298308800a60c1e002982dc800a60df60029818d800a601f2002980148022604920089819880226140a008984c08022612ca008983ad80226012a008980588022601920089805a8022611ba0089833280226020602288014c1d74005308d70014c1e8c005308d90014c16ec005305970014c0c2c005307250014c076c005300290044c0c640113020d0044c22dc011307070044c02fc0113008b0044c02d4011301fb0044c0d8c011309c30044c02240133075b004cc02c401330099046e401660b720059832b801660b76005982cb801661166005984a180166066a00598124801660df600598185801660e4a0059818d8016600520059818c80166041a0059802c80886062a022181108094600ae07f28122c24ec048b032b0122c0754048b09430122c03fc0df5024182dc809060b76024182e9809060ba202448004c1e440013078d0004c16e4001305bd0004c195c0013030d0004c00240483000b0120c1fcc048307590120c25b4048308f9050d405a60f22016983c6805a6061e01698025805a61276016983a7805a606ce016980e9805a606ca01698196805a60c4e01698316805a6045a01698273805a60b7a016982cd805a60b76016980b48090614520241813380906145e024184aa8090612da024184b380906001a024183ac80906046a0241811c80906117e02418125809060d520241832e8090604560241812080946006e0251844d8094610d2025183d88094609c6025180a4809460bee02518307809460c2602518075809460f6e0251837d809460ea60251818d809460eba0251803b8209a049702390125c1d3c049703670125c074c049706270125c18b40497022d0125c139c0497049b0125c2b14049704a10125c1d940497093f0125c04340285024183a78090614a2024182e08090604720241845f809061196024181b38090603a602418313809060c5a024181168090609ce02418315809060c520241832e809060cbe02418115809060f8a024183de809061136024185b4809060486024183ab809060116024183a98090610f2024183ae80906151a0241846b8090600ee024180438090602de024180b3809060ebe024183ee809060eaa024182a181f7a0473074f011cc0d9c047301d3011cc189c0473062d011cc08b40473049d011cc1db40473021f011cc1aa40473065d011cc1ef404730a5103d8408d60e9e023581b3808d603a602358316808d60b3a023582cd808d60696023583a0808d6067a023582e6808d6054202358434808d60bca06f080b4c24ec02d3074f00b4c0d9c02d301d300b4c18b402d3062900b4c167402d3059b00b4c165c02d30169011ac0d2c046b08e9011ac06b4046b0219011ac1d04046b05f7011ac17340b95016983a7805a606ce016980e9805a606ca01698313805a60c5a01698116805a609ce016980b4808d6093602358562808d6093a023583b2808d60452023580a1808d602120235829481d2a028708bf00a1c232c0287036500a1c226c0287014900a1c08bc0287055f00a1c1f14028706dd00a1c29440287056500a1c1ec40287052b00a1408be117e022f8380808be0cd2022f8335808be0e96022f808d808be0ab206dc8114c24fc0453092b0114c1284045302d30253405a606aa016983a7805a606ce016980e9805a606ca01698313805a60c5a01698116805a609ce01698315805a60c5201698354805a602d2022984fe808a614a2022983d8808a6043e0229845f808a602060229844d808a601e6022980a4808a601d602298078808a60256022983b4808a60f7602298121808a60eaa022983ab808a602d606588075c03ac045300e10114c2c1c045307bb03aa4087e0c4e021f83168087e045a021f82548087e0eda021f83dc81d520433074f010cc0d9c043301d3010cc0744043309fd010cc18b40433059d010cc166c0433034b010cc23a4043301ad010cc1d04043305e50378406b606aa01ad8315806b60c5201ad8470806b6124202da80b4c1d3c02d3065d00b4c0d5402d3036700b4c074c02d3062700b4c18b402d3022d00b4c139c02d3032300b4c18ac02d3062900b4c195c02d3059700b4c17dc02d305cb00b4c1ef402d307c500b4c170402d305cf00b4c173402d3024300b4c21e402d3016900d6c2a2c035b07f300d6c1d7c035b08c100d6c1d54035b016b00d6c0ac4035b08e900d6c1a04035b08e100d6c248405b5016b8313805ae0c5a016b8116805ae0eda016b8081805ae1136016b80a4806b202d3074f00b4c197402d3062700b4c0d9c02d3062900b4c165c02d305f700b4c172c02d301d300b4c18b402d3022d00b4c139c02d307c500b4c090c02d3087900b4c173402d305cf00b4c170402d307bd00b4c0d1402d3065f00b4c0d5402d308cb00b4c13b402d3032300b4c084402d3009d00b4c1db402d3010300b4c22fc02d3089b00b4c03cc02d3014900b4c062402d301ad00b4c1d5402d3075f00b4c037402d300f100b4c0d2402d3013500b4c05a402d70a9500b5c0d1c02d702a900b5c0b4c02d7082d00b5c2a3402d7016b010cc0594043304c7042d406b60c5a01ad82aa806b60a8601ad82a9806b6160e01ad80a1806b6026a01ad849f806b6152a01ad816981f9202d3074f00b4c197402d3062700b4c0d9c02d3062900b4c165c02d305f700b4c172c02d301d300b4c18b402d3022d00b4c139c02d307c500b4c090c02d3087900b4c170402d3034500b4c197c02d3035500b4c13b402d3032300b4c18ac02d3059b00b4c147402d300dd00b4c177c02d300f100b4c0a8c02d3013500b4c2a5402d302d300b4c0bc402d30a8d00b4c24fc02d3018300b4c05ac02d3016500b4c131c10b5) (ReplayFast.packedGroup 5 0x967002cc0d5400b30759002cc1e5400b302db002cc016400c700630044c1974011300d70044c08ac011307c50044c1ef4011306ad0044c090c011308790044c2a3401130089004cc002c01330013004cc1fa40133075f004cc15140ea90089811c80226001a00898191802260052008983a9802260f46008983ce802260f220089844080226026e008982ce802260f1a008983c58022603920089800c8022606aa0089845d802260e9e008981b38022603a60089844d8022602d600898079802260292008983aa8022601e200898536802260a72075e8031c1d3c00c703670031c074c00c709fd0031c18a400c705970031c172c00c705cf0031c173400c7032d0031c166c00c7000d0031c289c00c705bb0031c16f400c702690031c249c00c709450031c097c00c703550031c18ac00c709670031c0b6c00c700590031c08e400c700290031c1d4c00c707a30031c1e7400c7096f0031c1e5400c705c10031c0c8c00c707910031c220400c7059d0031c1e3400c7078b0031c072400c706270031c18b400c7022d0031c139c00c7049b0031c2b1400c700ad0031c128400c702290031c1d9400c7075f0031c005400c700090031c042c02850059815781a02001b059d0006c00a4001b07530006c1e8c001b079d0006c1e44001b078d0006c1e2c001b01c90006c1d3c001b03670006c074c001b032d0006c16f4001b062b0006c18a4001b06570006c16ec001b05970006c0c7c001b093b0006c003400b30269002cc097c00b30927002cc251400b3032f002cc25b400b3096f002cc259c00b30355002cc1d6400b30795002cc0b6c00b30235002cc08e400b3004b002cc27f400b305cb002cc0adc00b305c1002cc08cc00b3031b002cc085c00b30211002cc1d7400b307f3002cc235c00b30011002cc016400c70ac50031c02b400c704a10031c092c00c7075f0031c141c00c705090031c043400c7016f0031c049c00c708310043401660052005983a9801660f46005983ce801660f22005983c6801660cae005983f9801660e9e005981b3801660c52005982cb801660b960059819c801660b820059811c8016603a600598313801660c5a005981168016609ce00598191801660cba00598115801660f8a0059803180166151600598121801660cf6005983af8016613ba086a8025c0c7c0097060f0025c184c0461002983a7800a606ce002980e9800a60c4e00298316800a6045a00298273800a60f5a002985b4800a6158a0029832e800a6006e002983e2800a609c601b48006c0c3c001b004b0006c24ec001b074f0006c0d9c001b01d30006c0cb4001b05b90006c16f4001b05bb0006c165c001b06270006c1e44001b078d0006c0024001b01690006c1e54001b096f0006c2c54001b02410006c21a4001b071d0006c17dc001b060f0006c1824001b06130006c0864001b02390006c0914001b08bf0006c1d64001b08d90006c0164001b000d0014c00a4011308b50044c252c011302490044c0c2c0e49))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5cd002cc173c00b305c1002cc074c00b309fd002cc166c00b3000d002cc289c00b3059d002cc00a400b30753002cc1e8c00b3079d002cc1e4400b3078d002cc1e2c00b301c9002cc0d9400b3032d002cc189c00b3062d002cc08b400b304e7002cc16f400b3062b002cc16ec00b30269002cc097c00b30927002cc251400b3096d002cc25bc00b3) (ReplayFast.packedGroup 0 0x2cc1d3c00b30367002cc18a400b30597002cc172c00b3))))
def a6 : List (Nat × Nat) := [(4,0xbf00af051804401a00b), (6,0xce057828c13e090), (20,0x19cc19c0a3), (37,0x1ae0c705f028013e08e), (44,0x1ac0ce05f02bc146090), (117,0x3771a6c2c00da06a01840a004f025811c04000b), (161,0x3771b14d341c707002000c2050014804401c00c), (214,0x101077838419c0a3), (271,0x69b0700350146060), (276,0x3bc19c0af05182040c204e), (279,0x6ee3629a682c00e004001840bc05002380c002200e), (284,0x700338146060), (288,0x1920c705802a4146028)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x597002cc153c00b30545002cc152c00b303c3002cc02e400b306dd002cc1aa400b305f7002cc1d5400b305cb002cc1d2c00b305d3002cc173400b30a8b002cc23d4161d002783a78009e06ca002781b38009e01ae002780698009e14a200ac8006c00a4001b07530006c1e8c001b079d0006c1e44001b078d0006c1e2c001b074f0006c0d94001b03670006c1674001b059b0006c165c001b01c90006c0164001b05f70006c2944001b00b90006c034c001b000d0013c13d4004f000903f4400360e9e000d802c8003614a2000d803f800360d52000d83d88003606ce000d8304800360c1e000d82cb800360b36000d80068009e144e002782ce8009e0052002783a98009e0f46002783ce8009e0f22002783c68009e0f16002780e48009e03a6002781968009e0c5a002783158009e0c52002783138009e004e00898121802260eaa008982a18022610fa008983ab802260cb200898044802d6067a00b58081802d6020a00b58254802d60fca00b58475802d6124200b58337802d6127206808044c01fc0113059d0044c00a4011307530044c1e8c0113079d0044c1e440113078d0044c1e2c011300590044c17dc011300b90044c1d3c011303670044c0d9401130a510044c034c0113059b0044c165c011301d30044c009c011306ad0044c1fa40113065f0044c18b4011306a90044c1ec4011307550044c150c011307df0044c18a40113062b0044c189c011302430044c21f4011307570044c1f74011300e30044c1964011301d10044c18240113060f0044c003401130a270044c0c8c011308810044c07240113032d0044c16f4011305bb0044c013c011302690044c0224016b0927005ac2514016b0137005ac12a4016b02c3005ac179411d5004f800c8013e0f46004f83ce8013e066e004f849a8013e11ca004f84778013e03aa004f854a8013e0eba004f846c8013e0282004f802682692004f000d0013c0c8c004f00290013c1d4c004f07a30013c1e74004f07910013c2204004f059d0013c1e34004f078b0013c0724004f007f0013c0064004f074f0013c197c004f03670013c0d94004f00590013c2944004f00d30013c17dc004f00b90013c1824004f060f0013c165c004f059b0013c289c004f08bb0013c0cb4004f06270013c18b4004f022d0013c139c004f062b0013c18a4004f07b90013c1eec004f054d0013c04f4004f07df0013c013c004f07e90013c13cc004f05250013c1d5c004f06590013c1f74004f00df0013c02d4004f00890013c009c019309a10064c0194155500b58196802d60c5a00b5819e802d6020600b58082802d606f200b58345802d611d600b58490802d60cde00b5849c81a02009f000d0027c0c8c009f00290027c1d4c009f07a30027c1e74009f07910027c2204009f007f0027c04f4009f059d0027c1e34009f078b0027c0724009f00190027c1d3c009f03670027c074c009f00590027c17dc009f01d10027c1824009f060f0027c165c009f059b0027c289c009f08bb0027c0cb4009f05bd0027c16ec009f00e10027c013c016b0099005ac09a4016b0089005ac249c016b0945005ac259c016b033d005ac1a04045500998191802660f46009983ce802660f2200998440802660b360099819b80266126a009984778026600be009980ea802660eba0099803b820920113000d0044c0c8c011300290044c1d4c011307a30044c1e74011307910044c22040113059d0044c1e340113078b0044c07240113007f0044c0064011305970044c166c01130a270044c22ec0113032d0044c16f4011305bb0044c09a40113025f0044c0cbc011303550044c0094011300f30078401fe0e9e007f81b3801fe03a6007f802c801fe0bee007f80e8801fe0676007f81b2801fe14a2007f8069801fe0172007f8006801fe0646007f8014801fe0ea6007f83d1801fe0f3a007f83c8801fe1102007f82ce801fe0f1a007f83c5801fe0392007f845d801fe065a007f8313801fe0c5a007f8116801fe09ce007f8315801fe0c52007f82cd801fe0b2e007f8251801fe06ee007f824f801fe0936007f8562801fe0fbe007f83f4801fe0eca007f83a5801fe002a007f8004801fe0f72007f83dd801fe0a52007f8297801fe01a2007f83ab801fe009e007f8013801fe0fba007f8072801fe104e007f803d801fe00fe008983ac80226038a075c802cc165c00b3059b002cc003400b30a27002cc0c8c00b30029002cc1d4c00b307a3002cc1e7400b30791002cc220400b3059d002cc1e3400b3078b002cc072400b3074f002cc0d9c00b301d3002cc0cb400b30627002cc18b400b3022d002cc139c00b305bd002cc18ac00b30629002cc16ec00b309fd002cc172c00b305c1002cc174c00b305d1002cc173c00b305cd002cc0164011309230044c24dc011308e50044c0994011300bb0044c0d54011302db0044c28d4011302390044c02240133049b004cc2b14013300ad004cc08a401330765004cc1d7c01330015004cc00240133010900a1402260e9e008981b38022603a600898196802260c52008983138022600b200898472802260b2e008982e5802260b9e008984fe802260c5a008982ce802260ba2008982e6802261246008982cd80226001a00898513802260b7a008982dd80226126e00898132802260c56008981aa8022605b60089851a802260472008982e9802260052008983a9802260f46008983ce802260176008984b4802260f4e00898467802260f22008983c6802260f16008980e480226119600898477802260eba0089849a80226066e008981918022611020089845d8022606ca008981168022609ce0089832e8022601ae008980818022600320089809b802260f8a008983568022604860089843c80226152a008984958022600c60089844d8022600ca008984da8022601260089828781fa200c708bb0031c1e4400c7078d0031c1e2c00c705b90031c16f400c7059d0031c166c00c705970031c0c3400c700090031c286c00c707e90031c1d6400c7050f0031c235c1325) (ReplayFast.packedGroup 5 0x57304464035e0c4e00d783168035e045a00d782738035e10d200d782fb8035e0e9e00d781b38035e03a600d783d88035e0eaa00d783dd8035e0a9a00d7838e8035e067600d781a08035e06ca00d781918035e0fca00d7826182232019305bd0064c00340193096b0064c16ec01930b150064c0d54019300290064c1d4c019307a30064c1e74019307910064c0c8c0193030d0064c0c44019304f50064c0164019300270064c01fc019301f70064c079c019308810064c1d3c019303670064c2c3c019305d30064c21a4019306110064c184c019300e10064c242c019304fd0064c13fc019305010064c17dc0193060f0064c18240193078d0064c195c019300890064c003c019307f30064c02d4019301d30064c189c0193071d0064c140c0193062d0064c08b4019304e70064c16fc0193062b0064c16740193059b0064c165c019306810064c22dc019302390064c22b4019300c9006bc088c01af0227006bc0d1c01af02ad006bc2a9c01af0333006bc09e401af035d006bc194c01af02d3006bc034401af075b006bc246401af00d3006bc035c01c706a90071c1ec401c70ab30071c017c01c707bb0071c03d401c707550071c03c401c701010256403860b7e00e182dd8038616b207a6806bc0c3401af0089006bc21a401af05f7006bc13d401af000d006bc25ac01af0059006bc009c01af04ff006bc140c01af074f006bc0d9c01af01d3006bc189c01af062d006bc08b401af04e7006bc126c01af0229006bc129401af04a1006bc1d9401af016d006bc1eec01af083d00db4034e0e9e00d381b38034e03a600d383138034e0c5a00d381168034e09ce00d380978034e026e00d383dd8034e093607648068c0c2c01a3098f0068c26040e4d00c98185803260b3a00c982cb80326062a00c98104803260e5600c984c081c9a016b0029005ac1d4c016b07a3005ac18b4016b062b005ac16ec016b08b3005ac2494016b0935005ac0cd4016b0951005ac23dc016b0957005ac1c1c016b0681005ac1d74016b075b005ac1e9c016b09c3005ac08e4016b0095005ac02c4016b00b7005ac024c016b0139005ac04dc016b04a7005ac0c1c016b035d017d402260e9e008981b38022610d200898308802260c1e008982fb8022603a600898313802260e3a008980068022612d600898014802260ea6008983d1802260f3a00898196802260b72008982de802260c5a00898315802260c52008982dd802260eb2008980ea80226038a0089832780226124a0089849a80226129e0089816780226162a008981aa8022605b6008981b080226060e008981ae80bea00ff030d003fc1e4400ff078d003fc16e400ff05bd003fc195c00ff0943003fc23d400ff0a1b003fc1fcc00ff000f03ac4009e0052002783a98009e0f46002783ce8009e0f22002783c68009e0f16002782ce8009e0b36002782cb8009e004e07e8802cc1d3c00b30367002cc074c00b30627002cc18b400b3022d002cc139c00b30323002cc18a400b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3670071c074c01c706a90071c1ec401c707550071c1eec01c7054d0071c197c01c7071d0071c0cec01c703410071c0d9401c703230071c18ac01c706290071c1f6c01c7) (ReplayFast.packedGroup 0 0x71c189c01c7062d0071c08b401c704e70071c21a401c705f70071c1d3c01c7))))
def a7 : List (Nat × Nat) := [(6,0x6702bc146090), (19,0xce0518048014004), (39,0x1d04c900cd05f82bc146050027807c02200b), (44,0x19c0b00518244118013), (49,0x5f805e02c015e0a3040017807c03b01c00c003e011007003400c004), (63,0x17e01600a3050824401a00b), (68,0x19c0c8057828c11802c), (76,0x64806682fc15e0a304f017809402000d003801800b), (90,0x7b03781b40d8068033817a0a3050027412c02a00f806801c00b), (100,0x4001a00ce05f02bc14600d), (104,0xc805c82d4112086), (105,0x1b40ce05181840be01f), (107,0xf006703201460700330150090004), (112,0x64807b028c12c036), (113,0x1d0019c0c8051815009e004)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x611003dc184c00f700e1003dc242c00f705f7003dc13ac00f7031f003dc003400f7096b003dc0c4400f701d3003dc0d9400f705bd003dc16ec00f708ad003dc034c00f700e5003dc07dc00f7030f003dc026400f70b15003dc039c00f7005f003dc01ec01d700670075c0b4c01d705290075c1ec401d70ac50075c197c01d701010075c12b401ad00e783d18039e0f3a00e783c88039e0f1a00e782df8039e0b7a00e7832b8039e063600e780268039e008a00e783ae8039e0fe600e7847b809ea00f705bd003dc003400f7096b003dc16ec00f70099003dc2c5400f70355003dc17dc00f700d3003dc22b400f70029003dc1d4c00f7074f003dc0d9c00f70611003dc184c00f700e1003dc242c00f70a51003dc0c7c00f7000f003dc074c00f70365003dc16fc00f7062b003dc18a400f7059d003dc166c00f7005f003dc070c00f70067003dc14a400f707b1003dc2b1400f7065f003dc039c00f70825003dc01ec01d700770075c1f6c01d7075d0075c2a5401d7092b0075c06f401d7035d0075c09e401d7064d0075c23dc0435009982fb8026601a600998456802660052009983a9802660e9e009981b3802660c22009983098026601c2009984858026603a6009980e880266063e009980078026606ca00998313802660c5a009981168026609ce00998315802660c52009984728026611de009983ae80266009a0099803b8026611ae0099804980266013200eb805b803ae038600eb8058803ae015e00eb82c9803ae0ade00eb82c6803ae0fbe00eb83b4803ae0f7600eb8121803ae0eae00eb832c803ae0fba00eb854a803ae0d4a00eb82c48265a01cb05f70072c034c01cb08ad0072c1d3c01cb0a510072c022401cb00290072c1d4c01cb03670072c184401cb06130072c038401cb090b0072c074c01cb01d10072c0cec01cb03650072c07f401cb03410072c13b401cb04eb0072c0c7c01cb000f0072c003401cb096b0072c0cb401cb06270072c18b401cb022d0072c139c01cb05bd0072c16ec01cb033d0072c0a6c01cb00e50075c239401d708ef0075c1d7401d7004d0075c01dc01d708d70075c03ac01e702650079c0c3c01e700990079c024c01e700b70079c053401e700b10079c02bc01e7058d0079c2c1c01e705930079c15bc01e7084f0079c1eec01e705370079c090c01e706a90428403ae0c5600eb8314803ae06aa02da8072c1d3c01cb03670072c074c01cb05f70072c074401cb05e50072c0cf401cb00d30072c22b401cb00290072c1d4c01cb06110072c184c01cb00e10072c242c01cb031f0072c003401cb096b0072c1e8c01cb079d0072c1e4401cb078d0072c0cb401cb05bd0072c195c01cb05bb0072c09a401cb030f0072c019c01cb00930072c017c01cb075d0072c0c6c01cb007f0072c01140fe5007f818e801fe11ee02248033c16f400cf000d0033c25ac00cf05bb0033c2c5400cf03550033c0cb400cf02690033c0c3c00cf074f0033c0d9c00cf01d30033c17dc00cf01d10033c0cec00cf0a510033c0d9400cf06270033c18b400cf022d0033c139c00cf00f50033c053400cf0067003fc1aa400ff00f1003fc03ac0f61006781a58019e0e9e006781b38019e03a6006781b28019e158a006781148019e0e960067829580512001f000d0007c25ac001f00290007c1d4c001f07a30007c1e74001f07910007c1d3c001f03670007c074c001f03230007c189c001f04f50007c0c34001f00590007c009c001f007f0007c019c001f05cd0007c21a4001f071d0007c17dc001f02990007c08e4001f00c90007c2204001f08ad0007c034c001d00c9849d8032603ce004a8007c00a4001f07530007c1e8c001f079d0007c1e44001f078d0007c195c001f04f50007c0034001f096b0007c0c34001f00590007c009c001f074f0007c0d9c001f00670007c1734001f00890007c003c019307f30064c074c019306270064c1c74019302990064c08e4019308690064c1844019306130064c0384019305e50064c0cec019305f70064c0cf40193007f0064c13fc019305030064c13f4019303650064c16f4019305bb0064c0c7c0193090b0064c017c019300f50064c0534019300b50064c2c54019303550064c03c401930ac50064c08a40193074b0064c14ac028900b582ce802d60b3600b5849a802d611de00b585538089200cf00290033c1d4c00cf07a30033c1e7400cf000d0033c25ac00cf04f50033c0c3400cf00590033c009c00cf007f0033c140400cf04ff0033c13f400cf03110033c1e4400cf078d0033c1d3c00cf03670033c0c8c00cf059d0033c166c00cf06570033c2c3c00cf01f70033c0c2c00cf05d30033c079c00cf08690033c220400cf05f70033c183c00cf06110033c182400cf06130033c022400cf000f0033c1fcc00cf00b50033c038400cf090b0033c032400cf09230033c23bc00cf06810033c2a9c00cf075d0033c08e400cf02270033c235c00cf08ad0033c034c00cf03150033c017c00cf00670072c02dc01cb00b10072c025401cb075b0072c07ec01cb07ed0072c00bc01cb090f002040326005200c983a9803260f4600c983ce803260f2200c9819180326001a00c981868032612d600c981888032609ea00c9802c80326004e00c9803f8032603ee00c980f380326110200c983a78032606ce00c98587803260ba600c98434803260c2200c983098032601c200c984858032603a600c98313803260e3a00c9819d803260bee00c9827f803260a0600c9827e8032606ca00c982de803260b7600c9858a80326019200e581b180396035a00e5811c80396115a00e580698039600be00e5807a80396029a00e580e180396163a00e58072803ce158a00f383a5803ce0a5200f382958051201cb08690072c17dc01cb01ad0072c08e401cb00d30072c0d5401cb00290072c1d4c01cb074f0072c0d9c01cb06110072c184c01cb00e10072c1aa401cb065f0072c03c401cb01010072c035c01cb02dd0072c247c01cb00e30072c2a5c01cb0a950072c065c132d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x96b0007c16ec001f0b150007c0d54001f00290007c1d4c001f00e70007c22b4001f04ed0007c13ac001f031f0007c003c005b07a30016c1e74005b07910016c1e34005b032d0016c195c005b00770016c1d64005b01c50016c2a6c005b075d0016c1fcc005b09630016c024c005b0a210016c264c005b00690016c063c005b05550016c049c005b08d10016c2334005b00570016c1ad4005b08430016c0c5400590077849f801de06c200778073801de115a007781a2801de09d6007782cd801de065600778391801de01ca007783ae801de12c600778049801de00ee008f8047802be016e00af80a6802be016200af8057803ae010e00eb837e803ae163a00eb82c9803ae06ba00eb80b7803ae02da00eb8425821c201cb05bf0072c16f401cb059b0072c0be401cb00ef0072c084c04f900c58014803160ea600c583d1803160f3a00c582df803160b7a00c5819a80316018a00e583ac8039611ae00e583ae8039605f202788062c0034018b00290062c1d4c018b07a30062c1e74018b07910062c1e34018b032d0062c195c018b01c50062c2a6c018b075d0062c26240fe5007b8456801ee061e007b83a7801ee06ce007b82e9801ee001a007b84b5801ee0052007b83a9801ee0f46007b83ce801ee0ba2007b805d801ee0b9a007b83c8801ee0f1a007b832b801ee1246007b819b801ee11ca007b84b4801ee11de007b812e801ee0f4e007b83ae801ee143e007b8467801ee009a007b8033801ee00f600c5804980316018a00e5804c80396118e00e584c980396147600e5846b803960fe600e5854d81d620133074f004cc189c013304a1004cc2a34013304c3004cc197410f1007b809c801ee026e04a68033c18ac00cf06290033c1b8400cf062d0033c24fc00cf092b05494014e001e005380068014e0052005383a98014e0f46005383ce8014e0f22005383c68014e0e9e005381b38014e03a6005383138014e0c5a005381168014e09ce0053832b8014e0bee005380e88014e0112005384568014e01a60053803d8014e03c2005380f18014e0fe6005383ac8014e1316005380228014e11ca005384778014e0132005383ae8014e003e005382848014e0936005383b28014e094e005383dd8014e023e0a448022c00a4008b07530022c1e8c008b079d0022c1e44008b078d0022c195c008b07f30022c011400a705f70029c034c00a708ad0029c1d3c00a703670029c184400a706130029c038400a7090b0029c294400a7031f0029c003c00a7000d0029c25ac00a701d30029c0d9400a7032d0029c189c00a7062d0029c08b400a704e70029c16f400a705bb0029c09a400a7030f0029c017c00a700690029c019c00a700530072c14a401cb05550072c047c01cb07b10072c1eec0ea9008983a78022606ce008980e9802260bee008980e8802260c120089830780226001a008981968022604720089814c802260582008980d6828a200f7074f003dc294400f70089003dc00a400f70753003dc0d9c00f7) (ReplayFast.packedGroup 1 0x2d83a7800b606ce002d80e9800b60c4e002d8316800b6045a002d8273800b616a6002d809b800b60f8a002d824d81d92001f00c50007c24fc001f05bd0007c0034001f))))
def a8 : List (Nat × Nat) := [(7,0xff06d83381980be057828c11a0710308178090030014807c01c00b), (22,0x1ac0ce05181840be01f), (34,0x1ae0ce05f02bc14609c03080f003e00b), (41,0x35c19c0af051828003e00b), (51,0xfe078028c102061), (61,0xce06482fc15e0a3047818403e00b), (63,0x1b80bb050027413408c), (68,0x1ae0ce057828c140060), (76,0xf00670324146070), (90,0x1b80da05f82bc1460a004f027411801c), (100,0x1ae0c7057828013e091), (115,0xc900be051807c03600b)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79d0007c138c001f07a30007c1ed4001f07530007c1384001f07ad0007c2da4001f07a90007c1e84001f07990007c1f44001f000f0017c17dc005f0add0017c2964005f07bb0017c087c005f01350017c2a24005f01c10017c0734005f002d0017c1fcc005f0b5b0017c2a6c005f07af0017c2a0c086d002d84b8800b6023e089e8007c0034001f032d0007c27d4001f03230007c2204001f07910007c1e74001f07a30007c1d4c001f0b690007c189c001f062d0007c08b4001f04e70007c10f4001f07c10007c138c001f04490007c0b54001f04450007c0d54001f07350007c28c4001f09fd0007c1f14001f019d0007c003c005b03670016c1d34005b028b0016c00b4005f04410017c19f41465002d8191800b61102002d83c8800b60f3a002d83d1800b60ea6002d8224800b61282002d8185800b60266002d80dd800b60396002d8080800b60226002d8210800b603b2002d80eb800b60f6e002d821a800b60196002d80af800b6021e082a8007c0a1c001f05d30007c1d34001f0adb03db40036065a000d832b800360f12000d82de800360b76000d8014800360ea6000d83d1800360f3a000d83c880036001a000f84b58003e001e002d83e7800b61276002d80f3809a2001f000d0007c25ac001f00290007c1d4c001f07a30007c1e74001f07910007c1e34001f074f0007c0d9c001f01d30007c0cb4001f05bf0007c16e4001f05bd0007c18a4001f06570007c16ec001f05970007c003c005b09390016c0c84005b09430016c2524005b08e70016c28bc005b08f50016c09a4005b07ed0016c08e4005b07f30016c0c3c005b01f10016c07cc005b00590016c286c005b07590016c262c005b002f0016c27f4005b05cb0016c00b4009305d10024c02ec009308c90024c2344009300450024c039c009300570024c0b4c009300990024c24fc009309930024c258c0093075d0024c0be404f1004583a78011606ce004580e98011613fa004581a2801160c4e0045831680116045a0045827380116004e00458056801160d5a0045832e81b72005f00290017c1d4c005f07a30017c1e74005f07910017c1e34005f06570017c0034005f000f0017c23d4005f07f30017c25ac005f09430017c16e4005f05bd0017c0cb4005f05bb0017c24e4005f02690017c07c4005f0a1b0017c1d64005f098b0017c0164005f08e70017c08e4005f09490017c1fb4005f03210017c22d4005f031f0017c1d3c005f03670017c1674005f059b0017c17dc005f06110017c184c005f00450017c02f4005f07070017c0384005f00270017c19fc005f002f0024c011c009309910024c016c1345000f818f8003e001a000f84b58003e0052000f83a98003e0f46000f83ce8003e0f22000f83c68003e0e9e000f81b38003e03a6000f83138003e0c5a000f81168003e09ce000f82de8003e0c56000f83148003e0cae000f82dd8003e001e00498029801260bee00498308801260c26004980448012601720049807080126115a0049806980126004e00498485801260a4a0049834b801260d5a004981bb8012606f6004983dc801260f760049832f801260fbe004983ab801260fba0049803d80126162a004980478012615560049802f801260eba0049818d80126009200af833f802be11ee07f28047c0d54011f03770047c189c011f05250047c1d3c011f03670047c074c011f06ad0047c1ee4011f07570047c197c011f06290047c18ac011f062d0047c0dec011f07df0047c1f74011f00df0047c1964011f06970047c03d4011f01c30047c03c4011f01010047c1a2c011f02d30047c0df4011f092b0047c06bc0379007b834b801ee115a007b8196801ee11ca007b84d0801ee06fa007b8555801ee1256007b80bd801ee03860a888029c003c00a7031f0029c003400a7096b0029c0c4400a700290029c1d4c00a707a30029c1e7400a707910029c1d3c00a703670029c074c00a7032d0029c189c00a7062d0029c08b400a704e70029c0c8c00a7062b0029c18a400a705970029c27f400a705cb0029c02b400a703390029c174c00a705d10029c173c00a705cd0029c197400a7065f0029c07d400a707c50029c1ef400a7030f0029c1ab400a702430029c1d5c00a700270029c143c00a705510029c143400a705450029c1f7c00a707550029c1f7400a7074b0029c036c00a70053003dc22b400f7002d003dc2b5c00f70897003dc03d400f700f1003dc0d5400f70173003dc28a400f70a1f01e34014e065a005381e28014e00ee005380d6828a2001f000d0007c25ac001f03110007c1d3c001f03670007c074c001f032d0007c18a4001f05970007c014c001f09fd0007c172c001f05d30007c173c001f05cd0007c07d4001f0b0f0007c003c00f70239003dc01dc00f701ad0514401de0d020077830a80afa001f030f0007c1d3c001f03670007c18a4001f05970007c172c001f05d30007c0034001f096b0007c00a4001f07530007c1e8c001f079d0007c1744001f00bb0007c074c001f09fd0007c16f4001f05bb0007c01ec001f0b150007c039c001f002d0007c015c001f02d30007c003c00ef08c7004c4015e005a005784568015e063e0057802b801de096a00778496801de12560077802f801de029a0b1c802bc00b400af0355002bc22b400af074f002bc0d9c00af0629002bc165c00af05cb002bc0ce400af01d3002bc27f400af0345002bc0c7c00af0627002bc18b400af022d002bc139c00af0057003bc197400ef07c5003bc090c00ef0755003bc21e400ef074b003bc2b5c00ef0a95003bc037400ef092d003bc03c400ef00f5002f4015e06aa005784568015e0e9e005781b38015e03a6005781b28015e0c4e005783168015e045a005782738015e0452005783b28015e094e0057836e8015e0ac2005782b180282001f05bd0007c0034001f096b0007c16ec001f0b150007c1d3c001f03670007c174c001f00290007c1d4c001f07a30007c1e74001f05d10007c02ec001f03390007c1704001f02d30007c003c0131) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x7370029c014c00af069b002bc06a400af0923002bc239400af072d002bc219c00af0a39002bc1cfc00af071d002bc1a1c00af05eb002bc0d5c1485005383138014e001a0053839b8014e0c5a005382ce8014e0db2005381968014e1462005381168014e09ce005382de8014e13fa005383e28014e005e005380d48014e1246005384728014e05820053833e8014e0e3a005385198014e0baa0053816a8287a005f0a150017c2b6c0f6d000f81918003e1102000f83c88003e0f3a000f83d18003e0ea6000f821f8003e0c4e000f83168003e045a000f82738003e087a000f83e08003e09c6000f83dc8003e0886000f83ab8003e001a000f80178003e0bee000f83e28003e001e005383a68014e142a0053856d81eda001f000f0029c0e2c00a708bf0029c0d2c00a7043f0029c189c00a7062d0029c08b400a704e70029c10f400a707c10029c138c00a707b50029c138400a707a90029c1e8400a707990029c1f4400a7078b0029c0c8c00a708810029c1e4400a7079d0029c1e8c00a707530029c111c00a7062b0029c18a400a706590029c1f8c00a707df0029c0dcc00a703b90029c003400a7032d0029c16f400a7059d0029c166c00a705970029c227400a701310029c040c00a709f30029c06a400a703370029c239400a709690029c112400a704390029c24ac00a700490029c072c00a701450029c043c00a705590029c218400a70b290029c05ec00a706a503ee40126125600498315801260c520049835b80126159a0049835281f72005f000f0017c0e2c005f08bf0017c0c8c005f08810017c1e44005f079d0017c1e8c005f07530017c1eb4005f062b0017c18a4005f06270017c1ee4005f04430017c1d5c005f06590017c18b4005f04470017c1f7c005f043f0017c08b4005f04e70017c10f4005f07c10017c0cb4005f000d0017c28c4005f05bd0017c1674005f059b0017c27f4005f07bb0017c1a6c005f0a590017c04ac005f01a90017c040c005f09230017c0cdc005f09350017c2394005f08ef0017c1124005f06930017c10ec005f0aa70017c24ac005f01b30017c00bc009306690024c072c009301bd0024c05ec009306a503ee400be087e002f8313800be0c5a002f8116800be09ce002f821e800be0f82002f8271800be0f6a002f8270800be0f52002f83d0800be0f32002f83e8800be0646002f8440800be0f22002f83ce800be0f46002f83a9800be0cae002f81a3800be0236002f808e800be023e002f83d7800be1546002f83f9800be0602002f82f780892001f032d0007c0034001f0a310007c189c001f062d0007c08b4001f04e70007c0c8c001f05bd0007c1674001f06570007c16ec001f03110007c2bbc001f01e90007c27d4001f030d0007c19bc001f02650007c1cd4001f09230007c0cdc001f093b0007c2394001f09690007c23bc001f03550007c0b54001f01f50007c2204001f043d0007c1114001f04490007c10e4001f043b0007c1e44001f07c10007c2504001f) (ReplayFast.packedGroup 2 0x1f07b90007c0cb4001f000d0007c28c4001f06270007c18b4001f022d0007c139c001f03230007c16f4001f059d0007c2204001f04430007c10f4001f043f0007c1e44001f07c10007c1e74001f04e30007c1e8c001f07530007c003c00a704410029c1b6400a7))))
def a9 : List (Nat × Nat) := [(6,0x33815e0a3), (7,0xd8a0b0057828c13c01e), (22,0x23806102d80ec03a00c), (23,0x69c339871c19e057), (34,0xd6067028c02400a), (36,0x3b59d08e2e17e07f028c0fe06102b813c07c037), (59,0x4001c20db06c0340140060)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa850003c04ac000f034b0003c25b4000f032f0003c24dc000f032d0003c28c4000f05bd0003c1674000f05bb0003c07ac000f0a130003c097c000f031b0003c0d54000f02d90003c019c000f020f0003c1c3c000f01950003c20e4000f0a950003c275c000f01b302394000e0c4e000383168000e045a000382738000e0022000380208000e13fa000380018001e0ea60007801f8001e06820007801b8001e09c6000783d78001e10c2000782e08001a0007003f0001c189c0007062d0001c08b4000704e70001c0044000700410001c003c000709670001c25bc0007096b0001c24dc0007032d0001c003400070a310001c195c000707890001c1674000707a30001c1e74000707910001c1e34000707cf0001c1e2c000701eb0001c1b4c00070a130001c0724000702310001c22fc000703170001c000c008702050021c07fc008709a30021c010c133d003f8313800fe0c5a003f8116800fe09ce003f8008800fe0082003f83dc800fe001e003f84b3800fe126e003f8493800fe065a003f8006800fe1462003f82ce800fe0eda003f836c800fe0e6e003f8396800fe0582003f8433800fe0e7e003f8305800fe0d0e003f81b0800fe05b203028003c18a4000f062d0003c189c000f022d0003c139c000f00110003c1eec000f054d0003c1f7c000f062b0003c0034000f00410003c27f4000f069b0003c1d34000f07b90003c1464000f07570003c003c000f09670003c1964000f0a8d0003c2a1c000f06b90003c25bc000f096b0003c0cbc000f09370003c0cb4000f0a310003c1674000f093f0003c01ec000f038b0003c0e3c000f01eb0003c1b4c000f015f0003c08c4000f01810003c0c5c000f02050003c07fc000f018b0003c0e4c000f03870003c233c000f09050003c001c007f0117001f401ee0c4e007b8316801ee045a007b8273801ee0022007b83dd801ee001a007b8020801ee13fa007b834d801ee0e9a007b8095801ee001e007b84b3801ee0c56007b8314801ee0f72007b828c801ee0eae007b832c801ee151a007b849f801ee0696007b82a6801ee0fbe007b8543801ee0d72007b828d801ee0682007b801b801ee09c6007b83da801ee09c2007b83d4801ee0f42007b82a7801ee12de007b84b6801ee12d6007b8197801ee126e007b8493801ee115e007b8196801ee1462007b82de801ee0b3a007b82cd801ee0cae007b82dd801ee0b2e007b845f801ee00f60089821a802260f36008980f5802260da600898509802260f1a0089812f802260462008983c58022605b2008981028022603fe008984f980226152a0089822f802260fda0089838080226126200898487802261646008984e38022608ba008983ca802260f3a008983168022613be0089821480226041e0089846b81e9200f708bf003dc24fc00f7034b003dc1ae400f7051b003dc189c00f7062d003dc08b400f704e7003dc0d0400f70037003dc138c00f707b5003dc138400f707a9003dc1e8400f70799003dc1e3c00f7059d003dc166c00f70597003dc001400f7015f003dc1ca400f70181003dc062400f70195003dc008c00f70145003dc27cc00f70343003dc045c00f7078b003dc1fbc00f707d1003dc07fc0415004182f8801060be608728008c1394002304e30008c0044008307530020c2da4008305c50020c170c008307af0020c145c0f6d0011800680046001e0011849b800460b76001182de80046065a001180298004603d60011812f8004605b2001185338004606aa001182728004609c6001184b38004612de001184b68004612d6001181978004612aa0011849380046146200118316800460b3a001182cd800460cae001183d1800460f3a001183c8800460eb2001183ca800460f1a001183c580046039200118020800460b8a001182e180046095e001183428004604020011825b800460956001183f9800461256001184ed80046117e00118086800460022007b842f801ee0f66007b844c801ee024e007b84eb801ee02de082e8020c16740083000f0020c25ac008307a30020c1e74008307910020c1e340083078b0020c07240083096f0020c1e540083096d0020c1d640083000d0020c24dc008305bb0020c16f40083032d0020c014c008301eb0020c097c008302d90020c299c008303550020c259c0083032f0020c249c00830a310020c189c0083062d0020c08b40083059b0020c195c008306d30020c284c008306ad0020c08c4008300030020c27f4008303450020c08440083061f0020c1864008307f30020c073c008307330020c277c0083074d0020c27ec00830a150020c1c74008302810020c0d4c0083005b0020c010400f7076d003dc087c00f70889003dc2b6c0f61004180338010200b70243002dc189c00b704ad002dc2a3400b70755002dc21d400b707b1002dc1d5c00b70adb04444010600220041846080106021a0041842f801060306004183d880106031a004184e781d52000703170001c16740007096b0001c1e8c0007079d0001c1e440007078d0001c1e2c000701c90001c25bc000707950001c25b4000707590001c0034000709370001c16ec000705bd0001c0cb4000701eb0001c097c000702d90001c299c000703550001c259c0007032f0001c249c00070a310001c18b40007059b0001c195c000705970001c0d040007069b0001c1834000702050001c07fc0007074d0001c1a04000707a70001c1fb40007022b0001c277c000708cf0001c22f4000700030020c1fcc0083020f0020c1d74008309c30020c235c008300570020c019c008308dd0020c02fc008300c10020c008c00830041002dc142c13e5005783138015e0c5a005781168015e0eda005782608015e0976005784448015e0276005784a08015e036609c68029c0c8c00a708810029c10fc00a707910029c2da400a7079d0029c1d4c0f45000f81918003e00a6000f84408003e087e000f80078015e0f22005785b48015e0f3a005783a981e8a00a7000d0029c0cb400a705bd0029c16ec00a7093b0029c07ac04d1) (ReplayFast.packedGroup 5 0x784938001e065a000780068001e1462000783158001e0c520007819d8001e0a3e0007838e8001e0d22000783ab8001e142a0007832c8001e0e9a000785468001e0fc6000780988001e01ee000785438001e127e00078003800fe068e003f8092800fe0a76003f83e4800fe0306003f8180800fe039a003f81ae800fe0c36003f8310800fe05e2003f817a800fe13a2003f84e0800fe0876003f8499806f2000f000f0003c259c000f062b0003c18a4000f06270003c0044000f07b90003c147c000f07570003c1964000f0a8d0003c24fc000f062d0003c08b4000f04e70003c000c000f05f70003c1f14000f05490003c1f7c000f000d0003c0104000f033b0003c1c74000f0a150003c1d34000f0a870003c03dc000f01310003c0d2c000f053f0003c1f04000f04e30003c1ed4000f04e10003c1ea4000f07a10003c25bc000f096d0003c0cbc000f0007001fc22fc007f070f001fc2a64007f0195001fc1e5c007f0a01001fc060c007f0159001fc05940fb9000780078001e12ce000783158001e0c52000783138001e0022000783dc8001e0a3e000783ab8001e0cb2000785468001e127e000783168001e045a000782738001e0006000782fb8001e0f8a000782a48001e0fbe000780068001e00820007819d8001e0e3a0007850a8001e0e9a000785438001e01ee000780988001e0a7e000783e08001e09c6000783da8001e09c2000783d48001e0f42000783cc8001e0f1e000784b68001e12d6000781978001e126e000781968001e1462000782ce8001e0392000781c58001e0722000780f58001e1426000780b78001e0422000780c18001e0fea000780ca829a2000706270001c18b40007022d0001c139c000700110001c0104000707b90001c003c000709670001c25b40007096b0001c0cbc000709370001c0cb40007000d0001c28c4000703230001c16f40007062b0001c18a40007059d0001c16ec000709fd0001c1eec000703410001c1a6c0007054d0001c1d34000707df0001c00fc0007012b0001c000c000f051f0003c2a14000f00d90003c046c000f07570003c1964000f0a8d0003c2a1c000f093f0003c001c008700f70021c0e2c008703910021c07ac00870a130021c05bc0087025f0021c0c6c0087020f0021c060c008702d90021c0e540087083b0021c06cc074d000780078001e12ce000783158001e0c52000783138001e0022000783dc8001e00060007828f8001e0eae0007832c8001e151a000783168001e045a000782738001e0082000784fe8001e007e000783dd8001e0236000780068001e0d36000783a68001e12da0007845f8001e000e0043854c810da000f06270003c18b4000f022d0003c139c000f00110003c0104000f09fd0003c00fc000f000d0003c1a6c000f074d0003c040c000f08bf0003c003c000f09670003c18ac000f06290003c1ee4000f00030003c147c000f07570003c1964000f0a8d0003c1eec000f011b0003c0364000f03230003c0d04000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x780088001e0c4e000781168001e09ce000780018001e0bee000783e28001e0a92000783ef8001e0082000783dc8001e001e000784b38001e12da000781978001e12aa) (ReplayFast.packedGroup 0 0x1e0c5a))))
def a10 : List (Nat × Nat) := [(1,0x6d02bc14601e), (3,0xaf051818409a01e), (7,0x5802bc14601e), (8,0x36202bc14601e), (32,0x1bb8d8a0d5), (41,0x362028c13c01e), (43,0x1fc0f0070028c0dc06002b013c07c03c01d80e0060020), (45,0x362071c1e00d4064028c0e005a)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad904fe402de001a00b78196802de0b7a00b782dd802de124600b78514802de03de02688034c01e400d303570034c0cb400d3000d0034c28c400d305bd0034c18b400d3059d0034c189c00d3089d0034c06a400d309230034c239400d30069005bc1c54016f09f1005bc1cb4016f0737005bc1cfc016f08670343401a6065a0069803c801a60b7a00698006801a6113a006980d4801a611de006984b4801a611ca0069849a801a6066e00698001801a60c4e00698316801a6045a006982dc801a60c5600698314801a60b3a00698255801a606f20069825c801a60eda0069810f801a6078a0069825e801a60ede00698260801a609120069824a801a610ca006983d6801a60fbe00698543801a61282006983a9801a60f46006983ce801a60f22006983c6801a60f1600698034802de010e00b780e1802de039a00b78541802de011600b783ac802de117600b784b9802de143600b780e4802de03be042c8045c16740117059b0045c165c01170b350045c013c0117004d03f44021e0d6e008785448222200d304ab0034c087c00d307ad0034c1d4c00d307a30034c1e7400d307910034c1e3400d3078b0034c0cb400d300790034c16f400d3000d0034c227400d301a90034c239400d304c10034c250400d306290034c18b400d304bd0034c1f7c00d3062b0034c189c00d304b90034c1dbc00d30a870034c196400d300030034c08b400d3076d0034c219400d308ef0034c125400d309690034c122400d303c50034c0de400d309350034c0cdc00d303570034c167400d3075f0034c1d2c00d301d50034c1ae400d308d30034c000400d301c90034c2bbc00d3030d0034c078400d3042d0034c25cc00d300470034c013c00d300690043c063c010f01c30043c269c010f08d50043c1adc010f0a89038b4013e063e004f82ce8013e0b36004f82cb8013e00be004f859a8013e003e07e88000c1e8c0003079d0000c1e440003078d0000c1e2c000300030000c16740003059b0000c165c000303110000c22ec000300190000c013c000307e90000c0004010f0b350043c01940045007981ab801e600060079818f801e6001a00798313801e60c5a00798116801e60c5600798314801e60b3a007982cd801e60b2e0079849b801e6065e007984b5801e612da007984b7801e6000e00798255801e60736007981bc801e60972007983b6801e6043e0079810a801e6078a00798233801e608f20079825e801e60ede007983d6801e60fbe007983a9801e60f46007983ce801e60f22007983c6801e60f160079801f801e60032007983a1801e6150e00798432801e600f2008783a58021e16ae008780af8021e0112008780328021e12c2008784c18021e00be008785888021e01ce07e8803cc18a400f3062b003cc2a1c00f30003003cc006400f307a3003cc1e7400f3096d003cc0cbc00f30955003cc0d5c00f3031f003cc003400f3032d003cc189c00f3033b003cc1b3c00f30013003cc05bc00f3071d003cc022c00f30189003cc08f400f30185003cc060c00f3075d003cc056400f30985003cc1f7400f3007900434022606ae008985ab8022602be008980c480602007f07b9001fc1d34007f09fb001fc1a6c007f074b001fc2b6c0f790011800680046065a001182de800460b760011834c8004604be000f81458003e050a000f81b381d32000f09270003c0cb4000f000d0003c28c4000f00070007c1a0c001f029303424001e126e000784938001e065a000780068001e1462000783168001e0b3a000783138001e0db20007839b8001e0e5a000781608001e10ce0007839f8001e0d0e000781b08001e05b2000781818001e060a000783058001e0c2e09fc8001c0cb40007000d0001c28c4000706270001c18b40007022d0001c139c0007059d0001c003c000709270001c24dc000709670001c0044000707b90001c0104000700030003c002c000f0007001fc1db4007f06d9001fc1cdc007f072d001fc19f4007f0617001fc28cc007f02d9036d4002e0c4e000b85468002e0986000b843a81d5a000f00110003c189c000f062d0003c08b4000f04e70003c000c000f05f70003c1f14000f008f0003c001c0017034b0005c01040017053f0005c1f04001704e30005c152c0017000f0005c25bc0017096d0005c25ac0017032f0005c24dc0017000d0005c0cb4001703230005c16f4001705bb0005c24fc001700b10005c0224001703550005c097c0017030f0005c07ac0017038b0005c110c001703730005c10dc001704350005c08540017003f0005c0524001700230005c0094001706cd0005c00140017000b03a2402c60b3a00b18086802c60d7200b180e4802c610c200b183c5802c60ea600b183c6802c60f4600b183ce81e420113093f0044c0044011306270044c18b40113022d0044c139c011300030044c17dc011307c50044c023c011300070044c01040113053f0044c1f04011304e30044c1524011307df0044c1ee40113000f0044c259c0113096f0044c25b40113032f0044c18ac011306290044c0224016301830058c0604016306b50058c1d5c016300af0058c1e74016307a30058c1d4c016308610058c057c016301570058c11740163016703ee402be0c5600af8314802be0eb200af83ca802be02ce00af80ac81f72011f01310047c157c011f036503a640226032a00898003802260c4e0089831680226045a0089827380226002200898020802260006008982fb802260f8a0089829f802260f8200898271802260f72008980078022612d60089849b80226065a00898006802261462008982de802260b3a008982dd80226007e008980f58022614260089839d8022604be008981088022605b20089803d8022600860089826280226152a0089843a81d5a00f70971003dc22fc0711004380ca8010e0696004380a28010e164a004380878010e1266004384308010e0ea6075c801fc0d2c007f0323001fc2204007f038b001fc0854007f0791001fc0514007f079d001fc043c007f07a3001fc21840ea5) (ReplayFast.packedGroup 5 0xc5800680316065a00c58313803160c5a00c581168031609ce00c581b2803160d3600c5844e80316142a00c5838e80316007e00c5806d803160f8a00c585b480316018a00dd83a9803760f6200dd83d1803760d7200dd8295803760a5a00dd83ce8037601ba00df81aa8037e03de00df816c8037e0cde00df80658037e126a00df809c8037e03aa00df80a28037e11a600df80ca8060201bb0791006ec1e3401bb078b006ec1ae401bb0069006ec24fc01bb0003006ec22b401bb034b006ec003401bb032d006ec16f401bb059d006ec16ec01bb0267006ec099401bb0935006ec239401bb030f006ec07a401bb01d5006ec032c01bb01c9006ec234c01bb013903804036e001a00db844e8036e007e00db83138036e142a00db838e8036e067600db81b28036e00d200db849f8036e000600db84568036e069600db81968036e0c5a00db81168036e09ce00db82de8036e0b7600db82a58036e0a7e00db85a98036e15a600db82b18036e0ab200db82b08036e0f8200db82718036e005e00db83a98036e009a00db81338036e04ca00db819b8036e061e00db80f48036e10ee00db80588036e029a01448026c1e8c009b079d0026c1e44009b078d0026c1e2c009b00690026c24fc009b00030026c22b4009b031f0026c0034009b032d0026c1674009b059b0026c165c009b03550026c07bc009b02d90026c19bc009b03370026c23bc009b075d0026c032c009b09970026c0284009b01c30026c013401b7005d006dc1a5c0fd100cb83138032e098a00cb854a8032e10ea07568062c0034018b089d0062c00fc018b06270062c2854018b071d0062c0cec018b03650062c01a4018b093f0062c000c018b08ad0062c0d2c018b032d0062c18b4018b062b0062c18a4018b04e50062c2da4018b06ad0062c090c018b07550062c138c018b07530062c1d5c018b05550062c150c018b05530062c1e8c018b07df0062c1e74018b07910062c1e34018b078b0062c0304018b03550062c07bc018b02d90062c19bc018b04b50062c0cdc018b08ef0062c04e4018b06ed0062c1244018b0b1d0062c06c4018b01cb0062c1f74018b058904cb403060aa600c182a28030600d200c1849f80306000600c1845680306069600c1800680306065a00c182de803060b3a00c182cd803060b7600c182cb8030604ce00c1813280306066e00c184728030612d200c1847780306061e00c180f480306096a00c1824280306092200c1805880306027200c180a280306029a00c1804980306166a07e8803cc003400f3032d003cc16f400f305bb003cc1a6400f3000f0132400fe0f72003f843e800fe0eaa003e8034c003400d306270034c18b400d3022d0034c01e400d300690060c1d34018303670060c1a6c018300b70060c0304018b04ab0062c1db4018b021f001f40306065a00c1800680306146200c18060803160d0600c5814981a120183032d0060c003401830a310060c18b40183059d0060c189c018306d90060c1cdc0183))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdd84568037606ae00dd818f803760b7200dd8316803760b7600dd82e0803760f6200dd828d80376011200dd8000803760f2a00dd8123803760a1e00dd82a8803760a1a00dd81a78037600c200dd80c78280201b7000d006dc0cb401b705bd006dc16ec01b70287006dc0a2404c900c5803480316127e00c5800180316115a00c581a58031606ae) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xdd83a9803760f4600dd83ce80376065a00dd82de80376035200dd84b4803760f4e00dd819b80376116200dd8034803760e9a00dd808080376000600dd809b80376127e) (ReplayFast.packedGroup 0 0xdd845c803760f5a))))))
def a11 : List (Nat × Nat) := [(0,0x1d04c900cd05f82bc14605e028013c0920370180048022004), (1,0x2bc14601e), (3,0x1e00e105882bc146060), (5,0x37683c0146070), (7,0x3bc1be0cf), (8,0x6f82f815e0a3), (31,0x376035019e04e), (33,0x34e05c417408003f81b80c205e02b8140098020), (38,0x37699201de0b0057828c0ec07102f0058024006), (39,0x2c0047814605e02780f806e02000f8068024004), (52,0x57828c0e2060), (60,0x6f82c015e0a3), (61,0xa304e02400c2021), (67,0x1bb02fc0fe04001fc0dc05e02780f8076037), (68,0x100071037014009e04901800a403e011), (69,0x2c0047814605e02780f8076037010007c024004), (71,0x1840be057), (87,0x74238b97e01580a805181c40da069), (88,0x1a7014609003881840a204c), (91,0x8082c015e0a3), (96,0xd3858007702c015e0a30388154098004), (98,0x38e0d405802bc146071), (101,0x37683f814607e), (109,0xc705802bc14604f), (110,0xe8269a0e303341600af05181c40dc011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x145007ac0d5c01eb031f007ac189c01eb062d007ac08b401eb04e7007ac0c8c01eb062b007ac1f1401eb06dd007ac1a4c01eb054d007ac153c01eb056b007ac047401eb0a7d007ac1f8c01eb005f007ac1f2401eb0697007ac007c01eb0b31007ac0c0401eb0745007ac0d4c01eb053100c3403ce037a00f384cb803ce0ad200f382ad81b7201db00030076c01a401db01010076c22b401db0a6d0076c24fc01db01370076c2c7401db034b0076c051401db000d0076c0c8c01db06270076c2da401db06ad0076c1d5401db07530076c1e8c01db07a70076c1d7401db079d0076c1e4401db078d0076c1e2c01db00f10076c063c01db01c30076c037401db06b70076c14ec01db00ed0542403c6063e00f18045803c60a1e00f182868018201db07910076c1e3401db078b0076c0d5c01db059d0076c26cc01db0a830076c072401db0a9b03ac403ae00d200eb8080803ae000600eb809b803ae127e00eb8456803ae069600eb81ab803ae0c5600eb8314803ae0dc200eb8316803ae0f7200eb843e803ae158200eb85b4803ae0d5a00eb83aa803ae0ea600eb83d1803ae0f4e00eb83ae803ae0f3a00eb83c8803ae0f1a00eb83c5803ae011600eb80a6803ae031e00eb80e1803ae028a00eb8536803ae010e00eb81a1803ae099200eb83f0803ae01ba00eb853e803ae0a7600eb83b4803ae111200eb80c3803ae0bee00eb8088803ae0ab600eb81a7803ae0f9a00eb817480bb201bb0069006ec24fc01bb0357006ec1d7c01bb074b006ec075401bb0531006ec234c030100c18196803060b7a00c1806280306035200c184778030612d200c1819b8030600d200c183a680306020200c1800180306026e00c1849f80306115a00c181a580306001a00c182ce803060b7600c1813280306061e00c180f480306018200dd83dc8037610fa00dd85608037616d200dd8356803760eaa00dd83a9803760f4600dd83d3803760eba00dd83ce803760f2200dd83c6803760f1600dd80e480376011600dd845c8037600ca00dd80a680376165a00dd801280376028a00dd8536803760a6600dd829e81d2a0183032d0060c16f4018305bb0060c09940183030f0060c0314018301a90060c2394018303370060c01a40183074d0060c0404018300030060c04dc0183093f0060c22b40183034b0060c0034018300cb0060c05dc018300c1006ec03b401bb00dd0075c156401d70b4300a240376018200dd8062803760e9a00dd8196803760b7a00dd80d48037611ca00dd80658037602ee00dd8006803760b7600dd81328037603d200dd81878037611de00dd803480376020200dd800180376026e00dd849f80376115a00dd8313803760c5a00dd81168037609ce00dd8191803760c5600dd8314803760b3a00dd8078803760ea600dd83d1803760eba00dd83ce8037601ca00dd83c8803760dba00dd83c680376048600dd83c5803760eae00dd80e48037601d600dd832c8037601ba00f383af803ce14ea00f38550803ce0a760a6c8078c00dc01e304e30078c05dc01e301010078c04dc01e3093f0078c22b401e3034b0078c2da401e306dd0078c29e401e301450078c29f401e3052b043040306018a00c183a680306065a00c182de80306035200c1847280306019600c180bb803060b7600c1813280306061e00c1847780306066e00c1803480306020200c1800180306026e00c1849f80306115a00c18313803060c5a00c181168030609ce00c18060803c60f3a00f183d1803c60ea600f185b4803c601be00f1801b803c60dba00f18271803c601ca00f183da803c609c207a4806fc22b401bf034b006fc19e401bf00f1006fc21dc01bf010f006fc0534028900c1806280306065a00c182de803060b7600c181328030601be00c183a680306035200c1847280306019600c180bb80306001a00c180f480306061e00c1847780306126a00c1819b8030600d200c1808080306000600c1809b80306016e00c1849f80306115a00c181ab80306146200c18313803060c5a00c181168030609ce00c18315803060c5200c182ce803060cae00c183c8803060f1a00c183c580306039200c1845c8030601d600c183a98030616d200c18060803ce03aa00f384ef803ce0fe600f38079803d60dba00f582a4803d6164a00f58078803d60fbe00f5835a803d613b200f584d9803d60eae00f580b381f7201e701770079c01a401e701010079c000c01e701370079c24fc01e708ad0079c0c7c01e7032d0079c003401e70a310079c167401e7059b0079c0d1401e70ab50079c29e401e70a4d0079c2a9c01e7030d0079c0d1c044900c18075803060ea600c18062803060e9a00c180bb80306065a00c182de803060b7600c1813280306061e00c180d48030611ca00c1819b8030600d200c1808080306000600c1809b80306127e00c18456803060c4e00c1831680306045a00c18273803060e3a00c1819c8030601e200c1801b80306018200f38271803ce068a00f3853c808ea01e308ad0078c14fc01e306790078c1f0401e308770078c138c01e3014d0078c2ca410c100eb8062803ae0e9a00eb80bb803ae065a00eb82de803ae0b7600eb8132803ae061e00eb80d4803ae11de00eb84b4803ae11ca00eb819b803ae00d200eb8080803ae000600eb809b803ae127e00eb8456803ae0f4e00eb83ae803ae01ca00eb8060803ae0cf200eb835b803ae038608768060c189c0183062d0060c08b4018304e70060c00dc018304e30060c1b74018306ad0060c1d540183051d006040396151200e580e182aaa01bf074d006fc0cb401bf05bd006fc06a401bf08e5006fc032c01bf0177006fc003401bf01e9006fc0c3c01bf0337006fc01a401bf0101006fc000c01bf0137006fc24fc01bf08ad006fc0c8c01bf062b006fc18a401bf059d006fc189c01bf06e5006fc1eb401bf0757006fc1d4c01bf0659006fc1e8c01bf079d006fc1e4401bf078d006fc1e2c01bf01c9006fc037401bf075f006fc29d401bf0a7d006fc29b401bf0b29006fc14ec1541) (ReplayFast.packedGroup 5 0x5610062c00d4014100c1802680306131a00c18303803060c0a00c1803480306127e00c1800180306115a00c1818f80306065a00c1800680306146200c182de803060b3600c182dd8030604ce00c1813280306066e00c1849a8030612d200c1847780306061e00c180f480306090e00c182498030613de00c181cc80306122200c1848a8030615d600c1845c80306085600c180238264a012b0627004ac18b4012b022d004ac139c012b004d004ac0104012b04e5004ac138c012b098d004ac181c012b05c3004ac1714012b05f3004ac180c012b0605004ac17c4012b0079004ac01a4012b093f004ac02dc012b0785004ac1e0c012b077f004ac000c012b08ad004ac0c7c012b032d004ac0034012b0a31004ac16fc012b05bd004ac166c012b05bb004ac2274012b0137004ac0404012b00db004ac06a4012b08b1004ac0cdc012b0935004ac25a4012b08ef004ac121c012b0493004ac27bc012b0911004ac0254018309150060c2bac0183042b0060c011c018307fb0060c1dd4018307770060c2044018308150060c0304018b02650062c0c3c018b01e90062c264c018b08b901cc40306100200c1853380306050600c1838480306103e00c1841180306100600c1809380306023e00c183d980306021e07be8026c02dc009b00690026c24fc009b00030026c0cb4009b06270026c18b4009b022d0026c139c009b05bd0026c18ac009b06290026c0314009b074d0026c06a4009b01370026c0404009b08b10026c0cdc009b09350026c2394009b09690026c23bc009b00c10026c0d54009b00eb0026c032c009b004d0076c072c01db01950076c06f401db09d50076c265c01db0b270076c1f7c01db07570076c03b401eb00f5007bc1b7401ef0b69007bc1d4c01ef07a7007bc1d7401ef019b007bc06c40fb900f58316803d613aa00f583ef803d60c5600f58314803d6151200f580d7803d6090600f580cd81f7201db062b0076c18a401db06b70076c066401db04830076c06c40fb9004d8196801360b7a004d8062801360352004d847280136016e004d83a6801361162004d819b80136126a004d84b48013611de004d80608013606aa004d8075801360196004d80068013614ce004d80f78013600d2004d8080801360006004d809b80136127e004d8456801360696004d818f801361462004d8313801360c5a004d81168013609ce004d8315801360c52004d82ce801360b36004d82cb80136028a004d858e8013614da004d83e08013609c6004d83da8013609c2004d83d4801360f42004d83cc801360f1e004d80768013601e6004d80e180136039a004d8593801360eae004d832c8013601ea004d82a5801360cf2004d808980136021e004d82ad8013610ee004d8030801361616004d8026803de0d2e00f7800c803de0a0a00f783f4803de0ea600f783f5803de0fde00f783db803de03b201f4807ac24fc01eb0101007ac2c9c01eb08ad007ac29b401eb0347007ac04dc01eb0b1d007ac0d2c01eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc1800180306115a00c181a580306063e00c1819680306001a00c18518803060b3600c180608031606aa00c580f78031605b200c5833780316096e00c5819b80316126a00c584b48031611de00c5824380316092600c584f78031615d600c5821580316008e00c58062803ae13ee00eb83df803ae0f6600eb808f803ae036600eb829581bb2018b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc18313803060c5a00c181168030609ce00c1802680306008200c182728030609c600c18303803060b8600c182e2803060be600c18302803060be200c1803480306127e) (ReplayFast.packedGroup 0 0x256012a00c183a68030606ca))))))
def a12 : List (Nat × Nat) := [(38,0xd405802bc146071), (74,0xb0057828c0e205e), (110,0x1a68bf017005e02bc14607103701640a004c), (111,0x1bb8ce60fe06a02000fe06e03081780ae05002300f803e00e), (114,0x1fc08003f81b80bc05b01d808003e00e), (120,0x160023c0a302f013c07c03b01b808003e004), (121,0x6ee36285f81fc08003f81b80c205e02e816407c01f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x338062800ce0bee00338060800ce12aa0033849b800ce115e0033849f800ce000600338456800ce065a00338518800ce0c5a00338116800ce09ce00338191800ce0a3a0033855c800ce0f8200338271800ce0f6a00338270800ce0f52003383d0800ce0f32003383c7800ce01ea003384b1800ce01d600338063800ce0066005d844a80176141e005d81a3801760a7a005d81128017614ae03888019c258c0067054b0019c1484006708ad0019c0c7c006705bf0019c16740067059b0019c16ec006705970019c0534006700930019c0174006703170019c00cc01ef0035007bc1fac01ef0273007bc29d4091d00c780018031e00d200c780268031e126e00c784aa8031e12da00c780608031e018a00c780068031e0be600c783138031e0e3a00c7850a8031e0e9a00c781918031e0bee00c7855c8031e01ea00c784b18031e066600c780808031e0c5600c781ab8031e0d2200c782cd8031e12d600c785768031e12de00c781978031e124e00c784568031e063e00c781968031e146200c782ce8031e063600c783108031e0c3200c7810e8031e00be00c7818e8031e044600c780a68031e112a00c7829e8031e024a00c781808031a01eb05bf007ac16f401eb00f5007bc09ec01ef0621013c403d6020200f5849f803d6115a00f5824c803d608e600f58496803d602ee00f5859282a0a018b05f30062c0304018b004d0062c24dc018b00110062c25b4018b096b0062c0cbc018b09270062c01a4018b093f0062c000c018b08ad0062c0034018b032d0062c189c018b062d0062c08b4018b04e70062c16f4018b059b0062c16ec018b03610062c0b64018b03050062c097c018b035d0062c185c018b06210062c0be4018b02f10062c0c3c018b00c5007ac1c7401eb0aed007ac285401eb074d007ac040401eb00f5007bc1f0401ef04e3007bc1ed401ef04e1007bc1ea401ef07a1007bc1e6401ef078f007bc040c01ef0105007bc052401ef00f70085c0e54021706cf02394041600d201058080804160182010580268041612aa0105800180416115a0105819680416001a0105851880416112a0105850780416024a01058112810ba020700690081c000c020708ad0081c24fc0207004d0081c25b4020700c10081c24dc0207000d0081c0b64020703610081c0044020709270081c0c140207035d0081c0be4020702f10081c03d4020700c50081c16ec020705bd0081c0cb40207025f0081c0c3c020705f30081c17dc020706270081c18b40207022d0081c139c0207075f0081c03b4020707c503aa403de000600f784b1803de018200f78026803de12de00f784b5803de065e00f784aa803de00d200f78456803de063e00f78196803de001a00f78518803de0b3a00f782cd803de0b2e00f780a6803de029200f78010803de00be00f78049803de044a00f78287803de071200f781b8803de085200f783fa803de0d9a07e8807ac2c7401eb0491007ac11d401eb04b3007ac06e401eb08d7039e403b600d200ed8006803b60c4e00ed838e803b6142a00ed83a6803b6020200ed8060803b6009a00ed84b7803b612d600ed8197803b6127e00ed8001803b6115a00ed81ab803b60c5a00ed8116803b609ce00ed82ce803b60b3600ed82cb803b60a9600ed829f803b60f8200ed8271803b60f5e00ed83a9803b60f4600ed83ae803b60f3a00ed84b1803b60f2200ed83ca803b601d600ed83c6803b60f1600ed80e4803b614ae00ed8366803b6133e00ed800481fa2018b03570062c0134018b096d0062c24dc018b000d0062c0b64018b03610062c0044018b09270062c0c14018b02f10062c0254018b05bb0062c16f4018b032d0062c097c018b07030062c0c3c018b02f90062c1884018b061d0062c185c018b05f30062c0304018b096f0062c25ac018b032f0062c2554018b00690062c24fc018b00030062c22b4018b034b0062c28c4018b06270062c18b4018b022d0062c139c018b059b0062c0cec018b02810062c0c34018b01cf0062c2bac018b00c50076c14fc01db07c10076c138c01db00b10076c031c01db09630076c1d7401db03950076c1d4c01db0a570076c218401db01490076c043c028900c7849f8031e115a00c7818f8031e0e1600c780758031e14ae00c781d28031e070e00c781c88031e071e00c780b68031e03f600c7836a8031e11b600c784668031e00d600c7846e8031e018e00828075c22b401d7034b0075c0c7c01d700650075c052401d7005d0075c1574028900c582f9803160bee00c5849f80316115a00c58313803160c5a00c581168031609ce00c582ce803160cae00c5801b803160f8a00c582718031616d200c58058803160ea600c583d1803160eba00c583ce8031612c600c583c8803160eb200c583ca803160f1a00c5846b803160f1600c580e48031614ae00c584e280316017e00c583f68031611ba00c580fd80316119a075a8060c0134018309370060c00440183096f0060c25b40183096b0060c0cbc018309550060c249c018300690060c24fc018300030060c22b4018303570060c0cb40183000d0060c28c4018306270060c18b40183022d0060c139c018303230060c16f40183059d0060c166c018306570060c16ec01830b530060c04e40183012f0060c04dc018300370060c1b74018308890060c1d34018304e30060c032c0183069b0060c2854018302d90060c0c1401830a9f0060c1efc0183025f0060c185c0183061d0060c1884018302f90060c02c4018305f30060c0bc40183030f0060c1c0c01830b690060c1c74018307530060c1e8c0183075d0060c1e74018309630060c1e44018307590060c1e540183078d0060c235c0183078b0060c0724018300950060c0a040183030d0060c073c01830a570060c271401830aeb0060c02fc018307ed0060c07ec018308dd0060c23340eb500958315802560c4e009581a980b42009b00690026c000c009b06270026c18b4009b022d0026c139c009b004d004ac17c4012b05f3004ac025401830b530060c04bc0f7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xf582a5803d60a7e00f58592803d615b600f5859381d120087093f0021c0d5c008706270021c18b40087022d0021c139c0087059d0021c0e5c008703a70021c07240087038f0021c1f040087078b0021c138c0087078d0021c02c4008707910021c1e74008707a30021c1d4c00870b690021c2184008707c50021c057c0087004300c0403b6009a00ed849b803b60b7600ed82de803b6065a00ed8019803b6061e00ed812f803b606aa00ed8062803b60be600ed82fb803b6018200ed84b6803b612d600ed84aa803b600d200ed849f803b6000600ed8456803b6001a00ed8191803b60c4e00ed819d803b6020e00ed855c803b60e3a00ed850a803b60e9a00ed800c803b601ea00ed81d3803b6072200ed84b1803b6164a0a828019c03b40067033b0019403b6009a00ed8063803b6018a00ed82f9803b60bee00ed8060803b612de00ed84b5803b6065e00ed8034803b6127e00ed8001803b6115a00ed81a5803b60c4e00ed8316803b6045a00ed8273803b60b3a00ed8076803de006e00f783e2803de0f7a00f78271803de16d200f78356803de019600f78058803de0ea600f78496803de0f4600f783ae803de0f3a00f783c8803de0f2a00f783c6803de0f1600f780e4803de01ee010183aa804060e96010183808040606ca010183a68040602ee0088807bc167401ef01c9007bc22b401ef059b007bc165c01ef0545007bc2c7401ef014d007bc052401ef0093007bc1b340fd100ed8026803b6018e00ed8062803b60be600ed8060803b612d600ed84aa803b600d200ed849f803b6000600ed8456803b6069600ed8196803b6001a00ed8518803b60c4e00ed8316803b6045a00ed8273803b60a7e00ed8076803de0f8200f782e0803de09c600f78058803de01ee010184b18040601d6010180808041606360105802380416020a010b80818042e0e9a010b81b28042e0ab2010b82b18042e028a010b80a6821da020b03a70082c10c4020b0a570082c0a9c020b030d01124040e127e010384568040e0696010380bb8040e0cf20103843b8040e029a010380e18040e028a010382ad8265a0203053f0080c24fc020308ad0080c0d2c0203031f0080c017c0203014d0080c05140203010f0080c1574020305590080c156c020307b10080c0d94020307550080c1d34020307b90080c032c020301770050403de009a00f784b5803de00d200f782f9803de0c4e00f78316803de045a00f78273803de0a7e00f783e0803de09c600f78058803de018e00f78062803de018200f784b7803de127e00f78001803de001a00f783ae803de093200f781ca803de08c200f783a9803de125a00f78017803de10c200f78075803de16ae074c8063c2554018f09370063c16fc018f05bd0063c0ccc018f02790063c188400bb0955002ec24dc00bb05bf002ec16f400bb0333013d400ce00d200338006800ce0be600338313800ce0e3a0033850a800ce0e9a00338080800ce0b3600338026800ce12d6003384b6800ce15da) (ReplayFast.packedGroup 3 0xac0304002b004d000ac25bc002b096b000ac0cbc002b0955000ac24dc002b0069000ac24fc002b0003000ac22b4002b034b000ac0c7c002b000d000ac0cb4002b0627000ac18b4002b022d000ac139c002b0323000ac16f4002b059d000ac166c002b05bb000ac165c002b05f7000ac17cc002b00c5000ac031c002b0033000ac0c3c002b0697000ac2cc4002b025f000ac0d54002b00ed000ac010c002b010d000ac0064002b00150030c1d3400c3003f0030c032c00c3092d0030c03d400c307c50030c2da400c307530030c1e8c00c3079d0030c1e4400c3078d0030c1e2c00c307e90030c143c00c3050d0030c151400c30061006ec1d5401bb014d006ec063c01bb00dd00a2403d6127e))))
def a13 : List (Nat × Nat) := [(10,0x6d82bc146071), (38,0x5802bc146071), (46,0x5d82c414609a), (74,0xfc07803b41580a3), (96,0x57828c0e205f), (99,0x6d82ec1620a3), (117,0x11104001840bc05702800f803e00e), (129,0x3f80fe07103081780ae05002780f803e00e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3970004c07240013037f0004c0e3c001309fd0004c1f7c001307c10004c1e2c001303410004c1a6c001304e30004c1e340013074d0004c1ed4001300b10004c1e44001304e10004c1e74001307a90004c1e8c001307a10004c1d4c001307990004c2da4001308610004c1e3c001307b90004c1b740013015f0004c1d5c00130a870004c06040013018f0004c0654001301450004c22540013052b0004c159c00130b330004c2ce40013001f03f540016002a0005806080016009a000584b78001612da000581978001600d20005849f8001600060005845680016069600058313800160c5a000581168001609ce00058086800160012000581a08001610e6000584fe80016159600058272800160b8a000582e18001608ee0005823280016119a000580358001609c6000583d98001602be000580028008e00e2002380878008e029e01448004c01a40013010d0004c0054001300c10004c0134001309370004c00440013096f0004c25b40013096b0004c0cbc001309270004c24fc001300030004c22b4001303570004c00340013032d0004c189c0013062d0004c08b4001304e70004c16f4001305bb0004c00dc001304e30004c008c001303610004c0b64001303030004c097c0013030f0004c010c0013074d0004c00cc001300090030c018400df07b90037c1ef400df05f10037c0b9c00df0b690037c1d5400df07530037c1d2c00df07a30037c1e9c00df079d0037c242c00df07590037c1e5400df0b570037c057c00df00050037c233c00df00bf0037c01d400df017f0037c237400df0081003840026009a0009849b800260b76000982de80026065a000980068002600460009816c8002604be00098187800260c4e0009831680026045a0009827380026006e000982718002600d20009808680026002a000980608002612de000984b68002612d6000981978002612aa0009849f80026000600098456800260696000981ab800261462000982ce800260b360009832b800260b2e000980c480026032a000984cf80026165a0009852b80026028a00098299800260e9600098430800260ea6000983d1800260f3a000983c8800260eb2000983ca800260012006f83c6801be1362006f8366801be0f16006f83f9801be0fd2006f81008080a00c300330030c189c00c3062d0030c08b400c304e70030c00dc00c304e30030c043400c3093f0030c22b400c3034b0030c18ac00c306290030c2c6c00c307570030c196400c3006f0030c051400c300c50030c1f7c00c3054d0030c11ac00c307bb0030c1efc00c30061006ec17c401bb01a1006ec1d5401bb0b5703a54031606ae00c58315803160c5200c5854380316030200c580c1803160a6200c580578031610c200c583ce803160ea607a28037c18ac00df06290037c196400df06270037c18b400df022d0037c139c00df00370037c138c00df010d0037c24fc00df03570037c052400df01a50037c2cb400df00610037c153400df07df0037c2a1c00df01810037c060c00df05350037c02bc00df08610037c1e7400df075303d14018606b60061849f801860c4e0061831680186045a00618273801860f76006183df801860be2006181708018605ce006185b4801860eaa0061854b801860ea6006183a580186022a006180ad801860f4e006184868067a0067035b0019c04340067093f0019c22b4006703570019c189c0067062d0019c08b4006704e70019c18ac006706290019c1504006705430019c148c0067087d0019c2c74006704630019c1efc006707df0019c1d5c006701490019c0694006701950019c0b8400670a870019c26f4006704b10019c06040067006f032a4008e0c4e002383168008e045a002382738008e006e0023800a8008e0182002380268008e12de002384b68008e065e002380348008e127e002380018008e115a002381ab8008e0046003382a0800ce0dc60033819f800ce0a8600338291800ce10fa0033858e800ce096a003383dd800ce0f7e003385b4800ce0fbe003383ab800ce032a0033852c800ce0ea6003384d9800ce0e1a003383d1800ce0f3a00ae8011c01a40047010d0011c01340047096f0011c0cbc0047093f0011c000c0047000d0011c18ac004706290011c008c00670a950019c032c0067046f0019c12dc006707b90019c00fc006707550019c1d2c006700890019c05d40067017303ed4008e0c4e002383168008e045a002382738008e006e002382718008e00d2002380868008e002a002380608008e009a002381978008e126e0023849f8008e0006002384568008e001a002381968008e0b7a002382dd8008e0046003381aa800ce02ee0033812f800ce0e9a003381878010a004700030011c24b4004700690011c0434004700150011c03040047004d0011c25ac0047032f0011c24fc004708ad0011c0d2c0047000d0011c189c0047062d0011c08b4004704e70011c008c006701890019c0734006701950019c06f4006701450019c2254006700f30019c15a4006707bf0019c17c40067069b0019c1d540067074d0019c1d2c006700190019c14cc1659002383138008e0c5a002381168008e09ce0023801b8008e09c6002380348008e021a0023800a8008e0182002380268008e12de002384b68008e12d6002381978008e12aa002384938008e127e002380018008e115a002381a58008e06ae002381968008e001a002385188008e164e002380c08008e0306002380198008e0086002383a68008e00c20023829a8008e0a620023801180316029201448030c189c00c3062d0030c08b400c304e70030c00dc00c304e30030c166c00c306570030c1d2c00c308610030c1d4c00c307a30030c1e7400c307910030c1d6400c3078d0030c277c00c307f30030c080400c307550030c1ee400c306dd0030c1d5c00c3054d0030c1f7c015d004381a58010e06ca0043834d8010e142a004383808010e13fa004382e281eca006706970019c2cc4006700190019c1d34006703650019c16140067052d0019c211c0a4d) (ReplayFast.packedGroup 5 0x1583e080056142a00158271800560e9a001580d4800560f6a0015800c80056066e0015849a8005611ca001584b48005611de00158270800560f52001583d080056002a002383678008e004a0023829e8008e0046003381868286a004707930011c0ef4004704810011c11c4004704730011c1e340047092b0011c1e2c004706690011c0534011500158290800560c4e0015831680056045a001582738005600ca001580a4800560026001583a98005616d2001583dc800560196001584958005601d60015833480056023606dc8009c1e8c002707a70009c1d740027079d0009c03c4002707910009c1e340f15000980848002600060009845d800260a420009819d80026000a0009818f80026001a00098196800260b3a000982cd800260b2e000983138002612aa000984b68002612ce0009823e80026078e0009825780026001600098009800260e3a000983dc80026007e000985b480026026e0009800c800260d9e000983a98002600ca000983d1800260f3a000983c880026047a000983c680026092e000983c58002612c6000980498002600be0009857381fa2000b00030002c0cb4000b000d0002c28c4000b059b0002c01a4000b08ad0002c24fc000b004d0002c2554000b032f0002c25ac000b096d0002c25bc000b00c10002c0054000b00050004c041c001300090011c008c0067098d0019c11dc006702010019c11940067006b0019c2464006700130019c05bc0067042b0019c020c006701270019c05440cd1002380348008e0006002384568008e009a002381978008e12d6002384b68008e002a002380028008e0012002382cd8008e0676002385768008e020e002380608008e12aa0023818f8008e065a002380068008e1462002381918008e0b3a002383138008e13fa002380e88008e0e3a002381a08008e0e9a002385428008e00320023818e8008e003e002385b48008e0ea6002383d18008e0f3a002383ac8008e00260023854c8008e0d9e0023811e8008e068e0023855380892003f0107000fc147c003f093f000fc189c003f062d000fc08b4003f04e7000fc18ac003f0629000fc1ee4003f06dd000fc1d5c003f054d000fc29f4003f00d9000fc1f7c003f0155000fc0654003f0a87054040026020e0009828e800260a3e0009819d80026127e000981ab800260c4e0009831680026045a00098273800260c5600098314800260b3a000981cc800260742000980e4800260722000980e8800260f82000983ef800260f16000980b7800260e9a00098271800260f1a000983c8800260f3a000983d1800260ea6000985b4800260476000983dc80026032a000983ab80026150e01828002c0054000b00c10002c0134000b096f0002c25ac000b032f0002c01a4000b093f0002c000c000b08ad0002c0d2c000b03570002c0034000b06270002c18b4000b022d0002c139c000b062b0002c18a4000b059d0002c166c000b05970002c0014001303690004c0e640013039d0004c0e840013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1580848005600060015845d8005606220015828e800560a420015819d80056001a00158196800560c4e0015831680056045a00158273800560b72001582de800560e3a) (ReplayFast.packedGroup 0 0x560012))))
def a14 : List (Nat × Nat) := [(2,0x2bc146071), (4,0x2c415e0a30308134060011), (9,0x192023c0ba05b028c0bc04f01f008003e004), (10,0x6a02bc14606102f0134060011), (15,0x1b1414607103081780ac04f02680c004000e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1580e4800560f16001583c6800560f22001583ce800560f46001583a9800560f5e001582f5800560e66001581cd8005602720015843d8005611de001581ca800561396001581d2800560356001581ce800560742001585b4800560f72001584f0800560c560015817e800560fee001583c0800560efa001583ff80056115a001583fc800560ee6001583da8005609c2001583d4800560f4200158167800560f260015846d800560bc2001584308005612d2001581c980056143e001581a780056061e0015849a80056066e00158458800560b7e0015806d8005601fa0015840f800560e120015840a80056002a00338163800ce071e00338467800ce119200338407800ce100a003384c9800ce10120033805582042002b03a7000ac0e8c002b0115000ac065c002b090d000ac2cfc033d0009800180026065a0009800680026146200098313800260c5a000981168002609ce000982de800260c5600098314800260b3a000982dd8002606760009800480056002a003384b3800ce10f60033816a800ce151e0033805b800ce00f20033819b800ce12d200338477800ce04ca00338187800ce0e06003380f4800ce143e003381cc800ce0392003381d3800ce0726003381ca800ce069e0033838e800ce0f160033850a800ce142e003382ea800ce0f1a003383a6800ce074600338340800ce0f22003380a0800ce032e00338486800ce0736003383ce800ce115a003383d1800ce0ea6003385b4800ce004a00338088800ce14120033836e800ce0bee0033808d800ce01b200338555800ce036600338028820ca004b092f0012c2cfc033d00158004800560a3e00158290800560676001580028005600060015819680056001a00158518800560c5600158314800560dc2001582de800560c5a001582dd800560c4e001581cf80056095e00158546800560016001584b58005603d20015839a8005603ea0015838e8005610ea001583dc80056007e0015805b8005600f2001583378005604ca001580ec800560bae001585b48005610ca0015819b8005611ca001584b48005611de001581aa80056084a001584dc800560ea6001585498005609160015824b80056120e001583b78005600260015849580056038600868004c0cec001300050004c00340013032d0004c16e4001305bd0004c16ec001306270004c0024002b032f000ac232c002b00150012c12bc004b04690012c1c74004b0a150012c06a4004b08b10012c0924004b05d90123400560012001581978005600f20015805b8005611b2001584658005612f2001584bb8005600060015845d80056002a002581888009606760025800280096063e0025819680096001a00258518800960b72002582de800960b3a002582dd800960b2e002583138009610f60025816a80096151e002584588009612d2002584778009604ca0025838180096143e002585218009600460025808480096004a00338124800ce059200338185800ce0e4a0033838e800ce06320033833b800ce0be20033818b8081a004b03530012c1174004b046f0012c1184004b02cd0012c11b4004b01250012c06ac004b06690012c06e4036d002383138008e00320023838e8008e0592002382ea8008e0d020466800cc1a0c09550009819d80026000a0009819680026001a00098518800260c4e00098004800660032002383a68008e142a0023838e8008e0c0a002383018008e095e002382558008e13d20023814a80afa00330009000cc0cec00330005000cc0cb40033000d000cc28c4003305bd000cc18b40033059d000cc189c0033089d000cc0064004704af0011c12ec004700070011c1cdc004706d90011c06a4004708e505194006600120019800680066065a001982de800660b76001984b38006605aa0019803c8006604ca0019838180066003200238455812aa0033000d000cc0b5400330967000cc02dc0033032d000cc16f4003305bb000cc099400330703000cc287c0033034f000cc21ec003308ef000cc25a400330935000cc0cdc00330079000cc2a3c00330003000cc22ec00330009000cc008c003300fb000cc0064004b00150012c0c44004b05210012c0cec004b0a310012c189c004b071d0012c285c004b02c90012c1754004b06810012c087c004b04c10012c1224004b04950012c12fc004b04670012c1eb4004b00350012c24bc004b090d0012c1d4c004b08770012c2c44004b07a30012c0194004b079d0012c018c00490023800a8008e0a3e002382908008e0676002380028008e0006002380068008e065a002383138008e0c5a002381168008e0646002382de8008e0c56002383148008e0b3a002382dd8008e1562002384fb8008e0e3a00238011800ce0066004383b68010e043e0043825e8010e0ede0043825d8010e0982004384448010e0f5a0043832c8010e12ce0043843d8010e0e720043816a8010e147e004384968010e0ea6004383f18010e12d2004384778010e142e004383d38010e0eba004380098010e097e004384db8010e0366004380e18010e032e06628019c189c0067071d0019c0cb40067000d0019c28c400670aa905034008e000a002381968008e001a002385188008e0b7a002382dd8008e0c4e0023816c8008e151e002385148008e140e04ba800ac0014002b0003000ac0034002b0323000ac16f4002b062d000ac16ec002b0627000ac2d4c002b0ab1000ac1a6c002b074d000ac2194002b0141000ac002c002b0a8f00654002600060009845d80026001a00098191800260696000980048005616a60015809780056026e0015855e8005613ee09f88004c0024002b0003000ac22ec002b0005000ac0c7c002b032d000ac0034002b0a31000ac16f4002b059b000ac16ec002b00150011c1814004706070011c2634004704af0011c21ec004702d50011c2a3c004703370011c24d4004709690011c23bc004702650011c12dc004704870011c124c004709ef0011c0c3c0047092b0011c2444004709150011c2bac004709930011c011c0855) (ReplayFast.packedGroup 3 0x33809c800ce1256003380ea800ce11b20700800ac0034002b0967000ac0cb4002b05bd000ac16ec002b02d5000ac0994002b01e9000ac0024002b0627000ac18b4002b022d000ac139c002b059d000ac0e5c002b0399000ac0724002b07c1000ac1e2c002b04e3000ac1e34002b0791000ac1e74002b07a3000ac1d4c002b07ad000ac2da4002b0861000ac00540067074d0019c296400670adb03e24005612ce0015803c80056001a00158196800560b7a001582dd8005605aa001581328005603d20015854780056074e00158001800561462001581cc800560c4e0015805b80056000a00158381800561486001581cb800560c5a001581168005609ce001583e08005609c600158004800560b3a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x338313800ce0c5a00338116800ce09ce003383e2800ce06ca00338294800ce142a00338001800ce002a0033845d800ce12ce0033805b800ce000a00338196800ce05aa00338132800ce0e0600338521800ce061e0033843d800ce126a0033803c800ce14620033838e800ce16d2003382f5800ce0ea600338399800ce0f46003383b6800ce0f3a) (ReplayFast.packedGroup 1 0x6b0139001ac24ac006b0145001ac05341555003382de800ce0b7600338006800ce151e0033834d800ce15b6003383de800ce0196))))
def a15 : List (Nat × Nat) := [(4,0x2bc14604d), (10,0x7882bc146010), (12,0x2000de06a828c140060), (17,0x2000f107483781a00cc05182800c0028), (18,0xfe07c01fc0f207603401840bc05802780f8070020), (25,0x38e0f106a02bc146049), (26,0x1c007f030816c0b005001d808003e00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s16 := by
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
  exact h16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1473 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1473 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1473 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1473 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1473 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1473 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1473 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1473 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1473 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1473 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1473 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1473 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1473 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1473 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1473 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1473 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1473 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1473 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1473 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1473 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1473 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1473 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1473 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1473 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1473 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1473 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1473 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1473 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1473 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1473 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1473 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1473 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1473 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1473 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1473 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1473 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1473 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1473 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1473 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1473 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1473 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1473 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1473 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1473 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1473 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1473 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1473 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1473 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1473 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1473 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1473 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1473 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1473 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1473 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1473 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1473 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1473 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1473 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1473 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1473 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1473 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1473 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1473 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1473 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1473 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1473 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1473 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1473 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1473 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1473 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1473 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1473 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1473 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1473 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1473 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1473 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1473 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1473 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1473 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg79 : ∀ i : Fin 6, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1473 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoute (i : Nat) (hi : i<5062) : outRef i%2≠0 → outRef i/2<1473 ∧ newAt (outRef i/2)=i := by
  by_cases he0_40 : i<2560
  · by_cases he0_20 : i<1280
    · by_cases he0_10 : i<640
      · by_cases he0_5 : i<320
        · by_cases he0_2 : i<128
          · by_cases he0_1 : i<64
            · have h := newRoutePg0 ⟨i-0,by omega⟩
              rw [show 0+(i-0)=i by omega] at h
              exact h
            · have h := newRoutePg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
          · by_cases he2_3 : i<192
            · have h := newRoutePg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
            · by_cases he3_4 : i<256
              · have h := newRoutePg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
              · have h := newRoutePg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
        · by_cases he5_7 : i<448
          · by_cases he5_6 : i<384
            · have h := newRoutePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := newRoutePg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
          · by_cases he7_8 : i<512
            · have h := newRoutePg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · by_cases he8_9 : i<576
              · have h := newRoutePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · have h := newRoutePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
      · by_cases he10_15 : i<960
        · by_cases he10_12 : i<768
          · by_cases he10_11 : i<704
            · have h := newRoutePg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := newRoutePg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
          · by_cases he12_13 : i<832
            · have h := newRoutePg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · by_cases he13_14 : i<896
              · have h := newRoutePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := newRoutePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
        · by_cases he15_17 : i<1088
          · by_cases he15_16 : i<1024
            · have h := newRoutePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := newRoutePg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
          · by_cases he17_18 : i<1152
            · have h := newRoutePg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · by_cases he18_19 : i<1216
              · have h := newRoutePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := newRoutePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
    · by_cases he20_30 : i<1920
      · by_cases he20_25 : i<1600
        · by_cases he20_22 : i<1408
          · by_cases he20_21 : i<1344
            · have h := newRoutePg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := newRoutePg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
          · by_cases he22_23 : i<1472
            · have h := newRoutePg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · by_cases he23_24 : i<1536
              · have h := newRoutePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := newRoutePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
        · by_cases he25_27 : i<1728
          · by_cases he25_26 : i<1664
            · have h := newRoutePg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := newRoutePg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
          · by_cases he27_28 : i<1792
            · have h := newRoutePg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · by_cases he28_29 : i<1856
              · have h := newRoutePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := newRoutePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
      · by_cases he30_35 : i<2240
        · by_cases he30_32 : i<2048
          · by_cases he30_31 : i<1984
            · have h := newRoutePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := newRoutePg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
          · by_cases he32_33 : i<2112
            · have h := newRoutePg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · by_cases he33_34 : i<2176
              · have h := newRoutePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · have h := newRoutePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
        · by_cases he35_37 : i<2368
          · by_cases he35_36 : i<2304
            · have h := newRoutePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := newRoutePg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
          · by_cases he37_38 : i<2432
            · have h := newRoutePg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · by_cases he38_39 : i<2496
              · have h := newRoutePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
              · have h := newRoutePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
  · by_cases he40_60 : i<3840
    · by_cases he40_50 : i<3200
      · by_cases he40_45 : i<2880
        · by_cases he40_42 : i<2688
          · by_cases he40_41 : i<2624
            · have h := newRoutePg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := newRoutePg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
          · by_cases he42_43 : i<2752
            · have h := newRoutePg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · by_cases he43_44 : i<2816
              · have h := newRoutePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := newRoutePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := newRoutePg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := newRoutePg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases he47_48 : i<3072
            · have h := newRoutePg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · by_cases he48_49 : i<3136
              · have h := newRoutePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := newRoutePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
      · by_cases he50_55 : i<3520
        · by_cases he50_52 : i<3328
          · by_cases he50_51 : i<3264
            · have h := newRoutePg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
            · have h := newRoutePg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
          · by_cases he52_53 : i<3392
            · have h := newRoutePg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
            · by_cases he53_54 : i<3456
              · have h := newRoutePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := newRoutePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
        · by_cases he55_57 : i<3648
          · by_cases he55_56 : i<3584
            · have h := newRoutePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
            · have h := newRoutePg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
          · by_cases he57_58 : i<3712
            · have h := newRoutePg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
            · by_cases he58_59 : i<3776
              · have h := newRoutePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := newRoutePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
    · by_cases he60_70 : i<4480
      · by_cases he60_65 : i<4160
        · by_cases he60_62 : i<3968
          · by_cases he60_61 : i<3904
            · have h := newRoutePg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
            · have h := newRoutePg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
          · by_cases he62_63 : i<4032
            · have h := newRoutePg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
            · by_cases he63_64 : i<4096
              · have h := newRoutePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := newRoutePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
        · by_cases he65_67 : i<4288
          · by_cases he65_66 : i<4224
            · have h := newRoutePg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · have h := newRoutePg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
          · by_cases he67_68 : i<4352
            · have h := newRoutePg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · by_cases he68_69 : i<4416
              · have h := newRoutePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := newRoutePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
      · by_cases he70_75 : i<4800
        · by_cases he70_72 : i<4608
          · by_cases he70_71 : i<4544
            · have h := newRoutePg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
            · have h := newRoutePg71 ⟨i-4544,by omega⟩
              rw [show 4544+(i-4544)=i by omega] at h
              exact h
          · by_cases he72_73 : i<4672
            · have h := newRoutePg72 ⟨i-4608,by omega⟩
              rw [show 4608+(i-4608)=i by omega] at h
              exact h
            · by_cases he73_74 : i<4736
              · have h := newRoutePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := newRoutePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
        · by_cases he75_77 : i<4928
          · by_cases he75_76 : i<4864
            · have h := newRoutePg75 ⟨i-4800,by omega⟩
              rw [show 4800+(i-4800)=i by omega] at h
              exact h
            · have h := newRoutePg76 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
          · by_cases he77_78 : i<4992
            · have h := newRoutePg77 ⟨i-4928,by omega⟩
              rw [show 4928+(i-4928)=i by omega] at h
              exact h
            · by_cases he78_79 : i<5056
              · have h := newRoutePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := newRoutePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<5062 → wantedMask (newAt (0+i.val))=get4 s16 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<5062 → wantedMask (newAt (64+i.val))=get4 s16 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<5062 → wantedMask (newAt (128+i.val))=get4 s16 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<5062 → wantedMask (newAt (192+i.val))=get4 s16 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<5062 → wantedMask (newAt (256+i.val))=get4 s16 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<5062 → wantedMask (newAt (320+i.val))=get4 s16 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<5062 → wantedMask (newAt (384+i.val))=get4 s16 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<5062 → wantedMask (newAt (448+i.val))=get4 s16 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<5062 → wantedMask (newAt (512+i.val))=get4 s16 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<5062 → wantedMask (newAt (576+i.val))=get4 s16 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<5062 → wantedMask (newAt (640+i.val))=get4 s16 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<5062 → wantedMask (newAt (704+i.val))=get4 s16 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<5062 → wantedMask (newAt (768+i.val))=get4 s16 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<5062 → wantedMask (newAt (832+i.val))=get4 s16 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<5062 → wantedMask (newAt (896+i.val))=get4 s16 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<5062 → wantedMask (newAt (960+i.val))=get4 s16 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<5062 → wantedMask (newAt (1024+i.val))=get4 s16 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<5062 → wantedMask (newAt (1088+i.val))=get4 s16 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<5062 → wantedMask (newAt (1152+i.val))=get4 s16 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<5062 → wantedMask (newAt (1216+i.val))=get4 s16 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<5062 → wantedMask (newAt (1280+i.val))=get4 s16 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<5062 → wantedMask (newAt (1344+i.val))=get4 s16 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<5062 → wantedMask (newAt (1408+i.val))=get4 s16 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 1, newAt (1472+i.val)<5062 → wantedMask (newAt (1472+i.val))=get4 s16 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1473) : newAt i<5062 → wantedMask (newAt i)=get4 s16 i := by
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

end C6Carry
open Replay ReplayFast C6Carry
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := newRoute i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
