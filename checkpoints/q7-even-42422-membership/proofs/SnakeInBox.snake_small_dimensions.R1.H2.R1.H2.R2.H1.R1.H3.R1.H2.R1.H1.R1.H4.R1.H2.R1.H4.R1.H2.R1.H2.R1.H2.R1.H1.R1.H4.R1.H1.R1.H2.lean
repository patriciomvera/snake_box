import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit000356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert000356
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert000356
namespace Q7.Orbit000356
open Cert000356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356

open Q7.Orbit000356 Cert000356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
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
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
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

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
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

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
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

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s700452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 62129454243881) (lf 57349) (lf 57349)) (node (lf 13745439023113) (lf 141304224555201) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362444817) (lf 3375485) (lf 4362444817) (lf 4362444817)) (lf 1486246156383641610)) (node (node (lf 22541666230281) (lf 61030076637231) (lf 22541666230281) (lf 22541666230281)) (node (lf 14832345237) (lf 3375385) (lf 14832345237) (lf 14832345237)) (lf 31339638497305) (lf 8781650092566125297806)) (node (node (lf 81000833945388945089052676) (lf 69826975162423) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 123708011454623) (lf 3391803) (lf 123708011454623) (lf 123708011454623)) (lf 1135012671294636188) (lf 123709622395033)) (node (node (lf 1187857) (lf 16980549853) (lf 1187857) (lf 1187857)) (node (lf 101166412513444) (lf 3440993) (lf 101166412513444) (lf 101166412513444)) (lf 11953868503918762827780) (lf 1843297))) (node (node (node (lf 2483200005) (lf 108807751456828358694338600) (lf 2483200005) (lf 2483200005)) (node (lf 84628054252200188107194376) (lf 3260675) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1532087) (lf 1277980) (lf 1532087) (lf 1532087)) (lf 51132458688525)) (node (node (lf 110511187370117) (lf 140203773485263) (lf 110511187370117) (lf 110511187370117)) (node (lf 86441664369572614550798358) (lf 3522845) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115288703145) (lf 132506252353741)) (node (node (lf 95118293049477) (lf 66528306077785) (lf 95118293049477) (lf 95118293049477)) (node (lf 8265006124671490523280) (lf 3293509) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 69823216607263) (lf 2056347)) (node (node (lf 936828446616682632) (lf 141304358887647) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 102815948431499) (lf 3457383) (lf 102815948431499) (lf 102815948431499)) (lf 47833655336967) (lf 141302345441441))) (node (node (node (lf 2617319431) (lf 15772246187) (lf 2617319431) (lf 2617319431)) (node (lf 32437673631771) (lf 3383707) (lf 32437673631771) (lf 32437673631771)) (lf 16443154581) (lf 990904631520952460)) (node (node (lf 5033385995) (lf 17181843694) (lf 5033385995) (lf 5033385995)) (node (lf 8191210140627843072142) (lf 3260715) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 3959775259) (lf 6241820693)) (node (node (lf 25840603766799) (lf 1153058410315284664) (lf 25840603766799) (lf 25840603766799)) (node (lf 125905424130181) (lf 3391821) (lf 125905424130181) (lf 125905424130181)) (lf 140200551833775) (lf 16980386013)) (node (node (lf 10182981059645553180693) (lf 70927023841345) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 1433647) (lf 3441009) (lf 1433647) (lf 1433647)) (lf 40136939708425) (lf 7315726437))) (node (node (node (lf 13355901063) (lf 59930162339885) (lf 13355901063) (lf 13355901063)) (node (lf 51129237069837) (lf 3440913) (lf 51129237069837) (lf 51129237069837)) (lf 12819292311) (lf 12322920488879339945998)) (node (node (lf 24740152582155) (lf 13724918087123332661300) (lf 24740152582155) (lf 24740152582155)) (node (lf 35736342732817) (lf 3227955) (lf 35736342732817) (lf 35736342732817)) (lf 16980074669) (lf 53332287348761)) (node (node (lf 96216999387271) (lf 17114816699) (lf 96216999387271) (lf 96216999387271)) (node (lf 127005338443943) (lf 3391829) (lf 127005338443943) (lf 127005338443943)) (lf 17248559295) (lf 69825498701855)) (node (node (lf 30238650327047) (lf 70926084087873) (lf 30238650327047) (lf 30238650327047)) (node (lf 1071952929991475342) (lf 3342711) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 119311039013061) (lf 7047274567)))) (node (node (node (node (lf 1106053) (lf 66528037642341) (lf 1106053) (lf 1106053)) (node (lf 48929945346057) (lf 141303419248833) (lf 48929945346057) (lf 48929945346057)) (node (lf 7583834153) (lf 3473789) (lf 7583834153) (lf 7583834153)) (lf 15772262603)) (node (node (lf 79790579942186610048679940) (lf 69826438094895) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 17044242358287) (lf 3490073) (lf 17044242358287) (lf 17044242358287)) (lf 66524816023593) (lf 123709085573325)) (node (node (lf 86321394720907) (lf 140204444672231) (lf 86321394720907) (lf 86321394720907)) (node (lf 106113677893777) (lf 3350935) (lf 106113677893777) (lf 106113677893777)) (lf 69823350956091) (lf 123159866572952)) (node (node (lf 1140957193) (lf 69827243728991) (lf 1140957193) (lf 1140957193)) (node (lf 101166412497032) (lf 3539297) (lf 101166412497032) (lf 101166412497032)) (lf 125907840344261) (lf 12987084341976450695200))) (node (node (node (lf 10000343173) (lf 7315742795) (lf 10000343173) (lf 10000343173)) (node (lf 119309428007063) (lf 3326211) (lf 119309428007063) (lf 119309428007063)) (node (lf 7852204085) (lf 1425454) (lf 7852204085) (lf 7852204085)) (lf 59928551661581)) (node (node (lf 110512261177481) (lf 140203773452463) (lf 110512261177481) (lf 110512261177481)) (node (lf 88521357582479) (lf 3473695) (lf 88521357582479) (lf 88521357582479)) (lf 136901614280873) (lf 123709085524113)) (node (node (lf 6346382602072256233604) (lf 113643749955258445950943320) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 55528357404677) (lf 3293511) (lf 55528357404677) (lf 55528357404677)) (lf 106115691405471) (lf 68725987057749)) (node (node (lf 1220629) (lf 140204310388927) (lf 1220629) (lf 1220629)) (node (lf 129204361715851) (lf 3359083) (lf 129204361715851) (lf 129204361715851)) (lf 56630151012359) (lf 9445746397716005126304))) (node (node (node (lf 2617434119) (lf 62129722712109) (lf 2617434119) (lf 2617434119)) (node (lf 1270046982634954762) (lf 3391755) (lf 1270046982634954762) (lf 1270046982634954762)) (lf 3825655831) (lf 61028197556295)) (node (node (lf 10403029131) (lf 17181843664) (lf 10403029131) (lf 10403029131)) (node (lf 18144022470673) (lf 3522861) (lf 18144022470673) (lf 18144022470673)) (lf 1564859) (lf 102762974726248130400518164)) (node (node (lf 43433863536651) (lf 2056315) (lf 43433863536651) (lf 43433863536651)) (node (lf 1026919682631049348) (lf 3359055) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 9371810785588751548590) (lf 16980353181)) (node (node (lf 99516339658901) (lf 70927023743073) (lf 99516339658901) (lf 99516339658901)) (node (lf 34637770711055) (lf 3539313) (lf 34637770711055) (lf 34637770711055)) (lf 48933166948361) (lf 7852630117))) (node (node (node (lf 13745036271623) (lf 1957999) (lf 13745036271623) (lf 13745036271623)) (node (lf 85837127537679366701088780) (lf 3178773) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 16577388695) (lf 131405666967755)) (node (node (lf 42334217674763) (lf 136905641205941) (lf 42334217674763) (lf 42334217674763)) (node (lf 53328528744465) (lf 3391797) (lf 53328528744465) (lf 53328528744465)) (lf 16980123829) (lf 53332287332425)) (node (node (lf 113811198713999) (lf 68727732019293) (lf 113811198713999) (lf 113811198713999)) (node (lf 1035927981531652230) (lf 3539285) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 17248559289) (lf 69825364353055)) (node (node (lf 10256632915856673923078) (lf 141304359002305) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4362461229) (lf 3449251) (lf 4362461229) (lf 4362461229)) (lf 972891882211819716) (lf 7986798663)))) (node (node (node (node (lf 1089541) (lf 66527500738601) (lf 1089541) (lf 1089541)) (node (lf 31337759285257) (lf 9482770506746634698944) (lf 31337759285257) (lf 31337759285257)) (node (lf 11216124835161132335144) (lf 3383707) (lf 11216124835161132335144) (lf 11216124835161132335144)) (lf 13893197963)) (node (node (lf 110510650499207) (lf 132507192090831) (lf 110510650499207) (lf 110510650499207)) (node (lf 52228882915343) (lf 3277083) (lf 52228882915343) (lf 52228882915343)) (lf 94300641436780481776877608) (lf 132505178595529)) (node (node (lf 112710479093899) (lf 139654621749478) (lf 112710479093899) (lf 112710479093899)) (node (lf 123705863905425) (lf 3473729) (lf 123705863905425) (lf 123705863905425)) (lf 35738356146207) (lf 1810635)) (node (node (lf 88520417992841) (lf 69826975227967) (lf 88520417992841) (lf 88520417992841)) (node (lf 10994520702001000833034) (lf 3260771) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 112163609419908) (lf 141302345490649))) (node (node (node (lf 11074117765) (lf 8255266891) (lf 11074117765) (lf 11074117765)) (node (lf 6789122479188201341064) (lf 3424517) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515701) (lf 1687630) (lf 1515701) (lf 1515701)) (lf 12249124496039062568972)) (node (node (lf 1138699) (lf 9372022478413690945710) (lf 1138699) (lf 1138699)) (node (lf 105014032031887) (lf 3260709) (lf 105014032031887) (lf 105014032031887)) (lf 136902151184537) (lf 8265082710607389065360)) (node (node (lf 7527046286980976582788) (lf 113643749955257345633878072) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 10773348923201055662084) (lf 3424585) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 140200686117047) (lf 68725987057693)) (node (node (lf 29138736029701) (lf 9445881521099733975230) (lf 29138736029701) (lf 29138736029701)) (node (lf 7315234829) (lf 3260781) (lf 7315234829) (lf 7315234829)) (lf 127007486189767) (lf 876645))) (node (node (node (lf 9597689991) (lf 68727060930661) (lf 9597689991) (lf 9597689991)) (node (lf 10671595675) (lf 3244301) (lf 10671595675) (lf 10671595675)) (lf 3691307031) (lf 61028197556239)) (node (node (lf 11476787339) (lf 68727597867061) (lf 11476787339) (lf 11476787339)) (node (lf 35736342749209) (lf 3178801) (lf 35736342749209) (lf 35736342749209)) (lf 12819325099) (lf 6376054807)) (node (node (lf 43433863667727) (lf 69827243630651) (lf 43433863667727) (lf 43433863667727)) (node (lf 56628540203047) (lf 3490127) (lf 56628540203047) (lf 56628540203047)) (lf 4362592313) (lf 139103053652125)) (node (node (lf 98966516703364) (lf 70926889590881) (lf 98966516703364) (lf 98966516703364)) (node (lf 131403384971431) (lf 3277173) (lf 131403384971431) (lf 131403384971431)) (lf 12101460469257547055112) (lf 107598678076773038304034852))) (node (node (node (lf 40133852209159) (lf 69826572574823) (lf 40133852209159) (lf 40133852209159)) (node (lf 10478164982626875768844) (lf 3293461) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 35737953558553) (lf 113813078204559)) (node (node (lf 24740957921293) (lf 2023543) (lf 24740957921293) (lf 24740957921293)) (node (lf 88521357631633) (lf 3424567) (lf 88521357631633) (lf 88521357631633)) (lf 12148121757) (lf 48933972287513)) (node (node (lf 96217938911367) (lf 14020102025499227619420) (lf 96217938911367) (lf 96217938911367)) (node (lf 7046897705) (lf 3490135) (lf 7046897705) (lf 7046897705)) (lf 1613893) (lf 140202833862863)) (node (node (lf 100615985504407) (lf 141304358904033) (lf 100615985504407) (lf 100615985504407)) (node (lf 3154452497) (lf 3162491) (lf 3154452497) (lf 3154452497)) (lf 972891882211819656) (lf 16040911047)))) (node (node (node (node (lf 4630585349) (lf 62129453998121) (lf 4630585349) (lf 4630585349)) (node (lf 84626873552489231146975240) (lf 3195139) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 483383) (lf 3506559) (lf 483383) (lf 483383)) (lf 51132458688581)) (node (node (lf 84122371432581) (lf 132507192058031) (lf 84122371432581) (lf 84122371432581)) (node (lf 52231030431767) (lf 3391773) (lf 52231030431767) (lf 52231030431767)) (lf 136902151184567) (lf 132505178595473)) (node (node (lf 112709673787525) (lf 66528440393833) (lf 112709673787525) (lf 112709673787525)) (node (lf 8264866511433774596240) (lf 3178821) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216705583) (lf 2056415)) (node (node (lf 114909770817677) (lf 115457138711704186097745982) (lf 114909770817677) (lf 114909770817677)) (node (lf 10994736881380318601226) (lf 3424613) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 47834058006599) (lf 141302345474257))) (node (node (node (lf 7231862348606289805445) (lf 16846282987) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7969822190145161576584) (lf 3514795) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1482901) (lf 2064508) (lf 1482901) (lf 1482901)) (lf 990906280989769924)) (node (node (lf 5033271307) (lf 7584194665) (lf 5033271307) (lf 5033271307)) (node (lf 7010483411371519295630) (lf 3260711) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9150418326558640242840) (lf 5973385285)) (node (node (lf 43431850270731) (lf 141303956283577) (lf 43431850270731) (lf 43431850270731)) (node (lf 95119098552453) (lf 3260747) (lf 95119098552453) (lf 95119098552453)) (lf 105015911243935) (lf 68725718491165)) (node (node (lf 46731190509573) (lf 2105473) (lf 46731190509573) (lf 46731190509573)) (node (lf 95119232770189) (lf 3260783) (lf 95119232770189) (lf 95119232770189)) (lf 126457260597382) (lf 1925349))) (node (node (node (lf 10134610055) (lf 68727060930605) (lf 10134610055) (lf 10134610055)) (node (lf 12550627467) (lf 3244303) (lf 12550627467) (lf 12550627467)) (lf 12416639143) (lf 61029271330831)) (node (node (lf 13624500363) (lf 68727329300565) (lf 13624500363) (lf 13624500363)) (node (lf 53330676293663) (lf 3309873) (lf 53330676293663) (lf 53330676293663)) (lf 12953542829) (lf 103367511432038939215052822)) (node (node (lf 87420906365067) (lf 17114833147) (lf 87420906365067) (lf 87420906365067)) (node (lf 10847144912192706764806) (lf 3227987) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 4362543137) (lf 69825498701911)) (node (node (lf 47830836387863) (lf 70926889394241) (lf 47830836387863) (lf 47830836387863)) (node (lf 131404458746023) (lf 3228023) (lf 131404458746023) (lf 131404458746023)) (lf 114912455614661) (lf 134155788124324))) (node (node (node (lf 40133315338245) (lf 69826572574767) (lf 40133315338245) (lf 40133315338245)) (node (lf 10805813397) (lf 3227927) (lf 10805813397) (lf 10805813397)) (lf 66524279136281) (lf 131405532684431)) (node (node (lf 42333143932933) (lf 66528440279127) (lf 42333143932933) (lf 42333143932933)) (node (lf 106113677910169) (lf 3211577) (lf 106113677910169) (lf 106113677910169)) (lf 1135012671697354924) (lf 66526963769369)) (node (node (lf 6420178585566483398790) (lf 17249050875) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 92919941079177) (lf 3244381) (lf 92919941079177) (lf 92919941079177)) (lf 55531042054213) (lf 14966972575)) (node (node (lf 100066162573463) (lf 141304224751841) (lf 100066162573463) (lf 100066162573463)) (node (lf 7583686673) (lf 3244411) (lf 7583686673) (lf 7583686673)) (lf 43435877294091) (lf 15503777959))))) (node (node (node (node (node (lf 90117) (lf 66527500755017) (lf 90117) (lf 90117)) (node (lf 31337759301653) (lf 141303956250849) (lf 31337759301653) (lf 31337759301653)) (node (lf 7583834157) (lf 3391869) (lf 7583834157) (lf 7583834157)) (lf 13893214411)) (node (node (lf 40133852274697) (lf 69826438291535) (lf 40133852274697) (lf 40133852274697)) (node (lf 8117288054694580748428) (lf 3408153) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 66524279119913) (lf 8781650092566125265038)) (node (node (lf 81000834017446539126980612) (lf 69826975031351) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88521223381137) (lf 3506491) (lf 88521223381137) (lf 88521223381137)) (lf 1564735) (lf 136904298930329)) (node (node (lf 9346855575561) (lf 1153060609606975708) (lf 9346855575561) (lf 9346855575561)) (node (lf 92919873962120) (lf 3473761) (lf 92919873962120) (lf 92919873962120)) (lf 11953940561512800755716) (lf 12987084341976450695256))) (node (node (node (lf 4630683653) (lf 1925227) (lf 4630683653) (lf 4630683653)) (node (lf 119307280507029) (lf 3285391) (lf 119307280507029) (lf 119307280507029)) (node (lf 12483739828) (lf 1294366) (lf 12483739828) (lf 12483739828)) (lf 59928551710733)) (node (node (lf 110512261111941) (lf 140203773485231) (lf 110512261111941) (lf 110512261111941)) (node (lf 86441664369572614550798350) (lf 3359007) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115288703129) (lf 123709085556881)) (node (node (lf 112710479093893) (lf 66528306077753) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351717) (lf 3342661) (lf 1351717) (lf 1351717)) (lf 96114251527134608856891438) (lf 1126021967398912154)) (node (node (lf 936836693155233932) (lf 141304358756543) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 129204227498123) (lf 3539303) (lf 129204227498123) (lf 129204227498123)) (lf 56629748359175) (lf 9445746397716005191888))) (node (node (node (lf 4764803079) (lf 1126030764498567338) (lf 4764803079) (lf 4764803079)) (node (lf 32437539397643) (lf 3424519) (lf 32437539397643) (lf 32437539397643)) (lf 1499191) (lf 990906280989720716)) (node (node (lf 5033517067) (lf 16175186128) (lf 5033517067) (lf 5033517067)) (node (lf 8191210140077751713934) (lf 3309867) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8254873643) (lf 7852433477)) (node (node (lf 43432789811215) (lf 1121531563521802424) (lf 43432789811215) (lf 43432789811215)) (node (lf 125905692565637) (lf 3440973) (lf 125905692565637) (lf 125905692565637)) (lf 140200551833759) (lf 15101304989)) (node (node (lf 10182981059645284720644) (lf 70927023808625) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4228243471) (lf 3457393) (lf 4228243471) (lf 4228243471)) (lf 57730333745223) (lf 7852597349))) (node (node (node (lf 13356032135) (lf 68726792233005) (lf 13356032135) (lf 13356032135)) (node (lf 18143888187405) (lf 3457297) (lf 18143888187405) (lf 18143888187405)) (lf 16577454263) (lf 12322920488879339913230)) (node (node (lf 42332338626571) (lf 13724936101521842143284) (lf 42332338626571) (lf 42332338626571)) (node (lf 53328528777233) (lf 3277107) (lf 53328528777233) (lf 53328528777233)) (lf 16980074653) (lf 66526426882121)) (node (node (lf 113809185431687) (lf 2072701) (lf 113809185431687) (lf 113809185431687)) (node (lf 100616656707719) (lf 3424597) (lf 100616656707719) (lf 100616656707719)) (lf 106115691389089) (lf 69825364418639)) (node (node (lf 47830836371463) (lf 141304359002361) (lf 47830836371463) (lf 47830836371463)) (node (lf 1071961176664260750) (lf 3375481) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 114912455598217) (lf 7047274535)))) (node (node (node (node (lf 1138821) (lf 62129454227529) (lf 1138821) (lf 1138821)) (node (lf 48932092846103) (lf 9482770506747171700960) (lf 48932092846103) (lf 48932092846103)) (node (lf 7583637521) (lf 3506557) (lf 7583637521) (lf 7583637521)) (lf 13758980235)) (node (node (lf 79791760605869319544422404) (lf 110621361578709332567834670) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34636696870935) (lf 3522841) (lf 34636696870935) (lf 34636696870935)) (lf 66524816023577) (lf 132505178595533)) (node (node (lf 95117487743115) (lf 140204444672183) (lf 95117487743115) (lf 95117487743115)) (node (lf 123705863938193) (lf 3375425) (lf 123705863938193) (lf 123705863938193)) (lf 35738356211759) (lf 136354476007576)) (node (node (lf 10035172900632860393480) (lf 69827243728959) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1400875) (lf 3162467) (lf 1400875) (lf 1400875)) (lf 112713432342661) (lf 12987084341976450662432))) (node (node (node (lf 11074084997) (lf 7315742763) (lf 11074084997) (lf 11074084997)) (node (lf 119307817394325) (lf 3350935) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557072917) (lf 1572928) (lf 3557072917) (lf 3557072917)) (lf 59929625468941)) (node (node (lf 110512261243017) (lf 131407143362735) (lf 110512261243017) (lf 110512261243017)) (node (lf 122606352326799) (lf 3490079) (lf 122606352326799) (lf 122606352326799)) (lf 136901614280857) (lf 132505178546321)) (node (node (lf 7526974222789667537028) (lf 113643749955258445950943288) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 55528894275589) (lf 3342663) (lf 55528894275589) (lf 55528894275589)) (lf 140200686117051) (lf 53332555767837)) (node (node (lf 15944596496389) (lf 140204310257855) (lf 15944596496389) (lf 15944596496389)) (node (lf 1053944578930204810) (lf 3391851) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 12027736546106405347334) (lf 9445746397715736690848))) (node (node (node (lf 4764917767) (lf 68726792478797) (lf 4764917767) (lf 4764917767)) (node (lf 1270046982769172490) (lf 3522827) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 7986421815) (lf 43435743043599)) (node (node (lf 11476770955) (lf 2007157) (lf 11476770955) (lf 11476770955)) (node (lf 35736342749213) (lf 3359023) (lf 35736342749213) (lf 35736342749213)) (lf 1532075) (lf 6376071255)) (node (node (lf 25840603750407) (lf 69827377979499) (lf 25840603750407) (lf 25840603750407)) (node (lf 1368103) (lf 3408207) (lf 1368103) (lf 1368103)) (lf 9371810785588751548574) (lf 139103322218701)) (node (node (lf 99516071190661) (lf 70927023743041) (lf 99516071190661) (lf 99516071190661)) (node (lf 91277957943849737030778894) (lf 3178869) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 57729259970569) (lf 7315693637))) (node (node (node (lf 22541129293831) (lf 69826572574827) (lf 22541129293831) (lf 22541129293831)) (node (lf 10478164982626875818004) (lf 3195157) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 9076653869361651826838) (lf 131405666967751)) (node (node (lf 15944059559941) (lf 139104664461493) (lf 15944059559941) (lf 15944059559941)) (node (lf 53330676293657) (lf 3424565) (lf 53330676293657) (lf 53330676293657)) (lf 12953428125) (lf 66526963769429)) (node (node (lf 96217938911371) (lf 68727329366109) (lf 96217938911371) (lf 96217938911371)) (node (lf 1384489) (lf 3359063) (lf 1384489) (lf 1384489)) (lf 17248559265) (lf 15101321423)) (node (node (lf 10256777044238889312262) (lf 141304358969585) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3154485265) (lf 3473785) (lf 3154485265) (lf 3154485265)) (lf 7969930299079227113608) (lf 6912794663)))) (node (node (node (node (lf 872488965) (lf 57731139051561) (lf 872488965) (lf 872488965)) (node (lf 48929945329673) (lf 9482761497348356702400) (lf 48929945329673) (lf 48929945329673)) (node (lf 11216124825265393434640) (lf 3408255) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 15772246155)) (node (node (lf 92919001325703) (lf 132507192090799) (lf 92919001325703) (lf 92919001325703)) (node (lf 52231030431771) (lf 3293467) (lf 52231030431771) (lf 52231030431771)) (lf 94300641405253634983526424) (lf 114912858284177)) (node (node (lf 112711552835723) (lf 136356019617974) (lf 112711552835723) (lf 112711552835723)) (node (lf 123708011454617) (lf 3506497) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956079) (lf 2056413)) (node (node (lf 114908697059465) (lf 115457138711704186634747998) (lf 114908697059465) (lf 114908697059465)) (node (lf 10994736881380318609451) (lf 3309923) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125357748953220) (lf 141302345490641))) (node (node (node (lf 13221601413) (lf 8255266859) (lf 13221601413) (lf 13221601413)) (node (lf 7969714099905612644488) (lf 3449251) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416622757) (lf 1835104) (lf 12416622757) (lf 12416622757)) (lf 12249124504285601153036)) (node (node (lf 1006739467) (lf 1974385) (lf 1006739467) (lf 1006739467)) (node (lf 122606218076303) (lf 3309861) (lf 122606218076303) (lf 122606218076303)) (lf 136901614182553) (lf 8855446076609772716176)) (node (node (lf 1171471) (lf 136905775554777) (lf 1171471) (lf 1171471)) (node (lf 10773348927599102173188) (lf 3457353) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 106115691307167) (lf 68725718556749)) (node (node (lf 46730922074117) (lf 9445881521099197104318) (lf 46730922074117) (lf 46730922074117)) (node (lf 59926403915789) (lf 3162479) (lf 59926403915789) (lf 59926403915789)) (lf 113812943986823) (lf 876647))) (node (node (node (lf 10134560903) (lf 62129722662989) (lf 10134560903) (lf 10134560903)) (node (lf 102815008776331) (lf 3260685) (lf 102815008776331) (lf 102815008776331)) (lf 7986405399) (lf 61029271330887)) (node (node (lf 13624270987) (lf 66528306045013) (lf 13624270987) (lf 13624270987)) (node (lf 53328528793625) (lf 3211569) (lf 53328528793625) (lf 53328528793625)) (lf 12819325083) (lf 7986667591)) (node (node (lf 81604190059559036492267526) (lf 1702428837122228282) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 56628540137479) (lf 3539279) (lf 56628540137479) (lf 56628540137479)) (lf 35738356228129) (lf 1135030266232406172)) (node (node (lf 1237015) (lf 70926889590849) (lf 1237015) (lf 1237015)) (node (lf 131404458746027) (lf 3309941) (lf 131404458746027) (lf 131404458746027)) (lf 12101532526851584983048) (lf 16443547845))) (node (node (node (lf 40134925950983) (lf 62129856897103) (lf 40134925950983) (lf 40134925950983)) (node (lf 10537361557) (lf 3326229) (lf 10537361557) (lf 10537361557)) (lf 66524816023607) (lf 131405532717199)) (node (node (lf 42333143965709) (lf 69827109511271) (lf 42333143965709) (lf 42333143965709)) (node (lf 106113677910173) (lf 3506487) (lf 106113677910173) (lf 106113677910173)) (lf 16980025517) (lf 66526426865689)) (node (node (lf 113810124955783) (lf 14020102025499227553884) (lf 113810124955783) (lf 113810124955783)) (node (lf 7046766601) (lf 3539287) (lf 7046766601) (lf 7046766601)) (lf 46734412161093) (lf 123710025097375)) (node (node (lf 100615582834823) (lf 141304358904001) (lf 100615582834823) (lf 100615582834823)) (node (lf 7583686697) (lf 3187075) (lf 7583686697) (lf 7583686697)) (lf 972891882211803272) (lf 16040911015)))) (node (node (node (node (lf 1409392645) (lf 66527500509225) (lf 1409392645) (lf 1409392645)) (node (lf 84628054144109948558278664) (lf 3219847) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 168229171806260) (lf 3539327) (lf 168229171806260) (lf 168229171806260)) (lf 59928551710789)) (node (node (lf 92918464454789) (lf 140203907735759) (lf 92918464454789) (lf 92918464454789)) (node (lf 52231030431759) (lf 3440925) (lf 52231030431759) (lf 52231030431759)) (lf 101717107875993) (lf 123709085556937)) (node (node (lf 95118293082253) (lf 66528440393785) (lf 95118293082253) (lf 95118293082253)) (node (lf 8265006124671624773784) (lf 3195205) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 69823216705567) (lf 1826971)) (node (node (lf 114909770817673) (lf 115457138711701987074490430) (lf 114909770817673) (lf 114909770817673)) (node (lf 102816082665643) (lf 3506533) (lf 102816082665643) (lf 102816082665643)) (lf 56630151028807) (lf 141302345474209))) (node (node (node (lf 1105927) (lf 16040943819) (lf 1105927) (lf 1105927)) (node (lf 7969822190145161560200) (lf 3522821) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 2007221) (lf 2080894) (lf 2007221) (lf 2007221)) (lf 8117504253868195217548)) (node (node (lf 1812062219) (lf 8657969257) (lf 1812062219) (lf 1812062219)) (node (lf 8191075032088930599054) (lf 3326247) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1531963) (lf 5973385237)) (node (node (lf 17043571204103) (lf 136905641107641) (lf 17043571204103) (lf 17043571204103)) (node (lf 125905692598437) (lf 3293515) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866543) (lf 12839366271999003951132)) (node (node (lf 46732801187861) (lf 70927023841401) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234445) (lf 3285391) (lf 11611234445) (lf 11611234445)) (lf 126457663250566) (lf 1925351))) (node (node (node (lf 11208351879) (lf 62129722466349) (lf 11208351879) (lf 11208351879)) (node (lf 1286173) (lf 3293455) (lf 1286173) (lf 1286173)) (lf 12416639127) (lf 12322920488879339946054)) (node (node (lf 7453250302387237781643) (lf 68727329300533) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 18143888220177) (lf 3326257) (lf 18143888220177) (lf 18143888220177)) (lf 12953542813) (lf 1777753)) (node (node (lf 96216999387275) (lf 140204713140411) (lf 96216999387275) (lf 96216999387275)) (node (lf 10847144912193109417990) (lf 3277139) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 8657575993) (lf 53332690001951)) (node (node (lf 30238247673863) (lf 70926621089889) (lf 30238247673863) (lf 30238247673863)) (node (lf 131403384938639) (lf 3252619) (lf 131403384938639) (lf 131403384938639)) (lf 119310502125765) (lf 1892455))) (node (node (node (lf 22541666164741) (lf 62129856700463) (lf 22541666164741) (lf 22541666164741)) (node (lf 10805813389) (lf 3277079) (lf 10805813389) (lf 10805813389)) (lf 35737953542185) (lf 8781650092566125297862)) (node (node (lf 42334217674757) (lf 66528440279095) (lf 42334217674757) (lf 42334217674757)) (node (lf 123705863954585) (lf 3277113) (lf 123705863954585) (lf 123705863954585)) (lf 1135012671697354908) (lf 66526426767385)) (node (node (lf 7600770206283894702214) (lf 16980599029) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716168335497) (lf 3318163) (lf 101716168335497) (lf 101716168335497)) (lf 46734143692805) (lf 17114587295)) (node (node (lf 100065759912070) (lf 141304224751809) (lf 100065759912070) (lf 100065759912070)) (node (lf 4362444841) (lf 3277179) (lf 4362444841) (lf 4362444841)) (lf 58829040082955) (lf 1108016365720617126))))) (node (node (node (node (node (lf 90119) (lf 66527500754985) (lf 90119) (lf 90119)) (node (lf 48929945346069) (lf 141303956250817) (lf 48929945346069) (lf 48929945346069)) (node (lf 7583670289) (lf 3416479) (lf 7583670289) (lf 7583670289)) (lf 129206509478091)) (node (node (lf 40134926016521) (lf 69826438291503) (lf 40134926016521) (lf 40134926016521)) (node (lf 1302559) (lf 3424537) (lf 1302559) (lf 1302559)) (lf 66524279119897) (lf 8781650092016033906830)) (node (node (lf 81000834017453136196747268) (lf 13798705064517816729654) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 106113677893785) (lf 3211583) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244527) (lf 136903761928345)) (node (node (lf 1140973581) (lf 2089087) (lf 1140973581) (lf 1140973581)) (node (lf 828755251310133384) (lf 3490145) (lf 828755251310133384) (lf 828755251310133384)) (lf 11953940565910847266820) (lf 12986944728738600517664))) (node (node (node (lf 78582687194285503361908741) (lf 7449976939) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 119307817394327) (lf 3293443) (lf 119307817394327) (lf 119307817394327)) (node (lf 1482805) (lf 1376296) (lf 1482805) (lf 1482805)) (lf 59929625468997)) (node (node (lf 92919001391241) (lf 131407411798191) (lf 92919001391241) (lf 92919001391241)) (node (lf 86441664369572614550765582) (lf 3408159) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 136902151184565) (lf 132505178579089)) (node (node (lf 112711552835717) (lf 66528305946681) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741763391493) (lf 3211591) (lf 24741763391493) (lf 24741763391493)) (lf 96114251522628260181950494) (lf 1810525)) (node (node (lf 936836693155233928) (lf 140204578889967) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 102816082649227) (lf 3178857) (lf 102816082649227) (lf 102816082649227)) (lf 56630687948871) (lf 8302034753247350751392))) (node (node (node (lf 1543626759) (lf 68727060930667) (lf 1543626759) (lf 1543626759)) (node (lf 10404224882845128286218) (lf 3522823) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 4228325431) (lf 1695823)) (node (node (lf 80396297311661228071944203) (lf 140753663541456) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1318945) (lf 3326251) (lf 1318945) (lf 1318945)) (lf 8254873627) (lf 5704818709)) (node (node (lf 43433863553039) (lf 1153058410315055288) (lf 43433863553039) (lf 43433863553039)) (node (lf 810742502202318980) (lf 3457357) (lf 810742502202318980) (lf 810742502202318980)) (lf 140200551768223) (lf 16980353229)) (node (node (lf 10182981059645553156100) (lf 70927023808609) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 7449600047) (lf 3482023) (lf 7449600047) (lf 7449600047)) (lf 57729259986953) (lf 7047258181))) (node (node (node (lf 7305658333200028598407) (lf 110016824881924623630630956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 51129237020685) (lf 3490065) (lf 51129237020685) (lf 51129237020685)) (lf 12282290327) (lf 100949364644899552838074382)) (node (node (lf 24740957888523) (lf 139104933028069) (lf 24740957888523) (lf 24740957888523)) (node (lf 53330676293661) (lf 3309875) (lf 53330676293661) (lf 53330676293661)) (lf 12953493677) (lf 48934106505241)) (node (node (lf 96217938927759) (lf 68727732084845) (lf 96217938927759) (lf 96217938927759)) (node (lf 127005875314855) (lf 3473749) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744801) (lf 52232641437727)) (node (node (lf 47832447049751) (lf 141304359002353) (lf 47832447049751) (lf 47832447049751)) (node (lf 1071961176664227982) (lf 3408249) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 119310502109321) (lf 7986864231)))) (node (node (node (node (lf 1138823) (lf 62129454227497) (lf 1138823) (lf 1138823)) (node (lf 31338296188949) (lf 9482770506747171700928) (lf 31338296188949) (lf 31338296188949)) (node (lf 7583834129) (lf 3539325) (lf 7583834129) (lf 7583834129)) (lf 129206375243915)) (node (node (lf 84122371432583) (lf 110621361574202983892762670) (lf 84122371432583) (lf 84122371432583)) (node (lf 52228882915351) (lf 3162395) (lf 52228882915351) (lf 52228882915351)) (lf 66524279021593) (lf 114912858316945)) (node (node (lf 112709673787531) (lf 136905775440055) (lf 112709673787531) (lf 112709673787531)) (node (lf 123708011454621) (lf 3408193) (lf 123708011454621) (lf 123708011454621)) (lf 35738356211743) (lf 136354006106264)) (node (node (lf 88520417992845) (lf 69827243663423) (lf 88520417992845) (lf 88520417992845)) (node (lf 32438747504683) (lf 3195235) (lf 32438747504683) (lf 32438747504683)) (lf 125907571875973) (lf 12987084341976316444704))) (node (node (node (lf 13221568645) (lf 8255299691) (lf 13221568645) (lf 13221568645)) (node (lf 119307817394313) (lf 3391749) (lf 119307817394313) (lf 119307817394313)) (node (lf 7852171285) (lf 1638472) (lf 7852171285) (lf 7852171285)) (lf 12249124504285601153092)) (node (node (lf 7379382255801213173892) (lf 140203773255855) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 122608365609119) (lf 3522847) (lf 122608365609119) (lf 122608365609119)) (lf 106115288604825) (lf 132506252353681)) (node (node (lf 7527046286980976582794) (lf 113643749955258445950812216) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10773132750418941878276) (lf 3375433) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 106115691372719) (lf 68725987057741)) (node (node (lf 29139004497941) (lf 9445881521099734106334) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944579064422538) (lf 3457387) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 12027736550504451858438) (lf 9445746396616225063072))) (node (node (node (lf 4765048839) (lf 68726792478765) (lf 4765048839) (lf 4765048839)) (node (lf 87421711769739) (lf 3178765) (lf 87421711769739) (lf 87421711769739)) (lf 4228309015) (lf 61029271330891)) (node (node (lf 13624254603) (lf 68727597867109) (lf 13624254603) (lf 13624254603)) (node (lf 53328528793629) (lf 3506479) (lf 53328528793629) (lf 53328528793629)) (lf 1532059) (lf 7986683991)) (node (node (lf 43432789794823) (lf 69827377979451) (lf 43432789794823) (lf 43432789794823)) (node (lf 25841275035655) (lf 3440975) (lf 25841275035655) (lf 25841275035655)) (lf 9371806279240076607646) (lf 123709890863261)) (node (node (lf 98966516727957) (lf 70927023611969) (lf 98966516727957) (lf 98966516727957)) (node (lf 105015105904807) (lf 3195253) (lf 105015105904807) (lf 105015105904807)) (lf 57730333745161) (lf 7852564549))) (node (node (node (lf 40133315338247) (lf 62129856929871) (lf 40133315338247) (lf 40133315338247)) (node (lf 10478164982626875817996) (lf 3227925) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1515577) (lf 131406606508239)) (node (node (lf 24740152582149) (lf 138555110105268) (lf 24740152582149) (lf 24740152582149)) (node (lf 53330676293649) (lf 3506485) (lf 53330676293649) (lf 53330676293649)) (lf 16980123821) (lf 53332287332377)) (node (node (lf 113810124955787) (lf 114852675792889672658419804) (lf 113810124955787) (lf 113810124955787)) (node (lf 57727112241161) (lf 3408215) (lf 57727112241161) (lf 57727112241161)) (lf 141300197695649) (lf 17114603743)) (node (node (lf 10256777044239291965446) (lf 141304358969569) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 7583686701) (lf 3506553) (lf 7583686701) (lf 7583686701)) (lf 936859236700815496) (lf 108203214782563847118569510)))) (node (node (node (node (lf 1409359877) (lf 66528037642313) (lf 1409359877) (lf 1409359877)) (node (lf 48932092846101) (lf 3162371) (lf 48932092846101) (lf 48932092846101)) (node (lf 450613) (lf 3441023) (lf 450613) (lf 450613)) (lf 1053955576194228362)) (node (node (lf 110511187370119) (lf 140203907735783) (lf 110511187370119) (lf 110511187370119)) (node (lf 34636696838159) (lf 3326235) (lf 34636696838159) (lf 34636696838159)) (lf 106115288719529) (lf 132506252353743)) (node (node (lf 86321394720901) (lf 139654554501302) (lf 86321394720901) (lf 86321394720901)) (node (lf 123708011454609) (lf 3522881) (lf 123708011454609) (lf 123708011454609)) (lf 69823350956063) (lf 1810587)) (node (node (lf 114909770817679) (lf 115457138711704186634747966) (lf 114909770817679) (lf 114909770817679)) (node (lf 10994736874783114616842) (lf 3342691) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 125358017388676) (lf 123710025113761))) (node (node (node (lf 11074183301) (lf 7181262891) (lf 11074183301) (lf 11074183301)) (node (lf 7969822190145161576596) (lf 3457285) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16443187381) (lf 1966192) (lf 16443187381) (lf 16443187381)) (lf 12249124504285601103884)) (node (node (lf 1812045835) (lf 7584211053) (lf 1812045835) (lf 1812045835)) (node (lf 105014031999119) (lf 3326245) (lf 105014031999119) (lf 105014031999119)) (lf 7084382990303170461848) (lf 712789)) (node (node (lf 17043571204107) (lf 136905775325369) (lf 17043571204107) (lf 17043571204107)) (node (lf 10773348927599370608644) (lf 3539273) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 140200686117039) (lf 51132995575837)) (node (node (lf 46732801155093) (lf 9445881518900173848766) (lf 46732801155093) (lf 46732801155093)) (node (lf 11068532857727317475340) (lf 3211631) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 127007083520135) (lf 194620672491620))) (node (node (node (lf 11208302727) (lf 62129722662957) (lf 11208302727) (lf 11208302727)) (node (lf 10671579275) (lf 3293453) (lf 10671579275) (lf 10671579275)) (lf 93696104730989123407757334) (lf 52232104501263)) (node (node (lf 11476885643) (lf 66528306044981) (lf 11476885643) (lf 11476885643)) (node (lf 35736342749201) (lf 3244337) (lf 35736342749201) (lf 35736342749201)) (lf 12550758555) (lf 5839052823)) (node (node (lf 81605370723237347941498886) (lf 1702429936633856058) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 10846928735012546469894) (lf 3162451) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 70922862583865) (lf 1826911)) (node (node (lf 17044108140551) (lf 70926889525345) (lf 17044108140551) (lf 17044108140551)) (node (lf 131403384971407) (lf 3342709) (lf 131403384971407) (lf 131403384971407)) (lf 12101532535098123534344) (lf 16443547813))) (node (node (node (lf 13745036271621) (lf 62129856897071) (lf 13745036271621) (lf 13745036271621)) (node (lf 10537361549) (lf 3162391) (lf 10537361549) (lf 10537361549)) (lf 31339772715033) (lf 131406606491847)) (node (node (lf 42334217707533) (lf 69827109511255) (lf 42334217707533) (lf 42334217707533)) (node (lf 123705863954589) (lf 3522871) (lf 123705863954589) (lf 123705863954589)) (lf 16980025501) (lf 66526963769417)) (node (node (lf 113811198697607) (lf 14020088513050675347548) (lf 113811198697607) (lf 113811198697607)) (node (lf 89464347826474012186542088) (lf 3211609) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55530505183301) (lf 140202833862815)) (node (node (lf 100615985488007) (lf 141304358772929) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362461201) (lf 3195259) (lf 4362461201) (lf 4362461201)) (lf 1663051) (lf 16577781959)))) (node (node (node (node (lf 2483134469) (lf 108807751488355205487820840) (lf 2483134469) (lf 2483134469)) (node (lf 84628054252200188107210772) (lf 3227907) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1499317) (lf 1179664) (lf 1499317) (lf 1499317)) (lf 42336231399437)) (node (node (lf 110510650499205) (lf 140203907735727) (lf 110510650499205) (lf 110510650499205)) (node (lf 86440483642843358226989070) (lf 3473693) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 136901614297257) (lf 132505178579145)) (node (node (lf 112710479126669) (lf 66528440295481) (lf 112710479126669) (lf 112710479126669)) (node (lf 8265006124671624773776) (lf 3227973) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216672815) (lf 2056395)) (node (node (lf 720655664502898824) (lf 115457101795695841518534718) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 96218878664843) (lf 3359079) (lf 96218878664843) (lf 96218878664843)) (lf 43435608825863) (lf 141302345441489))) (node (node (node (lf 1006706695) (lf 16040943787) (lf 1006706695) (lf 1006706695)) (node (lf 1269787) (lf 3547567) (lf 1269787) (lf 1269787)) (lf 12148056213) (lf 936861435992506508)) (node (node (lf 5033287691) (lf 13577380161132323242088) (lf 5033287691) (lf 5033287691)) (node (lf 8191210140627843104918) (lf 3522857) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341787) (lf 6241820741)) (node (node (lf 25839664226311) (lf 141303956054201) (lf 25839664226311) (lf 25839664226311)) (node (lf 99517145063557) (lf 3342667) (lf 99517145063557) (lf 99517145063557)) (lf 140200551866527) (lf 12839492372788570325020)) (node (node (lf 10182836931263069331460) (lf 70927023841393) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11611185293) (lf 3375473) (lf 11611185293) (lf 11611185293)) (lf 1646665) (lf 15705358564))) (node (node (node (lf 13355835527) (lf 68726792429645) (lf 13355835527) (lf 13355835527)) (node (lf 15944730714125) (lf 3375377) (lf 15944730714125) (lf 15944730714125)) (lf 16577405111) (lf 12322848423038629232654)) (node (node (lf 1155085) (lf 68727329169461) (lf 1155085) (lf 1155085)) (node (lf 35736342732825) (lf 3162419) (lf 35736342732825) (lf 35736342732825)) (lf 16980123835) (lf 53332287348809)) (node (node (lf 113809185431691) (lf 17114816747) (lf 113809185431691) (lf 113809185431691)) (node (lf 100617059377319) (lf 3293523) (lf 100617059377319) (lf 100617059377319)) (lf 11806492703664705568800) (lf 69825498701903)) (node (node (lf 47830433718279) (lf 70926621089857) (lf 47830433718279) (lf 47830433718279)) (node (lf 855780147877691534) (lf 3277175) (lf 855780147877691534) (lf 855780147877691534)) (lf 110514274869385) (lf 7449944167))) (node (node (node (lf 40133852209157) (lf 69826438324303) (lf 40133852209157) (lf 40133852209157)) (node (lf 14832378013) (lf 3293463) (lf 14832378013) (lf 14832378013)) (lf 35737953542169) (lf 8191291231262545068174)) (node (node (lf 42334217805837) (lf 66528440148023) (lf 42334217805837) (lf 42334217805837)) (node (lf 106113677910161) (lf 3326265) (lf 106113677910161) (lf 106113677910161)) (lf 1135012671697289372) (lf 103972048106303450790821912)) (node (node (lf 7600842263877932630150) (lf 16980599005) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716168319113) (lf 3375457) (lf 101716168319113) (lf 101716168319113)) (lf 46734412128261) (lf 140202699514015)) (node (node (lf 100066162565254) (lf 141304224686305) (lf 100066162565254) (lf 100066162565254)) (node (lf 3020234769) (lf 3309947) (lf 3020234769) (lf 3020234769)) (lf 58829174300683) (lf 66528037642343))))) (node (node (node (node (node (lf 141837671120900) (lf 57731273269289) (lf 141837671120900) (lf 141837671120900)) (node (lf 31337759301641) (lf 141303956119745) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362412049) (lf 3441021) (lf 4362412049) (lf 4362412049)) (lf 113813212455051)) (node (node (lf 40134926082057) (lf 61029808201775) (lf 40134926082057) (lf 40134926082057)) (node (lf 52229017165851) (lf 3473689) (lf 52229017165851) (lf 52229017165851)) (lf 35737953443865) (lf 114912858317001)) (node (node (lf 81000834017453136398098436) (lf 13798732086115580952630) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 123705863938201) (lf 3277119) (lf 123705863938201) (lf 123705863938201)) (lf 35738356244511) (lf 136354476007624)) (node (node (lf 1140973577) (lf 69827243729007) (lf 1140973577) (lf 1140973577)) (node (lf 101166412513416) (lf 3514795) (lf 101166412513416) (lf 101166412513416)) (lf 11953940565911115702276) (lf 106390194929471084095537184))) (node (node (node (lf 9463472261) (lf 8255283307) (lf 9463472261) (lf 9463472261)) (node (lf 119307280507017) (lf 3318163) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825639445) (lf 1409068) (lf 3825639445) (lf 3825639445)) (lf 51132458639373)) (node (node (lf 110511187435657) (lf 140203773452495) (lf 110511187435657) (lf 110511187435657)) (node (lf 86441664369572064459407374) (lf 3440927) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 101716973658265) (lf 132506252353737)) (node (node (lf 112711552966797) (lf 66527500640313) (lf 112711552966797) (lf 112711552966797)) (node (lf 55528894308389) (lf 3260743) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405487) (lf 53332555767885)) (node (node (lf 936836693155217544) (lf 140204310388959) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 129205167055019) (lf 3211625) (lf 129205167055019) (lf 129205167055019)) (lf 47834057990151) (lf 9445746397716005191840))) (node (node (node (lf 4764852231) (lf 62129722712141) (lf 4764852231) (lf 4764852231)) (node (lf 1270031589472165898) (lf 3178761) (lf 1270031589472165898) (lf 1270031589472165898)) (lf 3825655847) (lf 52232104534087)) (node (node (lf 9597722763) (lf 140753663541456) (lf 9597722763) (lf 9597722763)) (node (lf 18144022470681) (lf 3391789) (lf 18144022470681) (lf 18144022470681)) (lf 11585104751532957843482) (lf 7852433429)) (node (node (lf 43432789794827) (lf 1153058410180837560) (lf 43432789794827) (lf 43432789794827)) (node (lf 1026919682362613892) (lf 3539277) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 7084410014100092207262) (lf 14832738461)) (node (node (lf 86321931657349) (lf 70927023808577) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449468943) (lf 3506545) (lf 7449468943) (lf 7449468943)) (lf 57730333745221) (lf 7047258149))) (node (node (node (lf 1122313) (lf 110016382146554406048989228) (lf 1122313) (lf 1122313)) (node (lf 10477894764999764770828) (lf 3522833) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 16577388711) (lf 122609573945547)) (node (node (lf 42333143932939) (lf 139104933028021) (lf 42333143932939) (lf 42333143932939)) (node (lf 35736342700049) (lf 3326259) (lf 35736342700049) (lf 35736342700049)) (lf 12953493661) (lf 66526426882073)) (node (node (lf 113810124972175) (lf 68727732084829) (lf 113810124972175) (lf 113810124972175)) (node (lf 1035927981128999046) (lf 3490133) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 12953526433) (lf 69825364418591)) (node (node (lf 47832446984199) (lf 141304359002337) (lf 47832446984199) (lf 47832446984199)) (node (lf 3154485289) (lf 3424633) (lf 3154485289) (lf 3154485289)) (lf 119311039013001) (lf 7449927751)))) (node (node (node (node (lf 9262121092) (lf 66527500738633) (lf 9262121092) (lf 9262121092)) (node (lf 48930482233365) (lf 9482770506747171569856) (lf 48930482233365) (lf 48930482233365)) (node (lf 11215908652483279650832) (lf 3359103) (lf 11215908652483279650832) (lf 11215908652483279650832)) (lf 15772278987)) (node (node (lf 92918464454791) (lf 140203907735787) (lf 92918464454791) (lf 92918464454791)) (node (lf 34636696870927) (lf 3244315) (lf 34636696870927) (lf 34636696870927)) (lf 94298575369917379513745432) (lf 123709085573321)) (node (node (lf 95118293049483) (lf 140204310323383) (lf 95118293049483) (lf 95118293049483)) (node (lf 106113677861009) (lf 3440961) (lf 106113677861009) (lf 106113677861009)) (lf 69823350956087) (lf 1827037)) (node (node (lf 114908697059469) (lf 69827243532351) (lf 114908697059469) (lf 114908697059469)) (node (lf 32438613270539) (lf 3228003) (lf 32438613270539) (lf 32438613270539)) (lf 125907840311429) (lf 123710025212121))) (node (node (node (lf 10000375941) (lf 7449960523) (lf 10000375941) (lf 10000375941)) (node (lf 119309428072601) (lf 3416479) (lf 119309428072601) (lf 119309428072601)) (node (lf 11363716797751741415444) (lf 1671244) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 12249052438445024641036)) (node (node (lf 7379454317793297612932) (lf 9372026984762366017742) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 87421577519247) (lf 3178789) (lf 87421577519247) (lf 87421577519247)) (lf 136902151184553) (lf 8855446076609906966728)) (node (node (lf 7527046286980775231620) (lf 113643749955258445145505848) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10773348927599370633253) (lf 3408201) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 106115691372703) (lf 53332555702301)) (node (node (lf 46731190542357) (lf 9445881521099734106302) (lf 46731190542357) (lf 46731190542357)) (node (lf 1417261) (lf 3244397) (lf 1417261) (lf 1417261)) (lf 12027736550504854511622) (lf 843877))) (node (node (node (lf 79187223900077411688054791) (lf 59930564993069) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 102815008792731) (lf 3195149) (lf 102815008792731) (lf 102815008792731)) (lf 7986470967) (lf 52232104534031)) (node (node (lf 10403045515) (lf 68727597867093) (lf 10403045515) (lf 10403045515)) (node (lf 18144022437905) (lf 3522863) (lf 18144022437905) (lf 18144022437905)) (lf 2056379) (lf 5973401623)) (node (node (lf 43433863536647) (lf 68727732002875) (lf 43433863536647) (lf 43433863536647)) (node (lf 56628540153895) (lf 3457359) (lf 56628540153895) (lf 56628540153895)) (lf 1581121) (lf 139103322218653)) (node (node (lf 98966248267908) (lf 70926889590897) (lf 98966248267908) (lf 98966248267908)) (node (lf 96218744414351) (lf 3228021) (lf 96218744414351) (lf 96218744414351)) (lf 12101532535098123534404) (lf 6778560549))) (node (node (node (lf 22541666164743) (lf 62129856929839) (lf 22541666164743) (lf 22541666164743)) (node (lf 10478164980977407000588) (lf 3277077) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 35737953558569) (lf 131405532717255)) (node (node (lf 42332338626565) (lf 138554908639412) (lf 42332338626565) (lf 42332338626565)) (node (lf 88521357631641) (lf 3522869) (lf 88521357631641) (lf 88521357631641)) (lf 16980123805) (lf 66526426865737)) (node (node (lf 113811198697611) (lf 14020102025499227619436) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825541129) (lf 3424599) (lf 3825541129) (lf 3825541129)) (lf 1153027620231119008) (lf 15101321375)) (node (node (lf 87421443301511) (lf 141304358969537) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362461225) (lf 3539321) (lf 4362461225) (lf 4362461225)) (lf 972888033719779464) (lf 16577847527)))) (node (node (node (node (lf 2483101701) (lf 66528037642281) (lf 2483101701) (lf 2483101701)) (node (lf 48932092846089) (lf 3187075) (lf 48932092846089) (lf 48932092846089)) (node (lf 483381) (lf 3473791) (lf 483381) (lf 483381)) (lf 1679437)) (node (node (lf 110512261111943) (lf 132507192058063) (lf 110512261111943) (lf 110512261111943)) (node (lf 52228882882575) (lf 3375389) (lf 52228882882575) (lf 52228882882575)) (lf 106115288719513) (lf 123709085573265)) (node (node (lf 95117487743109) (lf 2039929) (lf 95117487743109) (lf 95117487743109)) (node (lf 7084274890716363292816) (lf 3547567) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 34638576082975) (lf 1827019)) (node (node (lf 88520417976457) (lf 115457138711704186634616894) (lf 88520417976457) (lf 88520417976457)) (node (lf 10994736881380184383498) (lf 3391845) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 1630279) (lf 123709890961617))) (node (node (node (lf 13221798021) (lf 109412288176133265261412394) (lf 13221798021) (lf 13221798021)) (node (lf 7969822186296669536392) (lf 3482023) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482917) (lf 2031736) (lf 1482917) (lf 1482917)) (lf 121510062301325)) (node (node (lf 2885787659) (lf 7584211049) (lf 2885787659) (lf 2885787659)) (node (lf 122608365592727) (lf 3211559) (lf 122608365592727) (lf 122608365592727)) (lf 9150449853405433594008) (lf 22683500628)) (node (node (lf 25839664226315) (lf 141303956283609) (lf 25839664226315) (lf 25839664226315)) (node (lf 99517413531813) (lf 3244363) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117023) (lf 68725718556701)) (node (node (lf 29139004465157) (lf 9408965512754617893054) (lf 29139004465157) (lf 29139004465157)) (node (lf 11611234469) (lf 3244399) (lf 11611234469) (lf 11611234469)) (lf 113263121064070) (lf 1892581))) (node (node (node (lf 13355786375) (lf 68727060930637) (lf 13355786375) (lf 13355786375)) (node (lf 12550660251) (lf 3211535) (lf 12550660251) (lf 12550660251)) (lf 12819308727) (lf 61028197523471)) (node (node (lf 13624369291) (lf 66528305913909) (lf 13624369291) (lf 13624369291)) (node (lf 53328528793617) (lf 3260721) (lf 53328528793617) (lf 53328528793617)) (lf 16845856939) (lf 7986667543)) (node (node (lf 81605370723245044522893318) (lf 140204713140459) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 10847144912193109426215) (lf 3195219) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 4362592289) (lf 53332690001999)) (node (node (lf 30238650343447) (lf 70926889525313) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015105872015) (lf 3211639) (lf 105015105872015) (lf 105015105872015)) (lf 12101532535098123517960) (lf 15369543845))) (node (node (node (lf 22541129293829) (lf 69826572574799) (lf 22541129293829) (lf 22541129293829)) (node (lf 14832345243) (lf 3211543) (lf 14832345243) (lf 14832345243)) (lf 66524279136297) (lf 122609439662223)) (node (node (lf 24740957888517) (lf 69827109511223) (lf 24740957888517) (lf 24740957888517)) (node (lf 88521357598865) (lf 3178809) (lf 88521357598865) (lf 88521357598865)) (lf 16979959965) (lf 53332287234073)) (node (node (lf 113811198828687) (lf 14020102025498824900700) (lf 113811198828687) (lf 113811198828687)) (node (lf 101716168335525) (lf 3178845) (lf 101716168335525) (lf 101716168335525)) (lf 42336097181701) (lf 17114587343)) (node (node (lf 86871620378758) (lf 141304224751857) (lf 86871620378758) (lf 86871620378758)) (node (lf 7583834159) (lf 3219847) (lf 7583834159) (lf 7583834159)) (lf 58829174317131) (lf 16577781927)))) (node (node (node (node (lf 4630618117) (lf 108807456308923179341512744) (lf 4630618117) (lf 4630618117)) (node (lf 84628054252200188107210760) (lf 3252619) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1532085) (lf 1245208) (lf 1532085) (lf 1532085)) (lf 59929625469003)) (node (node (lf 92919001325701) (lf 132507191861423) (lf 92919001325701) (lf 92919001325701)) (node (lf 86441664234464075638292494) (lf 3490077) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 136901614297241) (lf 114912724066449)) (node (node (lf 112711552868493) (lf 66528440164409) (lf 112711552868493) (lf 112711552868493)) (node (lf 8265006124671624741008) (lf 3260741) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823216672799) (lf 1663131)) (node (node (lf 7674566190327676371080) (lf 141304358953151) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 129204361732267) (lf 3424615) (lf 129204361732267) (lf 129204361732267)) (lf 56630687899719) (lf 123709622460577))) (node (node (node (lf 1543577607) (lf 16846250155) (lf 1543577607) (lf 1543577607)) (node (lf 17044376608779) (lf 3358983) (lf 17044376608779) (lf 17044376608779)) (lf 16443154597) (lf 990906280989769868)) (node (node (lf 2885902347) (lf 141303419363537) (lf 2885902347) (lf 2885902347)) (node (lf 8191210140627843104910) (lf 3244331) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8254906427) (lf 7852499029)) (node (node (lf 43431850270727) (lf 1153058410315284696) (lf 43431850270727) (lf 43431850270727)) (node (lf 125906229469349) (lf 3375437) (lf 125906229469349) (lf 125906229469349)) (lf 105015642808479) (lf 15101305037)) (node (node (lf 10182981046451145187332) (lf 70927023841377) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 95119165653132) (lf 3408241) (lf 95119165653132) (lf 95119165653132)) (lf 57729259987013) (lf 1876069))) (node (node (node (lf 11208417415) (lf 68726792429613) (lf 11208417415) (lf 11208417415)) (node (lf 51129237069845) (lf 3408145) (lf 51129237069845) (lf 51129237069845)) (lf 12819292327) (lf 12322920480632667160590)) (node (node (lf 15944059559947) (lf 64328208916533) (lf 15944059559947) (lf 15944059559947)) (node (lf 53328528777241) (lf 3195187) (lf 53328528777241) (lf 53328528777241)) (lf 12550774941) (lf 66526963769431)) (node (node (lf 87420906365063) (lf 140204578791611) (lf 87420906365063) (lf 87420906365063)) (node (lf 96218610196615) (lf 3342675) (lf 96218610196615) (lf 96218610196615)) (lf 12953575585) (lf 53332689936415)) (node (node (lf 47832447000599) (lf 70926620958785) (lf 47832447000599) (lf 47832447000599)) (node (lf 1071961176664260774) (lf 3309943) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 114912455614601) (lf 7986815079))) (node (node (node (lf 40134925950981) (lf 69826438324271) (lf 40134925950981) (lf 40134925950981)) (node (lf 10537312397) (lf 3326231) (lf 10537312397) (lf 10537312397)) (lf 66524816023605) (lf 8781587041621250719886)) (node (node (lf 80999653353768227677749252) (lf 69826975162455) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 123705863954577) (lf 3359035) (lf 123705863954577) (lf 123705863954577)) (lf 1135009372759752860) (lf 136904298930377)) (node (node (lf 7600842271574514024582) (lf 17249050845) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 828755251310133384) (lf 3408225) (lf 828755251310133384) (lf 828755251310133384)) (lf 55530505150469) (lf 1144037465621381278)) (node (node (lf 1253401) (lf 141304224686273) (lf 1253401) (lf 1253401)) (node (lf 7583670313) (lf 3342715) (lf 7583670313) (lf 7583670313)) (lf 1486246156249423882) (lf 62129454243913))))))
set_option maxRecDepth 524288 in
private def p700452 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c0fe4ce993d630da2a3c25d041e06a406e8c21047a0a0c3928c2b195e30e461989d90a06132421184f1184e100c61a854719d20a142a58d2b13d6349e6938c369a57097461084c9084613c46138425183a02d400d8d1c8a8f06a406e825d184208f4264842309e2309c21d84250a0630cc6158caf1872276460e82830e4a083c05a801b19d20a142a585470e1e1c4468e81ff1a46349c61b89470e1234a43af8c3102d21a4c45686809a531b6c3c38b7d14822a8c15281330346179c0ce4d2789161be4692c55d162628e45c2878c9a470a3410182051a4315743c38b131a3f2e1c5c24d1d8352307c0de8a69142e285468dc007007607f411880a507f6309268ccbc5162133ce5f48a8499d306a406e825d184208f4264842309e2309c6578c39183a0a0c05a801b18461c3c1238a8d151e285c50f8a4d143a33d400381ff007607ec67982ba850f300c5178b0d16fe157410a8786841f0974610823d03520374162828319d230ac2758c27041e0a1c16b80f518661d34617428784ba30840d480dd047a0b141418743050d2af651e8abc9a2f28f46064d1392e626646008d119822303a682c94d04922a3c50f8ae116b2106c0da86b6850f3074107828704ba03741628ce9185602d400d8c3305a6307c66c810119fb06a4610823d05061c942778c3909d6309c27384db084630cc68284971a2208d411886db014e33f43838c3b1216344a688c1a9184208f4141872509de30e42758c2709ce136c2118c331a0a125c23484651a2630dc68a856f1a2208ec0d387070d5630d41c383ff184934460528c2519fa30ec4f98d109a2b1b6c37a823b014e30b2689cc3318721c9468986db0e1e1c4c67e8c3b13de26c2689c1a9047625140528a05184a34461ff8c349a1f30146014d05892e06a42308531046a30ec36d8cfc9a07105c1244cfd937e218c681420f84ba30840d480dd047a0b146748c2b09ce136c2118283184633fc60f874318660ba46198c1d035208f416280dd04ba30841418ce91856139c26d8423184633fc60f820f0a5e02d400d8d05186e343c686845b19f9343e16280dd04ba30846748c2b09ce136c2118c230a5e343c61181a9184208f4141870f057d343e6748c2b04ba30842778c3913a2307461184eb184e05946148d0f187627cc1f68c349a1f30740d4823d058a037412e8c21050633a461584e709b6108c6118cff183e083c29784eb184e13bc61c8725016a006c680878316fe28bc6018cd310c6091c0808a8d17e6293204ec09d18593436297856e9a172f0c5e28b829a1326c461d4d059866308427384db084614bc24c8d05137215ba682cc2109ce136c21184990a5e34142b74c7198e2300a683c46919f9341661081a9047a139c26d84230a5e13ac61384ef18720a0c3928a0513de30d461d8d0110b2340e6698c03145e2dfc3c14d018eaa1d7415f8167186133fe29781f119fb1c3c15e4ce98352037412e8c21047a0b141418ce919f71d2461c4cf98132003a67bc46d0912337c1184ce9858a097405a801b19d230cc17582d905da33d466cca5119b2287c20b8a6d037933d660e8c2312c6153c0d480dd04ba308411e8283016a006c07f83af19da285c53481bd084a13e4264870f057e33ce0b28cf187d230a2677c387184933b6546824699d7265c4cc87e5120933a60d480dd04ba308411e82c519cf1d0c1414ce5980630145864ce388ae108a670c46d08de08ec66fc0a5184933764b889730f92238266dc59d0cb933665268cd7942e3356546824894a7288c5294cd392e625dc4a6842d19a31b1c667c249038a33365468bf314d1332e2818515184605941604cc98b1617ca663c45d08ae26c2662c76f19871d043d44cc18e2a1ea265fc1170232309c42d8c2e997b1dc445681690d2e1a0a64fc86910ee327c1f14cbb862208e265cc39f07361ef463089091281329629d8ca4996325646584cb78d521bfc2f84cb58ee222b44d94cb391ca325c658c76d136532be27a84e3084532b60e981a9040232ae1188c1e995323944a04ca7935a26d44ad8ca58a82108a651c1ab035e31da650c5770ae631de0038c770d6d327e0b48c30993b1db43d44c9b82c2056c0074c99826605a415187691861325e45188a90f79325644e88c69927233449845b58be617c42c4858b0f7a16d40074c8d92ee24c46468c0299231b2454d8be916c5323e54c8c8d980a2f9229ac5351851322e3c2863519132dfc643cc05168132160b481a099072e1c6054c818d321e143af8c3098ff231461a4c5d97261ed235fc73118ba1afc5aa8bf3179531f63b887a298f7001c5138a2498f31e2c3c6875f0e5e30c43468c2e98ef2d6c63acbbb144131ce4d68c3a89431254250842298e330145bf4c6f912a231a636c893185131ae5bf8c69980a2a62633c78b18cb2a8c6088b7c98c7227461d4c61895212742114c5f902a27744984c5d8e561ada62dc2ff18393166398878c98af1a743488c2f0bf230c262ac78d0f161cac6224c538a1227342ae4c518fca114c36b86b716ae2d6c50d8a2317ae2e44483886b0f691afe35f88e2989f042c1ce83be989b11a44894c4b902a1bd44944c4988120fdc1b0cc2506c230a2623c607001d31163ab86b6870b0e146124c43902a1bd42e74c418d3e16243214c3f926224a42258906987b175c2e780430b5d) (ReplayFast.packedGroup 6 0x285c5138b5517e22f4c6aa878d16fe28bc601897712e6334c47084c50f6225526bac6ed0d8e34e63c6875198e225da143c25d184208f40d480dd05060a1c3a884eb184e03d469c4d73885a1b1c6b8cd67038935be26289709abb29bc6adcc75000d1d4612e8c210352037411e82830ea234e267ecb13054a2aae51c8aaa8ea330cc0d480dd04ba308411e8283050e30ac67e8d5d03fe1d4461c89d90e4a083c07a8c27081a0fd40c4840709e2137c6988c35185230946b7835d18c20e1c1c0833b11de35b438485e71ab535be61b848b0df21e345c08b85146628e45428b13043e0a2c2ae4d6d86ba31844a18d6b8702118c486833b076e1ef444983de9abb097461081a901ba08f41418d5d1a7135a628681e1054906fe3c686bb037e359e35b8a6917e62d526aecd5d183e30ac12e8c210352037411e8283050e1d4430b80f5184e13c469888ed081a0fd42038c351852309424d835d1ace1c1c05583869acf0d7424d8d63046a02ac049809f08c2003c2c8839d07be226444987bd06761f626b2c59d0cc5358e119845b0475357612e8c210352037411e82831aba34e26b0c41b14d2357e5f98adc9abb307c615825d184206a406e823d05060a1c0c0861701ea309c698849f0e2210341fa8407186a30a4612835d070e0e0404980ab013e0cec1db800f01b605bc3588d5b9186356644c88930f79354e0558c2499fb30ac12e8c210352037411e828319fa354c69c4d57951e287c5ac8d549aa7308c619825d184206a406e823d05060a1c3a88c3913b21c9410780b5003603d46138d31048e110c5468a8f142e287c5348ae116b235546a9878d08fa2dfc0e2841b145e1b1c2628c0312e1355637086ed0d6d1d4627b8751184e03d46174d538e4a30cc3c6870f17022e145198a39150a2c4c2ae850303120af40e9821e9aa32e246a6ccd10ab935160e28d41898a1b1c4b84d199706298e5e28a629a2b34645314cfd84ba308c615828703520374610823d0506307c69c80dd050603d4613870f1a6207c415e853f19af0fd46144cd1947a2c52143c25d184230cc14384ef09b6139c61c842319a226e44e889bf186e30ec24c85310add334612e80dd050e307410780b50036351461081a9047a13ac61384ef18720a0c3928c330e8e30bc4318cfd0ad2350461b8cd70df21e345bf8a2f180625cc4bb84c511a2334266bcd41186e06a460f8d150f1a2dfc5178c0312e625dc26288d119ad33f60d48c21047a13bc61c84eb184e0a0c3a38c2f10c61c4c38784db09ce108c3928c3319fa307c6a68d51186e1be42b7878d198e2dfc61d8a2f1806334a6a8cd4d1a9f12642b74d4d98721c9422b853108c630ec3b08cd3180628bc5bf87870db61be46a5c945186d33f661081a9047a0a0c3a38c2f0e261c3c26d84e7084630cc24b8cfd0ec230ec29889b108d2242c11a8231014e1c1a6a0c9ef18761d846a04d49942e351e5aa86b69a8b037412e8287183a083c05a801b1a3a04040d48c21047a13bc61c84eb184e218c14184db09ce108c6118cff183e14bc221872518661c3c12382bd151e116c50f8ae11a1a351461b86f90f1a2dfc5178c0312e625dc26288d10835351611e89ef187634046a0ccd318e21e22641cb85190625ca683cd0712890a1e0d480dd04ba308411e828318660a1c20e84210886350467d4d43911e1ef2565cc111595350661581a901ba0974610823d05061c9410780b50036258c27c83af01fe29345288cd9142e287c5468add14da34ea68bcd170ab934fe04d800e9a7b12f41244d3b93b2340c20d81c5098a1bb4363897118e21e322a3cb150f1228f45c44287985609746108c33195e34c4143843109f2132469d85469a2f2c5468b89709a7706a406e825d184208f46578d31086213e425d846d184e30e461582830e4a083c05a801b19ea218c69cc747185d33d64ec8ce50a1a0a4c67a8a2f180625dc2168d338492106c693ca8f17b62b8267ac9d916fe1e22672c55d19ca2c345178c0319a225da66bc1bd19ae29a22a3c1a901ba0974610823d195e30e460e8283016a347467a81ff1a650a1e6158547050d34765268a1719d90a1e12e8c210352037411e8d31184e30cc6578c3913b230741418725041e02d400d8d1d03fe34cc14384bd0a1a0a4c3a38249185e2a3c4318a1f15c22d6420d842d036a25dc35b8c030dc228bc5bf8786999f1be43c38b7f145e300c4bb88d1199d348e5e28bc299e3087c4f5ccf317010a1e0d48c21047a0a0c0ff8d331a62309c6198caf187227643928747185e218c6728403186a33c41438c3b13d630dc245855d161a28bc601897312ee13144678cce850f27646698761050d33c60d48c21047a0a0c3928caf187230cc4ec8d31184e07fc6998403186a1c4c3878d231a6e33c4694870899e330846578c391a4e33c421d88ec9a6f1d843af8c3b1862226c4d94cf1984232bc61c8d31184e100c61a8d27128a10ec47787b7122a26cc44e8cf09a4f27644a38d269a6b30c444d8c349a6708f4611870f1a5d34c627884df084534be15e82bf02be07ea68ecc330352037412e8c21047a32bc61c89d9183a0a0c392820f016a006c60f8cd9020203fc67a8863050a34ac36d8d1d097a0a4c1248787151a2dfc50b8a2f14d2300c0de8d2d885a25da68ecd1d19cb109c216855d19ca25da695c2350476)) (q (ReplayFast.packedGroup 6 0x33964b984c519c9371e6bb8c2b1b8e37262068c349b8f09746108d7701ea309c69884df09e230ac1fa8407185230941ae8d9d18c2366a6e2c46d128a1e7c4644dc3848a0974610823d035203746734db9848a0974610823d0352037417a8ce69b6f1a9c6164da5848a0974610823d035203746c7cc1f060e339a6bbc24504ba308411e81a901ba30741858ce69a0b13242114ce3886213246714cfd842a081467e855c999f3044551424584ba30846db84ef04890a1e5eb8904848b097461082871b6e0bcc6118305183e09144dc8ccf1866083c05a801b187227544e889bf186a30dc61d8db91aee363c6828425084e06d46d68dc31b4a1d6c6c6c2491b1a1ada6e1cc2105e60c146cb800709d6159c676803b184e242c0fb83fd07d637062358dbd984a0d746144da58f0a2e045198a851b493416667825d184209144dc8db7050e0c1460f8c331872275461a8db91aee02d46824dbb8f0a2df45c08a4114662a8c5428cd89b1f09746108ccf048a26e46db8287060a307c6198c3913aa30d46dc8d77016a363a6dcc083185a232434e8c2f01ea36f26bbcc391b72006c12e8c3318420a1c6db8305183e0bcc6118d77098a09144df8c3b13aa30d44dc820f016a36ec0ea828d03b2001c6b98a151b2e285c3c28a4d16fa2dfc5208a2f1692300c4ba83b1020a188c460889b90d2226c3308c309b77006c12e820f1866333c1228db718420a1c1828c1f05e6308c61c8417083212f46bb8db9137e30ec4e889d5186a26e46dd875f186236fe44d88c09b7b13ac6134dbb8a9e30841528aa314822a045be821f0f0a1ca40e284eb14d6309c50d83fd15f212426dcc01b04ba30cc61082871b6e0c1460f82f3184635dc20b824513aa30d44dc8ccf041e02d409d814303060a440038c31142a28646cb8a1714361e145348b251702071451986b50d8a2cc46c08c2d0d2223226dbc2451372333c6198c2b13c227346d7cc351b5e30ea6dac46903f536ce50e80069b63365c0034daf87ea30a46aac89d1181091612e8c21048a30ac2778d549b5b14ac29884229b5727fc4644da993fe1a4444f88c49b03175c2e887e10b5d35de37684171b01355612e8c21050e091461582f318460c1460f8ccf1866083c05a801b187206140c48d7718421ca469d8d550d6e33b40ec875b08861e2c5be8b81148228cc5518a85054a087c25e84271a6535de6bb878d16fa2dfc5c08a41145e28cc5518c03150a0c7c3b0828d0eb6087c2138d9f04922a345498a17144e29a45fe81c50d8e35d44b88da7904e255218fccd9063e285c5348cd51a66109c6d2c21f1b4707546d0c0070492362e6c58a1c9aaf287401d80069a8b224444b87bc9a3b232461a4d059a66110c676c4db09ce108a54aca2b152933660eb82a5088a087a66ac4171a890c7e50a8cd5000e12f40ea813b0549091612e8c21199e0914123cc39080213dc61342458a9e333c0c082871866083c12e80b5003633640ff831f050a34742008189020a1cb4122878d1aae091a51ccbdb16b109165c08b85146628e45428b1319da157425e8245151e287c50e8ae116b2001c68281b50d6e1b846c1c1dd043d341625e8d830836113410f4ced8e5a33b450b8a6916fe28bc601847108fa071435a86c71aea091c4b8884b152a13146828da29a83122c2ae4cf199e21e3266ccccf050e30cc107825d184202d400d8c1f19b20bbc6118401030a041439681bf16fa2dfc5c28a41145e28e45518c031626350428a8da49a8315746d084270eb606f45348a17151a2d541248d410d6d369625e8cd5142e29a40de842d12ee25c4124884b152a368e4aa8a2b17fd36862ae82a5084e11240de8a69142e285456e80070836078c6cfc4c51ae625c26cec89d194a0f7a6cdc3b7070106fe0df875b0f11333e1438c3304ba308460e83091856333c4dc89e113b2273461a8c39187613dc65784f5184e0fa41fd88c9185230940ca835d1b2936662e88b4918222cb26cbc6c1142a33d450e4d85985e30c4669c6030c7d333e12e8c2118660a1c60e8303183e0c2461582f11846333c61c8caf09ee309c27a820f016a006c66986c11a76355435b875b0f162e045c28a3314722cc4589840307d20fec61a8c29184a0d746c281950d4a1a643558d95185e30c46168c3b0c4e166428a85d1042215726b0cd61038934ee3608d3a99a7309c61082f118460c246158303183e100c1f483fb186a30a4612835d19a61e345c28a39162636140cd81951b2a30ec28a855d08da0e1a6cacca5113a0f926c2cc27080630d46c28c3b0a2a361c2ae4d8593ca2322669c6f70df230b461b86ab1b09333e6698cce9a2f14546828d1699a7097405a801b0e521cb40808a4d14a2285c50f8a8d14da334a67dc9d919f5364e043821e9b2322546a14d8f9aaa09246c6cb591b172f6c5474d899136231a6c3c48b186e36164fb88c897e32fcc5f84d838dda36060e28a69142e2d546aa4d7f8d5630b26becadd083535ee6168d798d5623226bbc6ed1aaa34ee5aa8b5919eb285c50f8a69151e334e68181c4999f083c12e80b5003633d408080ff10c635d46698c3709161be43c68b7f170a28bc51c8c03162625cc2ae84c50526333a67aca4d14a2285c50f8a8d15ba29b469d84190491334e107825d016a006c1d88cd3082e109c67a4cd39aea245c0e28a6914e2) (ReplayFast.packedGroup 6 0x30a2673c2d916fa2dfc5208a2f1546300c4bb86c7038a29a450b8add16aa106c35b85070eb60a82123cbf3171502de6158c33048e02dc2388203042a122c61b8487184a07fc6108c1d0e4a11b4107801b0e1e1d1c3a48713185e30e44ec8b771876339c38480a919f2242c4d8845f070d33e661589d905b23084213846d1a62309c4318cf90976106c3c68add16fe285c5178a6918060714363897699f3108c21b838899cf30e44ec82d90e4a25144858d31184e218c4a388cb1a71339633e8c3096ef0b643b085150f0e152663282a0816f30846198c2b19f6109c00d81bd14da287c5288a69142e2b7450a8c1d1842307c1818c331856091c16c872508da083c0d480dd16ee15243b085150e8e1d246178c3919ca1074210844309f2106c1d7894d01fe02cc05b82a3098e2a946028b0099cb0a14107801b035234ac69886db184e1e1c0748b7d000e290455182a3008a0a825bbc303186630ac16c872508da30dc244847319ee309420d81d3014a141c11d87071a521d7c6188693034d15261238c3b084e006c0de8a6d143e294460e8c21183e0c0c2368c2b03521c3c3a387490e2630bc2a4841d0842242c27c89b1075e118407f82310162180e0468cf88a93109c00d81bd14d2285c50a8c21183e0c0c142846d035234c461380e91a35091e6108c33185633ec60e8c23048e2dda1c6c15f001d0c7e0478d3e848f30841788725084e30ac107801b03520374123848b091211cc60f81bd184a1d1c3a48cf714d202946178c3903e2285c0ce8d3115ba0594613841b1852218c284894d071a0c7a123cc2104ee2614178846d186630ac06e8c37048e07fc2438c250e1e1d242a4841d0842180c27c8709015233860ce838902b2057c626c339001d152669784c90a92059415d819d00a607ea301c94508c6341a123cc2104ee0bc4392842708da006c0d48c1f037a29a45388a17144e285456e8b5517a61c3c38887470e9230bc61c860303e208c415d808d048d180e60f8c3705e2109c615820f003606a406e8d31184e03a443180070076180c62686db0e0a30b43c68b7f170228bc5198c03166225dc36388e10d6e1f0c3e685a10b9d31366708c4d0a12106a66acc2902ca0aec113819c989b11b411d8ce10132106c007894d063e05641c580da96ef30ec6108c2318562ddc2458c37189a150c485870f0e2626c25bbcc21184630ac1788c3b04ee307c5bb8c4d9a62309c387871308060fa461a8c29113a15144d94b7783e2150c3bd82bc951b26c44d987ef1899180e2ac8c2a863f25cc2638c0118222bfa12ec1a3034e091e0ac8cf8841f06a406e823d04ba3084122820f061a339a107c25d184230ac6bb820f048d0a363018c30841f097461081a9047a0c7c1228dc305ea308c6d28c2b1aee345c61b8d6b1372083c05a801b1b2e30ec28a855d19aa2c2c5868b0f148228bc5198aa318062a145468ce516ee367c14686f31b19365e18f8245185635dc4f88dc89b1f110c6984d6b81ba122c6c74d3b9a62309a68bc31f1aee30ac1228a031b910c7e12e8c2118560c7c6bb8d17186e274c61c84f70e7630aa68bc25d184230ac6bb824704ba30841228c2b063e35dc4e089d7187630d420083f5184e30a42788ca51a62242c6e54cf5899e13244d74a1d881a347218fcd771856097461082471aee36946dc8c2304ba308450e8c371856122c18f8c3b0a2a083c2ae8b0f14662a1467a820f016a006c09d82890306001c10f8a210dce1bcc5118c7d96b61ada50ecc2b04ba30846bb82471aee36946dc8c23063e30ec615851518fa083c2ae8b0f14662a1450e825d184233d605a801b19aa33942008c271a62110c6b98b771a2d33565868a2f1806097405a801b00d236c466a4a1d841e097405a801b02760a240c18007043e285450e86bb19e931f66158da5090e30942368dc31aee091412e8c21081a10041fa8c35184e30a46988dc506ba35aa5bbc6c11a761ada546c1851aed0c7e12e8c211aee30ac18f82468e771004613431f9b72308c6d28d77185609143c0820f04ba308405a801b063e1b0469d8d970d6e001c0ec806918fa140c25e850d0a2234cc1248c29084e10b45468a1716ee1cec07a8c271a62103461a8dcb11e2242c61b86e7125a087c67ecbed15132e1c5444c7d9b72308c6bb80b50036097418f8d97000e04ec6d280690d8234ec35b8dc31856083c672840d091630d463e8c3699cb07642ae8b0b161e29045198aa3150a0a94365821e98fb1b046d28d77185609143c0825d1842006c23e81c514da287c5bc873b01ea309c698890b1b890c7e6d28c2b063e122c6e38c36863f36e46118d771856091412e8c21016a0c7c28184bd0a1a14446998c29084a10342008407186a309c6128dcd1a610c7e12e8c211b8609f46dc8c231b4a35dc6158245041e02d400d855d161a28bc6018ce51b9e30bc66a831f0d42372218fc55d161e28cc542831f0512050c63e821e863f15745878a33150a2c345178c0316162904551828d0db633f43aa87a2851b087c146831e99ab097405a801b00d2001c50a8a1d142e287c5348a8f19aa09226e7c25d184235dc615824501ea215c6138c3509e234c41fa8407185230946528dcd9b960d7422e8d9b1b3931f661886db18f92a4e5bd8a929b9722743b689b49b8f35dc61582451b8e30bc6e486a11191))) (q (q (ReplayFast.packedGroup 6 0x37cc20d8add15c22b8c50b8a1f144629a45fc8a211722071400386c71aea25c4311884b10ba255446087b50eba21a42d486649be730e461988c110d2227461d894d0eba26626f8c6b11abb227c4604a6b985602dc6ae8d4714d537be282850918c7318c6144ded8d1630c26a3c74901e61d1461747498e923082535c0dd14d603c46a38c269bd7227461d8de78eba266a6f0c5d70baa1b142ce8cd49a8f37846e446cb8f1a1e2435d81c314d2285c3658d469bc311b46e9c8c107ea30a46c7c89911261ef419d8dd30701357e249841b1abe2bda535cc210e8e3724213801b037a29a450b8a15185e038c003803b01ea309c6198b5515ba308461c89d9183e0bb4392846d041e06a45358c3708e6106c6c7878d16fa2e045208a3315462cc46f08185031228746f38c23053a375c69c804b0ebe1b1461885d11bd31a446164de785de379c38380ab1bcb37941184de785de08d46f2c1f11a61378628285091aab30a46aa8c3a9b1f1b6c37a8c2d015608ec11b838705de2be623281fc94d7109c0de8a6b14362be4610836b122e363c2494d5d816e35746154ddb8f5e22326d8cd11161535762038c2499ab35740e1437f8d16181431e40b788da30ac107801b01ba307405b825b04c60dfc0ff848b0406121c10a8211035e30dc6128ddb19aa308c18d8de10e8a30cc392846d1bb62ddc61d80dd185e03f4613878d16fa2904551870f0e26379414e8133033a36c405487089bcb140c2888db1136630a43848c970152378e19d83889bc330cc3928b771876096c3a98da5186a1c3c38887130e2a100c6138de107ee1e346148b7d14822a8c6e8829d063e04cc1ce80da9bc3140c28889b31852325c19d8389189e0c7a6eec75f053d376e61989e113b230d46ed8c3899ab30ac66a87451bb9377e211853f07b9377661780fd184e376c6ee8c349a5705941ae835f1a5537761fb8c291b621c240548389070e0cdc68dc35d1a35376e6bc87091b6326044a34cd584b61c9461980dd18721d4c6d28c350e2233546168709128e1e344658b7f170228bc5198c03166225dc42888b91b61376620d8a2b15cd36c630b85d70baa15c42c3863d16321a3450b8c3116aa166435b4d2b83f60b0a66ac69f01520e1c0d0815902ce057c007858b0bda1fe42dd4a4f92ee232c384894686ff02dc60e846d186630ac60f8cd51a563094052837f13c2273461a8c3b1b4a30bc1c480fd184e0cec6c888c086ff307460f8d2b184a0294611872508da0374527870f0e221c4c3a28c2f01fa309c6d885030a2a144461d8c291366325c19d837f1ba70f441df4db1984a03f461380e7183e02946118263084e30cc107801b1b6230d46e9891708e637343c683f716fa30a45208aa31bae1d843af8c3b186205a445689ad13661a142a087f51225375e15082a3008a001c50a8a19142e286c5348a7703861ad40f54dd3984a308c213846d18aa1e345be8a4115460fdc6148dd30ec21d7c61d8c31115a26cc65283370711374e15082a30892011424980071ad62bda62acc1f08da06a436d8c55046e11941c34db19866307c052842708da35e4464838911820e1c616869906761fcc6e58c310f7a31e43af889316fa30a4520815115460a8a527cc1d183e34ac61280a51846098c12d87251866083c06e8c391b621d4c3878713149e110c286844918aa1e345be8a4115463746150829d0ebe04cc618868d0341315660f846d03521b6c11b81fd00be0e1a527c20f186611b460e8263184a307c0528da5186a185c6138427003606a406e8c55149e124c48b8dcd0f1a2df45bf8b81148228bc5198aa318062f9c1fb8c291ba21b1c4bb88b9125223c46e98c3b16ee32640e981a1046e375634f87069ba726c44d68ca507a60cdc1df4dd1841e006c0e18a6914da285c50f8b5514a21adc0818dcf8eb602cc1514dcd8d761b7c6e34a4f841e006c57b8af9142e286c53a8a4f14d6040c0e1800501661ad435d81eb053a2a8c5208b7d0f1936c607e8c2f1b4a100c61a4d2b9846098c60e8725084e30cc107801b1a5627844ec89cd0aaa30d461c8c3b0e1e1c4c3a28c2f01fa309c2798d79185a372c4648c810d322df46188a410ebe2a8c15181511852227465289b29a57098c60e8725003636c43a28c2f01ce109c6198409186a35e46168dcb0f1a2e045198b311a5623226e5c6bb0dba371e6b381c29b63096c60e8db10ea53156131801b0a06141c28a8511083630ec6148add15ca26cc50b8a2710d222b45268a6916ba30c408181c30ebe02e405986bb18aa37163308dc396fa36e66088b489b63102461a8da58d4a23226cfc0b3008a365e0818d77800e29346b5cbf3142934e62838d390d6d34fe36881ea9a731d6c0f182a09a5730bc616840906e20dbc61a85d70baa1a646188d298b3a166465045498ec214542a487889a3713842114d1781fa309c0ce8159189a0e2266acc1f183a0bdc2368c2b0352037466a80a5046207bc0ce816502b230a400783e9184e33ee19c838899ab307c60e82f7016e11b461581a901ba309467d870f0e221c543a28c2f01fa309c68b83ef19a9345e17b8235047607bc04c800f02b2036c1ce83ef185133ee6128c1f183a0bdc05b825b185603743a98cfb04b9341e685878c99f71a942048c348a03140c4d9425d84ba02340d344fd8a02107c27e4cf9873e) (ReplayFast.packedGroup 6 0x2f0e1f18c28888b30cc6158c3913b200f410a820d0e5a1e345c08a3316622dfc5178c03090e309460e848b186e084423880b7084e11b400d81a901ba11141c3838911921aac34c8c2d18622be461081af01ce03f40528c2708360cdc19d84bb0846119c477894095f30bc4141819d0112093c21b815f189a13e2222c44503362322222c487184a0c7c0ac80b1015230b40478c3313b20854106872d0f1a2e045198b3116fe28bc601848b186e084423881ff084e11b400d81a901ba068c34c8c31011230840d780a508361c2422249a78f7a0cec1df473d9212242c1b48423066e0e02249c5d71a521752222c945128e232c4b8894d118230ec4d389a9121607ec16040a595ba2b8c50b8a2317962884003859d0ba215d431488e112ed02261268282807b02dc615803d0112307460f8c3308123094052842715f233d461184450606308413285511785111660e8c330812309457c8c2f19ea308c60f80a5084e11b4107801b0352037411d82310db61cf41328bc3088a351c67d8add122e285c57b849299eb307c67a8c2495f3307c052846d15f20c0c5d9cc2101fa309c1c38389066e0fdc68d8c2895f306a42368c1f1766029406e8231033a0e1c02c8af898cb308427b8403184d2ece05280dd05ee2ecc1188c2103de345a5e1c01b05b227843658b7d14822a8c60e820f01ba100c1fb8bc3185231940d04cfb983e06a423680a5047637540d3473d9846278439e4cf581ba2de41fb8c2896f302946fc49af935e30ea39ec1d312c606a461081bd050632bc536871b0e4211a42308a1f13622de461d8b770d821cf25c9ca2516f62e4a670ca6d17b62942044cc35007a307405b8c2b011234e2131ccf51875022661a8c1d08da30cc107801b04c6308c044826501ce03f46138dff19f630941c388c107121fcc19d87bd111e30ec4e68ce099f7307461a80e704ca0b64213820f003611bc6bc8c2d118233ec4644dff85b2307c21380a7014a30b461288c1119211bc67dc69918621d7c6318cfb1bae001c5518a151482285c5be8a6919021aec0e14c638a2a1444631408984c6308c60f842708da30cc00d81a901ba30840de8303050629a465784f7142e110c6138a1515ba2d5407480071a8e0224118846507f633ba044c2d9183e083c00d80dd014e180c61680cf03461a6467d8c310d8218843af814d0b3a022432e8dfd955237ee5e28b4e9b3f1b142e84cfb8d3230c43af814d05462a8c5208b7d1b963202131cc1f084e11b4619801b0352037417b8bb31842098c13280e701fa309c6fb86ab0d3230b461888c10ab6367c5c08a33166237ec1188df9033a07bc6148159001e0fbc67d4dfb983e0bdc213846d0352019c0528c2509120dc41f78c371bc230a436d889d113208d44a281f1122933ee67d8c249bb7273461d888f112a1ef44728983134a25026cfcdcb0f192ece17b810784a20a0a01ec0b7186630ac61c803d1866041c132826313b2307c60e8427041e006c06e84090aa2100c1fb8c25185202946fc8c2318ca06843658b7d16fe29045178aa318062f0c42b8bb312ee1b1c49187c3038623845388b7b17a52f0e60e820f003603746178dd10d1a367c618875f05452ece00d842713b2098c13286cb170628dc5e18b7f145e300c5be8a411546083c073885712ee25cc45e86c7105a070c5348a71142e289c50a8add16aa2ecc5e9800701121124239829d054223840a687611bb53196099816918621d7c3c48c65054537e617b8d3782ca06720dfca1f17f22552083c9d9183e3074213846d041e006c0d480dd184206f41818a6d0506287c1288a5118460b642048403184a309c08380a51a621cb442b8231088606fc0e98ce6807b30e46158c35007a34da6fbc2f704b900f661a89d9183a00f46118ce11a7336946174ce18aa209941318427041e006c07388c90d3230c43af878916fa30445518df91bad022669c841a807b307c60e846d01ba0bdc12e86ab0d4a1a646168c2f186203f4613803d06e230940528ce0807b039c132826313b2109c00d803d142e291c53481c30d761b143c68b8114662cc46f085cf06de010c044403d81ce099413189d900362854003859d007a1aec3628df6807b039c00d8a15000e16745aa826504c627642138c450f122df45c08a4114662d245988dfb1bc2173c01e861d0cb937ee2138dca9bf311241504da792e2369c4bb4df78f1a173c6facb811be72fa45984d37985630e44ec8c1f183a109c236801b0352037461081bd060629a45368283142e287c2668a1515ba29441288c2305b2351c6fa80b11be6180c551871b0e4208ec118819d14821b6c02c81fd08c22df469b878a9beb307461083031856006c0d4800701fe00ec1d783fb09f2309420e80a503fa08c26f9c20f035202c40598603053a074c1184dcf841e006c394872d0202373c35b4d47888a141c20d4a6b87ca0f8c1ae839b084502de61580b714d610346a34deb8b0e35ae0038d6b1631351e6a38dea9be30cec3de4deb88da122c61b8c35042a07fc61982ed0e4a30e44ec8df104b61d4c46088c910d21a74345878d0e1230c45be8945148223c460783f50aa237ac6144df1986630e44ec8c3508e20bb461083f5030a15446148a1d0e8e30cc10a87250f1a2dfc5178c0316fa29046078b4918720604213801b185e038c6f886911862)) (q (ReplayFast.packedGroup 6 0x309c52080fd165a2df451b8c80888b1d7c10a8203041a109c107801b188a1e2c0598b89053e0ace51e8aac8563121c612846d07120e1c6d28c2f186606a406e8445139a30ec4a28c2701fa308446382f1033a0a0c0af82b1056632bc007836508ce0d043de888f1369251619d88c10fe6350a222c487184a11b4464869918621aac6168389070e36946178211042a11c410684271866006c06e89451452308413281af01ce03f43c68c2706720cdc460800f10d20d8c22284230976106a514c2f1033a059427b8c2907d2309a4a2c487184a122c61b8da5185e07fc23681a901ba00344638c2101fa309c460873d0fe60da423387091289124e0038a2b14510f8e60e8c2b007a121c612831f0162029410a8203041a02dc2138c33041e006c06e8493186a27841f18c2f18ca308c6228a4f1861319661789e1183a121c612831f016202a46168211042a083400d81a901ba231c6108265035e1e345c08a33166231946188403020629345288a17143e285458e80070b3a345e2e885d50f8a161a67dc1fb05712896513859d144a001a632c31f149f1a34303863e87c730ac61980b7183a00f40528493186a27842438c25063e02c410a8203041a109c107801b149e308c6228c3102ba319413280fd16ee309c61d83f7185222b41ce83e309e63292622c75f0f162df45208aa305420a7c6a3814d18e9229e4538c3a9437286c5924a4f93c2121c612831f04220854238820d084e006c0d480dd118e308413281af01fa1e346138a4f188a30c2527c31f02b202c40548c2d07ee30a41ce8a4f10d2111420d84bb19ce313a67ac7f30f79339e1bc83371bbd32e629f8422988b0c7c0ac8c4507ee30a445288ab0f7a0cec6274c6788361ed45718c4d97762e42622c3f718520e74527c3e30a7214fc27984228927121c61280a9185a0c7c1088215040608342138c33041e369461784931846232434c819b18621d7c527826519022df452088c11546318c1504a4f8ebe083c00d81a901ba30846268aa314822cb45be8785146f1b0431381c50ba229a42cc8d488927121c612848b186e3694617831f0152023c108821508e208340ff842708da30cc00d81a901ba231c0ac8c2104ca06bc07e8c271192230434c819b0e7a30a46ed8c31118221a40588c2d18661e34222849308351cf66278893113237c2249c4bb186e0f0424988e708461c244a282551b6a118c15c44939282260c3f7873d107222c2222cb8114662cc45be8a4116922b8c5728a23144e28845ae8007188a167432d861d0ba104060b387790d0102960528c2f088a30d46198c2b1872276401e8487184a084410a8203091608340ff8c1d016e083c06e81010926096c13281af0f1a2df45208aa3146e308c18d81a7033a1a340998ddd186128de6158c3913b209943c68b7f145e300c6178c1d08da03745278859184e0e1c1c4833907ee30a40b2835f0342003c34f80b1146e30b2527c977186e232c4a083870712119c3fb891508060fdc6138c29067605942a28cb9192e0f8a249cc2b1872276410a820d084e006c5dc8c2309261ca40e28a6914da285c50f8add16aa29446a386b7149e373a249c9d9042a080c106878d16fa29045518c2f183a083c06e84929773308460e81a901ba2be61788106949f1d6c63344938aa23742080c0a5088a30d46198c2b1872276401e8487184a122c1088215041a07fc60e842708da02a418f8c2d0162040413281af0f1a124c51bcb8114662cc400d885910a2040c5288a1f11722c744d4c5870bad124e60e8c3313b21e345bf8a2f180602a45278c368203276400d810114a2287c53681c50d821b146ba878d11722e0c2eb81bf946e2cca052c445186a30cc6158c3913b200f42438c25042a11c4245820d183a02dc06e872d10ae1e345bf8a2f180602940df89a90926308a0dfcc37084e11b407e897712e6309c4658941070e0e2423387f7066e0cec48a84230f7a261425d8823083606fc57049a99856121c612846d0352308457c838881af288c5dc40a5986630ac61c89d9007a08541068445186a1cb43c68b8114662cc45bf8a2f18062d045be8a411546215c2438c25091630dc108820308e2307405b842708da083c00d808f01520c7c61680b101ae308c5bb8c3b092606bc4bb80a5119630c44a0815d121216e42a883f7054230a43aa875b115a1adc3428b550bea285c3168bcb0aea2382249c20f0036276410a820d0f1a080c238842719cd035e18f80b1015230b40478c33042a083461a872d0f1a2e045198b3116fe28bc6018b4110ae30dc10881ff084e11b400d81a901ba05644638c21035e03f44bb8973184e232c4a08db5014a035c0cd8cf4814b215c4b98977014a106c249894f048f202c3ff88e10f6a091c5e540d7816230dc6188cfb187624243be85b90cfa1a0c06b89a9058533d661a885718661cb430b8c3703461abc3228cfb18761df467a82c10a7a1cf267dc94d1296106c56e8ae1142e287c5e58b3711c218043e6862c99eb15143be82c0918f0bc40444445983a36946178c2b007a30746198c3913b20854101820d084e083c00d872d0f1a2df45208aa3088a308c5bb8c3b118e1a64618875f053e0a840a68d47016631d60038c7515c5231e4638d8918c630c43af82a0989b0a0c06780d503461a64618875f053e0a840a8850318c6) (ReplayFast.packedGroup 6 0x1ab462649b18eea27c44d84a239446289a660c59d0b3231d60f68c658d6e29dc62acbf716ad2e4e3da8b93000d189e52e8b2d1802062c2e886290c4e25da626c30b0345311e4e3855d1b622e3a622cd990cb52f8e0a1876916912ee637d880f0bad2aee21f8346945728ac55d4bb3883607b456f8bf714ed2e3e4cc899b16ef252c5aac8f511e61e5a5a4c18b14ba29045a48b318cc619842cd8af98b321f8a573c39b07b92a360df8bea94e32d246088be286b70d6c20d8ab717ee2b7a536c027001d293e049809f001d08d611a8c1e8fc717dc3cbc6b70f6a31345ad478f860215ba39dc9b318751a9e3f587e30ba908c66118c35183a30ac18082310e761e3c3cb8c290d4e285c53a83eb184d1a9e61a8c2318560c043534797860214cc3cb86a78ede1c3435387a88f2f0c042b78431142e1dbc53884228f1f1cec6118c2b060230d43c7879714da330450b8a75184e0fac6148533149d29d626c84e5084529b63c78c23060229b461b4a71899a293e15e82bf00b207ea39dcc35184630ac1808a4f0f4e29c461b8a750a5e14a421184a50e7529d661a8c2b149e308c18087a714e230dc38a82bd057e016450b81fa94e30c04536ca6d122e29c429785290a6e108c61d84e9137630e2538c56f086212e422d8715057929b648b8a4d187226ec61d85370ade128424a84cf136626c444a8912949f1dbc6114a4d89d2137421184a11a19289e5c887b4942f14bc6a74773971e1ed2360c773186108c6180823118721dbc50b87a70e0630dc4dd8c3b0a6e1b0439089b31362225448984970add1b063818c37137630ec29b876f06021b04114856e942f1dbc1188c3906021c4c38a86c103e2289c38184b1142e108c294856e944f30dc4dd8c3b0a6e2a3250bc2311872128c180856f0a6e30ec4dd8c370e7710ec4a346cb8b32198a360c301057a14bc2948537084630ec25189bb186e1c0c11a8441128d1a2e251842289ef17e465042318462128c24b84dd084508c618084dd09d23434211420d8346069c0ac831e837b1d8428a82a2820f0254050800e8113289c538403d985600f46e48c2b0112121c612803d08da03745268c2b0112122c61b8487184a13dc01e846d1842083439d4089985600f40448dc8816f1974331882f0bfd02963438cd2811330ac2ad8c2b186602dc01e8089185e13dc0528c23183e0bb40c0842708da083c00d81a9020e06f412d8265063a1b2c1188b7d03a629045518551053906f66178c230802041c1768427041e006c0de8a4f14d229bc0028a17144629d456e8b55163e351c5368aa314822cb45be86cb0d82062450e869d0d1630b461886b71b96166468b4a6d853a0a8c2248d3e814b03740d4846d183e029461080f1184e0fd42038c29184a363c46048c595ce1adc5158b5e820f05040a18c291862227c08344f7985630cc01e8089118a13dc6e44a5795c6106a50fc00702ae28645fb8a5689ef121c612846d01ba13dc0708a1e89ef121c612846d01ba13dc526c0f1143f374c61344f7842a019c61782ed084e006c6108401184e041427b8a4d14a230e44648a17143e276434e868b142a29b46168c31000e07142ce86c10d8a1e346fa85d0918b30ac6e480dd0802309c20388c51849293e00d810519c206f251bcbdb14d926d64d38c30918b307c049809f118a003a4d3c68b0aa923164608cd70d570e744498899134d1556321863f005a311a222cdf314c1041e34588c4811330cc615803d08da083c00d80f301c603d46108c270112041c2458487186e083461243e3936a30ea106c38707120cdc19d8d3108ce250427b88ee820f309c21381bd14d2285c50a80071b9206a42368c21183e08346118427037a29a450b8add1a8e2d541768407184a041c1f18c23084e3154355410782760bb45be8a4115460a8c14e875f007e30c40838de9143908361778de4811300f46158dc9007a03d461380f31842038c05b8c331856083c00d80dd0112080c2438215184a083461184f718722764396844516ee30c46df8c3a841b185c0c083f5185223246ae86b10146025c007839d02d6137c67383be815731d420d408980ce308417684270352307c0de8a69142e285456e8b55000e00ec2038c250156027c616800f0112308c6a3813b020e08341f1c9d9056313dc61c420d9b961aaa083cb7d170229045198aa316620a8c14e875b00961adc6e58d9e81130bbc04440a585de041a01ec3e3014a30ac01e81ff183a02dc61980dd056230d44f08555185e0834611844518621a342018c27034e13dc18d420d985e27842438c25042208541068c1d08da006c06e8bb904ca06bc3c68b7d170229045198b491662100c61388c718620fdc614816503421a7c6168a37017202cc2798a4f0cc21d7461d854514d6378c64b4a4f90d221dc5358545187528de0818a4d14a2285c50f8a15163a001c2ce85d50ba2202c2c34a29817202cc33048c78d1a059c0d04555985630cc05b8c1d007a02941f182b1186a27842438c2503fe03742aa8c23088a30c420188c704b60c6c0ce83f702d230a2463cc2709ee3082355c78d0f161b043ad8d708aab30d423681a901ba2be45d9438d82b20e32158c487184a084410a8203041a109c2368c33041e006c6d28c2f070e0e2446486ab0d3230b461882b118461d7c22289cd0aaa30ec15089451546)))) (q (q (q (ReplayFast.packedGroup 6 0x282e4b189170f0226144598a0a9933307464c8c28993f307464f8c2887130e24612423b8476307a11bc237183d08e611c8c1e9977307c6198cbb183915be2b78c2a9287250c61b4941928230da49fc93f186d17be2f78c2c8bdb17b461645f38be630b22f8c5f1185932de61b8c2d183a32dc61945e98bd230b2057c1ff0b7a0dac05746af8f02191430b88b30b7a1aba358c7810302185c2de86450d611ace3c088b30b7a185c0c086b2877f0efc61345dd8bba30b204bcc2d012e3092054cc2d183a02a46124193832630721bec37d1849028661680a1183d089e1138c1e845b08b460f40a7985a30740538c1e813b027460e4099983a026460f40a3985a028c612409f984a027c60f4191832230726a9cd531859026e612809b1839023e60e808f184902b60c081ff0b7a02b21a3c36b068d18363068c2e8c2b191430b86148c17182c61746098c1230ba308c6111861181e6178607186107de0ff828503ed04be1d7825b0c2e04ba094c25b075e0604094417b8c8a0604142817a82f30f04142818102f105f61e08645030205f20cec19d18390afe15f8c2285870b0c61142c18582308a0cfc19f183906960d28c1c8d031a0461845958c2e16520e8c25b03a1073e0ff81ce8b2716f42c944eb9856309c2758c2089e330842788c26856330841588c2689db30e461584ed184d048661381211841046e08d8c20823f30bc60e811f184d0eee1dd8c26824b309c0928c2e822f307408b8c2682ff0f04322828502fd068e0d18c1c8343068460e41a7834e3072091cc2f02463082346cc2f183a1a346184689985e30cc3448c30822730bc0898c26821b30bc0868c1c823330bc08c8c1c8d3f30b460e869f185d1a8e6178c330d46307234ecc35185a1a7461746a1985e30d43508c328d4b30d460e86a5185d1d3e6108c390e9e30ca3a0cc390e8230ca3a2cc2f0e8a30e239fcc2f0e7e30ca3ccc799186518de31b8c2e8e9730bc619874b18711d263a48c388e8f30bc3a38c2084fb09f4610474d985e30843a68c328ea7258c12d87810c2e1d4a4bfc97f18711e6e3cd8c328edb30ec3b68c328ccf199c61847958f2a30ca3bfc6450f022614142877e8ef3308c3bc8c308efb30c461d877d18451dee61d877b1845268e4d18c3a855b0ab461142ab8556308a3bacc3318761dd461146c198661b04611476f98461dbc61947ad8f5a30ca3d2c7a518651e8e3d18c328f571eac6194c4f985230746278c269187230c61a48c1918230d227cc54f12c60ebc27c4a1192c61e042a788b3130a2842506c963122e153c4c288b31419283e4b189850a9e1e0448b8a0e998b308c61c8cc518650c066158c23060230ca4f7cc37187627bc6154a07985630dc5038c32862b307461983151855229645288ab0f790ae6160871b0571394620383fb0237307408d8c26928f278c47389469c9f25dc4b988d11c9b253420d4e4b8df2122c175878d1c9324bc723cb8113672fa45f349ad9366118c4d642bd85ae1d843c540cf857a08e416080cf020d1c063808c1e92af255c45089b29c8b129424c84229c8723d44798c558b5a1adc62a8b2486bb07c41ae849b08d5390646788cd16a9330e4fe8cc29c7f233c0d786f3159d38f613582191c772a646028a82959f088467e89308cfb181c33e4a3d947a2b3a71cc1af04e138de28a8e3582861da415242338466307a532cb8714c938ce136826b01d6037c718c1ad015538be714892b1252121437988c49c5b25cc4bb8e2b929a38a646788d1118929b60638a6c9c4f1a6c39f87a89c4b33ec02f82b89c47069c08c838d03492316462841a95471be43c54a418e5a26fc3c44a338736149c1ef424596fa2e045208a3315462a1414f8245043538861ae841d14d60f7c70fc05101a2003a1c3c387070200ac1a4468b892e1a2a70ec5030a22386e15c8c229c33137c27087529c2f009c0954e1582d6094c29c82be997312dc65c845b057936566148d9518752b9e5738c289c27366426c84a09bb7376c2b74e11947a2a2a707c49914e9383650189469c17090411f80aa9c1307645ad4e079bc625ca15dc2bb1845381615e8c229c07282418087aa971f26ec5c74e0187c237fe12581b719ad28be517823d153209b26a9cd53183d0bfe17f81590345334e0ec86e7043d224e42e8cd2873f224c1cf4df79bee308a4d3ca6d134d37c666b824a9bd325c44c3892c9b9f002c6e74de5968a2f146044de392961e5a693c923124a175a1f0c41b1a4e092a1cfc39f07c1377e6868a7491931a54464423193a608c26eec5131331343624a8d0c9bb714bc53a45018a0230ea6eac59b100617526e9c85d1ba315d431a4dcf801a02b25adc6b716b62eec0ea8a21000d372e2cd859915f21f8c5a58dc9990e18ca6dfc23f194136c62ba8bb90c6a368e6438b2e95f3198457c86628c87047c3214d9f945e300c4bb4d8b9b1636662b784e51b59362e24b8a749af301440bd46cf8b321b3c2ea4d758c8630ba6b8c0cd001d0f961f28c289abb28540034d4f801600340574d47985232e629c8cb88957127c25584229a2b157468a818a9a8728f4533453f8a7e30a269fcb2d0ba134e60518097001d16de02b85b69a631074210845714d60eb2694c3e11851346e4a38c36944f046c5134ce1854a368c1514cd79b16001a669c8cd12ed313641d88c2944f) (ReplayFast.packedGroup 6 0x7cc60f4091985a024460e4095985a025460f4093983e024c612408d983e023460e425384a6308a12ac25518450936610824d184519c63388c308cef19dc618415b9852056c60e41619852058460e41639862058c60e415d9862057460e4175986205d4614416f985205bc6184159983a0564611416b985205ac6114171985205c4611415f983a057c6114173986205cc611416d984605b461842a98552308a0b2cc231852059460e4771986630ec3b88c308c1f183c618460598621814617466f8cde30c2339c673186119a63348c308b6730b42d98c3082d330c461481691839225e6188897186933a669a8c3a913f30c461a889f185105de6188c2902ee308a0b3cc31183a059c611489d987630a444e8c348e8730cc3a18c20851b0a34617477798761ddc618476b98621dac619463f8c7e30ba31cc639185d18ee31d8c2e988330b460e8c41185d327661d8c9d18651e9e3d38c328f531ea46194701985a1c0461942238446307a115c22b183d08be1178c1e8bc3178461645e78bce30b22f2c5e518591c0e61b8c330e06307a2edc5db18591bfe6168c330dfe30da384c78103fe16f4384470b83fe1e0448b870a8e0f1e042de89170e0d24de49b8c36927b24f461b4127984230bc0938c26823b3084617811d1839063e0c78c1c87730ee4613427f84fe30821dec3bd184d09d613a8c20821f309c0878c208217309c0858c1c822b308408a8c1c821330840848c1c822330bc0888c208d2730b460e869318611a3e6198c310d1e30b22efc5df185919b63368c308d0f30bc61686871861320661a8c8118391a6e6178c330d3630b2354cc33185a1aa460e4cbf986636dc61a4c7998f23072348cc35185a1a446184c5b986a37b46174695986a30cc34a8c308d5b30d461986ad18391a5e6198c310d2e3072509cc351afe307234ccc35183a1a6461842f39856308c1798c2085fb308c60e82fd18550be66158c2305f2307a17dcc23183e0bec61942f79846307417b8c1e85eb308c61082f518650bc66108c2305e23072177cc2118460bbc60f430d984230ac1868c32860b308460f830518550c266108c1d061230aa187cc1d183e0c3c6154313983e30ac1898c32941330cc62d8c228f3f1e7c6194197832e30720c6c18d183909ee13d8c2084f309e461043079842307c1838c328607308460f830318390c466198c1f06223072185cc3318420c2c60e4195832a30720ccc1991839066e0cd8c1c933f267c61d47918f2230ca2b0c561185525e64bc8c388f271e4c619479d8f3a30ca45fc8bf186915a62b48c2a9343268461d4a05986a33a461d49ed986e30cc4f68c3a93f330dc61c89f91865279e61d8c3313ce30e2501cc37186a28146154a01986a30dc5018c3293ef30d461b89f71871278e61d8c3713c630e24fdcc37187227ec61549e9985630ec4f48c3893cb30d461d89e5187124e649c8c3693ff30d461c89ff185527ce61a8c3b13e630aa4f8cc35187627c461949fd986a30cc4fe8c388f431e8461949f5985630e45008c328adb15b4615456b8ad630aa4c2cc2b1866282461a4963985630cc4fa8c3a9223245c4c289108e1b245c2de81ff0e1922ce48b89631166153c3c08a12868b0dac1d7834486930ebc1a44131875e096c0c08617026104ae12d8617030204aa64dcc2919363072096c25b075e185c0c0812c863b096c3c082850302153c18e431984b61e040ff828503020c62190c25b0f0206040ff854f064132c665f8c1c915f19144598985115d24564c289148b7316f42dc45bb8c8a16ea64bcc3b192e30a2477c96311dd19fe33f8c30916330e461d8cb118650f7e1ef8c288b6b30b42da8c2e87830f043228985116126de4db8c3a996b30ec6148c31196a30ca27dc96304b6153c27d431b8f02096c0ff854f050a0c6a653cc391876329c6144283850630821d3c3a718510eae1d783aa99f333e461343d587aa30a21e9c3d318510e8e1d18c26873b309c1ce8c28874b0e9461443a9875230a21d0c3a1184d0eb61e083ac9307260c61c43db87b630a21ecc3d918510f3e1e78c2887a30f4461443cd879a30a21bbc37718490de61bc8c2486f70dec612435f98520d7c612436786d60d9a1b4c3c106d10d961b28c2486c70d8c612454d87820a144c2854c9227245c48941fd850a07f20fcc1ff050a07e20fdc1ff03f507360ff825b039913fe12d8963075e13fa652cc3b194a30a227ec9630a9e096c1d784fc896b07fc2a7836b096923b64b1891711d912de48b81ff0a9e12da25cc91706d607fc25c44e19872138461344d9984e1364615439b98520e6c61344dd98721374615496192c230ea12bc257184514c66158531187514ee61d853b1851152e2a78985050a152a295cc2b0a5630ea1ebc3d71851149e6148527185514b6615852d18510ade15b8c22856b0ad461145658aca30aa2b1c5631855157e2af8c2a8a8b30ec6118545185114fe29f8c228a7b30ec29e8c228a73308c29c8c288a6f30ac6118537187514d66158535187514ce6158c230a6630a2297cc2b0a5e308a294cc2b0a52308a18bc25b0a9e07fc0c08285062d19ee33d8c308d071a0c61846858d0a30c265ecc33187630746148cbd1861163e2c78c2e8b1330bc2c48c2c8bb31764616458b985e162c616458d8b1a30b22c8c6170b7a16422f1c5e31859)) (q (ReplayFast.packedGroup 6 0x152c61d82e50dea1d7400689c7083a1e2c5c48b17162a15742458707185530ee17881091a6d30e66128c2f13fa271c20e806701520c7c66f86f502b60bac24588c30d4a1a640cd875d0f162dfc5c48c05162e2a6458a8a8b043e074c657855d01fa1cbc2818515186f09b461ac23d1c352a164e381a9186a019c0548cdf0dea0bac2458221150a2fa45c088c30d321d745514c35887a0e22619cc6b04e130be21d8c2f118130c664d819c985f347450986a5183a30bc19f87d901361642617cc1d067e0e22616c6350c6615d43f14c2b847608dc0fe82f698530bac2458aa31c8e24c2613c9e51aa9309620e88e713ee25044608d5518471fbc48a4c218882073a60fc40509d9229661888a518510ae615c8c22957739446104947986e30e44a38c3a935b26b461d40cf985a307c0678c2292af30c461c89571875245e61b8e4518550d7660f8c2518520d746114781986a30cc6618c388cfb30bc33e8c3086d70dac55d454f9856309c7078c36848b1e0412241ff9852153c0ff89171972308a60ecc351ab230a2255cc1f095630da526cc35186e38346194a17986e308c50b8c2a944f30d46158c231c0630ca4d3cc2d1a723092322cc2b184a30e45268c228c2f30cc6108c27183a289c61a45bd985e30c44d38c3484b730c46a28c348303096c0c086171c2d08c60c08231186516de32285bd0b6d373e0ff81810b7a373a6c8cc3b1b2230d24d8cc3b186630d44d88c2299f707fc67d8c229c2707fc7128c229a8f351c6114a33985230ac5198c2695cf2b9c6134df9984a30a47108c2694eb30ac53a8c269bef30ac61d8c251c26309a6efcc271856308c6ef8c24919330d461888c91865190e6178c1d0c86309a6cccc271856366461d4d31984e34c4612439f986a309c1cf8c289bb730a470a8c2285ff30cc61182ff183934366138c2b1bb6308a1d7cc2b184634346124107985a041c60f4387875e0e1c612478f985630cc3c78c229bdf308c6178e2318391a2e60f868b1855293e60f8a4f1849362e6138c2b1876362c60f4d798f02185c70c8c269a9f0dac2de81ff1a9d0a160c082850c8a35e2626cc4d186937b66178c331c4e30b2355cc27185230d43558c248e7b30746128c35184e1cf46144d8f984e30a461a8d8f184929ae6138c2914d63092631cc63186915566188555185d26d661789b518690c7e60e831f1849180e60e8603183d02966178c2d014a30c212ecc1f183a0974611420d983a30941068c229b6f37bc61a403d8f02153c01e437f986230d41bf8c2e918f30c46118c2f118e3072080cc1d184604046184db5983e37dc60e4945984e30ec61a8945184936b60ff8db4990b30c460e8c8518512de660f8c29184a30745bc8c229aab355461a4d7b986a35ec60e4d379852307469b8c229b57307c60e8c291bf2308a695cc1d1852308c61281ff1a55369661a8c2f1b4a3072673cc251852309c6738c22871b30741c68c229b0f30d46c38c3899ff308c60f8cff1855366e6138d9b184935b661a8c37184a309c6b68c28999330bc6648c2c9b5330ac6d68c3a99db30846768c2a913730ec44d8c34992b30ec6148c951869358e6b18c1e9b1330d461d8d89186136766168c2b187230c46148da9186934ee69d8c209b2b30d461c8dab185534be60e81ff1a5e308a663ccc71875332e6148ccb1839340660e8d01184535fe61a8c291b3a30ea69acd95186933de60f8cf71839229e4538c30915730c44558c28915330ec4548c28912b30d444a8c3a913330d444c8c28914330c44508c3a914730a44518c3a98db31b461a48919862224461a488f9876223c61a495f92be30ea4aec95d187509ce1398c2085030a0461049a5934a30ea487c90f187524364868c36921330ec4848c36849f30841278c2284a330841288c22926724cc61b48e991d230da475c8eb1871239661b88e5187125ee4bd8c38855f0abc61143dd87ba30a2485cc37121630ea0fac1f5184513d661084f51871239e61b88e71871139e61584e71841071e60f81c71841072661081c9183d072e0e58c1e83df307c0f78c2283e3307c0f88c228937309424d8c1e844b089460f46798cf230c233ac675186119ae3358c308b6330b42d88c30996730ec61c8c37186632cc61449599876256461c48ad986230a44568c3a935726ac61d495b9876256c61c45439876150c611454198761504614493b927630da49ac935186d125e6158497183d12b660f8c2b095a309224ecc37093a309224fcc37093e307a254cc3709523092251cc1f094630aa253cc1f094e3092259cc37184a12cc60f44a5986e12946154499986e126461542298452307a258cc37183e12c461544f3987213cc61344e5984e139461544e9987213a46154caf984232bc61c44ef987230842778c2a92fb25f461c4981930230e213bc2771841137e61084df184d138e61c84e31841136e61084db1855159e2b38c2a98af30b462b8c348e0b30b461b8705183d0d0e1a18c268677309c19d8c2486830d04612433f867e30921dbc3b7184d17ae2f58c2c995330e46548c3687030e0461243838706309219bcc25066e309a19ccc270672309219ec33d1849125661584951849128661284a11855318661b8c611849337e60f8cdf183912be61b8c25095e30aa637cc3518de30ea31ec63d185d19063208c2e83e7) (ReplayFast.packedGroup 6 0x269c1c14b158a6a0f92268cd2907ca13441d5412382461cbc3968b15080213ba58ac12312f31cbc2dec72d05610e7e0878121001d048e39281230e623b2438e84ed09c213cc20683f5084616f4636839f12f22302306c8f5118916f62118dbd05c618342368c610936116c22b89df0df20c84735839d07760edc1c185bd1a6a34c444f875d0f162e2458b8b150aba145415c45bd87aa014470f85bd005a0a14320871f0e2e07fa735c3df07ba307419d83bf070629b60288a6c8c1b36f46cd8cef07020ef419d8d8f11861ef41ef8c5b0d3a118c735439f9b7a31b467c839f07be210c6a384570c0a18341428cee8e3b101420083eb13fe137427484a1084636f4296871d13063b461c387d507011c762118dbd070e0e041a087d70e3a190409480cb018e0f72767c1d119553b361dc83809d9733e43de4ec9880e3af61fe84ec86d71f541b541238246101c6b2c3fd09d5048e75c8725024610041fa81271aca3af469d84f11b7a366c69483bf07be0ce419d8ec91a8d319663281ea9d93230c6778c5b0d3a0a140698ec78b26190275ec127056234ec278845708b2127422e8a6b07be034446188c1076e316c50783831c3e0a1401686410ef61c744db4d658246100409383f505da3ae4434889f183a22743558d8f0f7e0cec3ae89cd08da0efc1588d3b07a21ca4221849b093a0e0c37c8aa3188e019c4d38b8917062df45c28515162e2f146088b8715162d3c6078bed043e3af436b8c75027e359275ec99312ce24b2091c7251d7a3b0426d81229d8b020c0c5412389d63ae41f58c1d18da048c75f83811d8a1f5c1d580d90c813b1660e889f070233bc19f87d7084635d4320852d117e15bc1ee82f301a60a12091c1110246003c1d5835f070233bc19f8051084614b41ee4ebd9d7a3b0e1f584ea9d7b3af4760c49519d93af675e8ebf9b7a33b275ecebb19de0e040158e1e94cf2c5c533818a9d7714b46764e1f87be387c1f24eb9881a3ade20284ea9d6b1fbc6778eb380a611aa758c4e709b612841c34eaf80a202b2756c1430cc13aae38285f09d470cdc25383849d431fcc1b34c3b894a239c4fd8d1a95bb0bf461d840915b9327e43c8c9e9d330d2c0324add85fa0bdc61d8a09032e066416284251d323a847518add1c07283c68e4add81ba380c56e800f07f6042a56ec03b0e6227643c68b7f1712301458b8a991682300c58a827104da06ac0d789d9090e314c2ae850f08362b745718ae517e62eec5bd8b1917962e445108b5d19ba001c4a5898f01821adc3c38b83178a2ccc3178ea90f6a16142cf8807010e1752754c85d1d4f1f344bb4ea5913e230a701c73113b2121c06e86db0dee17cc2f8857107f6042c00785b30eba1e245bf8b89180a2c5c54c8b41162a18bc2ae85f91c053a8e74f873113b2121c1c686f907f61e345c48b17162a15741f78503113a0eec5e14ea189fa047a74fca051a393a764968e9b931225c274cc3a905f93a5e4f28d1c9d2b26e468e4c3b9412066417e8c3b1d1726e44f08d1c98773a2c5c48b17162a30ea749c46d07113a462ca85ec9d17065c50482f7086e0bf41628e8a9d1f0d7c2194e8d8df23a12745c41f07521cc474286f90f193a2667486829d0b31841c44e838e1617c261dc43705ee28240cb82fd058a0e3474183a90e6203742128433071211b4254855d0df2140c61d83e906be003c05880cb178622743c68b7f180a2a647014c3b8a060e3406e810b1876003c1e283c30a16144c282803b00be106c5718bbb14423a12743c77d0d053a163c68b7f170630145e28a99169e09c413681ab047a001c16180c10eaa19843be4e8388060fdc740c10b187539fe60e88c29cfb36444614e7b8efa1a026abcbdb1aad2b1e6028ac69cf307ec1614e778db61bd42f94e57858a0bb417282d91cae069a12ec2c505da0b9417582d9011a097273ac7031a350976728825c9ce716243ec4e718d3a230a737c123001d39b619b83809cd716dc3fd4e698dea1be46a94e678efa0f8a2c8c02d0b2139961b08e5c9cc70e24730c05506d1397e3488d1c9cbb10c421b83809cb710d421f83809cb3140c289851502ca0f9272bc1a5022a0e3272ac6db0dea17c2729c431071139460848115001d37764448ddc9c8b07246554e279b222302712c24d057d388e3848d1a9a4b122c4ef8d24950b26e44fb89fd09161bd45424433870610cc6774e21822e326a70cc36107010ea61d484f29c2f0bdc0d24e15880e35ea707ca13118538364d383889c07142428783e104d935664e388f313352e865e28ba10fd935162cc865a985b18d42b98c2c9a73211c45e882f0c65346654e8b45978a2d125f3cbe717d23052661cd19031532e61b0835f0f7a003c01987d89877045c18f8c39801e30be1af8382875310c41d44c25900624ba5d9c0dd01fa0bc40ce48eb8a122eca1d4c3fb080610041f48425184a309c4e38c2f13fa0ea460e889f11d60cfc3ec875d071215c403380a919be1bd4175848b15462e245c18b17178a2c545458b33043e17442cc859d0aba314c5d9c50f0a2a2eca56fcbf715be106a1d4c3e90802100c1fd8c2718720ea464d833d07110ea61f4840108060fec6138c3907520e24677833d18570d7c0074a858e5e34921d4cc39184a30bc4fe88c3150a107420f869914260e24677833f06c21ef41d48bc30a06))) (q (q (ReplayFast.packedGroup 6 0x28ec0124a2d945a0092518ca35004928665188024800f28640034ffd9b6a042c17b86031eed187630e8cde9d8f1ee47634fb990ba3ee2542c2dd150935b62108d6c848b0b4c1224e3385b638ca6ddc2d31b75243648684ec87a720f41e94eb593c6260a692c6f91a4930a64ef8c288e3b0ff438e436586ca3ad2725c9df1c953ac675884ea9967278c6594c8199021ab2118c9b9046131e61668c78993332640b24fd785a63f5a7fdceff1f9d3dfe05e8f7e9ef73dec7bb4a1785e6285a7fcc9fb1e093be616b8ef89dc702147714daf881a36ba6c4ca051b112ece07a8bb29a031d846804e3785aa38da6c3ca131b0d3b4672d8ed09997144c6654dcd8df237320dec2d9037933fe17c8cfe99ef122c67b4c4b93b6312a7eec9f51fb93fde3478f229fab27a47ea4fd193d23f427d1c3051f453cbe5038f2e9e4f0bd47934f1f93de3c7a7fac9f919890d7629f835c9fe727b464e4e1588123852458c9e71161190e35286429caf27dc6d2425d84ba395a7f8c53317853fbe2dc867e9fdb36d408686029fd70bcc67684970a5e15ba7f4cc711c593f9e38b8f149cdf05c40074111822239ba7f2c1c705053f8e0f882c09fc314cc0bb83e49fbf05b40074fdd8e820c4c7904fdb966e17fa5adccd316b6087a7ecc3e501a20eaa7ebc1d90eb60a927eacfcf09d236a27e9c1e305493f4627484dd1b5212842b74fcf8ade3f3626e868a9f970d241c14fc983a60a927e3ccef1f8b019c0c54ec188be33b275dcec11d753f0e2fa86329f8308fc7d44fab892e3eaa7dfc23d04d92ab62dd85ea953312b47064a8b858e3eec3c38241047e2dfc5c48c05162e2a645568a8b1f7b09c415282011f513eee13682a3199e2a5a7dcc5751126379431a436d8a4226ec163878706da2df44798885180730446014fb78ade10c427f842109713ed60d582709f6716742ea4fb18c6a368c2eb4faf85a627443af8aa29f5b33b424a8fab8a6215ba7d4c2c7043e08840eb81d5035a06ac05544f78c6613dc31a4fa78ae6175a7d2c9bb12e625dc4a58e41125e2fbc58b8a8b19a6087c0eb8e2d937638b2727c8f7125d303e655843903a1300e607899a97232b8c08c810d19362e1630181a495c7069c0d1815b0c050db64dd82c70df21d84398878716fe2e245be8b85180a2c5c6088b8718062a2c57a8b6b17da25dc4b988cd119e252c6f18b550f6a07645c58b910db22fcc5dd8ba515c6393c23c851f19a624bc22a836d0b8a207a26bc5351f0a26bc1f280d109ae0eaa7d1cebb09b61a2a77fc52d0a4e3bfa53ccbdb14f13e862568d531f3f0d846774f9d8dea1e327cdc16f001d3e660498f9786be33ba7cac58b0bd93e4e479892e94371ed42d68a1b17193e463f087b5103e2e2c5f98ba49d773aec2b74f8f8a0615ba7c6c5970bd93e2e4e8872d0f193e264e282bc9f0f04cc2cb867e9f0b14d41ef4b1f97762c7a7c1c28d0cf53e066b585849eff050c09d8f179e2e18027bec91b132d3dde0d28f77034d3dee048809d071a003c08581a29ef308347b58f77822e0e327b7cf730c0606947b781a69eeb045c0074f73821605740d14b5d96ba1ada5a7c8d112ed2cce11081d51945187603380990c06029c3c4810b0dea206c5c181a3178a04cc64d815d169e2ccc4448b410cc218742eb4f7182163dbe08b8163001d3db631985f90bee2e4a7b5c1a50346042c18f4f6988f23d9e0eb821e9ecb38a44bb4f5f85f23d7c6864f638f121e343af86f50d213d867268f5f89b21a2a7aec8cf0b093d6e2568cee9eb3243c53a4f5782660f927aac759194120464088c929ea734740418cbe9ea3252447889ae942b087c669822103ae07540038a1514322fcc5fb8a6917ae241c49688d1119e07127a7c33707113d36250836114653d2e17e8f469e9318cc31a85f70bf215d42bb8b929e8f153c686490d94ea13944868f4591de25027a1c54f1c9b15bc2968a749443075c0ea81d9000e28645108bf717762f5c5718e4d19d539b61b08e6c9e8324544a04f3f847e10b466a4f3d8a663cee17c856e9e73108420e84fe9e6f31a452f4f35960a148a796c3091e593cce17985331e393cc634a889f18fd2b2658b8ac89e5f0c34796cebb1e3912962528da89e57069c0d280c7025e00240bf4f2980a205fa793c7431e4b1dbc3d44f238e863c863b587a89e3f3c742988cec9e3b15bc24c8cec9b1b17e46c64f1b8dfe17ca78cc6c500460712572cae508353c5e2498b3c942f285c6764f1584a23812789c1ad035e23826e5cdcb0cc53c46013812e96832dfc5c18c05178a2d0459985d50b3616646164f0f82c616e26becbf31af932b60338cac9abb2fcc6ae4f0d8bea1c8a51cc6010d6e28e459b4f0b846a074411c802904693c260b686809df714a477d4f07847a1c8a782c2fd1e07285c780c4dd1dff13a42114efd8e12352a77dc52f08453be63b0852102820a8a77bc69d1a393bd62368cee9de725644c14ef18be217cc3f887d70f793bbe50289409ddb1f5c2c94eeb89960eb2739c33b1ce53ba638382389c4f28147134ee78c0a210a772c9f711813b8e03380831dc3126c6774edf8e6213aa76ec72d0e62049a1e9c35f07360f4c2508381066e0cec2118eb50f79186630c85d09db710fc3ea83489dab149c76a4ed9881a307a76bc6830e2e19fa76ac52d08453b4e20082b09d93) (ReplayFast.packedGroup 6 0x2c4003506b8d4a3a7c660905d023e34744f88da504ba18fc2fa908d20d542463ba87a8a11f33043528ce902ce1df4463868300ae1552846c9df0ebe1bd43c58b831bf6230c44e8151113542065948bdea0e3162c8364cc18d4a4174660811f20e13306840905d023e1a946608a091bde068c845838c99831a9482e90811ffa3a7c37d906b1b4a41d408f872513be09743c68b891706334470881bf118622746c8906d0ae2163c1c681a1034609f4033855d0442087c2e8850b035e3302845c02d20d942260d081a300ce0bc42ea8221043e175c2cc859d0356114c2c3908783da29fc5915081a0ba047c352908120e1421618d80a6a10341ac82e811f0e4a36943528e9f20e621a444e8c631b224204841c9f11a3942060a889df05b21d7c37a8787171228f41f7833b077e0e2c1e58b8d0696337c1c1507f8b3241f6283850d1bb22f84483437fa01200ac1bf907b9dd60efa83cc1671cf541de03085eca0eb122c24482f719be37ba839c6a5118541c64618d9120df1624836c7110c7941ae352906999d2230a833c82d12e5419644e88c2a0c7233461f5061834e068c0ad831ea0bf023c0b081a0a0bb3694352905b918641661f4889c894708cc25181d09b4b27cc6d2505792c60c347d650558eda1e8a829cb3b158541462938ae6a09f124c59e85fe933b2b9462e88f70a3e252c4ce504d8ee616a45c3504b8f161e2437b87311f4541267269047892a29d2822c6db0dee12c468d50438a6a325c5e150419216352a81fc535192e0f9281ec0830df640ca81dc3e507a70f4c1ee50398e2e1ea281bc05b00b211aa759c0551d65182630485b4a06b0d841c15033902a175a804c051201140c61ee8bc30fe622ba817c8e50b2540b643a886f18b940ae6de8f00a0532f9c4c9460d926224a423c860ca04f1a1c2c48638a04b12b47cc502380120034094502180120034094868d02c6023c0d2501f8232043400748a782ea0d7c1f248a1914e22843de432596ba2f7c482402583560c94012501d85a61e1c5c482b320370a8c152823f0482075c055497d93d213a426e897d135a108a80cc30f1fa92ede0b1815d001d22364468773176d405e4e487610f11405636185869b0b1a246c24f838d0e3e0a730c80b0ffe288a61dc4af13f6352c61d8d1b2022239423387f706d2398400483490711404e4f78df6a0233b4468d500f8ed60a34672500d9a92167c58b500b8346069c339816302ba18f4804c02d001d401e04e80910322003c303863d0bba40163878ce4a007068c0d3816302ba400604e800e9fff181c339831f0341341e37b8d0711793cde0d181a702ba0c7a4d4c48d0df638fc4d44eed99ea35d26d9c66f0c7200cc2c48db29dcf38a47178b5d17de2b9424281ad085d324639b81af119e32441344db38fe216cc3de800f107203243914daf9e6e09c2692c1af0de6233c3648a83043533d61c48cef0fae33d2614c815103230462578388980b1dac602828d0e7e18fc31c80c70066003a602c05d1f052bae28d8aea97ef0a343b5868095d709045754bf5919a25b2575c94d15d52fce3738be991ea24ba5edc73f0c7d2f662c58d74979f162c146863c824b044c092800e979b00dc7764bc580b633ba5ddc28d0c7a18fc2c585890e1e1c4c33d805d0b62003c3de80d11dcd2ec62c485ec970b0c3c5c24bad851a19fa1d6c02b005a0efc31e84d90c0a0eb25d5c30f1edd2ea62a7856e974727bc5cfc3e3173b242c53a4b9b82ea0f940318682973313945354b978e8e18fa5cac3611c3e33ba30ec9c50c392a1654289fe921b1edc4864b8d85d634925bdc6f9185108c64e782309613278c6d74afd96122bf256dcb0915b529ce5848a72956b2c2455a4ac596122b1253fcb0914fd2d765bd8b5c96772dec59d4b2996f62ca2590cb7b1641296e5bd8a5a94ab2dec52a4a7d96f629f25c5cbbb17612ce65dd8b38964f2eec5934ad797762b5a558cbbb15612b065dd8ac095732eec55c477397b61dca577cbdb15dd106e5ed841a970f2f6c6d94b7397b62f625b8cbdb179d2c765ed8b1c96c32fdc5b04aed97ee2bb2003cbf7000d2dbe5fb8bf496bf2fdc5e64b1b97ee2c6a58bcbf316bd115658b8454885f2c5c21740c5962e0312027cb17009d009658b802495432c5c55046d9970e1b6257fcb8715fd2d465c38b50953f2e1c54f4b6d978a2db2518cbc514612da65f48b6896c72fa45b14b5797d22d5a578cbe915e1292e5f48a4a94872fa45214a3b97d228ea50ccbe9143120de60288368fa330143e846c9980a1b22263cc05098d29266028a48947f301451f4a2d980a28b25b5cc1116d52d9e6088b66960730445814ae998222ba251acc11146920de5d5883696db2eb441b4b6b975220da3f6cba30fd92da65cf87ec96cf2e743f647d1972e1f425b2cb9b0fa12d8e5cc87d08f6b2e543da4b61971a1ed25afcb8b0f691b665b886d896b32dcc36c4b5796de1b62581cb6b0db12c065b686d88d932d843644aff96ce1b2257acb650d912bce5b486c895e32d8c36446b796be1ada577cb590d6d2bb65ab86b6898f2c042634aeb9606131a574caff098d115657a845495c32bcc22a4a4b95e21152217caef085d2926574842e948b2bb42174a4395d610ba20dcae10835031652580c4947f2924062404f948a013a51dca43009d28d651f804e804b)) (q (ReplayFast.packedGroup 6 0x36e42c950af979a0efa805c32907d2047c3528d1d11862244805825b0f3635d431f87d70c0e41ea856c311011a0692855c84d10be30940d7873704e130965ae8b55184a3172854c9fd1a39429e4988e41125d428624583b3092601c45ad43b3835601f4110437f919e1cdc4bb43298d4a0ecc84b83b30d4a0dfc086901f065205845c286f7214200ec08e82cd01ba21043b089c515462dfc5c08c6911a6428c6ca50a596422f4a851c2cd0e6229e61368271047e328a469c1d90b3223d45ab4329a1420ecc1bf901f0076047408f88410d4a425c44481510a420b343b089c50dea1e2c5c48b8316fa2e041598dfb1a220a8c15286630cc2266c4cc8241047e1b5c2cd883111ee413c2ff8b3714f21dcc577841b03d60ca40d788d3090a290a850c3b306fe407c01d811d023e043408c80dd0d4a2edc84b8b850dea3a941b6c8410d4a425c6ca8521138a0b343b0873106da1e1c426885f16fe2df46348d1104e209b40d581af047e124c5c788850f690ece1bf811d059a407c08f88410ec21a9428a89cd0766428484786f50f162e24668855d07f611b42458f98a1430dfc84fc3e9023d0ece1bf811d023e21044e68515203e0b3408687610e620fa43c48b8919a215741fd846d063e3e5a1bfc37f07661a940d1909d8ad63472321c9990c86252c5115099890a39f60d682208c87266c4cc8b8f11ee25340d7909914ad0ece352837f0346068442087610a2a27341d9908f058a1bd43c58b8919a2190c66f84890ab9190e1628d40876739f4352837f0346068432186f70765190e352837f034239f40d186430767180c0468cdf06060ecc627843709f610842648ae71d42230a321c64310822734352837f03460b143b0878b171233440d08e7d0a2a157484dcb7d1a222e0c6fd88410d4a11c423e8487063e230c0588869183a26643df894b129a106c52b8b37144617fc2cd865a9cfb190c352837f03460b14420815121360c3c37b8e951cf9426e32181510d4a0dfc0d182c510821d844e686731cfa1e2437a86f7060641ce68e873113ed190e3528ea50d4a190c6ca88410a421a9432190970dea27141bf81a306120c3c16281a100ce1d84398878717122df47088d1120e621a412d899b13321efc47b88f3129625345c787b5035e376484cc4850441190e3528ea506fe1a940d08643136b0fbc66f46438d4a068c0d0831b07de023c13e855487670fec66f437f90821a9409983b306fe26d484b89c50dea41ac73e815b193634742b581a72012422c321506b859a13aa73ec7610ce61e2a4dac37f076604cc42087610d4a14544e6825d136a2e245c1867319a20acc0df815b1936326415280110aba11b42248e7d090e0dbc23d837115c61b3c181823f04822b9463d8b5d0b3a1ba42ea4e7d86720c7c1c44a8b9b7a0e124dac6a504ba21044e687890f161c9437a86f70c7e347406989f70c061cc473e467397122e0c5be82b31bf6164e688909a86ff0ecc09988410d4a05745db816302d20044290837f034e0b142c98bab06121bdc27688410d4a425c4e28bab0ec226d43c38b8905660a8c152823f03aa40745c3848514a2040c54545938d4a0ecc0ae8bb702d20dfc0d386730b261c9442089cd058a1d848358b131a3e1e1c37b83ef0672424e2598388a0d7273416285210aba0fbc2368e3186720e22339c6a520b6164c4bf8d1c8b2718fc33988c287672104352906b2126425c1d982c505a6069c57190950132034c31e85930f721edc1e088c29ae70024005817e8767424c83588410d4a36543b08133138a1bd43c58b8905662e0c6fd8b7d1a22426c64d801102b642545c089b31c222dfc6878c690766146c28f8d7306121cc4718829f04d609b40ea81ad01ca02aa718c51f0a360a2c11f8e31090a4262718cfa9043a01c47184d7382b604cc0d390612012206c246863d125e17d44c886608767384415986f5138a1d8415182a51fae07540eb8d730e62090480e83b31c5935ce18481a71ae6418284dc8890a42198c33089990546166c2ce85f5018220c431e85ff209e2cdc00887730f7e164a849d06b10821a94849908f04ba273428a81330ec21bd43c58b89170633441598dfb037a0fa464d80110aba0fec245847f08e64184181823f048242666ec8ae5167a31ec2ce86630cba21f42ff50938d4a097442089cd0a2a1d841f490931626347c3c587890dee1cc41818ae2a127326c2ae83fb08da026c67783db118541ae352906b1b2a1a94835909702ba42541698bb7002205a40b18133108226d484950979406347284ac30f0c06069a849c5210ec226fc37a878717120acc5c089b31c223f5c8498309034e3cdc6b9c067103612341108d731261424e2908761137e1e1c5c482b3054a075c0ea8fd705460db4120901d076738a424281ad085e0ecc54549b58d4a1c9439889b50612069a847c9f71a3941ae1f48168a0bb21a4461505b8d4a380c4204fcb8c0639f618181a69b4b1c2c2da48419b4a1a94420905b023d330621b834690831a944208cc1188239f2775c4331f9529ce5398be0908333046d286a51d3e4174321811f0ae218fc68e89b913e2279483590751ffa423c849838d02ca056401b83bf10823baa849c6f504ba06840d1806705e21cc47ce8b8d17122e0c70881bf043e08842e885d7089a06ac2cc859d103607b418f8a77211b) (ReplayFast.packedGroup 6 0x3ed27f7c1f902ca1a9444f86071e123fbc1568b94a0b7273437b855d18a6088410f83b30a1e06b47a5c1af15ca31ec0ee8b5c944b0ca40fc905b144a280c7a54a2587de07e4352884120b6047c4e68a2505e2144c12e832916ea395c33e873116fe2e245be8c6919a234442ae846d08e211f4844875d1bba25345728a5521560c7c05883e104da09ac00d8102a157068484fc38906720e32844c6a51186395c08f81f9118e225c12d831f011e0cec1df838107420da420e84faa0b70ca435283e9212d3ffe17881a28cfb0ca472b86a504ba21044e681f916ea1bdc10682f10e621e1c3aa875d02ce231c18f808f0c0e3c2433e88970b710ca60fc86a506520bf46f78fff02ca14cc0d1810d023e407c02a805307ca0f7470d8c6d09ab13541d54fff86521a940fc82fd10822714512811f0d4a07e419482fd1bde21044e28a25021a0f9c18f4a259bde2dd437b820d0346353c099816720121d74444863d1aea17d439286611b861e0a194c329144a047c7f6c3fb03f2059480f811f021a046408e86a516ea0c7c1af8def15ba351c1f283dd18da0eac21084b719dd2dd617b8fed1bdd289684f83288f3706bc395827086531a9412e81f920ea1bd442089c51b6a0ca40b281a10346019c1788a250f361d743c58b8917062e0470881bf136608840d7905b16ea206c2eb8b7b125e1f348444b7582ca0ea418f8d470e7a29aa512c1f90d4a0ca40b281a305e206840338db504ba41d437a8841138a1e6c3ae878b17122e0c6688e11037e157462983b32132088428783fb15ca06bc18f8b211a2e02c4512479b8d4a3a94194c6a51a3a1a9442081f90f36283c194479b8dea41d4289825d138a1d7437ecd510f150ca635288c30d4a0fbc7ff897f0c7d07e642086a5065207e485585150f36037408e811f203e0b2c01d80911dee230c4dc8a0113ee21a437e83e90aba0fec2368f968dfb1cc43b08b0d16162c4c6348d111a3e09c44cd87870d761b3457690a316ea1bf23cdc32903f242ac3cd8a011af542ae5018ef68f370ca4352879b179e42d485580a6a18325344cb50b583f21a94194879b179e292c38290ab86361d1c251479b865207e4352879b014e1c1475581a1199201745db88c320e31fc42dd479b8d4a0ca485586a5065207e477b88c321421e6a5b9c60704b6162431e479b834e06843cd8b7302fe016c02e85f1127a0fbc6774b7381a609f431f479b976e19e47ca436d849224145b98a8e83f31a940fc900b03f20ca4352836d1a3a1e6c08c810d203e326c04881a50f4242e274cc8831ab11e6e0fc86a506520db468e8bcf0f36128a525c1a10c13332464d436da13e0ca485086a5065207e40d081a71a3a1e6c3d0863f01a618220fcc32910821a943b089c506da347485a89ff20e2037408e8119021a407c1668731193600ec0488b850df21e1c5bf8b8118d209c413690a3035606b4120823f03b223d463d8ae516ae110c23c851f1496165c0fc8e98a0e342d4352832906da34744ff8841138a1d842518bcf0e4a0b1418783090df21e1c5c48b7d1c2234448388067012202a404e800f091a230c0588fa910d2146c85bc94d133141c60d09071193542d6352832906da42d408e8119021a047c80f8c9b0122069418d90b6a173230c63685b4a16f024435288c318da16d411783fb1f3142d642086a506520db4803cd1d141e25fc2514bcf834e068c469c09d1935128e3528c411cfd0db619488410d4a234c06e811d0232043408f901f01222f3c1b6830f170a016425186db1b2a0b344e287610e62401c3c344a3894608e2803c2cd0e622dfc6348271035232ac776c3e709590db65e788d3203e00ec08e811f01ba1be41b64bcfa13e234a5cbcbb104b5234e19486a511a62e5c18780a7034d2e5e5cb88410652234c5e781510d4a365437c82cd0a4227143b087310f0e2e241598e110546090411f8d1d0ad6069c03380a9091a3ea25cbc32911a62f3c3528309034e068c048817f01a62e5a5e7c6a52006029480381a1179e2eda469c84106521a9446990ab014e069c0d08e0307de1d14461863f01a631342da822f1dd919960258664a15b29fc5ff50ab8636069c850c3ef0151234e82d859387d20ac2194c6a5065242c419486a52016164c19488410d4a42d406e811d0232047c80f8c9b215a42dc8548769138e0b2c28a848b0aba2c3c37d88d313662c3463490ab214142d642089c70a2a164c19486a5216a0b2c85c8769217e122c37d90a90aba2c2c5878b13199e33cc4d988d30766431415182a521864302862c133029a051c0d08d5b00ce08840d78c7ca1830a8c152823f048207540eb84931f5238a435b82012181430e11f824103ae3ea471485cb1261430639b8afea17f0c4457150a18ed20b2c4e3851509161bec2ae8b0d16162c3c6878ccf19e6234c1bf86b7214242f60a390bb847e0a8a85cc3290d4a2f6e1468bdaa16f1a942c98ea4a16b1a94185874d20c22e440d381a31a9e40246ba50b383d6241453f8be08b270ca42c986a52163280468e459386521a942c9900b930a34727decfbb048208fc5868b0b161e31a46678cf31f79164e19486a50b260b1416582d1023a1d340d381a30c06034c31f4593a13e402c19488410d4a0fa42c98311034e068c30190af81a60344857863c8b27271c24581510ed214842ae8b0b199e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e345c48d43031604cc87281450a660d7c1dd83dca1cb377c2b490d8a1bb074c70d50d991862b7412d805521ab0cec1c050c98cca401c25690c30d4a432472b84e51df629d40f890d5215e293c867c8c3219e2b7286ac2f9057130d60c5826d026630d2864c4ad05f2044c0928a4f2191430e03183eb200e199486182e905c64352861d00700c60fac35289c50246199437a878d16fe31a486c80670106062417c84ad2186435286cc063200e1a944e281230dea1e345be8d11170606fc5c48d431c222dfc6878c6907d634744ff866521ca03c41368271031643740d590d91185439603183eb1a3a27fc352853321aa15a467684431b7a434c6ea90df0266062c1d8897712e62334871c8d121c325344a58c66a1bf33b46de83dd07ca20f467684db1b7a0f746778dcf07552d8e63d8cd518ba2344215885f16c5436605d89c50dea21a444f8c1d0eba375409f87bf0c862e1c86c50dd847a04cc803806307d634744ff86a50cca14cc17c82bf11861d5405d8b7d1a222e0c0df8b7f1a1e271437a8869113e30746ea813f0f7e1c3c38b86390ae217442cc90dba1b606e41bf8c7b109a317286dcaef171e436654790d7897a092a86ac6a519da0d7446188991221434e44f8fe0a1a31ee43db83c0a19f0e2467787f3078220ec5e6863ca19b12b408890cb83de024c77450c983de3ba2863c22108f207b410d50c593fe1912861c271035242d6383823aa15736f4771509b8f9a4052845c993123225ba803c063080e401a83ac1bf0ba941ce2c39071963e31f2803c0630cca401c82f8127022604941fa8d1d06be05c4461889d183a283c19d83a90706351c52780531fd941be1af817107c9417e2008062a00f018c20088c30cca018c68e83f5113a30746c78a0f06760ea41df8d47056213841ea84230936116c7f6c32105712eb66e1865c8ce7295c55883328ccb1bd403182d70cca1a947c48b891706350c0df8673103602141f885d50b2e3fb406e818b0266050c44f8bac9fdb19cc40d80630dea19943528f89170606fc0428ef78bae15c4762d06d1ae9267662e8b21202919ce4ce86f500c619943528f891712350c16b86731cae037409288c3113e050c76290249caf347446185691b1d19ce4ce80630dea19943528f8916fa34445c48d4305661d844e282d70282148477c82a50ce603740938125031608fc01d808300f2356c53d88c310d2266c47b88f503d519ce37a86650d4a14840318141133a048c7c48b7d1a222dfc6878761138a0b5c3398d1d13fe230c434825b133626643df88f711ea23cc4a5894d0ee638a45d7886712ed267603181230dea19943528f8916fa34445c18dfb1712350c5bf8d0f18d21d844e282d7133933d62cc879696e7217c1bf499d80c60ff41f58d1d13fe230c434889f183a31b40a186630cc21efc2cc859d0b3617d467a818b00ce020c03c8b73095a409431e838919de0444018833f1b7a04a42118271016212ec6ad8c7b133a06ec63e4cf581c203b41d8904f172f20c44b94b7380ce020c2568cf495bb230c1c488418676096a352c9f31a39199603186f513be199415e8b8917062df41598dfb1a221a941fa88c30a2a1d844ef8869113e30746ac8999028619843df81bd10621dcc2628bf912a51a960318665141e2872332c06307ea4192251c337077d0d163ad8b5c85ff181c34041f98da6241a031c6a503f20bfc5128a0903f21a9417f8a2505fa0bc433284a30232043408f901f032e2b7477b88c307d242e460e8937127a16243ec85ed068a018c67744a385fe1a9442088c3094641bc60e484185fe07e43528a2505fa230c42090a1034121061c6816702be06442c590710bd919960fc86a505fe289417e8b750cca21040868197118631b46d24841908207e435282ff144a0bf43329006944b37bc048809d203e0e340d14665908227140fc86a520ea097428983e9023e19942ae48c78b662e5a332c2ff03f21a9433282f11bde068c04e838c8ccb2c4c68f8b0f19e62c2c6888db91082144c352825d03f241d45ba86f9138a0bfc46380670122027410f8221001e06bc461886916e61d743c3899b0e4a23dc47a863f18ea17d40a78664918f1a940fc8b750df221044e282ff0342231c1c6875d0b161e1c194c7251ae90bfe0fc86a50652282417f8a010e7e3c9217fc6a506520bfc80543498e7e1ea217fc6a503f20ca417f8a0907d205947f681a285ff1a940fc8a091bde047c17f81a3071a40248458d7486531a9419490970d4a07e45ba8a2502ca0d2408f81a305e20684033825d0652395c24386f710822734839878d1712384411081af035a087c1d98b83037e334482d855d18a6001428788eb14ae1b547f7cb1f1a2d395e18f873d11850d261fd83488cfb1d743c543498cfa407c01d811d021a046406e86a504ba21044e681f9144a05941948b750dee395c1af831f0e6210cc1c18cef0f1a351c191834908da31845bf8b8917060f941ee87bf097631a45638cd11bf621a444f838b01ee09b413883b50aba1d740d6884d0a1e295c5118d5b0b3602ec331467d87f607e43528a2502ca068c17881a100ce097442089cd06522dd437b905f1cae19f418f809b0e622dfc5c48b83016231a46688e11037e416c236847108fa3fbc3ae909b0a122b9459080f718f6167468b9089835e0f8413540f781ee) (ReplayFast.packedGroup 6 0x5ac866c00f149e38c21e9d0c700c6274437a81230f1a2e044d98b83037e2e246a18e1116fe31a407083ad18b6062c099813f0272433486d83d31036123440883b3135335ac4d443d38a662d8c092835f07a641ba86dc0e109d5433629982f909d629d40f88c34a18f018c4e886f502461e345c181bf1bf62e246a18e1116fe343c07083ad18b605140c590c7219a13ac07580df21b616743318869111227cc46050db89d637542498d5b164629ec86d8221043e06bc68b859903da43a62218a74a1b72c8c877897112ee209c3da87cb177143360a28dd51ebe27cc44484eb14ea198c33080eb01be110c2cc859d1c5a124c41487b5101e1f2c2eb50c780c60fc407089d10dea048c3c68b891a860eb462d8145031613945c181bf1c221d743ab89f31ebe13ac07580df1f1216742e885711182364419d88ed0fb13e262498d5b0d6e29ec0d790c696c72e6445f8d8f0ace4122426c0eb09d50386031840101c11c7612882be8253110c21140e1875a316c37a806301c203c417181290ebe050c38e80830316298c5c181230f091c7603183ad18b604a40a180e105c603c477b8f8900da01e442687450e3921363af86f513a21cc45b98b7f17062e046348d0f1bf609c4136823f109a198c32e882f209d213624985c10b8a166c2cc8b630d6e21341bf50c383fa32aa7c4c14305c61bd40c58a6317063e2485ac9f31aa9421e33286628e2f110c780412980c60eb462d80e101e21c5c84389ff1dee04a484ec9c51aa93fae6de83e482530eb462d8ef700c603840788717210e27fc04190c305c62a8c5bf8b8918d2350c0c58123027e04e47f583ad18b6018c07080f10e2e020c37a8b83037e37ec84389ff025217442b888c110d2196c2fa87450c813fae2cc8deb81ee1e6c63b471780c6038417180f10dea0be4867873116e62dfc634827103521c5c0338085095a42d238bc0e1219e1cc403180f105c61bd45b98b7f18d209b411e827116fa34445c181bf1712350c68789d105f23bdc2998129075a316c0c58dd507fa04cc09f8139095a0afc84e87550e1e1c5c32085710bae174440785990cae436a5b9c9d118b103861d6806301c20b5c1748feb117e3bdc1fe90cc81db23446f540e180c60ff486f806321da020c5b983ad18b6050c3af86f515462dfc5c48b831702048c6878e111a8606fc4d9818b1baa03840768245076207542498b2309de43a44bb8a1521df233c46685871a4d43b677b8063075a316c5b984ad1f4626e44f989ff21d2019c75fcebf19dd43a63af86f50f162e0c0df8b891a862dfc68781430316375409183b101da25dc4b988cf119a252c6f18c5d0b322c8468b4b7380c60ff45b950df93a213ba5b9c2f3075a018c77b853316e63aec45f90cd0ad2437c0b58ced09ce003c6de838706820e02866c533095a33b46de83e519de05ac52750078266062a094c063080204a231bc78b0f1a1d7439889e5218504a603183ad18b603740949007210e18dc38e50c38eba3552843c2e901061bd44e887311f3a2dfc5c48b8318d2350c0df879b01ee062c09f813909262c8c68b85990d6d401e77b806302520ba404183ad01ba316c08883fd16e6050c0c58a6317063ebc2774b7385e614cc83788bf1d7504a603183fd1dee0eb431b80dd18b61bd403184ad200e0b5c3af8143210e04a48618b7f17122e0c6348ac71a8637ec0c581230e3a018c03c806d00ce0eb462d875f05ae0374136823f219a23025b1cc7b18ba2dcc5b150cd98b6018c4348ead0712413c191884d106a0ed2861c2d70f0a3e24398889d0a6a40ac6778a6d07c904a616b84ad01ba26e445f89ff0f1604a43988b7f1712031c0658c690566350c5e182710316140c2b28cad0549421e2568f990221401e2568ef7075a018c17c90cd1e7a14cc45f8129018e032c5e14129949e04a401883889def0fac0314deb890624c2332c86911810eb60318665200e0eb404290c31d2a43a46f582e909d63474246881b0dea27cc4ff875d0f162e245c18b811c2206fc4d983b3043e17545f98811125e26a402588f7210d37ae874900700c60eb404290c31bd63a5440d86650dea3d7c4f984eb0eba0b8c3c58b83037e3bda6f5d0c3200e018c1d680851036199437a80dd024e0494171803b07e243a4875848d21da31fc44e8c1d138a1d743df878b17122e0c7088d43037e08841d9818b0bae1b1409c8deaa1db1234171808510361bd44dc89f313fe1d743c58b8917062e047088d43037e26cc1d9818b102226a409c8d6aa1d705c429982f903de0ae2874c063075a0fc47524cff99fe33b2873c1f119d943960f7800ea1b3074c16150cf85f227fc864cfcf0a5e3c02861c3ad07fa018a84ec9f30a6e15ba1d6d00700c6430c1d68ecd85c613aa2b6c5f50c790eb6803909d200e430c3328ddf0ad2018c86190070cca1bd435289c5219215b42758e5702461e345bf8c691712350c5c181bf1d9a037c0758a75088643146fd8d0f1186433c4348dcf21ca43641d650e5810605143ae86630cc216742cc85f5170e38b431e8baf105215c45dc88669d9b139477d8a7509d6395c0318083031630d40a281f515ba373c1d6c3ad015915b6031808301ba049487290e70a6634741af81710ada3b341ee50e780c6048c3c68b891a86062c0a28d1d0ada4362872c12501ba018c04190c51dba)) (q (ReplayFast.packedGroup 6 0x6c5018d1d18b6230425780631dee355460e875d04f603c4171827d1e7a050c0c58a63170630bc78088e51ff636f468d8e63845a33ba617c9bf209509f63df827d0a872394711427d8dee0b8c078875d0e6226fc3c28b7f17122e0c6348d0f1a8606fc3cd80f704e2062c0d6813f0272124c5918bd51a2e33742cd85991bc509ee00d8a031a3a316c6aa875d1182307443484af00c6285c75d8fa305ae1bdc2778ced04f609f44df8dbd0f160e045c187d71bf619042fa8eac87a71f544858e62875b117c2318ed1128103863848c3a816f242c780401b80c60f4c203801b0a860f4c4ef806305da03841d68c5b0dea02dc04186d70ebe050c18e878b171233441598c2f09460ea427090ab084530be0338125077a30ba7f7c63704e132b61dc83828c6f1574152846d195902de00d83d313be018c17683ad18b61bd431b875f02861e2c0918b891c22350c0c580df016e122c5c685071f5102de070854300c60f4c17683ad18b618dc0a189df0dea1d7c3c58b891a86062c06e801b01be03ac5c18dfb0566334418e84a30752138421184431b7a126c6cd8d7f0a2a06f42ae824108fe106c52b8b371ab6167405b44a39fde0ddc27d8337086239741df83cf09450dde1cd84cf077e39ac19d833906ee0d7c1b08c1d0f7a003c25180d310853fbe28184c90aba0a9427d846d03a60cdc21c8cab077e30d61ce8a4e8c6f006c2a183d313be018c17680e1075a316c37a863716fe2e245c18c6919a238446a181bf0dae122c110821f064242640d581af0aba074c2268503024630d406e820f1fde12ec6298db71aaa41bc86384fb13c9431e19b84311cca10ec1df838919f202b43de802d0fb13fbe7198a570b3a3fba36bd0c7079b0f341d484e11a8e1b5c21143cd879a05c40b58a4f001e43be19c90db877e132c1e7843309f50f361e684a71a8e13ec1cd8ae706ee0efa1e6c4a31a8e0f3419b8d9b077d128e6c78a6b17860cdc1ce8a4f07110f366a383cd0945431e0898125077a293c6174d3595ce108a698ca4f16c70e0c7518a518772351c1ee401b87a6018c20380e10562150c0708d3b1b7a018c771801a850b001c63d8a7715ca07ac4a688f5132d006e2a180e11a7636f41e989df00c60bb41d68c5b0dea006c3af878b1712334452883b71b360e7467c846d0aba0e0c63182851a6129461e9854301c2049c69d8dbd09e20efc6bf833b141e041660e88c08037150c0708d3b1b7a110c27883d313be018c17683ad18b61bd480a848b0a7e39ac1db8d9b073a33e41c1845d1a6a048c0c28f9d16fe2e245c18d0f1c2237ec0df8221043e375400d800501720414330865d10d2165c2cc83e50ff607b480487bd14fa1efc3ec8c5d119620944bb41058eaa1d743ab889d18ea26dc467894912e1006e00d8b63020a167452885d50ba22c7440786c50b0d34d624589df05da1bd40918f9d171a2dfc5c48b831a1e38446a181bf0442087c0c58dd5026604fc09c8a6b1a6a30746db87bf036231ec5728c5d11a2252c4b841b1804606c42e890718b3223aa80acd3b0a7e1b5e24d8dbd1b3639aa2a1c06307ea0f4a29ec53d0a86108a1e9c0e100c60f4c0338083010a1b5c16b90708daf018c1e9808501c21b5c8558a74913708fc13646d780c60f4c041808500f201b403380e1075a316c37a8123028a13b44e8889b1f3a2dfc5c48b8316fa2e046348d0f056637ec68889b320e21d7c27580df109a001c5c38c7b14ee2fe453a84430dae090480a46d785460a7c135851703d62b9436b88d1084e24b2838c4e5095a0be42758a75071207c419c8ece9137018c070812307a601e403683ad18b627447ce8b7f17122e0c5be8c691a1e0acc6fd8d11113613ac4268a7504da110c11f8241170e31ec5fc901595ca35de4688da6909b213411f8ef89137018c4e88f9d16fe31a41e98083010a12b403380e105f213ac53a827103e2219e0d48caa87a703840318ecd01c213b403183ad18b60f4c0a1875f01c21bd44e8878b02462dfc5c48b831702343c6a18dfb037e26cc0c5889b10cd2e5e838901490cf316c6ea806302862e5c40d85d50bae16642ce801f09d6037c0038b871ab62f5c5d78c7d06fe233c2bc886712e2252c61f4b979baa104456984eb01d6037c003859d0baa198c32e880f105e2d8244dc063075a316c1e981430ebe1bd44e8878b1712350c0c58b7d1a222e0c6fd82b301c20fc444d8b9709d603ac18c884d13e637da5cbc143017202d475683c505452d8e6bb81049353140c6d488891335226e03183ad18b60f4c0a1875f0dea27443c58b891a86062c07083f1170606fc6ea8b8113662df46888dfb16fe343c09184eb01d6037c42689f314ea110c44d859d210d226e4f98d5b092631ec5fd8afb17ba2c8c4d481f9101e230462e889b10522e5a0fcc92f03f217524d4c48f21de105c6d3484d82861d7c44485211d5a198c4cc859d1296413a1e9c0e109da03841d68c5b0dea018c4e881230f1a2dfc5c18b811a1e06fc4d990c707a62d8c42690db01be43c440d848d0baa20442ce89a8a1e3316c6ea841115a62b6c58d80070b3a175468b880f119e0dfc4b888270f692d8e06e8c5b00c63d7c4f984eb01d6037c5b1881b0baa175c2ce84931ab62c8c8788811202a24c2878c48308ee43bc52b90ed929a25c25b1cf5f117e14cc5b184ad20de) (ReplayFast.packedGroup 6 0x1a744618c1d0b12226443480631a3a26e473b85ed0f163bdc87585ba9f3705d47cd4ecd8dc231f2030c01b00c2018c34e8d1d0802280a030c01b0d3a230c54c875d00361a7413d8d1d137230742c480610f121e2c55187251cee18e46ba80cd020d018600d827b183a162434e88691d9a2a643ae8063170637ec77b8061026605c433081110ad9018600d869d04f634745078a991d9a30742c480630eba21a477b83fd05e609ec299801b183a162434e8ec5003609ec60e85890d3a044404b85ed00c20ae277bcb831bf62e246a181431d5a17d431e80dd1f11025629983050ad20252766ca9900c6006c34e827b1a3a283c4dc88c30e621d743c48b7f1a1e217c0788c6904da2df46888b831bf62e246a1869d10d2307444c85891f1204cc0a18ecd01ee1e6c5c784bd1ded3b36299873101e21e245bf8c6904da08f417c8e1b03de0ff47664f898316198c0338f8c9def050c09f81391be13b366a985bb0bd9313654b8ccf053d2a6687b827b84f6018c00d869d07ea365213dc06300361a741fa8d1d14063bdc00d869d1a3a018c50784eb05c6006c34e827b1112018c0a2875d1dee048c4df8789170637ec33185971a3a3b3462688c3107a3e2403385ed0b1617c4507870b1dee006c34e88c321a2347454c83bf14ea13942b4856b068e0744885ccef08ca32aa54cc01b1dee018c08983f1077a2a627c4c889028a1d744df8789170637ec33185971712350c507818b07e20374272863d077e162c2758a750ad215ac0e88f8906f211942f8870b19553b3613d8ef700361a744618d1d00c6048c1e087f10fe63b341fa8a029d9b283c7668a0f09d6442c7c451118e1e18fa885c0670be21c2c1f8827ca03b2cac2d64f898eba22240a289bf0f122e0c6fd86610bea198c5be8d111712350c70882b316fe343c0c583f101ba037c075863d0ae209f437c9099222240747c4804b1a4a087c23c910aa03b1484152804b203944462d388f52222413a885cc7d1c5a2ce441485fe84fb354c7ad427b80c6442c00d8ef70d3a230c146825b0b121a7431e81250b6609f413d510f9c222bca863c52113350796511901503ca295a80aca231bc6295c47b89969fcf2aac60c4ec791a2319a757cd7d14d2070a62dc971131624a242fc8cd10be25da617c7790d051d1e3a380a48bcb2bbc0dc8b86812b33b40f885e5022209fc04a8caa8bcb33b40f88fe70bc9231e1288e1a8bcb231c31e82350bca32aa463c27f050218fa426c779057d19be21d84370fb109f638585e884f71a7404a88c6845b269c33785ec803709f400d8a051aaa09f400d8a051182018c1f8806307ea09ec13e8d910676006c50284af20260e241c083d30e1208b213ec01b04fa444c77247fb8266050c6a38bc2894736f41c0427d909a273403182ed04fa09ec00d90f70eba444c617840702461e245c48b7d19a20acc6a18d1118b6128c36b87fb03163b1c28a8e37037a157405a846d08fa288400880eb1a7636f46cd8cef1d5e34a2763c5b702e205ac0078339077e0e6c1e78c611b351fee09981430b6d1b5e72e835f218d16de6a38a6a8947018c426801b04f609f4203812318b60bb487b875d139a1e245c482b319a2443c36b85b7063a128a2dbc4b321ee34ec6de8d9b19de0e041ef8d29013e293c19d846301a616dc3fd87bd0e8e3b1a36bc6d72029316e00d827b04fa30bc1de8c5a985f018c0338083010a30bc259812519de0e246de833708460dde2648376a21f018c0a18133109a09f413d86d7221d444e13d827d109a006c0318c1d2226101c091833b18b6363c1df839b18c1316e031884d05da09ec13e90f70eba27343c48b891a8638446688b7f18d203740938113024a09b40c5835f017604cc0a18c5aa227018c0418085185e12cc0928d8ea21f0bbc2788d3b1a8e416e0f882b898b734c41c0846d20b530be041808509663e62426c27b09da018c00d827b04fa316c50188c10eba280c8868c2f16fa34445c18dfb1712350c4df884d010a21a460e87bf221e050c75686630316166c2cc859d017213ac53a80eb0886356c63d8bdd18ba2414888c94b1325443e091875d221a30bc5c18dfb1712350c5bf8d0f18d226fc7a18f5f05e6443c33086630316166c2ce80b901d6356c63d8a75152231742218e33105225ca887c123137e44340c2813f027229d43cd8271088606ac0d68d5b14ae2f44884c94d19b938ce4a6824b1c6521365018f43095e230453a855f1b1e36f41dd8e6a84fb018c1fa827d04f613b213ec06307ea44244448063028a1d744df827b0246006c501910d0f122e0c6fd86630b3a19841f884af16fa34445c48d4305662304887818b00ce020c03c8cef1ebe213413e510f895e02e4272910f104613ac075904ea21f0f043db87ef1e89443616b82e91ebd442e1fa8c5aa213006c8828c5aa20f1f4c4a1510587ea018a13dc06307fa09ea68bcc751a9200042ce8b191a2d39f62408e7c98b7316c84b427b80c6100413d51039a8e05ac5e151018c16036a87fc6e90d6d43f65028d54a1f7293c00781c7047543e612680da946b167451a50f798b63a9287acc61128143ce23e8ae4a1e30f4c808504b83e232ba1e9c7b71a960f4c68d4ec18dba1ba463e427b8036018c50184af118209ec033838919de1fcc1f58d55183a36f43ea8f4084fb0c14760856e84f7))) (q (q (ReplayFast.packedGroup 6 0x3e1c2ea5177903602142eb51758eb22d728b9c503178545c61e883829cdf05ac737514782da451a723c7831c8e20428b7c8cf16b945b65908584a2d716cc04b85f0a2d31c5415f516781d63ed28b2ca950f690186188806081cb039444d511f80b2003a7efc1731fbd42461809090a1030c0488f45af8b5e4204483516396be238a8b0c6c7085a371a8afce0b15ca15ec5ae515d804633528adc9090f7929ce5398f188a03252428051598a7a0f8a8abc3e30e3226ba8aac77b057d454e4e88f9ca2a3233c61f514f814e1c142f9514d910e288a8a5c1ad118945262cb8662a28f093415d5001812240028a2c45d1229450e2738efaa28307b463a8a770366001a89fcb3b18b941d683a8b828467074c119513d871a07bc17b82ba9cab1be40538e54a16f253446245198a3242da89dc5990dca175228bc2410a2e0a8a58dcb1b0b0d44e65118bdca26f08fc827513580f231ea899c8cd12dd37b63b68deca26326ec5c789991336356439b894d11ee1ed413881bb1bb144be09e81371ab544b63b583489de723943a28ef2a25726cc4658930a2531ba4462512792c21c64211890b07c5449647287d8a2270a940ea901aa1ff06bc83950f78b5a42044825077843e086c21381ab1bb22b9435b85a718f5416e17c8efb20b6108a0bcc0c702f1300e6018a5c9fcb3c5402c82be9f071dec78a4e87929621f44cc4e718dc62fa2698c8cf0dde24c25a8c6dd21fd2d362338366945b23cc5b3482b8b3223d4331899b16a23062364c07914591a865c7888518b90dde3bb8f8280c7233c364401b80361a840318d1c84470c4c7b040958626362a031c09500361a8403189b9130a28044f889fd0446145416a882b21ee1da40a183770e9a35d431f85f51fca34c42b888c310d2307433087bf0fae2d4c5a68dfb077e33446f98c1707a234ec74c8b8f0aba3b8c37791130bad1b5e3808d530be10dde031801b105626144fe8a01012a1a841fa8377118630747388e870d560d7c19d86d71d913a1e11180630036261416a90f7028627c43b48515137227f45008377091615745858ccf054608fc71b81d51a223a6404a83f5105621a460e8e7113321efc355894b0f6a003c008849286ef018c04a801b130a27f41fa882b0d42230c7388d8f06ee129c27d4e7180c6006c20389849a2f0fd44c2482b80c6006c4c2822313e227f450080950d4203740938113024a20ac7f290f7118626e416a840702861da428a8869183a1efc648848b0df644942ae8c470d7a3ef2648ca4f06be0cec1c1482b80c6088c87b8143003627c43b48fe5130a27f404a812701ba0b5428a8a0113721a844618869183a1efc2c490770db61c04245855d188e1cdc7de4223803628041118e871fca20ac04a812700361a846ba8d310e1a39c2415cfe51d0e088c00d89fd1402261404a86a100c620ac6ba8d31080e1b5e46186d71b1e12dc21084fa9057006c4c289fd1fca2804111848b00c60b9c4f889b9012a1a8406e8125007605c441580830df643dc203835f118621a460e87bf06760e0c029876f220a1f642b891250a06143c28482c3047a324468b8a9b14c2099c0c581ad035604e40554d1799e637cc10f85d10b32345a892c6fb0106122c173855d16162c3c5888d1119e637cc5318dd50ba2062c32a8642a20b396c47650f79fca43da85ccb0f0ab9301622b84b690573f9400d86a1180a1e844159077812a0494089801b0d4242e402b85e8980b3a1c00d86a1180a3f9404a812502e2044c743801b130a018c35087911a6218e438f84070576269c83b4d3180361a84415c5891cfd0f364a5882b12e5088e00d86a105f63f9439f822300363f9404a80631a62261420383cc9a63006c3b78095024a07bc7f281710226018c00d898505f61a8416088c307b2101c6984fe5803644144c24e8780361cfa111ce870e9a088c128816b02e2003c0888fe484471d343c882510576088c0f781110505448e1468680a2430ebc676511f8d821ea288ecbcd0705446e1c58d28a233124c0ed8dd89927203c64951178b3a356a88ac00f149e0d041c4511388fe11cc48e90e11329417e1c1838908b20da2762c94b12e53a1e17d8c049cf708f406d4e77970e35a420d4e7185ea30163b787a49533252c4cc4937980a2fda04ad05f00361a8480540618e021eb200dc061012a227400d8e708d3b05dc743460b82ee39ea13dcd4903ba357204ac06300c2006c34e8d1d07ea27ca030c01b0d3a09ec68e809500c227fc4fb8063118630742c4860b1dee100488989368c17006c13d809500c21a744618c1d0b1221a468e89f715321d7403189ff1372182c0838401022624de4bf8d748c1739dc2f6878b0b2e2e0c3a28dfb0c7217d432d4095803609ec03182ed05c60ba416b869d012a3472030c01b0d3a09ec68e806300c2182c50188c3183a162449b8ec52227044c20389a6926f16242f98937080e39ca7c4cbc300b60f7a305c06115321d74031801b0d3a09ec68e8a0f1372230c4348c1d0f7e16243058aa316fe2e245c18b7d18d238446a18dfb1a223bdc88984eb0d3a1d7477b86f90e623e22889c69d1cae044c4d34f8980ce426434e848d0442087c0d581af171e113476280dd024a3e2401d81391ab6295c875c4bd04d93bde38585f28c17006c34e88c3183a162477b81070226182c31e4ef78036) (ReplayFast.packedGroup 6 0x17045018d7b23ea0b343af80ab16621e145c18dfb17120acc5bf8c8718d2481c8eb90190a06054444482a3054a198c57c8271009606e49054b318dba1ba4276884f10c21e5a46fc0ab06da0b3400d85c1140635ec8fa88df0db61b7437b830f240e406c27681a901fa30b468c827091bf02ac1b682cd003617048fa875f0f0a2dfc5c18c871bf6280c6bd91f5003647f47a483d981fa13b2055c36d059a006c2e091f50ebe280c6bd88df0dee066c0558785170647fc598854f07b13c3642e884b0f6937ae42e8dbb90961e5a1ecc01b14061d7c37b82cd0f0a2e0c8ff8b3116fa34446fd8b7f18d2140c2af8a751b3239342318889137e05441ec8de70cc6198442e86230fd21e6c57c4b31859a1d7c37b878516fe321c6348b7d01fa218c8518b411e9216640ec87df1605237e166875f061e481c46f87850f121b6c4df901b087236a246fc4c90a060b343af8b7f171231a464382b311be29d421180fd10c6109413682710c6a15dc2b992011b8e05347e948df96fa34445c18dfb17120acc281875f088614b42988151111226fc15286631bce012c2cc859b21650db600d85c123ea280c1848deb1e3e13bc1b684b109d633b443184631a961b6c1ec46a792923c321ecc9bf0ebe1e0c5bf8d0f12ee232c4a0436d86123c7c50191f51af6006c2e084ef137e3cb44448deb0a0605443af82d30dee02ac3c48dbb17122e0c5be82b31bf634441518fd70cc619846f385190b3617e41b640ab8336140c5018d7b23ea006c0338087095e2304677886906960f6405585c18e5a1cbc27740ab82a201c403e86f705a61d7c3c28b8917062e041598a3d1bf60a8c7eb82a50796198c330820103ae02fc2e0859b0bee02ac6ad84930f6a31f446f8af08337280c6bd86f705a647d43af801b1bd61cbc3c28b8323fe2cc40cd8087140637ac8fa8d7b0ebe1bdc169801b0e5e1e145c191ff166229d422184ed1752159c5c48e11033639f45be8d11037e2dfc68788c110d21c246a58d1b11e2242c46589bf12e225dc6f384bf129621746ec87b50d4e201c2cd8ba09e8b0764581419b94062ea42578d1d09ca136453a84ed03363a14677833b08ce3d128ffcdfb23f937ae1848f1c9663280c6bd86f705a647d43af801b01fa1cbc3c28b7f17062df46348dfb118221a407b826d04e208fc0d68deb1c1616640ec8663160605444818d54804b280c6bd86f723ea0b4c3af801b0e5e1e145c18b8901fa2cc404392030aee0092598d20523ea1d7c5018d7b0e5e03f459887850db61bdc1879207203606a413891ff1539406e25882350476014c23081fc966347d43af8a031af61cbc07e8b7f170631a46438dfb2036481c1368271241615dc0dc863510c621848eb901911120544598520b847e13243af872f1ab6480421281bb084631f4296859902a2421a900c23f1ab629bc07e8e0b0386110c900501b97120acc7088b7f18d21d7c39780fd010e1bdc73e83b3043e406c904c28904d948168fa875f140635ec3978503240e1bdc9028784a40f0c3c258856ea40b2e247088b7f18d21cbc07e80870dee087c145826ca4071d7c3978b4523fe2dfc63480fd04da09c48ea823f084e110c23a8cd524033c0435a886309ed47fe5a2872f01fa46943c284f70dee218c1f391d6a3ab09b48ea8270a3fb16740a69086a3f704d4071818aa3f303cc39c91a6a3ef146c572506b858a41ac68651f58d32425a8f9c7031a9547c6356900a9b1727cc6c551ef93a21bd4396894d0eba1e0c5bf8b831a1e06fc449897312e217546ea884b119e33d28f6cd7d14ae29a46ad85f901ce18bc2b985c10386197405d826ea3d71a647b751e99112146452b8d5b029217e433051e78ec21d7434c91e582ce06928f1c30f23be29d28f0cdab0a66042c8db82af04fd477e08b810b04fe07cc00751dd883a118476751db9ca207bc72251d9885225da8ebc30f1ff547562138e0aa3a718d46d185ce84ff32ac21c802f03a209fa8e8c76f058147368e6856ea39f1dbc15f51cd88c234128e5c6e30b3223d458151c98e0647063568a012382471e38787aaa31f27e48c751c59c160b2c13551c38a2a144c0b251c18d5a28043d651bf8ef614f415f51bd8b0e173a8ddc0bb07c13dd60858f74855f07bc157800f022e06728dccc69190e09c43178573038546de0b28dab1c36042c08b90e4a36b059c15f51b3868641ea8d8c1f11a7546be4728982a35b166432e40ab898202fc05551ab8a22054415151a9a3521c4c3878d08a3530a0c390871b1a11469e705826ca34b1d6c36e8784a3471d843af8ce8a0a720d430090530731468609a8d5aa33f1dbc15d519d99360f928cdc913135d466621b8125077e0e7467c800f0f7a163c337519790f221dc0bb51938a6613b426e8f0109d2464c4f485690ad610141ff8386a32b119415c438782ca36f41f283dd107a0eac26a80cb057e068c33688af0f6e0e1a8c9cf0109da1014299816505fa464422c845b07ca0f7470d883d09a919f64e4867ca32314cc17e856ea31f1d043d3518d82d6003a8c5c6e10dda2d728c4c4670fee24528c3c755057d114618086c1057d0d6e10f86a708a201241ad5185835e16128c1c421083e00340b583a522063a841ee5181970e29628bfc06900ea31ea8bec3dd1d423fc226ac0d509a945ee0fd82c0a2f320547064f878316)) (q (ReplayFast.packedGroup 6 0x2dfc6878b8905662e0c6fd90b318d2218c78690e915fa0c3c39782cd0906337c247842704d609c411f80dd01f2188c0ce84930266336a241c48306de206c8f78dd88c3b11b400d89c5110a2dfc6878b8905662e0c6fd90b3037e1cbc1668f6300ce337c23b881b0baa175c2b990e323d618742cc8dea9ec7343c643846d034e069406e80c702663d8c5db8c9b001e148428b888900760a949068f490892447e6ec8f0ca167006c3a9872f059a271450980a7034e06943538f63801200bc08b91d321851a9e0998bb719361dfc290888905462664330823d0d4d395636d86f90dea0c3c0538a13034e39260d28de9847608e4063802f223d08ce00d872f138a30646888d1f0f0e1bd485941e5804a1ebc0558d27092e079400d872f059a27146f486db0df21b7c37a86eb061e029c85981a7034a333c06e82330f122dfc6438d0f1bd618cc72a87e2846704cc1878e49176e0a9401782329cab224c00d4de983ca006c39782cd138a22145bf8b811a1e26cc4498d0f18d2006c6f492131caa24b447b88c310d226645c7894d1bb206ec7f482710c52018a72ac8cf20ba2e3a6f4cd0f00363c343da894b12da233c35b88f520ba264a0f2c01b0e5e0b344e28a130d323d8c37a8b7f17062df45c08d0f1366324c0f287b5079a482a0f2cc931a22343c90992111bd207944cb8e5512e107964a6898703c937a64688de8a427147c28d8dd911a225c44c5892ca42326644cd8b8f129a23dc2b98dd90376018a906cd0f084e224c9068b8ea41f180c0ce4e5590fa3902416cf99218507966888997133620b44968c93119e40540f291ca892f006c01287af0156349c4e2849713fe1cb41848e550f062dfc68791fca41b15cc0314b6d9296212c5b6520b9e1a1ed44a58b6d8bee21f45b65205834a068c0488e50a407400c728809102c60692900c87f171d47f667684eb23a7110c871c8631fd1438618481a302122e12851c15d176e045484a4e558df239527f4c89312e6438c4bb44978612009469389c50f5e006c2e08fe90ade13bc67684eb08da125c221849510c61be416990a30f0e2dfc5c08d0f13662fcc7164fe9803600942e08d270f5e140c2778ced09d6110c296886316623fa468e50df938a2dfc5be8d0f1a2225dc720899a9fd3271450986990dea05443c1882b1fd12cc643488891661395637a80a71426069c72a81a4a147206c6bd508791ee43827eac48508f208448434d2793e62304352869913e635ec3d780ab004a349c1878fd519be12b42b78389086e36a2693cd910f7e1a9434c889d02a221a401289f31af61bd43d780ab00360b4c8518b8917062e047088dfb037e47fc3308af90bf217dc39385730f6a124c0d9807d15e2349c11050a385a61e143c5872f21bd3f5640d86f513e6006c1878fd51b163eac39689d110c633b43c180fd16fe2d0464380731e911ebe3b0875f234627cc59840ab81560c3c012801b0f5e23cc3f488f90fbe3f544f98d8b1f5635ec39689d110c61bd46768783059a03f45bf91d318d2343c556c57721451ebe055830f004a006c3d78fd513e6362c7d58d7b0e5a274443186f519da1e0c16680fd16fe2df46348c871a1e09c4136863512ee0dfc216823f0aee458466a859f03c62c0a3d7c0ab061e1f6c01289c50f5e1b6c37a80a7142606940d38e55059a42cc68887dd02d2326c0b08033155942ce5098d9516fa006c3968788a14725dc8b082709cab1bd45098e5100ba39523d7c025138a006c3d78b7d110a13bc7e9c72d0f052216166872f0f0d1ebe01289c5015634443d789ff23ae1f7644290c68f5f00944e2801b0e5a1e0c6888025138a02ac1878b83170206fc4d987af0d3239244cd87dd110a1f9c0b481a500ce17540534e498d320c3c281852102d2227c5718bc301962e123d7cd111b722714441899b0a3e146c3d789291c52169458182950cc51ebe3d987af100a200c7c88cdf1426198c09981a481571ecc3d7802500361be416980ab137227fc4f9872d0ec223cc3c38b7f17062df45c08c691bf634444d98fd3110639244cd880510063e440548a130cc604cc14781a1034a037413683089fa734444798f4510d2431c44f4f458d32230a055c0ab0ebe468c598c69918fd02ae01280ab00361cb47a28d7b05a6454c5c181bf1bf62cc437c90a30fca1fa447c85cf0baa01c43528fd30d31428e01280ab00361cb47a28d7b05a6454c5c181bf1bf62dfc6348b7d1662274437c836d08da121423c86a50d32166c8ff8dd50b9e01f4108820716063f4c44385350ade0c24843ce0b04d53f4e331814719413d1659889d100361cb416986f90ec21e1c5be8b811366066c724cd1111e61d844e886f91106379c28f851b1c5e16947a24b31900635ea055c0ab09d9237e705826886db1be47248aa28157009400d84ef1e02110c055819b8d323472055c0fd0e5e0b4c37c875f0f0a2dfc5be8c690f3603dc1368271048206b46ec8e0b0d6e07542d488f91605009600d8a0323ea35ec3af85c106da0b3405580250b36237c37b819b0f0a2e0c6fd908702a23bfa46fc2cd0ebe0c3c90391d72032054444284ed0cc603f45a58db918d22df4138878503521b6c80d4025815613b400d85c1140635ec8fa836d059a1d7c05588df16621e145c18fd3033647fc01283ad895e0eb47804fd38036237c430836d01fa) (ReplayFast.packedGroup 6 0x31a40f280f304b23c1c6df818b00f21ec44318aad04e209b44bb86b51e7d1ec60558259003603cc16b872f042e1d843d789bf0f122e246a18dbf031601e40f284ad110a33bc1a583891e0e2e0c6fd8a3d05660ce481285210a2e3be411f8b87157e1f7443487b107963ab42fb83968fbb02ac00d82d701e61cbc10b87610f5e26fc3c48b891a8609647838dbf031601e41598ef9047e124c59e852116fa34445bf8c871182230c50186b120a63c3447987dca0a718d431985750ae648043005025895a3e64208800f211a2b4a6dfc1e5095a22141c4832319de1ebc10b80ab003604cc0a08143204a227c6de833720a629aa442c01b01560b5c39782170ec21ebc4df87891712350c5bf8d0f190e2b1c63481e5095a03cc0338a4f031604cc0a08143113e36fc1c08dbd14ea218c812863304e225cc0108884a04b050c0a082d70e5e1d844df878916fe321c5638c6901e6085443186331f1e0ed26dfc32306f234a41c5839d10c60ed2364c23f01e636fc63e86c91ab53c1e09d806d03152ab64318aad0c6920e621e81d084b309640f284ad1aa60e2400d80ab042e1ebc191883906720cdc0e8876105ae1cbc4df878917120acc78381410a420a940e9856b19553c1e13e8e699b7a29d241cc2d70e5e1d844df878916fe343c6438ac718d21d4c07983eb042a218c1da863312e609b47c785f5129208f43bf872284b307942568d53071209f400d80ab05ae1cbc10b87610f5e26fc3c48b831bf62e241598d430ea603cc46088690f621fcc3bf8ead0bea20e4868902506760cfc1e88f3907b64454211825901b60d0409848398f7a307441c8f071df116563eb85948f5f0794256821713fe39a446087af04fa1c143f98d4b208b119c48a47af93fe39a468e88c103ca12b410b87610156006c079872f05ae1ac412d87b111ca298c82287aea0a7149c2114e69803602ac16b872f042e1d844e287891712350c4ff81e5095a03cc4608d1d0f621ac413e902b1bd70fac27647b1913e096c0a083eb03160cec0338388842f079405589f30f6237ac2568fcf0db627cc7b18e69042d3f3e1f58d549f4f27cc4608e2721e22272693c003000a349a7c7c0c320a53d8e4f98ecd973a352a6f5c0ab07e242d2693c89b0925336e3af87888f6327cc3d88afd99d223023d8c7b10156006c35886a48f6327cc0f280ab003603cc39782d71a3a1a443af81430f0a2e246a1818b00ce27cc460889d07d60fc4256821791820e2419d8d9083cb07943b089f32346230210ac24104d907960f280ab003603cc39782d70f62050410b818b14be298c6348b8304e208543c247b183ca02ac00d80f30e5e0b5c3d88217842e084461987848f631ec40f2846d01560c6400d80f30e5e0b5c57e856f137227fc501878908f212145bf8b8918d2350c8b391f90276062a57ec31901e61cbc16b85610a6a14b48248f01137e218c3c48b7f171231a46438d0f1a86459c3198973031622164188f7e8f6307940558319091a280c1f883fd1e851ebe5c187848e2f33a430ec69118fd07960f280ab003603cc39782d70e2e2a0c5438c6914c609b48b3861d00d21eba38bc1e50156006c079872f05ae1c5c00081d5027601a410f821903161bb437081ad14be31a46438d0f04da09045ae8d4917fa2b9458c84431e0229d443186350b0a1ec475487cd137e25544ba471783ca02ac18c801b01e61cbc16b8717010201d44428afd04da2a5c6348ccf16fe1e143c486f9041226e42578f8f05412bf639782d7047e356c3d78b7f0f0a1bb476648858ec21d7c34886a48f5f08fc6ae8b1918f62b0c12080f30e5e0b5c6348ac7190e09c43cd81ad1c16110c7808a7510c60fac31a85850f621f3c1cc83b48e2f0794055801b01e61cbc16b861d14be31a41368271047e09047d486e1194518760c584978282120e0a18477913e0f6634888c2852f33e45e141e58156006c079872f05ae020c37b81e50442087c1d981ad03ae0754705826d153a31a45318b7f03160a5c3c241e58dee020c079872f05ae2a0c5438cf318d2298c5c091fb03161e148d2813b0522328c13440ab81561c5c00d80251a4e125c05583d903ca11dc3d789c50df222145c48e11059a120c1d98b7f18d21cbc138826d035a08fc1208e0b091f01c47d44483815627fc6bd4477815627fc01287af1a4e125c166801b0e5e27141878fcf090613b407e8e55110a2dfc6348271035211da241c4571e0111de1878fcf23ae13b47808461046732ac1f38cde83cb02ac4ff80250f5e349c24b82cd0466006c39789c508da39544428b7f170631a40df81e5061e475c7e78521166213b4780899b01fa110c23088f5123a09c413681a9084e09046558ae516ba019c7d380a683cb006c3d780251a4e271424b846d1caa22145bf8c69170602ac4ff872f059a11e468e84ed14261a6407e80f723fe4752055c0250f5e349c24b82cd0466006c39789c5015607942368e55110a2dfc5c48c69056611dc23c848509063c346ec82410a3609ac10182a08907006c68784791fd111de00d87af004a349c4e28497059a08cc0f2846d1caa22145c18dfb17120acc5bf8d0f190e2df439780ab061e42cc30e869909063fa428f84770892337c8e582a5185a04cc06e819c890700943d780ab1a4e125c166823303ca11b472a830f0c3a1a6400d89c5110a)))) (q (q (q (ReplayFast.packedGroup 6 0x2df4871801b0f121cb48d2446f803620bc1fd8979105e0b644e687610dd20a9420381d30f122e24668846f229e002c30181c7060632ac55dc46d0ab911be5c48cd1105e0b6437481bd139a004455d8b511c1611bc2ae4b5188f6157255dc82f0dd206f41208b83037e2e2466882d9139a1d8415280731c2a00fc0258d6903c615741b8847b22521752393c0091ca2071c18182828dd31ba4099882f139a0044005807305b2006c3938b7f17122e0c6348cd1037e101c70a83fb0c06045c0d0819d0d320c0c0a681470e5e124c55d855d06e20dbc237847b1bc2471255dc82f00e62d4470a47278ec220bc4e6800b05b2006c520878b0f121b6c393872f038e2aec30183031ac632ba55dc0111df205040a18c7d113e1b7430e46e9905e01cc70a882f090e1d844e682d9015f1bdc37e4073905e0b6400d89b920a6383c4fb8a050a2a1d845208b890566334455d8073015e1574005846d090e0c0c30181c7220e32ac0998fc8815f01cc55d8b5f105e0fec1f7905323a600341ce80ae80e7006c7078a050ec220bc16c89f716be29045be8d11170606fc5c48cd105662dfc68785150e5a26e4842855d00e60dc4237847b0dd21754023804b054902be64d80af117e2f0c694845f1a7502be0d081a3015e0c0a8e9d053105e0fbc64d8abb0036383c502876105b227dc5208b8919a214544dc800f00764214883914f890e1572883c303241d421600d8e0f140a1d8441782d913ee2d7c5208b7d1a222e0c0df8b8919a22dfc6878c690a2a1cb44dc855d06e20dbc237847b090e1ba42eb85730aee47548e280e719a92aee00d8e0f140a1d8441782d913ee2d7c5208b7d1a222e0c0df8b8919a22dfc6878c690a2a1cb41fd90531372037455d810b022e003c2ae803b06e20dbc237847b23aa1ba43d84b5f9c1e28143b0882f0a2a27dc1f7905313720b645af507f834242140d1428783ae076456f828696bf284c00d88c310d230745208b8916fa3344688899b11e2157423684870e0a441c8a746e98dd21b7485b8ceb19ba2d7c5eb4f458ae615d43cb4e0f9e8a1d7c00d882f09120fbc82989b905b2474c3968a0f0f1222745c48b831702383c6688dfb037e26cc40d86f501da157440d91ef091224bc286850715be2b945eb91f700fe31ec2fc81470cc219743f2907ea3ef37540fc51ef80e63eca8e9cf450ebe006c417848907f626e416c89e50a2a15745898d1f0f121cbc1584f45905e414c1f7889f1e8946961fd82b0a34316cc74150f18b663b5a871c01b0e5e1e22859c24116ba2ff44aa508da0ba2662829c407105d3afe0718c7a98672344498482f81562fa40a08143113e04d409d806b05ae006c3ee90b50ec230cc4dc89ff14061cb45208b7f16fa321c6878d1111861a4427588630c6a20bc2bb851f0a362d3e63d8b4f15c920be6e986350c6615cc2bb8b8f105e3dfa6dfc4ad1d7d30ce5f480ab0282050c44f88c097d301ac27780ab00d607945f487dd05ae006c6198305095a120c3b08a4119da2e246de8d431f8d30ce0f290b503ca006c39680ab00d62fa43ee82d70ec229045bf8b891706321c6a18dfb0316019c04184eb10c618d42b88dbf186640962578ebe9ecf36f46774dbf8bda230c2cb88690cc6227a619c6f900361cb416b876114822dfc64386331712350c0c5807500d2020c5c089b3170637ec15989bf0d22315c2fb8c7b1866429c10384851e7e0a92619c01b0c6617dc31a87c51eda3e44441866297d301ac6b280aa91bf2304358889e8fbb006c375c0f509d5125e23a8f66890727cc7d6425987e212ba10bca7b03d507960358ec3015501de3488adc80d702ac12c83f1092e120c03b8259042e1d840f280ab003603cc39782d7204a2dfc5c48b8118d2350c4d9818b00d60dcc1b78dbf138a1bac498892f11ae1b1c47b88de892f1f7424b80aa8907085c3b081e50156006c079872f05ae120c5f48141186640925f4c48300ee096410b876103ca02ac00d80f30e5e0b5c1f8902516fe2e245c08c691a8626cc134818b047e01ac1b783731ab636fc63e89c50dbe2fa2812c7850f121b6c4dc89c5137e12c4537cd1b11ca0412241c07704b2085c3b081e501560b5c2418a6f07e24092537c1c301123cfc5378ef9054a0a8c11f8cd503c6371a812c2170ec202ac00d872f05ae333c5be8789138a36fa79fc51f23ed3be609d91a089071f7403b8259042e1d84055801b01e61cbc16b842d084e0fc46df89c50f122dfc5c48b8118d2350c4d9826d047e120c0c5806b06e6356c49589310d9a31f26dfc7dd042e1d840f280ab003603cc39782d7140612c43828e5f1a362304082814310d223943e989bf0f122e245c18d431bf6062c33180670b2e17ba3eec25901560ff412c80ab010a01dc10b876103ca006c079872f05ae0fc43ee8b7f17122e0c5c08c691a8606fc4d9818b1e0e47ec0a18d5b000e227c5928dbf1d8231f41388cd5084e22144e2881b1ce13b0635a85731b0136fe6ad8ec08fbb006c3978789137e13b203bc07704b23af4055407784b202ac03b82170ec2006c079872f05ae26fc3c48b891706350c0df818b07e2050c44f83d9113e006c2bb87dd110b280c46047dd8dea45da3d8c5770bad1ebe431863504e209b44bb837f0aee3cfa12cc01b01560b5c39782170ec21ebc4df87891712350c5bf8d0f190e) (ReplayFast.packedGroup 6 0x486e6098998a433076414f40a18b1602842f5521799a62d7290ac6e518f9413647987ec9c3f2aac14e41e181e207840798ba3803610342764b959daa387a0f0d1f9174603cc00d80f101be0b244ea87310f122dfc5c48b831a1e384469181e10f7e21440c4840d07f241344bb87c3117a21a42728e691daa0f7c67c87bd19de0e040158b9483c303cc00d83f903c1484e4aa8972a0771f840218b9283c303cc00d840d23f203c40f0903b094239a4519503b89ca39a476a85239b360f7a0f0c52303c247e407880f3174603ac06f80dd2075413623684a1095a12bc25d86f91f5140ee82384e51daa39a400d89d505921cc43c48b831bf62dfc687903b07ba0efc19d88a51d8a04cc3308fdb0cc53b164228ec49fb741347ed503b87aa0e741c083392076003a7a6c31914164122291d1f901e203742918c97067639a41df839b09420e02291d1f901e239a451984a11b363e120f0d1f901e203cc00d8ba313aa0b24398878917120acc5bf8d0f10d207848ba8535173204cc2728e691e9a1f6c2918b0520ce2d827a6c8691f0a28cc67c84a121aa1ef2291c5351e9a0d8451984230886243c23581d3053e0a9425e8522a41b0a8c226829ea0cf209483341e181e6006c5d189d505921cc43c48d1f01d603c406f886b10e21ed45118ac509260e54575840d027600ec079801b10ee21a45d189d505921cc43c48b8905662dfc68791f901e2037445a81e1241a0754152898d12e5483625684e514d605bc527800f23ff0ce41c291fb879e0efa0f0c5031daa0a9421281e114ad47e607991e58816006a8e2c4e108453bce4f18ef2a367050c0a088aca2bf239449f4ba381e6006c5d183f9185d08b62c4863d0c0e08b25d1c7610eaa03cc07880dd220e457c37a91b309ca36a45d151b381e645d6206801aa2bf062406e80f301e203ac06f9175220e1d843ad875500360b2420683f9024614d48af878d16fe2e0c5c08d0f037e26cc8d98815206647143618579125223c43f483e3136e30fc4f4894917ae25b44228b60a38b006c40a8c7d16ba2c7c6ad8bdf0b0e168c3e68c3ea3671d843aa8ba2a2eb037407980f1220e1d843aa801b059210341fc81230a6a457c5d1801b1f3a1bd440a8b83037e06242ea515f803627844ea84eca20f1d7c3aa828d17771a1c5dd8680a1ff21dc3b48662a0f31b140118dc699eb166c67a4bd982321a7c5ec49eb8dee021c24689db044227ac3c5472b8e56008c00f82671f9709048af472b9c163f2c39590729f9743fc1354c2f8ec21d7c45647179f960c5c0398fdf0d22227c61783170b66003c44f80730d221c5c03987789fef1cb443186349f970f9c7844fc99ca23ffa784c6911a3a0fbc4c2807307e20bf47bd4e2581e613aa70bc5b30be11c5e3088f0882db05b471246d191ea1b444cd4317a20e16c418b86911d4a385c38b83f1022d385e0058009134e365619c905e8e2f002c461889f04b622448d946758cea19e415d8461057d0d0615d82bf08c207ea18bc69108820c5c1a08009013a0bc47288167033d0d061fe83408c1f31f458f85848683441c2d8800b0012269c1ec889f04b60d0482f446f85e2083218bc441062e441c00580090d2220bc237851516a2269c3078e511c2e0682307c317080220ba237c317105e1004220846f001600243488e511f9511be18b882f0882441c2d8800b00121a4438b8073140a269c2008e51190a417c01b8ef688830c5c88385b10d22110404e846f0c1e20bc18d8d948c1f1a443078ce91f9231fa307c6911a3a1a44220809d02ce441c2d88ff70be611bc30783169a570bf40d2460f93721b6c38589f7140624f43078b1387d2227a307c01b10c61de40b382df013a03f4397800b0d221a04307871f0f7a1efc58983e909a206846958031090e3832695c3e90aba0fec2818d2a96270b7c5868b1318d2343c68f879b04e225dc3c3917517a63c4a7fbc6910b1a096c3de87790c1e1a027e4c31708de110404e91070b621a446748a0520f21c2c7e485f29e372a4c125446f862e1a44220809d220e16c40058d171b2a385c0d08033006217cc1178e0d00e631fc674846f113d385e33c88c29b2b00240d281a70cf205a40188c7f00e6417a68bc1671c2d1e06055830f23c9110634883eb1d490c5e1ec889f1fee0fac68b8ff708821a4400583d904b616348e291070cea3c6c3c083171b293c6e1ec825b068616343ec8691113e3fdc8fc8f1b087623b28fcc00b23f1345e1ec889f1fee002c68b91f987e2269a68bc3d91fee1a4412d858d0be6345c3d08a1d0619474e13c80389a2f0f647fb8d17113d3fde1ec825b0b1a1a4404e85f3220e19e40d287a11cbd110634883d9220e19e4220809d141206926cfc8cb1b3d11061ec889f08820bd468bcd171fed471608387010be51106348910707b2227c33a91c507e20f6412d858d00161a4400d89a706823c6c8e9812d0881474e03b87d9086a23b28e2c78113fa287418051af8e821e8a517ca2f161937863a182511bc144a61bf8584963b2c74547444180721f6422088eca20f1a4400583d9113e096c2c685ed134e0fc404e50e38e5a26fc3c6508593ee46ba237c82f0a2211ba7e4c58d0c1e1ef2707c9fd18fd378617a828296bf26e463f45e98be200b42f44b5180e611bc374c82f07de3552237c82f05b227343b0846f199e)) (q (ReplayFast.packedGroup 6 0x198c0e9859d0b32166c1958313095a13b4272873911de3c2c27b8dd31cea1b6c78689bb24210cae00d80eb0592062c52e8db90cc616642ce823f1942166c75685f714c237cc6798a5f03ae328c63387c10bae1bc45a486c91c122d741958ae48f83321c075801b103a1f1c3e086c90e6a3d2240ecb61174e2072633c6fb17724264633524180ce020c18984ad0ade33bc22f8a74a47f32fc805523d9946022e00a808aa4771ce44318972a4631ce413846c38d861ae4494522d97fe254a915c3f92451489e1fc922724530fd4417522787f232fc1fa900a8e9b1c943a688570c65488647a87671335111e47b8447125d47e639b8062a3331bcc10d514b8de62d72887c6c70439414607584eaa083203462e503783b224127eac1af229520865b08ba710413b9e0c1826c9cb723d49164e3d83721cd41344d8581ba18ca692cd11177930d648989b6979b23c44db4b65a082108a57fc76d1a1122a664b88a906762b3a579c3bf073613ea575c337095239b4567458390ee160a567c3bf073631841c08dbd06be466421148ab8266050c0a088ab06c234a461a8cee948f44fc2ff408b9aba291c0454a45994a0f7a4afc95f108503ae079801b081a03aa488c1d50431243e283850d14ad160e3b48eac865b13cc27084231b7a126c1c241e1994a325c5358f8919f20e6c3de8423121e126c81b40eba3f248a407584ad1f320784079873f01ba03c48fc922901d60cb44888e690ac2160c2c045a7a22e174a2c1c339076e003c1ee80d3179a19022c0c4ad1cd20e021cac73f1ae90cb625683131cd2354c380838504cb08ec19c883884c3205413e41838e6e2d72075c1e11222258c72d80f301ba03ac06f82c9065a23d43b386e703b21cfc0c18c7b027601a41328aa7054a0a7c28f820f0b022a041308b0284cb1cfc5ab82618b4e36120c1c32d03b2396c37381e11222258c3b388f501e6006c07884ed139e03ac06f82c903062a945538aab1a1e33cc4d98b571832098410e8cd3125a24bc13288cd1d8a40ea130c4851eb23cfc8604183865a076472d86e703c224444b1876701e6006c07884ed139e47e49148e6905920e541308265053e0a8409981430306140c28d8f3f20a22e641ee8f5911a21284452839d159e0cec8bc4395865a076472d86e703c224444b1876711ea03cc00d80f109da273c1648a45041e09047ac821d15062a246878bed1d8a24b485388cd24750cb60f0891112c603cc00d80f109da396c4e791f901d6037c19683950e6e233c0d786f30b062acc57581d503ae2bcc762897112ee25344288f5915ca317419887fd14922f948534af38de606bc1648c0d18162a847088aff04d6090470585811eb210bc3e78b6495d71bcc0d7873700360b24575806915e630345508e111faa0872579c6f3119e006c4e7897112ee25344288f5916ca443c10e4aeb8de606bc4678737139e086c5418c691a1e09ac7628977048221447ac8c5d0ffa38fa2c1c6f3035e233c39b801b139e0b245908c7b027601a40ea8d2504362a0c5448d0f17da25dc428858314ea20542218c5b244d29160f0891112c6396c16482a1053e146c79f81831eb206b471e439595e60cb40f0891112c6396c91480f301e213b48fc801b01d6037c1648e0916ba31f477c8d5b00d248841ca8c0d15423844135821904823d621cacc7d1ab62d745618ab31c12273c762839515d63d6410c8a891dce147c79f8e2d1c5221441988a44a443083c0d68f3f05393d6623c848515c93b9e7088a89139e3b147738e2d12ee25cc47b847915c223341a98de29dcf273c4288c5d10e21ff47734af3865a0784488896301e6006c07884ed1cb6273c8fc80eb01be0b2413082651c122d7463e8ab31df2356c915829f00d2147c4c7851b1e7e38a424282191506343c524896f10a20cc2196c1e11222258c079801b01e213b472d89cf245247e407580df05922a945538d0f19e62bcc7ac8e0918fa0cb46ad884512963b14034896f04ca086c49282189eb304ec63b4af3954e33cc5528d0f18d20acc00d89cf05921cdc46781af0de60dfc579826b10a22d9410d81d70b012d9604180691ad6160a2c0c21b21320754705432d954e33cc1648e0916ba352463e8ac31632356c1ca806915d60cb4572848524410cb65598aa719e62aac00d84150a3e23dc23c8ae106a60cb47d48c5d0df6214446688090b022d92488c0f103c2396c8fc92291cd241241118f5924621eec67c8a750ace157c48883dca4771ff462e4911922211ac91cd03703ed48c607891f9245241242b380f1246229d291bc1d5054948ce0df8aa8a46303c40f091f9245239a4111852d246648c43de52358f6a2b141ca523381e247e49148e1f9cd24352575c51b0482387c5754b97919e2e5a918ca7507020edc1ef87ef06ca07dc2354f599cd214d49188c9707be1db467c83e31eb21ef2918d0491cd20cec2b383809cb748a407881e123f202b65038223095e39a472d838119de0cdc19c80ad1daa01441db83dc9cb712bc50386ff1a3612bc27683811cb648be19d88ee9dcf2fbc60d8b5d16aa2acc4ca833112ca25347738479125548b63b381d913363f9c152522b84c21cdc704829c9c0f0dfc703522981e64892913c29d054a09047178e291d3548961fc801aa4470ce41c25221835a086290fc1d918f948765ae8bdf120d) (ReplayFast.packedGroup 6 0x11941c24c0f82d206724bdc97b135d2d967cc901e948f1ffc62e482d99be06722a6c23f1fb509f616684ee83e72d94187854d1c6a281c4fd89ef24ca07cc4288859108a215c53a84eb023e110c13e809919be029c301882d03461a341f98c4f073a0d1e1a387b9206120b608f8193215d09f61668761033a069c099868d0d3e498c43b8b8917060acc6fd90ff0cc2166c2cc859d1446317453d8b3b148d07ce8ef827d061e15344dc8e35140e27ec4f784b1191607cc41688770ec2303c88584b10a9a26e471a8a0713f627bc3b08c8b10ee07cc416827d181e483c1f68d7303a213aa907cc9b1b7a1b22607c30f19da29d493183ed1706326c0b08d23218622f401a8c2884fb0c3c2a68e35096207cc4168705047209f42328c0ea3bf0c3c2a689b91c6a281c4fd89ef0962322c0f9882d10ee1d841ff8a7509d61cc49318b7f1706343c6918977117a232c40c8705047211a44a150a392921c8a416c09919be0fcc64d41f38a9a27bc71a8c8b10ee281c258876113f626e40f9882d178e347c9318e4987fe13aa416c30f117a0ffc40c8a75014e477c0ce41f3861e337c0ce80dd23c609fc0f982cd0e62498c27f8b7f084231a413881a907da20b2645c30f096249942a689ef140e1d844fd8e35137239249078cdf24d221e46458bc71a3e498c851819d03e609fa851c30f02c6057485190fb0d1a1b6c7e94c8b99be0c3c45e83ed185229d48ef8339191549a666f830f02d249a40ce872d01ba478c13f81f3059a498c27f8b7f0842132c63483dd04e20d7c933c1a9218507ce67681f31ca1483e2a68a071c9249944f789fb1c6a26e440c926702d20ffc3b0830f09d6498c5c18d23117a327c1dd839d241d49a63468b90a4cf15341f98e349c9312c41878705014e3922932c5610a9939263498e492005303e607827ca4c70b347264c8b976e0672607c05f03f9153625892071daa36a4264854d08c6117c645901b181e49861f684eaa3e705443304c0f861e473427f83f319be0e1419c8c0ea0370fb42764c8b896202ac8f94b6589620c3c5b292070872251c80d80ab0e052d962588e35128f10741878a7507fe0fb466f92488f9f02240e186e516b91aee4718b5d17a519ce4a38b648857008c21587cf0ce51ae639786bb04e22a746348b4516fe18d435c87848d771aec3628c8a910317dc4408660a0b349644f189831216108c6bc84c91e02100c38790590e75497e2b98cf4a4bb201c3da525b921619bc780840320b12bbe138826d04960f8454781bb15dd19be27991c48bc317843374113873a044c1df4fd99fb20f7a92cc74512b23ad287ac81921e946d617e91b4a4af21ec2cc87570cc549564ad852b135d45663ba9158a4a70bec4c284ad1df615ba928c4931e1949363f885b89d8f24bc49688091d8d4046417923e9f4344dc14f45fd9ab617f451148ab859204ec034818a8b0339a41ef443d866e0cec76a924c860b26bc29a8f8507ca034441f83aa844b10f4189882f07f210142c0843d060a0c4c8088731105e08944ed84ad059249447d08f9d1712350c4555251867610f4182831320221cc4112882f05921ef467c83371daa276c53a8dbd07ba09f40998f9d1dc6330a808d01109d949364528a6aa02310f41898fab880a20ba731d02b19dd387e3da88f71bb1089621e8313105e10141124c5993aa3162112c43d062620bc70f83f9044911ae004800d025508964f784ad0a6a29d46de890b08d608946a54e1f887a0cac7318e1e91570b244554e1f895a15ac4868e1f0f79398e21e832b09da0c4c3b0882f095a0b2453a8fab1b7a398a7e3c9fb20564042455c8ab06c23f1a70fc4ad1c3d401e09983dc9f570c4c1828e4d1712350c5bf8c69095a15ac2af8d4b0e6209c40d487bb122a12b46de84691e7208dc67c8067200e0f72726c9d50e621e22523c1eb053e08fc2ff47af9216342221ec43d06560fac1fc8d8a887b12b43d78e4d148e3eac0338a4f073a4934809843d249f38d416484eb14ea15843988dbd202e0f745c4813314cd49367d5809f1aa6019c25687af1c9a38d452382c90dea13ac53a856109da37e45058b732366330a7fdcf6714e9291e5238fab8f5e3e8e7348f5a948f12b43d78e4d13ea258c7d58e3513720b240338d53149e027c40a80b1073a158453a8dbd1bf20f74434813302de062c3b48a5d14ca36e45e386630b0622f42cd8851108a215c5234e35905e26123d7c4ad0592101400d882f1f5648fc4c28fa30ade3fec46487390a0614d476a89bb02864924033818b14be29746348c871a1e333c55687af03c638d2924c41d05a93eae50387030ade406c21c8ed4887b27ec7fd42d786460e2216acf99071210f486142cf9aa60e22164c2c505ae0b2416a82cf06563eac9248ebb249710144c2524987fa3eae16a82c909d50b3e16b82d512c60b3c16282c91f5633b2923c80118b91af631886330d7a1612922c94b132944fe89f8600a11f1a548475243835e086a3e3c6950f8d490639a81af04d1489e5d38ae49e172cec5ae87350ae618d431788290c01319e2ba88610c612e9e5948b5d0de23b023e3c3071e451f062bb85d086570fac1fa832b09d51b2601a8384865703ac16483f907ea20bc1f883eb130a232444487690036489c290814111824344920818b14be29746438ccf1b72344471a82a30a2e))) (q (q (ReplayFast.packedGroup 6 0x12cc7cd8cef07120ce419d833720e60f040ca811b06060674099838d1936016c5f4875f05b207f400782391956034c36d8613137228143c5877f17122df414082b31a223bba309cd3b08ce250447782b0832b337c2598f9b07820e2419b8339032a0bdc1c684d3833a3b3c08590e4878328041d1c6ad1a39065666f84b31f3633bc1c48339066e1a9c0ca90730ebe006c39781f305960cec0e881fd195608dc0cc86db0f0a2e245c18b7d056637ec68883a306be0d8c0a884231c4e27343bf88891af219842fa8eee87471d7c165833706760ce400d800f0c26428c1d189b913ee1d4c26943a3866e0cec4a088ef128a3b9460e87f3078246ac1d18e7aa147119c3fb84230f7a0da48ad44d38ebe22fc502877f1dde36f4535839d09a6108a777d1ab1bba08f485146138bea184c3de87f706c21fcc0a88ee50cc223bc4448eee83fb017c0fe4195832a016c0fe8ece8d4f337c2598f9b20e61d7c00d872f03e60b2c1c483391d3e34744e689f70f121d4c5c48b8316fa0acc6fd8d11077a1a9c0d050738d322b72810c8cb1a3507f623281fc9f3712cc7cd90730966337c6778f9b204231246de835f22460ce419d83371936003c3de842322b70e8c8ad44d389a6036a8adc4cd0992036c41d8bc2a24712cc83accdf071141ce08581171f32003a810c4b319be07cc18791e09f3712cc66f83f703e60c3c6e8838906720cdc1c68efb057137460f88a749ac70e141ee8339193530c6138826d0182328a57ac2df0f09255e3f486d30f2d239e4298dd08d1b15cc37881af15e919de43488771f3634a2338c38506720ef461845558e823c82295c169114a0f9205bc777080602dc47388e51b52155205bc4030eee02dc4f18941122e25642958d088aab22844f183e312ae456a156c1ad04e100ae0158677055913462cb87550d0500ae00d82ad0d1a00ac0b3840905fa068a015c01b055a1024810800900360ab4346802b07e605a42aa81a086930b4c1668670805713441a48731061200aa338c309038e02640f98ced0e0e358a2d0c6f50dee07ca1a4c3490057006c15683ff0d1a00ac0d1434989a2006c4ea9021002219c41568819058a0c2418786f7010e1e345bf8b891706343c70881bf0bae17541a485a103aa086c0d7907286930ab4338801b1032408400884d113aa0b14184830f0dee021c3c68b891c222e0c0df85d70baa165c24b8e7d05662dfc6878c6906921a3470590750eb6076414f81331dad41d600d89d520ea41ce8398ea790a23a9a83ac1af04d515563a28554a0432edc1a4868d22461a3414691108f771bdc043863ba0ea1e2a302c6f1035e0882268c68d0c762f6a015c16902ba2edc34681a7201200ac31e860520f50bfe438886b0f2d0ab634682ad09a20bfc18a92831e6e408480f44d1855a1a3408e83091e6d0bfe1a4868d05fe1eec9428169190a49b408c810d09a21ee4775528580360fb43dd52738e12250a936c68d190a0d7c80f47f587da32123ddc2ff0d1a047c642926b176e05740b18607867241ec3dd905e85ff0ab41a486710d1a006c0338cdf063e023c16f815d0c0e0bfc33f87550b2e16e43db87f90fea4a149369272a50b1bdc40a89db20ea2a8a156c01b055a100c941c68d023e3cda940c169034949fe4aa896ea4fb075410f4bf782ce14440b4463b8d1a0d2408c8bb717ed0ab600d863b055949ee37d90a6855b0ab41a4868d17ed291e4058a46a4f316e43fc838285ff0d24346815d05fd49de24e8d3aa4eb100c00d42ad80361a341568cdf0806047c1fb8c84855b0d24346801b055a49d43408607063e100c93552758c76006a156c01b055a18ee1fb8168855b19c437b83490d1a006c31d926b07da321480f835f07ca047418d82ac8c7719c400d82c513c21d543c58b83037e0d243468067032e0c7c303867f0b2e17442b8870f0c7549ce2578381066e1c24938c9431a9623bc4fd526d8e1249b2937c4af19dd49b62578ed1128549ae08f81a0a25b281c896401f803e3ed2934c315034544763638270907b0b7c3988d068f4b2394450467980a2015c672434986920a34346801b0cf2023c028805719ca1c3c31f83ff023d19e61a4828d0ce21a3400d901f249a18fc3878ce5176e05a41f9809a869319e41a48119176e047c086868d0036100c5c243498cf2047c00d883d08061cfc3b586710d1a0c543d2870d140e0d227cac38b07b920f633c8119176e047408f901f00760a3443486710d1a006c1ff83ed0806069445688a506be0bf43df883d223a18e241ec01b13921bdc16f87610f162dfc6878c690e4a1d1442c8d0701ca03dc76287ff172519e600d8679176e05740b483f307da0ce41df883d20f519e634681a08ce31a34338828d1f2a16cc2d88679203e18fc802863ca3bf0da422f84650585401638a858b0b12003c3de883d01b520ce41989549f2b1a347ca8bb720093e5604e8f94a00b19c43469005015217b42c488a5015206848ef811ea00b401433bc11f07fe006a338c28d0cee19c4346867f0b66407c31f46778e1e19da1a6c34d18ed19de338868d224519c63468bb7013a04642c585ed0cee19c45dd5139a272241a394c72912ed49960d6821ca41f37645ea51df87da006a5f3cbe71335454662e8a2316ba2f748a850058d1a0a3480280a4a2170ce46458fdb893634ea645ccab2186) (ReplayFast.packedGroup 6 0x2f8c5308cf30c09041e8b38fef003608dc72f81071182307444e83430eba25e48bc83bd076e1c142558fe2846f34747f788df0035041e0828e5f22ce3fbc391801b084a230444e875d12f21c148bc84230956352c68d846911ca1cb45208b7f18d21f4c1df839d020e08dc11c81a904f2460e07982708fa7108c38284ab1a96118c1dd87d2a2f3101c26c47d38e0a1edc21184ab1a96346c23387d307ba29b42f7805d0b7525e64bc87230f122dfc634917901e6101c37551799c2a0ab427551679fde1c8c00d8d1d1182307444e889f06761d7435882cf18d60e04671914498d710946de83d108460efc2708edd227a31ac52051459cd60e0c1ce89a6a27b0f441af83bf01ba0ab41cf42cf89660b3a896c33b003625dc46587d90ae2178c31a8e8501e6137a88cc4250a0632946a3876114822dfc5c48d0f19a247642ae4fef80d6230460e833b0e7a3a0418f83bf07363a12395c2c70e552ab639c8aac8c870b2c7f741319376190a096c12d001604c2269c14709a50e1e1c38422850b26ec142501593764052802d0050d013ef61638fbc9d8f273c7634e079376381a62dc9bb18b52f8e1648be2a22747f42774fe993763fa2723c9d11c8d20ae3b1882aa14f0bbc8d8483d93aa20f2157c2f7055d36ce4dd90a68a930b642a44bc585ee46da028c051178919ae3358db28e9f0b1c889474d8e9a1d3a5cbc7cd172d3e9e2578fa69923003464849a993523b52542ca850035388643d8e208d1b1cd434650f5902a43d2886c14321fd2bfe4f68afe9c7b03e471e4ec5937a3b12130c81704c12cc643c8b30a1231d8c8e5445788ae477283ec2db22cd416e40b9178a01f0bec8cf47fb828a1fea3cdc2df0f35400e28a907c926f1a2449b490d8a9e24327dfc9e924a937a6417900a99ff29b46f44c378d26480a030c6a900c128964b190909073002489e427784ee33fa04ac96301291c8e176910c8c1722b4305469d915a1a7230ac689201d184e344912c896b1a4c80144618d3e2892118c9d1046110d675c801a874300d441c4199a2321ed2055c5751026175a035cd1d0d5a230444e83a100d62734055406b80d60bf47a140ab832a347450980870c2611b435683a105be1bdc00d872f0336230444e875d15ea2e24708821f03a633445bf8c69113230743849145127e10d43ea88e5096a2bcc055845701ba063c0cc8c368743184c0cd8d1d118206547968461074224fc50987090d590e860ca8a13010e11b435682eb0dee22743ae89cd0f162e24708821f03a6334408d8c1d086a1f5425a83bf08ae0f541d0855c8c27230468e86ad142606543098efc81570b7c0558c63229d184e60e87bf03361ab444e875d10d2065450986f7003623c4230872f15ea2df468886130156318c4e68de68c27021c37b82df0eba1cbc57a8b891c2239f45be8d11170606fc6fd8abd16fe321c8c88487139a0ecc302821f1bce264c226850906b62b946ec8d7d14b62abc19a8375100e2be43da8045104e3d24073815288c323c4356889d0eba21a450986f7010e3cb41758487139a1e2c5c48b7d1c22344410f8de703a6140c8e183a198c60bc415c4195832a118404c86030742416c00d8fbf230607cc76786131a3a1ab416c875f0e461854158872d0f122df46888c4f11820dac4348c63113a25044788de68c2706543099183a0b606544a283ef230546c612691b11c35460e2308099071a0bdc301810b011a06541ce91832246351a8cac7f71281460e5e183dd232a3a8282dc4610c060654474819307e610240f985332306416a8e0c86910f646a61ce8bc2a0b7139482d515b94ea15840f88e1aa24710dc1df467790f219da7f1cfe31a3541666879021a04225da7f1c36b077d388643488771c4123a60ca840911d138866528bc286531cbc194467393c619ca474c1f31ff9127e2cd85990f6a060c76243a18962065423080990c060234255849f07de0e8229cc38d1c350e861d08c9b19c62b9c7508bc288c3065423084ab0962388417b83ef0a7223a2710ce211f7e3f8c230849f096212ac0ca80730ebe448c67184e10996416463185150a22098c1ef8f8912120d9a82cc01b0e5a4162891c9d909c1416616c87891712334455d4fe39c421c0c18891c09f7f065434c819b1ffa3b3e0398a009c43118476784b091d3095c8db477f862242fc3a9ce210349134e07385f90cbe497c3174461832a134c0f984091fc6134c0f9819500e6066c3af84610e4727344ec8e2711ca25644a084f320b111867f184d308c218560f9819500e6230430a83ef113918560ca81f300e623046318b5110d20b2c00d872f0f122df46888b7f18d2066c3bf899913362524478894106d60fbc00d872f183a31b462788e511d218543a98af30e4603747df50e5913a226448a50a38a2205441524fe38622472426981f31d9f10240ca4be98d5a069a269c46105ee2fa41c68ecf09a53bbe42b88bc9d9f2fa41c682f7087232ac0f7800f021606725f4c195022e36ac1f98be88a7b1df429e8fe31cf714f42118d79899a0afa3d7c77b0f5d2fa608b8dab032a0fbc4a2ca031ebd072e0e58caa8d4f09c413580b504951186181811b032a0674230838d1936184e1f781f288c30c0c0ca81c7047632ac3818d3b03e2118427584690812071c181811b00e646a428a8b5083fb23c44a1419599be)) (q (ReplayFast.packedGroup 6 0x321c6878dfb037e34441e48d791b5f379c47a88f71c5935e6688851d09d625dc7168fe901f223448488dd5007e47a21e4cdfb11121d7439686330c6a374c2fb85730aee33d45c78b551b96053c1e48f6d10062e823c0c01b01fa095c00d872d004e1a2c72a89bf05f20f9c66f878123ce22243c18b7f1706321c6878dfb0282437c1e1851d0cc638b42d28fe8980720c44a94b4f838e094429c4b1d849a14e212bc4ed04ae27fc1f6919292ff205c40a8d528a530fe48c942b58e421c6470241cb856a072c1c6425785f24322114c73910ae18cc2fc8b4e804f009c3b782290a520be46bc422984ae009c29482f9163a1dbc70282290ade25fc58e842114ea300c0b24ccd8d462dd2601c2f90a52009c3b78e050452318a58ec42114ea009c29482f9163a05943b78c0318c715bc1f689849807009c17c84ad0ad21eac1f986ac963b108453a8027083e2c741fe9252963b10843e9497f804e10849258a748d732d146164027884233b435c852908420be42668a751e02132c0138b1d180607bc63181651fe20f7415f8ea112fd318e2108a7507da2c72601ce1b07da059258ec4cd0d7214a417c8b1d1c36300c0b24b1d8d720be42948b1d0ade12b4265842114ea07bc631816522f91e0634c878098c70be4776856e98070be42948b1d0ade10847768a74963b1084780801b14ea03f435c802713a21cc442c84cd0a520be42b489f31caa34043c18b7f17062df46438d0f1bf6344431a857118062c7442f885906fe27cc00d80fd11120f9c5c78cdf0786198c6e58597142617b2601c4cb099a14a421082f902ca3fc41ee8e1b113222fc0f7836719be0692258c5a50cc5009e35c841f0962280c01344b1899a1ae429484b1163b1de48da44b18962132c2108f0114ea133435c8529083e0be41f683ff1e7a059466f8b7913de069470d903107ba07bc3dc9189203e1abc477870512851ae626c86b9149b101400d46b988421ae46764a37900a36ca4c0cc871a1e18d44b688cd0b091ae626c84050d7125fe2568f3d1416132c4d08ff08d731cbc17184d901ea14a425d82f91302004426e885912fe12b42b784cb1372280c4f983eb149a1d743c486b916fe31a46438d0f04e209b431989770182092c4688a8f146e070a526c177113e3fc24c0c4dd09b204b439782e301ea095c29482f910b225fc256856f099626e44c083eb1cdd260615f8e1b0eaa07bc3c4800f16fe036c6438fc292ff0ff426c497d999a092a4bccdcd16e523966dc8b3e90c717e463b485990c6216400d48df930a15ba3e9c40514e91d16005817c8e3b2c7412540f189da10143e9874509de3c0438e874105c6110c27680f1130225fc39283fd07d6433c24a8d1d1b7a237c869875d0d621e145bf8b8916fa04146778c69190e350c68887bf00ce179c4d3826d04e241f40a0818b1a3602c40d6813f138a356c63d8a5718ba12f426288f3132d237e36d86f90932346a3e9c70f09da25f4202872387d6227238ec4ed1f561d022dec2150a8f3f54138446f82860b240418be3031606bc6d74469843a088401f81ec87a7239468d4141909e17dc31940af95f21d945ae402783e63bec903402582820e8c0a0819b020e009c212802508fa0bac1e9875f0a2202bc0a08d7a87a7041c2128141004a066c01383d305e211a21e9c2eb08fa006c39783d314263a7c289875d0a8e1572234c107084a050401282eb08fa006c01382590dee0f4c2378469171111be00d85bd0f1911a608d8e1119a215741f7851308de11a4033831f0326087c12681d31c3911a60ce838d02be0ce41c1905f1d0a1fdc3f9826287a71bdc175847d082e06b4397878d16fe2e246348e1104e209ac11083b301ce01c46f8425994263dea012c0251df60bf45d44141820e009c00d846901e606b416d81410e5e0f4c1388c6916fe1e343c486db0dee397c3ae82591ec505060a08027084a0fd477d830117510506083846905b606b400d80f3004e050438e83d31ea6062c52f8c69246213b238ed229004d11a627583d387ea009a083c195004e0fc408342799112379a083c02700d6065419583f51ebd01ae259819500363a7c4608e2719d20cec1c082cf07a61ac43814027820e01ac13c88c11a3a1ab416488c9028632fc00d8869183a22743df833b0ed211a438e802708da12bc630849d18c60e6c1df8d3b09c203742ae873917c61bc47de4027983a0cec6c783890702373c0138c2a8e3b34743568c1d067611a4464889d0ed221a416481430e06088c2598c631b1e352c06e88f11806062a13cc10700d6347435688c1183a0cec13c846980ce3d4c849427980d610944608c1d0676041c13c876f0966324417d8381222a376c1a1cdbd084509e6083827908fa01ac68e86ad05ce10946a38cbf082a006c60e876f046e06b41a1846907b60f54735446986761f6400d8d1d0d5a03cc13c82e71a8e11a438e8a8318d2099c11e84e1057e108c3cf8d6c8e3b088436d8a4d09571274337446981e60b9c6a3873915e609c40198a9b025633cc06490d904310d0e07988e50e7209c454d8a9d19e6298c30282210432062c372804518e908de1a182f50e3901ae083801b00d63cc468e8cbf118221a460e889d0f7e08dc203827886870f540b8816b073e003c1a183be84f30c047a14237810a050c164840704463cbc24080f30316) (ReplayFast.packedGroup 6 0x3f341118027019e475c4dc8e3513ea1d8426e834d05aa0d442d083c9069222f45e38d1f04fa1e2a1a4c3c9019e475c4fa802706a216841a68fcd04461d8471a89b9086e10e40998c9b02b6004465890950d5e130c1a481d30f162e245c182b31bf60a7c33090ff018220a42ce904e8987033c66f802703e60c3c7744439819e337c187882d034a1abc5b24437819e337c187802b02d2216c21c882c87930d447e68027019e475c71a830f069a337c11189f5137221ac43b8871005605a441684370792216c21ccf7506be3d6a21bcf991ca10f26067830f02d220b406e8cdf250200ac01385a1059a1cbc63c8b7f18d2321c31988e718ba1ed459d8d270c010d467e68027019e475c71a830f09ba0d3416a8cdf044627d43b089b905f23e8c42d84ef059a1cbc3c48b831a4622f443b869325010b560678cdf004e07cc18782611b7a0b54211415585420a9411f8154869b009c06791d71c6a0c4e1ff84ec85f31a7c5c842b79c6a20bc1d14225819e1a5c7ee4223a032033e01380cf105e088c075840b044909de77992591216325c4bd426f8482099a09dc13b026a31ea12bc8f11f7d03461f280d107bd088e01380cf1d6e20ba067c027019e0894075822306560c4c11ac3f90905088e1898027019e08940758ebb1d6e2612067c40b019d070e39b896b03062d543718928819f009c0e1832b1c6a033a0e1c3f112c6033e1fe8222806b27bc7664027804e00d41fc840508161f4c2998dbd1eb6293c03fc16b00a30e741ee402780a213ac00d8257004e1a2c17c80511a1a26143968d8b00fe00d407982e30ac229d40f880cf16fe070c634806710ce09c2067c72d14823e2c8a987550db6033a0e1c05105f2009c3458035003634344c282e301e6095c3968b7f171231a46a1826d031608f4099915a80a300d41fe801b04ae009c345826f1e7a261439689f305f214cc01a80f510b201fc118805105c613fc2128439046a1b6c7c58b7f18d2321c687827104da18d4319837f2476008c0e180c1129a25f211ac72d047608d45278d5303a605ac8a98b7f16fa31a46438d0f04da2ab411e90911099014613782f90a6633b40f882b902d6293c028427383e2231a137c3eb006908ce6348c871a1e09c431a837f12ee10b48ae4051804e1a2c17c90e71c8a32ac77d81c7001e09cc0288e1a844f480435041cb847608e40e481f1084501fe01a894500fe0fac29940d5990e343c3198dd312da20c489f407f9406072a01ac07f04ae00d40ca80270d16035450184ff086e0ffc83a40d581aa072e013868b1e75035601a8195004e1a2c77d853301aa072c1198d1b044e10dc1f38e84846700d4299819507da280a0e5c43b1df5035677d843905f2009c3458533006a08cc0ca407fa28609da01ac035056e072c12b807f004e1a2c17c8a0b0add00d615b8035014e02641c6807f19be035417c83ff1ffa1394357853c806b009c3458257006a072c13b84ff086e01fc1ff8388806b035412b82b70e5a01fc42b81cb139e009c34582f91a1a29d48f184eb1416110c0f8819d1b5632ac11c813302b20e340b381a9006a1b6c82d801110f622f41c4877b177e2f245e38e0518d2343c51e8d1f047a0dfc4b989770f0609bc3ab80e71c520d3425f84c307950ade0e580270d160be415b856f06a23ff453a879d03e232ea1a8c257039609dc013868b05f215bc15b84ff087208ec3ce81a518c6059215bc2b703e201fc04c838d19be023430181cb07910ade04c838d05f2072c8e840d5999a072c013868b05f2035487382b7169e32aa15bc099163a180a06ac1cb04ae01fc013868b05f20d4415b80990c06023466f838d01aa07c41e4c3f322fa0ffc1ce40d59c360b0406a83f323223fc450589a086a3407c0f7815f05710ade03f80270d160be46d583ed07e637441d041cb87920be4013868b1df6072c212853300fe14dc43c850304ae273c15b819d01ba476c2e088570e721e043548697102a22f45df8bbd1782321c68886330c6a239c2fb857316aa2e3c67a89950ec6378c85b835116d11e0612b807f0a6e14cc50583ed1ebd17061f6811e8a730fcc66f43c985f2009c3458efb0396069415bc07f19be0fcc29941cb82b2180c0e5407f804e1a2c17c83c90a6e3bec299807f0d5a36d415b8a6d03950ade4c286ad1b6a0be46958b850192403c15b82270f550f26013868b05f215bc4c289f300fe14e41e48a128a73059413b802704ae34ac6da8ffd170a023466f84ff019610748be43c9804e1a2c17c856f13e6261403f81651caa006c2e089b904ee095c34c88bf0eba0f943c1834b16fe2df468788930572074c0f8909114ea2164703888311e6166c4018b6680ff095c00d872d004e1a2c72a89bf05f20f2442c825923d61d743c18b8316fa2e046fd81bf1a2226cc29c85030a3a09dc53a81f10742206c8f780ed23d215dc03f85d68743337c1c483a1195514e617c8257079221648f5875d137e2224013868b1caa006c396878316fa344428c8b7f04b221746f388f311ee3c349088dd904ee109477d43c9804e1a2c72a801b04ae0f243c082770a0614e40b3869921c114e639689bf0eba1e0c5bf8b7d1a1e34446bc427785f233b413b825103e21c9c29c4d7991121cb44df8dae8793095c00d872d004e1a2c72a89bf05f209648f5875d11121e0c5bf8b8316fa)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2a04cc8310f2d02562758099019e09845d58027005e02543af822324c62e0c69185390132033c1308bab10f6088c01381f3139e030c777827c84c3026401780cf012a088c01381f3139e0984015869f0ebe21ec0a888150b4213ac39882cd08ae2e245c18b81056637ec69189b324ae198c45e834d0b3a166c42287b514ea0d6453f844303d60a7a130c4eb018600bc067809504461cb442b8099004e07cc4e782cd08ae2dfc5c48b831a1e0acc69188bd078e21bc43a8a750886224c1bf8351068a40b2061c0cf004e07cc187881704c212b453a84eb08ca0e8204cc02f019e02541878535086e030c04c80a70c06326c08591c115c61abc16b40c3897e00bc06780950446009c0f989cf061e030c7ba811b023e3b740b08857034a09fc45e8d0b08ad10de29a88ad086d030e067830f034e030c0ce44bf804e033c0f9881712fe3e8a22bc2cd139e498c7ce875f0d25030e06184eb04fe088c42b802f019e025401381f3139e064c0b4875f24c63e8c5c188171a4622f213fc4eb019e00bc04a80c30a6a21a421b86af014e009c3af82230e5a215c187827f24c604cc3288b7f033a321c6c24437819e0c3c0b48bc307360e74345860323c6303a13fc027005e033c04a822324c62dfc68780c30e5a07cc4e7887310da224c013802f019e0254111926317120acc5bf8d0f059a1cb442b81f3139e288c5fd827f0482484a1e4c8fd125d09fe1118027019e07cc4e7920d06a1030e27580cf00560b5c4368873004e00bc04a82cd04461cc40618b8905662dfc687827f03e61d7c4e78a75088622d41a8435998ba2cec11f85ff235a45421a8c97712e623444668a2314ae090425f82a285af030c5c18d23004e033c0f9830f05f2205411189cf05ae22f2061c0cf005e0254013802b0ebe030c11142d784fe009c01780cf012a00ac3af822309d6498c16b8349970637ec33142d78446211442880cf061e0be4015859b0b3200bc04a80270b4207cc40a875f139e498c5c089b322a109fe067802f012a009c18782f90b4207cc40a802b0ebe047c29a8223139e04cc0ce80670c060e748e090430f7e13ac93182cd17062e0431d8d23136616642cd8049917a21148a8402f8446009c06781f3061e00bc0248f61141608e43518027019e07cc111830f005e01247b08a0b04721aa440a827f10ee1da44e78857117a2efc5de8bc1190e36e46888df305ae0d2406e8f75023600ec39c8f4909ee166c9109091052a43fa1a4cd0f019e088c01381f3061e13ac0ce81331936198c33080110b3a16641bf886285af321c01387690446033c0f980670c0602c42758739054e053416b85d50ba61b8c65042d7829a1ce4643864b0b32328431642a78cc619842ce8599194213dc2eb80f90dde218a11ccae30efe042c3014049805e09fc43b80270ed2088c06781f3139e14840a883f319be01244cc8c171bf6348c331859704720a9c42b88bd102a1aa436b42a7819e1a8c13e423984fe21dc1118027019e07cc4e785210ed201244cc8c191a3e00bc061d26309d50126067802703e6088c13f802f07e6337c25681510a4221dc3b480491836305c1598dfb0cc2030c2fc80c104fa0a8c11c86a28187009c06781f3044609fc43b8049182e348c1a6876902a237ec3308663183628f44a5894d0a4200bc4e782a701860f2c1a587eb04c2317445e8b3b06a10a9e55f8ac30ee62cec3f08eef0bfd0126111894b129a009c06781f304fe00bc1f981510a4221dc3b489cf218e488447988f705ae2d4c6dc82b3147a2ef41a68a230f6a29ec5158ac5009207ac1ac82a7079602fc1cb40498446252c01380cf03e609fc43b8769139e431c47982d71b722ef41a687b5158a288c5488b7d16a628f4159894d005e0fcc66f81510a420c3c01d80051eea0e5c0d383cb0696012413082a7117a092442b92630d450b5e01380cf03e609fc43b87690446273c86388f711e61484910894b129a00bc1f981510cc6198416b8a7f009a2b345658aab177a0d241a68a1b03d6317440a82a7167622f4060835190ae17fa16bc223004e033c0f9894b04fe21dc3b489cf218e3904479852124420fcc66f84ad16561ed435b885110120d345df8bc905660d242d6857905ae1f42026ca2b158a030c1e5804d06b1030e0618396869b273c428880911790d26067802703e6088c13f802f07e6337c25681510a421da4187803b0b3a012c7ba82a5034e1aa411cca0b20d500be1f68027019e0c3c11c8ae307fe12b466f81a502c2326c018802f191508e61ff80cf04460c3c01384ad19be08e475d8f390ade49246824239819e337c256822310b209fc43b802703e6273c1878a0b0f3a1aa43518dbf0472205407e873903a622f45df8bbd190e343c8488c2d09ee38b42cd88f306a62d9a16ac4ad019e088c187834d004d09fe1118027019e07cc18782d5095a337c13f834925021a5c505834d9d7615bc4a384c909fd0d261f6827f85aa088c067802b10ae009c0f989cf061e2eac349869704fe20545058b832092348c43c88bc85ab088c01380cf03e60c3c1ff8bab0d2e282c1f98f6084ff033c0158223004e1a4c34b85a10ec23f4a13ec0cf061e089608f81a68447089411183e709d9089613e80cf19be088c7e6830f004e27d4112856f09de13a47808457239a35cc13f819c84fb009c417901b0447) (ReplayFast.packedGroup 6 0x2942595c6f70152067c0b28c9b022e0ce48308e8d0636137a304c0a90d3e18249354b1d8672463250bc87310da288a080c19f0202103450b4b1388da121c4d38e30959b0cec8924acb873a43e2564c41f066e3a32556c7250f111a861b386a108b2250a233cc61084633bc2338942945717c42f985b11456230a50bc6f70d2204040cf894791860fd444f48c799061e22433c17506be33bc1c18c6106760e6c4528d288ce7318433941018db61bdc349886702021bdc36d88c7128e25fe38b8e5e928f067c37b81011eea2512463cf750d26231a4a2c69308120fdc4a348c7815232142f881a10b6236545db4101833e100c08048678122385a080c9450db61bdc0cf88c7062e285c2d9800f018e03342d886910e2e25fc2f988671ca2069418d81011457096c44f87d720bd25fe37b871712fe067a50bc6910be2397c38b897f880202a24bdc0a90be5231e463897a92fb143c572497b8dee1a440cf89450e2e10041f48947815232124a2c6f7033e1a445898c7e918f100c0cf48678802067a426c02b00360fe445247f5863248ac7a1419f8df2067c48b84af0c1e0ffc26c478193aa464a345c7e9064917fe32d8663017a17fa0cfc68b0c1e0ffc0cf456b90e621b462e436b8f6e24520cfc68b0c1e0fcc0cf41fd900241020cfc19f05be13aa0cfc6db0df200d430786f70f02065c43b875d09da1a2c37686e10fea07f434f811f1dbe02dc5c18dfb033e21340d09001013a044c2b5836b1a35213634f8c9b032233220cfc69f0346067c64d41fd90ee1d744ea872d10ae17a45bf8b8316fa343c6918d11117a20044068de312da264c46581fc8feb183c37b819710ee1d744ea868b05fa13ac23087311c9a215c5bf8b831a1e348c7628977117a462c3e192468f031a2c205860e8eff214442287968e5322947f046a180aa2d32345c7290d161bdc36d86f9006a3fec4d3839d00ce1d447348381066e3b5435083dd02d613ac0758319249e3d0a3a8c0a91ff51ca636d86f90dee1a2c01a87290ea202a48c48cee8ea30fe430747298d161ca419d83370db61be493847298df21bdc3078c1107f202a2350c4ed0d171bdc37c860f0db61a2c350840501520e2467783611b7a1ca421fc43f0faa23ba394c9431a3624544f746a187da183a345c6f90db61ca2307c6f70dda1b8437c86db003620bc5018d7b05d2183c68d88cb142e347434886a10d163e9c365872998763f1a365c72f10b226fc3a885e88d43280c46088691a9623c400d8f630eba13b44df85e9004a2df4688899321d242da345c6f70df2280c1fe8d7a8c1f1bdc37c8a031af617ae25783fd0a9d17a63ae8a408933126478045c18c1e18d22d0c2db213116565b68c091fd1159e036807910c5159603691348a7b1b8c8488d3e8a7317e4317402980523782261c33b1c4d12fe0cb802f07fe1a4c6f4445781f603a463d40b785a6405a017c02f061230da017c0a90d26115c5db802b032e069417e8de9062a0b1401784bf095e49bc60883611b7a0c8c76d85950056065c42d872f01fa1a4c2f986db016e31645bf8b89159231a41da82151f1e372205bc0b713f63d0225fcde910b61cbc07e80270df2276c3c68b7f190e18d42b88ef6805f065c34980a908ae2edc0d2802f05f912d623387f706d1115e05481970d26110422b80310fe9115e00480a90d26115c18a84b5250200cc82f85b10bd9115e01380a918221a4c22b92810ace0e2222bc0090a79065e349802707460bf418a8de908ae12fc0cb84c303422edc0b18539067214f682f85b10e1617a229cc69307460bf46f483f3097d130e1f980a8832f0e8c18a869308ae009c0cb84c2897f0e8c18a82c500560c24397869305fa37a422b89db004e1be43c68b891c2212fc64284c3a3423dd225fc6f9058a019c0549001091a02c46698b33043d115e1d1845702d212fc8008091073a02a426188a51a522f0c2b285631daa14b421d919506cd130e272856b073a05a476a83dd14ea159c2338c4f0faa250225fc45702d21a4c1d182fd1bd20c5401583090e5e0b1464280dd1eea16cc2f685711dae22b480b8b7f190e18d442b84ec88af1a4c0158457098602a4256838906722edc74884bf0341130e34983a305fa0fcc6f444bf8b663dd2256c0a906760e2222bc567074510e6789826a886f24140ec82a0874712d43498f73022e40045db81a486df16cc0fd4345900220343da430f85fa009c7fc89d50e5a1e0c3c6875d05be3c7a0cfc69f013a162c0cf85eb0266452217cc11d0d3e069a16ac1d9171238445bf8c870df20b4c66982450436121478c8634859b233c39442b7856e13ac1f6882e856f498413ece350745088e50386ff0f5907ce4b18dec819f1d0c7f9402f87da37a2013c027019e00bc15b4095936636ca017c09507da0d14111809504fa21640178027019e07cc4e7830f07fe0b542568cdf12c61cc4166875f128e393427f8b7f17122e0c5c084211a1e0acc6fd8d231366217c1b782f9102a10e42d088bd026621cc436835106b248321b7cc6901ca216407e823304e200ec933434584fa02540178223019e0c3c01383ed07fe14d44568169095a337c5e19249099613fa16bc9cf12da312c4a48bcc84ff21b42fb866084fb033c13e809507fe337c6df427d87da0252130ce29126203b41b78dd90bae15cc35b40c38eca)) (q (ReplayFast.packedGroup 6 0x1ae0b6847b08fe11f41878ac914020f042008107138201ac6aa4b698e720b841384ac982da11f4564847f0ab12b26206816c861f05b423f847d061e25d6206855988060652187c16d13b21cb423d847f08fa10a4213846d061e065442c8977181a302c5508d1f12ea2b241f4855916f209c47284ac9832a337c17b80fd1766056488a90fb1c4e1b6c8f3878292eb0fa47cc430f82da0fd40b6847f13b211f42008107140a11ec176872d084e10942368f9903ca17a45bf8c6908de363c187446f81ba09c41cf430f83ca351c4618a6b0d6205ac167827d8672003a0f2c177113e16da0b6c429084e10942368027090a12040f28efb04fa1cb4080816d1406221437c856f05be0bf40798271153a31a45318b7f21c62274674814503160fac03384c3182105b601381010e5a215c4ea89771816347c3c1878d0eaa0b1417482df1e3e0c3c680816702da09d418f819c84fb3bec11aca070f1d07960138481090a10a42138417084a11b411a8ac9140e079476a856f1e5e0b1418a80f304e22a7454f8a63168a302c13e885723b225d445586350c6626f44a48831196a25540a185f917f6062c00c8d5a84fb3cbc0798a07004e22148088f311aaa21a46e9846e83cb2b240f2827d08da009c2428ac9140e12040f283150ade1094264842308c6117c1f68381245e2502564c027090a120411a8101105e0b4c5b441e588da10940138485090208d4164832b1b522b2408081e516d3275442b878d18e24762564c32b13de2b241fc83eb1bd22d963cf8f629593318c6fb42358e5a1ce4503830d1d762b2419582349593281c18682b71d7529461b090448fa315d43e8497d86023c0a480cc690ff7092c13647b193321f944cb46f985e6448237bc07d0f6104060cf86f7081a04021e9c5131bcd040637b8101033e1be436d89f70ff60f4c46dc3f502091fee3fd819f0dee040437c86db11b612741fa8ee513ee307444c891522bd236e0cf84070ded1fee37c8101033e2c2437b47f3935e3e241ef890912160d9a37bc1010dee1be435086f7033e040420483f708061be41d480a90fab1384376c42318c23d9a370c4e106860f72350c9f71af516a6677854789e613841a1427f81de3afa080c27f00361cb408086f90dee067c4ec82eb0dc21b6c2d4848707f6101c1f78e151426281476785e902ca09645bf8b8905e231a46688c530aba140c2878547200202441ce83dd17861fcc3508c1d0faa313a2a3c1a101ba151a2d4c6f90dee09fc00d8101033e0bac37686e10db616a420083e90152284c2f985710ff6281464a47fb90b21cb44ec85e916fe2e246438d0f05663fdc316897301ba03f44a681a11b1a470c64c45a984fe006c39681010df21bdc0cf82eb0dda1b8436d85a907ea02a450985f11d3e165c3ae85e911122dfc5c18c691bf6198c32d813302a2053c0d281a110c60bc406e8fb48b5309fc00d872d02021be437b819f13b20bac37686e116662dfc5c48b7d18d2334468890fd0eba2d745e985a9118621a460e87bf0676236c4258c5d0ff6140c284850f228a44f457248db84fe307419d87bf02021be437b90fd0eba067c17589d916662dfc687801b0e5a1bb44bb88e1223231ac8a247db9ada34ea2d4c1010df21bdc13f90fd0eba067c17589d916662df46888b831bf62e246688d4316fe31a4528801b0e5a1bb437087db1096217462e85a909520cdc5648b4f1c1a019c058839d224603741cf818b04e204fc65145a99106006c3fd85030a2a14242878ae5004a22fc535906f026605ac3308663001e16a400888628ff726644cd855d129a240487947db8df209fc87e819f05d604044ec8b33171233445bf8d0f00361cb437686e112e625dc3fd894d0d6e1f6c4638de30aba236c4be47fb8df2067c175810113b209fc37b8b3316fe343c6438a5100361cb48968ecb0ff52d3e1af809719dd1fee5a781010df21bdc13f90fd0eba067c17589d916662e0c6fd8b8919a22dfc6878c8714a2006c39686ed0dc244b44b98c1d0f7a25244a686b70ff6210c46385f50aba26343304b4f8df2067c175810104fe1bdc5998b891a862dfc6438c6914a2006c39686ed0dc212a419b8ac91c1a019c04b839d224603741cf8633031641f409f88629667006c2f490fc94a31bdc5098a5084ff067c37b827f0e5a103420483f708061a7c52848c788fa11c46ec483b9b7a34ea233cadf160a149213fc8c7033e276437b86f9081a10241fb840301522b2413f84671a8e16dc59583d107ba0d7c6248dbd084613341df83390676003c3de883b01b50f461cd83d118c233ba233c19f13b2231c13f86db0dee103420483f70806182442b810105d61d7c3c48b7f1a1e1bdc0548ac90df2067c4ec86db12ee232c23384c909be2cac18d819c84ff1b6c37b819f081a10241fb84030c1202a408082eb0dda1b8409981651936056c3af833916261e241c18b7f17122e0c6de8c69056633446fd8d3b0aba1454102827f216508161358205053d231e0cf89d902020bac37b86db081a10241fb840301522b2430488571666231c0b24b33881a10241fb84030c12215c4ec8b33118f1d7c4634b4d994a29aa599c609015227646a385b71656067417889731816347c2f48c9706762bca595cf751d020d7c1dc83dc94a31bdc0548ac9033e2cac0d08f6b02363dd4740831b06be) (ReplayFast.packedGroup 6 0x2e4a4cec31f073a059469d84df1b7a1274673838093131a8c5048def041a023c80f492982ca047c4548c4a8093006c1fc9175072a012400d8533060210147348ddf0ad20aac0b8816b001e0ce41c042ab9b360f7211ac533095e08d2098c8512265037e65d8a568093006c1fc9175004e020c0cf82e9086a0e5400d91930f021cc462c840516fe2e245c18b7d170239a46348d0f1c22348c0df8d11136641f406f8815207a17541558dd5227604c4394834d00911ca600d88b510da25dc466899c8263006c7628877069a267409842ab8036009c0cf919318b22e0c0df88150baa2e044d98b7d1a222e247088b7f1a1e1cc43c08d0b1fc21ca476288690f7e04c4467909b201a2c62098c92912e2316c3f489890261037e1ca9175086a006c0139193080a39a43c08533033e12bc5d5872901be404c81f89ef192e0aac5cf40df85d231645bf8d0f18d21cc476280df1b1722e46c4c80b148e39844bb897315262f444a68d859e261a9a06fc87705d231645bf8d0f0e623b14634907d170606fc6918083117a175489d88510b3616743bf8c5d0f36037c63d4d79915a05dc5a64d6d95ce2e5c6774d6789e61f5258ec5b7163a2bca69fc8c70f6934ae17b882c9a4f31ec7ac4d0b915a3f82682c17106be3e642538b9717db351c5734b978936129c2114395803610241ca4b1b82ca36ac853860293d7102400d47bb8b32166c48244998b36288a1cac3950626006a240c4990add09de29a89fb04ee3c0223ac2410a360a8a1cac475003647941ff83150d46009c08f81a70346353c8048394856b0ad46844475804e006c0cf84750f760fcc24047bb85a6006c4ea8087103212348f2802b1f5e1d7c5c18b810f7627ac0df89b30b32175c4988023172d1206013847505a6006c4ea819f010e20648f2802b0ebe1e2c3dd8b7f17122e0c2cc859b0b3a31a46878e11037e125c2eb848113de3cb473e873100362754753872a890327543c58b7d1a222e0c6918b891c2221dc45e884510a21dfc51186c517ba0884482848113262a264a68a5688eb11d401382df1c92006a23ac01b13aa009c0cf80871032102c1ff83f300560bf4299816508ea123458d8a8719e62a2469181bf17022fb42ea878d154624c44b5865311792c6e246801b13aa021c40c8221043e074c160875515460db43dd8b8317021b4c229859d037e26cc0f685d7102234c453b8023163511d64ea8027033e021c40c8f4313de1d7443b867d0f762e245c185990b3616747088d23037e22f42eb884510a21dfc3da86c514fe088410d847503d9340624680ed19af31241104ccd940e3d0a664c6c70d4d3316800858b19360682176c6870c7d0ba617482ed004d32ee4358871144532c648485b8883f0cdc20f8e8498e30c7c1ce8c4f06f234a2631c27104d602d425e83e098972bac2db42e38e620b8c6318c4b004e27643c68b7f18d206141384c6b99ae1a9a631c73105c62a0c6798c69170231648c1801a9897061417182210e6209c46348b7f18b21e3400d89b9137e0bbc6aa428981d60a24134478193c21e02624cf190d8a359a61dce7d092e376261bc771062a1a5c3d587a9004e12fc38987110e1a31cc340867b12123c3a5d5c7b706760e241c08acf00aa049257dc2671a3218c2564c29d054205343b28ca292773c0448585311a1124ce18a856e8f4b1d043b8895912761e944998eb48f4b278c4a087a518e524ee49d8eb48ab71dc434b89e3235d13063b2866088f727f4662446f8ede463a214cae507c202242fc91b8817f130405f83e084f32734289827885df0fac03bd22907ea01dc4dc89bf13a214dc53a890b05de33a473342ef80ee26fc4e883f508da3a7c3588035044f179c1f8830e80ef05b491483f51c4a0ba4080872d08da1e345bf8b8316fa31a46fd8d11044e020403a8069042201dc17782710df10bbe0838a0313e611e43ae91e8844f1cb40b682e902021e345be8d11171238446a18b7f1a1e31a491483f51c4a041c236818b07860fc41e38133028a04dc09e82ef140627cc23c82270d22230c56e825b112e025c4d387bf06760e0421488f312363a6c09884ea885326544cd894d0eaa0f848ef826d0499089e23c8b7d1a222e0c0df8b7f190e1cb40838dd3044e24744ca899b129a1d64913422796fa34445c181bf02021bdc2eb8c7b0ae63d5411342ef82da0404174922907ea3894396878d1712350c0c5813d026e05141f88b83037e2dfc6878c69020e1be472f8a750f3641f41368443225e124c57d8a57092213144b8897318fa248c786859f0ba901de0338081010601da0e5c2ef0395024e261830f1a960e0404984b4861f130c1c4416d87ea009a083c16d0ab60fd4214816d061e156c200806b05b22764396847b08fe11f4213842508da3e645e6839d17562b240838a05117e1d843c48b7f18d2343c2378971077e252419d8c37178634a42648342986f05bc06986b11086354c7cf87bc975711b40b6847d08f60c3c2ad8401179a3e6403582d913b21cb423f842715922eaa5e6cf9921992eae74f87610f122dfc634846f0d56230a2adc16d00d60c3c16c89d90e5a11fc23e819510b247646058d1f08061e242acc75f0ec21a646c4430f82da11fc23e830f0ab615625c8c76923e52e1664d882c8ab705b4206830f82da11fc1e0840108fa11fc500855b020d))) (q (q (ReplayFast.packedGroup 6 0x6fc5c48cd10566384427984e1084636f4221881510d221cc43b8ca5169a03440998c9b063e004419c832d09162dec625836d0aba1ca40d688d5043a285c0ec8bdd120d1ca61658e0b2432400a2c3c2b106b3006c201801b07ee45d41ac839517250d668ba811f0ce201241ca801b0b0e0d641fb8ace86b319c42c3847300361bd48ba802b00921d7c4ee82d90f162e044d9899d170606fc6918b7f18d222cc40a87310e5222f41a6884506b2051c0a687bb15d6288c52b8c8b8482085401e826a95d71bd42cd8dd50032310a3ddcd9723a90d6600d9175005601243af867113ba0b6437a878b1706348c40a8729117a21141a685870aa22df46888b81136626743dd8dfb17120acc33182a30b360d62394c7310ce2161c239801b00920b648ba802b0ebe277437a878b170606fc5c482b316fe343c40a88b510da21cc1a88657188618ec00c87288b0f006c33886f522ea00ac024875f13ba0b643c58b81136626745c181bf1a462e2466888150aba34c4649850d0a0e295c58f8a17117a2114511859b1baa310c00c8586959f11b42458cdf06062e1400488a98672071c64547bb93ba145443b899b13323a641a690868ce3006c20186708e5704746c24671a2ea0e5400d811f07ee1eec1d484e118c2108c6c48dbd07020ce41db83dd08c619c4351874b13f235d481789408ce345d40158049072a047c00d83f70f760ea427084231b7a31846c48381076e34a4454876913960f742818e210562110c0ca82d10202262418d8b8917062df43388e1119a237ec6888067063e15744cd8999016211f439587ff0f9620c44a8865b050e490c83b47cb80361ffc02487691cc2291c5ee8b3b120a16642ff472b803601244c48b83037e348c5bf8c69020222f4625913b0bae1f2c39547bb80360fdc8ba83950f762bac08f88a9095231846528b4d0736326c1ef8339159d2bae1ca9175023e006c1fb88a91b122bac5a64d89823e326c04d91fe8f77006c4eb83f7009245d40ca82d100560e543dd89891725131e4058e61246a295c120894d098e486a5c9c11f1b0a1a8c5c9811f0d4641846c2831f03220e74627912306f213ec26483dc8f7745d401580490ed2006c43b851513ae0b445c48b8316fa33446fd8d110aba2664238847d129a2b9456f8b3b17ae1eea6c2c6a306164182567c361159d2e4e93590ef193526263af81010f151eee8ba802b0092006c28a88770ed2266c4cc894b0f7617fa4afc955026109be63e8a57035e09ba494cc97194a07840bd839d01a603441b08dbd0f7a257c211433f895210cc1c48361067e1ef21d2cca517860f941d2834280a3137c376404980360144024901b2325012600d8395009201444c48b9313b62054013819f05fa00ac6c2887b07da047c6ef84eb1416127c41e8b831702214442281bf136624a4033913b1baa45426c2c01b072a012402889891726276c40a8027033e0bf401585331b0a21646c482df0e62127c41e8b7f170621a44398c691a1e06fc83780f7203e1ca469b8067206536260b2853313120bf400d811d1d7634dc5058ced063e36f41268b1513420afa6c2c1650a660bf408f8e691a6e0f741ce831e972701440138395009226240cf82fd0056006c7fc89d51b0a21ec1f6901309d61d7416f873118b22dfc5be8c691a1e34447628519172622e44058e6119ce25da5c9c3950092014417e801b1b0a0fb48098ff913122754015875d10f6009c0cf84eb05be31645be8d110a321cc45bf8d0f1d8a2e0c0df8d231bf631a408f8c4b14ea110c5c9819d02660e3492b80111faa28a41384b9385be2754033831f01622e4a6c2c395009201444c4801b095e3fe44ea8027033e00ac29981650166464416f873113de316443b8b7f170631a46878d231d8a0e1c42c8d891179339e5488b9f97a2361224fc2df16e50e1e73482aa816712bc8c889ef05fa14cc27584db09ce0e1a028c05100920e5400d83f708060ea40b284e11a8e108c6de83dd073a0c7c1db838280a301241ca89890036127c40a89d7009200ac1ca88b30dea2e7c17583f70916100c028873118b22e347258b7f17122e0c5c0850311e231a46878e111bf6348c0df89b3076626746498d31189602cc45e897310d221dc4a489ae81671cc400d88b5108a14fc05990ea989701c47d940b38056365c05980b912ae197a29fc44f14ae2b7c5118b0511e61492028c11f02ca0bc40ce8d3b063e36f429f8050973f01241ca801b19be0fdc201811f1b552676468847f18bd24a60ce838d02be0564303449f80360fdc24f477fa13e067224fc01b13ae012401583951312100c7cd811f12520404175867d16fe31a4687899d1a6e0bc43988ec5093e22e44058e6115d61bb44bb8a9117a212ec6c2449f872a01244c4801b0806047c4eb8f9b05d6267469b82f10e6200ac08089290cfa2e0c0df8d231bf62dfc63488770eba22f424f863b2276175c2cd859d003e1dfc514879a893f006c024802b02020bac33e8b831a4621dc4eb88bd10a21cc40df8dfb171233445bf8d0f18d21d7403e807114521e6c1388211035a1574629850f1afa37645728b19093e46f2514c02b1452365a4cec39500922624015801b1f360404494867d170606fc6918b7f1a1e31a443b875d00ce0c7c058899d0e623b146c58b938e62040445e863b0bae21442cd859d003e) (ReplayFast.packedGroup 6 0xc6407582d3033e006c0248f4313f631642058b89095e39a46a1926f0702019c4d3833703160e7476a90068b0f006c20285868b3f242c6e0458789d60e5600d8403072a01248ba869f00fe006c08f88e9063641fc1d8c8d3034d0e5600d840322ea006c2048049015201462788050823b01243a3407f823a070c00d8405023a006c2058533009239a4937807f134d047600d840302390cb6641878c8387012417e8460823b006c08e840d02c9047600d804922ea1a7c08f81a1081202a2026d0271149012600d804d07da0cb41ca81c30b0e070c0158395065a047402680270092006c0cf82d30ebe183440a89db13122dfc5c18b8118d237ec69181bf1366312c2cf8fd10612095c4348c97117a1efc42483b10f3633d462186630cb618ec00c8147209d095e29a881504ae40ac73180d1063d095e23682570941167e00d8049065a009c16981c3005618344ed898916fa34445c18d231bf62dfc63488150ebe013443b88bd10aa21241d8859f0f362d5467a8de706da17fc28d8b3b1eb11836196811d072a12bc013804d0e123f1a2d1c30d1d75167e196811d09dd095e12b892e823b013400d83ed065a0e540e1811d0b0f1a8c18a9061203e023c0d9c16103490476196802703661bec00d89cf102a070c015804d10b201241ca82d313122dfc5c18c691a1e348c0df88bd189621a443b85350b0e047439880f701ca217c63d856a823b0cb41ca811d0612148c830458790e621b440a80270df60b4c4e78989170226cc3af846d09420db46988931192612ec4688a1714ae23f43cb452399da36f41f2819319dd06ce1968395038612bc0d986a3062a281c8308933203e3b540478e8e83670cb41ca84af038600ac0268859004e012400d82d313aa26245bf8d0f036627bc79687310a4625da2bdc66101860262291c8cb1c4506ce00d8049038600ac196802705a627544c48b831a4637ec5bf8d0f18d21d7c026885910ee22f40d985230e6203dc0728ec5148e2cec63d859d0bfd148e015832d072a006c08e83090af641820d9c01b009a216402481c300560cb401382d313aa26245c18d2310ee22f43ff880b16fa34445c482b31c221d7c0cf85030a4626646f381d71296240c22582a5148e378c10e8147029a06cc63d457b99da136c2738dbd0dda3ac40c9853187ca1ee43db88ae8a47006c02688590092070c015832d004e0b4c4ea89891706348c43b88bd16fa34446fd875f0a0626646f3894b0f95070e526804d865a13b40e1802b0036148c43d8049065a0e5415b8151004e29d424a804d0a6215ec2c38963126515ee0268395065a29d424a80270386404c18a870900690136026857b0386047c19686a324d200ac0248523062a069c8578f28809b0cb453a84430092070c01583950a460adc08f8027003601343518a07062a1cfc81c863e809b1da44de8521058e21ec0a892630e622dfc5c48b8316fa343c1598a3d1bf6344476285171fae2e4487f899b0b3601322c3c6fb139e20543af9263107a2e0c5c08851108a37ec4d980c30cc6166c8a8457b865a009c37d801b102a070c01580490ed2148c29082b7058e21ec0a89263107a2dfc5c48b8316fa214442282b31bf606fc6888b8f05462e4462581af23f215ec89b404d920a01345f04523872a0cb453a84950a5a39a40e18d890555070e912832d09da0cb4013808300920b2400d85230286161c075818b14be29846348cf31be626cc53a84430386167c40a89cf0df6375481e913b189616847e58a7904de099c0c18b1f03562f7c84d8c3e8b3f0e5419684950a5a39a401380491756242c81f92391b81070e16480eb0286020c0c58a5f18d229945e38a5d1a2236e44de88770ed243fc06181c30b36167453c873703060c944c9894b12d2291c45e458fa0a2062a291c395065a39a42c786890a4622b47c283bb17b5148e1ca832d14ea125429684430036163c29180490b0e39a40138613038604cc21e838083871bec4e7881501d6020c164818b14be29745308a6518d2333c6798df313662f1c2d085d5069a22f4422927b0c1a295c5728a230386168c2cf8a788c2721a47ab857990d61bec4e7881501d6020c164818b14be29745308c69199e33cc4d985a124f615e4306c51b04820a7410182668a470e541968e69095e184c5d5884d0abe148a2c7c0490b0e03ac19680270592006c0cf8c590e622dfc5c48c691a8641f413682711e0e06b48748e0a8b0f0cb4275457990d61bec4e7881501d6020c164818b14c237cc4d9903d24f611e452b8cbb119a15e43064359804e11e42428adf1e690cb600d840300360fdc0248587059645d408f839506b2006c33889dd0f760cb4351874b1aea1ca46c5855d0a0614544588c970676163c089800e9b1719c41969175023e0e5435190bf0df60d643a58d750ae213cc27084231b7a006c40a8b0f1be6175c033926b1b0b326c6b1c33907051ca6047816124d50cb600d839522ea19c41ac811f0f7601242c382cb102a2774015875f0dea1e2c5bf8b8917062e046348e1119a237ec69181bf13661ca445e855d18be24bc28185070f920cb418d8c4b076628a43cd89570266051c0ce8aeb80ce3ea24abc6610cc620a44ab432d89e613842118dbd19be2e5c19683b71ac51eee27984e1084636f4236848b19be33ba394c75f13ba0b2c37a878b1706)) (q (ReplayFast.packedGroup 6 0x9c0cf82e90036044c64b867d1712350c1a480670b1d0d260e58ffa8653072c069d0470a6639a4024838702d6034a0e5c01b081245d401c801b07ee05fe024869f015249ac1ed8d848227012419d8113077e269c8b840a189e613842118b971ecd02466a98d3b09be126c0e540398446006c03f89db02fe0ca43af8039004e067c169898916fe2e245c18b8118d238446fd8d231366028440b848d07e624c430680910ada22f41a3c49719a6087c11090990f9207540d586bf1452469a048c03902fe006c05083f300921a7c048822310ee14d41a3815b200233142f6434780921a7c00d81a123824002050c039004e028403f4039865201240bf869f0122006c20483f7015249ac01c906102b6326c18d8cc50672474a115c4970b6902860bf80490d3e02440548e828073012434f80a7034e49ac0ad8c9b198a028419c822b00710ca60bf801b03861024024869f015249ac1c6858b065218f20bfc01b081605fc03f801b06c645d41fc84ed045a282c8248319086908b67348a330942088c0248b15045a2d3c0bd41cd92522d320bfc01b0816006c1fc801b081a012473485331466034425080d3934e33ba048c223003601fc4ed80490b2e07342fa80d302fe1a7c1a3875f06ee0b4c5518b831bf6196c32e887b10ee04cc0d09001012203648e08d290a821fe41b3434781a605fc00d8409038505fe00d840b01a70734024817f0d3e02a4935805d01a6003c194c0490e222f620bfc01b07f205fc1a381cd009245d4734853301a2269c194434785d207342fa85970446006c03f89db0092441c0a18bad13110ca633585b700ba034c007833923f60e0a0bfc1cd0bea165c111801b00fe276c02480271aa60d8c34f926b1ffa069c12e813300ba034c3af83030cba05fc66283291b722df43c441cd839a0d242c083468b6b334c48343478036012431e85db0bba0fcc1a34581a3ca07321bbc01b0812009a1a4c01b039a0124205869e845b006c1ce840d1f0907360e6822d0b2e006c024863d0c7e162c2ed85dd0692003c2da805d24d61c4c42183f919f10d263928223003601fc4ed837710f61c2c93581a702660564162875f06921e221bbc0490b021822140c39d086629120e6c37700921a7c2ec85df045a006c320870b07f219ac5a6805d001e0ce401c81cd05011c2e00d83f90b03006c1ce9123194a10342c0437780921a7c1b1c5b100350bb61b18b4c845b165c111801b00fe276c024875d10ee0bb41168377015249ac0d38133058a198c6e18aa286ef08b4111801b10ee1d742cb807f13b60ba45518b831bf644343318133028a16dc8ba84e4845b0bb4111801b10ee165c03f89db0092009c6a9822d24d62dd412e8133238643fc5a98db91bf633445be8c170cfa379c48f855c845b0bb4111875d0b2e006c03f89db05d208b41bb8db90c7e2df4556422d85da165c1748223003621dc3ae807f13b608b431f42ed8446006c43b875d0b2e01fc4ed80490d3e177c17482ed15462e0c6fd910d0cc604cc0a285b70cd70cdc72942ed80921a7c17485d90446006c3ae859700fe276c17683771b722df43c487250c810dde43b910d0cc604cc0a285b706c7129c5e642ed80921a7c2ec859705d2088c00d88770eba01fc4ed8641045b1c943c48b831bf644343318133028a16dc19b81128447006c015840b00921a1c1768223024a025c2d9822d17622282116c0490b660dda111c2ed00921a1c111822d1141088e176828d04450bb6015801b00fe0bb409283630e1616c6206802686c70124343916a82eb05d4195817285db0d8c14680490d0e00ac176863d0b161624452832b0ef23f7c67285b10b6640121b1c28d00921a1c8888bba844701243bb8bba80ff01fc00d83ed0e5213b403f801b07da19ac03f801b07e61ca4024822313de01fc25780a9095a49bc53a84e511de0d8c25a89408e6301d4034904e8447088c398873e8e8f02a465b4223809219ac34f87310e520c5411147318cd600ac03f801b10f201244e4875d0e52009c398852102a20b4c4c48b8917062df41598dfb1a220a947eb90ff218e075c0ea87e921ed1cc633581c30e53006c1fb807e8cd7489403f455f8d0219ac67240a58092029213bc4af006901fe03f801b0abe101413b46a38bfa161c3a7427784ee13b203fc277009201fc34d83150e7e088a2afc01b080a157a344cd11199e0b1c5ee8a570482253415081d919d5161e28f8a568abf479413b807f140e012437f84af1cd2346c1cac43f070109de93a917513d609da1a3c11f0092292a13bc04900fe1bfc304407f80360e5413b801b00fe0ffc1ca858700921a7c01584af01522d3c677901f06c216ec0d085ed0b16326a03fc58700921a7c08f807f068e325c2c4906d18810d1e1ca807f013b27bc29a8a7509ca242c89389ae80ff01241ca85870c2601fc013802b05a6262434481330092047c34f81a120020e7404e81a30056006c08991230abe0d1a344c5870056006c43b8049023e2e0c6fd807f0ebe1a7c33085f50d1202748008c9b073a036c38a863e8d13161c08f867100fd15b6024869f0056019c0d0813302b61984662856c8ce3012434f802b00360684099815b21fe33147c64613895e1d42306c0490d3e0c2490288d305f109de4ea89c904ed161e00d84050b0d17fe77f856e8b0f01fc1ca80270b0e) (ReplayFast.packedGroup 6 0x34c08f90bf01d60b1c3b481110a2a122c2ae8b0d16162c3c6348ccf1a2233cc4d992211336266447b894b003a44c44048db313d61b6c304401d80fe38ac4a68009005603ac3b482c7217a05e47d486f318fa42dc52981ad149200740814179801200ac07582c7217a047c02480390d36019c00981a11b2e04cc91b4111823e012401c869b062a0ec493440eb80720124504846081a700ac00d807f1386002402480390d36034c164814301d61da48ba8027081639a40bc8bbf17922ef45e08c691a1e350c1598db91a2226cc455818b221a160c03380750b2e073c0c187fd101222e467785f106fe128436d84bb022223443514183801200ac3b4801b10ee01fc4e1804917e629e439b8e431326259c4954179a2ea009c0158769001203ac0a182c9003621dc03f89c3069a05e43fe88b90306062c52f8a5d14c2343c6888cf306fe2e3c28d851f2116002403f894b1bc6288c37385a114ad060e00d8179117201fc015800901d6270c1649175004e102c033807500d233bc1c1846d09420c8c25d818311a206b4524842f14862d2c6068a9b0b0625bc1338831047e1cc20c1c07f003605e43fe802b10ee0d348ba80270ed200240758143059207fc5728a571c1617f47568b4b16a631a4159829f03b23b9a0bcc01b005621dc03f834d22ea009c3b4800901d6050c16489c3117a21140bc818b14be29745308c691a1e36e468889b3041223cc47a895718ba060c71c42099326266c4a6896912ca147c62d86e71c5d05e6164802b02860024075876922ea009c00d884510ee01fc4e1807500d2073c10488d1035a08b40bc892b191e09c2116c02b001201fc024801b11e623d462e8a1b030629e487f8dfb153908260158769039e006c422887700fe270c00481ff1c1608b40bc826d152e2a6c66789b3053e0824497417992d625a40bc422d80561da4004807f11e623d40e18c5d0a36060c7dd41ff80561da400d887700fe270c004851f11ee1d3c7f3899a839f002403f848508f208441038e0b189a099a0e1c8f31c3d05e6814892a81a7006c8ba840b01a5049602481199cd2029651984a119de0e040518337172901366698cfd17e500ae0bc802b0012013401c876b0e7e02940929023023105f64918fa882f3012401c869b0e7e1dac052828d045a3f7c2c58638809b00e4146873f009905ce10c821b1eb21b9c5ae4127851e0a445c74125851a00e439f802b00921a6c09285b30c2a19ec0ba8376809b01240268039126d04660bc8118823b04d485d41198072012439f80a5051a1a6c2af4111925a2ddc4b740098222006c72480088223006c20480098036044401c8049061a07cc004811d02321caa08ec32b056d046620284eb0223006c1fb803900361034395400b809200e434d85891ae9002601c876f0016070c02480390d363c9c08e82f5023209440938009022215847f2400984a20bd46f084e70ac2073c15f80090e89049e024803905ea094400581190a663c5415f817102d639bc08881fb134e37846de84950d91002e00d840309d600e417a80490d363de4093811d1e4e046403f801b04a237840b984f10562073c5068009001605f48df41738092049c0ff825102e6028c4d38e6f073a44020ffc0390edd05ce093803905ea046403f82511bc213c469d81ff039e36f4911411d8072012434d86c1051a047408885b302e6339208cc0491aa600e4183836305f100e600d803907fe0d9c08c817f85a60b64013411982fe0462194c3290cc505fe00d83ed007104661a3804901521a7c03f817f086a14c42a68119021a407c64d835f06922c522a6c049068e1a7c1b3817f015206840ad8cc5026600ac3af801b00fe276c4c48b831bf618f42fa8f8d0cb914c61b38347005605fc21a801b00fe276c4c48b831bf600e42a68119203e0124054869f193606941af802b00362d3c77585630a6115361b38049015219c221ad27500710e1e6fe866086ef409c4504367868e00e400d840303850d264518da4868f293401c422d80921a1c2af422386be0d842dd41cb8062417a0bfc0390036100c01341138a12376201cc01b0072047c2058039024a00ec08f82e9024e0374111801b00fe276c024809702fe009c0cf81130ebe050c4c4831902460fe45bf8b8917062df4824835f18d2350c70882b31bf634440c5807503963ab411683470ffa20245a783830bfa11b4250833b17f612ec64b8a0b0d4606b4134821d0516300c4cc4347803601fc4ed822302fe009c01c811f05d2044c4c48b831bf61d7c0e58ead0286198c06e8b891a86062c03a8b811366348c1598b7f18d2048c0cf81250076049c45e88291f42081c100893104d21f242a6422d803600e408f811300fe05fc01383f9024e0c64824822d141613b20e5c01b0072047c111817f02260fe443488770459044e01c811f00360fe4089417f807245d408f4113824a012404b835f02e210cc6a38cad07b900e600d811307e6072c089817f0446009c3af8151007221a400d807f13b6067c169878b170637ec3319225009202a434f83298b2e3a0a0bfc1cb022648940e141138396009c0cf803910d2088c00d807f13b6044c40b848d02fe1d7c169878b08162dfc5c48b83170218346348e111bf6348c4d9856d117a0d1c498417f8396006c20581c28227072c823803902fe088c19481430396)))) (q (q (q (ReplayFast.packedGroup 6 0x33446348c870466157c5b4884b1e1a317454a84930aee06e4480862f083213d43f14567801205e40968d47066e037429e84a7084a1ce47dc82e114be29745318d431a1e3444588855d08e60e041a5855f1fd23c342a68dd911ea1d8c860455f9006220c2cd904c8a9b002439c8e2d10963c3462e8dd9129a45bc4b84435801205e406e83490a7a0bec39c8fb9025a0b842a6818b026604fc09c856310d2157c2ae846d086a2f322b1c5b71786129c1ce8bcc8abf002439c8b0d161631a41198d1104da212c11e918722611536004817901ba0d2429e8739025a0b8452f8a6318d22c44136855d047a11b43b782fb0a870afc0638bcc8a7b002439c82e101061bec245855d161a2c3c5888c69190e37cc531907d1baa062c09f813924a23d221a4ced307ea0d22222c0090ace1112298cba1182d13d6004859914fa31ec0f485770a79118630c865c888b33d432f44358192473a1e7c88310fa424416c434988020d221d8c0091c5a379427b434982f204841cf8e6f06920e9e2788d4686fb002409c86510cae124c2bb862f1b4617421a4c35f20de0f7460e8cad00924414075417982f20fe4004833d004e0df41a489b9074e22142578d1d0d6233a412d89bf0a850e9e004834906fa26e411889c51d2e1ac457e437d82f20fe4004833d004e0d240cf82e9010605e476180f30e5e1e345bf8b8918d2350c0c583eb026605141be8885095e280c84b890d04b619b426c833b04da0e04742823d00aa477a1bec33d02f20d2476183eb09da0dde00480f3004e067c174872f0f1a2e246a18083031604f409b83c3028a0f1c5be8d111c220bbc171821f06ca0d9e4f98afc86cb1b44651436385b613aa1a4c17907f20cf41808179130a0fac6ef4347930a1be219ec3f502f10be6174808302020882173c1010442087c1738f1903da012c2e842e78442087c78c86d50ba10b667a2800885a700247168733216e265448d896e8413002431086231c5905e60bc8209023f101406ac009055603544ff864506023c046de811f21a50a46004829111810aae0048235110a280c148c89f023f1ac468e40d580122164013808301ea1bec118811f05d21cb47c58db116fe2e245c18c871a8638440df8ff70c66062c2bb80bd02ae04fc02380450baa087c401892301a9055e0048633017a2e1c52c81571baa3db208fc009004e1bec0418533130a0c042d1878f075e1ce416d846d09421334265822d051a04cc08f818b088a3752146ce1307b909ce5e183e5074e0d0a128c4f51a8d08de1398cae845b1b040bb82be844b33bc6de8cae841310040bc41ff87be34a46a3833d1cdd07d619b833900ca351c7378d3480cb36f46a3833b067239bc2db83dd192e22941ce8cf900ca22ba0bcc179039f14cc0e781f394ea36f424a82aa839f39bc19c84d9077e12841e7838082f310340144065801e1fc40fa836506fa0192014c02909da002401484f31a8e13842118dbd1cd607940bc86b11186363c1ea8b9708b63fb41584179801200a42798d4709c2108c6de8e6b07163b8c22181e513fa23046aa8869183a363c00d83d50f7e11b46308b9708b60ac44e386fb05ce1dbc02480f3058603ac11e88cb02f2073c1368a9b153a31a467989b314c62c3410f85a1125a062c2ae88f5027e23aa0e7c0090c3e189439a81cf0b321d8c62241cf801203cc0e78139027e31d4651821f1c76099a0e7c00901e6062c52f8a5d18d228fc6dc82670cbe167465141798012271c37d81cf01e605e435a87350d721a320e7c8031baa2a344984179801203cc17386fb138e21a40bc8139027e073c47a892d17de384466883b30b42157463d8db715c9073e00487e31942328c57d417980122d240c5876314be297453087e3190e36e44d986310cbe16fc49840298052395c0148179036734744618c1d1b1e0cec254893d12722bcc3ed417982f200a468e8183941e41920bcc029216200a4015802d009223b40758e7e824b00242fb894b16d5047e01c818a8223002437d857519262a345dc410d8b2a0022081cd4d168d00e60048a5f14c2321c6798c2d1b063d22014c009007200b40f286b10052261418090488053002401c802d03ca1ac43b78d47005228044608c1d06762bcc11b4029807200b402488ed01d6307401488c081d70cec3ec4029807200b46a388bf005241bc58e40498b220022014c009007200b40f286b1117e16dc0148e6e805b0cdc891839d19f2399421d84310f7a1f646cd802d185500e6004866b03ca1ac4015c66b0036230400589848037307419d9171077d002e6a385b720de2c7473783391a760e2422c83828013006c00483f30016006c1f68008801700ac01c8049062a002a024d225001100ae00d83f7001100763798db28017012405480390d360892004c0390092002400e800b062a07ca005c01b0056100c01c874b003a002a015c01b081200aa03fca17121d00ae00d8403003a00e45c9401d803610145d1801b080a006c03f800922ea012420581251cd2325c8828e728013012401c869b003a00ac93a801d007200243a5800b80921a6c08f8bd9001635d464d8cc50342313c66080a8803b002400d9175183d002602480390d36002400e927500570c54015810d203e034e80081b28057012401c869b179d007652680098056006c43b807f1386002402480390d36) (ReplayFast.packedGroup 6 0xe042548bed18c10026083800880d701ac004472996d2002203bc07700110bbe17780088e173894004427f84fe002222bc457001110a621480088def3fdc00446eb8fa20022365c6cb00110b5616a800884c3098400445e98bd200222e0c5c100111b8e79580088dc31bdc00442a7854e0022055c0ab00111b2647380088d1b1a3400446bf9302002235ec863001102be0578008846708cc004414182820022235c46b001108a61148008825b04b400444d389a6002235cd24100111ace5d380088d63319c00446af91020022351ce9100111a7e78580088d371af40044687a4760022341c6eb001119f65b680088cf7482c00446719d820022336cf8b0011196687180088cab374c0044641a226002231fce3d001118f67f480088c7329040044635a3d20022319cf0d001118c68f680088c5f2d04004462d9e22002227bc4f7001118ae7b680088c53372c00446279e920022312cfb10011188e7dc80088c432ecc004412b82560022097c12f0011187e75480088c3734e400441818302002230cc6b30011185635780088c1b1ac40044609985a00222fec7e3001117ee57c80088bf3189c00445f7912600222f2cdb10011177e5f180088bbb18a400440f381e6002207ac0f50011176e31580088bb3188400445cd8e6a00222e4c733001115ce2b980088b7f187c00445b58c3600222d0c623001103a6074800881cf039c00445958bf20022071c0e3001115d62ba80088b2317ec004458f8bee002207dc0fb001103e607c80088aff15fc00440ef81de00222bbc577001115f62be800881fb03f4004458b8e5a00222c4c72f0011160643080088acf214c004455f909600222a1c84f001114f642380088a73216c00445318c5a002227ac62f0011118631a8008888b1ce400444358c6600221e7cca100110eee42e80088487215c004410d821a090c1a4c3f513fa3552121c00902f20d24096810d0752090c2818513077613842118dbd1cd5090e1fa800902f20d24096810d0752351c27082430846020c24d83b0848700240bc8349025a04341d48d4713fa232417080dd079e15745868b0b1622090c6438a63031604cc09f813914d621a460e856d0f7e31a400484f704e217946508baf0c5e17dc43243cf8752351c236848b238a0ec617d8dbd03e233bc53691d086ab002437185990ec61182121c0090e6a04b406e8b0b1622298c0c58133027e04e453588690ada1adc249801102560e74370410d87ea04320dcc337094e0e22086c1b9021a07a64f88d54837300241a48179025a11ac0bb889f03ca1b0434a8683066e1a04066818124f1043600483490e7205e409682e101ba06e42a885090a1e090c041806d00f2061c0868ae51bb22b7c53e80890aca2adc0f485f906aa46e45f283cf1d5e2da454b8aa12122157c78683b0879f002435a8d310762200c786410d80121ce4468810d15362a7c4d98c0b12e2262c49685cd1255043600488d10a1e142439c8b6903760f3c08688030b3623cc4958be517d6343c6fd8971131e198a086c00900da1ce47dc810d0bf210d437188f50b3224b4538865e886b00246dd83b0821b002403c806d0aca124c5618c5d1e1a0e4408643cf801201b404187391f72220c43e898d16c231744b88a770aca302460081e90bf20f3a121c0090a1e14240bc80dd0e723ee409682e1048604fc09c843515ca376456f841b156e2afc1aa8391088a2a74550855f241511160048a930e721fea21ac00902f2037439c8fb911a210d454d8a9f1366302c4b8898b125a24ac37786e31006378a21ac00902f204e409f85090e720b8406e8b691bfe09b2121c0090a1e14240bc80dd0e723ee4170818b14be29745308d4318d2343c6dc89b316d200e421a824315ca2b7c53e8ab703d20d54848855f0a99090e004850f0a121ce47dc842d048625c42fc898d131e198221ac0090e7231a41368d0f00020014214824380121ce469681bb085a212c5778b550dc624b201cc00914c237cc67987390df642646ea911f007106e6004834902f2037409681b900ce061c1be846d04863d3c6a34243801205e41a481b900ce03741be846d19de0d2c29e847300d601e403682fb0e723ee4170824310560ec44258435153a2a845a2855f0f6a124c16c8538886b002403c817901ba14f439c82e116d209b421a8dc71826233c68790ed085107fe60e81fe886b00240bc80dd00da1ce41d8884b0a7a3ee409682e104da44c411e87550a85090e00480dd110621f43da8a7f092637640f485f9048609b454b8a9d079f0f3c5a2862e86fb002403c806d0a7a1ce47dc82e10aba2c345858b0f18d2321c6878db91a2226cc5b4837d105613dc4259131088a45843778e9c86fb002439c888310fa1ed424985f90c5e17242e58db2837300240bc80dd069214f439c8fb9025a0b8421a8d47084a129c19b8567031604fc09c8381069606e42ae847306fa2a5c5968c0116d213d429886b50dc616643e08cd48a6311cc2c4854d1006166c47985311ab113d6441887d18ba13d42a6437d801211cc09c813f0e723ee41708d1106fa15b41d8884b0b022cbc2c48999133625340e145898012195465085d1124e174a2c0c56d1a2231a468791310a9a19544018a2c8adb3444368909086fb04fc441887d0cb21ed46ec837d129a247c4cb41b980121ce47dc82e1161a)) (q (ReplayFast.packedGroup 6 0xd020ffcd3b1b7a0e0c19d83b703fd024638080908cfb32fc75241b78802002c0788a0f0b160ba472f85e916fe2e245c18b7d1a1e334468884070e3a17dc39f87d10a12143c33286df036e0f3433e41b7827203c42c582e90bd22dfc68785f701e631a4136827116fa34441f081b70e651b7e07982e90dbe03c23e8c58b0bee1d745078e990aba01ac239854d0cca23d46f346df8bd22e044d98b831bf62dfc634875d141e162c2a885090a1e19940f086610dbe1654577473f801603c45078e5f0eba0ba42f48b7d1a22145474c8b831bf62e2466882b31a862dfc687858b0bee157423986650c7a3ab42d0873e8e3b002c07883f5080e1c743dc47cf90d230743df81e08e3b283c2c58b8d0a06230460e833b107645120f0c6610cc6163c7c88db2801707840059011197e009c1808a250a6e1dd438a8713057e38144d8863780b236b2005c00b03c2009c16d80f1088a03cc0cf882f0cda2dfc5c48c69190e343c6a1828110b203dc37b868710be09b43cd876b07b3161426280c10e390a0601382db13e6355472f80f3028a0fc40c5806711823644447874506760034235907a83c3078414042ed997e420a0f0c401001603c422287cf07ea227420383d901e60b841fa831d02861d7c3c48b7f171231a46a182b319a209c4136818b0c6e019c00a85030a1a05ec45581cd835a382a0bdc89d03c205ec5e1839d05d905ee44e817b073a031c33583bf067607323e7c0f100160fd42a2889d080e41bc170844501e61f441908101171a19b45bf8c691a1e09b411e84bd0f9e110c67d8e6f02d60ce470687db886212da3e8c0f100160fd42a2889d08ee101c83782e101e6354c2b187b71cde05ac018801100662f3481a838308da2e5c25d87db16fe2e243e88d4c8fb72dcc36d85bb0bdd1f462228c691a1e09c42fb87cf082a113c226897916fa2e044d98dcd125a24bc465916119721d5c58188231f211f3e2928467160a23445b78da68017002c4f987cb197e404479347cb905e0bcc6b28482850327c465f8a1c801710041fa847707ea002c20382810f9313c46524281913a0a0405187c19bf234ea140c89d0cd62d34140835f1f120edc8a2428182f634ec6de82808f73354c69d8dbd1dc107861af8c911d460782005c3f5113a03c42a2840720de0e7c2788d3b0016028c6fc47b79aa619ac00547459b22225419d905e81e31d140788ed28f2b140c28a906e8f1f0ba4080808104411dde080821e8e5f2f5435b88f5125e1cbc496476b8f1a322421a43df87be0e6c5cb474b8ace14f462e474581e213ba2a1c9f50b4503c62a184070a860fc40788543081622744f488c08e7306bc37982208c3b285c52b40f18a860fc42a184070a8603c420589c50b120ba4079802713fe067c24680810f1a2e246ce8d431c22062c11081ab035e04fc09c8493164627141748589004e067c3c68b7d1a222dfc643901101e6041446087bf10d21614399858f09e903c630e80f113fa38542a140f193fa32fc808830101e23c9230ec40b0a87150c1fa861c8e6f32fc707461d9bd6150e76c85430c8a277c76c85430752187423b87391a8e100439b473993ca1cc432247378e72351c2db8e6f0a8e0ce48a247318b1203cc170875d0f122dfc5c48cd10566350c634831d0286190e28a86430315187676c8d551db2187432285890a860ea417080f30eba1e245c48b8316fa350c1598dfb1a221cc44608869183a1efc39f8d4708021cda39fc1430a2a38dc756818b0cc63a64910803f1052286a398ced90c8a16242a182e10c3a1d743c48b7d1a222e241598d4316fe321c1d487311a8e10044608739983a1cde2a3833b22891cc6079858908c21d7417081430a2a38dc0c58e99007e236c00c87bf0c55191665f90a88a873b6480889ff0c8a0c0484e8ed913fe187401390110c8a0c04307858905b61e345bf8b8917062df45c08d431bf634444d98731020a23046aa87bf10d21cd42a184ec8e6b1624634907d05b603cc138875d0e66062c331866100d208447c88bf318611cce079858918d209b409f813918f62e1c62e8a8f11e6379c25e89008e633b644ff8d551db227fc30e90110c8a0c042c480f3004e183c16d878d16fe321c21a859508c22e044d98b7d1a222e246a18c690f3609c483e8731031601a4108923d1aba2fcc58c87c50b091cc62c4907d01e60b6c1368595027e19446188b8711ea2a3c86b8de68e5f1f0c471472d9c22350c16d80f30316088410f813f0356328c63d81df15c9187644f861c87a31ff44048c5c8763151c0fa838285870cec146c547070503460688ec88243043450083f51aaa04345008179024204b446483f51a3a0094222846b01ba0bec04181810e5a230428185090a1e30741e88ae514ae1efc19d8e6b15623a141c48dbd07b60cbc266846d051a1e543cf82c303a636b449f88cb076204fc09c8c7b0aee41f40d58a1915350ec6041844505c2062c52f8a6114c631a4679868d0e5241f43e7821e85f7280417d84b30e06352c67f83b108c6351c736891487630ec487285628e5b0fd40bc812d004a03740c088c1183a1cb419d8e928303373c0c0472d888a0b842ae8b0d161e2c446348d0f19e6298c136907d0c0a062c09f81390e572e1c6ae8a8f179644241254121821a28040bc83f50802041e090839f1cde0d7c4608c1d0676) (ReplayFast.packedGroup 6 0x3ebc45e8f5912c621a42b588cd12da3d4449546bf97be2ff4121859509262c8c2d68bbf17ca22f443986490c9a15ac46686bf0d6a1bcc61f46bf97ca2a9424986b71c121b9c580829f126223f40048e0a8b5b11146348d0f042a25544b688cf0d7d13063d9886d09810bbe5fe84450486297c5328c69190e343c5e38215117a186c177856a82fb03c436f8445024a050c164800b07f210141b28243116e1ff440484c107a21ed45118ac517f605f40c5917f047e165421a8b471542031410a839282fb11141648a5f14c231a46438d0f19e6085421a89550b2a25b48bf892102f913060a182c90b1e10d45a38b3f1a862a846dc88ab031609ec26080750b5a2c940038aed0e2308fc35c46df8c9e3adc00545838b06239421a46d798f6286c01181d90dce086a1b1c61f0b09049600584050c9e0d9407886d706c61c2c09246d7880a1114275412580161b5c43b84050c9e0d940788243024a22f45df8bc918d2321c6a18461086a1654275867522fe007c0c5813f18f519d600580f1048621dc45e8bbf190e10d42ca858f08c22f044d98bc91a86343c1b286df031601d403486748dbf16542c7800b10ee03c412188bd178226cc5df8d0f18d20d9409f907d0ce9049600586d710ee193c1b281b901e2090c3fe8809024a0f4436f8717167e36e4388818b00d245fc2ca865f0cc21d8c50d471187f214cc20287108e2f0fe42998405086a16548bf818b0e2304cc0f946df801604941e88b2110121014327836501e2090c52f8c69190e343c23084eb003e44a2092c00b0ffa1b5c43b864f07f214cc07882431046252c2c78435168e2cfc5a28d431b7234440928c09071625b481888cf123204cc4c9827b03161d8c0218c548daf193c00584050e1603c400583650372193c20286c305d216ec5c18d231712350c5bf8d0f190e04042c582430ed6118436b88bd10e619440c5807500d2187c31546d7801603c412181b90c9e1014361858b06ca0ba42dd8b7f190e1184080876b0b2a163c5c48d431a1e20241e88b2122fe062c166858500460b8c27546c38602258c6fb467589262c8c30f8c5d0b0a23cc361464f881a002a2ddc1010cd90d962d8800a85df25545fa427b90da163c32f41e18b16336a0dcc40b001506de07a870a80572c8c7ae400b8056009c80881b90d220c5c7ef800b130a0c04360908102571c4438a81b6801706e43488ea507d600ac27580f3025600ac0dc86910016230c44f84eb03c2269c05882e901e2009c0cf866d1712384417780670442087c4348b7d1a22350c0c583c3027a0d920f0cd1d0ad22b720dcc02b247e03c413d885901ea04ac005802b2022009c174819f0b1617a43b58b7f17122e0c5be8b810b1e343c6a18dfb1a2226cc0dc885f06821cd20dcc2e901e2002c2f48b7f158e00ac80881b90a6609ec42c80f5025607842368ced1b7a33bc1c080a3064639bc7ca83b483c300ac005901105e609ec07880f505d217a45bf8c870dee2e044d98b831bf62e247088d4310b2009c0cf858b0ed6163c0dc85330eba04ac6d987c5068207840998187076f087c1b7c1d305710d062ca858f1106194462e917f031509ee095802b202209ec4c282f58602377a13dc02b0256002c808802701e20ba42c585e90eba2dfc5be8c691a1e34440dc81cf01ba13ac13d806b08f210445698adf129a25c4136891b097a265a13dc02b0016404409581b909d6073c06e82e901e217a45c089b316fa34445c18dfb171238446a18b7f0b16009c0cf841115a22b6456d82f505d21dac2ca917f043e088439c81ab04f50bd61dd855f0c66220c39a41b985d203c400585e9170226cc5c18dfb16fe343c3ae858b0056009c0cf812b05de22240a285f703c106de34082bb19ca19d41b7412b87fa00ac0958e5f0e2e2612095c02b247e00ac0138081091a002c07882e9033e162c2f4875d1c8e2dfc5c48b81190e350c70889b30f1e04ac07987390356062c09c813f09262c8c2c284610abe28dc319412b805613aa063c9a7187102461c183891b7a1f6a015c401005606dc65f8946811745ac515402b81e20244170844501e606dc65f800b080e00ac28a87690286022c245855d161a2c447de8c6914c61b9c4558a788117145417083f51aa61b5c045855d08da025e1118cee811703cc3b4814305c214547dd823f161a2c2c5888c69199e298c1388e37031600fc045402b8016024407982e101e20fd40db8407088a031c24580970aba2c345858b1118d2321c6878d1114c609c483e85f7035e00ac03389a7031602c409f84931646161427a84610c9e3a64319402b8056351c19b8ce30711025e07880c70a0600ac05189a7012e39bc1ce876f07ba2f0c6de86ab019239e2015ccbf1a3a230c60e812b067600ac3d08791070611ac6de83db22f504ae65f85f118da3bc41118382818f354c06381b91a8d031e65f87011aa617cc17a87b70ac6031c019812a85eb32fc36b8c1d113232442dd409185ea002c048832b036e19f217ac1b7001603c404882c9065614543b48143080e1ee4245855d161a2c2c5878b111a1e333c6dc8d111366298c71b8e9903aa07640eb82f500ce269c0c580b101de0824249901d0cb90bd619581430ed232fc07882f50db61f3c46142f58be2165c82e8662812306dc17a840707ea02440ff80a3134e025c737824d0ede))) (q (q (ReplayFast.packedGroup 6 0x33bc19d833702d60d8460e87bd1a8e09ca034c00b023201d4170844502021e345bf8c690f3641f45c48d43190e02941fa84770abe0eec0348883068231748b684f480d3002c052811907ea11dc03a875d05c21114080878d16fe31a43cd907d170637ec64383bb00d213d43308585027204fc6b540698016029408c83f508ee01d43ae82e1088a04043c68b7f18d21ca40d6879b04da41f45c18dfb1712350c68780f1000216540928069031604fc3954069830e01a4258923c824b157c1dd863318ba124c8bf813f0315046607880a510b2157c1dd800100161114013888514060b6c4348d1d1cbe32fc307878d16fe2e245c18c691a8637ec140875d20fa04640a2818b0cc619840348c5718f630c42d28c5c823312bc4428533039e07cc53683db19dd03c605288590002002c8088075063a031c38284b31aa6099416740c785921114080878d16fe2e246348d4319a241f4394826d115606b4705850d08e21572052c0010016029401384b3059e10041fa807521fa0cec19b8bcd08ee30741ce873122050296005844505b60294063807502021dac3c6832d16fe31a46438d0f20fa09b43cd84610c3e0f62063c2db0002002c2228a031a3a32fc307878d16fe31a46438d0f08c241f4138879b0c3e25dc2c290a51e25029616d800b088a404403a81010f1a2dfc5c48c69190e343c6a1907d04da1e6c230861f115608fc7c04075800232fc5008a1c8017002c03a8001081a102c20283f9095e14d480981f314ea0aa42cf40758b62002c000840d0816101413b901306321bfa005c5b100ea103443b82db0016090c222800108160fe411a81010bd21d743b58b7f17122e0c5be858f0b2a321c6fd8d231a22118445e80c70fbe1f844c98663129a04fc0c382e3035a328c3968203160501d6005840d081605f2005c5b10592090c2228001014a321c68784610016130443b840d081601d44c48b831bf6348c88688bd0fc2031a03ac001095e090c37f8074818b350c7e2400b801621a406240c78f8a2082062c3f9081a102c20281188017090c22280a5190e11846878c691d8a0b2400083f90816002c80b876117122e0c5be8d431a46344445588bd0f8a20843ef899b0a3e41f413681cd04e102960628001088a2dfc05b86ff14be0b240a1840d0816062c2578a0700ce0292062c44516fe02dc1fc800a814b304421f8d1a80eb281c810400b80021bfc206840b080a12bc5038d4b0016229452880a480170cec251836a800303c400089d30462273c808400180161034202870b000100ae4388cbb0b0e4052000c00b00020fe4202840d03720462000c69b00160fe4202840d04260b240928365037203c41218869114a1efc19d84eb088a3d34347800114be2a0c5df8c13115622f43fe802b07a21ed45948ac50b56031c21a8b47154208541c980c500ea06ac0c582690512466409340c598f604ec11f80c4818f0f4459d860107a21ff45f284450f7e090c058823f134e031c82d858d08da17cc36d8135119e1ae44968a9f11ee302c31e413596aa2d740ec8767160100ae005886901e2090c206840509d6111434d894b005610d459f8b4516d630241e6402b81e21a6c4a5800b10d2090c000821306ca297c4558c13024a103420283f9114a13ac22287bf059200ac03a81ab031604d446786f30afa25b45788c06826b11140938269153e302c762402b888a090c0158461168a3024762402b8b22124c59184450056161460686b5154230c2000c0f10016103420284eb088a0d94634907d0d7e002c0788243190e06e4092840d080a0fe445284eb088a11842b8843504260b24634821506ca1a6c7a6868f06761efc434800111563c5c0588135047e269c0c582690d720e0c2f681ad040208445aa85850696165c58c8b21162e35f41e88f3f08aa1fb2000c6bf001603c41218c87024a103420283f9114a13ac222846118d21efc434869b04260b241b28a6114ca2f1c45e87fd07a2288c59080010e22161235fc00b01e2103420284eb088a343c762869b80160fe4202840d024a06e429a88ad114e16b44d3800f067229d433ac495151516b60b791a88003002c4048213024a0d94078824316522cec2d680010b5619d42e48b5518fa0764373876716ad19d630084348c9f05bc0ba800e8b5b2c8459d86010d35160e2788b4c85df01143bb421383720494005840d02fb10141fc81770a6607ca015c94b0b2225b4249802a824b002c3278125080a1c2a0b9cfaf0ebe3712092c12502860b241b280f10016090c36f844502e621dc2c1859502fa19d445e917f14ce2f220bec00b01e2090c09286df088a05cc2c1859506ca13040a182c90ffa20241e88b2122fe062c52f8a5d14c2321c6dc8cf308c2443436b800103aa1614379924282e7002c078824306ca049436f84450982050c16483f9080a05f41778173031645fc11f8595086a2d1c5a18aa1056603144d9821504d20e4c0d68201042608445608a57053a113c497417385de2c840be800b01e2090c1b281250dbe111426082c914be29845328c871a1e33cc5e38435117a16548bf81730bee285a0b9c445190e1184634821517f616b40d5857d243e05ca177c17d0c9e002c1fc853501e2090c1b281250dbe1114260814305920bbc455818b00ea1afc21a8b471686321c5a28aa113662dfc5df8c09042a) (ReplayFast.packedGroup 6 0xb242c48f9d16fe2e246348d431c22062c9048776824b014409289fd044e150c6aa848b00a227f400080830592271c28a81ff1191089e028812513fa355400082c90106014409289fd1192050c0c58a5d199e1da423a8051024a27f446480010592020c0a1818b14ba333c5308cf304261bec3b48cd921322b946f982272276175c2b98b5c844f014409280010592020c4fe88c90286062c531880f1246230434688690bbd084e16480010df6050c041876919b242645728605242d0806283855c824b01440f4800101060144092812713a6122c1648515027607fe0a18d14839b0b2485c407580021bec04182c919e626cc10f893103ae23446be8a6900e904ee02886951d49049e71a85a2824b000437d808305920144222811f0d2a37a44e9848b119227c428a855d161a2c3c6348cf3042a3f04136411f888a000437d80830592050c0c58a5f14c231a46438cf31be6085432a90991baa3da4040ca571bb2288c31980698b1e10d2028c40d183e1034034800100a20374205817880a3000401386fb010601a40288243139e2054205840507f205e43618edd05d218642dd876b0c5e17d430540698b620b2420680690d06000437d808300a2090c4e788150816415c30c85bb0b16341c3b58b89170618bc43485f51a8606fc7c340698002103437d80830592014412189cf102a03cc22285e5081610141fc80690316297c5308a65190e37cc5e384350c36175445e86490fce2232034c535026646cc5cc405180d22834205805101020fe4000811f09d502060348a0d004e102c000805102f204b40c083f90fa60ef433a4051880a01a4506802700a213aa03ac0010df6020c6798df3136608843708d31038901a62d8840d00ea102c03486f880eb102c000806902f2090c4e78815088a103416d812d1bbe0fe418085331a0e21a48cb8b9880d33ae4028c2c900021bec0418243139e205407984450c4a15dc0288069117a2efc5e48c69190e350c10a84351e0e062c7ac80bd18f501a60008243102a020c37d80f3088a18942bb85e510d621c462e813b0af101460008243102a020c37d80f3088a189416489cf009a014445e886b10e20b62028c44501e60b240008bbf178231a44d982151ce234c4498892f11a223dc462400b857e18dc7024001800201a403a8b09000201a4028807503fe002c4dc882f0ef6256449d407580d20004028800b137201d404089d90dfe32fc3a19054810301d402880011aca049a03ac051001602044ec807481b7321c480859509e9020604080690002014406d8f6307fa3e9a06dc0010bd50206034800100a2002c4dc86ff13b220bc29b877b0102133c48b80db12820f8c21d889d09fe089c74f40db92ba133c4858909134a108c3de85e118fd0206034800100a21bfc00589d9105e1dec29b89b90f5e1cec3918a7480d30004040800b139a01444df89b909da036c72f88c121a20ff403440db801601444dc83eb02090206040800b13820144322408180a232fc00086ff20221dbc513405180a202044ac80db010213bc0008051001627844dc86ff195e242c3b68cc71a95036e1fc840b0102014400580db13c207343c040db80020204028800b13721bfc339895b0a76036a06cc27108561182051c29f1a7a0a92040c40500a2002c4eb800113aa1bfc4dc854f1d9901460058001137a27244e5805106560492028c00b139600044de89c90dfe0202005c00b01ea03cc158805107e208040058001014601460008051040243f2028c00b01e6014406c83ef1ac90366028820100160004051c0f307ea049a028c201001603cc06c8407001603d400080f30146354c02840a380020804005811905d211dc2f48b7d1a222e2466882b30eba03cc06c80ef01c6084c07a80f30145084e28a8e37144200242ae4201881a06dc00541ff93c61bfc39b8d9124b6457a0e6c02706323f4206dccb30e82260a005c0db080e002a0dcc1390b2a1972005c0db00163af206dc00b01b600044fb81b907ea236c2008a1d159a1f5c2a385e3070506e60008deb00d327dc68e84af00d240ac2f38cee81b7103406d417d8b7e196a09acd470a8e2b9a06dc0db001614a2092c3010dfe11ba06dc40d01b6000400584ef13f6009c20287f481b7103400086ff07f2002c040c40b00d312bc7e384ec801702041f8808100d2002c20380d98002280c8088f32810301a40058001024e0fd4040800100d243f2040c001001601a409383f500d2002c09a808110b2028e0be80a3134e036406686ab005a440a040c135024a0ba404085e916fe321c00580690b1610d42fa80a38002049c200817d0146269c737824d021e0e7406d417d8002049c20081fe826b01a409282e9010217a45c48d430002002c0938143031610040338050824f280c80886f8824b0004034800b197e2804793901100d201d2040c06900021a4484b83f508ee01a62068eb7001701a42038069004e020416d800b0002280c093844507e2230408c9011020a21a444e860f0bd21d743df8b7f17122df46348c871a8634440c58139027e0b8c0d781ab0926356c5918a910b0a118427a81250c961af447f89931606379c2268e32824f01a400584070002280c72f408b8d22022a08cccbf216103c65e88f12814b17d43b540698002002c052885901e204641fa90fd00d212cc6a982cf179a)) (q (ReplayFast.packedGroup 6 0x18ca04fc051216a13ac013800100721bd404182e90cda2e246a1818b05c606ac03a8179030201442088adb013e11b47fd409f800200e417480830dea19b45c48d430316162c5bf8c870caa2e044d98b83037e384403a82310eee01140ab863310063e4a01cc09f07fa00e2042c7430f5100e604f8407013e0fc402880750602261468680270002027c04285331e6213ac07982db09da29d4272844308b611748e88133031600e444e91588073000407980750462111431182db091a1bec40d808514be298401c8d0f1be6105c6ea913b0a99027e03a809f0002014408689c713a60d2204fc075000205e4028898506020d1c0968dde80eb027c1f88074813f01d4028922900ea0fac03a83f500a201d419589f11192009c82b80f3023e13b203ac075004e101c028809f01ea03cc03a811d1a7613c424d8dbd1b3635fa08ec075004e027c07a80f30562274c07182c90002145408e86f50b160af43b08b7f17122df468782b319a234442ae8185001211cc0e481bd129a34ca08ec09f0312014404f80f501e601d401382b1059214544e98175030e157400480e301de050c3b4811d000207345528aa91556343c6fd81bf183205ec52b894d039217241aa8c7c82f701d4013851500a2027c07980f502ea1da415881cd1556306474c8aa91bf62a946878aa70592038c0778143023a000455c8d5b06ae16740bd8a3a839b01d401382c90a2a274c0c3855d013e038c07780f302861da408e8e37054607344a681e303d2265c6098c171a1e37ec0bd41e9800216740a182c9123a246c48f85d50bf22cbc6dc8d0f02f5078e004802713a600046ad828514f6304c60a8c1703d6343c6f98dfb06aa1b3c4918970839b002407980e31a65061e1648075004e027c07180ef01e6050c3b4811d0a2a2c345858d0f199e36e46888e37054605ec6ad82851522340a0bdc769028600042ce81e30412197208ec51513a61064239855d1616333c1518d691b41027e03a8027080e01d4013809f023a3b4a04fc11d00ea009c16480510002027c37a866d1712350c0c3889d080205ec099858282f70b240c580670cd632940bd889d114e16b400781c1867206de41d8382830f0b24000809f0dea19b45c48d431e0e162c5bf8c870caa2df46888cd11a1e2e0c03a802713a6047428a8761141e15742008a1d001211cc0db8187039218344a681c083933df44b841c1837e000452b8d7d15622c9c77c8a69065e19c42bb81c1146106de03a8027059214544e98001013e1bd43368b8919a2350c1598b7d1a221d842ae8473001211b42008f0703160a9403c828501622f3204fc075004e014408e8307039227c43e384010f9222740db809f0f81072603a802713a6047416480010a2a07240a18769039a062c52f8a5d14c2298c6878ccf1b7234446f98b111c6e0a8c74c855d001211cc0f4894d132e266448e88f5123e21f40ffc2d90bad07a6000841b1bb22a3c319863d049217241aa800518c9073603a80270802047400090ab1a75072603a802700a204742008175913e0c1c69d849b1b7a366c694864f02ea027c45441b782f632942a081c9094e3914751805f218504966488c1c823b0b24092800100ea009c4ef85891f3a2e2466882b31a862dfc634831d00a206dc08e860d02861d7c3218e96823b01440db8c27036e0b24000812500ea009c4ef85891f3a2e246a18f0716fa34445c181bf19a20acc5bf8c8718d21bd402885150ec20474136855d08020904239847f23aa295c57280790aee2e2c34f85d708c24884407882510c906de1648001024a01d401389df0b123e745c48d431e0e2e0c0df8cd116fe343c6438c690dea195410a826d047e08cc2af81b7039a1574004847323aa295c03c85771672288c27a8dd50c01073611f82c900023c1c286828f031601e42b28e0b17fa35da0dbc075004e049400080510277283c148412580ea009c2038051024a01d401389fd080219bc24d8dbd21aa236a092c05103d201d409d80270a2a000422289d30c460b240a187691f7609040db800908e604940c58a5f14ba321c6888e99010106de4e9800106fa3452092c02708e6002428a844513a60b24000806d00f247547058a97153e333c60581871f760a743b381eb18ca29dc46790ed15bd01d609280f501e606dc1588051105e122c4ef80f301de038c00086fb01060b242dd81cd17122e047088cd11366080450a880300e906de0ff8125080e06da0ffc12501e603d40288127056207344f88051024a03d407982b11aaa073628a89c7091603bc07180010df6020c1648111039a33cc6f981ff0442087c0a18dd50ed2083c0ea82a304fe124c5548c5d1bf619ec41a887d1d59073628a89c7091607320ffc48b01de038c00086fb01060b246798df319a6087c0ea8007164a0f3c6c0412580a204948298125080e07fc092800110361bec04182c900a238d41868f310286062c5308cf31be626cc8bb8227042613ba113c535113a15bc67684e709d6117422c8d7f135e20fc26b4213891a334c4dd8d0083ff04942038125091a000404182c900a238d47988143031629745308ccf19e6355416480010df60ecc041909902861da4109851b0e9d04960288125105e07fc7698051105e122c0008083059216ec2c58b891a8638440c58777052a2e320ffc051105e122c4ef80010106) (ReplayFast.packedGroup 6 0x3cc190826d031608f40998407067a11ac0c0841f1a8e1bb42108cfa817700244cc899b129a112c6af4075817601d2083c59518f503be403881301de0f343da40ef900e204c33d40e38b921ada03ac039080e00e41fa807701de00a403a803900020cf417d80e281df00e403a810707ea03ba083c0750072000403b833d03020fd40148a0100ee00e400088c101c6307419d83830a8e270409040ef8072000403b833d0052280408340d593ee0a4205dc401007101de01c840100ed024e0a0895480ef00e42038075059200e4014800100ee050c05d84b30126183474f832b1a3a27dc2f48b891a860314033818b01ba06ca062c389067639fa049c029017612cc03a8a010e06031404980e2818b01d40148a01017612cc3818d4b11e239d403b8143059200e428a832b0ed229bc06280f3087e01b2062c029140200e44e088c110d230744cd833b183603141c440bb80ee050c03a82c9007200a4000808301aa1d7c30681011d3e3a2c3c580bb1985035603a803901aa0fd4071c0291402355206ac02900ea280419580d5118203cc06e80291a7612746c740d58656000403a802901aa230460e854706762b34024838281ab0b2401c807702860004041818b14ba01d401489c1004a199401c89c1059214543b48143199e0a946888db9005200044cc866313362534063c59b050d02f62228a7880ef01d401480ad005201dc259807500720cac44f8bcd073a05bc2d68d2900f336f4264854a80ef00a403a807700f202b405dc0f30562061401c89cd0202000415e8b7d1a222e241598e110ec2145407780e3010600a40de8245041e288400482f880f300a403a8079015b281457e407980ea00a4195889f1dca00041648083005201d403b8039139a040415e8b891a86062c099832b113e031c69d849d1b7a366c69440779402232203ac40d007101b641d8380807300e41fe806d00ea00e403b800080db00e47d5802900ea27ec4be802900ea01b403c803907fa3e9c352879f1fa101e6014806d00ea00e419583fd13f612bc6f485ff0f3e3f1a03bc179025a13ba03ac02900ea01dc4f7806d00f220bc29b82f31e3901e6014807700ea0c3478f407780ea00e4014806d140601dc41783fd0df101de036807500720ff40148a030b460cac1a3407580ea01b401489ef1f9e00e203ac02900da280c01c83fd00da00e40968029000205e4442832b00ee227a036c405007313b403a806d007213aa036c02913de01b40008e9f0c1a2bf201cc02700da04041748c59081600e203ac4eb0002009c036810105d219645c181bf171238446a18b7f1a1e31a44df858b010600a4079818b05c606ac0d781ad007229d41368443017601d463d8045008e1ddc1b885d480eb2f4c8848ae4807303cc5c48d43004e000403682e90106062c01c8029095e05e40c08075055622141c48145108101d60008027007205e40c0806d0202020c1748b891a8603cc0c582e3035604cc5c181bf16fe321c2c5824307f210d405e8075027e011c21e8c290ba901d65bf8c87143e189c3ff862e807313ac276802700da0c64079882f02020ba40008083005231642058b7f1712404c6a18039031501b60148a0700da0c047a3406d80da0fc40148a071e5e01d4798807909da01de00082c9004e020c07981430316297c63484451c7201da03cca071aa901de00080f30592009c04181430316297c64384450caa19942ef4075881601b60148a0705ea01b40148a07095e0cac6fb83f916ca3a7a036c029015901466be8af7092100e6121844501e631a46438d0f20fa10d47628f7e805300a41f5802907ea00a41f8803900a22744276405180ea00040bc80dd09da014401480390246009c036800105d21bd43c68b891a86062c1e183c7027a04dc5c089b316fa34447088b7f190e01d403b877705f201e43e586d122820f3c47b8461125a25944ca409f8a3226645c7899b129606d40e14079800200e4014805106ed01b60008029010605b2014c09f0802027c000807500a201b406e8407005101b604f840700a200e404f89df00021bd4174807500da0ea40f28d470c1a3a5c3ae878b17122e0c6a18e111bf606fc03c818b1baa04cc09f8139024616dc09a8869183a151c21187bf06760f74221838307020e74527846d0eee0be45c681b1000231ec6ad8c5d14f6163c6a281ec80f301d4000817900ce020c270866f077a2e5c545406d80ea00040bc80510072027c036839f01aa283c44e854520dd01b601c82e900021bd43368b891a862dfc634858b013e01d4028826d047a01b40c5813300f20354507889d0a8a158a06ac05100020a4401c407980720ba400086f50cda2e24708858b00ea122c1908b8d0eee140c86e406d8072162c17480010dea19b45bf8c69013e09c41368b831bf6343c4ef807500a2020c0368079021a01ac239811d0a8a035408f8dc7119e35bc214411f80021ad42cc87570372335208ec0510002027c09d8038821b0004041803905d21bd43368b8919a2027c4ef807500a2157428180d50c1a060c50e40d5913e05dc2b1409f800201d4028809f07fa035204fc051013e03cc3ee409f89da0004013808300721bd417480750b1619b41188b7f17122e0c5c08c871a8638440df89b30caa062c04f881b091a1754370892f0eee011c36a84530fd2055c0f680f594fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17dc1bf89731d32378a041c815088a122c2ae8b0d161e343c4d98ec524f50076000802b141a1aa400e831100c21c048e3401d80560b2c22282430a2a122c2ae8b0d16162c3c6688d0f199e344467985f7003a1ff40418e0710f2488200ec001048600ac22285150596122c2ae8b0d1a1e25dc4688b0f136631a45f9801d02462512041c001088a3b1412185f706fe2d544bb87fd07a224847038a5b0ece48840ec8b5919a621dc0218154805700ac2754057882a075c225910f11c100ae000802700ae067c2c582df00560bf404a8f471406090c1968c59129625345bf8b89170631a46878e111a4606fc4bb80d5117a21e443b8197027a021c04180ab19cd035600082fd1e8e280c01382df0f860354096ca471cc22a4c5cf40d580020bf47a38a03004e0b7c0cf80d5095e02a460883bd0efd03563e1837110020dcc51180f104410256000802b05fa015c01382df033e162c04a82591f3a2e0c5be8b811bf606fc68889b301aa04b4370813b00d605143ae8c4b0c690516000802700ae067c01582df0b160bf404a82591f3a2e044d9812d00d604ec5bf8d0f0bee059c34c8f6b091a2fcc49788f30a9901ae0358c328287424489d820717e504b600080d500ae162c01382df00560bf404a82591f3a2dfc68785f716fa34445c18dfb17123844634819f1006206c7bc86990eba222428c80f50abe18cc5118a7f152a04b40a188f70a3a379a0a1ca5700d606b4234412d9112344428c856d21221a9c28e81dd035606b431a40f59c0e18f40ef909081ab000402b802705be162c01582fd012a09647ce8b8113662e0c0df8b891c222dfc687819f01aa04b4246808717e624bc2ea877711ee23cc02581ed01ea18f2096c0010a66059417e8f791bbe22fc5cc40d5800214cc0b2881b1656073a04ac00100560bf402b802705be067c2c58243141631641968ddf1702252c2468817012900ae02b802705be067c2c5882f202e090c5bf8b89065a31a46878e11129625dc015812d01aa21e4683880b148e39845e88f1304d609c411f80f918f601c40ea821a81ab04b4015802700ae067c16f858b105e090c196894b202e2e247088143107a21dc4c6813d01aa021c73e4143800220bc40c880b0ffe1ed456d840e827b00040b48a750a5a07ca096c0010056015c41782430b16009c16f901716fe343c4bb819f065a25344a58b7d1a222e0c6918b891c221d8425f8877117a1f0c096861310421f7c863412d868a0dcc61d402b8002015c41782430b16009c16f901716fe343c4bb819f065a25344a58b8113662df46888b831a46347c3b0837f0bee2344720812d10ee21c4015898d032e18f40ec881508f2111c570412d848622f45c787fd1246147c763405789d6000402b91f082470004163844501ba3dd401d8a7880af000418a802700ae043c09e80c502ce1a5c36081a503463dd402986790e3e0aea062c8150df6090c2228877117a2efc5de8bc11a1e37cc4d985f712ee25cc762837f129a49ec7208cf508f238bc2ea82072121015e02b807707e6000402b8137062a281c5d480770a4221e401382c70486111409684af14ea1364272876902a2110c22f846300ea22f45df8bc9177a343c1598db91a2225dc1528517018643fc4d4859b050e23743454075872a43d202bc07507e6000403a8817004e12341638243088a0c5406986fb0286021c646811f018a3e9446880dd0a06303402b8aa10429034e00086a9023a042c0698f7480eb00040138315025a050c35480750152048a0a1c8770486111437d8815117a2efc5de8bc1190e343c6dc8df3136617dc4b98ec518961b844a684d31a4e49ea09fc00101ba3dd401d8626827b000418a8a071e8d04ee23c8e4e8273039c63d41378002281c18a86ff0d52471c3d6412d80020c5434b8f6b1ee23cda091cf6b034e35cc7ba805d00b6048600080a907060cec351411f800205a434b81a2823b00043548bce821f00043548f7a821b0dc41b98fa881ab11141639017170606fc5c48e1116fa1d840438083092e1a2202bc001062a009c24682c70486205c00e819702d21a5c37d8087034606940268e3f1eea015c06a88bd10d23b5a06ac2c71792384424b88c4803b090c3b48877117a2ef45e08d111366266c4cc922111ee252c00e90b6818b000440b8315004e12340cb81690d2e1bec04381a3034a03747ba862500aa15c41f283dd0a5621a41dc88bd0fb244ac5e040838486021c40c80ab197620f203bc001062a333203ac00101521aa43a981a6807300040b486971ed5000601c8401000100a62bb80da800300e4203803907ea00e40008029010601d4174840d01aa2764086860d16663a7c5be875d1a2201dc2a8905d017501de01c840d021a000403b833d01ba00a404184b300ea1834062806705d203544ec8b331712350c0c5813f179a043c0918b7f18d209b43948cd11d3e02c42ae8c530a1e3802086c039000201dc19e8083005212cc5e680cd02d63e6444f81e51cda01dc00085b90ef21a12041c03907ea020a079c58b0561020e04180390052103487e408380720fd404180d580ea00e40148001081a0352041c07500720404174865916fe2e246348d430802020c2038077007200a4000833d073e0d7c0b880f3074e0f72079c39b077231841c04083800200e420080750b16020c17480770052) (ReplayFast.packedGroup 6 0x142458d848b05d604042dd8b7f17122e0c6878e11037e087c11081d31a5a386c6be8adf049a29a453b82e72001014e000802b0082283c2c5800d05ca014c00e8f9d16fe2e245be8d0f19a234442fb805b0a262e342ae83ef05ee11fc66f91eb23ce09e4444804d0a32070a02dc001008200ac172858b001a283c029801d1f3a2e24668805b171a1574236848919be2de47cb8f7480b700040068165008200ac172858b141e014c00e8f9d170226cc5bf8d0f0dea140c287850900b6020c02e84890ac62de40928f7480bb01ac2fb8e7100ba24ba041c00102ca206c5958b7880b701040158a0f00a60164284850f0b160b94006801d1f3a2dfc68785f7170226cc5be86f50916016c725806b17e6017629f855f1c59016e0008803103603d42098adb0c650166000819a80a7010401582e50b16090c1fb80530dea3e7440a832d16fe2e0c5c0894b129a343c69189b31b6617dc45e899d08e6037a029c001008200ac507858b001a05940298b8d014e36ac7ba8e1506be2d8a029c001001a0594020802b0a06014c17b80a71b562f1408582af0571014e284850f04860b942c5848b0202127c1968b811296262c4d98db30ffa3b1a020c001001a00ac504804100a600ac1fb80418002010408d800d141200ac0b2811d027a185c0ce88770486205403388bd177e2f0468789b300b2016c0008877102a090c45e8bbd0ada2f046f9806708122de418f86fb189602c41e7903280b7000440a82430236003401585030a1e14242a98b1b1ce21bec716899d1bb2038a02cc815048621dc45e8bbd1a222f246688bbf1a1e00ac02c856d0aba11cc23f82d280b3000440a824310ee22f45e089b31be62f247088bbd0236003401585031636122c37d81431896087c4ce88ea808300040158041001a28241fb80538d5a0fbc7bc4041800200ac02c8445001a010402982dd1ffa1ab434b8243102a21dc45e8bbf177a321c687856d06fe17dc7628e2d1c0e2d5467a8b67069e0d4c5bc80dd09ed014e0008041001a0594222802b1412016c3568f771ef2068c24480dd1eea1dbc2ae8053145e0aea02dc001008200ac02c8445001a090c04188151ffa1a5c43b88bd177e2f245de8d0f19a215b42ae84731c590106015800d008200040b28a090d5a3ddc0d18f750ede014c6654041800200ac284850f00b211140068243102a016c7fe869710ee22f45df8bbd178231a46438d0f1b7237cc4d9837f0bee3b144bb89730c7a38b47388b5519ea2344492898f1baa173c5b380410aee18c202dc001005601640068a09018a102401c405980020034504810e809b21fc54c401d800235ea006c001001a1d840bf802b141e162c28a801d1f3a2dfc5c48b7d1a1e334468885f70aba0724239847f1296253452b81c31446266c74c8cbb03350076000802b001a283c00e83f71af50076000802b001a1d840bf8a0f0b1614543c48b7f17122df46878cd11a2217dc2ae81c91c2a11cc23f894b129a070c52b899b15ae32ec209401389160404690400d800200ac00e86ad001a046c1858be9002626d411c40138002004c006830b003a046c5f480670d5a00ac28a848b05a21bec02680590ed22224088855d188e2c3458585730b92344404f806280b300041858f7307de0c7a026c001002600ac168848b001a0c2c00e811b17d2019c3568515027a41843b4881b022201342ae80d5161e21f444189b31a621e5a009c001001a0c2c00e811b17d200ac85080d2801b000400e86ad00561454165800d062208e47b788890ed2017404a8013077603542448cdf1ed62fa46b98f7500b6016475181d119ed03562ae8c47161e26cc69840138a2a0544444882b0ed20b2c22280d5181a302460082b319a22d146fd81bf1a2242f485191ab0aba198c74c82a70892012c23f86090026382a06ac4450bee0dfc7168473188d0256000801d001a017435683111036337c7b58be91eea016c1de838280bb000418886ad014e1c045f481a51eea01742f8400d800200ac165801d0d5a1454245855d161a2c2c5878c691a1e344467989b3012a0514401881b02aa03544618869112e096c44892210676048c1df907b099613ec006841d06d239720aac6fb076611142fb8d11199e03d43b490bd0c664234249894d091d051637d8d0f088a2fcc09d8e2d0abe49ea06ac001003a227c35688c2812b0004015801d0d5a018472f83a30cfa1e84784808b800202a40454061888a1454165848b0aba2c3468785f7161e26cc5858d110ed23a640308bf31c0e157c62e914b1b65018628a82cb091615745858d110ed23a6466790bd088a2c3468785f7161e33cc6348cd1211a252c58b8ba5103e0184461886922622e3c2ee86f3035e47e2030c4450bee25dc31e8e071c8224840eb849716b201ec81d401d80560fdc000802b141a007404a8061102a0c2c08d82430a2a04f43b48877117a2efc5de8bc11a1e34442b68df3136626644cd894b129a23dc72080d5171e42dc375899d064e17dc36d8b850e4a1e9c38d872681ab000408d86ef1a620984567406180021d0c0304095803a00ac24582d1012a205406a83f7027b0004185811b023d0356121851510ee22f46a68bc8812b000418583f701a50076000802b0a2a0b2c00e80830622025434b8f6e812b205422282430a2a1da443b88bd177e2ef46878d110ada)) (q (ReplayFast.packedGroup 6 0xc5600084be832f00040cb43118002156a186c0011e0900be000802e861700043504309800212b2183c001165508e60008238860700043a84301800231c217ec00112650bee0008b8485f300041d142f78002156215bc001056d0bd600086e285e7000494042f180020f02174c0011ee90656000819485c700041d0425980020962170c00120e50b6e000882c85a7000460742cf80022fda164c0011e6d0af60008726855f00047e442ab80024812154c00120010a9e0008ffe8523000468b428980022cc2142c00123210a0600082ae84ff000441c427d8002470a13bc001178909ce00091ea84d300048fa426580024672130c00123cd091e0008bb6848b0004830423f800242fa118c0011ee5089e0008f6e84270004571420d80023cb2104c0011ff907d60008f6a83e700047bc41638002058a0b0c00102c107b60008310831b00040c641678002059a0afc00102bd07a6000838c83cb000450441e380020c2a046c00101190456000811483bf0004301411b8002046a0eec0011b0d023e000808e814f000405340a9800202a20c8c001032107460008e50839f000469741cd80021a5a0e4c0010d5107060008692837b000435641b98002284a0dac0010d31064e00081928367000465e41b180020bda0d3c001041906960008b788347000472c41a1800232120cec00119bd066e000831e831f00040d1418b80020c520c4c00105f9061e0008c9a82bb00040ae418580020c0a0c1c00105e10606000830882f70004640417980023a020b4c00102d10596000816482ef00046d5417580021cf20b8c00119ed03fe00080fe82df0004209415b8002056a0acc00102b105b6000818e821700040854109800204220b5c00118f1054e000815282af000464c41558002327a04dc00101350516000819c827b00040d241258002103a08bc001022d040e00081a081eb00040d340758002313a02ec02b08120004015800d048601040ca82dd00ba21dc2228a0901a605947bc807500ce0c7c05880790a06351c21284a9087603d42388103117a2efc5e08c691a1e37cc4b9913b0223253484490b682070004121800d032a00ac3ff880b010625cc6008d11132a23c44a1879d128103d6000802b001a065416e8445048615745868b0f1622343c6798d2312ee3b143028247117901e6000831f073a0f741bc8c4e80eb000469b8f7506be07d4740405d8002282408f840900a501060008243001a0654015851500820c2c09e80d30ed221dc02e848708e211f402d806700ea22f45de8bc11a2237cc07a899880eb00040158041023600340ca830b027a034c02e848700b641840c9831f073a026c23e846d10ee1da412187ff101601b41bc83dd1a76137c23180750f3a1e644a188cb18420a0c11e807912de020e4a5894d1a7d01e6000800d032a00ac1688515181a30041598d110542266c4cc894d050d01760158409000221dc3b4800d032a00ac16885150486016c18f80b10aba2c2c5888ccf1a22348c4cd8e87133222f45238e61129a1ffc5498bdd04920a840eb903680b7000408d819d0382326a020c001001a065401582d10a2a0104204805b10ee0174238847d0206020c03c80b1063d040e43b8769088a090c45e8bbf17922f0468782b31be625cc85e894d15ca035407ad13b216e037e2b986f10bad035603e807118f501e6236802b0812020c677838901620d7c13e405d800221dc3b48445005600340ca82d10a2a090c2ae8b0d16162c3c5888c691a1e333c6798d231d8a25dc85e88bd1cc21ffc4058bd10f6a3c4c13880f9092601c4488405b8002010402d802b08121a5c6428067063e026c058839d00ba027c5df80d50cee01e464f40d58486020c45e409f800200340ca802b08fa11141218c871a1e3b144b98977129a231c59e8bd50c0214c42ba80958ae62382041c001001a0654015847d08e2111412180831826343c76289731cc22a22041c00110161ffc0068195005611f4238844505a2145412180830ece0254463894d048226544b98325181a06bc550826a812b2f843da89052489020e3ff802b0a2a2a64263405d80021114015800d032a0b4428a82430aba2c345878b11190e343c6798d231d8a25cc302894d1f521b9451c8c7d0a6239842ba8cbb1179016e000802b001a0654121851505a210240858f75063e0d7c029887700b63bd42ae405b80021da4222802b0a2a00340ca8b0d161631a46438d11024604fc47f899a80a700047ba810b063e219a020c001001a1aa4015819505a21454020804d081202a43a381a10b2e04cc64d815b21fe2c4c6a68b52809b00044a240418002003437f86a9088a00ac0ca82d10a2a090c06e8f75081225ec5a7857108da040c230400d800200ac00680410b16014c08d82f100b6096437a805d0a26020c8f5875d11121e0c5bf8b7d1702343c68889b304f2013428c85f7171e070c23f8d311036337c26f8b970efd020e289809480bb0004020800d00a600ac08d805d010602562c58b8c80bb0004020802b00b6162c006805305e2096437a811b02ca3ffc34c875d0f062e24708819d00ce140c58d848b05d60dbc3bb405b80560fdc000800d00a60bc408d8041005605940ce805b00b9020e1d38b1a80bb00042c58409171a337a02dc00100a6046c00682f102ca067403380410486162c01585030a1e) (ReplayFast.packedGroup 6 0x1dac1af8f8f070a0c8c1da409f83023aec505894d1296009c2c580b7171238440bf819f001a216428f898d1a0e136c2738e610dda295c0338009085a0882020c02f004e003442c80fd088a01040cf82df065a1e343b5894b129a2dfc5c08c69190e343c4d9879b04da09c432a8977018206b43008b3716e2106c3b988e1100604ea020c027001a062c0e682c900821b040b3813d0c5a023c0648451057614bc0fd4041808201244c288c880930fb4006404183160734164802f004e00346f4816905e6019c316808f0136033406580410a06027c07586fb009103ae0e6818b005e281c790870f19ca49343404049858e111400680fd10b2205431186250ae622f40248bbf17821d9c63489b3027616f204fc169005e21a433b867f06c216e2024c00d10b222f46928b8e8083062c0e682c9001a0bcc31680cb00ce05a422280fd005e009c42c815507ba2f0c1bd8379114a15bc50388150df6189445e8571177e367c3ec402b83020b2408481d10336058c09e400d805600340ca804105d6040404f812d0092121c07585e907de2e240b28e1119a2157428180ef0306096404383b681df00ac00681950092121c02082eb01d617a45c48cd10aba143c6298b83037e2af47088b7f1a1e162c1f781010462021c1d980ab1cfa376452b835b01de2ac419a8374846300ac00681950092121c02082eb01d617a45c48cd10aba143c6298e1116fe04b41f78165013e04040dc811101ba039c07c810300ce087c1108e7d1e9504466878c690b161e6c13881ab035a37645728b2315260d8c06d40eb805600340ca8049090e04b404f804102020bac2c581b502ce25fc043865916fe2e245c18d0f1c222af466881bf0156020c73e83b30c0a314c2ae850f1bb2295c5ea8ab119ba0cd44a583ef06b649741ba408382360a9a024c12d013e00340ca8041020200ac17580490eba17a45c48b8316fa33440df8d11005a144c4448ddd07a6157428c88c717c203ac03380a901061f7c118408388e2020c48285750da61742075c0eb005600340ca804100920bac2f48b8919a2027c096802d0a261574238847d0eba2df468888890a322b94549846d170637ec5bf8c690b1633bc1c4834b067207a41908103030606e435381ab0406084431a814f146903ae00681950056010402482eb0bd22e24668809f025a00b4289855d08fa11c45be8d11170637ec5bf8c690eba162c06e811b05d209c401d81ab0c6900b60758d47066e107c0bc802c81d7059418380eb03360e740ba8bc281d7059420f801b0b6d012604f81b520ba027c006802b01fe144c0ca804105d6040432c8b8919a2157423682e1033602c423e847116fe31a409681b503e6060c2c582870eb2044404f800d005603fc289819500820bac0808659171233442ae846d05c202a45bf8d0f036a162c4b888cb1186096c02480ea850f027c006802b01fe144c0ca804105d6040432c8b8919a2157423682e1033602c4054806708fa11c45be8d11170606fc5bf8c69025a06d40f981830b16423428c899b07c209ac0d790b711fe1b4c04185750ba104b600681950082040401582eb0b1614543b08787171233448a7812c8463166c31d412d808204b42c5800d032a040401582eb0ec21e1c5be8d11170637ec5c48cd10566145404f855d08fa0a1c0b781512146377444483d3129a08c2143c00d032a00ac020858b02020bac3b087871712334428a855d08fa11c45be8d1115a62b6c56f894d065a1ec431942318cc61fa4143412d8082162c0068195020200ac17587610f0e2df46888b83037e2e246688515013e01640da8ecf211a15744a6846d08e211f41708ae500ce066c0548a93016208c418d82490a9207540ec86b2817302e429840ff836a3a9204fc02b013e046c1fb840901fe0cbc0c1832a81ff0104121800d032a040401582eb0cb22e0c69180ff10ee22f43ae8b7d1a222dfc687858b0a2a26644bb87c3025903fe0158243008200340ca810105d619641fb809f02362dfc6878a110b1605a407f8183054e0514204808f03362b2c4bb86690cce232c2db9147095236b44a040ff813e046c00681950082040401582eb0cb22e0c0df8b8919a22dfc6878c870486162c28a832d1d8a15744a6847108fa01345728a5714aa398468386e1197615d43648531017203fa04fc00d032a0104080802b05d619645c18d231bf62e247088b7f1a1e31a4121858b07ee0cb44bb8ec5129a102404f875d10ee22f43e1812d0a0609f428a850f0aa201e418381030c2a20843f0865b0b2a0be40d686a7044209c410e8a8f007e03e45c342f99bb20f845ea8438825b2df46888b8919a200340ca802b00820bac2ae899b0fbe020a04fc00d032a00ac02082eb0b16090c080832d129a19645bf8d0f1d8a25dc1fb8b831a462e246688c8718d2014c17c812d131a21c42ae804d013e020c07386c8825b22f4026880b02590be6006802b0082065417583f700a605a40808659171233445bf8515063615740a282f9013e02c40cd4041808206f400690b0808300ac1fb8040867b175c62583ce80bb072405480f480830034178802b008207940b2805d02360514204832f82ca0e9c03c400180022b3a195c0011a6d0c9e0008522864b00043dd432180021dfa18fc0011a5502ce00080b284af000412b431d80021d1a18cc001186d))) (q (q (ReplayFast.packedGroup 6 0x50c2a8818302ca054c310806703361ddc12690dc82a704042c588590dee1dac32a85770ae61654314806100e20bba0a1c58b10b203f43cd827104da195431481ad237504de0068859009200cc015811905d6162c080832d12961d7431c8b7f1a1e2e044d9812d12ee2e2466882b3190e31a44a685150aba0024463847117aa2b94093813101d203ec22b814d19c104c62c586f70caa0252096c1010b162e34245850f1b66200c31e41138a1e044a08cc049001a0fec024800d009e06f427e8096821336f41ee409783c600de122810903a2066c0b0813c8067003402483fb005602a402781b9006e00cc25980971d5500ce0248033009e06e47014037801a216402480330b1600ac3ae804f0372097431c8b7f1a1e25cc4a68b8919a2321c63480a902322e342ae846d118e0e246778b4f17aa049c0e88103030e00dc11185ec824f21642c5897701fa049c30f86f68233003442c80490b1600ac3ae825d0c722dfc6878973129a09f428a850f027a188408881828067012400683fb006501868c0815280670724024802b009e045408e803300c20462019c0a9039207b4380823f01de17cc0198186823b078c02a411583ca0594077409f815211b404f848b012e0c7204fc1c903da1c0411f8cff01dd013e00684030093003402483e7009e027c417818900561d742c58027033e1e0c5bf8d0f190e31a40068859023a0594299812d14060454106412d8056013c3ae858b004e067c3c18b8113662e0c0df8b7f1a1e2df4024800d10b2206c0a1813b1c590476015804f0eba162c013819f0f062dfc6878c8718d2003442c882f037206240b2853300ae04563438977129a02ca071c027056e0bd46a78f290c5a063a027c09f009d03060de8d1c813f03040244057855605640f482a9022a03d2024c0270056003442c80490b161d740cf878316fe2e0c5be8c871a1e37ec6888057105e062404f80e312ee232c08e84af110a280c1d78c231281047600688590b1625cc4a58977005622243ae885f11a204b446780fb19ea2e3c08e8662825b00ac444875d0b16003442c86f70caa15dc2b98b8f0c52047628e814f0c69038e01580490eba162c013819f0f062e0c6fd8057105e062404f81bf16fe343c6438c6917022df4006885902ca14cc4b98977129625340598ebb1406217c4678e4119ea038c31080671baa1902071c9b30056003442c80e31006312c0a184f681c718f4304862703b62d5a059c0fd05be03dc138826d086a10b411e859507c2092c2218a8f1aae33ea04fc1b90152069c09e813302ca07a444480331f1a198a02bc02b00921d742c58027033e1e0c5c18d2316fe343c634800d10b221dc1f688bd01c61854405881512ee3b147308bd100ae06240d380b301ba0b7c08e4057805601243ae858b004e067c3c18b831a46003442c8877117a038c5bf8d0f190e0fb47628e6117a225cc4a68977102a202c30a8c6902fe049c0c0809f048a015c06e85950869049e07e811d9e2609c2071c02b00921d742c58027033e1e0c5c18d23001a216443b88bd16fe343c6438c6912ee3b1408e82df01c50476024800d01520fb40c08ebb14164092071c7c30b1603f407b82710f361bdc2c28b1f16422f441e88f1280930124027c1bd20150126024804f0316009c0b282350a6603bc07181bd130a237c09e83af0942023c0cd825319f5038e37d802b001a216443b8815117a2efc5de8bc1158e343c6f989b31896050c370813b00d638b42e480e3216e2ad42498dd9026203a41c78333076903be0e480a90279013e0c580270056003442c8769009e0adc0938f2f00aa21dc37d8815117a2efc5de8bc11a1e36e46f989b31896050c370813b1c5a172407186bd092603160a38660809f013c02480c4809f013c062c1bd1bd1013e00680fd10b2009c163844500561da40c5887701de03142578a070ade140c76a85271a26109421d894b129a04746348c871a1e039413880f70d9225dc3638f1319ea38245e58bd31aba35f46a48b1701aa0534372890316b20d4c027411d977e304c45e899b11e243d2077c02b10ee003407e8859004e0b1c222818b039202a408e8137027a04cc0c38011006603bc6348c871a1e09c4230837f12ee217c216858516322c846a48f3f1cb503be0158b4b1f1a43fa02ac1c9023a0aac08a8186805700ac00683fb00a902de0c281b504260a4408481de80ab03bc0da812d02aa00ac006882f0312059c05b82af00aa0f9c86941998aee31ea0aac02b001a0fec07781b502aa059c0968445001a03f40158859004e067c0c4826905be1e34196818f027a12345bf8b891702252c4a680670c5a31a46438d0f1c2226cc6d9821f016203dc37b861f1cfa20140cc4155825a003401580ef07f620ba096c0ef001a00ac1fd800d005626141f38f3081df00ac060c3ff001900ae015800d07d203fc0068403005502de07a813d02c60742020c1e3039a047c179808f03a100ae0068041005607340da80b70df2282c1f680b2816f010401581b5001a0fb40068859008200ac0e6858b004e06d405b8b7f1a1e25dc0cf817f065a25344a58ac7030200bc75d8169141612bc04f80c1033602c402b88690ac203ae7f58cec80af02dc5be8d1117120acc708876102fe341c4cd87df101639845488bd117ba092402b8436818305a40a280dd03a2) (ReplayFast.packedGroup 6 0x1d743c48b7d1a222e0c6918b8919a20acc43b8515171a379c74c92210aba23dc48e847f117a159c29e874b038629f41208549054601140f5404d801e162408f82e5001a01347ce8b8919a204c42ae8b8d08da06742d44131801e047c1728589009a3e745c089b31706348c5c48e11102a050c0b48157132204c4725819c82af047c284850f102a003c37a800d117a15441d485670a7a317c4978e71026a23c4479853f08461d2c216835d14fa11a2026c11f038201320a1c00f0b12047c172800d0a2a405c5c48cd103cd04c643489910f2a392c1748176823f00342764033890a06b410e828b04d5003e006809f001e00342018032818b1654062411983ca3fd2007c00d001e027e0de90a8807313cc08c400f801a00e404f887713f20654019800f075204643b482d1023e0ac40a1813108e211f40ab85670a7a22e40be8c15182e08d46f98dfb0482295c5728a2301aa166c2e985b50cb505f629e88770ed2050c006899b133206642cd8231048205f41508aa5155231a46fd865b0b4216fc136417d8416080c10385d5165e2cb46348db902fa09aa118cdd92459066629e85670e96288c06a8bdd14ae241412081d9227648cc150415790ee003408c8769028606540cc88bd177e2f245de8bc118d2321c1598db91a2237cc4cd89990462166c47f865b0cc605340ab8ca3048209ac2ec826684631da4118824112a20a840ec820b040e07fa118cdd915ca2f8406a913b120906662368877001a04643b48143032a202c3ff823911e2352c36d81991332304c11a8241046106663ff880b033224145eb8adf12a22d820ccc7ff101621dc3b481430b32076412484bb0482254437682a1148e019c5548dfb037e030c2e8814d033109260ec85990286295c5728a2301aa163c32d8b4b16a631a470882b304360a9415081ab04be083c11fc14d23a908e63b48143001a266c6098c15190e08b411a824102ae08c211acc1b0566304c63482a1040609ac13385cd01f23822118ca571582288c1c8858f106d08b62cc86e503b22d5a098c2d10ed221dc2ae8b0d16162c3c5888c691b7234446798df31a46266c4cc876910ee050c09888bd045a08c42cd865b0cc616842df814d194609c2118c8770ed2050c3a580d50c0a2d72116d13b11fe03543a541318ed221dc40587ff026218142bd814d045a0ecc10f81d918ed08b636685c30132196a08fc00d01521f5204fc9f902d2073402981a103361384337839d18c236f469483dd114a118c6544039801a13cc00682b1013e00e400681190066003c165811f03cf0c942ae415795ca106c5ae8bf90ae617346018530823f1da416588770286047c40a800d161a2c2c5888c69199e34442b68d231ab2266c4cc88bd11ee159c29e877314462fe44a98c7d082e09042e6863f1bae09aa08fc81510ee122c37d855d023e2c3c58888f319e637cc69183b3189622f463d874a813f00e400681190ed221dc019800f01a60724054811d013e0b140f6855d017e2c345858b1118d2333c6888d23244235644cd8999117a23dc2b3853d0ee6288c5fc8953082e09040ab826f03b703740814039801a00cc01c82c5001e073408b848b0aba2c446918b0f136637cc58581e5008205a41d4804d102a1bec5f9892f18be04ec47981db117a21a44358987045a079c25d824108462ba46de911a845b235446b82fe83cf23cc57281c3165215d461e41db8a7a1d2c0e3cb2905b230f20acc1c705f5055616582dd02a7341417481a48287165485e8147070d04de06a8fa9150e06fc62586e118f504c62e280d50cb604b62c78a46823f2f9c497411982ca351c03c83b0822f07b411c40c98672061a05fc0a9012a061c0ad833920b60e0c05dc459096d0256054810305d20c1c6028b4e809b0134174811706be16cc0904033831627d40198ce30bfd003e00685030066145400781e5037a11ea007c503001a00cc201800e809f044c35b404983ca047c0e6822d05e603240cd4033831627d42b784951e01003e276850304fa14540f28079060e0caa006c00d00920fa4007402b9006288a007c00d00920fec01581190eba162c019800d0092216404a819d001e013c25980bb02ca06c40d286211f3233bc1c481d11b7a0d84191803105ca1b2c1718edb0c72074c5bf8b8916fa24546348ac7190e343c668894304e209b41da81410dee19542ae86db1a5a1b1c05f907919ea112c58140bb801e013c04a802b02321d742c58033001a012442c817f0c722dfc5c48b7d190e343c1598cd11a2225cc2ae894d001202ec6af888308920a94099814d0c4e037407e818505b5013e01581190eba162c019800d0092216437a878316fe2df46438d0f1a2225cc4bb885f1d0e3a64467863d18ba378c84881e708ae189a007c095033a0124006850304fa1454287831f0362013c09e812d09663e6467783891b7a0d84018800f1db6032c48a8bc3117e2502096c02b02321d742c58033001a216437a878316fe2df46878e2d06de424204ac02b02321d742c58033001a012442c82eb020218e41968b7f17122e0c5c0894b129a321c6878cd1037e26cc4bb812d026e157400488c708e22b945ea813101d2115c06a859d189617443e28094826f04dc0068859009200cc015811905d6162c080832d0eba18e45bf8b831bf62e247088c8718d22534281850f131a)) (q (ReplayFast.packedGroup 6 0x162404f804b0a2a000c08f807302fe122400e8d511f3904ee2048002809f013c02541378d7624c2090c6ef0b9a4474498409f801a027c08fc0030812012a034c53d00d1012e00684ef023203fc4178027033e000c246858905be047c40d80871f3a2e245c18b811c2206fc4d987770e721754738813b009631d208fc0ff001a27fc00e411981fe06f400689f51a3903fe001802987fe047a007c13715c9000e006800f024200a4158819907d2000a014c00d0242003c0cc800307d20034090800f0332000c01480ff13ee0164172875d0b121e245be8d1104f223c45c48cd10a260654185855d08da3bf207fc1bd023100a6001800d0242003c0cc80290b2502ee2368ee880af060c0dc80568053000c0068121001e06641f4800d0242003c0cc814b05ca16241d480030a2602ec0ce81b104c209cc12c88891f3a2dfc5c48b8316fa31a46688dfb1a2209e46ee88f70aba11fc01484bb098a108c13581f101b306a40b840299bb22b9452b8bff1526300c33081330292053c18f8d5b01ba00a205dc00d0242003c0cc814b05ca1624001851301761d7400940bb801a048400781990752000c2898059150a06d405480ba818f06bc234400f8006003c1f4800d0562003409080c7013e1d840ca800f000603fc44480d881ff031c0ca800d0242027c3b0817f01fe1bd43c580030a422e24668819d001e2aec17040c781fe0034090800f00060b440a5876102021e2c5c48b8316fa0acc6fd8d1102ea27dc02c8025051205448d590a307a6377433184c5018d05d600782d102961d84080878b1712334400185211a81052e0068121013d03fe0068121001e000c18580a90372347446189fd10d2468c07f808b01b203d608d818501e903660a8817f0a4200342c4878917122e0c5be82b31bf6344485185171722198c91090c71332114c02581eb215a300a045c0a905c209cc117808a81770b8405d80d881ff0034090800f03ba06e468e89fd02fe230c8d1830b0006148407f4121801e0fdc001410583da073411340d981520e0c19c82470242040c028c5b305d1003e006800f038627fc0604039829648da00dc005091d003e00183ed023d000e006800f0072070c1d480d902ca351c0ba81b1046e00e406c816502ea06740d8813d0372003400781c30752006c3108d4700a21d742c482e50f122dfc5c48c6919a209b411e82bf1c36074c0f8870f08461c6425d81050006143c239855c820b27dc8428104800716243ae878916fe31a413881a9190e05041368b8113662df40d886f521221c1c577823b0006165423684290d6206ec6124175801a00e400781c3075203646a3816500a21d7408082eb0f162e245be8cd11a2205d40fa81a307ca21a460e899912921d246a090848347070c1d48d4702ca07d41ee8183006e006c0d18c6d183a22fc26a82bf0e921c644c1908503ce3b420fac1831a8e05946de8423049e384a0f3cd4702ca12dc6de845b03460f7470d8c6d09a905d6007800d0072070c17580510eba04043c58b7d1a222e2466883a901b2006c2c481750aba2e3423689f703e905d6175875d02021e2c5bf8c870b1203f40a08c6904da03245c18dfb001a143c284811315ca2a4c06d8175061615d43da88830b36196c2ca83e082eb0bac3ae81010f162dfc63485890192044c07e879b170226cc006848b0e5d006e6a381650b6e079c2a3819b07ba32b400d40d9801a03640ba82250966082a112c03901b205d40c280370372003400781c30a2a05fc028875d0dea1e2c5c48cd10aba11b4105c19d044905d6006800f0072070c28a817f00a21d744c48b8916fa3344688817513ee157423681f59dca21a460e899b11e232a20bac051001e05fc4c48b8919a2003401c81c30a2a350206cc175001a003c01c81c30a2a05fc028875d0b1203f43c48b7f17122df46348ac7190e0acc6688d11042a09c4072855d084e07d406c8d5f0896379c4348ee481b303f4138842702823a642398dd914ae1ed45608581073203641da41f581fa09c421380f708e208fc3a74175801a0ac40068039001e070c1d4817503cf042c0ad839d0d5613841a18d2882eb003c01c80510eba00340e1851502fe16243c48b8902ea079c6688abb179905d67728175183a066c16141e782fe162400941c3905e06660c490c481ff3544551405181fe00e601c840300a20034277417d83aa08720abc00d1bb21cba0a1c18102d205140e8835f114e10cc76a4051807200340ab814310ee003c2c4803901fa14e4006817f0806405c013819f16fe2e245c18b7d0ed631a46438e111a4634442ca858f042a032423088bd0f8a05f478084dd09d2110c376805115d505f643b81c30ffa379c3da851f1bb1050e01c800d0286055e20191928287003c2c4803901fa14e4006817f0806405c013819f16fe1dac6348ac7190e08542308f0104e2110c7c7842b0769032607e82ac8073003401c82b080cb0e0c022c0c9020500e6006803900ca003c0228195001a13b418d81310c2a02a46b3413183ea09140b082e880cb003c02281950202003427682eb0b121e345c48cd1026213cc270866f18c20194251413180a605a40078195001a13b4175851506360b4c0cd839d0aba11b43378dbd1a5243544524045808a0034158404d823606740c28d6305f5011608f800f001a013401c82e50b12) (ReplayFast.packedGroup 6 0x47c58780f901ce33cc5ad412b8006455a02ec0070812030400383f700ba030208fc2cb09161bec2ae8b0d161e31a46438cf31366031c00d80ff125d0176003840300b901de92484f880bb090c00389d300ba205445e8bc1136637cc5e48cd11c222efc6878c8700ee073403180018236000408f82d101a5047e08d81e3033a0b6c0ac82fb02c2442a069c9d30486205445e8bc919a208045e089b31a6237cc5de8db91c221bec625899d0dc2034c2ae40e394ae356c0a380e28227075c47e88fb043a17f4624853081ff189c47c84f681a714344878ae51ab6022406281c505320872031c243000e274c40a88bd178237cc5de8db9179233441598e11177e343c6438c69088a0b2c1bf897712e6234403181ed01a6157423980ff0482031c13580f901ce371c3b28dd681ff23442228dd917fe02fc06e82db0266038e0618e2881a70b2c283850d121e37645ff80bf01ba03e407382db1d5e356c099826b0b3a0a4c33140bf800601a44aa406393a6090c222897711a20b2c40a848b0df61574100801b0dc2143403140778006205412189d3012e045c22282cb09161bec4b9855d0402006c4ce86e11292140c2868cb500c7003c073822880bb001c70a805d0006001c1fb82ec80bb072400380310097100c003804b03da122c12181c9012e0b2c22280a913a6014402a88bd177e2f245de8bc718d2321c6878cd11b7225dc2fb89730aba0804468850d00ba1d94714405d800637645ff805d020604cc330858f12a9017622280dd0246020447c86e703b2169436c4055815219ac05f4051800602a40e481b300a20682025c0070806034a018c0031929001e001804b037a001c4b1818b00aa0ffc018404b8006001c0c589630062012c1f3805580062ea42528d98809f24d457f404b800600c4003896300ee0ffc68e40318006001c0c58963202612bc06082fd07da14d2003c18b000e011c01883130379011e0018fd08063001c3a08046800f000c4b1818b000e1dd400581bd00520fcc00185370eea258c0c5802705fa128424a84cd039d00a60018537050a0594160843108b639ea005c0030a6e1dd44b1818b004e289400187150e26002c68440078006258c06080030052258c0c580310392001c15b804a800f009c40a86fb0486273c45e8bc11be6312c3708bbd1b722efc6438445000e054402a4031848600a44e7802700621bec40a88bd177e2ef45e08c871b7237cc3708c4b009e0adc0a8844500ab030c27b80e70926328c1e780630d6d013e00180310052258c0c58007009739242d140078006009c37d89cf0486205445e8bc1136614d42b7846d125e23c449888d1192637cc62586e1177a36e45e48e11177e343c5638445058e25cc4a48d090eaa03140038c7b17ae2ff4559804b010e125c8fb404b800637dc250833301fa12ec41983b48063062c01882b700a900c6014803107e6000c4b1818b004e14d47db80d28063000c0238963031637dc054805d01de0bd40c3853500620bf433a84a1099e000c3878d090e761fbc48940478006258c0c58c9c8053000c0c581cd12c61dc43d580270e1a000c0c58963039a1dc43d48027062a059c09540038052000c4dc89cd138a26fc4e4882f061900a600180291396011a014c04f009600a400189b90316044c07f811f037a0c3400e80e309d9047e025811307e6013a07fc003137203fa089c0031372052407fc9bd0181013e00189b9009e272c060404f8096000c4dc84af05fa03044de83ad09d9012e00189c3008f06f474a40298052000c023804b13962704847404b8052000c13489bd009d011e00189b913860162014c003139a000c4e289c904d100362cc86dd0ba9000e006802902761d7407f804b00060fec0ca848702020bac37e400d81fe14242878513005204ec3ae811f0096000c00683fb0812155c2a88195061627dc0808087004a1e2c09b811315ca295c5c48b8314fa02245588e11157a37ec0df82e7043e0d6c1d98605066a0dd440388c10f6a21a42c785fb0cb6011c838411f81fe012c001811f027605fc01480ff0a2a000c2438d51131104ee006804b13f2030409d80ff809600344fd80ff061904660c48f4681ff046407f882e82933bfc0c589fb090104de3c58df50155047e1fd81948053012c006802913ee0162014c003081200a2063c2cb042900a60258003005209a2027c9fb031607342aa404b8006012c1f7804e813f04cc0a2406185d2040a027c149001a031c027904b04a206c40b282b8809f000c027881b0096122404f86f505ca16247ce8b81136624bc7388931170606fc6fd8b8919a22dfc6348149018e06c408f83fb04e61d748f7855d11e623dc4c8813711ae10b446a826b04e217ec05a80f900c104de284841b15ca2a3c6648b5c818f013c0a5809f00960bac001808710361bd4244800d0b123e747258b8917062e0447a8e11037e26cc39c9099015604da027c14902ca047c0dc804f014e06c409e404f823e027c025814900ae16240b28b8d013e040402581b904ba052402b85890f1a2e044d98b891c22000c244850f0a12053c5f9815715be013c53b80c682af2e247088b7f18d206b484c827100ce076a0a7c04b0a12143c04f8101037209740a480570b121e345c089b317123844001848906e61ce484c8156829305240a5c04b000600348d24149813e)))) (q (q (q (ReplayFast.packedGroup 6 0x3546ad8ae511ba06b490a8174809f143422282d1009e34b40d58099121e15d42d3404f84d60a2c10c40058006002400380f10002012c0ca82d113ae27b40028503194a1574254843b161e0e2468d8cf30215001600180f10002012c3ff8009008a07342228007032a0b4412189d713da0184100855d00ca0e241c18c610696133c0278063181a30247088b45021e00140738626821f202c3ff810f0b9603540968530821f3ea4372860901ce18147d485fd0b8e14c2031c50d10161ffc22282d10486275c4bb8973119624fc47880990186018c03e80710b9603546ad8a4715ca163c46e853118fa2d0c082c7650459030e00280e704e234643134063888a0b440318a83150e2a046348c871bf609ac145828f146a030a04cc44512ee34b49078f1280c718147d486e50b86018c04c8b3f1b72196c14d865e80cb03c403a819a80c3012c40587ff039a1114078819504862c345878c69190e343c679897712e6232c030838918c212ec03280710b96189c29880e7106203545234065888a18140318fa9043e006c07381d914f1018e37285c7013214c2027c003009d0186001819513da019c0cd819300c500260228445000e0004025824313ae11b42a88009117a2efc5e08d0f12ee232c6f980f10712000c0d181cc8013000c004846d039a111400380f10002012c0ca82d10486275c4f687ff10160e24033819b00ca02c4652843b00c103c6001833906760cdc0c38c97169901960cd81930209018668d86db031a31a46438d0f02aa25dc4b98241129e09ac73080f0808b000c22280070002012c0ca82d10486275c4f68061021e2c345878d0f19e625dc4658065194a0cdc25481791a360114085c6db00ce066c10f83b30c0a02c47044065800604c40038001032a0b444f68065000606544f6806703360644031c60501620e741ee837b1a361b6c10f83b31c1101860018445000e0004025824313ae27b42368551021622f45df8bc11a1e37cc4bb8973119625240318061011e069c3b881b3115a32c463940618006329419b838506be0f5c03041a78006068e0ca89ed00ce066c0588d1b22761b6c19e410b800600242368445000e0004025819505a2090c4eb89ed0ffe202c0318ca5066e0e2421d8067011e066c4a08d1b016232c436d81a30365018e236813100c6042c02241a3831a31a46438d0f12ee25cc0aa8241129e09ac51180f082ab11c416888c702aa1ed435b858f0ae614c20c6c47105a22a0c5528b2f031a09040cf821b02a607640ea8a9d079e2d142e885310c96191c151419f84062b220c6c47105a2231c3da858f02aa1adc2b981af0a6234640a941558eca09220a9c21b04e209ac0ea80f91c1501160228388821f001c000819505a2275c2ae80030002140c09889ed021e01963b68064821f140c085c19b032204161ce83dd06f201d2061c44505a2189c07c8d5d0926356c5e5890f1e26237413586b7051e030a032c0030262018c0818065030e0f6c19c873b0712133c6304063831a0c1a02ec00302d222b42d680530336040a025c00313da1bfc18e80a90096107c652404b800601443b68003015207243d1871304461cec1c188a31de100862c28530802f005c01082208003000c003805d13e21024001805d13e2001c1fb80008093042c1404001800601744f8804b102a26e44f38243117a2f044d98df3179238445df8c8700021dd40f280070a8a05940b08049057e054c24586fb189624bc031811b01ff09340cd832a80c7000c2a2804902a61bec245877503ca059416081d3088a055407f821f01ba019c195404b800600040f2805d13e2001c201810e8003000c02e89f1000e0fdc001805d13e2001c204800300ba27c400384030006012c020811d00ba27c44f38001000d012e001805d13e2001c1fb8003000e01744f3844513e2090c4dc804b102a22f45df8bc1190e37cc201840900c61dc40e68169036622b434081050b2e17d437d85d5086a019c06e81a08097000c003805d13ce27c4025800300ba03bc4f8419980060ad20b8c00302ca15140cd832b03a2046c1af906f07ba228c1d540c189120b7437d8d9280bb03040038409000601740b881bd1d2d05c600383f70006001c02e83a9080605c40f68199031a061c0c881a68333000c003805d0752100c5a68c970676151c03a819b070505d654381a3043a22f414a8299033d05c6003840300ba0ea40b880030262066465281c3030e05b419c854702ea0f7c1c241c3800632940a282e906be35b20d3c3390a8e0e1425b845d02ea1db46534171800e01741d48403026206640b841a3953a2a1c10e828b04ce176c135419f97922ef47088db90036030c35e86608333000c652819b03260e742a383dc82eb0f541df4171800e01741d48403029f000c6528115030e0ce40a5c389070636f425b4115860e051202ec00700ba03bc1f7814a81df1024003405d800601743ba81e5029e06f463787ab0f5203bc08a8003034e31bc38a870d04fe06740b8813c822b000c3ba81e50a8a05948b440ef83ca06f40d380ef015204540af8171839607a20a7c0070806053a0b0c403000d053e121805d03ca001c4e9810f102a22f45e089b307ee000c0f2877513a615140b28153057e122c37d892f11e21c84684405d80ba03020a5c003037a325209dc6fb05a2274c2228e3f0aba) (ReplayFast.packedGroup 6 0x40418d813102d62dfc687858b048625dc4658b8919a2384463480f102fe00140e08169115a014c5a682d3084a12a4033808f033638642d685b90a0615744a084711356054c342803d0149001600080030b162764080831b026205ac5bf8d0f048625cc4a48b8919a2384464380f102fe1854054838302f20e240a2846d030e0f6c1eb82010aba00444d7850d126a088c2f7857108c214c4073858f12aa2fe45c3841b03aa4992000c003000206f48414001800a009c1fb8005004e100c000402993ba21b450b807e8017067403b8026800300140138409000600140008195022e21a4005849b172e129c29d839b148a0d84267919b0f2630d2005c19d01e20e22002c003000200140f287750096258c014887b039a002a025c3f7000600143ba81e50a8a0594160800110d20f94232805f03f50016001800110d2012c0f1800512c6019443d8771039a0212032c0030a6a15bc2758ced09b6116422e8304800b10241fb8004802f005c1994041811203ec22b81c502f900162018003000a012c08e86fb00820004439886d09162774168886900ca2ff45ef8c5d00fa2c3c603855d0a06141c458800312bd01f60018575102a000443989dd1be626cc2e7892f192616641d4890709c604a2032c04b000a047437d804109162774168800100ca2c3c603855d116a0ac440a886d13ba01f45f581bf00fe285c2ba85f70b9e17242cc8b5c80ff000c2838bfb121e234493f40658096046c002811d0df62054020800110e621b424589dd05a2078c6798df31366312c370892f18f6051c2ca807f0aba0194586823d016a321c3a682b1050634c464981a918a2087203fc003023a00044348503116201f64ee8c93133a01fa032c2d10aba2c2c667829d0546076432982d90b9d012e0018005000221a402580650316258c1f985350ade10c425c845d02550196204804a80c705a42d68b9b07ca0ba43fc81a10b720aa2028c0f90271012e001800110d2012c0288963063101461fb800500960b1c20180030ee20734000886902d21a042fa81b30b2e01445a6805b0a06000c37d8815091627742ae8b0d161e321c6f989b30baa173c49780670aea1f940d0888d01ba14f421a84450751016e45385ad05d2066c0d0404b80060014000886910f6012c20189630a6a0bf42508495099e098c265919b0fee3e12025c003000221ec025818b12c64122027c0a901e20a32025c003000a012c4f3800110f603c443483a9194a2d340c3809b0a8e0e1425b845d0eda0f8a025c003000a122c4ee800110f621cc1638243088a012c0e48055009e23342fb8c8d181a301c37386f319a226cc2ae892b0a1a4872027c04b01521114121848b13ba21ec439886d058e15ac50b8b1716422fec557804f121e15745868b0b18d2321c6878ccf06fe25cc02d80c7017d016e06e80f90206161409985310c9a1d3a027c4450916109446881ad012a25dc0c38c0d00220cc4217404b888a090c24589dd102a1bec64688cd11a215ac50b890f0276047c07380d4800b000c02589ed000a000404b887b08120832025c00313da0014000809710f6083403281e310d2100c001805b0336064c27883a4800b0014031804b000a000443d84090291012e0028063000a000443d804f0291001600189ed000221a400283190812000c4f6800110d2001418c83f7000627b400088690632100c0018771039a000443481690d02014c0d086110335001600189ed000221a443d80050812062c29a856f122e133c26587f2800b000c000887b13da001429a84af05f9001620180030eda0012007c2c71c12499400740058006000443d804b13ae21cc4368445048627b445b80050132000c43482c7088a02c4038807d01861574281873b07c6252447889731812301c5a2810505b214c432486bd0de2173a061c00300e201f42228b0d161e321c687862712ee25cc073894901aa356c6398c5d11e223640828c7c813301c403e82c708fa11c42a88211040e382c061826b01aa2a5c54e8c5d199e2d142ba82a10c9a14c2002c0030132000443d804b13ae21cc4368445048627b445b80ef08da4164597800481df275c439886d088a090c163886901620016001913b01be1114163800505b2174c32486530cae14c45a38b4515420acc6048205216625ca04cc003000221ec078804b13da21a43b680ef0712019c439886d10d222dc04c40ef8006318449a853b12c226ba04cc6db13ae111412182c7000a2cbc59a80b118d2321c6878e11056611b423e84710aa2054c04c83888163000c5978b351a1e33444b985010ab902660cd80b1033e090410786c90131001689d81fe8003000400282f080cb000c03240cf80063a7a04bc003039a27b40f18f22800b03bc00082f102c20012003cdbd06be07ea002c007000a0fdc001877503ca15140b282bf022a09540cd40758006228c14b40058006000400281bd1d3d01960f180ce80c7000c3d28310800b001c1fb800480c30534057404f88060112002c001000a0584022c4ab001303c403a819b071100160038403000600140f1809700b6066c0c9839d09e234ec6528108800b1114003800100960654168824313ae01140e68009000a22f45df8c69009e039c44d404f93ae0b4412188bd179233442ae850d040211145df8d0f12ee2f046f98e1118d2348c027807d00e2)) (q (ReplayFast.packedGroup 6 0x1dac3af80690b2a33d40218001020218ec68380d50ad5010e5bf8c8700d211842bb85730d922e0c6fd87ff148e22dc030862a80730fa4002403388060016001800102fe040400280330086123401c882f00e6277c57e801d0ebe2624043881b16f60db431d8b89170604dc2cd8e11037e017c11080df17ae10b48b140438002000c019800513c61ba401cc03909da00ce000800502fe04042c58033105e2754121878d16fe2e245c18b81190e384469189b3008a123440b8811125e24c402c88bd0fca233c021804b062a15ac50b8b2117ba017c03d862b18f6161405c405f8002000c246817f020208aa025c0010202162c0bf878d170226cc076848d170606fc5c48e11010e175c6698cd68087000441782430b1627540bf81010f1a2e0c6918817117a2e044d9848d125e1f945c48e1100b220445bf8c8718d2010c18a856b10da01443da821508c218ac00c8c3a8087000400187e5171238442468059102e2e0c0df817f0202021c6698497008616bc2ea4045800200cc417800507e600040198005105e162c4ea817f02021e3402283151706348c121804b117a21a4001809c809700043af803d0b1620bc4ea817f02021e345c18dfb171238445bf8d0f190e090c406837100b2012c5e981fd0ad6163c0628373021a14c4110894f0d8a39f466e4059800205fc080806f24f9012e000824313aa162c0bf8101009601442ca876a809700042c589d502fe04043c68b891c222dfc6438c6900a231ec034821500f630ec1a240458002000c01e8b83037e2dfc687824313aa162c0808819010e20f42ea80ab07e61f9c02190671119010e5c181bf015620648f7862f00a215aa019c001000a05fc4ec84870072011403985bb171233441008033003a00040bf85bb170226cc5c181bf1712384408080871036125c1108d310dc203b46b040338002121c0bf89d90b762e2466882011c222dfc634858b02022e340198e150a1a030400d8ae503b2010a022c003000200e4002848713b2162c0bf81011d9e3a7c02c81b9004a05ec3af808716fe2e245c1813718d2321c7088cd1037e125c110821f04022b940ec81d51bb2295c04480431e32175c4038a230c66163c29840438002162c0bf805114f100e62048004806b00042c4810102ad001601a800509d900d600282b10002162401c8043006900e60018035000a278c01c83f700b100e600282b10002000c3af803502a20014288817f0202162457a8b8917060acc6fd81bf00723f5c35783f71d2e06e40258ee4806b0014158800300020014022831b026200d402f861502d222b41d48b4c80bf000c6134035815213cc0a74005806a019415b8001006a017c0024065800200d4002817f020201944178c5917122e0c5c082b3037e26cc036807710f621d443781c1102a0f1c1e28fd7038e0004001887513a22f7c831902c80ef000c000817f105e040462c8b831a4637ec5c482b3048627442c5834d117a20543fe831502a21d7c357851714462fec4aa832c80db00040bf8005006a0194417810118b22e0c0df8d231bf62e241598e1116fe31a4036886910f60c5440a83c7078a01dc03e80011fae048a03ec103048e058c0ae860680ef000408086e102fe019c0cd90990baa0574268874e80db0004417824313a222f440a8315015205443af832880cb000402fc58b008714445c64035806a13ac00180050086227402a805f03260c0202fc0f10cd6052a02dc19b032646a202ac00320c9010e00180350086016c02a81690b0501560008035008603c402a405b8006000407888ad00ab185402f4043800200d4002858b0086019402a805b0a062e32032c0f100bf02a40db40558002122c0bf89d10b1604043c68b8919a208045c089b31c222dfc6438243102a26740698c931c9634c450b811314ad010e0008003000a27442c5817f02021e345c18d230486122c01a8869115a22f40698054806b0004002817f020200d44178c5916fe2e0c6878d230086014c00180010a6a03c426c84a107120c0c0cd86150b59014e0018001115a325c30a90470611010e0008003048614d44e8858b008622f4434812500b62b5443688730bee1dca021c815208e0c0a01ac001000603c400289d10b1605fc080831b091604c40b58b8d16fe2e245c185030a0e14346348c871a1e38446fd8d23006617dc4878dd915ca2b5c5ff816f1166090c1968949006a26bc39d88f10eaa0db440a80d11b7a0d848cd4035800600040808869115a30bc06288bd017e3ea43fe805114460534021827a800b0004001858b02fe04040028035007a14441fb8e9f140a016417b81b902f605445c48b83056637ec0df80391fae1abc460804b8002000c08088691b22198c06287bf079e166c62e881d01aa175a01ec00303023c7a01ac005007a00d4000817f02022764288816b16fe2e2463482b319a20fdc2ae81b505ee11f423881510072145c5728fd700a202f201ec005019e0fdc01ac003000212bc4f78035007a250421f83890e1202a201ec00317390016078800524ee01b2002c00301e2001429a84af14ea242c33a8eb303ee3702002c00321fa000c000810113b20c6c098816b16fe343c2c5824312ee232c002803d038205a44568053169a0b4c254819b0b5a267c939403d80020c6c09880f10c2a02a40bc90db02890016001800113b2) (ReplayFast.packedGroup 6 0x41758013002e0fdc4ef8005020216245c6878d0a0a142c5bf83c3078a00d40dc80a91d2e044406e810302be1d1446140358002277c17581010b121e345c18dfb171238445bf8c69171a122c00283b3006a06b484c82ad00e2039c6354035800216240028dd915ca00d43ab803c806b198c330859d020d00ce00080030bee295c20d8bf9004a1d5c7148da6804b198c3578498802f000c012800502ca151401988ad20de0f941b08403036a182c34e85b9002d00ce001800502ca1514019889d20de0f946de80350306074407f8cfa806b000c0008033004a001400989df09160bac080858901fa2e343c68b7f17122e046348c871c2226cc06480f70f3609b40a084bd08ce113422787771c9624b43e18035184e3e4442c85c10eae2d5a01ac0010b12172c401916501b500ce2018025800600040098033000a00d440a8545004a1df44568d790032162472588f107c622cc1d44035800615140b2889d0b6e015402d866a804b00040028165004a1854041403381e2004c0548090804b000400189df05d604042c4878d170226cc5c181bf16fe31a45c6800502ca122c40a86151896392c01a844f08ce12f413680dd00a2040c5ef806723ed004e009802507ee006a012c01307d20004175810100861d5c01c80330b1627643c68b7f171231a4668800300022814009803313b200942c58041093a34ec000801305d600142368c610aba12ec2858dd9007b00f463140438002004c01c803313b2010c93b80408067000c5028d1d037219bc24e890b0065010e0018039140a34740dc8013004a010400082eb020216243c28b831bf62e246688e11002611b4630855d076612ec1e1850b078a295c33086630b2a445a020c003140a34740dc84c3061e0e0404784b5006500e61fb80128033000c0b2854503060afc126824f02e1004e0028013003200b6201801b800602b200cc003115a05942a2805d00ea35e402d833e8027004c0008003000a05942a2802d01e201d418380190c2a02a41c4833f18c249dc57981348033000c002854502ca0c1c03c81028027100c007c00321f90016000800f002620bc1fd80048027000c000800f105e006c0da8ce9002602a418b8247027a040c878831b03a1004e001800100261d6c002800f105e006c0da8e9710b2162c00c89df02fe3e745c68b7f0a0e14346878f64802f06d405483170b6635c40d0401380060004002800f105e006c0da8e9710b2162c674801913be122c0bf81010f0e004c5bf8b890a06141c2868511059e2b1c6878e11178617dc4bb838b11a2233c4878ae5156200e400b83b480370004007882f000a01041f4801a80830004001800f105e00644ef817f13122e246688e1116fe343c643848b000a04042c58859065a25dc1008b8d11a2233c286841b15ca2fe404980398002003c4178019091600140bf810101fa010200dc003001e309a00cc01b003100ce0008003140a3bf200dc001001e00e441740198006003c50280031aaa003e00283ed000a0ffc00080330036060400789db000a14e40bf80470b1616ec5bf8b831a1e348c02188bd10d2012c017885f00060004007817f0b762e0c69189db000a14e445e81010b1601143b5865116fe321c37b887310da1d7c5c089b30ad6454459080890d6a0b5400c8584808b0004007817f0b762dfc687858b13b617dc022856a809700040018181006e14d430a832702d2050c1bd8b1480870004007817f0066006c0c080470b762e247088b7f1a1e321c2c589db000a14e4080881510121ff401780a900860f4459082cd008a1dac37b85fd0b0a076400c8023043501160008a930ebe003c0bf85bb17120acc00280e908ae05340ea80a280870004007817f0b762dfc643858b0066006c0c0800510da163c0a0817301ba027a00dc00507fe000c000800501fa162429c800f13b605fc080878d16fe321c2308c69042a03245c089b31706348c5c482b30ed600cc00d802f0ebe01a42ca8043117a194402280190e9e0d641b68931089e1f3430e40458002000c019801b005e04040028539001e276c2c4817f01fa1dac3c68b831a462dfc64380690b2a010c45e865110e61d7c2308c69042a03245c482b31c223ea466c83591bb21d3c2bf87b48087000400280fd0b1214e400789db02fe04043c68b7f190e1184634821501922e2470888090ffa0f445118b2114ae11e40eb8fa9043a00648c2401b8002000c00280fd0b1214e400789db02fe04043c68b7f190e1184634821501922e044d98b831a462e247088d0f006620542bb8d070c3621a412b868701ca25545fc841b170e11e400d403d835e1ada007c00507fe000401980050086275400780a924de0fb4815400f800200cc02189d5001e00f40708004807b000c0b488ad20562c52007c043006600f40008589000a14e407e81010ebe2bd45bf8c87086a165423085770ae605fc6348215170606fc5c48e1113aa00cc78088bb0886312c8ea800e808700040028033007a03f42c4817f02021e345bf8c69190e343c10a8043005e02a493783ed20561a1c09380bf17e22f2a021c00500860fb40008003000a05fc019803d01fa1624080878d16fe31a410a8d0f190e14e43b58169115a2c548158687024e20c45e58bf112a9010e0008005006600f407e85890a7205fc080878d16fe321c23085730d92))) (q (q (ReplayFast.packedGroup 6 0x1572008c02500220ac201ac0070002000c37a8b8113662e0c0df89df23ed00460028001000e000c0ca800f004a061408d821303721bd444e89df00262e044d98b83037e37ec5c48cd116fe343c0bf803d006a004401f8489103647bc0768b51040224bc498850d121e038c06b90670fca222a01fc0f1036d00960028001000e000c0ca89df00262e0c0df8dfb17123344159875f02fe003c02081510a22428c28b804313ca00742ae8001000e001437a86af08fe11cc52b8ae514fa00ac01285750bae173c01f859903d50096357914d004900ae407802a80870014000800702fe1d7c0ca89df00262e2415980410a2242f45c18dfb02a21abc28b8cd1147a2dfc68785f70aba11fc2398a571582288c1cb888707961fac33140418006003c61380050002001c0078195001201cc70a80070002277c0098b8919a205fc244855d0a1a08045bf8d0f0bee2e044d98b83037e321c37a881b23de03b4698892f15ca014404088f916b900260028003000e22740788009172e129c29d839b15e63e24174403d80020014003819513be06740ef848902b60e748b9855c801f001c2018001001e00e62c480f2806b061c0a2400f800e100c007401f8ef600a2007c007001e007c01083f7009d00862048006801f001c002800f07ee102441d804c801f003c0104029800600140d8854502ca05dc13b804905810086003801f08120fdc00280030362029c2a281650229003e00080070486003c4f0801316fe2e0c6878d2312ee00a445e8921004100a60038001001e2784121801316fe343c4bb88d10bee2e246688c6905ca22cc439886d00521ed42ae847319163762010c001000e003c4f0824300262dfc687897711a217dc1bf8b8113662e246688c8705ca007c3fe892312321574100850d121e02047638b1f01f2163c0104027800644e200fc001000a001c00f81850c2a100c08d83f70425007e0008007000a18542018209000e0fdc0038403003e1024002819d0141007e0008005000e1d7c00789e10dea0b942c4878d1706348c2018b8919a20acc5bf8d0f190e205430a8409048606742fb88bd10e621b4014813f0aba040c239813306a1005e06e81d1007613da009c00102fe336a007c00512ea001a006c005033a06c40b2813c800f009c002c003001e00341b3800707fe00340078007032e021c27580030002004c4ed8007091a0014006877d001e062429b81670582074c080858905be33c2006c003000a003c29b8189001a005c4f9856f19da116c7c14017800e0ffc006800f09d500360018005001e14dc006818913e615bc0038013086212e422e845b0ef60662006c00707e60ffc0018001001a004c4ed8101000e123440b82df0b121e345c089b31262003c5c18d2316fe321c63480050a6e06240b291930486204446788bd238215ac1548b21028a0374230801f0b090036000800f0026276c003881705be1624080878d170606fc5bf8c87000a06240438615001a0fcc6ea80df015605948c985fd031e090c06e84348027000c007800513de046429b8189000e004c2b7891709960f9c001800f000a059444e8ff08027000c003800f000a27bc1ff8118801f001c1fd8005001e005c0098167036a020a007c00707f6000400b80f30002000c00280170306004c12c8007001e206c4ef8087090e0bac0808b8d1f3a392c5c48b831702113c70881bf136608846ea85d7126210b453981f8801f001c1f7800e8037000c4f28afc802f000c0008005002e059c2c480130efa06d47448ce90036001c5c683fb07de140c031401b802e004c00d4017800e0fec0008003002616241758101002e277c3c68b8113662e0c0df8b89157a38440038487000a2e341f7850302ca22741f2834b006a206c04380c107660dd46ea8e7d01560cd455a844d17c207e201ac1b91185005e00383ef002d00be3ab85fa802f003c009c409000f000c0028013031214dc00b877d02ce00bc00389f3075e15bc2188e7a805f000c4f784af0add001e0008003000a004c0c480470b16005c017824313aa1df40b3803505be205468380070a6e040462c8b7f1a1e2e044d9886905ae23348168c69057e08f4160832d04da252402889b7007636b2003c003000a004c00b877d02ce14dc0c482c1000e342a01ac0030a6e062415f824d033609d40a24017800600140098189006a120c9308016806b000400182df000a004c0c480470b1614dc080803513e637dc2b780fd10b212bc25089d1093e12ec3b5832d16fe16542c78c6912aa09b478d8bfc806b000400182df002e00140098189008e162c080887b13aa090c62c8b7f170631a46438d2307da22f48098ddf102a20243fe80a9006a15a4190403580020b7c06e82e904e200ec0d5862a802f000c00980050a6e06240b2801700323eb44d080ea802f001400980170006059429b89f3113a0a145e184cb0941005e001800105be00140098189008e040400b866d16fe343c6438c6913a205942c5853704860cb44bb803501fa09b426280b2806b000c0c481650a6e2e6402981f2802f000c4f784af0509004e009801707ee000c0da90688027005c1f4800100060bac009801707ee277c0028101006a0ac402b858b0b762e345bf8b83170214142858d0f1bf626cc2fb83c3078a00cc468806b12ee25c4401882714462fec6d340358006) (ReplayFast.packedGroup 5 0xae00180050a8a069483781d08047000400180070dea277c4bb897311a225545fc8bfb083600ac23983c8802f0004003800500261bd44ef801900661e0c5c482b316fe321c017819d002a061400b81a505b605640bf8133004612ec2838b97054a074c6554017802a005a019c001000e0014001800f113a005400887250b1627941d48ca5195e138c6de8d7f04ca3f6441f82bd0e3626b2011c02f0032008a017c003001e004442c8c268033000400a87550ebe0062011c0050002001c00986f513be1e0c5c482b316fe343c00a8023007607440d2817f1ad23d940124023800e000400280130dea277c3c18b8905662dfc6438015002213dc06e80e901f606946d08d5b02fe483410b829e802b001c00883e9000e00441fd8001000a000c003800f002a06e400989df002203f417285891d2e003442c81e10ebe2dfc5c48c69190e343c159827101ca031c0a086f70d0e34b4119802312aa053473b8bf8802b001c00883e90029009e1fd8006802b0004003801101fa0b942c4801313be3e745bf8c6904da343c00a84c50d0e009200ac001000e000c2c4801101fa0b9400989df1f3a2dfc643814118d209c41368b8113662e0c6fd8b8919a21bd40078015082a11fc0dd842d0aba24c4407880300562d8462e8b07176a1494445828f015d00560008007000600141728589002203f400989df1f3a2dfc634826d047a2e2466880270aba140c00a81b102ca455200ac001000e001400989df0b120b947ce8b8919a200442ae80fd16fe321c0a08c6904e22e044d9850d121e2b7c0158bd7024200d400a8eae804f00040038003002203f42c48c870282343c00989df08e637645ff802512aa1a1a012c003001e309a009c00700220fa4001800f21f900460008039000e003c0088013004e0fbc002811b1fb60092013c007001e004400983ef000e0004002800f004e00440d88259032a277c1728f9d171233445bf8c6900260824017803301ba0ba40b681ef0002001c172855d04da08f470e4033800a00942708b96805f001400081b104b20654236802521960ba2013c005000e0004008800f036209640ca89df05ca3e745c089b3170637ec5c48cd116fe343c00986f50bee00f42ae83c3078a1414285803311a201ac4bb892d1006157c01386b5005d00f60008005000e065400981b104b2277c1728f9d003e2dfc634846d004a0374174827103de0362012c005033a06c4190401f87de001a009c005000622742a2816517860e740ef801e8023001c0028195001e009400883ef033a03d40dc8005030a001c002800113be004c5c48cd107de0674159875f02fe428c0e985110176)) (q (ReplayFast.packedGroup 4 0x32c00880411785000642c8b8113662dfc6878c87000210d4030883100450026002805d001600ec004805f007100160168033000a2e24668801f005e00f400b801908da0192002c033001e0164017802d000a017c00e401b809a0742005c00b00350016002800b011501ae002800b016d01a600585ac80cf002c22040018dee0002001c0031699019600582e080c7002c1694061800a41e202fc07300010176002800b04e5016e002821280b33e7400040578016000c67440558006002c456405380061dea028c0030a89013e0058166809b0014046404b800a077a024c005014d011e00581c0808b002c0da4043800a06c2020c003134500fe00581a0807b00140ce403b800a061201cc00300162bf201bc0031d2d00d60058168800f00041728006806705fc000402f87d2001a016c3f7000d00ae2c58000804b162400040198aba001a00bc511000d005600089e1000d004e20180068023002c340400f8016001c002802d0329002e003801107d20014007800b037200540c28017006d002e00380130015005e003801387f60042005c00700220fa40018001000e001400a800f113a00ac00986f513be00640198783170226cc5c18dfb16fe343c01781850022005c2cc8025006a008c25d8b97001500d600380010026277c2c790670cb5) (q (ReplayFast.packedGroup 3 0x4002802f0561001600380130006001408d8062800f00040054005800600ea000c02b0001000e01280018002005402b804516bd00060008003000a001c009806a800f000400180050086013c0298051057e08f4007800701fa09b46348b7f004e0164023800c800b014402a8053005201a40254003805a0004021802f00b9000600280010026008402a8035007a03c4729800280030014019800f0012005c0008059008a00d40248103002e01540084017808a00d401d813d0036016a000cb7f1a1e31a40048005008a015401a8033001e03f410a802704e200f401f803710b21a1c69680010023019c018812f019a) (ReplayFast.packedGroup 0 0x1007a008400340018006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700452 : (runProg 6 (evenMask 217) (s700452,get4 s700452 0) p700452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3898 := (m.filledC 14 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
  have Z3904 := (m.filledC 31 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h24 h40 h94 h109 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u45 := (R u109 Z2276 109)
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z567,Z3306,Z567,Z567⟩,⟨(R u24 Z1215 24),Z3873,(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R (R Z1897 u33 33) u45 45)⟩,⟨⟨Z158,Z2803,Z158,Z158⟩,⟨(R u94 Z716 94),Z3432,(R u94 Z716 94),(R u94 Z716 94)⟩,Z1408,Z2027⟩,⟨⟨Z269,Z3017,Z269,Z269⟩,⟨Z813,Z3591,Z813,Z813⟩,(R u94 Z1552 94),Z2267⟩,⟨⟨Z353,(R u94 Z3203 94),Z353,Z353⟩,⟨(R (R Z1037 u88 88) u116 116),Z3760,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,(R Z1734 u33 33),Z2435⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2652,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z591,Z3323,Z591,Z591⟩,⟨(R u89 Z1277 89),Z3897,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1933⟩,⟨⟨Z182,Z2827,Z182,Z182⟩,⟨Z747,Z3458,Z747,Z747⟩,Z1431,Z2070⟩,⟨⟨Z290,Z3066,Z290,Z290⟩,⟨Z829,Z3639,Z829,Z829⟩,Z1573,(R u109 (R u105 Z2321 105) 109)⟩,⟨⟨(R Z402 u88 88),Z3245,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1076,Z3789,Z1076,Z1076⟩,Z1774,Z2480⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u113 Z2726 113),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z621,Z3341,Z621,Z621⟩,(R u89 Z1324 89),(R Z1975 u118 118)⟩,⟨⟨(R u1 Z212 1),(R (R (R Z2888 u88 88) u116 116) u118 118),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z775,Z3522,Z775,Z775⟩,(R u25 Z1464 25),(R u41 Z2124 41)⟩,⟨⟨Z308,(R Z3100 u116 116),Z308,Z308⟩,⟨Z925,Z3672,Z925,Z925⟩,Z1597,(R u109 Z2358 109)⟩,⟨⟨(R Z482 u9 9),Z3268,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1148,Z3828,Z1148,Z1148⟩,Z1822,(R u49 Z2523 49)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2753,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z680,Z3394,Z680,Z680⟩,(R u89 Z1379 89),(R Z2001 u40 40)⟩,⟨⟨Z250,(R Z2970 u57 57),Z250,Z250⟩,⟨Z791,Z3557,Z791,Z791⟩,(R u94 Z1535 94),Z2230⟩,⟨⟨Z332,(R u109 Z3147 109),Z332,Z332⟩,⟨Z969,Z3708,Z969,Z969⟩,(R u94 Z1636 94),Z2392⟩,⟨⟨Z529,Z3284,Z529,Z529⟩,⟨(R Z1197 u88 88),Z3857,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z1855,(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z574,Z3310,Z574,Z574⟩,⟨(R u24 Z1219 24),Z3877,(R u24 Z1219 24),(R u24 Z1219 24)⟩,(R u109 Z1905 109)⟩,⟨⟨Z162,Z2807,Z162,Z162⟩,⟨Z735,Z3437,Z735,Z735⟩,Z1412,Z2058⟩,⟨⟨Z275,Z3030,Z275,Z275⟩,⟨Z817,Z3613,Z817,Z817⟩,Z1557,(R (R Z2271 u106 106) u107 107)⟩,⟨⟨(R u24 Z365 24),Z3223,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R Z1041 u88 88) u116 116),Z3764,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,Z1750,(R Z2459 u40 40)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u49 Z2687 49),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z601,Z3327,Z601,Z601⟩,⟨(R u25 Z1292 25),Z3903,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1943⟩,⟨⟨Z186,Z2831,Z186,Z186⟩,⟨Z755,Z3464,Z755,Z755⟩,Z1435,Z2074⟩,⟨⟨Z294,Z3073,Z294,Z294⟩,⟨Z902,Z3649,Z902,Z902⟩,Z1582,Z2341⟩,⟨⟨Z459,Z3255,Z459,Z459⟩,⟨Z1084,Z3801,Z1084,Z1084⟩,Z1784,Z2485⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2738,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z643 u9 9) u45 45),Z3363,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,(R u25 Z1344 25),Z1989⟩,⟨⟨(R u65 Z225 65),(R (R (R Z2892 u88 88) u116 116) u118 118),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z779,Z3534,Z779,Z779⟩,(R u94 (R u89 Z1474 89) 94),Z2143⟩,⟨⟨Z316,Z3105,Z316,Z316⟩,⟨(R Z934 u81 81),Z3680,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1601,(R u109 Z2365 109)⟩,⟨⟨Z497,Z3272,Z497,Z497⟩,⟨Z1165,Z3832,Z1165,Z1165⟩,Z1833,(R u49 Z2527 49)⟩⟩,⟨⟨⟨Z146,Z2787,Z146,Z146⟩,⟨Z693,Z3412,Z693,Z693⟩,(R u89 Z1383 89),Z2006⟩,⟨⟨Z257,Z2987,Z257,Z257⟩,⟨Z795,Z3564,Z795,Z795⟩,(R u94 Z1539 94),Z2234⟩,⟨⟨Z336,Z3166,Z336,Z336⟩,⟨(R Z988 u81 81),Z3715,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u94 Z1645 94),Z2402⟩,⟨⟨(R Z533 u9 9),Z3294,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u24 Z1203 24),Z3861,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R Z1865 u116 116),(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2643,Z35,Z35⟩,⟨Z579,Z3314,Z579,Z579⟩,⟨(R u24 Z1223 24),Z3881,(R u24 Z1223 24),(R u24 Z1223 24)⟩,(R u109 Z1912 109)⟩,⟨⟨Z174,Z2816,Z174,Z174⟩,⟨Z739,Z3446,Z739,Z739⟩,Z1416,Z2062⟩,⟨⟨Z282,(R (R Z3046 u107 107) u121 121),Z282,Z282⟩,⟨Z821,Z3617,Z821,Z821⟩,Z1561,(R u109 (R u105 Z2307 105) 109)⟩,⟨⟨Z384,Z3229,Z384,Z384⟩,⟨(R Z1063 u17 17),Z3771,(R Z1063 u17 17),(R Z1063 u17 17)⟩,(R (R Z1760 u97 97) u106 106),Z2467⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u49 Z2698 49),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z612,Z3332,Z612,Z612⟩,⟨(R u94 (R u89 Z1315 89) 94),Z3909,(R u94 (R u89 Z1315 89) 94),(R u94 (R u89 Z1315 89) 94)⟩,(R Z1947 u40 40)⟩,⟨⟨Z194,Z2839,Z194,Z194⟩,⟨Z764,Z3493,Z764,Z764⟩,Z1439,Z2078⟩,⟨⟨Z299,Z3078,Z299,Z299⟩,⟨(R Z906 u17 17),Z3654,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1586,Z2345⟩,⟨⟨Z473,Z3260,Z473,Z473⟩,⟨(R u24 Z1111 24),Z3814,(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z1797,(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2745,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u109 Z648 109),Z3375,(R u109 Z648 109),(R u109 Z648 109)⟩,(R u25 Z1355 25),Z1993⟩,⟨⟨(R u65 Z232 65),Z2959,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z783,Z3545,Z783,Z783⟩,(R u89 Z1484 89),(R u41 Z2183 41)⟩,⟨⟨Z320,Z3120,Z320,Z320⟩,⟨Z954,Z3686,Z954,Z954⟩,(R u24 Z1611 24),Z2375⟩,⟨⟨(R (R Z510 u73 73) u106 106),Z3276,(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,⟨Z1187,Z3847,Z1187,Z1187⟩,(R Z1840 u40 40),Z2548⟩⟩,⟨⟨⟨Z150,Z2792,Z150,Z150⟩,⟨(R Z697 u30 30),Z3418,(R Z697 u30 30),(R Z697 u30 30)⟩,Z1400,Z2016⟩,⟨⟨Z261,Z2999,Z261,Z261⟩,⟨Z805,Z3575,Z805,Z805⟩,(R u94 Z1543 94),Z2238⟩,⟨⟨Z343,(R Z3181 u30 30),Z343,Z343⟩,⟨(R u24 Z1007 24),Z3722,(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z1712,Z2416⟩,⟨⟨Z544,Z3298,Z544,Z544⟩,⟨(R u24 Z1207 24),Z3865,(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R Z1869 u116 116),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2647,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z586,Z3319,Z586,Z586⟩,⟨(R u25 Z1261 25),Z3885,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1929⟩,⟨⟨Z178,Z2820,Z178,Z178⟩,⟨Z743,Z3452,Z743,Z743⟩,Z1427,Z2066⟩,⟨⟨Z286,Z3054,Z286,Z286⟩,⟨Z825,Z3632,Z825,Z825⟩,Z1568,(R u109 (R u105 Z2314 105) 109)⟩,⟨⟨Z394,Z3235,Z394,Z394⟩,⟨(R Z1068 u17 17),Z3778,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1770,Z2475⟩⟩,⟨⟨⟨Z87,(R u113 Z2718 113),Z87,Z87⟩,⟨Z616,Z3337,Z616,Z616⟩,⟨(R u94 (R u89 Z1320 89) 94),Z3915,(R u94 (R u89 Z1320 89) 94),(R u94 (R u89 Z1320 89) 94)⟩,(R Z1971 u118 118)⟩,⟨⟨(R u1 Z201 1),(R u24 Z2853 24),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z771,Z3503,Z771,Z771⟩,Z1444,(R u41 Z2119 41)⟩,⟨⟨Z304,Z3091,Z304,Z304⟩,⟨Z921,Z3666,Z921,Z921⟩,Z1593,Z2349⟩,⟨⟨Z477,Z3264,Z477,Z477⟩,⟨Z1127,Z3822,Z1127,Z1127⟩,(R (R Z1815 u97 97) u107 107),(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2749,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u109 Z664 109),Z3385,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u89 Z1369 89),Z1997⟩,⟨⟨(R u65 Z239 65),Z2963,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z787,Z3550,Z787,Z787⟩,(R u94 Z1528 94),Z2195⟩,⟨⟨Z328,(R u109 Z3134 109),Z328,Z328⟩,⟨(R Z960 u17 17),Z3701,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u24 Z1623 24),Z2388⟩,⟨⟨Z519,Z3280,Z519,Z519⟩,⟨Z1192,Z3853,Z1192,Z1192⟩,Z1845,(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨Z154,Z2796,Z154,Z154⟩,⟨(R u94 Z709 94),Z3425,(R u94 Z709 94),(R u94 Z709 94)⟩,Z1404,Z2022⟩,⟨⟨Z265,Z3007,Z265,Z265⟩,⟨Z809,Z3582,Z809,Z809⟩,(R u94 Z1548 94),Z2242⟩,⟨⟨Z347,(R u94 Z3188 94),Z347,Z347⟩,⟨Z1018,Z3745,Z1018,Z1018⟩,Z1726,(R u109 Z2423 109)⟩,⟨⟨(R (R Z561 u73 73) u107 107),Z3302,(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,⟨(R u24 Z1211 24),Z3869,(R u24 Z1211 24),(R u24 Z1211 24)⟩,Z1875,(R u113 Z2617 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2636,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z568,Z3307,Z568,Z568⟩,⟨(R u24 Z1216 24),Z3874,(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u109 Z1899 109)⟩,⟨⟨Z159,Z2804,Z159,Z159⟩,⟨Z719,Z3433,Z719,Z719⟩,Z1409,Z2028⟩,⟨⟨Z270,Z3018,Z270,Z270⟩,⟨Z814,Z3595,Z814,Z814⟩,Z1553,Z2268⟩,⟨⟨Z354,(R Z3205 u118 118),Z354,Z354⟩,⟨(R (R Z1038 u88 88) u116 116),Z3761,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R Z1735 u33 33),(R Z2456 u40 40)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2681,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z595,Z3324,Z595,Z595⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3898,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1934⟩,⟨⟨Z183,Z2828,Z183,Z183⟩,⟨Z748,Z3460,Z748,Z748⟩,Z1432,Z2071⟩,⟨⟨Z291,Z3067,Z291,Z291⟩,⟨Z883,Z3641,Z883,Z883⟩,Z1575,(R u109 Z2326 109)⟩,⟨⟨(R Z403 u88 88),Z3247,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1078,Z3792,Z1078,Z1078⟩,Z1775,Z2482⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2731 u118 118),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z626,Z3343,Z626,Z626⟩,Z1341,(R Z1976 u118 118)⟩,⟨⟨(R u1 Z213 1),(R (R (R Z2889 u88 88) u116 116) u118 118),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z776,Z3524,Z776,Z776⟩,(R u25 Z1465 25),(R u41 Z2125 41)⟩,⟨⟨Z309,(R Z3102 u116 116),Z309,Z309⟩,⟨Z928,Z3674,Z928,Z928⟩,Z1598,(R u109 Z2359 109)⟩,⟨⟨(R Z483 u9 9),Z3269,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u24 Z1156 24),Z3829,(R u24 Z1156 24),(R u24 Z1156 24)⟩,Z1826,(R u49 Z2524 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2754,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z682,Z3395,Z682,Z682⟩,(R u89 Z1380 89),(R Z2002 u40 40)⟩,⟨⟨Z251,(R Z2971 u57 57),Z251,Z251⟩,⟨Z792,Z3559,Z792,Z792⟩,(R u94 Z1536 94),Z2231⟩,⟨⟨Z333,Z3158,Z333,Z333⟩,⟨Z970,Z3710,Z970,Z970⟩,Z1638,Z2399⟩,⟨⟨Z530,Z3291,Z530,Z530⟩,⟨(R Z1198 u88 88),Z3858,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z1857,(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2640,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z575,Z3311,Z575,Z575⟩,⟨(R u24 Z1220 24),Z3878,(R u24 Z1220 24),(R u24 Z1220 24)⟩,(R u109 Z1906 109)⟩,⟨⟨Z165,Z2809,Z165,Z165⟩,⟨Z736,Z3439,Z736,Z736⟩,Z1413,Z2059⟩,⟨⟨Z276,Z3032,Z276,Z276⟩,⟨Z818,Z3614,Z818,Z818⟩,Z1558,(R (R Z2272 u106 106) u107 107)⟩,⟨⟨(R Z375 u40 40),Z3224,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1042,Z3765,Z1042,Z1042⟩,Z1751,(R Z2460 u40 40)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u49 Z2688 49),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z604,Z3328,Z604,Z604⟩,⟨(R u25 Z1296 25),Z3904,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1944⟩,⟨⟨Z187,Z2832,Z187,Z187⟩,⟨Z759,Z3465,Z759,Z759⟩,Z1436,Z2075⟩,⟨⟨Z295,Z3074,Z295,Z295⟩,⟨Z903,Z3651,Z903,Z903⟩,Z1583,Z2342⟩,⟨⟨Z470,Z3256,Z470,Z470⟩,⟨(R Z1093 u81 81),Z3803,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R Z1788 u33 33),Z2486⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2742,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z644 u9 9) u45 45),Z3370,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,(R u25 Z1345 25),Z1990⟩,⟨⟨(R u65 Z226 65),Z2946,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z780,Z3536,Z780,Z780⟩,(R u94 (R u89 Z1478 89) 94),(R u41 Z2171 41)⟩,⟨⟨Z317,Z3107,Z317,Z317⟩,⟨Z936,Z3682,Z936,Z936⟩,Z1602,Z2369⟩,⟨⟨Z499,Z3273,Z499,Z499⟩,⟨Z1174,Z3842,Z1174,Z1174⟩,Z1834,(R u49 Z2528 49)⟩⟩,⟨⟨⟨Z147,Z2789,Z147,Z147⟩,⟨(R Z694 u30 30),Z3413,(R Z694 u30 30),(R Z694 u30 30)⟩,Z1392,Z2009⟩,⟨⟨Z258,Z2990,Z258,Z258⟩,⟨Z796,Z3566,Z796,Z796⟩,(R u94 Z1540 94),Z2235⟩,⟨⟨Z340,Z3175,Z340,Z340⟩,⟨Z989,Z3716,Z989,Z989⟩,(R u94 Z1648 94),(R u109 Z2410 109)⟩,⟨⟨(R Z536 u9 9),Z3295,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u24 Z1204 24),Z3862,(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z1866,(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z580,Z3316,Z580,Z580⟩,⟨(R u24 Z1224 24),Z3882,(R u24 Z1224 24),(R u24 Z1224 24)⟩,(R u109 Z1917 109)⟩,⟨⟨Z175,Z2817,Z175,Z175⟩,⟨Z740,Z3447,Z740,Z740⟩,Z1418,Z2063⟩,⟨⟨Z283,(R (R Z3049 u107 107) u121 121),Z283,Z283⟩,⟨Z822,Z3618,Z822,Z822⟩,Z1562,(R u109 (R u105 Z2308 105) 109)⟩,⟨⟨Z386,Z3232,Z386,Z386⟩,⟨(R Z1064 u17 17),Z3773,(R Z1064 u17 17),(R Z1064 u17 17)⟩,(R (R Z1762 u97 97) u106 106),Z2469⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u49 Z2699 49),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z613,Z3333,Z613,Z613⟩,⟨(R u89 Z1316 89),Z3910,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R Z1948 u40 40)⟩,⟨⟨(R u1 Z195 1),Z2840,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z765,Z3495,Z765,Z765⟩,Z1440,Z2082⟩,⟨⟨Z300,Z3081,Z300,Z300⟩,⟨(R Z907 u17 17),Z3656,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1587,Z2346⟩,⟨⟨Z474,Z3261,Z474,Z474⟩,⟨Z1114,Z3818,Z1114,Z1114⟩,Z1798,(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2746,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z658,Z3376,Z658,Z658⟩,(R u25 Z1357 25),Z1994⟩,⟨⟨(R u65 Z233 65),Z2960,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z784,Z3546,Z784,Z784⟩,(R u89 Z1485 89),(R u41 Z2184 41)⟩,⟨⟨Z321,(R (R Z3130 u45 45) u57 57),Z321,Z321⟩,⟨Z956,Z3688,Z956,Z956⟩,Z1612,(R Z2381 u106 106)⟩,⟨⟨Z512,Z3277,Z512,Z512⟩,⟨Z1189,Z3848,Z1189,Z1189⟩,(R Z1841 u40 40),(R u113 Z2556 113)⟩⟩,⟨⟨⟨Z151,Z2793,Z151,Z151⟩,⟨(R u94 Z703 94),Z3420,(R u94 Z703 94),(R u94 Z703 94)⟩,Z1401,Z2019⟩,⟨⟨Z262,Z3004,Z262,Z262⟩,⟨Z806,Z3578,Z806,Z806⟩,(R u94 Z1544 94),Z2239⟩,⟨⟨Z344,(R Z3182 u30 30),Z344,Z344⟩,⟨(R u24 Z1008 24),Z3724,(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z1723,Z2417⟩,⟨⟨Z546,Z3299,Z546,Z546⟩,⟨(R u24 Z1208 24),Z3866,(R u24 Z1208 24),(R u24 Z1208 24)⟩,(R Z1870 u116 116),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2648,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z587,Z3320,Z587,Z587⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3886,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1930⟩,⟨⟨Z179,Z2821,Z179,Z179⟩,⟨Z744,Z3454,Z744,Z744⟩,Z1428,Z2067⟩,⟨⟨Z287,Z3056,Z287,Z287⟩,⟨Z826,Z3633,Z826,Z826⟩,Z1569,(R u109 (R u105 Z2315 105) 109)⟩,⟨⟨Z397,Z3236,Z397,Z397⟩,⟨Z1070,Z3782,Z1070,Z1070⟩,Z1771,Z2477⟩⟩,⟨⟨⟨Z88,(R u113 Z2719 113),Z88,Z88⟩,⟨Z617,Z3338,Z617,Z617⟩,⟨(R u94 (R u89 Z1321 89) 94),Z3916,(R u94 (R u89 Z1321 89) 94),(R u94 (R u89 Z1321 89) 94)⟩,Z1972⟩,⟨⟨(R u1 Z205 1),(R u24 Z2858 24),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z772,Z3506,Z772,Z772⟩,Z1447,(R u41 Z2121 41)⟩,⟨⟨Z305,Z3094,Z305,Z305⟩,⟨Z922,Z3668,Z922,Z922⟩,Z1594,(R Z2351 u45 45)⟩,⟨⟨Z478,Z3265,Z478,Z478⟩,⟨(R u94 Z1129 94),Z3823,(R u94 Z1129 94),(R u94 Z1129 94)⟩,(R (R Z1817 u97 97) u107 107),(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2750,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z671,Z3388,Z671,Z671⟩,(R u89 Z1370 89),(R Z1998 u40 40)⟩,⟨⟨Z244,Z2964,Z244,Z244⟩,⟨Z788,Z3551,Z788,Z788⟩,(R u94 Z1529 94),Z2223⟩,⟨⟨Z329,Z3135,Z329,Z329⟩,⟨(R Z962 u17 17),Z3703,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u24 Z1624 24),Z2389⟩,⟨⟨Z520,Z3281,Z520,Z520⟩,⟨Z1193,Z3854,Z1193,Z1193⟩,Z1846,Z2575⟩⟩,⟨⟨⟨Z155,Z2797,Z155,Z155⟩,⟨(R u94 Z711 94),Z3427,(R u94 Z711 94),(R u94 Z711 94)⟩,Z1405,Z2024⟩,⟨⟨Z266,Z3008,Z266,Z266⟩,⟨Z810,Z3585,Z810,Z810⟩,(R u94 Z1549 94),Z2243⟩,⟨⟨Z348,(R u94 Z3191 94),Z348,Z348⟩,⟨Z1023,Z3756,Z1023,Z1023⟩,Z1727,(R u109 Z2424 109)⟩,⟨⟨(R (R Z562 u73 73) u107 107),Z3303,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,⟨(R u24 Z1212 24),Z3870,(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z1881,(R Z2626 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2637,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z569,Z3308,Z569,Z569⟩,⟨(R u24 Z1217 24),Z3875,(R u24 Z1217 24),(R u24 Z1217 24)⟩,Z1900⟩,⟨⟨Z160,Z2805,Z160,Z160⟩,⟨Z724,Z3434,Z724,Z724⟩,Z1410,Z2029⟩,⟨⟨Z272,(R Z3023 u57 57),Z272,Z272⟩,⟨Z815,Z3608,Z815,Z815⟩,Z1555,Z2269⟩,⟨⟨(R u24 Z356 24),Z3211,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1039 u116 116),Z3762,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R Z1736 u33 33),(R Z2457 u40 40)⟩⟩,⟨⟨⟨Z61,(R u49 Z2682 49),Z61,Z61⟩,⟨Z598,Z3325,Z598,Z598⟩,⟨Z1288,Z3901,Z1288,Z1288⟩,Z1941⟩,⟨⟨Z184,Z2829,Z184,Z184⟩,⟨Z749,Z3462,Z749,Z749⟩,Z1433,Z2072⟩,⟨⟨Z292,Z3068,Z292,Z292⟩,⟨Z895,Z3644,Z895,Z895⟩,Z1579,Z2329⟩,⟨⟨(R Z404 u88 88),Z3248,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1082,Z3793,Z1082,Z1082⟩,Z1782,Z2483⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2736,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z639 u9 9),Z3349,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u25 Z1342 25),Z1977⟩,⟨⟨Z218,(R (R Z2890 u88 88) u118 118),Z218,Z218⟩,⟨Z777,Z3525,Z777,Z777⟩,(R u25 Z1466 25),(R u41 Z2126 41)⟩,⟨⟨Z310,(R Z3103 u116 116),Z310,Z310⟩,⟨(R Z930 u81 81),Z3675,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1599,(R u109 Z2363 109)⟩,⟨⟨(R Z484 u9 9),Z3270,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u24 Z1157 24),Z3830,(R u24 Z1157 24),(R u24 Z1157 24)⟩,Z1828,(R u49 Z2525 49)⟩⟩,⟨⟨⟨Z139,Z2756,Z139,Z139⟩,⟨Z689,Z3397,Z689,Z689⟩,(R u89 Z1381 89),Z2003⟩,⟨⟨Z255,Z2983,Z255,Z255⟩,⟨Z793,Z3560,Z793,Z793⟩,(R u94 Z1537 94),Z2232⟩,⟨⟨Z334,Z3163,Z334,Z334⟩,⟨Z971,Z3712,Z971,Z971⟩,Z1642,Z2400⟩,⟨⟨Z531,Z3292,Z531,Z531⟩,⟨(R Z1199 u88 88),Z3859,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z1859,(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z577,Z3312,Z577,Z577⟩,⟨(R u24 Z1221 24),Z3879,(R u24 Z1221 24),(R u24 Z1221 24)⟩,Z1907⟩,⟨⟨Z172,Z2813,Z172,Z172⟩,⟨Z737,Z3441,Z737,Z737⟩,Z1414,Z2060⟩,⟨⟨Z277,Z3034,Z277,Z277⟩,⟨Z819,Z3615,Z819,Z819⟩,Z1559,(R (R Z2273 u106 106) u107 107)⟩,⟨⟨Z381,Z3226,Z381,Z381⟩,⟨Z1044,Z3767,Z1044,Z1044⟩,Z1754,(R Z2461 u40 40)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u49 Z2692 49),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z609,Z3330,Z609,Z609⟩,⟨(R u25 Z1298 25),Z3907,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R Z1945 u40 40)⟩,⟨⟨Z189,Z2833,Z189,Z189⟩,⟨Z760,Z3467,Z760,Z760⟩,Z1437,Z2076⟩,⟨⟨Z297,Z3075,Z297,Z297⟩,⟨(R Z904 u17 17),Z3652,(R Z904 u17 17),(R Z904 u17 17)⟩,Z1584,Z2343⟩,⟨⟨Z471,Z3258,Z471,Z471⟩,⟨(R Z1094 u81 81),Z3806,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z1789 u33 33),Z2487⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2743,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z646,Z3372,Z646,Z646⟩,(R u25 Z1353 25),Z1991⟩,⟨⟨(R u65 Z227 65),Z2957,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z781,Z3542,Z781,Z781⟩,(R u94 (R u89 Z1479 89) 94),(R u41 Z2173 41)⟩,⟨⟨Z318,Z3109,Z318,Z318⟩,⟨Z942,Z3683,Z942,Z942⟩,Z1605,Z2370⟩,⟨⟨(R (R Z508 u73 73) u106 106),Z3274,(R (R Z508 u73 73) u106 106),(R (R Z508 u73 73) u106 106)⟩,⟨Z1185,Z3843,Z1185,Z1185⟩,Z1838,(R u49 Z2530 49)⟩⟩,⟨⟨⟨Z148,Z2790,Z148,Z148⟩,⟨(R Z695 u30 30),Z3415,(R Z695 u30 30),(R Z695 u30 30)⟩,Z1394,Z2011⟩,⟨⟨Z259,(R (R Z2995 u106 106) u121 121),Z259,Z259⟩,⟨Z797,Z3569,Z797,Z797⟩,(R u94 Z1541 94),Z2236⟩,⟨⟨Z341,Z3179,Z341,Z341⟩,⟨Z999,Z3718,Z999,Z999⟩,Z1651,(R u109 Z2411 109)⟩,⟨⟨(R Z538 u9 9),Z3296,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u24 Z1205 24),Z3863,(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R Z1867 u116 116),Z2600⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2645,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z581,Z3317,Z581,Z581⟩,⟨(R u25 Z1256 25),Z3883,(R u25 Z1256 25),(R u25 Z1256 25)⟩,(R Z1920 u97 97)⟩,⟨⟨Z176,Z2818,Z176,Z176⟩,⟨Z741,Z3449,Z741,Z741⟩,Z1425,Z2064⟩,⟨⟨Z284,(R (R Z3051 u107 107) u121 121),Z284,Z284⟩,⟨Z823,Z3619,Z823,Z823⟩,Z1563,(R u109 (R u105 Z2309 105) 109)⟩,⟨⟨Z388,Z3233,Z388,Z388⟩,⟨(R Z1065 u17 17),Z3774,(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R (R Z1763 u97 97) u106 106),Z2470⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u49 Z2700 49),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z614,Z3334,Z614,Z614⟩,⟨(R u89 Z1318 89),Z3911,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R Z1950 u40 40)⟩,⟨⟨(R u1 Z199 1),(R u24 Z2844 24),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z767,Z3496,Z767,Z767⟩,Z1441,(R u41 Z2085 41)⟩,⟨⟨Z302,Z3088,Z302,Z302⟩,⟨(R Z908 u17 17),Z3660,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1588,Z2347⟩,⟨⟨Z475,Z3262,Z475,Z475⟩,⟨(R Z1120 u30 30),Z3820,(R Z1120 u30 30),(R Z1120 u30 30)⟩,Z1801,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2747,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u109 Z659 109),Z3378,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1366,Z1995⟩,⟨⟨(R u65 Z237 65),Z2961,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z785,Z3547,Z785,Z785⟩,(R u89 Z1490 89),(R u41 Z2185 41)⟩,⟨⟨Z323,(R (R Z3131 u45 45) u57 57),Z323,Z323⟩,⟨(R Z957 u17 17),Z3697,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1613,Z2382⟩,⟨⟨Z517,Z3278,Z517,Z517⟩,⟨Z1190,Z3849,Z1190,Z1190⟩,(R Z1843 u40 40),(R u113 Z2557 113)⟩⟩,⟨⟨⟨Z152,Z2794,Z152,Z152⟩,⟨(R u94 Z705 94),Z3422,(R u94 Z705 94),(R u94 Z705 94)⟩,Z1402,Z2020⟩,⟨⟨Z263,Z3005,Z263,Z263⟩,⟨Z807,Z3579,Z807,Z807⟩,(R u94 Z1545 94),Z2240⟩,⟨⟨Z345,(R Z3183 u30 30),Z345,Z345⟩,⟨Z1013,Z3726,Z1013,Z1013⟩,Z1724,Z2418⟩,⟨⟨Z555,Z3300,Z555,Z555⟩,⟨(R u24 Z1209 24),Z3867,(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z1871,(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2650,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z588,Z3321,Z588,Z588⟩,⟨(R u89 Z1272 89),Z3893,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1931⟩,⟨⟨Z180,Z2822,Z180,Z180⟩,⟨Z745,Z3455,Z745,Z745⟩,Z1429,Z2068⟩,⟨⟨Z288,Z3061,Z288,Z288⟩,⟨Z827,Z3635,Z827,Z827⟩,Z1571,(R u109 (R u105 Z2319 105) 109)⟩,⟨⟨(R Z400 u88 88),Z3237,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1071,Z3784,Z1071,Z1071⟩,Z1772,Z2478⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u113 Z2720 113),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z618,Z3339,Z618,Z618⟩,(R u89 Z1322 89),(R Z1973 u118 118)⟩,⟨⟨(R u1 Z207 1),(R Z2861 u40 40),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z773,Z3515,Z773,Z773⟩,(R u25 Z1459 25),(R u41 Z2122 41)⟩,⟨⟨Z306,Z3097,Z306,Z306⟩,⟨Z923,Z3670,Z923,Z923⟩,Z1595,(R Z2354 u45 45)⟩,⟨⟨(R Z480 u9 9),Z3266,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u94 Z1138 94),Z3826,(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z1818,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2751,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z676,Z3392,Z676,Z676⟩,(R u89 Z1371 89),(R Z1999 u40 40)⟩,⟨⟨Z247,Z2965,Z247,Z247⟩,⟨Z789,Z3553,Z789,Z789⟩,(R u94 Z1530 94),Z2228⟩,⟨⟨Z330,(R u109 Z3145 109),Z330,Z330⟩,⟨Z967,Z3704,Z967,Z967⟩,(R Z1629 u30 30),Z2390⟩,⟨⟨Z521,Z3282,Z521,Z521⟩,⟨(R Z1195 u88 88),Z3855,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z1848,(R u49 Z2576 49)⟩⟩,⟨⟨⟨Z156,Z2801,Z156,Z156⟩,⟨(R u94 Z713 94),Z3428,(R u94 Z713 94),(R u94 Z713 94)⟩,Z1406,Z2025⟩,⟨⟨Z267,Z3009,Z267,Z267⟩,⟨Z811,Z3587,Z811,Z811⟩,(R u94 Z1550 94),Z2247⟩,⟨⟨Z349,(R u94 Z3194 94),Z349,Z349⟩,⟨Z1029,Z3758,Z1029,Z1029⟩,Z1730,Z2428⟩,⟨⟨(R (R Z564 u73 73) u107 107),Z3304,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,⟨(R u24 Z1213 24),Z3871,(R u24 Z1213 24),(R u24 Z1213 24)⟩,Z1887,Z2633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2638,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z573,Z3309,Z573,Z573⟩,⟨(R u24 Z1218 24),Z3876,(R u24 Z1218 24),(R u24 Z1218 24)⟩,Z1901⟩,⟨⟨Z161,Z2806,Z161,Z161⟩,⟨Z728,Z3436,Z728,Z728⟩,Z1411,Z2057⟩,⟨⟨Z273,(R Z3025 u57 57),Z273,Z273⟩,⟨Z816,Z3610,Z816,Z816⟩,Z1556,(R (R Z2270 u106 106) u107 107)⟩,⟨⟨(R u24 Z359 24),Z3222,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R Z1040 u88 88) u116 116),Z3763,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,(R Z1737 u33 33),Z2458⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u49 Z2686 49),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z600,Z3326,Z600,Z600⟩,⟨(R u25 Z1291 25),Z3902,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1942⟩,⟨⟨Z185,Z2830,Z185,Z185⟩,⟨Z750,Z3463,Z750,Z750⟩,Z1434,Z2073⟩,⟨⟨Z293,Z3072,Z293,Z293⟩,⟨Z898,Z3647,Z898,Z898⟩,Z1581,Z2340⟩,⟨⟨(R Z405 u88 88),Z3254,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1083,Z3794,Z1083,Z1083⟩,Z1783,Z2484⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2737,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z640 u9 9) u45 45),Z3351,(R (R Z640 u9 9) u45 45),(R (R Z640 u9 9) u45 45)⟩,(R u25 Z1343 25),Z1988⟩,⟨⟨(R u65 Z221 65),(R (R Z2891 u88 88) u116 116),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z778,Z3528,Z778,Z778⟩,(R Z1471 u30 30),(R u41 Z2127 41)⟩,⟨⟨Z315,(R Z3104 u116 116),Z315,Z315⟩,⟨(R Z933 u81 81),Z3679,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1600,(R u109 Z2364 109)⟩,⟨⟨Z496,Z3271,Z496,Z496⟩,⟨(R u24 Z1158 24),Z3831,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z1832,(R u49 Z2526 49)⟩⟩,⟨⟨⟨Z141,Z2757,Z141,Z141⟩,⟨(R Z692 u30 30),Z3399,(R Z692 u30 30),(R Z692 u30 30)⟩,(R u89 Z1382 89),Z2005⟩,⟨⟨Z256,Z2985,Z256,Z256⟩,⟨Z794,Z3561,Z794,Z794⟩,(R u94 Z1538 94),Z2233⟩,⟨⟨Z335,Z3164,Z335,Z335⟩,⟨(R Z986 u81 81),Z3713,(R Z986 u81 81),(R Z986 u81 81)⟩,(R u94 Z1644 94),Z2401⟩,⟨⟨Z532,Z3293,Z532,Z532⟩,⟨(R u24 Z1202 24),Z3860,(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z1862,(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2642,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z578,Z3313,Z578,Z578⟩,⟨(R u24 Z1222 24),Z3880,(R u24 Z1222 24),(R u24 Z1222 24)⟩,(R u109 Z1911 109)⟩,⟨⟨Z173,Z2815,Z173,Z173⟩,⟨Z738,Z3445,Z738,Z738⟩,Z1415,Z2061⟩,⟨⟨Z281,Z3043,Z281,Z281⟩,⟨Z820,Z3616,Z820,Z820⟩,Z1560,(R u109 (R u105 Z2303 105) 109)⟩,⟨⟨Z383,Z3227,Z383,Z383⟩,⟨Z1050,Z3769,Z1050,Z1050⟩,Z1757,Z2462⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u49 Z2693 49),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z610,Z3331,Z610,Z610⟩,⟨(R Z1314 u30 30),Z3908,(R Z1314 u30 30),(R Z1314 u30 30)⟩,(R Z1946 u40 40)⟩,⟨⟨Z191,Z2834,Z191,Z191⟩,⟨Z761,Z3488,Z761,Z761⟩,Z1438,Z2077⟩,⟨⟨Z298,Z3077,Z298,Z298⟩,⟨(R Z905 u17 17),Z3653,(R Z905 u17 17),(R Z905 u17 17)⟩,Z1585,Z2344⟩,⟨⟨Z472,Z3259,Z472,Z472⟩,⟨Z1095,Z3813,Z1095,Z1095⟩,(R Z1791 u33 33),(R u49 Z2490 49)⟩⟩,⟨⟨⟨Z113,Z2744,Z113,Z113⟩,⟨Z647,Z3373,Z647,Z647⟩,(R u25 Z1354 25),Z1992⟩,⟨⟨(R u65 Z231 65),Z2958,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z782,Z3543,Z782,Z782⟩,(R u94 (R u89 Z1480 89) 94),(R u41 Z2174 41)⟩,⟨⟨Z319,Z3114,Z319,Z319⟩,⟨Z945,Z3684,Z945,Z945⟩,Z1606,Z2371⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3275,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,⟨Z1186,Z3845,Z1186,Z1186⟩,(R Z1839 u40 40),(R u49 Z2532 49)⟩⟩,⟨⟨⟨Z149,Z2791,Z149,Z149⟩,⟨(R Z696 u30 30),Z3417,(R Z696 u30 30),(R Z696 u30 30)⟩,Z1399,Z2015⟩,⟨⟨Z260,(R (R Z2997 u106 106) u121 121),Z260,Z260⟩,⟨Z804,Z3570,Z804,Z804⟩,(R u94 Z1542 94),Z2237⟩,⟨⟨Z342,(R Z3180 u30 30),Z342,Z342⟩,⟨(R u24 Z1006 24),Z3719,(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R Z1657 u88 88),(R u109 Z2412 109)⟩,⟨⟨Z543,Z3297,Z543,Z543⟩,⟨(R u24 Z1206 24),Z3864,(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R Z1868 u116 116),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2646,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z585,Z3318,Z585,Z585⟩,⟨(R u25 Z1257 25),Z3884,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1924⟩,⟨⟨Z177,Z2819,Z177,Z177⟩,⟨Z742,Z3451,Z742,Z742⟩,Z1426,Z2065⟩,⟨⟨Z285,Z3052,Z285,Z285⟩,⟨Z824,Z3620,Z824,Z824⟩,Z1567,(R u109 (R u105 Z2313 105) 109)⟩,⟨⟨Z390,Z3234,Z390,Z390⟩,⟨(R Z1067 u17 17),Z3776,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1765,Z2472⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2705,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z615,Z3335,Z615,Z615⟩,⟨(R u94 (R u89 Z1319 89) 94),Z3914,(R u94 (R u89 Z1319 89) 94),(R u94 (R u89 Z1319 89) 94)⟩,Z1965⟩,⟨⟨(R u1 Z200 1),(R u24 Z2847 24),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z769,Z3500,Z769,Z769⟩,Z1443,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57)⟩,⟨⟨Z303,Z3090,Z303,Z303⟩,⟨Z920,Z3665,Z920,Z920⟩,Z1589,Z2348⟩,⟨⟨Z476,Z3263,Z476,Z476⟩,⟨(R u94 Z1126 94),Z3821,(R u94 Z1126 94),(R u94 Z1126 94)⟩,(R (R Z1813 u97 97) u107 107),(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2748,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u109 Z660 109),Z3384,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u89 Z1368 89),Z1996⟩,⟨⟨(R u65 Z238 65),Z2962,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z786,Z3548,Z786,Z786⟩,(R u89 Z1491 89),(R u41 Z2186 41)⟩,⟨⟨Z326,Z3133,Z326,Z326⟩,⟨(R Z958 u17 17),Z3699,(R Z958 u17 17),(R Z958 u17 17)⟩,(R u24 Z1614 24),Z2387⟩,⟨⟨Z518,Z3279,Z518,Z518⟩,⟨Z1191,Z3852,Z1191,Z1191⟩,(R Z1844 u40 40),(R u113 Z2558 113)⟩⟩,⟨⟨⟨Z153,Z2795,Z153,Z153⟩,⟨(R u94 Z707 94),Z3424,(R u94 Z707 94),(R u94 Z707 94)⟩,Z1403,Z2021⟩,⟨⟨Z264,Z3006,Z264,Z264⟩,⟨Z808,Z3581,Z808,Z808⟩,(R u94 Z1546 94),Z2241⟩,⟨⟨Z346,(R Z3184 u30 30),Z346,Z346⟩,⟨Z1017,Z3742,Z1017,Z1017⟩,Z1725,(R u109 Z2422 109)⟩,⟨⟨(R (R Z560 u73 73) u107 107),Z3301,(R (R Z560 u73 73) u107 107),(R (R Z560 u73 73) u107 107)⟩,⟨(R u24 Z1210 24),Z3868,(R u24 Z1210 24),(R u24 Z1210 24)⟩,Z1874,(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z590,Z3322,Z590,Z590⟩,⟨(R u89 Z1273 89),Z3896,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1932⟩,⟨⟨Z181,Z2823,Z181,Z181⟩,⟨Z746,Z3456,Z746,Z746⟩,Z1430,Z2069⟩,⟨⟨Z289,Z3062,Z289,Z289⟩,⟨Z828,Z3637,Z828,Z828⟩,Z1572,(R u109 (R u105 Z2320 105) 109)⟩,⟨⟨Z401,Z3244,Z401,Z401⟩,⟨Z1072,Z3787,Z1072,Z1072⟩,Z1773,Z2479⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u113 Z2725 113),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z620,Z3340,Z620,Z620⟩,(R u89 Z1323 89),(R Z1974 u118 118)⟩,⟨⟨(R u1 Z211 1),Z2874,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z774,Z3521,Z774,Z774⟩,(R u25 Z1460 25),(R u41 Z2123 41)⟩,⟨⟨Z307,(R Z3099 u116 116),Z307,Z307⟩,⟨Z924,Z3671,Z924,Z924⟩,Z1596,(R u109 Z2357 109)⟩,⟨⟨(R Z481 u9 9),Z3267,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R (R Z1144 u88 88) u118 118),Z3827,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,Z1821,Z2522⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2752,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z678,Z3393,Z678,Z678⟩,(R u89 Z1378 89),(R Z2000 u40 40)⟩,⟨⟨Z249,Z2966,Z249,Z249⟩,⟨Z790,Z3555,Z790,Z790⟩,(R u94 Z1534 94),Z2229⟩,⟨⟨Z331,Z3146,Z331,Z331⟩,⟨Z968,Z3706,Z968,Z968⟩,(R u94 Z1635 94),Z2391⟩,⟨⟨Z522,Z3283,Z522,Z522⟩,⟨(R Z1196 u88 88),Z3856,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z1851,(R u49 Z2577 49)⟩⟩,⟨⟨⟨Z157,Z2802,Z157,Z157⟩,⟨(R u94 Z714 94),Z3430,(R u94 Z714 94),(R u94 Z714 94)⟩,Z1407,Z2026⟩,⟨⟨Z268,Z3016,Z268,Z268⟩,⟨Z812,Z3589,Z812,Z812⟩,(R u94 Z1551 94),Z2266⟩,⟨⟨Z352,(R u94 Z3200 94),Z352,Z352⟩,⟨(R Z1036 u88 88),Z3759,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z1731,(R Z2433 u107 107)⟩,⟨⟨Z565,Z3305,Z565,Z565⟩,⟨(R u24 Z1214 24),Z3872,(R u24 Z1214 24),(R u24 Z1214 24)⟩,(R (R Z1896 u33 33) u45 45),Z2634⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700452 ok700452)
