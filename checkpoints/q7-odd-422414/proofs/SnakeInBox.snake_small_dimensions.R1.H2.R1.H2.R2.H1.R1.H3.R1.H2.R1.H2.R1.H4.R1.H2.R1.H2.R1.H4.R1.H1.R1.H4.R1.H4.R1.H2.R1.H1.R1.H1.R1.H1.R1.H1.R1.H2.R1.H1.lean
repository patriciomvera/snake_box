import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit344456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2398169 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10201374744) (lf 155655) (lf 155655)) (lf 12416524425) (lf 62127843418129) (lf 66528306159701)) (node (node (lf 25839664226315) (lf 1015854) (lf 25839664226315) (lf 25839664226315)) (lf 133602810945683) (lf 66526426882133) (lf 3211535)) (node (node (lf 10268893319) (lf 126458870415456) (lf 10268893319) (lf 10268893319)) (lf 4094074909) (lf 1843297) (lf 3178821)) (node (lf 2214797329) (lf 50033081294923) (lf 1925227) (lf 3285391))) (node (node (node (lf 4764917767) (lf 123155772080156) (lf 4764917767) (lf 4764917767)) (lf 3288703019) (lf 133605092925651) (lf 66528306077753)) (node (node (lf 82209907429036952849072140) (lf 14362001466) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12416622741) (lf 1794139) (lf 3178789)) (node (node (lf 101715631349897) (lf 131957099724906) (lf 101715631349897) (lf 101715631349897)) (lf 581699) (lf 106993846205060452603936802) (lf 3490127)) (node (lf 319523) (lf 120410416439435) (lf 1941613) (lf 3375481))) (node (node (node (lf 110511187370119) (lf 14362001443) (lf 110511187370119) (lf 110511187370119)) (lf 15906218125) (lf 7852433491) (lf 14020102025498824900700)) (node (node (lf 3422773267) (lf 16107044931) (lf 3422773267) (lf 3422773267)) (lf 3825655849) (lf 53332555817037) (lf 3391789)) (node (lf 14698127515) (lf 56630151012359) (lf 1612345848116068390) (lf 3473755)) (node (lf 1482925) (lf 14832738507) (lf 130307833036972) (lf 3441023))) (node (node (node (lf 10403045515) (lf 16644333688) (lf 10403045515) (lf 10403045515)) (lf 7583703085) (lf 48934106488855) (lf 3162371)) (node (node (lf 99516071190675) (lf 14362124374) (lf 99516071190675) (lf 99516071190675)) (lf 136351858360472) (lf 121510733455517) (lf 3522871)) (node (lf 8117414155484147122316) (lf 1035945575462789254) (lf 66528037642281) (lf 3424615)) (node (lf 3288670247) (lf 12322848423038629232654) (lf 64329148555315) (lf 128652524994576)))) (node (node (node (node (lf 1335431) (lf 133051108442136) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 1728595) (lf 68727597867093)) (node (node (lf 43433863536647) (lf 14362001462) (lf 43433863536647) (lf 43433863536647)) (lf 4094074931) (lf 53332287348761) (lf 3162391)) (node (node (lf 14429642887) (lf 136354475212896) (lf 14429642887) (lf 14429642887)) (lf 8389107741) (lf 53332287299617) (lf 3293509)) (node (lf 10625756950164750401552) (lf 50033081278475) (lf 1630362445917470794) (lf 3457393))) (node (node (node (lf 10134610055) (lf 131951865233436) (lf 10134610055) (lf 10134610055)) (lf 3288702989) (lf 133604958691475) (lf 13872528070710125199416)) (node (node (lf 97316511015053) (lf 15435874362) (lf 97316511015053) (lf 97316511015053)) (lf 16443154581) (lf 12765570287955625001034) (lf 3309861)) (node (node (lf 828746454143238280) (lf 133057014022256) (lf 828746454143238280) (lf 828746454143238280)) (lf 630857) (lf 128658297348258) (lf 3342675)) (node (lf 1368227) (lf 981897982156300426) (lf 68726792478797) (lf 3187075))) (node (node (node (lf 900812294115631238) (lf 15033172003) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360113478899417126) (lf 7852499029) (lf 1056863)) (node (node (lf 14161191059) (lf 117661569302606) (lf 14161191059) (lf 14161191059)) (lf 66524279136281) (lf 68725718605901) (lf 3457327)) (node (lf 14698111115) (lf 98531217821732469624815622) (lf 127558852821158) (lf 3342685)) (node (lf 56628003282983) (lf 14832738445) (lf 62129722695729) (lf 83572547584016))) (node (node (node (lf 13624369291) (lf 475182) (lf 13624369291) (lf 13624369291)) (lf 132503030833297) (lf 12617996333166656897046) (lf 3260675)) (node (node (lf 954862087250813074) (lf 133055269191766) (lf 954862087250813074) (lf 954862087250813074)) (lf 32439015923739) (lf 1008927827197329612) (lf 3473723)) (node (lf 1319063) (lf 5973286983) (lf 108807751488355205353373736) (lf 3211625)) (node (lf 3825606697) (lf 13893189774) (lf 1666395641519816754) (lf 9664692240)))) (node (node (node (node (lf 89070240874630) (lf 10940022812) (lf 89070240874630) (lf 89070240874630)) (lf 58827831894059) (lf 63228026216531) (lf 112434676557187076642734132)) (node (node (lf 9731956871) (lf 15435874358) (lf 9731956871) (lf 9731956871)) (lf 7852204085) (lf 66526963769429) (lf 3244315)) (node (node (lf 48929945329673) (lf 16241279077) (lf 48929945329673) (lf 48929945329673)) (lf 4094107681) (lf 106390194929471083827036192) (lf 3424585)) (node (lf 10805780625) (lf 99740291233316286277107722) (lf 130307900334283) (lf 3391859))) (node (node (node (lf 13355901063) (lf 376867) (lf 13355901063) (lf 13355901063)) (lf 11879686315) (lf 133605361344659) (lf 16712106216)) (node (node (lf 6493974569610265067656) (lf 16643981370) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 30239992635415) (lf 121510733439179) (lf 3260711)) (node (node (lf 50029725442067) (lf 16241361010) (lf 50029725442067) (lf 50029725442067)) (lf 1745097) (lf 860261) (lf 3424599)) (node (lf 434217) (lf 1679437) (lf 62129722466349) (lf 3416479))) (node (node (node (lf 2885804043) (lf 15436374118) (lf 2885804043) (lf 2885804043)) (lf 1450033) (lf 14295916693) (lf 8658067553)) (node (node (lf 12013756563) (lf 126457662455886) (lf 12013756563) (lf 12013756563)) (lf 8120639529) (lf 68725987057741) (lf 3277107)) (node (lf 85837127663781805736280084) (lf 127008023060679) (lf 1908841) (lf 3440993)) (node (lf 56628003266567) (lf 44535523139655) (lf 13577380161132188794928) (lf 9664118800))) (node (node (node (lf 42333143965709) (lf 14630469678) (lf 42333143965709) (lf 42333143965709)) (lf 1466419) (lf 118211661586583) (lf 3350935)) (node (node (lf 30238247673863) (lf 14630559834) (lf 30238247673863) (lf 30238247673863)) (lf 1414162721943142426) (lf 995415378645057692) (lf 3350935)) (node (lf 1237135) (lf 7047159881) (lf 136904835915977) (lf 3359083)) (node (lf 89464347826477860678582280) (lf 62127843434573) (lf 134706483716275) (lf 10200924184)))) (node (node (node (node (lf 1543626759) (lf 10469531676) (lf 1543626759) (lf 1543626759)) (lf 90068884532266470469812234) (lf 102157552558725185994768402) (lf 134706416484532)) (node (node (lf 13892706439) (lf 16643981366) (lf 13892706439) (lf 13892706439)) (lf 12685058227) (lf 53332287234073) (lf 3375389)) (node (node (lf 84628054252200188107194376) (lf 131956831289446) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1441222253529727008) (lf 1843360) (lf 3293515)) (node (lf 123705863938201) (lf 129207314784459) (lf 129758144512170) (lf 3277173))) (node (node (node (lf 22541666230281) (lf 475171) (lf 22541666230281) (lf 22541666230281)) (lf 12685025453) (lf 1089990970819895442) (lf 16712007864)) (node (node (lf 1204243) (lf 14630469699) (lf 1204243) (lf 1204243)) (lf 1396146124410372118) (lf 120960977551514) (lf 3162411)) (node (lf 10404224881745549475850) (lf 47834058006599) (lf 57731273482311) (lf 3211609)) (node (lf 1417379) (lf 6241787981) (lf 132507057873101) (lf 3539325))) (node (node (node (lf 5033517067) (lf 16107462768) (lf 5033517067) (lf 5033517067)) (lf 3288719377) (lf 1761367) (lf 1056889)) (node (node (lf 15944596496403) (lf 136353267253326) (lf 15944596496403) (lf 15944596496403)) (lf 136901614182553) (lf 105181121517887267174711324) (lf 3408183)) (node (lf 6936696433977169445004) (lf 127007486173319) (lf 66527500755017) (lf 3162467)) (node (lf 88859811120682653817520134) (lf 52232104501263) (lf 16175169712) (lf 117657408552976))) (node (node (node (lf 95118293082253) (lf 15704342574) (lf 95118293082253) (lf 95118293082253)) (lf 63225878470707) (lf 118211594469526) (lf 3514795)) (node (node (lf 47832446984199) (lf 133055537627226) (lf 47832446984199) (lf 47832446984199)) (lf 4094124061) (lf 6510338127) (lf 3473729)) (node (lf 2214830105) (lf 13490512009) (lf 132506789159081) (lf 3539307)) (node (lf 15637749927) (lf 53331750412305) (lf 1099011914909499570) (lf 113259898847256))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126454038577176) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637881001) (lf 62128917192777) (lf 66528306159669)) (node (node (lf 25839664226311) (lf 475190) (lf 25839664226311) (lf 25839664226311)) (lf 98968060313746) (lf 48934106603545) (lf 3293455)) (node (node (lf 14429659287) (lf 128657893703776) (lf 14429659287) (lf 14429659287)) (lf 8389107765) (lf 53332555800657) (lf 3195205)) (node (lf 53328528744465) (lf 58829174317131) (lf 59930565173323) (lf 3375473))) (node (node (node (lf 4765048839) (lf 10469810204) (lf 4765048839) (lf 4765048839)) (lf 4094009387) (lf 118211795902611) (lf 66528305946681)) (node (node (lf 82209907429036952849072136) (lf 14630469690) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16443187381) (lf 51133398278219) (lf 3195173)) (node (node (lf 6789122479188201341064) (lf 133056611369066) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 614467) (lf 106994141352965631956762658) (lf 3162451)) (node (lf 352291) (lf 129206509461643) (lf 68727060930667) (lf 3408249))) (node (node (node (lf 92919001391241) (lf 14362632278) (lf 92919001391241) (lf 92919001391241)) (lf 26941189349415) (lf 6241853525) (lf 14020102025498824900668)) (node (node (lf 5570256915) (lf 16241279043) (lf 5570256915) (lf 5570256915)) (lf 3825655833) (lf 68725987057755) (lf 3359023)) (node (lf 120407060603027) (lf 56630687883271) (lf 1612345298024710182) (lf 3490139)) (node (lf 98967590600866) (lf 15906480331) (lf 131957301805228) (lf 3473791))) (node (node (node (lf 11476787339) (lf 1015843) (lf 11476787339) (lf 11476787339)) (lf 3288670225) (lf 52232641470487) (lf 3187075)) (node (node (lf 99516339658901) (lf 126458199326806) (lf 99516339658901) (lf 99516339658901)) (lf 33539064487979) (lf 121510733389981) (lf 3359035)) (node (lf 10805797007) (lf 1035945575865442438) (lf 62129453998121) (lf 3457383)) (node (lf 3825541159) (lf 113813078204559) (lf 64329148424243) (lf 131951059927056)))) (node (node (node (node (lf 1204363) (lf 136349643374616) (lf 1204363) (lf 1204363)) (lf 58827026571307) (lf 50033618231379) (lf 68727597867061)) (node (node (lf 9961593089371192508422) (lf 14630469686) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 7852171315) (lf 66526426882121) (lf 3211543)) (node (node (lf 963853893275631750) (lf 15033401440) (lf 963853893275631750) (lf 963853893275631750)) (lf 95509714816837451367415836) (lf 106390194929471084095537232) (lf 3342661)) (node (lf 10805813401) (lf 58829174300683) (lf 1630362445917470762) (lf 3482023))) (node (node (node (lf 11208351879) (lf 133051376877596) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 133605361377491) (lf 13872528070710125068344)) (node (node (lf 88520417992841) (lf 15704342586) (lf 88520417992841) (lf 88520417992841)) (lf 31339772796967) (lf 12765570287955625000986) (lf 3326245)) (node (node (lf 828750302635278472) (lf 136355548954736) (lf 828750302635278472) (lf 828750302635278472)) (lf 696393) (lf 133056343859362) (lf 3391829)) (node (lf 1400995) (lf 1053955576194228362) (lf 68726792478765) (lf 3219847))) (node (node (node (lf 900812294652502150) (lf 15033720928) (lf 900812294652502150) (lf 900812294652502150)) (lf 1360113478899417102) (lf 102762974726248130400632852) (lf 25636634718)) (node (node (lf 10403111059) (lf 119860592590926) (lf 10403111059) (lf 10403111059)) (lf 3825639449) (lf 68725718605853) (lf 3506479)) (node (lf 981870491076804746) (lf 118211393167559) (lf 1044962122311188646) (lf 3318163)) (node (lf 56628540153895) (lf 15906480269) (lf 62129722499121) (lf 85771570872336))) (node (node (node (lf 13624500363) (lf 548910) (lf 13624500363) (lf 13624500363)) (lf 132503030800529) (lf 12617969311018801217558) (lf 3285391)) (node (node (lf 954862087519248530) (lf 136353804124246) (lf 954862087519248530) (lf 954862087519248530)) (lf 1414163272303001642) (lf 8265136760400524181660) (lf 3506491)) (node (lf 1319055) (lf 7047028807) (lf 136905372803303) (lf 3228009)) (node (lf 7046832169) (lf 13893157006) (lf 1666395641519685682) (lf 85772107743256)))) (node (node (node (node (lf 1105927) (lf 10469359644) (lf 1105927) (lf 1105927)) (lf 58827026554891) (lf 50033618214931) (lf 136905641320661)) (node (node (lf 113809185431687) (lf 15704342582) (lf 113809185431687) (lf 113809185431687)) (lf 7852236853) (lf 53332287332377) (lf 3277083)) (node (node (lf 84626873552489231146975240) (lf 16643981413) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 4094042145) (lf 1843420) (lf 3162443)) (node (lf 15100813465) (lf 120410416455883) (lf 130307900137643) (lf 3424627))) (node (node (node (lf 13356032135) (lf 1335342) (lf 13356032135) (lf 13356032135)) (lf 12684992683) (lf 1089990970954121427) (lf 136905574121656)) (node (node (lf 720655664502898824) (lf 1015866) (lf 720655664502898824) (lf 720655664502898824)) (lf 1396146674501828646) (lf 120410684874907) (lf 3309863)) (node (node (lf 50031738724379) (lf 16644014200) (lf 50031738724379) (lf 50031738724379)) (lf 1745101) (lf 893029) (lf 3473751)) (node (lf 434221) (lf 5436448843) (lf 110016382146554406048989228) (lf 3441021))) (node (node (node (lf 5033287691) (lf 15704342563) (lf 5033287691) (lf 5033287691)) (lf 3288719405) (lf 16443482325) (lf 1056893)) (node (node (lf 14161240211) (lf 128656685744206) (lf 14161240211) (lf 14161240211)) (lf 8120639513) (lf 53332555702301) (lf 3326259)) (node (lf 85837127663781805736280076) (lf 118210990497927) (lf 66528037642343) (lf 3490145)) (node (lf 56628540137479) (lf 44535523139599) (lf 13577380161131920359472) (lf 9664151568))) (node (node (node (lf 86321394720907) (lf 15033172014) (lf 86321394720907) (lf 86321394720907)) (lf 32439284441139) (lf 14430126278) (lf 3416479)) (node (node (lf 47830433718279) (lf 126458467762266) (lf 47830433718279) (lf 47830433718279)) (lf 1548349) (lf 1008927826794610844) (lf 3375425)) (node (lf 87971266216078) (lf 5973286921) (lf 136904835915945) (lf 3391851)) (node (lf 11879653543) (lf 53331750412361) (lf 134156727894226) (lf 10200989720)))) (node (node (node (node (lf 2617368583) (lf 113260167282716) (lf 2617368583) (lf 2617368583)) (lf 94569476931722) (lf 102158438002440724053245970) (lf 136355885252788)) (node (node (lf 927820697673220230) (lf 1015862) (lf 927820697673220230) (lf 927820697673220230)) (lf 12148170901) (lf 66526963769369) (lf 3391773)) (node (node (lf 84122774184073) (lf 133056342933606) (lf 84122774184073) (lf 84122774184073)) (lf 1441222253529661472) (lf 15101296800) (lf 3342667)) (node (lf 123705863938193) (lf 120410282221707) (lf 1062978719843958954) (lf 3309941))) (node (node (node (lf 40133852274697) (lf 1335354) (lf 40133852274697) (lf 40133852274697)) (lf 15906250925) (lf 1744981) (lf 68727329366109)) (node (node (lf 1812127763) (lf 15033172035) (lf 1812127763) (lf 1812127763)) (lf 1515577) (lf 120410617757850) (lf 3244331)) (node (lf 10404368996933625331722) (lf 56630151028807) (lf 57731273252903) (lf 3359067)) (node (lf 1482915) (lf 7315529805) (lf 132507057873069) (lf 3359103))) (node (node (node (lf 9597722763) (lf 16241279011) (lf 9597722763) (lf 9597722763)) (lf 7583703087) (lf 48934106587207) (lf 8657969249)) (node (node (lf 29139004497941) (lf 13825441870) (lf 29139004497941) (lf 29139004497941)) (lf 101716906541208) (lf 123709890978005) (lf 3424567)) (node (lf 8117288054694580748428) (lf 127008023044231) (lf 66527500754985) (lf 3309923)) (node (lf 127004935774343) (lf 12322848423588720623686) (lf 16175136944) (lf 119856431841296))) (node (node (node (lf 112710479126669) (lf 16107044910) (lf 112710479126669) (lf 112710479126669)) (lf 63225610002451) (lf 14430027926) (lf 3547567)) (node (node (lf 10256777027746147745798) (lf 136354072559706) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 8389107771) (lf 6376087639) (lf 3506497)) (node (lf 2214830097) (lf 15638012041) (lf 1080992019110232232) (lf 3178861)) (node (lf 12416589993) (lf 62127843434513) (lf 133605831098546) (lf 117657945423896))))) (node (node (node (node (node (lf 1138823) (lf 128653061865496) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 62127843385361) (lf 68727329415253)) (node (node (lf 43433863553039) (lf 548918) (lf 43433863553039) (lf 43433863553039)) (lf 133052988022946) (lf 53332287348809) (lf 3375377)) (node (node (lf 118207768879239) (lf 131956428636256) (lf 118207768879239) (lf 118207768879239)) (lf 4094009373) (lf 53332555800609) (lf 3227973)) (node (lf 6509830169) (lf 58829979623499) (lf 59930564976683) (lf 3408241))) (node (node (node (lf 11208302727) (lf 126454307012636) (lf 11208302727) (lf 11208302727)) (lf 3020251149) (lf 133605361361107) (lf 66527500640313)) (node (node (lf 82209907429036952849055752) (lf 15033172026) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12685058197) (lf 51133398278171) (lf 3227941)) (node (node (lf 720660063086346376) (lf 136355146301546) (lf 720660063086346376) (lf 720660063086346376)) (lf 680003) (lf 106994141370980030466244642) (lf 3277139)) (node (lf 417827) (lf 129207314768011) (lf 62129722712141) (lf 3424633))) (node (node (node (lf 110511187435657) (lf 14630469667) (lf 110511187435657) (lf 110511187435657)) (lf 26941189349391) (lf 7852466261) (lf 14020102025498824769596)) (node (node (lf 5570453523) (lf 16643981379) (lf 5570453523) (lf 5570453523)) (lf 8120639543) (lf 53332555816989) (lf 3408175)) (node (lf 120407060603019) (lf 98530627489893313900199942) (lf 128108608643271) (lf 3539291)) (node (lf 1368103) (lf 13758980237) (lf 1974385) (lf 3506559))) (node (node (node (lf 13624270987) (lf 1335420) (lf 13624270987) (lf 13624270987)) (lf 7583703081) (lf 47834326425623) (lf 3195139)) (node (node (lf 117108525703317) (lf 128657222615126) (lf 117108525703317) (lf 117108525703317)) (lf 33539064487963) (lf 123709890928797) (lf 3391803)) (node (lf 1319067) (lf 1646665) (lf 108807456308923179341512744) (lf 3506535)) (node (lf 2751782921) (lf 13893189830) (lf 63228563054643) (lf 133050571571216)))) (node (node (node (node (lf 1335435) (lf 10201563160) (lf 1335435) (lf 1335435)) (lf 58827831877675) (lf 63227757764691) (lf 112434528969722038816768052)) (node (node (lf 9731956875) (lf 15033172022) (lf 9731956875) (lf 9731956875)) (lf 4094107701) (lf 48934106505241) (lf 3424537)) (node (node (lf 1253401) (lf 15704342629) (lf 1253401) (lf 1253401)) (lf 12685050028) (lf 106390194929471084095537184) (lf 3211591)) (node (lf 10805813393) (lf 99739700883462732043010058) (lf 1630362445917274154) (lf 3506545))) (node (node (node (lf 13355835527) (lf 136349911810076) (lf 13355835527) (lf 13355835527)) (lf 7315365933) (lf 120410953375891) (lf 13872528070709319761976)) (node (node (lf 97316511015049) (lf 16107044922) (lf 97316511015049) (lf 97316511015049)) (lf 31339772796951) (lf 12765570287955624935450) (lf 3162407)) (node (node (lf 828750302635262088) (lf 16107143280) (lf 828750302635262088) (lf 828750302635262088)) (lf 11953940565911115726914) (lf 133056612294818) (lf 3359063)) (node (lf 1466531) (lf 1053962173263995018) (lf 68727060930637) (lf 3375485))) (node (node (node (lf 1138699) (lf 1335397) (lf 1138699) (lf 1138699)) (lf 1360113478899384334) (lf 14832804051) (lf 8658067577)) (node (node (lf 12013723795) (lf 123159127523406) (lf 12013723795) (lf 12013723795)) (lf 8120639541) (lf 68725987057749) (lf 3522863)) (node (lf 1286173) (lf 127007486189767) (lf 127558852591782) (lf 3375457)) (node (lf 30239724199943) (lf 1062970472097464460) (lf 13577380161132188991568) (lf 10939924496))) (node (node (node (lf 7453250302387237781643) (lf 13825065006) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318323159184) (lf 12617996333166656798742) (lf 3293443)) (node (node (lf 1237015) (lf 14362312790) (lf 1237015) (lf 1237015)) (lf 1414163272303001626) (lf 1008927827197329564) (lf 3522875)) (node (lf 1269911) (lf 5973352521) (lf 132506789404873) (lf 3309929)) (node (lf 7046897705) (lf 113813011087502) (lf 1666395090623021106) (lf 10200834072)))) (node (node (node (node (lf 1006706695) (lf 10469425180) (lf 1006706695) (lf 1006706695)) (lf 90067113590792198824411146) (lf 63227757748243) (lf 136905641320629)) (node (node (lf 13892722831) (lf 16107044918) (lf 13892722831) (lf 13892722831)) (lf 93091568025198314593337364) (lf 66526426865689) (lf 3293467)) (node (node (lf 84628054252200188107210772) (lf 1015909) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3825606689) (lf 15101296800) (lf 3244363)) (node (lf 15100813457) (lf 129206509478091) (lf 129207851638955) (lf 3539315))) (node (node (node (lf 1122313) (lf 442403) (lf 1122313) (lf 1122313)) (lf 11611234445) (lf 981902380739747986) (lf 16712106168)) (node (node (lf 792721505079378060) (lf 13825065027) (lf 792721505079378060) (lf 792721505079378060)) (lf 1396146674501828630) (lf 120960977617098) (lf 3424553)) (node (lf 50031738707987) (lf 14228750536) (lf 958565) (lf 3490135)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 110016824868412175078228012) (lf 3473789))) (node (node (node (lf 2885902347) (lf 15704809578) (lf 2885902347) (lf 2885902347)) (lf 62125695688749) (lf 16443416725) (lf 8658034801)) (node (node (lf 14161436819) (lf 131955220676686) (lf 14161436819) (lf 14161436819)) (lf 66524279021593) (lf 68725987057693) (lf 3391797)) (node (lf 85837127663781805736230924) (lf 127008023109831) (lf 62129454243913) (lf 3514795)) (node (lf 88858040197222780681601030) (lf 52232238784527) (lf 16175169768) (lf 9664225296))) (node (node (node (lf 95117487743115) (lf 827438) (lf 95117487743115) (lf 95117487743115)) (lf 63225878454323) (lf 118211594469526) (lf 3449251)) (node (node (lf 47832447000599) (lf 128657491050586) (lf 47832447000599) (lf 47832447000599)) (lf 4094124085) (lf 6510338139) (lf 3408193)) (node (lf 1318945) (lf 99135754527527676485877768) (lf 136905372803273) (lf 3457387)) (node (lf 12416524455) (lf 62127843434569) (lf 134156727894194) (lf 10201022488)))) (node (node (node (node (lf 4764852231) (lf 117658213859356) (lf 4764852231) (lf 4764852231)) (lf 128654404575394) (lf 102158438020455122562727954) (lf 2039929)) (node (node (lf 44531361898509) (lf 548922) (lf 44531361898509) (lf 44531361898509)) (lf 16443154611) (lf 66526426767385) (lf 3490077)) (node (node (lf 101715094462613) (lf 136354877866086) (lf 101715094462613) (lf 101715094462613)) (lf 1441222253261226016) (lf 1859683) (lf 3359055)) (node (lf 123705863905425) (lf 129206375243915) (lf 129758144315562) (lf 3342709))) (node (node (node (lf 9740205152083657170950) (lf 13825064995) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12684992653) (lf 5973385299) (lf 68727329366077)) (node (node (lf 3422740499) (lf 15435874371) (lf 3422740499) (lf 3422740499)) (lf 3825655861) (lf 1810525) (lf 3309867)) (node (lf 10537361555) (lf 56630687948871) (lf 1612345848116297798) (lf 3391835)) (node (lf 1417385) (lf 5436448781) (lf 130307900154029) (lf 3383707))) (node (node (node (lf 10403029131) (lf 16241680498) (lf 10403029131) (lf 10403029131)) (lf 62125695688721) (lf 48934106587159) (lf 1056881)) (node (node (lf 46731190542357) (lf 119861129461846) (lf 46731190542357) (lf 46731190542357)) (lf 136351858458792) (lf 123709890977997) (lf 3473719)) (node (lf 8117414157133615939732) (lf 963883583378350214) (lf 57731273269289) (lf 3342691)) (node (lf 92370185240710) (lf 12322848423588720623630) (lf 1990771) (lf 123154966773776))) (node (node (node (lf 918828891648401546) (lf 16241279022) (lf 918828891648401546) (lf 918828891648401546)) (lf 92487031301390908245950482) (lf 118211594469526) (lf 3383707)) (node (node (lf 10268893331) (lf 14630748250) (lf 10268893331) (lf 10268893331)) (lf 68723570860085) (lf 6376087631) (lf 3522881)) (node (lf 53328528777233) (lf 127556839325832) (lf 1117020816129196200) (lf 3244397)) (node (lf 11879653513) (lf 62128917192781) (lf 2007157) (lf 119856968712216))))) (node (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 62128917192721) (lf 68727329415221)) (node (node (lf 43433863536651) (lf 13825065014) (lf 43433863536651) (lf 43433863536651)) (lf 3825639475) (lf 66526963769431) (lf 3457297)) (node (node (lf 14429642899) (lf 133055940280416) (lf 14429642899) (lf 14429642899)) (lf 8389107757) (lf 53332555735073) (lf 3260741)) (node (lf 6509830161) (lf 58829979639883) (lf 58830516477995) (lf 3441009))) (node (node (node (lf 13355786375) (lf 128653330300956) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 120410819158163) (lf 13872528070710125199448)) (node (node (lf 79724190736521) (lf 827450) (lf 79724190736521) (lf 79724190736521)) (lf 16443220149) (lf 50033349713947) (lf 3260709)) (node (node (lf 828750302635278484) (lf 15704490090) (lf 828750302635278484) (lf 828750302635278484)) (lf 811075) (lf 133606435250403) (lf 3293523)) (node (lf 811043) (lf 1053962173398221003) (lf 62129722712109) (lf 3449251))) (node (node (node (lf 756688309946753158) (lf 14631067738) (lf 756688309946753158) (lf 756688309946753158)) (lf 25841409253391) (lf 5973385237) (lf 14020102025498287898684)) (node (node (lf 12013707411) (lf 1015875) (lf 12013707411) (lf 12013707411)) (lf 66524279136297) (lf 68725718605909) (lf 3440943)) (node (lf 14698111123) (lf 98531217785703672605851654) (lf 127558852821190) (lf 3244381)) (node (lf 30239724216359) (lf 15906611405) (lf 62129722695761) (lf 3539327))) (node (node (node (lf 11476885643) (lf 442414) (lf 11476885643) (lf 11476885643)) (lf 7583703057) (lf 12617996333166656897094) (lf 3227907)) (node (node (lf 117110136316053) (lf 131955757547606) (lf 117110136316053) (lf 117110136316053)) (lf 33539064422427) (lf 123709890863261) (lf 3440955)) (node (lf 10805764239) (lf 5436416071) (lf 108807751456828358694338600) (lf 3539303)) (node (lf 7046766631) (lf 113813011087502) (lf 1666395641519816786) (lf 136349106503696)))) (node (node (node (node (lf 1335443) (lf 10469269532) (lf 1335443) (lf 1335443)) (lf 32438747488267) (lf 63228026200147) (lf 112434676543674628493180980)) (node (node (lf 113809185431691) (lf 827446) (lf 113809185431691) (lf 113809185431691)) (lf 3825639445) (lf 66526426882073) (lf 3162395)) (node (node (lf 31338296188951) (lf 16107044965) (lf 31338296188951) (lf 31338296188951)) (lf 4094107697) (lf 106390194929471084095471648) (lf 3342663)) (node (lf 15100813469) (lf 99740291179273090748661770) (lf 1630361895557480490) (lf 3359091))) (node (node (node (lf 11208417415) (lf 10469998620) (lf 11208417415) (lf 11208417415)) (lf 90673421238059478307651596) (lf 133605092909203) (lf 136905641238713)) (node (node (lf 97317584773263) (lf 16241279034) (lf 97317584773263) (lf 97317584773263)) (lf 31339772698647) (lf 12765561280206010400794) (lf 3211559)) (node (node (lf 1269787) (lf 136355683172466) (lf 1269787) (lf 1269787)) (lf 1679561) (lf 827491) (lf 3408215)) (node (lf 1859747) (lf 1053962173398212746) (lf 68727060930605) (lf 3391869))) (node (node (node (lf 1812062219) (lf 15435874339) (lf 1812062219) (lf 1812062219)) (lf 1360112928808026126) (lf 16443416787) (lf 8658067569)) (node (node (lf 14161207443) (lf 13825253454) (lf 14161207443) (lf 14161207443)) (lf 3825541145) (lf 53332555767837) (lf 3162419)) (node (lf 33537319477275) (lf 113812943986823) (lf 127008761233574) (lf 3408225)) (node (lf 56628540203047) (lf 1695823) (lf 13577380161132188991536) (lf 9664053264))) (node (node (node (lf 24740957921293) (lf 14362001454) (lf 24740957921293) (lf 24740957921293)) (lf 131953275011240) (lf 12617996332616565440534) (lf 3326211)) (node (node (lf 30238247673875) (lf 123159932829786) (lf 30238247673875) (lf 30238247673875)) (lf 1414163272302936090) (lf 1008927827197264028) (lf 3277117)) (node (lf 1269903) (lf 7047094345) (lf 132506789404841) (lf 3342697)) (node (lf 7046766601) (lf 53331750412365) (lf 134706483716307) (lf 10939990040)))) (node (node (node (node (lf 2617319431) (lf 10469457948) (lf 2617319431) (lf 2617319431)) (lf 90068884478223274941366282) (lf 63228026183699) (lf 134706483601589)) (node (node (lf 13892706443) (lf 16241279030) (lf 13892706443) (lf 13892706443)) (lf 12416622771) (lf 66526963769417) (lf 3326235)) (node (node (lf 84628054252200188107210760) (lf 128658296356966) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1441222253529727024) (lf 15101296800) (lf 3260747)) (node (lf 88521223381137) (lf 113813212455051) (lf 129758144512202) (lf 3178869))) (node (node (node (lf 13745036271623) (lf 1335350) (lf 13745036271623) (lf 13745036271623)) (lf 15906218155) (lf 1089988771796639890) (lf 136905574121656)) (node (node (lf 792721505079378056) (lf 14362001475) (lf 792721505079378056) (lf 792721505079378056)) (lf 1396146674501730326) (lf 120960977617050) (lf 3457321)) (node (lf 50031738707979) (lf 1630279) (lf 1892455) (lf 3539287)) (node (lf 1384611) (lf 7315497035) (lf 110016824881924623227781164) (lf 3506557))) (node (node (node (lf 5033385995) (lf 16107044899) (lf 5033385995) (lf 5033385995)) (lf 3288719401) (lf 1098999269653364884) (lf 8658034785)) (node (node (lf 7748434236364146507923) (lf 133054732320846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136901614280857) (lf 68725718491165) (lf 3359031)) (node (lf 86322065875085) (lf 118211393151111) (lf 62129454243881) (lf 3539297)) (node (lf 88859811084653856798556166) (lf 43435743043599) (lf 132506990739632) (lf 113259361976336))) (node (node (node (lf 112709673787531) (lf 15435874350) (lf 112709673787531) (lf 112709673787531)) (lf 32439284424723) (lf 14430126230) (lf 3482023)) (node (node (lf 47832446984211) (lf 131956025983066) (lf 47832446984211) (lf 47832446984211)) (lf 4094124077) (lf 6510338135) (lf 3440961)) (node (lf 18143888220177) (lf 15638012103) (lf 136905372803241) (lf 3506539)) (node (lf 11342766217) (lf 62128917192783) (lf 134156727763122) (lf 10201096216)))) (node (node (node (node (lf 2617434119) (lf 119857237147676) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 120410953392339) (lf 66528306077785)) (node (node (lf 44531361882121) (lf 13825065018) (lf 44531361882121) (lf 44531361882121)) (lf 12685090997) (lf 103972048106303450790821912) (lf 3244321)) (node (node (lf 101715094462601) (lf 15436054630) (lf 101715094462601) (lf 101715094462601)) (lf 11806492700915523780640) (lf 63229100089443) (lf 3457359)) (node (lf 1335331) (lf 129207314800843) (lf 129207784521898) (lf 3252619))) (node (node (node (lf 84122371432583) (lf 13825761358) (lf 84122371432583) (lf 84122371432583)) (lf 15906349229) (lf 6241820755) (lf 68727329235005)) (node (node (lf 5570224147) (lf 15704342595) (lf 5570224147) (lf 5570224147)) (lf 66524279136309) (lf 53332555817045) (lf 3326251)) (node (lf 10537361547) (lf 47834057990151) (lf 1612345848116297766) (lf 3440987)) (node (lf 1482921) (lf 7315628109) (lf 132507057627309) (lf 3408255))) (node (node (node (lf 13624254603) (lf 16643981347) (lf 13624254603) (lf 13624254603)) (lf 3288702993) (lf 52232775720983) (lf 1056865)) (node (node (lf 86321931657363) (lf 123159664394326) (lf 86321931657363) (lf 86321931657363)) (lf 136351858458776) (lf 123709890977949) (lf 3506487)) (node (lf 8117414157133615939724) (lf 1035941177416278150) (lf 66528037642313) (lf 3359079)) (node (lf 1384489) (lf 12322848423588720590862) (lf 64329148555347) (lf 126453501706256))) (node (node (node (lf 1171471) (lf 16643981358) (lf 1171471) (lf 1171471)) (lf 92487031319405306755432466) (lf 53332287348821) (lf 3293449)) (node (node (lf 118207768879251) (lf 15033213024) (lf 118207768879251) (lf 118207768879251)) (lf 68723570860061) (lf 6376054863) (lf 3547567)) (node (lf 6509830173) (lf 1663051) (lf 1117024664621220008) (lf 3309933)) (node (lf 15637815465) (lf 53331750395921) (lf 68727597867123) (lf 123155503644696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3a49ac42b08e5 0xf6a49bc26704b6 0x14f249cc3f709f2 0x14fa49dc321064e) (w 0x1d7a49ec1a1034e 0x1e9c363493f8f7a 0x154c48449418ec2 0x1ef437949439202)) (q (w 0x1bf633d86fc928b 0x1bdc4a3c7a70f49 0x1e943d387869293 0x252e133831c8f0f) (w 0x1b0a4a6c5270a8d 0x1e9c3a8494f8f7a 0x25462a986268ea3 0x254e33e87bb0c95))) (q (q (w 0x1eea4aac7bd0f41 0x192c3a689578f7a 0x1b8a4adc51112b3 0x19dc3b1495d8f7a) (w 0x1e824b0c54312bf 0x258e325895792ae 0x12d2361c9450d85 0x7e42bf4965873e)) (q (w 0x25a601483ea92cf 0x1df24b5c7bd0f05 0x16d4352896d8f3e 0x16d44b6870492df) (w 0x73c12445b5865a 0x25c62f7859692db 0xc724b9c94f0f05 0x1314414497584b6)))) (q (q (q (w 0x1f14325497791ee 0x25e617c88288f8b 0x11ea4bdc33708cd 0x13dc46e497d820a) (w 0x13ec477497f89ea 0x92a4bfc97f11be 0x18942e949818422 0x1d343c1831d0a22)) (q (w 0xd5447949838de6 0x1ea4367498591ba 0x9f60da827d0d42 0xc5a367c2c50565) (w 0xa8c30d498785f6 0x182c17e86429313 0x25ac3af498b8c9a 0x173a4b5c5cd0ebf))) (q (q (w 0xa0a3c3c62d0f0e 0x2574379498d852e 0x1ebc3d8874e931f 0x264e42180109323) (w 0x1d4a4cac67d0f59 0x266637d89978eaa 0x1e2c38f499b8a1e 0x1c863aa8720933b)) (q (w 0x19d436d46cb8d96 0x1ebc3d886f48db7 0x1cea4d0c31b133f 0x19e437549a38f7a) (w 0x1b963d886e48dd7 0x242a375c6eb0e85 0x211c00849a58ca6 0x23f427d88ec908f))))) (q (q (q (q (w 0x26a64328010934f 0x42425c84b0021 0x4f409f883b9076 0xcb4338870a9357) (w 0xd541f249ad8d56 0x26c63e0864a935f 0x26ce27e84ff11b9 0x26d642380971195)) (q (w 0x9344dbc6770d91 0x25c46649b98df2 0x25c00849bb9096 0x13dc42188c9137b) (w 0x13fc46f49bf9376 0x26fe4df89c189f2 0x21ba4e1c94f0f59 0x424e2c87309ee))) (q (q (w 0x23f24e3c1470292 0x1b5a4e4c90b09ea 0x252431549cb8f7a 0x273e4e586f2939b) (w 0x19e436f49d1856e 0x1b7e3d387308cf3 0x1e844e9c7bd0e59 0x20de41b801093ab)) (q (w 0x1b244ebc78b0f85 0x276612686c98c96 0x23aa366c67b0d99 0x22624edc889058a) (w 0x27764468889090e 0x24224efc7b10f5d 0x1b424f0c88d058a 0x19ae353827f0cd6)))) (q (q (q (w 0xcb2368c8430385 0x21940e148438e02 0x6d433886aa90cb 0xcb4147870b0ce3) (w 0x1aae06784b6851f 0x22824f1c9990635 0x424f2c8a509ee 0x25bc0da49e781a2)) (q (w 0x27a6293859892df 0x19ce339873d0955 0x1c724f5c4f70a1d 0x1ec439e49ed8f7a) (w 0x19d43b0854093df 0x239c2b588e293e3 0x195432d890893e7 0x27de1d084b493eb))) (q (q (w 0x27e617d82f9105d 0x192c18d89450f75 0x20924fec30913f7 0x22ba4ffc8a905f2) (w 0x2202500c82b05f2 0x1502501c8130612 0x20cc0084a058aa6 0x20fe41f8010940f)) (q (w 0x11da504c5bf0ba9 0x7e42ed4a0b8846 0x195c4954a0d83e6 0x1e224fac9f5120a) (w 0x121c43f4a0f8cee 0x132c4774a1190de 0xdf2509c8211216 0x8fc2ce4a158ada)))))) (q (q (q (q (q (w 0x1ef43b84a178466 0x28661ac83ea8ee3 0x286e17f821105dd 0xb7e17081bf05bd) (w 0xc72170c2590639 0x287632482591372 0x1e4a50fc4090975 0x1ef43c747938f4e)) (q (w 0x288e10185da9443 0xb72512c35707d5 0x9b2513c1bd0382 0x28743ed4a2983f6) (w 0x232c4388095039e 0x28ae03f84f909ea 0x28b6322899f0631 0x23ca517c4d50612))) (q (q (w 0x2872518c88b039e 0x5fc5174a33839e 0x1dc43d64a2f8c92 0x28de20f8334946b) (w 0x28e63c887b10db1 0x1e3e32289950f1d 0x1eca4cac7a10c59 0x19d63d286450cea)) (q (w 0x28ee08481070021 0x18a432089df0f45 0xc644c782ec947b 0x29060c38a1c947f) (w 0x290e46684fd11dd 0x1a84522c7a90cc1 0x84c523c1b50006 0x2543e94a498416)))) (q (q (q (w 0x126c3154a4b913e 0x1e463d88790949b 0x2492527c211049d 0x1b0c18d4a51858a) (w 0x96417d8a538496 0x19840014a558c92 0x277c3c246618cc6 0x1e1601883ea8cc7)) (q (w 0x212a52bc5fd0c85 0x1ec43624a59828e 0xb0c162880a94b7 0xc644c782ee94bb) (w 0x21fa4c7c64905f6 0x219a52fc8b10422 0xb145174a61858a 0x28be2ff84f91036))) (q (q (w 0x298e48384f911ad 0x299644684f9110d 0x299e48484f911b1 0x29a646d84f91215) (w 0x290c27a84f91195 0x29ae031821a9487 0x191a33dc67b0dd9 0xb0c3fd4a6d8b42)) (q (w 0x29361648a4c94df 0x14aa538c1cf0a85 0x25743d6452b835e 0x29d633b86dc94e7) (w 0x29de03380690b3d 0x167a53cc39f07d9 0x232253dc06300ca 0xe7c53ec8cd09ee))))) (q (q (q (q (w 0xc7253fc9c112fe 0x154c4ca4a81858a 0x2a0e2a9862c932b 0x28fa33bc6770df1) (w 0x1e2251fc64905f2 0x9e451f46778cee 0x2a1e13c85ec950b 0xad24e0c9c114f9)) (q (w 0x1dd253ec319139e 0x29d43b147758f16 0x2a262a182b314eb 0x1632545c27905d9) (w 0x1ec43b94a8d8422 0x2a462c786d9151f 0x2a4e42584f9107d 0x2a5608080fd0021))) (q (q (w 0xbaa54bc1910fb1 0x25cc1254a998cf6 0x1dce52d877292e7 0x2644dd84f51369) (w 0x22924daca43079e 0x175252dc8a309ea 0x9442ed4a9b8b42 0x240427a88f2953b)) (q (w 0x240c27a88f4953f 0x240427c88d09543 0x2a961628a669547 0x1c04391c7a90e45) (w 0x1c4e3d48712954f 0x2aa6196838d0e02 0x281a555c5ff11b5 0x19244a54aad8132)))) (q (q (q (w 0x21ec12c87e29297 0x2ac6247862c955f 0x2aba559c25b155d 0x19245414aaf926e) (w 0x2ad62d186469507 0x18c255bca350c8d 0x274c3c14ab98aa2 0x2af60b585189577)) (q (w 0xcd455fc34d07d5 0x2b0e1a5847a9583 0xcd4562c44d0a25 0x2b265618477158f) (w 0x1742565c42b0975 0x1e9c3b04acd8b46 0x9244a08540959f 0x18603083e89283))) (q (q (w 0x11f2568c4dd0669 0x12ea569c02f0066 0xd2c1f24ad5938e 0x25564aa871c95af) (w 0x144a56cc3c1096d 0x7fc2be4adb8962 0x11f256ec5d50bb2 0x12c423a4adf86ae)) (q (w 0x2b86226833488eb 0x18c431c82a30c31 0x2b4626d8ad095c7 0x18aa572c16b07d1) (w 0x1e3c2f54ae7891e 0x1e3e324827905fe 0x1452574c1690a31 0x29d415b4aeb82d2))))))) (q (q (q (q (q (q (w 0x17f43184a758a82 0x2bbe2a8863895db 0x15ea578c29705b5 0x2bce31886350406) (w 0x19242e9875f0a81 0x2bd63ba858c8ebf 0x152257bc17107d5 0x270c3234af983ba)) (q (w 0x192410885a30496 0x1fbe3f780109387 0x19f633e87ad0c8d 0xcb40018a450e01) (w 0x36401d80370e03 0x5dc08a811701ba 0x9cc13b8a468077 0x236427e88fa82ef))) (q (q (w 0x6de0db8010948b 0x2bee44584fd110d 0x2bf63fc84fd0ff9 0x26cc46584fb1191) (w 0x26b64d681b495ff 0x2c0646984ff11c9 0x2c0e3ec84ff0fad 0x2c1643684ff10dd)) (q (w 0x2c1e47384ff11a9 0x228a584c67b05d9 0x23ca585c8a109f6 0x21c2586c8e309f6) (w 0x1ff2587c86f09f6 0x1fc2588c7fb09f6 0x23da589c8670586 0x240a58ac8e709f6)))) (q (q (q (w 0x21ca58bc8d309f2 0x143258cc86d09f2 0xccc27749e393c6 0x101c28844ed89da) (w 0x1e363aa878c89df 0x17ca58dc42b08ed 0x109425b8b1d88a6 0x2c861cf83e4963f)) (q (w 0x149c43b833d10da 0x80c31a4b23866e 0x273c18e4b258c62 0x19ac0da4b27856a) (w 0x2b6656c84ba8cd7 0x255e32589570c55 0x25642864b298bfe 0x2cb64f787be9657))) (q (q (w 0x130c597c64b0952 0x45a598c4f50ca2 0x1c0216ac03905aa 0x17ca599c3810712) (w 0x1a41d54b358a4e 0xc6259bc4b7096a 0xc6259cc6530612 0x17024e6c659139a)) (q (w 0x19f439d4b3b878e 0x17f43134b3d8952 0x2cfe2a385f30aa2 0x12a5a0c5a30b11) (w 0x8045a1c02706f2 0x2d1e2b585da968b 0x2d26209840b0e01 0x9445a5c5510bb5))))) (q (q (q (q (w 0xb4c18e862d169b 0x175411d8b3a969f 0x1d543e24b518bb6 0xc443154b538e86) (w 0x107c1d44b558a1a 0xd5423e4b57866a 0x2d6e26184ac96b3 0x1912030c06900c1)) (q (w 0x2d5624385ff16aa 0x1c6a5aec2010091 0xc1c7866f0de2 0x2d7e04a83ea8e37) (w 0x173a3c6c78d0ea5 0x6d42ab8b6184ca 0xcb4384874b0d52 0x191c2228293060e))) (q (q (w 0x2d8e3c187ad0c82 0x2d962aa84030b99 0x15fa5b0c56116c1 0x185c30981c30b76) (w 0x19e633c873496cf 0x70a5b4c0e51025 0x2bcc14b8b6b8b76 0x22025b6c635164a)) (q (w 0x1d442864b6f8c9a 0xfdc2e647518e62 0x2dce2b7854896e3 0x22025bac3f30a21) (w 0x2de65958b778986 0x2dee3ad85250a79 0x49a5bec7bf0c95 0x130c5954b7f81da)))) (q (q (q (w 0x1ebc3d887be9703 0x19045c2c64b1707 0x17f444084c3170f 0x1c2e385832c9713) (w 0x43c0ba81270fe1 0x18ac286846d0576 0x1ec43d1874f0e5e 0x220426186410f5e)) (q (w 0x143222ac5fd08aa 0x1eb43214b8b96ee 0x170c0ed8b72971b 0xcc2a441db8386) (w 0x76c0de8b670a8e 0xccc29385f30c2e 0x2dce28e859e83b7 0x14f432589d70ec5))) (q (q (w 0x2e3e43d89d78aa6 0x2dae5928b6b15e5 0x3345c8c98d0c69 0x184c2fb8b9388ee) (w 0x293408187f0972b 0x19043d787b10f46 0x17f443385a10986 0x144c4394a4d9102)) (q (w 0x114c23b8a4d172f 0x2e664cf8646949b 0xfa24b5c96b0a79 0x11dc0668011012e) (w 0x2e5443f8a4d0bee 0x21a2526c8711066 0x1f0c3254b9585f6 0x2e763c4878b1737)))))) (q (q (q (q (q (w 0xd841f24b9f8b9a 0x6145bc4a4d949a 0x2ae429e4b7989fa 0x1f043d387611573) (w 0xcf427e8ba18c96 0x17cc28e861310ee 0xfdc4b54ba38c26 0x1d5439a496b8aa6)) (q (w 0x1eec17d867c974b 0x13f433ec64b10d2 0x2e9e2d088810986 0x2e0e3258b830c8d) (w 0x19f40c784cb1025 0x168422988810a2a 0x1f1a5d4c86d09fa 0x19f425282fb1612))) (q (q (w 0x1cd423388690c96 0x9c43e287551102 0x13f42d08ba90bee 0x129643b886d067a) (w 0x11cc4378ba710e6 0x21c4526886d06be 0x2c260c985148e6b 0x67428c4ba988a6)) (q (w 0x132c5b48456833b 0x187c3208b69897a 0x1e9c3d687610a7a 0x192c3dd87c10f7a) (w 0x2ea42f9851d1102 0x168439a848f0fe2 0x21cc43f833d09fa 0x11cc4378ba3174e)))) (q (q (q (w 0x21c4526886d06be 0x2c10d473590ee 0x19ec3e34a4d8506 0x2eae32582f11747) (w 0x1d84320861f0a79 0x1f043de87a70f5a 0x29cc3234bad8f76 0x2ebe41989c694e7)) (q (w 0x1cd64198ad50e69 0xd7c06683a30021 0xae256ac47308ee 0x219c22a853b08ca) (w 0x1cec06686270952 0x1ef400887a30db2 0x1ebc3d683a30f62 0x130c5d3864110da))) (q (q (w 0x17f41bf85a11066 0x184c43f85fb04e2 0x2e9e2c885f31102 0x21ec5d8c96312a1) (w 0x2ed641982829767 0x21dc2298ba7172d 0x2e9e2c885f310e2 0x2c3c5d38a11172d)) (q (w 0x16442f9861308a6 0x279c25b4ba790de 0x114c56a8ba7074a 0x164441985f30bf6) (w 0x1bfc37047358e6a 0x192c15a87c70dc3 0x2ede07a82c9174f 0x11da5dcc2ff1025))))) (q (q (q (q (w 0x19f2018c4730062 0x2ef62618bbb8b42 0x144a5dfc33707c9 0xb41f24bc188a6) (w 0x25642854bc387d2 0x2f1e0e08282978b 0x2ef44398bc30949 0x21c4018886f161e)) (q (w 0x20cc5c844a58e6a 0x284430985f70c26 0x2ef639a8031000e 0x21fc2478ba90fe1) (w 0x2eb43254ba98c26 0x123c3f88b09097a 0x21b419e8b9110fe 0x17cc2fb851d1786))) (q (q (w 0x1c2d088331752 0x21dc39a803110de 0x2c3c2528bbd10e6 0xfb2252c7350062) (w 0x2ea656f83570052 0x2ed2252c4a51101 0x16442f985fb0c2e 0x1cd400384a5175b)) (q (w 0x2ef65dd8880894b 0xbb25e4c87309ee 0x2f244374bcb85fe 0x12d425e84db0062) (w 0x1c5d684a50e6a 0x1e3428544a58e6a 0x2d9c57c47358b9a 0x11dc06682828f1b)))) (q (q (q (w 0x17cc2fd86171066 0x1e3257cc4a50a4e 0xae23c6c527037a 0x3b43dc8b678dc2) (w 0x284426184550c82 0x714289886710e6 0x15bc2a38549066e 0x2c3c3c685c30386)) (q (w 0x16844388af910de 0x17f441981db0666 0x17ec13884530c2e 0x17cc440861310fe) (w 0x279a22ac4a50a4e 0x115458f84b500d2 0x76c2f985fb08a6 0x76e41984a50a4e))) (q (q (w 0x17cc2fb852716d9 0x76c5b7887f0c26 0xd7c23941db9066 0x17f45c344558062) (w 0x220432785f3094b 0x279e04a87ce8f1b 0xcdc57989d710fd 0x21dc43d864f07ca)) (q (w 0x25ac19b847293af 0x275c4368af310fe 0x275e43b887b0c9e 0x2be61f28bc306c1) (w 0xcf44b58af310fd 0x275c4378af910da 0x25ae43b887b0c9e 0x20cc1f48bc31379)))))))) (q (q (q (q (q (q (q (w 0x13d42f8896a93af 0x12942fb496b8a3a 0xf0c2d0878d12d6 0x13d42dc887b0c9e) (w 0x76c19a88810986 0x25ae1fb85d08f1b 0xcd45d6c3c70a25 0x1e3443981db1793)) (q (w 0x2f36033821a8f1b 0xf0c3c684b510e1 0x1e360ed8335078e 0x17ec2cf829d1499) (w 0x16f43c685270be6 0x20cc0ed83350786 0x2be421789bc83b7 0x1e3641983e91786))) (q (q (w 0x1684579865b0949 0x13d444084c310f6 0x26f621789d6894b 0x2e7a3c6c78d03b5) (w 0x16843c6886d07ee 0x21fc2a9865b09ea 0x21ec43984a510ee 0x173455d8466894b)) (q (w 0x1e3632d83f7067a 0x1e363c68af910d9 0x21b43f8848916f1 0x18d45b58af905ae) (w 0x21bc44086511066 0x53c0ae8812949b 0x12ac0ba82f3025e 0x1eb439f8b8b0c8e)))) (q (q (q (w 0x1cc43de87a70e9a 0x21b419e84670e5a 0x21bc5268a1115f2 0x1084228844f089a) (w 0x220419a86510986 0x10242d084a50b72 0x21cc27a887703b6 0xfac04c8010829f)) (q (w 0xcdc19e886d0746 0x1cbc5b68a1108ce 0x130c254873d0f62 0x113c43785f51102) (w 0xf0c19a84290842 0x13d40a7837f0b22 0x21dc0ed84091066 0x2f342cf414f90e6))) (q (q (w 0xf1c25c88330bde 0x109419a83c30b7a 0x2bcc0ed814f10e2 0x21c421283350b72) (w 0x1e32252c1db029e 0x129443f8a110aa6 0x13dc1e185b910f6 0x10ac212886f066a)) (q (w 0x1684439814f10e2 0x53e43b81db0812 0x53a252c4211791 0x76c0a78ac7175a) (w 0x1e362a9853c829f 0x15cc2a481f50c71 0xcd42de81c2949b 0x18d455dc44f0c2a))))) (q (q (q (q (w 0x167a5b5c527149a 0x16f40058b6d8436 0x2de619a84350786 0x16f42cf8bcd0971) (w 0x109419a83c3078e 0xcb25c5c8710a4e 0x3544c647058e0a 0x29345b58abb0bea)) (q (w 0x20cc0ed814f0a4e 0x2dae04a83e89577 0xfdc203886d0f9e 0x1ebc3d8874f0a16) (w 0x130c27a85fd0c82 0xfdc5e24b9f9102 0x10d44d7886d178b 0x12845cf85f501aa))) (q (q (w 0x2204261852709ea 0x143c0ba8126973f 0x1ec42a3874f08e2 0x19040df87af0afe) (w 0x17f44c4861b0552 0x173433186408e9f 0x15241ad81dc8f5f 0x2ed24c4c57f0a8e)) (q (w 0x1d3c2fa8989037e 0x26bc3f8886d07ee 0x2e7c508849b085e 0xcd41e188810986) (w 0x149c0ed85a11066 0x2aec43f887b029e 0xe8c1ae474f89ea 0x151c2a480330022)))) (q (q (q (w 0x6f411b857f0b3e 0x15241ac81dc9313 0xa0a5cfc57f0a8e 0xd725cfcb9f037e) (w 0x2ed62a385490066 0x119a5cfc527173d 0x1e2419b878b0e66 0x15fc0fc85cd0a9e)) (q (w 0x21b41fb8bb50aa2 0x21bc50885f5173e 0x1d3c2148421089e 0x76c20485a11066) (w 0x2aec43d814f0a4e 0x259c2a7473389ea 0x1ccc5c5474f8a8e 0x1cce0a781db1066))) (q (q (w 0x2de2252c4a503b5 0x129425081db1066 0x53c293873310e6 0x10a44c485c28f13) (w 0x76c41987890666 0x149c3998873094a 0x20cc5c58abb029e 0x18c2252c14f03b6)) (q (w 0x29ac1f447338ad6 0x149c00883a30b3e 0x153c01583ea8f13 0x1e26293878906b2) (w 0x153a4b3c3a916d9 0x259c002835d03ba 0x259e2938bb50ade 0x259c2dd88330f11)))))) (q (q (q (q (q (w 0xcd421484250842 0x20cc25285bb0b72 0x18c2252c14f03b6 0x1e262b58335089e) (w 0x2204327887b0b72 0x53c2528b6f10fe 0xdfc57c414f83b6 0x1e9c39f84a903b7)) (q (w 0x2e5417544a58e62 0x262603183e892cf 0x20cc51d4abb8b3a 0x2de60c387ce96db) (w 0xe545b6800b13ad 0x2e2e19a845508ee 0x11ba5cfc64f1101 0x74c5a48b3301ee))) (q (q (w 0x1d2c3ad85250a86 0x11fc1c4832d0e12 0x1c7c2858939090a 0x1e2c3a687310ec2) (w 0x1f043e187bd0f4e 0xfdc19e84f70f76 0x2f3e1ca8af8979b 0x130c3258bcd10da)) (q (w 0x160443a883110d6 0x21dc43d83350762 0x2f3643784f710ce 0x271c5e8c03f0165) (w 0x5f403f87f10f9e 0x27ac1ef848902ea 0x1e2c3a6871f0a16 0x20cc3dd87c30f7a)))) (q (q (q (w 0xcf41fb864b09ee 0xf244098af910da 0xe6425a84bd09c6 0x13dc5e6887115b2) (w 0x21dc437887b066a 0x271e5e7833482fb 0x2f3628984e71405 0x147429e85c70cf9)) (q (w 0x144c25e83c10b2e 0x1f043d38761067a 0x21ec5cf88770c96 0x259c4344bd3829e) (w 0x2d2423782b112cf 0x14f42a1855503a6 0x165c2ce851d040e 0x2f4c1ed837f0712))) (q (q (w 0x1bb439887610e3e 0x1f0c37f87a70f16 0x21ac32587c70f82 0xcd41d888751062) (w 0x21b419e8b0510ce 0x17740be8873138e 0x21ec5cf8b8b10de 0x12d238fc877029e)) (q (w 0x1c7c438839909ba 0xcd42ee817d10e6 0x220443d8b9f1716 0x15543a58b7a82fb) (w 0x640018b490cda 0x119c23683890826 0x1c74396893907be 0x1d343aa87bd0eca))))) (q (q (q (q (w 0xcf427b850b0ea6 0x17f4322471d87ee 0x1cb60cd87ce8e3f 0x146a398c51d0a79) (w 0xcb2396c3fb0e5a 0x28ec23b47098e12 0x14742f947659066 0x17ec14e861a9477)) (q (w 0x258c3164b7b8be6 0x2e2e530831892c7 0xfa42ec823114d5 0x86a5cfc3950b3a) (w 0x165c2cc839d0462 0x1f0c329864a97a7 0x147429e87630f16 0x1154437833d17a6))) (q (q (w 0x13f42ea85d90aa2 0x53c4198b9f10da 0x1d8e0be833510ee 0x1fc23e1c18713cd) (w 0x2e7e24d847701fe 0x17623b1c7631101 0x19c10d8bd38462 0xe642ce883315b2)) (q (w 0x2a9e553832c97ab 0x5f43b18bd510e1 0x2e4a0bec14f066a 0x184c57947639066) (w 0x1bec5ca831a97ab 0x130c28687530eaa 0xd8401381248ea7 0x204c1f58a9501ca)))) (q (q (q (w 0x6140bf87c30fe2 0x12a254ac83302ea 0x1b5c39d82b508ba 0x219c18e86f30f7a) (w 0x2a543a986350576 0x2be4128837f0746 0x2f5413886130bb2 0x53c2508b0f10de)) (q (w 0x81c4b346d78986 0xad4433475384e2 0x2a562a885d492cf 0x1e9c3b08bd78a7a) (w 0x21b419e864b0f82 0x21dc4378bd50dae 0x1b5e0a784a1161e 0x1b5a3a1c7550e85))) (q (q (w 0x1b5e43988810ca2 0x1d8628c819305b5 0x1b5c5928635052e 0x17dc2f9851d0ec6) (w 0x2e4236bc17d0c26 0x2e823b1c4bb01a2 0x21b419e8b050ca6 0x2e4c4378763073e)) (q (w 0x192a3b1c8771066 0x1d8c44047c19746 0x14742fb86d710e2 0x1b5e0be86130be6) (w 0x165a39dc9450e75 0x2eca3b1c03115aa 0xe8c10d82310bb2 0x21fc41985970b32))))))) (q (q (q (q (q (q (w 0x16b438e494590ee 0x2b7443d471d8986 0x21b45c4871d1723 0x1d8c4378a11128a) (w 0x20cc418886b0be2 0x53c2c085dd10ea 0x22042fe88770dae 0x1c765c788768be3)) (q (w 0x11cc19b876395ba 0x2ecc43b494590fe 0x2e3e5ca86449713 0x25145088add1711) (w 0x17f436b887f029e 0x17c62f885fb0a3a 0x2e4449c895512a1 0x11544378a11067a))) (q (q (w 0x12d41bf839f10da 0x21fc0a785f110e2 0x114c2fe88770dae 0x2ce440945f182fa) (w 0x1ef4379818f14c2 0x145432581750f76 0x1b5c43f85f110e6 0x17c60be888108a6)) (q (w 0x13d4438816d096d 0x25145758872928b 0x2594582494588ee 0x17c44a2c945161e) (w 0x2e2a2f8c17d08a6 0x279c1f54955972a 0x1ef43a6850b080e 0x1c7432583370f76)))) (q (q (q (w 0x53c56e84c310f6 0x2edc43347bb90fe 0xcf43b1887e93cf 0x4cc434476390ee) (w 0x115e072845695d7 0x12b4575881309ca 0x1d4c2ce837f16d2 0x1bfc3d886ed0e7a)) (q (w 0x192c3f887c70f7e 0x5f42fb827113ce 0x53c36b85f110fe 0x21cc50887ba8ddb) (w 0x53c3b1886d0dda 0x17c42f9851d0dae 0x1f0417646ed90de 0x1bb637688808dff))) (q (q (w 0x33456a8abb0021 0x1bb423b803108aa 0x17c42fb814f1066 0x1cf63b1886e8ddb) (w 0x19c0688bc70435 0x1d8e1cf859d0976 0x1d8c43684550e79 0x53c41986ed10e2)) (q (w 0x17cc28e85f70dae 0x115458246ed8be2 0x2bac0bc8a3e8e7b 0x298427287f11026) (w 0x11dc4a2810310d2 0x21c458784f510e6 0x9c4376873d0ec6 0x53c41985f10bee))))) (q (q (q (q (w 0x5f636b887f02fa 0x16642cb806b0751 0x21dc3c6887a8be3 0x1cf63e183e88ddb) (w 0x1b5c43f8b6f02f9 0x192c59684aa82fb 0x1d8e19e83da8daf 0x17ca3ddc33d1271)) (q (w 0xf0428947bf9782 0x1efc4a2c3350f83 0x53c0be85270b2e 0x4bc178886893cf) (w 0xbc61388207163e 0x2ed450885510c4d 0x1b9c1784ad590fe 0xc456a87a50f4e))) (q (q (w 0x20cc58f80d10022 0x17cc30985fb0bfa 0x21cc199806b0752 0x1ef43d68b8e85e3) (w 0x1b8e26187530dc6 0x21c23a9c35508e5 0x2204178839f0dc6 0x17cc2fd85fd13d2)) (q (w 0x5f40a785270b2e 0x2202178c9e710e6 0xcd41cc88710dc6 0x17f44f3887305e2) (w 0x149c2fd85970be6 0xbc60a7817d13d2 0x21ec371c56b0ba9 0x1efc4408b7b0c9e)))) (q (q (q (w 0x21cc32888808f4b 0x5f429382f10f4a 0xb4c4e6417d829e 0x1e96161831c85e3) (w 0x14a23decac702f9 0x6a40ee4529835e 0x14b60d7852c83bb 0x87210dc1ab0435)) (q (w 0x6b4142421d8356 0xa0e0d68282850b 0x2ab23dfc1ad1319 0x68c10b4833812e) (w 0x254632a8950842f 0x183a2b2c5310ac9 0xc841a4460f8a6a 0xe4619183908693))) (q (q (w 0xe321c7c323071d 0x68c10c438d8646 0x159e29885668433 0x18422b4c5310ad1) (w 0x14d430646118a6a 0x9fe0d2827e8c1b 0x16da0eac1a103a9 0x14cc2d945b78a66)) (q (w 0x1076192841c8b67 0x106a20cc3250831 0x68c10a441b864a 0x7660d081d8842b) (w 0xd1a0ebc1a103ad 0xc841a243478642 0x148e0d38522868b 0x1492290c1a70a41)))))) (q (q (q (q (q (w 0x3fc5054525834e 0x279e1a68a14931b 0x13ba50ac4f516b5 0x69413e44ef8cb6) (w 0x29ae0d58a6a84fb 0x292238dc3230e35 0xc8c5994a498346 0x278e32f89e2955b)) (q (w 0x2d22596c4f51701 0x196c39a4b33864a 0x27f632989fc8e6b 0x2d8a4c1c6591305) (w 0x19b40014b498ca6 0x19be33780028cdb 0xa332c6650005 0x19a400146678cce))) (q (q (w 0x19a635081b48007 0x6d2350c6a30369 0x1a9c0da46a38d4a 0x6d635481b48d4b) (w 0x7c2353c6b703e1 0x1b0411741f18d6a 0xa5636a8294845f 0xcb2354c7030659)) (q (w 0x1c441ba432d8e0e 0x112e395844a86eb 0x1a6a325c7c70c95 0x1ec4117469b8f62) (w 0xa563d88294845f 0x1a32225c7b10895 0x1e9c0f8468d8f4e 0xdd63d3837483e3)))) (q (q (q (w 0x1a9a343c78b0d0d 0x1d5434e46a78f16 0x1ad63d487588d3b 0x1a3a344c7a90d11) (w 0x1ea4356468f8f52 0x1ade3d486b88d5b 0x1a82332c7ab0cc9 0x1eac35446a18f56)) (q (w 0x1ae63cf876a8d53 0x1a8a333c79f0ccd 0x1e7c38246a38f3e 0x1ac63c086b08d83) (w 0xa36ac7810e2d 0x1e0435240038f02 0xcb63c0832c8d4b 0x1a0a33fc74b0cfd))) (q (q (w 0x1d2c34a46838e96 0x1c0e3a587188d2b 0x19b2382c74b0e4d 0x1d2c384466d8e96) (w 0x1a5e37886968e0f 0x1b4a35fc6f10d7d 0x1bc433746d38de2 0x6a60d480108cdf)) (q (w 0x420ddc1bb0021 0x67c00841af835e 0x6ae0d58010833f 0x420d6c1ad0021) (w 0x213400841b98372 0x1c2642880108de3 0x42388c85d0021 0x2044008471790b2))))) (q (q (q (q (w 0x1c9e43080108e33 0x42395c8550021 0x240e140118f9a 0x3600681c28013) (w 0x148a007c00f0385 0xc9c29041c3864e 0x148e19385248a43 0x14820e1c52f0385)) (q (w 0x14bc29145218a5e 0x149632989868a47 0x1bb23a5c6511659 0x1544318887f15ba) (w 0x14744d88acf0a7a 0x1bb643b814f0bea 0x1bb42f787c10b2d 0x1bb60be87bd029e))) (q (q (w 0x120624584810e0d 0x1bb43aac6531101 0x271c06a886d067a 0x5f4587886f086a) (w 0x1bb63de833310ee 0x204c3accaeb0dad 0x1dae28984bd09ce 0x1e060be87bd0812)) (q (w 0x1e2e1f48063140d 0x13f4436839513ad 0x1ef40be842f0f02 0x1bb643886ed0eaa) (w 0x2df43728b9505dd 0x12e4103812f10d2 0x194c1cc859d09ba 0x10ac4e38b051102)))) (q (q (q (w 0xccc0be814f0dda 0x1efc31a46ed8f7a 0x5f43e08ac68f03 0x1bb40a785270b2e) (w 0x1d8e1c387628ddb 0x8ec0de857d0bb5 0x1e9e56e879f8b82 0x17ca3d4c1331795)) (q (w 0x2f043d5c6ed0a52 0x1ec619a8ac5066a 0x1ef600680090359 0x20cc28983c107d1) (w 0x10243b584fd10da 0xbe418c476b81aa 0x1f3641983ea8f8f 0x1bb4294876b0be9))) (q (q (w 0x1dae3d588710f62 0x12ac3d5c1331025 0x17d2408c4bd09ce 0x1762426c43501aa) (w 0x1d543b54851878e 0x21563d488688ed7 0x220443887b90cf6 0x1bb429485fb04e2)) (q (w 0x2164184864490b3 0x17f425e84e71026 0x144c3d8876b1102 0x139c5dc864490b3) (w 0x254c379485d897a 0x261e37e831a90c3 0x13f458789bd10d9 0x21743d689a31022))))))))) (q (q (q (q (q (q (q (q (w 0x102443883c110d2 0x2e742e848119102 0x1ec4408851290bb 0x1dae3b588590bfa) (w 0x1e84408ca610c55 0x1d543b5485992a6 0x26f626e85128ed7 0x1daa4e3c39315f1)) (q (w 0xad23b5c7b1137a 0x113458e47b18dc2 0x17d422785fa93af 0x2df43728854958b) (w 0xf9403283ac90ab 0x21544404ac787d6 0x21562fb827110e2 0x13f4587875310d9))) (q (q (w 0x114c438881310aa 0x144c26d84e5089a 0x170242ac76b066a 0x2c762ea85db0476) (w 0x21ec5a087751735 0xa641414b2d90f2 0x2d8e183867096b7 0x2da619f83390e01)) (q (w 0x2dbe17d86770635 0x2e063f8848f169d 0x174251dc4091475 0x24dc3da83fb141e) (w 0x2f340ca86470f9e 0x1ed625e85a30a32 0x12b450189870e89 0x21ec2ec825115d6)))) (q (q (q (w 0xf1c27388130f6a 0x14640ba8387097a 0x1bb443c88550a26 0x144c1e08ae48ddb) (w 0xc6a4c3c5190f6b 0x261c4364b919732 0x204a376c8550dda 0x8ec51449878e5a)) (q (w 0x2e7628e85fa9727 0xc725d0c66f0eb9 0x10244bd4ba390c2 0xc744a4862c92f7) (w 0x17642ea82510aa2 0x2ede33787289767 0x340078009140d 0x2f0620485f69773))) (q (q (w 0x3b40b94bc784e2 0x1bb637688809797 0x2e7613884091739 0x2e0a106c20d1359) (w 0x2e0e43c887b0b46 0x2e425e6c56b16a1 0x17542ed85a104a2 0x168c43d4bd98ad6)) (q (w 0x21762d1885c97b7 0x215437689bd10e1 0x162c02c838c8ddb 0x2f760a08812937b) (w 0x2f7e0978409096d 0x2f86083842f08f9 0x21b41aa83eb1066 0x2f8e4388b0f09fa))))) (q (q (q (q (w 0xfa425a84311065 0x11f25f2cb050726 0x2f9e503810906b6 0x2b6425a839b028e) (w 0x2f8c26e8be50856 0x1d543b588550dda 0x1dae5c286448ddb 0x1bf418c48559406)) (q (w 0x1ee437e8b8a97c7 0x21f42ff8a030c8a 0x139428c81750dda 0xcd443f84bd1102) (w 0x220425e88549717 0x2fa60b4847697cb 0x2fae2d183871679 0x204c25e84110eb1))) (q (q (w 0x2df42f186728eb3 0x2bac4338ba717ca 0x1d64437847701da 0x18d415d8813097a) (w 0x21c42728453089a 0x1bb443e833509b6 0x16842ec46739716 0x944575c6470eb3)) (q (w 0x2df44fe89df1717 0x2fb6574847697cb 0x136c2268673161e 0x9e44334673866a) (w 0x1ee437e831e97df 0x2fc61b083ea863f 0x12aa5f9c065000a 0x1ea632287a90bc6)))) (q (q (q (w 0x2df43d686e513de 0x2fd609982ff12a6 0x144a5fbc5e30c89 0x16842cb46738ce6) (w 0xc244d0864497f3 0x170a4d0c5ff0996 0x2ff62cf8bfb846e 0x66c49b4bff8b2e)) (q (w 0x300e3a788769803 0x2ab2602c0f508d1 0x1db2603c33f0672 0x19bc3b74c098e0e) (w 0x1c1c3bf4c0b8aca 0x303e1168c0d8b66 0x304635087690ac9 0xeb2609cba10a41))) (q (q (w 0x281a60ac3eb012e 0x32c5034c1780ca 0x1a460cc4770062 0x107c60dc4b5096e) (w 0x307e03f83ec983b 0x300a5f7cbef10d1 0x281a601c337067a 0x308625980611786)) (q (w 0x308e2d785ad1359 0x1732178c30905e1 0x2e4c2ea4c258b46 0x309e1bf84b49727) (w 0x1c8423783db0812 0x30a64d887c50dbe 0x1eba5ffc39f17fd 0x4cc3d44c2b8bfa)))))) (q (q (q (q (q (w 0x19dc2e947a98996 0xc6a617c31d185b 0x2a543134c2d985a 0x2fd65fa8868952b) (w 0x12a419b840908e5 0x106a619c3db1863 0x149c6014c35954e 0x1024233833d10ee)) (q (w 0xe1c5974c0382fa 0x12a41e8850a965f 0x1b7c4f7899708ce 0x30de4d88b7d0f8a) (w 0x15921a4c01d0691 0x30ee3138c3983da 0x2fbc2f64c3d92ae 0x31062088c36987f))) (q (q (w 0x1024621c10308ed 0x2cba623c5e7188b 0x14742f64c49988a 0x313620484a89897) (w 0x313e2cb837f0951 0x31460be85270812 0x1c341a44c5395ba 0x140c35483dd07b6)) (q (w 0x6143f84349892e 0x315e0c2831898ab 0x53c43e85ff170d 0x7a43144c598b42) (w 0x148262dc5610ba6 0xa342f486290aa6 0x1d6c62d81b50512 0x19142d785ad0e0e)))) (q (q (q (w 0x283c24b84910c82 0x2f143c9894713be 0x17fc4d88b7d1736 0xafc15a4c5d87ee) (w 0x2ab40da80bb0182 0x16bc1a081e103aa 0x17342e9871d0a7e 0x1abc3ad85530a46)) (q (w 0x12ac354870710ee 0x125c248838118a2 0x1b8456789ef141e 0x2df45cd8bc51662) (w 0x31641fb864b1362 0x317443e817d0812 0x21ac41884c310f6 0x317643f887910ea))) (q (q (w 0x24e262fc5a30c81 0x33c21c4c319862 0xd44630c47b08e6 0x22042ff8b8e98c7) (w 0x319643f8b7d13be 0x1904322822d0b65 0x16ce3be85b298cf 0xd443bec56d0a8d)) (q (w 0x318e1988c6298d3 0x280a635c9df171d 0xbc0ee4c6d8316 0x31965bb8c6498df) (w 0x149c638c3510a8d 0x17342a8855310ee 0x2e6c6248a0f10f2 0x40c23d4c7387ee))))) (q (q (q (q (w 0x18a263bc33718eb 0x7540da860b057e 0xd0429f85d303c2 0x21d443b871d0aa6) (w 0x26c44a38acf1062 0x31e643d8b9b141e 0x148c63c85270be1 0x1aa438386af0eb6)) (q (w 0x31cc2d085af0b5a 0x312443c8c5d065e 0x12841e7886b10ea 0x21f45088491092e) (w 0x21fc24d87f118ca 0x1abe440887b07ee 0x31a262ec32f0be1 0x30c20d4c738a4e))) (q (q (w 0x31e61bb85d48837 0x27bc629cc5318ea 0x312443c887d16fa 0x1abc5de849b0fe2) (w 0x1abe43f8c651422 0x53a5dec2310435 0x106c2544c4998e6 0xd6c4be441b942a)) (q (w 0x149c62e8c5098f7 0x1abc5e24c518942 0x31f618381b498bb 0x148c1e8853d0ab6) (w 0x1c1c392875b0836 0x182c30483ef065a 0x265c32086470a16 0x1f1456789ef13be)))) (q (q (q (w 0x21dc1b289b116fa 0x1604624814f1102 0x21f4418886b10ea 0x1fc220dc5a108b2) (w 0x10240c28c499886 0x106c43c8b2f1656 0x18b46298b128837 0x27bc43f85d50aa2)) (q (w 0x21f44d88b7d128e 0x1abc62e887b0836 0x2a52589c87f18ca 0xfcc1f78c350882) (w 0x265c256850b0186 0x2df43e2894713de 0x21e41c38b2f1362 0x21d422c841b1626))) (q (q (w 0x1abc632887f10d6 0x2dea20dcc5d10f6 0x13c1f04b138a4e 0x7c5568661095a) (w 0x1d6c291846d0a86 0x142c1f787071086 0x2b3c4f78721132e 0x26c45be87c50dbe)) (q (w 0xcf461b840b0826 0xd94589887718a7 0x21d42c0814f0662 0x319443e883110d6) (w 0x106c4378c370812 0x641f04c5d8d5e 0x2ccc63fc33f08da 0x142c02a83f307de))))))) (q (q (q (q (q (q (w 0x1c844cb84ad0b1a 0x1f1436f89ef151e 0x21e41c389b116fa 0x20c443a85a118ba) (w 0x1abc20d886f186e 0x314c293887698bb 0x5f419783650be2 0x20c443588750b02)) (q (w 0x102443e84a1079e 0xcf40e14c53986e 0x13c02a83e10b1e 0x210c3ad8c7f0cc2) (w 0x142c1f983ef0e0e 0x2a3c3908997095a 0x2df43e286df13de 0x314c43c83871362))) (q (q (w 0x30dc209840b18ba 0x21ac43a841b10de 0x106e3578c651062 0x106a357c5270b2d) (w 0xa44307441b96ee 0x7525bbc6270c5a 0x18b40f28015055e 0x15641ba83df0a82)) (q (w 0x21d4358832d07e6 0x564a38acf10d6 0x1564146870718f9 0x2ca4313864303da) (w 0x54392841d0bfe 0x21d42d0888109a2 0x277c4a3883110d6 0x10fc3e2872116fa)))) (q (q (q (w 0x1b7c233846d017e 0xf6a0f2c33d1362 0x19ba157c3b9076a 0xf7c1ed80530032) (w 0x22042ff8a9486eb 0xabc00a8725083a 0x11b421f80bf03ca 0x1b7c4a3872108ce)) (q (w 0x21fc19e89b10f8a 0x56508886f0836 0x6c40f6860f12ad 0x1da43cd8b770aca) (w 0x26c44a386a90e0e 0x2c4c4bd894c8363 0xcbc198856d163a 0x11b405f841c83cb))) (q (q (w 0x16241e8843f88ce 0x70c0f2814f10f2 0x7962d0887710fa 0x7942ff8c3b1651) (w 0x210c3b4875b0e46 0x220426686a90e0e 0x21ac43a83f307de 0x2844437841b10fe)) (q (w 0x251c36f80150b8a 0x7965be8a8f1362 0xdd2358c0f710cd 0xce4233846d082a) (w 0x13643a387490d82 0x1e5c2a88b768e93 0x21dc0e186b50a8e 0x5040b947978a3a))))) (q (q (q (q (w 0x10741ba872892f7 0x1ca6233846d017e 0x149c43c8c270b11 0x26c44a38409167e) (w 0x21f44388b7d151e 0x15b44a64a95866e 0xe2c2c44c27829e 0x1ac43378c2710f2)) (q (w 0x1d6c0e18a9508d2 0xce419f87070e16 0x21d443e8729066e 0x1b7c43b883110d6) (w 0x1c845be8a8f1362 0x190a61bc5a10f8a 0x30dc2ff8b290622 0x144444084d1099a))) (q (q (w 0x12f420d887f03ca 0x277c00a8a1110de 0x16843e2899716fa 0x309c2c4887883cb) (w 0x70c21f833707a2 0x1c1c421875b0e46 0x21dc435887507e6 0x1ca261bc87d0b42)) (q (w 0xc6a61dc3f30672 0x154412886270c7e 0x1bf428385d50bb2 0x314e4d889470c96) (w 0x30f64d889471879 0x3b40ba807f12f5 0x31760a084b892f7 0x21e41c586b10cdd)))) (q (q (q (w 0x25ec1ee837f0d5e 0x30f431d8a9508d2 0x204c19f8c530a22 0x1c8c26a81c3087e) (w 0x210c0d887690eb6 0x21d435487070e16 0x265c43b85c5097a 0x1c8461d887110fa)) (q (w 0x20c44d886df0f8a 0x2a5423441b190d6 0xf7419b897b0f2e 0xed415788130a22) (w 0x134426983bf0772 0x21dc25e88710362 0x1c844d889470dbe 0x30f20d8c7c5132e))) (q (q (w 0xf7a358c6a90ed2 0xce4288846d12f6 0x17fc40986b107e6 0x6c444084d509a2) (w 0x21c443f886b10ea 0x1714508886f0836 0x1c844d886df002a 0x560f287c5132e)) (q (w 0x5600a84cd1101 0xcb20d8caa7087d 0x1024392817d06ca 0x21ac43a8467087e) (w 0x10940be41e590fa 0x50425b4a95866a 0x189c61c862a954f 0x314e2048aa69873)))))) (q (q (q (q (q (w 0x30e635487691871 0x1662632c0cf140d 0xe942f3851d177a 0x50425b84b90812) (w 0x89c3214c7d8bae 0xa1c0da85af0ba2 0x1c1c3ad85210bd2 0x2ca462d86270abe)) (q (w 0x26c44a387930bfe 0x2e6c5078b7d13be 0x173431d862698b7 0x79419b894c98ff) (w 0x21d42c08c5b10fa 0x26c436f883110d6 0xc545944c8190ee 0x6d44c582149907))) (q (q (w 0x2cb42c5838b0442 0x168c2e88c830386 0x20c443a8c8110f2 0x283c5be89df151e) (w 0x154c3ad887b1736 0x157c36087070d76 0x133463f85510ac2 0x251c435887509a2)) (q (w 0x14445cd8a0f1362 0x21ec1fb87c5132e 0xefc18a85d0842b 0x21ac43a817f0e92) (w 0x1d221c5c3f71062 0x20c4435887502fe 0x262e0a18a068e93 0x25ec23485e312cd)))) (q (q (q (w 0x134c1da881307ba 0x21c41c589570e92 0x26c436f864b0dc2 0x14445cd8a0f0e42) (w 0x259e1fb87c5132e 0x43c15d812b0fe1 0xdec234862d01da 0x2cfc2a384090aa2)) (q (w 0x1ca429383371806 0x20c4435896710fa 0x1c844d889470dbe 0x1f144cb851102ea) (w 0x5410a887b07ee 0x106c43f886f1422 0x25ec2ef8468821f 0xed440983dd0b12))) (q (q (w 0x255c3a484d3077e 0x26c436f88710716 0x283c3908b7d151e 0x1f144cb85111736) (w 0x1d1c26c438b87ee 0x1e5c2c444d98d82 0x5fc26c83bf076a 0x17ca3a3c86b10ea)) (q (w 0xcdc3a347498812 0x21e41c58c3b0e52 0x20c44358877021e 0x2a3c4d889470dbe) (w 0x265c288872116fa 0x85443d83f70f8a 0x21fc4378a11002a 0x177c394410f8836))))) (q (q (q (q (w 0xcf44a8871d08ce 0x20c4435810f0a6e 0x2844437841b10fe 0x26c44a386df07ee) (w 0x5443d87c50e42 0x542248858802b 0x106200ac87f1422 0x43e2f485e7018a)) (q (w 0x8562158c7302f9 0x12d425b83a51831 0x16e41cc85968717 0xd6c569854c8833) (w 0x12dc1d28143140e 0x16e451b4747896a 0x281a3a3cc7d0e8e 0x12d425c842d028a))) (q (q (w 0x14b42a3835b0f2f 0xdac1ed837f0e8e 0x189c1b283f30aa2 0x21d42ee85ff0d62) (w 0x26c44a3879310d6 0x14dc2e287c50e42 0x12dc1cd8c188e8f 0x10ac10a8b37096a)) (q (w 0x21fc1e7874710fa 0x106c4388015097a 0x135440984cd09a2 0x190c115831a8e8f) (w 0x141c16681b5060e 0xe4242cc83110ea 0xe461ef83db00a6 0x216408785390a3e)))) (q (q (q (w 0x1c1c42187150e46 0x189c2ad85590d82 0x21ac43a8b290bfe 0x251c3c9864b0dfa) (w 0x1c845be89df1362 0x14e626684d10f8a 0x2a9a42cc3c50165 0x135440984bd0856)) (q (w 0xfdc29c86b092cf 0x1344435887507e6 0x21da358c5ff099a 0x116443f87470a72) (w 0x21c400a896710fa 0x320c2e845398836 0x21ec4a88c5b0b46 0x17fc35885110a72))) (q (q (w 0x1344266896710fa 0x21fc418886b10ea 0x5422c841b10e2 0x1f144cb89b1128e) (w 0x14e64408b9b141e 0xd241bf8c7b0f2d 0x1164435887510ee 0x12f424d87f10922)) (q (w 0x1ac62168a068693 0x1d1e1d2838b12fa 0x11ec3a381050f2d 0x147c43c8391066e) (w 0x1b0438a85030692 0x125c248886b10ea 0x21c425e849b0fe2 0x43c26a881309a2)))))))) (q (q (q (q (q (q (q (w 0x26c43e287930e42 0x13442ff88430e46 0x125c22c886b10ea 0xcdc23d41058922) (w 0x5408288808693 0x41643f85390836 0x21f229cc42b1835 0x12f400a8539020a)) (q (w 0x220200ac41b10e2 0x251c4ef899716aa 0x21fc4d88b7d0f8a 0x1dba082c01510de) (w 0xd9460847478ce2 0x2b54116828d03da 0x190432286270c56 0x21dc43f883110ea))) (q (q (w 0x25461cc8a948f2f 0x2534613856d0d5e 0xcdc30481e4946f 0x21fc2938a370f2e) (w 0x21dc43e886f10e2 0xa34338479790f6 0x189c0f6876f0b56 0x255c61e86410c8a)) (q (w 0x2df44ef89b1128e 0x1544168862c946f 0x16242d581b50baa 0x1c8c0e1843f07a2) (w 0x30dc38388430eb6 0x21e451b860b0c12 0x20c443588750f2e 0x21bc20d887f079e)))) (q (q (q (w 0x1b7c0828bc510f6 0x277c54789b1128e 0x142c1f783f316fa 0x1e5e00a87c5132e) (w 0x277c4ab83110c89 0x18240d84a3796fa 0x21d43cb833d146e 0x21bc20d887f10d6)) (q (w 0x26c436f8b2b020a 0x265c28583ef07e6 0x41644080150f8a 0x2f9a3cbcc6b0f45) (w 0x12d425b839b01a2 0x151423947a3966e 0x10ac10a87a316a2 0x2b2c0a284f2842b))) (q (q (w 0x2db41d2838b0f47 0x5f4197833108ee 0x17dc10a852915a7 0x17fc43e842b0be6) (w 0x2cac2808a370bfa 0x28de1a88472842b 0x2f1443d82151101 0x41400a887f079e)) (q (w 0x1432082c41b10e2 0x143210ac6451322 0x5f24c8c3191332 0x312256acb130662) (w 0x31ac5be4b3f8936 0x2f9e43e85ff16ab 0x1dfe383877f18cd 0xe9419783310f45))))) (q (q (q (q (w 0x2cfa3d1c42b02fa 0x284400a8be70856 0x21fc082841b10e2 0x4160f981dc802b) (w 0x17a408780c5176d 0x13430f81d30bce 0x281c433853d0a86 0x2e7c2398031066e)) (q (w 0x1244243883110d6 0x5600a8880821f 0x106e44085ff18bd 0x170a59fc1451595) (w 0x167c0a78237065e 0xa0a5cfc5270d5e 0x2440b94bb7853a 0x204c3e781010282))) (q (q (w 0x6140bf81870fe2 0xddc2a44be782ea 0xf042f84c038a9e 0x11ea60cc5270d5e) (w 0xd4c19a4c1b86b6 0x30f6379831c984f 0x10da624c0df01ad 0x2e5a62dc4b901a6)) (q (w 0xb442924b97802a 0x28340ee4c6784ca 0x31ce17d89fa98d7 0x313263dc18f0a31) (w 0x12f428b4c4d86fe 0x137c501864498fb 0x2df44ef8513097a 0x21da63fc8810bfe)))) (q (q (q (w 0x99418b4c81929a 0x182c3048c2305a2 0x2c4a641c6470c8a 0x1732642cb9f0962) (w 0x2d521f8c3f10b5a 0x21f42ff8b97097a 0x21ca643c88110fe 0x2ce2644c0150a32)) (q (w 0x204c5308c8b90c2 0x5d4440887f09be 0x544398b971912 0xcbc2b68b1c991b) (w 0x32340c784f0991f 0x321c3768331065e 0x544398b971912 0x2e5e20485ea802b))) (q (q (w 0x13542c88c5d1025 0x15ac5ec8bb50baa 0x39c5bf846e990f 0xcd429e8bb90bbe) (w 0x16e42a885770c86 0x17642ed85a10b76 0xc6c18c82510576 0x1b7c56789df0dfa)) (q (w 0xcf44d88b7d0c96 0xf3c17d8c8710ee 0x1e22073c01508b2 0x1e2625b84b90732) (w 0x5ca4f5c99713d5 0x143c03f84d517ba 0x26744cb80ed07be 0xcf45cd87c51852)))))) (q (q (q (q (q (w 0x2f765ca8c8696ff 0x13542338c531025 0xcf44d88b2b0dbe 0x30a45ee88769853) (w 0xf3c07387f10912 0x2b8a073c01508b2 0x32262ba8c878662 0x21f444080e7002a)) (q (w 0x13545f240e790d2 0x1fc4636818b1026 0x2f7443b8c290912 0x5422c8881079e) (w 0x321c00a4bdd90e6 0x540738bdd0aea 0x7ac2b340e790e6 0x179c31d85cd0ba2))) (q (q (w 0x2dfc25b85210812 0x62c0a086b50eda 0x1fc440988430e0e 0x11fc24284d509a2) (w 0x265c288850f0912 0x2e6c3e28793141e 0x39c43d83f71362 0x5430e886b10ea)) (q (w 0x21f4440858110e6 0x11bc4bd83e081cf 0x12dc25c840906fe 0x2f9c0bf8baf1026) (w 0x26c45cd86df133a 0x321c3c4497b867a 0x21dc2b58be7175e 0x31923c4c01512f6)))) (q (q (q (w 0xf7403f81730202 0x12dc25c837f074a 0x61440987f10282 0x2e6c4ce817502fe) (w 0x39c3c4887b07ee 0xaec18c40e790e6 0x17f43c4c635172a 0x121428783ef0efe)) (q (w 0x277c4cb86fd08fe 0x2df43e2864b1656 0x5443588750b8a 0x27ac3e2477f8b02) (w 0x1dfe3bf887b07ee 0x5fc40984e115c5 0x81c175497b8ad6 0x168413c859913d7))) (q (q (w 0x2e5433e886910ce 0xcd25eecb7d0dca 0x2f725f2c4e309c2 0x544bd8c298a56) (w 0x21f444084bd0efe 0x31962b88ae292f7 0x5fc40984e117ca 0x167c1e38bfa990f)) (q (w 0x1eec1bf8bfb8b2e 0x267464388770a56 0x1dfc4bd887b1736 0x21cc00a80e7097a) (w 0x17f431940e79102 0x1a8c35d82168c67 0x7a415e8221042f 0xbb418c831b00aa))))) (q (q (q (q (w 0x192c37286fd05d6 0x21a4433827916fa 0x21f44188875172a 0x306a35dc8810b02) (w 0x42423d477f8212 0x32361bb8ae292f7 0x11ec1cc83a516ae 0x40c1c584b9183a)) (q (w 0x6145f387f1175e 0xe2e00a83cf0d76 0x545ca8bd91851 0x256428746bb90fa) (w 0x1aec43d83f716af 0x21bc1c584bd1102 0x30a235dc87301ce 0xe2c25e86bb190e))) (q (q (w 0x5444080e710de 0x2bb2073c87310fa 0x1c4c421438b8ae2 0xcf41da86bb8722) (w 0x110c1fb87bb090a 0x39e07388708887 0x1524576c03318d5 0x159a5d7c56b0a8e)) (q (w 0x13342688be79812 0x143c28881eb06e2 0x283c4cb85cd0ba2 0x168c60ecb9b0f8a) (w 0x2ebc43d83f718d7 0x187443588750a6e 0x321e4408879002a 0x9e41768bdf0bd9)))) (q (q (q (w 0x2f7e5ca886910ce 0xdfc2f3863b0b11 0x50425b84b90812 0x2f7a648c4d51026) (w 0x26c45be87930dca 0x321c649c8770a3e 0x21f4440887910e2 0x321e073852d10e6)) (q (w 0xfdc43d8baf1925 0x32564408879002a 0x17840e283150565 0x2f7c2a4864310ce) (w 0x17342e88551172a 0x1e4c37289df141e 0x26c45be8b9b0db6 0x21e45efc87b0b46))) (q (q (w 0x32544408015175e 0x321c44088791926 0x14b4439887110fa 0xcc0ee4c8781ce) (w 0x2bb657685469927 0x324e2a48c930a8d 0x175c649826b0f9d 0x16842b58bd9030e)) (q (w 0x32565ca867d1706 0x325e1fb8bcd10f5 0x220425e8c950029 0x192c37e8788992b) (w 0x277c5ca86450bfa 0x1141be478996fa 0x40c5f283630aea 0x5cc3f888130f9e))))))) (q (q (q (q (q (w 0x5d40c2817f030e 0xeac00280650f12 0x4bc2048ad90976 0x2e0c43482ed0bda) (w 0x541e78b9517de 0x26c43c9851f097a 0x21e443b8b7d0dca 0x324a64ac881192a)) (q (w 0xd4423d4c99949a 0x327615d86349937 0x32546434c9f8632 0x21cc43e80e70a5a) (w 0x113c57140e790e2 0x1752643c56b0e66 0x16e42cb4c958b72 0x328e2ba83349943))) (q (q (w 0x167c2de80670435 0x116c2f340678b2e 0x32962b885468b7b 0x142a638c57118e1) (w 0x2b8a653c4cd08fe 0x15ac3998ca988a6 0x32b657084549957 0x12d2657c1fb1771)) (q (w 0x1ac42394c5b98b6 0x32c617d83188d63 0x12da659c1eb17cd 0xbec18d41438286) (w 0xbc0fa81dc996b 0x1aca2a5c47b0a96 0x18e20eac1d50cda 0x173443d454b8a96)))) (q (q (q (w 0x39a359c5510aea 0x2f744404cb78a26 0x319443e852b097a 0x32dc26d84dd0ce6) (w 0x32e600a80e710e2 0x27f42e5c5cb0c8d 0x5d44a987ad0612 0x32ec2d186b29977)) (q (w 0x2b8c644851910f6 0x204c25e888110f2 0x19cc4a9878309be 0x21c465b84db09ba) (w 0x39e65c801501ce 0x32de4d887930bcd 0x160429b8521187d 0x1c1c3ad8c29187f))) (q (q (w 0x26c459887930702 0x1214208886b10ea 0x39c2618c4108fe 0x30a6439888110fa) (w 0x6142f68c450fe1 0x2f745f787890a3a 0x130c43e89b10f26 0x2204439801501ce)) (q (w 0x1502614cc2910de 0xa9c30c4c418aa2 0x2ee416c8c549973 0x32fe118826c997b) (w 0x313c660c4bd0a25 0x15ac29587c50e86 0x19cc19985b915c6 0x104400a8c291912))))) (q (q (q (q (w 0x19ca661c0e710fa 0xdd2662c3310666 0x1c1c19c846f017a 0x752663c75b0eba) (w 0x78400f82b10712 0x11bc2a083db017a 0x17ac6638521067a 0x174c2e6863b0bce)) (q (w 0x131c26588130e5a 0x20c44358875097a 0x204a0eac3f10822 0x173428d872d1976) (w 0x254c3c185a1078e 0x1c1c3ad8c3e898f 0x1044435887507ea 0x11bc00c83de8a37))) (q (q (w 0x19a461186610672 0x174c2e6826504c2 0x181430380c10a36 0x165c28e85e70bda) (w 0xfc4418886b10ea 0x12a41bf84ab00ae 0x319433984c70822 0x2b3c3c981d50e86)) (q (w 0x1f143908ba51362 0x2b8c2a889530f06 0x2204661887b198a 0x39c2c08c29002a) (w 0xfd455644c790fa 0x2fe432085cd0c0a 0x11bc2a080bb003e 0x131c43b852b067a)))) (q (w 0x75425584a906fe 0x2e943a18acf0f26 0x26c43c187ad0e42 0x21ec2a889530f8a) (w 0x20c443a8cc315c6 0x30a466280150b02 0x39c43e84111102 0x3ab)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,1116963082640941102),(24,14430126215),(29,3122240455364105195389349438561857214248787978),(48,13892804747),(51,1058470171004977307),(115,8928800644110813356078),(130,11879637126),(135,4126125181804858057416418292803265232854786094),(161,990912328638898323),(167,1094505017351143470),(187,16616688732438838669006218255830958086),(190,1094503916161794094),(206,15100747921),(207,80273610948643),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,3813582614325309221811945441273082303073534018),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(225,194621209362531),(234,73148682632912143748030510),(235,10847144907794660253702),(236,10847144912192706764806),(237,1035945575932559435),(238,11275657350),(242,465545326332647454669417052266203812773934),(248,127243279689435022388150280),(262,145657470096019569166547312004427082432546),(266,2596457949339663019897467078934560),(267,2150183021712667094620374800023562),(268,10994736881380184383498),(269,11544125578),(270,15704883371),(279,126034501461787381667807244),(318,282280554095039643588122443794),(319,11289920815357093109778),(321,12081062034),(322,16241819827),(327,16617053857906804222971012032785301525),(330,126034796609696959604080660),(343,12322848430735546228806),(362,693282995252667918627511648273),(367,16644513944),(368,11806492698715896414225),(376,37783396497488936855379993),(399,14056995477908089077792),(406,14794739153262386675778),(418,12027664488512367419398),(419,12027736546106405347334),(420,14429634631),(442,67963555842068352477073370509482319890),(453,136904701452405),(454,12175256455500821782538),(455,12175328513094859710474),(456,6775141880085588885621298107613254),(504,111225898334040836526432333),(524,1085496717980950733),(525,940873119947746718981372477486),(526,12470512453668838203410),(543,6937420966373282454330931436748870),(545,30510106815683154811114206097345949617165221617730),(549,126034796753829742013726740),(554,1035946125889749192),(555,9003002017000365203609),(570,8154447287109140660374),(576,122408203798455938494070850),(594,6957436011155763432541146084761682),(620,2515266406971510306941989988876316),(630,123160135155868),(631,106389641527148872540094481),(656,194620672491619),(657,194621209395299),(658,1441220604195176496),(660,15705358563),(661,16242229475),(662,16242262243),(668,1094495670428688430),(677,9187523510829668032710),(690,13282160193960348811304),(691,13282196222757367775272),(692,13282196226605859799080),(729,14610325769466728251436),(730,2515288693821595292415957181939756),(731,13429788193594314162220),(734,111829918476946138467065927),(741,940873120095311652825176965169),(760,8707921672962785788108),(774,13724918087124272185396),(775,13724936101522781667380),(776,13724936103172250435636),(793,136904768422005),(805,28992077918),(816,14351864145614343323654),(817,3121521),(818,14499438098204019736582),(819,14647012050793696149510),(820,14315123789751604543522),(821,2312442300355490579888528234397714),(822,14942159955973048975366),(823,15089733908562725388294),(824,15089887040847405711394),(825,1013422079767216174),(826,13909421561056567459900),(827,3023169),(828,2810167),(829,3547451),(830,4722929492203003412526),(831,3318025),(833,3318031),(835,3481873),(836,3186967),(838,3449113),(839,3186971),(842,3318043),(843,3350811),(845,3416349),(846,3514653),(848,14499591230488700059682),(849,14647165183078376472610),(850,14794739135668052885538),(851,128452205509049651562856456),(852,14499591248083033849922),(853,990912324880752787),(854,3186983),(855,1094504467595583690),(856,8080642287065581535278),(857,911199133143398925241626001454),(858,3187043),(859,3186987),(860,3252585),(861,3724368744495445259213762556098501381221564482),(863,3350827),(864,14647165200672710262850),(865,2629935),(868,20335034462),(869,2744623),(870,3547439),(871,1396182408629731366),(872,963869287847886934),(873,3350835),(874,3285323),(875,4722789871818260496410),(877,3449143),(879,3449175),(880,3547447),(881,136905372827879),(882,3416379),(885,2842939),(886,133605763907630),(888,80273610948709),(894,3547457),(895,4722789854223926706202),(896,2028448957264014187361744988487686),(897,3318091),(898,3318099),(899,14942313105852063088706),(900,1035908187906162790),(901,15052993570294320398402),(904,1089951383434608754),(905,3187019),(907,1080944184179867760),(908,702641815480746012),(909,262466865186225991416331452422),(910,594280736814521845436060844078),(911,14020628948305098539068),(912,3514703),(913,3187027),(915,1116972981198831736),(916,31243321877580584061201579937868077580969868541986),(917,1053922586415644778),(920,1612413468148555846),(921,136905574195431),(922,279807093712985205293582057552),(925,2842945),(926,932356180050034721),(929,3514715),(931,13318999609771288756258),(932,134156727894099),(933,563003285842886688),(935,9150666051479267770566),(936,103670111835338168452448288),(937,127008023134415),(938,1056814),(940,16174678125),(943,279805884750263087619675389990),(944,123707474739368),(945,826976288808761382545797021775),(946,118211593977902),(949,4722929496601049923644),(952,3383659),(953,2973999),(954,3481963),(958,1085494518957547718),(959,15503908999),(960,136905573687442),(962,113809588076679),(963,316949224232551299505336025136),(964,75260355200495172412882976),(965,7637861867658526375982),(966,13208413754460270772294),(967,2535588437305695620888026249879581),(968,3416435),(969,3449203),(971,13909421561056567459886),(975,74962293214232306819629256),(977,601709891749733934015469150254),(978,11806492698166207709209),(979,9150670556728431050952),(980,517286693199637728055689100903967571271709),(981,702611573608661019),(983,316950433269073898775002185808),(984,1950089428668399638),(986,123708951339169),(989,100949475365906288218857546),(990,810746350761476242),(991,12416606354),(992,15101173963),(993,932323744457015329),(994,28723642462),(995,11806492700365767835677),(998,113812742225966),(1015,684627416971264024),(1032,13872528070710125068334),(1049,113809252540462),(1051,80273610948662),(1053,80273610948666),(1055,927821796849270862),(1057,14315123807345938333762),(1059,981864992377716826),(1061,1008886590141939808),(1062,73753441132045579415355603),(1064,132505983885488),(1066,47152829894467138863464494),(1068,7564079388915934544008),(1070,38690238422652149052342320),(1072,21542994014),(1074,98967590600828),(1178,133605361377478),(1179,9664602161),(1180,12322934001327489499206),(1181,196819561537603),(1182,196819561537571),(1183,3383655),(1184,31435871654537908059455526),(1185,9150621011627119288416),(1186,123709286867144),(1187,3449209),(1188,3088705),(1189,11806425166162566578193),(1190,1094503917638443206),(1191,3383599),(1192,8966176086145422131246),(1193,27717009502),(1194,11806492736654013743136),(1195,4722911482202540408888),(1196,23690477662),(1197,4722803383716452892704),(1198,3383611),(1199,3481959),(1200,1914086473058533414),(1201,4722911475605470642232),(1202,1058466873409683663),(1203,73450324183835653018722350),(1204,113812742267015),(1205,111225898279994891749154864),(1206,11142297321521979711530),(1207,2515288693821595256373964144181282),(1208,9039999100585275711690),(1209,1661854653933240334),(1210,11806492730052581908512),(1211,8855419025868775497821),(1212,1080949679992578107),(1213,14430027911),(1214,118210788794503),(1215,123159933796447),(1216,11142315338119512449038),(1217,1020099166546597750554042433568),(1218,8043712770668483002454),(1219,68010194429666616695701532),(1220,113813010866315),(1221,8080381054647694049326),(1222,118211795427475),(1223,37782437010074333683646490),(1224,316941969976585270537314828320),(1225,963850593868234838),(1226,124524082331787358871683128),(1227,3514721),(1228,2892097),(1229,97021019827457707991498784),(1230,3481935),(1231,3121473),(1232,316950433453550337361745018909),(1233,3383643),(1234,15033442400),(1235,119861129740383),(1236,80273610948732),(1237,86322065752122),(1238,2028448957264014187371642338213922),(1239,127008023109834),(1240,28186771550),(1241,119861129502799),(1242,1008926173097484383),(1243,3481903),(1244,1445681871819423758),(1245,8264798949191549976654),(1246,7343049349592778218679346689310795),(1247,8265105195616082903135),(1248,123159665295455),(1249,20771479611372406942638275606601916430),(1250,123159664386094),(1251,8486488679886425268424),(1252,123159933059167),(1253,3383607),(1254,4464634531777025081376),(1255,2629943),(1256,1445686270402805782),(1257,3383639),(1258,3088727),(1259,133605831188693),(1260,4722789847626051534862),(1261,136353803845689),(1262,1117015867252219958),(1263,3416445),(1264,136354475016249),(1265,29319919527920163138961440),(1266,123159664386106),(1267,1085494517682479240),(1268,1094504467595583658),(1269,1414224295265525810),(1270,3383631),(1271,3416411),(1272,1896072624640409638),(1273,9187528005075795230806),(1274,136355549806721),(1275,990912328639307915),(1276,10469482555),(1277,576512433376854048),(1278,563001633689305117),(1279,126454307012669),(1280,133051376877629),(1281,10469482542),(1282,13208413754460270542886),(1283,80273610948654),(1284,132506722082989),(1285,118211795402899),(1286,16174620839),(1287,3481969),(1288,1117010361842343982),(1289,1008926173768187997),(1290,12765709902292852490266),(1291,129206173802669),(1292,127007485706375),(1293,94905289007684416478355482),(1294,28714054462873773724016654),(1295,120410080493651),(1296,3383667),(1297,132503567728809),(1298,118211392684167),(1299,16644513965),(1300,101716705247376),(1301,539785080026943203427597344800),(1302,38690238436154699315347488),(1303,510078448904772661006981390391),(1304,1035947767102824487),(1305,255044362147287244147764895758),(1306,3121515),(1307,127008023134409),(1308,3039543),(1309,134156726853715),(1310,316950433453554850310979813432),(1311,28714165183877209697525786),(1312,29319956259256182507708430),(1313,123159933730911),(1314,1117012568180719711),(1315,2028404384168011861222355525255174),(1316,2170465435547780508135207559380998),(1317,78620316352528),(1318,136904701657257),(1319,11142315338119445266446),(1320,1117021357562339383),(1321,38687840053155602192662542),(1322,309513723986488409139785637902),(1323,14020628948305098670140),(1324,8265127718561686536288),(1325,123159932821562),(1326,136349642858551),(1327,136347495784491),(1328,8120639534),(1329,1089994268951330911),(1330,123159127515190),(1331,1117015866715603039),(1332,123159127752799),(1333,11544125583),(1334,14020592919508079575100),(1335,963853888912826423),(1336,13208332681418425950255),(1337,11622025295916046188604),(1338,31435871654542306642804758),(1339,129207784136843),(1340,1058466322848465038),(1341,129207784038539),(1342,38687840089188797795008534),(1343,1058469072097337439),(1344,11806492734450561318944),(1345,113643491664804369251631160),(1346,284754923200821343185275166746),(1347,13651108582383788974135),(1348,31133455732197912253710374),(1349,11585073225236054728730),(1350,13355929156954310008879),(1351,3416427),(1352,1400678314561585194),(1353,8265069166818728394847),(1354,8966176086145489240110),(1355,963858841211682832),(1356,1950091627960090666),(1357,16175136877),(1358,16175136817),(1359,1035951074228093023),(1360,1053965472737607775),(1361,1035951073422786655),(1362,9150593980132542062647),(1363,120960977617053),(1364,2028463814962558657141726528421898),(1365,927808051544481870),(1366,2028466290842674116885172300431366),(1367,16107307057),(1368,113643749955250747422998553),(1369,131951059410991),(1370,114852675792884724251983932),(1371,13392912726992163143740),(1372,13208990287230585815110),(1373,1062978718568890507),(1374,1843343),(1375,127007486189710),(1376,1040448076048334990),(1377,118211393167510),(1378,133605831123122),(1379,1053962173465329862),(1380,1013428127551553686),(1381,1094495120404332698),(1382,111225898334040836727767088),(1383,3449191),(1384,123709890977992),(1385,73450914520230093337018414),(1386,9150679564477508763694),(1387,118211393175753),(1388,120410617782426),(1389,123709756694731),(1390,1117025214578606280),(1391,968389382498336903),(1392,121510196510920),(1393,136905439903956),(1394,13893189793),(1395,113643749955257344492765209),(1396,1843351),(1397,114856844986737211151712316),(1398,1085495069049110695),(1399,16711614569),(1400,101716839432344),(1401,1121530463741853896),(1402,1914089222441615402),(1403,13893157015),(1404,1035945575932575944),(1405,119860592631862),(1406,981897978665754648),(1407,119861130412127),(1408,1053959974374162527),(1409,963883579619401744),(1410,117661569376302),(1411,1080981572138434655),(1412,15101296793),(1413,119861129502778),(1414,1035947775424774239),(1415,119861129502766),(1416,981902376712265752),(1417,9150679564477508780242),(1418,1080983771698561119),(1419,1053965471932301407),(1420,123159127515182),(1421,133605361377430),(1422,132506856521932),(1423,1094498968963555482),(1424,129207314800838),(1425,73450914533740883628056622),(1426,16712106153),(1427,38687692510729859577937942),(1428,38690238458685344117882936),(1429,4722803383716721393696),(1430,594281945740359474463745065006),(1431,38689574254288856049926223),(1432,563003285842837578),(1433,2028466291749516060052333485178886),(1434,1099011915513651410),(1435,8634067138824709456076),(1436,1441220603993653277),(1437,130307833176236),(1438,2596457946921700691196017059119164),(1439,8966104026352293486731),(1440,13356005721448725102666),(1441,109412682498185),(1442,109413823348873),(1443,136905372786864),(1444,4594123670858305032133095369521813458191400994),(1445,16174678121),(1446,16174096433),(1447,931027632500082307864784535577),(1448,132506856521949),(1449,23287824478),(1450,4722929496601049923630),(1451,4722803383716721328160),(1452,1040449725517127830),(1453,12685041810),(1454,900821639964467334),(1455,13893157009),(1456,13577380165530571079721),(1457,123617277192007761833295906),(1458,111225898279994892151955529),(1459,1950088878576943126),(1460,16617114724944771795730637837180223498),(1461,13893189777),(1462,118207634554926),(1463,13614273655873389068320),(1464,111225898279994892219064399),(1465,129206173646947),(1466,871548476862227118711013711904),(1467,7627107077052457967525339046019156),(1468,79171347136545),(1469,1117026313418997970),(1470,27918336094),(1471,20098089662701139241424085305997052912953979158560),(1472,7626978365441559741287195998535712),(1473,594281945740359472264587477038),(1474,25569525854),(1475,4722929496601989464156),(1476,594280736814521855331665641518),(1477,114856844770562777555632177),(1478,15200693646216236204092),(1479,14020102025498824769582),(1480,38690238400125902296317984),(1481,1085495065961701520),(1482,8389107758),(1483,1666447868389384242),(1484,11843386224800560807996),(1485,28455207006),(1486,133597307232307),(1487,8966198612941531070510),(1488,13097485548602093813766),(1489,576512433108418592),(1490,3514711),(1491,4722789852024635015190),(1492,968389382498762887),(1493,4722789853673566847002),(1494,15906644173),(1495,136905372786914),(1496,38690090862213657397018712),(1497,72846488071511477347352608),(1498,8560329705974331457736),(1499,16443138194),(1500,98967590600750),(1501,8744333220416416612398),(1502,11879669898),(1503,13893189703),(1504,134156727500883),(1505,13893189767),(1506,38689795628729639025442895),(1507,134156726722611),(1508,130307229122760),(1509,87971266150423),(1510,1121528814071767261),(1511,8671005660219421860040),(1512,5903647234054167822471),(1513,132506990256299),(1514,9187573055373639852232),(1515,13208954254035520340038),(1516,616566985867723449839307423776),(1517,1080932637361397806),(1518,581900127495866451802253393966),(1519,21925100603685791968605229656548212218848759627809),(1520,133605092802707),(1521,1950129011422593056),(1522,121510733349021),(1523,2434149150677748508063339809095720),(1524,14430126241),(1525,21270183513565901537836806884918157372),(1526,15101255890),(1527,7717937198),(1528,8486466158039527440518),(1529,8486466158039729242251),(1530,316950433232094833437697228829),(1531,940873120095320660024565923891),(1533,1080993118353596618),(1534,8855504637700056121546),(1535,8855495625552529318092),(1536,1013398437381414961),(1537,127008761258150),(1538,103366625961301253300871193),(1539,2028466291749552967052931537059858),(1540,13318999627365622546498),(1541,18611321846558736760168833117537255430),(1542,2271899778577775247328590166507564),(1543,2271899778577775247328590166507581),(1544,2271889873848535090615370251567138),(1545,262474119589653374185372729350),(1546,8634058125027982270662),(1547,914310998302703662),(1548,73450951463264434129682638),(1549,127008022642823),(1550,1427417853830132466774848172896250974435819552),(1551,113813011087375),(1552,8080624277616015327278),(1553,20771479616325677961960456857401491490),(1554,111225898334040836727963728),(1555,968390481809039495),(1556,73148683065276400143032366),(1557,606629309488258987400050212944),(1558,38689795660247137687830560),(1559,38689795660247137419395104),(1560,57495885674853603787220624468131569738),(1561,7018540731792951807262755962609738),(1562,2312442308819152052944432278290450),(1563,18180583259938991825845744911552994735391679976987941122179118),(1564,4192714342002547144192284552566689011404963906),(1565,31243321877581082602834589758426393108004337106978),(1566,1855553418979311648),(1568,1612416766616059942),(1569,14430126233),(1570,14429659219),(1571,13651558972585377947746),(1572,63475173277808086433841299),(1573,1666456664415027250),(1574,12766097270135124099163),(1575,856725842479827993193997885522),(1576,57494040027610030316928079015860461614),(1577,120960977182803),(1578,83569393647649),(1579,11806492721256757395481),(1580,4807512968334923929435509707472942),(1581,8929215044004330766538),(1582,120960977551517),(1583,114852675792886373922201692),(1584,1089990971021230278),(1585,1089998118048161993),(1586,1121529363626098889),(1587,11806479223655571611689),(1588,1085494518957662409),(1589,1427417853830132464298968094325490424637571104),(1590,88520954191918),(1591,11275657367),(1592,1121523315976626377),(1593,4722929484504072847392),(1594,14430027929),(1595,14429659207),(1596,132506990485703),(1597,1843357),(1598,15100805213),(1599,68010157603754456336023598),(1600,8966176093291911364654),(1601,4237577170420660731499775367793933014593404962),(1602,5030639293108927146997937920966702),(1603,1121529364297343187),(1604,136905439977673),(1605,4722929484503871389725),(1606,1121529362350940359),(1607,132506856513737),(1608,503678055072470561692792902130453353046062),(1609,127558852821160),(1610,132506923630797),(1611,616564870247957943609696313390),(1612,136904768807138),(1613,127008023060630),(1614,16712106041),(1615,11807037737630337302560),(1616,1085496717980836042),(1617,1121528814004502732),(1618,1121523315976511686),(1619,871548477895258300936702566480),(1620,1121531013631901917),(1621,1121529364297343197),(1622,8486497687635368706248),(1623,833264898989719598),(1624,11806492736649853075488),(1625,2434149150677748508063339809095729),(1626,11806492736649853009952),(1627,4722888963654916227154),(1628,134706416484541),(1630,75262458377060436096172065),(1631,97318256050320),(1632,1843293),(1634,123709353361454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2398169,get4 s2398169 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2398169 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf04263c52b0b2d 0x19cc289856b0b72 0x6543e7451b86ee 0x2dbc2e9463b87f6) (w 0x1cb40ca89368e5b 0x154444088690c76 0x146c43d851902ea 0x2b8c07384a118c2)) (q (w 0x540ea886f198a 0x177c3d741d59852 0x21ec59683f70b46 0x39c2618b2f070e) (w 0x1c0228dc87910fa 0xd0419d80550b52 0x147c29e858f0b12 0x285428d856b10ee))) (q (q (w 0x105c3a18acf151e 0x1f144d88b7d081e 0x20c44358875165e 0x21e41c3887d002a) (w 0x103e2a880e70986 0x16842d185d510f5 0x1eb431885fd0c82 0x130c43c801512a6)) (q (w 0x21cc440840f01ce 0x132c4c3440f83aa 0x177c320451b897a 0x1eb42e6851b165e) (w 0x21f44a98b2d0f06 0x168c20780e7070e 0x15ac0ea887910f6 0x331400a8ae30aa2)))) (q (q (q (w 0x21ba28dc881081e 0x2f5c19b833d18c2 0x2b3c54785890b42 0x147c4d88b7d165a) (w 0x1284440851b10ee 0x75443c838710fa 0x39e2078cc501ce 0x11e20eac2fb13c5)) (q (w 0x11ca207c17d06ee 0x1f3a23cc17d06ee 0x146e1fc85d904d2 0x11e22efc5271931) (w 0x25445cf44798856 0xbec5ec463b8ae2 0x27b44d18c30926f 0x16fe2df8bb892a3))) (q (q (w 0x261e306832b0acd 0x278e1e383c30969 0x21ec2f985a31855 0x115464b856b0a8a) (w 0x21e41e7855106ee 0x27b623984bd1102 0x1ca25b7c3f71849 0x2f143908ba5099a)) (q (w 0x2f5e1fb833d0f8a 0x17442688c3b1965 0x2dbc5eb8bc5194e 0x1e0c3a683f70b46) (w 0x1f145d2872112a6 0x2cdc4f185d497f3 0x30ae65387289853 0x130c3d68a9b0c81))))) (q (q (q (q (w 0x15ac39985fd12a6 0x130c00a8bc510f6 0x16846284c3190e6 0xfdc5b785cd10f2) (w 0x1f1443d87830e86 0xf3c2a8856b12a6 0x21cc26180e7002a 0xfcc1b483da9877)) (q (w 0x285421e80c3186a 0x21e41c38b2f0b52 0x17f432085a118a2 0x1eb439087430c62) (w 0x21ac43a89530f8a 0x5407385dd079e 0x30ec61888730986 0x14a43a48b2e86d3))) (q (q (w 0x2e9c433474990f2 0x103c13880ed1863 0x103e07382bb0bee 0x30fe5dc82d718a9) (w 0x8d4434815f0f55 0x30fc097859d142e 0x102425584a906fe 0x13a42d08175081e)) (q (w 0xcc4359850f10f2 0x15ec1fb8b6f065e 0x21cc26184a110f6 0x254c3c1874d10de) (w 0x22041b487c50e86 0x5459286350aa2 0x143c5e98c3e881f 0x167428e853d07a2)))) (q (q (q (w 0x1024254837f0b2e 0x15d43a4817d029e 0x39c31a8b25081e 0x1d3443984c3002a) (w 0x2b3c3e2874312a6 0x22041b488771362 0xc4c287440f8aa2 0x313a2bdc3f70ba6)) (q (w 0x1d260be84090bde 0x21e4597840908a9 0x15ec43d85750e92 0x17f432086450b42) (w 0x5407383cf081e 0x1d3443788730986 0x1d0c4a987ad0f06 0x22042a883690f8a))) (q (q (w 0x103e2fe8b8e86d3 0x1eb41b487ab8c62 0x2204261801512a6 0xe04383436990e6) (w 0x119c254848508fe 0x148c2f9875b0812 0x21a628e85dd0b02 0xfbc027801b0e01)) (q (w 0xf84205841307e6 0xe1c5978763142a 0x1f143a187210986 0x15d43a44b8f867a) (w 0x1d242bd887a8e93 0x17f432086450b42 0x15045c7887910d2 0x1d0c567833d0a7a)))))) (q (q (q (q (q (w 0x1d343c187ad174a 0x254c3e289b110ee 0x21ac43a85511876 0x130c00a80e71062) (w 0x18c400a457b90e6 0x254c3d6857b081e 0x22041b488730986 0x14e423c89ec86d3)) (q (w 0x10ac569440f8856 0x11e6073836910e2 0x14a42fd82711861 0x21e42d1887b179a) (w 0x17f415d864108f2 0x3b420786310c72 0x5429c842b08ee 0xda4438888110e6))) (q (q (w 0x103e4a987ad01ce 0x2a5419e87310831 0x15442b5857510ee 0xcf431d887688f3) (w 0x121436087150722 0xfdc5e283f1194e 0x21d42c0847910f6 0x2204439801510d6)) (q (w 0x1d34073836910e2 0x1f1439089530f06 0x103c43789b1159e 0x142418c457b8aa2) (w 0x3dc33883750606 0x87c38588670396 0x2ee4242847f0762 0xa5c233846f066a)))) (q (q (q (w 0x17d415d8409084a 0x21ac43a86350be6 0x220443980151062 0xcf4073836910e2) (w 0x160c28d83da86eb 0x18543208bb90b42 0x14f42a083750bfa 0x15d443b8529067a)) (q (w 0x2dbc43d856b0aee 0x542a8857b10f2 0x1bcc440887301ce 0x1c844a987ad0f06) (w 0x26c456787c5174a 0x3202207c40f10de 0x1eaa28dc337067a 0x544a987ad081e))) (q (q (w 0x110c5eb440f9102 0x2dbc43c863b10ee 0x20c443588750b8a 0x1e0c44088730bba) (w 0x21bc3e2872112a6 0x5420784bd0a72 0x1544073836910e2 0x190c6368b7e8887)) (q (w 0x122428285830fe2 0x20c4435872907b6 0x21e426687ad0bba 0x21cc44085fd0a7a) (w 0x154419e854106ea 0x26c456784790a52 0x21bc2bb856b10ee 0x2e9420784bd0a72))))) (q (q (q (q (w 0x254c37987c50e42 0x15d4073836910e2 0xdd600a844310f6 0xdd41f985030361) (w 0x21ec2b58877067a 0x177443588750886 0x134426687c5174a 0x14e443788731102)) (q (w 0x21c400a840f097a 0x1b020d8c0e706d2 0xe440f28715090a 0x21ac43a85810a36) (w 0xc0c33843758bba 0x18c42fe8643044e 0xdc42e8870b03d6 0x21e45b785a317f2))) (q (q (w 0x21ac43a83f706ea 0x1e0c2ee861d1062 0x2e9439089530f5a 0x220426884cd0f8a) (w 0x12f429c886f10e6 0xda44388015081e 0x792221c1b101ce 0x177428d83750a06)) (q (w 0x324c2f78c2886eb 0xcf465e8877037a 0x20c44358c2b0a22 0x185443885dd079e) (w 0xadc07b827e88f3 0xc0c33881e10566 0x87c18e831905f6 0x1fc436982d91772)))) (q (q (q (w 0x121424485050e16 0x21ac43a886708f2 0x1d3437985dd1062 0x18544d886db12a6) (w 0x21ec31c82bb0c62 0x21bc0d883750886 0x133426884bd0a72 0x1f143908ba51102)) (q (w 0xda400a8871081e 0x175213fc0e710e6 0x1c9421f833d186e 0x9fc1f98503065a) (w 0x21bc0d8844310f6 0x12f426684d10a72 0x2df42078ba5151e 0x177443588750f8a))) (q (q (w 0xda4438888110e6 0x16ec65741b181ce 0x13c213fc5d50bb6 0xcb628985191802) (w 0x174a1b4c84d0be5 0x12844a98783065a 0x1bb42a8832f198a 0x204a196c0e70362)) (q (w 0x5d426f83759916 0xcb443885190a26 0x6c431a82bb1102 0x66c278432d802a) (w 0xdd2207c5130a32 0x1f3c28c81750336 0x18d415d832d07f6 0xcb600a81b11102))))))) (q (q (q (q (q (q (w 0xf3c23985ef0be1 0x12841968377065e 0xdd607381b10dda 0x11bc25580bb0cd9) (w 0x6c2918b330eb6 0xf7c2a0853d0712 0x2e943a18acf07b6 0xcf43e289b10e42)) (q (w 0x168c43c837510de 0x21d43d785a10b5a 0xd942ee883110d6 0x15c443b85511102) (w 0x5407381b10dda 0x1f3a1bac32d0bfa 0x12841ba83fb081e 0x6c4376832f198a))) (q (q (w 0x137c42a437581ce 0x17f41ba88710a26 0xcb60d88881065a 0x22021bac52718e1) (w 0xcb431885fd16aa 0x9fc58e432d802a 0x15d431886390c2a 0x1bb4197832d10f6)) (q (w 0x330400a81b101ce 0x1ad433440158362 0xdfc5df40e78a46 0xcb617f87a88363) (w 0x6c623381b10951 0x316a207c9d31346 0x110e5ff8bfb0666 0x2be41f2856b0a8a)))) (q (q (q (w 0x16e419a4479873e 0x10240b784ba8a37 0x14343a689d308ce 0xf941f483370f86) (w 0x151a29cc01510da 0x164554457b86aa 0x2e943a181b08c77 0x6c600a886d0f8a)) (q (w 0xe5419a46d38822 0x1c3c19483468e53 0x15c05d866f0e36 0x119c25484ab0042) (w 0x10243b2471b88d2 0xdfc1d184a90e63 0x1d9611b821a8e93 0xdfc1d187311661))) (q (q (w 0x147c29e47318e7a 0x26bc3d4c33710ee 0x1ea423947ab87ca 0x2cc43d4c4090ea6) (w 0x1e223d7c7ab06fe 0x21b43d788790e62 0x26c45678551002a 0x2bdc23d473190fa)) (q (w 0x11ea3d7c3550f13 0x11da426c35712d2 0x1cc44404855820e 0x168c5ee88788e63) (w 0x1d4c29585d510f6 0x2b8c227801510da 0x254c3d686410b42 0x1cc431885fd10fa))))) (q (q (q (q (w 0x1ea425447319102 0x153a3d4c7ab06fe 0x15ec2b9847b18de 0x1cc4439486986aa) (w 0x24c0478a068e63 0x210c389838e92d3 0xecc39e850e93db 0x21ac43a858113da)) (q (w 0x2aa602b837f10da 0x2ec33080f910cd 0x21ac1f2833708de 0x2b4e00a886d1062) (w 0x15442b58c2510f5 0x2b4c4214b559932 0x21d45548879070a 0x11fc242801510d6))) (q (q (w 0x1b4c5d289530e9a 0x12a4255805706fe 0x21f420887c50e86 0x2aa61bf873c870b) (w 0xfaa569c37f16d5 0xe144374b6b8f86 0xfb21c2c8730e62 0x54436839f02e2)) (q (w 0x1cc429688688e63 0x21b4437835508f6 0x113c4b24731802a 0x11e43188ae308a6) (w 0x11e61cf83e5069a 0x21b2434c4891809 0x1cc422c801508f2 0x19c223cc38510e2)))) (q (q (q (w 0x89c3038b7f84ca 0xff42e786410e16 0x15ac43d8b830b46 0x121423f8c990aa2) (w 0x1eb4418886b10ea 0x21e44a9878316aa 0x168c18985ce96ab 0x15442b5887b1706)) (q (w 0x1e0c5aa8b2b1932 0x25a25aac87912a6 0xfa462d84b5084e 0x14b45aa8880971f) (w 0x21f4439873108f2 0xfa223cc38510e2 0x165c2cf823714d6 0x2c745ed4731873e))) (q (q (w 0x2b8c2fe83330c82 0x29ae44088790c62 0x14f41d083370d61 0x1ac6426851f0f56) (w 0x21e4358855114d5 0x26c43d68acf10fa 0x21b4437873112a6 0x32323d5c871002a)) (q (w 0xe7c57c83e50662 0x2cac31e85bc96ab 0x176412887c30636 0xdfc59685890b42) (w 0x14f419b83e507d6 0x21b44408a6b0aa2 0x1eb4379851f002a 0x26c43c98acf12a6)))))) (q (q (q (q (q (w 0x21f443c8b7d151e 0x14ac3d5845916aa 0x54436887110ee 0xe16439838508f2) (w 0x26bc4268c1707d5 0x1d4c216847986aa 0x110e1cf84428b7b 0x12e23d5ca031721)) (q (w 0x841a34a0397ca 0x11ea535c46908ce 0x1d4c1aa8479019e 0x21bc50886d288f3) (w 0xe1443984790da7 0x2d5643e801510da 0x21c238dc4110e35 0x31644404b5596aa))) (q (q (w 0x21b41f285970696 0x544368749002a 0x11ea3a4c7c50e86 0x1d243694bbf96da) (w 0x21fc4398b550a56 0x1b4e438887d070a 0x1d26198834b18c1 0x2d561d189890b3d)) (q (w 0x14ac1a58c590b2d 0x21b41cf85bd07ca 0x2f4e440887f002a 0x21ba5ebc34d07c9) (w 0xe7c50885398a72 0x21cc1c2801510da 0x1b4e369838517a6 0x2f4e00a847910d9)))) (q (q (q (w 0x30825edc3951941 0xe7c4b284b901a6 0xfac01581dc97bb 0xd542a78bf983f2) (w 0x1b4c2968c018af6 0x1aa2602c01510da 0x189c1d686010762 0xd1c2a880650e1a)) (q (w 0xd9c010854707d6 0x1b7c2338469066e 0x14dc1bf84a90e7e 0x1cf4208840f0f42) (w 0x103c3a6850d0a16 0x54436886b10ea 0x14e41b3c8710822 0x14e643e852d10de))) (q (q (w 0x1cfe2a78bf90a8d 0x21ec4a987ad0835 0x1e5c313441b90f2 0x220458e85ff0aa2) (w 0x2fe60a384b68f2f 0x14e41c987970835 0x21bc1b3801510da 0x19121b3c87d0a5a)) (q (w 0x28441b3441b8bfe 0xe1443f8873180a 0x1c341a243678da6 0x180429f86a90046) (w 0x2e242a9840307fa 0x21ac43a887b0e3a 0x26c45678877002a 0x2db4204847c8047))))) (q (q (q (q (w 0xfac1bf80650952 0x2aa42c4453987ca 0x1e5e1a58add0b42 0x2cac28580230a72) (w 0x1d3428f801510da 0x2a3c3e2874312a6 0x116443f887716fa 0x1ea430f8c469553)) (q (w 0x21c4554849b0fe2 0x1d0c28f801510da 0x26c43c98acf0f8a 0x1ea643e887f10ee) (w 0x2aa61f283a1177d 0x2cac28580230f2e 0x1d3428f801510da 0x21dc5be8a8f12a6))) (q (q (w 0x1ac2011c45910fe 0x43c20485e70c3e 0x21b43d484a10046 0x1e4c567851f002a) (w 0x21f443f88771362 0x173c110858a8047 0x1c1c0f181b50b4e 0x1804301862d0a7e)) (q (w 0x2e242a9840307fa 0x20c4435887510f6 0x254c3d087830a3e 0x2df454789b1159e) (w 0x164380410f90ee 0x16842c4858b0766 0x7c2a885590baa 0x11b429e840d082a)))) (q (q (q (w 0x2dac19b854308ce 0x2844595850b021e 0x21ac43a802310de 0x147c00a886d1062) (w 0x1f145d289530e9a 0x2df454789b1159e 0x21f443c887f10ee 0x166354870c8047)) (q (w 0x21cc36983670045 0x9845bf4023870a 0x156c0e5853e821f 0x9f6143827c84c3) (w 0x2cc44b4837f07d1 0xd2c0be8409085e 0xd2c0be43678a72 0x21c4554842b070b))) (q (q (w 0x8c3e2874306ce 0x1f3c00a886d1102 0x21cc4ac850b080e 0x10a419a453990f6) (w 0xd34503855982fa 0x15644b4460186b2 0x18044a683eb0ae2 0x149c5cf8b55072a)) (q (w 0x171c19b853c8ab3 0x148c3e1867d07d6 0x6c420587070eb6 0x16042ee886b10ea) (w 0xff4286801510da 0x26c4567850b0806 0x21c41cf873c8cfb 0x220429c886f0cfa)))))))) (q (q (q (q (q (q (q (w 0x1f3c2ac88770a1a 0x2564285887b080e 0x54436802310e6 0x2d0451d84a88a73) (w 0x1dbc3ce89868ab3 0x17440f582270ce2 0x183233ec2930b9a 0x2e0a358c7070f36)) (q (w 0xcdc5af46d3972a 0x220429c86d28e7b 0x1514318453990fe 0x2b5420481b08da7) (w 0x2b4c2ac479790de 0x190420385fd0f9e 0x1eb43a18a8f0a16 0x254c3e28b7d0e9a))) (q (q (w 0x21ec3cb88790b46 0x156600a886d1102 0x2cb23cbc39f173d 0x1ad438981c3137a) (w 0xff420186091086 0x1eb4547850b0c82 0x168c4a98b7d0e9a 0x1564438879710f2)) (q (w 0x21ac43a853717a6 0x21ec2ee801510da 0x8c29c88810c3a 0xc445c1455990e6) (w 0x18b420387cf06ce 0x1d343d087430a16 0x21b43a589530f8a 0x21ec43b8553002a)))) (q (q (q (w 0x1e8c4c584f28e27 0x2ea425d832f0662 0x10ac1cf817d12ca 0x17cc2fe8b8889e7) (w 0x21c421584f30a52 0x220400a886d0e26 0x156443980230a72 0x191c11385ce8e27)) (q (w 0x1c1c0f18c23036a 0x14741fe84030a7e 0x2b3c2f9850b0c5a 0x1d343c187a10f5a) (w 0x102420585fd0c16 0x6c45c489531362 0x154c418886b10ea 0x7920d8c87b10ee))) (q (q (w 0x142c1fe83e5066e 0x1f14304874d174a 0xe7c43d8b8912a6 0x79600a886d10e2) (w 0x7923d1c43112d1 0x7a433841e58bba 0x1c2c2e7862d044e 0x1e0c3d083fd0806)) (q (w 0x2e0c39a860b0c12 0x21e42d18b8912a6 0x1c4c43781b103ca 0x22042ac88770aa6) (w 0x21cc418886b10ea 0x6c629c887b0046 0x7963e287430959 0x19f414983fd0d61))))) (q (q (q (q (w 0x102459845398c82 0x18044a6857102fa 0xdfc1ca83a310e2 0x15664408b9f0f2e) (w 0x2d0233ec07f07d1 0x1eb429c4713937a 0x168c5c189530f06 0x21ac43a855910f2)) (q (w 0x14dc43d85dd1062 0x11e4437847f090a 0x54436887f1102 0x156615d82b28a73) (w 0x1cd614984450d61 0x281c3cbc3a307d1 0x21343e787a992d2 0x184c2f94987880e))) (q (q (w 0x19024dec4211317 0x11ca39ac6470e6a 0xd9c5bc4385870a 0xe1421789870a1e) (w 0x13cc43887c50e86 0x21cc00a886d10de 0xd9e440887b0046 0xe7c4c3cb3110e1)) (q (w 0xcdc22d83e506fe 0x171c3ad85230a7a 0x21d41fe87350e0e 0x11fc242858110d6) (w 0xfac1a787a88b8f 0x2f5421a47a992d2 0x5443687a902fa 0x3f40924a3b8942)))) (q (q (q (w 0x204c569c0df1553 0x1f3c0ba804502fe 0x76c5984ad5830e 0x28ec56a817d0812) (w 0x5443681870f9e 0xe7c4b483e883b7 0x10c456a817c9477 0x1f3c0ed88711476)) (q (w 0x2b3c2e3850f030e 0x17744a989b10f5a 0x21b443b887f10f6 0x12243f88459002a) (w 0x220429c895906ce 0x76e43980230362 0x1e642ab82270d49 0xff430685cd0ba2))) (q (q (w 0x190439a84450526 0x2e0c3c187ad16ca 0x76c43c85a312a6 0x21d4440853910ee) (w 0x1774439883110d6 0x76e0d8887b0046 0x126c3f8835518e9 0x54436861d1422)) (q (w 0x121c4ac83668a73 0xd9e43981b103b6 0x1e0c2e683fd1691 0xd9c43c85a312a6) (w 0x20c443588751102 0x14e443b8553092e 0x76c43d88730362 0x76e1ca83e88363)))))) (q (q (q (q (q (w 0xd9e3d48969066a 0x15ea29cc3c30ba9 0x15ac39987530bde 0xcd42ba8b1c8b8f) (w 0x1674426878a8b9b 0x1e2e1c2842f029e 0x268c254837f15ae 0x1f3c0c3850d0e9a)) (q (w 0x1024210842f06ce 0x21cc279838510e2 0x13ce217847686cf 0x20c6047896916da) (w 0xe5c5b684f3140d 0x1734418c83107d2 0x21340c389bd0f9e 0x171c1b385291656))) (q (q (w 0x21b40d8802310e6 0x15ac2ef4367802a 0x25a61978bce92b3 0x18c431c861504fd) (w 0xfac3e1850c84ff 0x119c20783370e9a 0x1024438886f094a 0x9fc2ba817d152a)) (q (w 0x54436895912d2 0x18540fd85be881f 0x18e42ea85db163a 0xda2252c56b0e66) (w 0xccc4e38b950e3e 0x10942f945bf865e 0x184c57c8bf3075a 0x1eb42df85cd0662)))) (q (q (q (w 0x1296252852912a6 0x220400a886d081e 0x6c4011887306ce 0x15d41d1878a86cf) (w 0x10bc426827f140e 0x10ac4c3440f870a 0x14f423b85830812 0xf941f4833702e2)) (q (w 0x2e421e8c348b07 0xe5c4388a070952 0x15442c1837f0726 0xdb439a85a10baa) (w 0x177443588750a1e 0x1eb43a6884d08b2 0x2b3c3e2874312a6 0x21e42e388771362))) (q (q (w 0x54436887f081e 0x20c43e745838762 0x21b44268583030e 0x26f42e64583802a) (w 0x103c29488810b06 0x54436887f0b8e 0x1bf45ca8316881f 0x12a431a87450576)) (q (w 0x21c4309837f04a2 0xcd457c84090bb2 0x15d40be814f152a 0x21b44ac896904fe) (w 0x103c44084a5002a 0xd9c00a886d10fe 0x6c443f802310e6 0x103e0fd85da86cf))))) (q (q (q (q (w 0x153a252c52913ad 0x26ba2c1ca070056 0x5f22dfc355182a 0x1e2c1ca83350842) (w 0xfac60b83e48b8f 0x171c3c5c34b109a 0x2b721c2c385085e 0x21b423c861d1776)) (q (w 0xf0c3cf4479802a 0x11e623c88808b8f 0xcbc1a58935158d 0x54436838508f2) (w 0x10a42c183ea870b 0x2f6c5aa83350c02 0x53c56e817d0a4e 0x53e30e801510da))) (q (q (w 0x1d5c37e89551101 0x19d4408417d8a1a 0x14e629c8b1c88f3 0x11e42fe85f30a8a) (w 0x22043e183e9172a 0x154454e831688f3 0x1e84530862d172a 0x119c39b89d30dfa)) (q (w 0x2d7c19b84790812 0x21b459581870f9e 0x1874508886f002a 0x2b7223cc881029e) (w 0x21b423c8af90b8e 0x53e0a7861d002a 0xe1430e8a1102f9 0x2ee40708aa882fb)))) (q (q (q (w 0x31e42ed85bb04d6 0x5d43d48b6b06ee 0x1f3c0c287f1008a 0x1e8c56340e1830e) (w 0x14a41bb8b7b07d6 0x1144f380e1163a 0x61c0c287cf0fe2 0x53c0be8331065e)) (q (w 0x6c40118873070a 0xd9c30e801510da 0x3861e08ae08047 0x1d344e989a30e35) (w 0x1c1c3cd414f8a1a 0x6c613885f482fb 0x283c2c58b650c75 0x2df45cd8b2d151e))) (q (q (w 0x5443588750a3e 0xd9e43c887b0b46 0x1444313836f1871 0x12da1c2c74d0f42) (w 0x15ac6494479884e 0x13bc2438c1c8b07 0x168c4a9874d080e 0x21ac43a887b06ce)) (q (w 0x1e2c19a436790f2 0xe4c25b841f085a 0x135440981410972 0x21c400a886d097a) (w 0x21cc01188810986 0x6345e5846889df 0x1f143e78ba5012a 0x50400a886d06ce))))))) (q (q (q (q (q (q (w 0x2fbc2f5436790e2 0x21fc2ff83851442 0x21ac43a8537175e 0x21bc1b385c50a5a) (w 0xe7c25b840909de 0x21c425e81410972 0x204c43e801510da 0x130c26684d109aa)) (q (w 0xd9e43988810046 0x2df454787911921 0x12e41cf88790a3e 0x12f426a88130282) (w 0x21cc01184c310e2 0x21ea1c2c01510da 0x121c5088baf18d6 0xe1443b83670a06))) (q (q (w 0x21e429684ef10de 0x21f40a084b9073e 0x204c25e886b10ea 0x2204261887109aa) (w 0x5443688730046 0x130c438896706cf 0x13be43980231102 0x1f322e3c4310285)) (q (w 0x2e946298467066e 0x171c277886f0f8a 0x204c00a886d06ce 0x2204261887109aa) (w 0x180601184bd10e6 0x168c3c186b306f9 0x21ec1a7804112a6 0x21e450385cd066a)))) (q (q (q (w 0xe7c1d08393084a 0x21b444084b9096e 0x12243f88141002a 0x171c30085031422) (w 0x204c1b384ef10de 0x220426184d510e2 0x10601184bd10e6 0xd5423d80cf0ea5)) (q (w 0x15cc16c863886cf 0x140e1a68ca489df 0x11da300c1471065 0xfaa31dc34b15ee) (w 0x141c5ef4675869e 0x21c425e8bdd10f2 0x21cc02080230986 0x50a359c01510da))) (q (q (w 0xe4c5038335084e 0xd643e78b8f0742 0x14b42de873f030e 0x14b43598c8f17ba) (w 0x135440984bd17ba 0x220426188710082 0x5443688730046 0xe1443b404190fa)) (q (w 0x106440887d0082 0xd3c19a8425154d 0xfac1d08393140e 0x1042e3883307d2) (w 0x204c00a886d097a 0x2204261887109aa 0x11a2011c8730046 0x1b842ac40418822))))) (q (q (q (q (w 0xd3e09e81728287 0x14621c2c3a1140d 0x17fc4e645598336 0x1ace1a58be08b7b) (w 0x8a38dc9531329 0x1cfe011818f0a32 0x220443884cb17e9 0xbba3c5c73f1026)) (q (w 0x31fc43f479f8dd6 0xf940b384748f47 0x54436834b07d6 0x11d601184dd0ce6) (w 0x110c3d4c3091705 0x177439f88130a56 0x14642898475097a 0x1e2c011801510da))) (q (q (w 0x31943d144439102 0x137433985dd0886 0x8c3c58cc50a26 0x1e8e2ee8c888887) (w 0x64c37e89471701 0x168432087b90f66 0x5d41cf83e518f2 0x116c31347c38bfe)) (q (w 0x1e4c4a3853d0bce 0x154428f89b1159e 0x21e46478b5110ee 0x1e8c43f85ff0f86) (w 0x19cc221847510de 0x146428984bd09ba 0x5443680230f16 0x5ac1f544439102)))) (q (q (q (w 0x331427885128ce7 0x21f4376832f0e7e 0x11d43c5c0230886 0x11d601185130a32) (w 0x18c42f786010975 0x2ffc1f283e906ee 0x1bb43c5832f073e 0x21f400a886d0046)) (q (w 0x204c44087a90886 0x8c28984bd0e7e 0x1474591871c8c03 0x1bb41978c8517fe) (w 0x144c221887d0f16 0x8c00a886d198a 0x180443f847510de 0x1cfc40988810f52))) (q (q (w 0x11d60118513097a 0xcbc2ba827f0b99 0x168412887aa84ff 0xf941bb8c790bb6) (w 0x2dea300c1751102 0xe7c2588c8f0a52 0x1cfc23a827f0c02 0x110c43e878b0dda)) (q (w 0x331428984bd0a32 0x56011801510da 0x19ca011c42b0c75 0xd34339427f86ee) (w 0x563aa80148887 0xada23ac67b05dd 0x182461146018dc2 0x4cc255463b8c16)))))) (q (q (q (q (q (w 0x1c76293874e8ce7 0x6a239fc9e10c51 0x8623aac02f019e 0x7523c5c6690d6e) (w 0x111c14741d58986 0x5440f48229077a 0x4f441b415382a6 0x11f41f184ba8453)) (q (w 0xb4c44c428f885a 0x111e08187f2877b 0x1ea6261899b1969 0x22644ee849b088d) (w 0x149c2cf44478a02 0x1f0e43085248f57 0xfb23e6c2ff0c8d 0x12ce56f83570966))) (q (q (w 0x1f3e2af85611845 0x2b32114c13f0451 0xb4c4c846778cee 0xc0c18c48118936) (w 0xa443224813859a 0x19a2418c3030632 0xcd243ac25304ae 0x144c43bc4e709ca)) (q (w 0x16de1dd85b690f3 0x21ee17a82cb0631 0x255612982570369 0x2d0c5a282050c71) (w 0x3c006883692cf 0x416015810492d3 0x12d24b4c00912d1 0xf824c3c4b901a6)))) (q (q (q (w 0x5f45bb499186fe 0x2d40fe8b4282fb 0x149c5fe49958166 0x187c320499b8d5e) (w 0x57411e807c937b 0x4cc50d407d82b6 0x279e1a68334938f 0x28461ab809307d5)) (q (w 0x17a250dcca90c61 0x1a8c38a4a3b84f2 0x179c51c82b694c3 0x18c431c85fd0576) (w 0x11cc3aa847a9473 0x2b341088972952b 0x2a761618a3292e7 0x2f9441082ff14d1))) (q (q (w 0xb0c53e4aa79486 0xb0c5934a7d8c92 0x2b564e8831c9553 0x6b256fc1091095) (w 0x2edc2f94af7819a 0x274418c4b238bf6 0x274632482f90586 0x17ea593c42b0bf5)) (q (w 0xa7621585f3053a 0x17ea596c223148d 0xa76215829d0506 0x2aa25a2c5a314d1) (w 0x51c5494aa98c92 0x32d25a4ca430292 0x2b5233bc2670cee 0x41c4234b558586))))) (q (q (q (q (w 0x7e40ee4b658212 0x291a5b5c5470a9e 0xb0417b820f039a 0xc6c125824d051a) (w 0x1e5437e86cd063a 0x9e45b5851d0bda 0x1f6c47c818704b2 0x25404c80b9085e)) (q (w 0x10241f5807f136a 0x21c4477864916b2 0xd5445c884511e2 0x2db6445897f1486) (w 0x255413b81cd0cd9 0xc7443d82b5056e 0x163c3bc86fd0dc2 0xdfc1d188f50422))) (q (q (w 0xfb428e81850586 0x5c45b587fd009a 0x3b4084810316ca 0xd5444588a316da) (w 0x23bc4bf8a430c92 0x22e442288f110e2 0x2dde1e183e896db 0x1f6c2be8205016d)) (q (w 0x2e842914b798bb6 0x83c00c80bd04f2 0xadc15985430422 0x272c49f8249049a) (w 0x192418e86f3129e 0x26344234b7f839e 0xf0c02f8967066a 0xfa42ec80b5016e)))) (q (q (q (w 0x96c12c88f70fb6 0x21145158b7f04a2 0xd2c1ab83371172 0x3ac09f817292cf) (w 0x32415489b5108e 0x40c6218127089e 0xaec16186350ffa 0x25fc3c483571116)) (q (w 0x4fc42342a99486 0x40c621817301a6 0x1f6c3fe881f012a 0x26360c3818502fe) (w 0x96c12c8b7911ed 0x259c5158b7f04a2 0xd2c19b88b9108a 0xb1415488fa92cf))) (q (q (w 0x1e241ab898d12ce 0x25fc521888b1146 0x2db454f887111de 0x259e0c287fc8553) (w 0x24124c6c2110491 0xc6a515c5510bb6 0x49a5b6c2f902f6 0xb0c3ff8b7981be)) (q (w 0x31225c0c88d0576 0x60448387ff085e 0xacc50e827104f2 0x1bcc5b688211702) (w 0x934363894f0db6 0x41c452888d0c92 0x9640b7807f12fe 0x21cc52180950fba))))))))) (q (q (q (q (q (q (q (q (w 0x2402363c2a909ea 0x290c36381cf06ce 0xaa427a888d10e6 0x34c23b46c792fe) (w 0x25fc08386c702e6 0x1841ab884a8d8f 0x1b1c4da817307d6 0x25fc52182a909ea)) (q (w 0x9640c08b7e86af 0x17c4ca4a1d8586 0x2a7c50e87dd07d2 0x22ec521833706aa) (w 0x26d445288731092 0x1ffc36381091096 0x22344bf83570206 0x26d41f582a909ea))) (q (q (w 0x296202fca430d8e 0x109c19a42a98292 0x12e425d834d078e 0x240c1cf8b210b3a) (w 0x242a1abc2070422 0x9e417586c785f6 0x26d602f8431120e 0x153c52cc51d0b1d)) (q (w 0xdfc1cf83e31206 0x1b9454789b50976 0x22941ab824b0d8a 0x2643ee89bb04b2) (w 0xf3c02f807f012a 0x22340e78901038a 0x9e453e435790e6 0x27e42fb8179120e)))) (q (q (q (w 0x12dc5f284531042 0x3f406680cf0ffe 0xe84452884b066a 0x3b41ac834d0726) (w 0xd5c0b983eb07d2 0x22340e7890100be 0x26450c435790e6 0x24041ab82a9136b)) (q (w 0x2234439805f039e 0x94412d8a2a86af 0x26dc4af82490a82 0x240c10882ef0dd2) (w 0x2f0c1f5839f066e 0xbe4097835710e6 0x240445281411042 0x17c15480991432))) (q (q (w 0xadc03f8bca9457 0x253c4e58b81849a 0x2e26292890a9707 0x40407e83a11095) (w 0x2e3e02f817307d2 0x26ec5b68b791041 0x25404c81710fba 0xaec16187ff171e)) (q (w 0x22341e786491712 0x2e3c3ff49bb9456 0x2e0c12682c300fe 0x21cc4dd86f3129e) (w 0xd5e5158357111a 0x8141f58b8f1685 0x1f742ed8095016e 0x94412d8259120a))))) (q (q (q (q (w 0x2294515887306ae 0x26ee216847686af 0x2704048808d1096 0x14745434a2b82e2) (w 0x12ec2cf8a630812 0x26a5a1c9c11596 0x240c5a180651836 0x288412582070422)) (q (w 0x28cc3798901129e 0x19241618181063a 0x1fc4528a651382 0x28ac3ee825902e2) (w 0xb44be4b8390e6 0x2e0c3ff89c11713 0x27825c7c05f06ae 0x31d4292837715c6))) (q (q (w 0x2db44108be514d2 0x96445289c10c92 0x84458b4b9590e6 0x28841258b9f9686) (w 0x11345ca86f3129e 0x18c56584b90976 0x1ffc5c7809b00ca 0x28ac3ee82591706)) (q (w 0x2704439805f00fe 0x28ae452835714ca 0x81c17582fb14d1 0x147c48183a51686) (w 0x17b428e8b6b1546 0xad436c86e50f22 0x10ac2388a6304f2 0x2a4c07688a50812)))) (q (q (q (w 0x1ffc1618109020e 0x2d0e53289c10206 0x2a9c480835116d5 0x1b942c782eb0a3e) (w 0xad436e86d90eea 0x2704531852d04f2 0x21cc58b821114ca 0xbdc18b46d9914a)) (q (w 0x9cc3368955036a 0xad40e381cd04ee 0x1de437e86e1056e 0x1b6414e851d0b1e) (w 0xdfc1d28b170422 0x1345a184bb096e 0x41c3ff8a930586 0x5cc07681090206))) (q (q (w 0x22ec02f86491456 0x2704439884911fe 0x1b66452835714ca 0xbbc4aa820f0cd9) (w 0x9cc37e867b062e 0x150c544876704ee 0x270236ec1cf0c92 0xd6c2a7476788ee)) (q (w 0x28ae0e281cf1202 0xacc15d863513c1 0x17ac28e85fd1456 0x1b9c36d87930bda) (w 0x10ac531827905da 0x208417c87670812 0x4bc0a08b4902da 0x17c53288a50db2)))))) (q (q (q (q (q (w 0xd5e1ab89c110e6 0x1b662cf87650b2d 0x294a373c7730b19 0x11ea3b2c21105f2) (w 0x13e427b88c9005a 0x295446d476786ae 0x2a2664d83348ee7 0x16742cf83c70a56)) (q (w 0x61c3b98211162e 0x19403187d70972 0x107c216883f011a 0x13dc464807f00be) (w 0x13e40b7889f10da 0x11dc215876706ae 0x13dc27c88c900be 0x964554406386ae))) (q (q (w 0x18e0b8806282df 0x1d9e3fd81070fdd 0x1c243b9c3550a9d 0x6bc00881a91466) (w 0x25c03f8833137e 0x122419c099012a 0xaec23d812b0696 0x441ab81871066)) (q (w 0x2644df81b7012a 0x26404b8837012e 0x25c3f7817100c6 0x17b24dfc0630132) (w 0x84451088e516e6 0x32d452a86f3040e 0x9e447682590c92 0x12ec204843111d2)))) (q (q (q (w 0x2d0e444807f07c6 0x1f447287651039 0x19241f284b1073e 0x1f606487d904b2) (w 0x23b23b2c39307c9 0xe7c472821114aa 0x1d9403e4b738976 0x27940c38b731686)) (q (w 0x51c14789c50fb2 0xd5c27b805f137e 0x18c04a809700fe 0x83c609407d82e2) (w 0x9e412585ed0422 0x1bcc474894f1442 0xc742048431039a 0x29bc5b98a411466))) (q (q (w 0x22244f2818304b2 0x271442088b70fb2 0x192405c8147051e 0x1fc1ab84f700be) (w 0x4340b88063012a 0xb0c419410d80fa 0x60c04c8097106e 0x26403e810d0022)) (q (w 0xd5c0318097012a 0x49c20f80ea80c7 0xaec16187ef1886 0x1f40bf8a8480fb) (w 0x6bc0dd829d0e22 0x1f641b883b0e32 0xcdc1ad86dd1545 0x10ac14e847d0a3a))))) (q (q (q (q (w 0x29940098a8514c6 0x9c095410d85f2 0xb0c3fc847b0307 0x206c0bf810d0576) (w 0x20f44368a65113e 0x1f425988cf116a 0x504097835709f2 0x18c02f81730292)) (q (w 0x29bc0c183ea80fb 0x5244c989c10576 0x13dc444805f02e6 0xcdc2a1410d86ae) (w 0xfb428e88e3038e 0xe7c2cf8527036a 0x82410788e50cda 0x24fc17782070422))) (q (q (w 0x9cc13b86f312ba 0x2a1451f831911d2 0x4c0bf82f9021a 0x21bc44489e5103a) (w 0x210445b88e11326 0x5040a4807d1382 0x17c3248173025e 0x1f6031835709ee)) (q (w 0x4364e080630f09 0x264a0c1c3a107d1 0x17c4e08183021a 0x1f4031835709ee) (w 0xadc28f8a90821b 0xa7416182110e22 0x20dc0e781af1076 0xdfc1cf87090e56)))) (q (q (q (w 0x6a40d783ed0a9e 0x2f9438c428f8306 0x20ec25b818513a2 0x11c438481cf02da) (w 0x3b414783550696 0x20dc27b81030ece 0x60c50381090306 0x11cc086428f8212)) (q (w 0x29f417d88da8967 0x1d961a883348dbb 0x12cc1d2852908a6 0xa742fb84b715b2) (w 0x9e4531842b1596 0x227c0c286dd04e2 0x20fc5a48a650ff2 0x4340818109051e))) (q (q (w 0x13e402f807d01da 0x2b0203ec06306ae 0x17ec2fb852908a6 0xa3e17d88ec821b) (w 0x434474827914fa 0x12dc56c8185073e 0x270444487fb0976 0x3f406680cf13ca)) (q (w 0x51c0b980ed020e 0x13dc02f806300fa 0xd545b5405f86ae 0x1f612d887280c7) (w 0x271c26582ff14e5 0x724523410d8c92 0x16842ce435783a2 0x1b760b4805e8967))))))) (q (q (q (q (q (q (w 0x1fba419c33716fd 0x11dc2168a250306 0xd2c63a49bf8ffa 0xfa41c989d1866a) (w 0xd12503c477083e 0x2d5202cc32100b2 0xe8441b4a3f84b6 0x11dc51283e9085a)) (q (w 0x223427a888b02d2 0x1e442f54a4180be 0x2a16366824894e7 0x2a463ee84f50fb5) (w 0x2b063ff84f50ff9 0x2d0e43984f510e1 0x289423b842d1075 0x11dc21587109693))) (q (q (w 0xacc13c89bb144a 0xb0c18e86f31396 0xaca5a4cb4902ea 0x60c5a44b7384f2) (w 0x26fe2508a07137e 0x22e445188330f11 0x1bcc4a782490346 0x17c0ba8649063a)) (q (w 0xe43534833839e 0x1a04334808b0aae 0x1994330820904e6 0x13d445d88ff114a) (w 0xacc0d180511066 0x253c4e58249049a 0x3bc07886f30df2 0x19241618a3f063a)))) (q (q (q (w 0x73c1e7805f02ea 0x3ec15b40ef84b6 0x19b40da868b0582 0x20c13b82730cca) (w 0x9341768209041e 0x253c4e5895d0492 0xbe45b681330de6 0x23fc42488a51042)) (q (w 0x3c632484f51176 0xcdc47d8aef0ebd 0x1e2420382bb058a 0x2a4407888ef1066) (w 0x3bc560818b0322 0x19240e7825b137e 0x1b74520845900be 0xfa4216838481df))) (q (q (w 0x13d4512887108ee 0x3be36e80ef10e6 0xcd438481a91805 0xe7c1c983a10a5a) (w 0xfa4215841f085a 0x17c0b48a2508ee 0x96c3d240f181de 0x223427a888a870b)) (q (w 0x1a9e1aa83ea8d17 0x3be07780f1153e 0x3c648284f511ed 0x23e23afc6c30491) (w 0x27223c4c90709ea 0x2b023d2ca5b05f6 0x9641618a910322 0x5d4324831b0632))))) (q (q (q (q (w 0x23ea419cb4300be 0x21ce16289e109ea 0x21cc15982790f11 0x24fc2a085510c62) (w 0x1e9441986f31396 0x73c52d8421089e 0x15444a047899686 0x17642ea821104a2)) (q (w 0xfa41ca83c31542 0xcdc1a58789066a 0x2a7c0e7847708f6 0x2d0c3458a5b0d4e) (w 0x291a077c0ef01e2 0x3ba078c3270a5e 0xcd2077c05f02d2 0x1a2e23b841f1586))) (q (q (w 0x1b74345839307d1 0x2f6426340ef81de 0x1b45338231043a 0xf1c1e48a2f0bb2) (w 0x2f9419a8a6913f2 0x59452181750c92 0x12f45318a6500be 0x11ea263c4f9113e)) (q (w 0x18e4552468b86ee 0x2a8c5bf87898576 0x94423d833706a2 0x5d4263868b0bb6) (w 0x12e45658a651632 0x17c0b284bb083e 0x227c41e88b51486 0xaca263c0ef09f2)))) (q (q (q (w 0x11ea3d2c6f31396 0x263458b483386a6 0x1bcc0e78419129e 0x2f6465a8aa30a56) (w 0x1764439ca6704a2 0x29a44fc83c7145e 0x2a4c4198be5066a 0x13e444f88d5098e)) (q (w 0x299458c81750c92 0x12e425e8acb14c6 0x17c0b284bb083e 0x21ca263c0ef1486) (w 0xf1c3c785d90bfe 0x2f9419a8a691042 0x17c0ba8649154e 0x298c5328b191486))) (q (q (w 0x2e7a419c8a5097a 0x253c5108249040e 0x17c0b28b191486 0x1e24532487394ca) (w 0x14742a48aa28f13 0x25062f681c5039e 0xc743798a2110e6 0x1a2c2ed82510f12)) (q (w 0x241445282791066 0x298c204841f098e 0x192456584b90976 0x59458c8a4302ea) (w 0x131e0778a6500be 0x272c51089410565 0x19243c4831d0de6 0x9e458c805f02ea)))))) (q (q (q (q (q (w 0x29a23c4ca65114a 0x9244a786f3196a 0x14b458b8a2b0422 0xcd41cd83991526) (w 0x5d432487890d16 0x229420f84091632 0x17c23b842b14c6 0xbaa419ca651486)) (q (w 0x257415989418486 0xbe418c86f31396 0x1ffc410898d8586 0x9643ee8191031a) (w 0x192445282791066 0x298c5328b1902ea 0x290c02f84770856 0x1fe44c6881a9067))) (q (q (w 0x9643eb8191031a 0xe6c41f498d82ea 0x153c634835b066a 0x290c0e281cf1546) (w 0x18d455249bf9632 0x17f44df82b30576 0x28842f685eb0a3a 0x62c40d45eb9396)) (q (w 0xb0c4dfc2f90ff2 0x17ac379831d0636 0x227c46a8279131a 0x1924263883309f2) (w 0x10245328b1902ea 0x11dc2158a63083e 0x131e0778a4300be 0x5d41c289bf0635)))) (q (q (q (w 0x166458b45eb84b6 0x174410382110b42 0x1f5c17c840705d6 0x19240c581911036) (w 0x13e458c825b00be 0x165c5a28b16931b 0x173c41f839b0b42 0x300c2a8835b066a)) (q (w 0x73c55185490a9e 0x1fe416182b3038a 0x283c2f6851d131a 0x1be44e5895d1442) (w 0x227c13c85eb0de6 0x1024532864909f2 0x11dc2158a63083e 0x131c12d8a4300be))) (q (q (w 0x14821cdc0ef1632 0x270c35a85ed039e 0xfd44218a2110e6 0x1e3c30286f307aa) (w 0xc6c41083b10e5a 0x2a9c5f2833514d2 0x12e42a8868b097a 0x2334419878904f2)) (q (w 0xe6c45d88ff114a 0x107c53184c704b6 0x299423b84090856 0x17c0ba864902ca) (w 0x26ec0778b191486 0x3be36e80ef1486 0x153a1cdc5fd1939 0x1b62015c02b005a))))) (q (q (q (q (w 0x84452a43d587c6 0x17ae12c8cb4898f 0x3be02f816b01dd 0x12cc2e846dd938a) (w 0x81c4728a0f14fe 0x17ac52a86770df2 0x3bc02f81750c92 0x101c27b86dd04ba)) (q (w 0x13dc07789e511da 0x1cb653f83e88cef 0xbe4529821111ca 0x270402f81750c92) (w 0x228436e825b01de 0x1f6404a818d103a 0x3bc4e0805f0cee 0x2c085467789ee))) (q (q (w 0x1cb44e0410b800a 0x169c078472d81de 0x1e2602780c104e6 0x16342c7801b038e) (w 0x1dc412482ef05d6 0xc6c379894f12ba 0xfa41bf8889051e 0x21044e081750c92)) (q (w 0x1fc39688e50422 0x13dc12d89e50cee 0x19de077805f0dba 0x1cb4481478f8d8e) (w 0x924126821100fe 0xc6c379894f0dba 0x17c0ba867700fa 0x1632419c6490f1e)))) (q (q (q (w 0xbac177858f0f12 0x253c4ae87710496 0x1bcc0e681c70422 0xc6c419837f1206) (w 0x22340b583e90e5a 0x270402f81750c92 0x1f442486dd01de 0x10da03ec78f0cee)) (q (w 0x1f44f24437889a 0x13dc482407d81de 0x19de03e80ef11ce 0x175a3c4c1cf1201) (w 0x168412889db13e6 0x163418d83190a3e 0x25743ba86f30b1e 0x9e40ba82eb0dd2))) (q (q (w 0x29ba3c7c8e9051e 0xc6c18c8259152e 0x1b7402f81750c92 0x264a419c0ef1112) (w 0x2c7c21883350cea 0x163c138851d0bf6 0x1bcc4ae877105d6 0x1b74108878f1066)) (q (w 0xe4c1d0872d11ca 0x22240b583e906fe 0x19dc4e0816513ca 0x17c077897f00fa) (w 0x3bc4f2828f0c92 0x13dc36389e480fb 0xfaa147c0ef00fa 0xc62363cb1d06ee)))))))) (q (q (q (q (w 0x1de439986fd13c2 0x14a425b858f08a6 0xcd458f84250a3a 0x5d4324828f0d8e) (w 0x19dc1f4839306fe 0x1cb448182111382 0x25fc02f816502d6 0x279436e807d09ee)) (q (w 0x9442ec428f81de 0x163418d87798b42 0x1ba44ae87750de6 0xdfc0ba864905d6) (w 0x8444e0867707d2 0x17c0b5872d1206 0xa3c48382790dba 0x13dc44680ef13ca))) (q (q (w 0x3d40b7467780fa 0x62c0c687ff0fba 0x9e433b82f91042 0x13dc446828f120e) (w 0x17c0ba89e500fa 0x152202fc6dd01de 0xbf4175407d8ad6 0x3d45aa40ef84e6)) (q (w 0x2c4412c816f8c92 0x5d40ca81930fb6 0x5ba147c4fb00be 0x404423416f8302) (w 0x146402f42fd81fa 0xe3236ec28f0cef 0x1c9404085a90daa 0x1074529858b0b1e)))) (q (w 0x147447a846b1492 0x15342a48527066e 0x182c304855111f2 0x123c315862d0b7a) (w 0x274c27d88b911e2 0x1bdc4a386f30ee2 0x11ae12c8649063a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,770094),(17,1094495120404373705),(21,127008760782983),(24,14430126215),(29,3122240455364105195389349438561857214248787978),(32,103367400751576146292432918),(44,247614002861602096447494873094),(47,1835103),(48,13892804747),(49,1040455773166624902),(51,1058470171004977307),(62,1121528813870399654),(112,121510196502728),(115,282282369181081190045405478946),(119,11585118260682304167978),(120,245127845437653925773738852358),(130,11879637135),(133,117657945956491),(134,309517654766505787482681237533),(135,15089945614031377539106),(161,1950160347168391206),(167,95791477029214716358744270779437351454098361927614496),(169,212523165492200682788326650029407069528578917757329434),(183,28715198197040638696038417),(187,16616688732438838669006218255830958086),(190,4192714342501109059612010883309064809450373186),(193,120410415939723),(206,15100747921),(207,80273610948643),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,134156727894067),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(225,194621209362531),(234,309514329740868485288225538080),(235,10847144907794660253702),(236,10847144912192706764806),(237,129206509478030),(238,11275657350),(242,4722789871818260430874),(248,127243279689435022388150280),(262,145657470096019569166547312004427082432546),(266,2596457949339663019897467078934560),(267,2150183021712667094620374800023562),(268,10994736881380184383498),(269,11544125578),(270,15704883371),(276,86322065752118),(279,126034501461787381667807244),(304,13208413748962376736809),(318,282280554205729115229634494482),(319,128106997817505),(321,12081062034),(322,16241819827),(327,539806540600054664048387940390),(330,126034796609696959604080660),(334,1094498968963571858),(340,1008926723457204320),(343,12322848430735546228806),(362,693282995252667918627511648273),(367,16644513944),(368,11806492698715896414225),(376,37783396497488936855379993),(382,981868841540862042),(399,14056995477908089077792),(406,63145348290971402350547985950191345693),(418,12027664488512367419398),(419,12027736546106405347334),(420,14429634631),(423,720662262109593742),(427,17115838850114959986196219847254360074),(435,127008023109779),(436,9003105606939157643476),(442,9187573052624927908041),(450,96718788444590201238716441),(453,136904701452405),(454,12175256455500821782538),(455,12175328513094859710474),(456,6775141880085588885621298107613254),(461,16711065657),(478,136343267491865),(490,8670987641972084301962),(504,111225898334040836526432333),(519,132506721919145),(524,1085496717980950733),(525,114852675792889122835365948),(526,12470512453668838203410),(539,1089992620221554834),(543,6937420966373282454330931436748870),(545,127007486189729),(547,1116975727226069046),(549,126034796753829742013726740),(554,1035946125889749192),(555,9003002017000365203609),(565,778558148349106172715880577345592768376006555146681810588660444307462),(570,1950091627960025114),(572,990912328840200339),(576,122408203798455938494070850),(594,1094503367748329685),(601,129206173646957),(611,309517352092166872278704988174),(620,2515266406971510306941989988876316),(630,123160135155868),(631,136904701190297),(633,133605092409491),(641,1121523315976560841),(653,1085497818096500936),(656,194620672491619),(657,194621209395299),(658,1441220604195176496),(660,15705358563),(661,16242229475),(662,16242262243),(668,132506856521931),(677,9187523510829668032710),(684,15100780689),(690,13282160193960348811304),(691,13282196222757367775272),(692,13282196226605859799080),(701,1044962122311327951),(705,1121528813870399656),(729,14610325769466728251436),(730,2515288693821595292415957181939756),(731,13429788193594314203180),(734,37783396492985339107278880),(735,8634116677871190270156),(739,1094495670428213395),(741,940873120095311652825176965169),(742,1121528814071611596),(751,1121529913650512103),(757,96718788498635595790417937),(760,8707921672962785788108),(768,1950089428668301334),(774,13724918087124272185396),(775,13724936101522781667380),(776,13724936103172250435636),(793,136904768422005),(797,20771641895413477735266988153133924386),(805,28992077918),(816,14351864145614343323654),(817,3121521),(818,14499438098204019736582),(819,14647012050793696149510),(820,14315123789751604543522),(821,2312442300355490579888528234397714),(822,14942159955973048975366),(823,15089733908562725388294),(824,15089887040847405711394),(825,104575551798932480008347677),(826,113812943519879),(827,1310815),(828,2810167),(829,3547451),(830,13893189647),(831,3318025),(833,3318031),(835,3481873),(836,3186967),(837,128107534688406),(838,3449113),(839,3186971),(842,3318043),(843,3350811),(845,3416349),(846,3514653),(848,14499591230488700059682),(849,14647165183078376472610),(850,14794739135668052885538),(851,127008023109774),(852,14499591248083033849922),(853,990912324880752787),(854,3186983),(855,1094504467595583690),(856,2434178864865468816033824912195636),(857,1094492920844198035),(858,3187043),(859,3186987),(860,3252585),(861,3724368744495445259213762556098501381221564482),(863,3350827),(864,14647165200672710262850),(865,2629935),(867,8892384599653953904782),(868,20335034462),(869,2744623),(870,3547439),(871,1396182408629731366),(872,963869287847886934),(873,1121530463137849543),(875,4722789871818260496410),(876,129207784521866),(877,3449143),(878,65894352803350634756956198),(879,3449175),(880,3547447),(881,136905372827879),(882,3416379),(883,1364650067902414890),(885,2842939),(886,133605763907630),(888,80273610948709),(894,3547457),(895,4722789854223926706202),(896,2028448957264014187361744988487686),(897,3318091),(898,3318099),(899,14942313105852063088706),(900,1035908187906162790),(901,15052993570294320398402),(904,1089951383434608754),(905,60154260313955814260865013033078472780),(907,1080944184179867760),(908,702641815480746012),(909,38690090848697360352739384),(910,74962367014719950362837190),(911,14020628948305098539068),(912,3514703),(913,3187027),(915,1116972981198831736),(916,1058462474557808840),(917,1053922586415644778),(920,129207784661199),(921,136905574195431),(922,4237315833064303522959802078134545244209348674),(925,2842945),(926,13892722759),(927,931005871208139946035394707552),(929,3514715),(931,13318999609771288756258),(932,1089990971021189321),(933,563003285842886688),(935,9150666051479267770566),(936,103670111835338168452448288),(937,127008023134415),(938,116009685147786),(940,16174678125),(943,1445681871819456550),(944,123707474739368),(945,826976288808761382545797021775),(946,1040449725651321031),(947,5608490317826732245016),(949,4722929496601049923644),(952,3383659),(953,1040455773166624934),(954,3481963),(956,16174129201),(958,1085494518957547718),(959,15503908999),(960,136905573687442),(962,113809588076679),(963,316949224232551299505336025136),(964,8486511133003174240295),(965,2150183023526277184971203076702218),(966,13208413754460270772294),(968,3416435),(969,3449203),(971,129206508961931),(975,1562782060006162458),(977,136905372541043),(978,1445686270402904102),(979,9150670556728431050952),(980,2596457943597154682746138343637024),(981,1094503917571096746),(983,15503909071),(984,1950089428668399638),(986,123708951339169),(989,100949475365906288218857546),(990,810746350761476242),(991,12416606354),(992,15101173963),(993,4722929484504072912944),(994,28723642462),(995,11806492700365767835677),(998,114852675792881974466011165),(999,20771641885508748347590385332159676450),(1015,684627416971264024),(1032,316949223642192432152898175001),(1033,11806492736654013800480),(1048,114859759356126423664730144),(1051,80273610948662),(1053,80273610948666),(1055,927821796849270862),(1057,14315123807345938333762),(1059,981864992377716826),(1061,1008886590141939808),(1062,14430101639),(1064,132505983885488),(1066,14430126227),(1068,7564079388915934544008),(1070,38690238422652149052342320),(1072,21542994014),(1074,98967590600828),(1076,103366736668787293322403865),(1082,14315123789751940145186),(1083,123709890822301),(1084,15101132957),(1085,11806492700365566509081),(1178,133605361377478),(1179,616566985867723449839307415584),(1180,12322934001327489499206),(1181,196819561537603),(1182,196819561537571),(1183,3383655),(1184,94902890714777104454901799),(1185,9150621011627119288416),(1186,123709286867144),(1187,3449209),(1188,3088705),(1189,11806425166162566578193),(1190,1094503917638443206),(1191,3383599),(1192,8377167514680766094460943858262090),(1193,27717009502),(1194,14905419600110645796898),(1195,4722911482202540408888),(1196,1121529914053189863),(1197,4722803383716452892704),(1198,3383611),(1199,3481959),(1200,1914086473058533414),(1201,4722911475605470642232),(1202,1058466873409683663),(1203,981868288160776225),(1204,98967590600758),(1205,111225898279994891749154864),(1206,11142297321521979711530),(1207,2515288693821595256373964144181282),(1208,9039999100585275711690),(1209,2596457948433337526999429979430926),(1210,11806492730052581908512),(1211,8855419025868775497821),(1212,1080949679992578107),(1213,14430027911),(1214,118210788794503),(1216,11142315338119512449038),(1217,1020099166546597750554042433568),(1218,8043712770668483002454),(1219,120960977551507),(1220,113813010866315),(1221,1121529913046376658),(1223,37782437010074333683646490),(1224,12323339323644685369358),(1226,7342524800849396482188),(1227,3514721),(1228,2892097),(1229,8966198612941531087050),(1230,3481935),(1231,3121473),(1232,316950433453550337361745018909),(1233,3383643),(1234,15033442400),(1235,119861129740383),(1236,80273610948732),(1237,86322065752122),(1238,2028448957264014187371642338213922),(1239,127008023109834),(1240,28186771550),(1241,119861129502799),(1242,15503843463),(1243,3481903),(1244,1445681871819423758),(1245,120410952876179),(1246,940873120095347690419899826265),(1251,94905289007702009469853725),(1253,3383607),(1254,4464634531777025081376),(1255,2629943),(1256,968390482010407065),(1258,3088727),(1259,133605831188693),(1260,4722789847626051534862),(1261,136353803845689),(1262,1117015867252219958),(1263,3416445),(1264,136354475016249),(1265,130306826453197),(1267,1040448076048335047),(1268,1094504467595583658),(1269,1414224295265525810),(1270,2150183031385254387290908018622474),(1271,3416411),(1272,1896072624640409638),(1273,9187528005075795230806),(1274,136355549806721),(1275,990912328639307915),(1276,10469482555),(1277,576512433376854048),(1278,563001633689305117),(1279,126454307012669),(1280,133051376877629),(1281,986399382491603098),(1282,13208413754460270542886),(1284,132506722082989),(1285,118211795402899),(1286,16174620839),(1287,3481969),(1288,118211392708743),(1289,1008926173768187997),(1290,12765709902292852490266),(1291,129206173802669),(1292,127007485706375),(1293,136905439903965),(1294,17115737447974693725267195275279278097),(1295,120410080493651),(1296,3383667),(1297,132503567728809),(1298,118211392684167),(1299,16644513965),(1300,101716705247376),(1302,38690238436154699315347488),(1304,1035947767102824487),(1305,255044362147287244147764895758),(1306,3121515),(1307,127008023134409),(1308,616564261504849560192244039702),(1309,13651113095330338922551),(1310,316950433453554850310979813432),(1314,1117012568180719711),(1315,2028404384168011861222355525255174),(1317,78620316352528),(1318,136904701657257),(1319,11142315338119445266446),(1320,1117021357562339383),(1321,38687840053155602192662542),(1322,309513723986488409139785637902),(1323,14020628948305098670140),(1324,1630427866859126826),(1326,136349642858551),(1327,136347495784491),(1328,12212194965348715659298),(1333,6937391252185562137352696987500616),(1334,14020592919508079575100),(1336,13208332681418425950255),(1337,1878064824006098994),(1338,31435871654542306642804758),(1339,129207784136843),(1340,1058466322848465038),(1341,129207784038539),(1342,28714202072861757489225750),(1344,11806492734450561318944),(1345,113643491664804369251631160),(1346,1950085030084952102),(1347,13651108582383788974135),(1348,1040449725651320982),(1349,11585073225236054728730),(1350,13355929156954310008879),(1351,3416427),(1354,118210788909194),(1356,1950091627960090666),(1357,16175136877),(1358,255044362110357718956519858190),(1364,28714017582901922745229334),(1365,927808051544481870),(1366,2028466290842674116885172300431366),(1367,16107307057),(1368,113643749955250747422998553),(1369,131951059410991),(1370,114852675792884724251983932),(1371,13392912726992163143740),(1372,13208990287230585815110),(1373,1062978718568890507),(1374,1843343),(1375,127007486189710),(1377,118211393167510),(1378,133605831123122),(1379,1053962173465329862),(1380,1013428127551553686),(1381,1094495120404332698),(1382,111225898334040836727767088),(1383,3449191),(1384,123709890977992),(1385,720662262310920328),(1386,38687692510728759395221526),(1387,118211393175753),(1388,120410617782426),(1389,123709756694731),(1390,1117025214578606280),(1391,8265109701964690702432),(1392,121510196510920),(1393,136905439903956),(1394,13893189793),(1395,113643749955257344492765209),(1396,1843351),(1397,114856844986737211151712316),(1398,1085495069049110695),(1399,16711614569),(1400,101716839432344),(1401,1121530463741853896),(1402,1914089222441615402),(1403,98416425255046),(1404,1035945575932575944),(1405,119860592631862),(1406,981897978665754648),(1407,119861130412127),(1408,1053959974374162527),(1409,963883579619401744),(1410,117661569376302),(1411,1080981572138434655),(1412,15101296793),(1413,119861129502778),(1414,1035947775424774239),(1415,119861129502766),(1416,981902376712265752),(1417,9150679564477508780242),(1418,1080983771698561119),(1421,133605361377430),(1422,132506856521932),(1423,1094498968963555482),(1424,129207314800838),(1425,133605831098514),(1426,16712106153),(1427,1094498968963571890),(1428,38690238458685344117882936),(1429,4722803383716721393696),(1430,16616688737389691836617105506075492358),(1431,38689574254288856049926223),(1432,563003285842837578),(1433,2028466291749516060052333485178886),(1434,1099011915513651410),(1435,8634067138824709456076),(1436,1441220603993653277),(1437,130307833176236),(1438,2596457946921700691196017059119164),(1439,8966104026352293486731),(1440,13356005721448725102666),(1443,136905372786864),(1445,16174678121),(1446,16174096433),(1447,931027632500082307864784535577),(1448,132506856521949),(1449,23287824478),(1451,4722803383716721328160),(1452,1040449725517127830),(1453,12685041810),(1454,900821639964467334),(1455,13893157009),(1456,13577380165530571079721),(1457,123617277192007761833295906),(1458,981902926401323098),(1459,1950088878576943126),(1460,16617114724944771795730637837180223498),(1461,127008761233542),(1462,11806492700365230940177),(1463,911162559152462534475478999119),(1464,111225898279994892219064399),(1465,11437499272096421175334),(1466,871548476862227118711013711904),(1467,130306021105806),(1468,6789122481387425939603),(1469,1117026313418997970),(1470,27918336094),(1472,6288294741278460835101375423963174),(1474,25569525854),(1475,4722929496601989464156),(1476,118207768813703),(1477,114856844770562777555632177),(1478,15200693646216236204092),(1480,38690238400125902296317984),(1481,1085495065961701520),(1483,1666447868389384242),(1484,11843386224800560807996),(1485,28455207006),(1486,133597307232307),(1489,576512433108418592),(1490,3514711),(1491,4722789852024635015190),(1493,4722789853673566847002),(1494,15906644173),(1496,38690090862213657397018712),(1497,72846488071511477347352608),(1498,8560329705974331457736),(1499,16443138194),(1502,11879669898),(1504,134156727500883),(1505,13893189767),(1506,38689795628729639025442895),(1507,134156726722611),(1508,130307229122760),(1510,1121528814071767261),(1512,5903647234054167822471),(1515,127007486197961),(1516,616566985867723449839307423776),(1517,1085496717980852429),(1521,1950129011422593056),(1522,121510733349021),(1523,2434149150677748508063339809095720),(1524,14430126241),(1525,21270183513565901537836806884918157372),(1526,15101255890),(1528,8486466158039527440518),(1529,8486466158039729242251),(1531,940873120095320660024565923891),(1532,120960977617043),(1533,1080993118353596618),(1535,8855495625552529318092),(1536,127008761372879),(1537,127008761258150),(1539,2028466291749552967052931537059858),(1540,13318999627365622546498),(1541,18611321846558736760168833117537255430),(1542,2271899778577775247328590166507564),(1543,2271899778577775247328590166507581),(1544,2271889873848535090615370251567138),(1545,262474119589653374185372729350),(1548,73450951463264434129682638),(1549,127008022642823),(1551,113813011087375),(1553,20771479616325677961960456857401491490),(1555,968390481809039495),(1558,38689795660247137687830560),(1559,38689795660247137419395104),(1561,7018540731792951807262755962609738),(1562,2312442308819152052944432278290450),(1566,1855553418979311648),(1568,1612416766616059942),(1569,14430126233),(1570,14429659219),(1573,1666456664415027250),(1574,12766097270135124099163),(1579,11806492721256757395481),(1581,8929215044004330766538),(1582,120960977551517),(1583,114852675792886373922201692),(1584,1089990971021230278),(1585,1089998118048161993),(1587,11806479223655571611689),(1593,4722929484504072847392),(1594,14430027929),(1595,14429659207),(1596,132506990485703),(1597,1843357),(1598,15100805213),(1601,4237577170420660731499775367793933014593404962),(1603,1121529364297343187),(1604,136905439977673),(1607,132506856513737),(1609,127558852821160),(1610,132506923630797),(1614,16712106041),(1615,11807037737630337302560),(1617,1121528814004502732),(1619,871548477895258300936702566480),(1621,1121529364297343197),(1622,8486497687635368706248),(1624,11806492736649853075488),(1626,11806492736649853009952),(1627,4722888963654916227154),(1628,134706416484541),(1631,97318256050320),(1632,1843293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2398169 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a36ac5fd0c69 0x191425e86e98a26 0x2c52392c6490daa 0x1cb62a8856b0b9e) (w 0xc24235872511f5 0x277c07a84fb1366 0x1924161831d0dea 0x1924396446b84b2)) (q (w 0x11ac13b8b0a8e4b 0x96407a8aa911fa 0x64c40f87db1622 0x19dc0ba818f032a) (w 0x73c0e681c7161a 0x13ec02f86dd038a 0x23f2235c4fb1116 0x275a36ec8f90bfe))) (q (q (w 0x23e41d683350a4e 0xfac13c83c1069a 0x2c340b58b0b07d2 0xa3c07a81cf056a) (w 0x272c0c98b1115fe 0x1f6c12c831d0de6 0x5d432484fb032a 0x19dc289846b0576)) (q (w 0xa3e27d888b00be 0x176a235c0f51115 0x16c4334472d9726 0x36c06c85d10cc2) (w 0x45c08a8401006e 0xb7a3c7c6490076 0x1e3a419c05f0326 0x22e442288f108d6)))) (q (q (q (w 0x21ce15d804d09f6 0x1c2c03884010149 0x364079897f8cde 0x158c08c811701ba) (w 0x2114478887303de 0xaec02684fb1172 0x364041897e81e7 0x7bc0f38113049a)) (q (w 0x1a8418081548233 0x2941df85b10222 0x1aa403884010ba2 0x117c08c85670ed2) (w 0x18740798483091a 0x211447885371066 0x207c147804d1172 0x253c0c98b11031e))) (q (q (w 0x1a3437a869b0de6 0x1be43438a0f0dee 0x5d432482bb063a 0x13ec0ca87db04b2) (w 0x169c117407180be 0x964182820b00de 0x93400f811280df 0x30404e809f0cde)) (q (w 0xc0414a815502a2 0x1bcc4a7867101b6 0x1bdc34686f50d36 0x27612c8649063a) (w 0x120c22584630f1d 0x12f404e870b01ba 0x100431885130bfa 0x22e442288f10ba2))))) (q (q (q (q (w 0x1a340c98b11009a 0x1bc37c8a0f0dee 0xa3c04b879711ea 0x192418e86f515fe) (w 0x6543ed825902ea 0x13ec02f818f103e 0x2762d189a680df 0x23ec3cb88f500de)) (q (w 0x2c342a985570aaa 0xaec147809700e2 0x6543968b1509f6 0x23d2037c05f15fe) (w 0x25c1f483a3013a 0x1bc2e7807195fe 0x283c147872d162a 0x192415d831d0df2))) (q (q (w 0x6543ed825902ea 0x2fca037c05f09f6 0x14dc1f483eb06ee 0x1bc57f828f012e) (w 0x2963248ab0813f 0x15ac39280711629 0x2c3405288fb00e3 0x283c0378551013e)) (q (w 0xc7437b86f9128e 0x5d414786490576 0x1f6c12c81931622 0x1be02f84fb032a) (w 0x276324809d0b9d 0x27458a857517e1 0x23ec038879711ea 0x1be44a38a0f014a)))) (q (q (q (w 0x14324831d0dee 0x5d457f828f012e 0x1f6c12c81931622 0x154402f84fb032a) (w 0x2761bb836080e3 0x2c4403882c31115 0x1c602f84fb0326 0x1be038806f0c71)) (q (w 0xca406c80371815 0xec08a81170f1e 0x23c429b846b05aa 0x13427d88b9108a) (w 0x82c078403b891e 0xdc54d858d0b12 0x45408b80db01b2 0x2c541f4837f08d6))) (q (q (w 0x1e5c2a9855b11ea 0x134422803b161a 0x207c57f828f012e 0x1dc42478071031e) (w 0x1be4507868d0de6 0xc7437b8947014a 0x1f6c12c81750c92 0x1bc47d82d3032a)) (q (w 0x17c0c98b1109f6 0x252454140378cee 0x1924169848f063a 0xde01b8b0e8077) (w 0x1be09880d902a1 0x1e02038c5750ba9 0x27e2fa85f301aa 0x3562cc83c30b3d)))))) (q (q (q (q (q (w 0x223206cc3fb0ba5 0x197449640db8f12 0x3ce1fb83dc81bb 0x235448c833d07c1) (w 0x44e12d85ce8223 0x192a08ac65b16e1 0x46617d81179532 0x3c00680091075)) (q (w 0x132c18f8ab48263 0x148a0a8c30902f6 0x300c1ae41558d6a 0x7be293854e83cf) (w 0x10d2117c5270a91 0x101c46a428f889a 0x1314417429587f2 0x126c3fe42d58986))) (q (q (w 0x1d740e1430191f6 0x2b641d5431f8ce2 0x135447e43ab8976 0x235a16ac2d5103e) (w 0x17fc3f2444b9556 0x1d44020445f8fd2 0x11ae4ef8a6c88c7 0x120e1c483811665)) (q (w 0x13c2246c5fd1781 0x284a2abc32f0662 0x1e9418b42d585aa 0xdcc00b803c8ac7) (w 0x5c33f81b4802f 0x5e05080a3044a 0x144a01ec3f70a1d 0xa5c2fa40a193ae)))) (q (q (q (w 0x154c2e742258546 0x15e45068548852f 0x15e6022812486e7 0x17b22d8c56b0bad) (w 0xe1c25645d78f26 0x1a364ef872e8cff 0x10e4630800706bd 0x140402f81d48e4b)) (q (w 0x92c02782ee83ab 0x1cb6108894f12ba 0xcd2397c2110b15 0x183a3a8c5b90ada) (w 0x15c419a47898f3a 0x1e961cf83e88f1f 0x2e8a419c65f1349 0x21ce0c2865f0586))) (q (q (w 0x258628f89611735 0x1fd20f2c13303c9 0x11524bfc8b1091e 0xe3a4c6c47306ee) (w 0x3345db438f94c2 0x2b1421084770be6 0x1b1e19786c69327 0xcbc4d2c3ad07d1)) (q (w 0xc8419c8be6934f 0x137c28b49b38a62 0x4b6071812c937f 0x49414f816d02b1) (w 0x20da4e0c0e3025a 0x145a4e1c0fd0202 0x116401b49c5832a 0x27262298cb8806f))))) (q (q (q (q (w 0x2b324e9c6531969 0x3c3de49e58c9e 0x106e326841a8f7b 0x102503c64f1569) (w 0x13f43b1404189f6 0x1d8e27b8ca689f7 0x3c2409c64d1025 0x196c01e40f1834e)) (q (w 0x284e32f8c56807b 0x1ac2515c3251869 0x196c5b746b18a6a 0x27b619189ec945f) (w 0x2ec24d9c33d1365 0x62c4e04a3f8caa 0x29063268b289383 0x2f124d0c64d1341))) (q (q (w 0x194c5164a438cb6 0x29262998c22945b 0x20423d4c4f50f51 0x14c43e748118cae) (w 0x20c632988308f9f 0x44a31dc5330c75 0x6841ab4a5b8cb6 0x54632e815086af)) (q (w 0x2d3a531c6591765 0x13d40a74a658cb2 0x1d8e3288762829f 0x21a21f8c64f07e1) (w 0x13e4079486989ee 0xf627c803c81e7 0xe122f5c6530bd5 0x13e452143858cba)))) (q (q (q (w 0x299e27e8b2e9487 0x20423d4c65f0f51 0x194c6394811830a 0x466329811894d3) (w 0x25ca0a8c26702a1 0x197c49b49738c9e 0x29be32f8bd8926f 0xf7a53fc2f913f5)) (q (w 0x13dc19e83f9010a 0x2b1430d85f489ef 0x2a0e1848a2c8c37 0x12f425b4a919166) (w 0x2a5e28f853e9527 0x2a6646d83f90fd1 0x150254dc32f0b81 0xd7c23d4a9f867a))) (q (q (w 0x15f654d857c9543 0x15fa54dc9df140d 0x24ca551c5491806 0x86a552c91f0aa6) (w 0x2a9e2cc859700d6 0x27a4357806b1779 0x1d1e3a385669557 0x233233ac0990ce9)) (q (w 0x170a558c7dd07f6 0x24ba55ac59901aa 0x1c9a560c91b0aa6 0x2b36004800d001e) (w 0x23b20f3c1e70a9d 0x163a2a7c8e90bfe 0xdec0254b0b870e 0x179e20885e6961b))))))) (q (q (q (q (q (q (w 0x6ba02cc49500b1 0x1256004800d001e 0x24a2587c00f0351 0x23ea58ac92d0bfe) (w 0x1bba58bc82d0996 0x154c31446ef8d4a 0x2ca621580309633 0x2792597c71f0c69)) (q (w 0x1c2a331ca070cc6 0x15f42ed4b43821e 0x2a4e2048a928afb 0x2d163268b850835) (w 0x1eb4255848d0c89 0x12363e289530e86 0x7725a4c2790569 0x2dac1ae81e706e6))) (q (q (w 0x2af655e805e86e7 0x168c18482671721 0x5d40ca88070f92 0x201455e85190d8e) (w 0x1fac32484bd073e 0x137426d833509be 0x201255ec05f101a 0x17542ce88070b46)) (q (w 0x1bd44ef86470b42 0x964529831b040e 0x1f2428c81750612 0x1fc41bb807f012a) (w 0x12f455e83e507d2 0xcd426f87eb0c92 0x17c40684dd09b6 0xfa41e08ac8957b)))) (q (q (q (w 0x146402f816b02d2 0x2af655e8b1100be 0x11ea56ac64915a9 0xd2c28c83eb02ce) (w 0xc241338c2c9623 0x20125a7c64902f6 0x81c108852b0b3e 0x29541a8842b0962)) (q (w 0x1f2423d8477010a 0x1fd40ba819502d2 0x136c19a85190fe2 0x1fe427f87fb09ba) (w 0x17c55e8afd101a 0x1164084876694ab 0x26e64dc83168ecf 0x1b0e12586c3062d))) (q (q (w 0x2af600780090355 0x3c0068009107d 0x23440e7888696ab 0x844373898096df) (w 0x2dc660485688dcf 0x29d2570cae10061 0x8444494a75839e 0x126c5954b7f9106)) (q (w 0x17c45287f50cae 0x2e3e32b895a9707 0x1b2e12586cb07b9 0x2e462d0837f0b19) (w 0x73c542ca850c95 0x22640e7891c9727 0x2e7e1bb8934972b 0x3340d683a11319))))) (q (q (q (q (w 0x2ca449a85f70a8a 0x2e7c19a845313ae 0x12dc56c8b1b1596 0x193c5cd4b9f8856) (w 0x9240288b2c9743 0x2bdc23b4b2d849a 0x2ebe10382489753 0xae25d8c25b0635)) (q (w 0x2ede05d8bb384ee 0x5740ac807b09d1 0x2eee0c985189773 0x260444981cf122d) (w 0x194c5cc4bbd849a 0x194c3e14b998a4a 0x2efe00582828f87 0x2d405981fd04dd))) (q (q (w 0x2e8e1628ba284df 0x12b25e0c33d07bd 0x8ec05a479f8f3e 0x182c07342418482) (w 0x1914323822b0bfe 0x188c115864281cf 0x1c1c4098319036a 0x277c07384d10a0a)) (q (w 0x12443258b7d0dfa 0x133438340e7892e 0x2f2e1698a12978b 0x1e725b1c30316c5) (w 0x14410c4bcf821e 0x172e2e58b5697a7 0x2f5626884cd0e15 0xa461488bcf0c19)))) (q (q (q (w 0x2f3e1248bd30499 0x2f125bac49716e9 0x182c18f4bc589a2 0x6c0ec431f8bfe) (w 0x75a00dc2490496 0x26f4285401f803e 0xb1c15f867083af 0x173c310864283b3)) (q (w 0x18860398158857f 0x6e33486ad0035 0x26f6474854f1475 0x16d2049c0931431) (w 0x1dd42c545b5877e 0x28ee1cf89869433 0x12ea015c02b03cd 0xe843aa4bd38862))) (q (q (w 0x2f661cf8bc28743 0x2e822d9c6a30b65 0x192a50cc5a31432 0xe542ce447588ea) (w 0xe642ce4bdd8b72 0x33045164bdf8b72 0x99c06c4be18a9e 0x17ec562843497cf)) (q (w 0x2fc6262867297df 0x19a2308c4410c21 0x17f45cb46ad8d5a 0x2fce2ba85da972f) (w 0x176a5fac4c516ad 0x19825fec8e713e6 0x168452b4c05841e 0x148a52bc9e9013e)))))) (q (q (q (q (q (w 0x8412785430422 0x1ad434480fb0032 0x2dcc139827710ea 0x3ee0e782b3056e) (w 0x23a44de80e71481 0x1684261864681cf 0x1a2639885d911ba 0x10240a08b3111b9)) (q (w 0x1b64591817306fe 0x1400380910202 0x39c293868906e6 0x254c3d688b70b02) (w 0x239c12b82510f26 0x5d412c87d904b6 0xc640bf881d0ff6 0x1bf450980fb11c6))) (q (q (w 0x26c456782fb11be 0x194c32586cd0dc2 0x210402f88ed0f86 0x21bc47589db11c2) (w 0x1cba073c8a11112 0x21d435a81c30eb2 0x84408c80ef04f2 0x239c07d80e711ca)) (q (w 0x2a3c128825b1426 0x1b34370867b159e 0x26c45be87c30dfa 0x210447089db0c96) (w 0xbec329886f1112 0x237c02f88ed1142 0x20741cf8c5c81cf 0x12f426184d511ba)))) (q (q (q (w 0x23761f985688d13 0x327a07dc31501f5 0x3102604c64b0dfa 0xfac2ea8c0b866e) (w 0x96c64e87c2982b 0x1f6404a8c1511ce 0x16842fe8c09030e 0xbec34486470c8a)) (q (w 0x26c456789530f5a 0xdac2b44c098ca6 0x26422b4c53f0a86 0x914330859f0682) (w 0x4645db8207041e 0x147429182791516 0x19c435a876f0ad2 0x95c12982bd10ea))) (q (q (w 0xbec534831904b6 0x1bf43e28721039e 0x2b3c325867b0dc2 0x26462c086531362) (w 0x1b8413b8bb70dfd 0x2245234bb78c96 0xb0415e820f0412 0x1b343e18249049a)) (q (w 0xbec0e78bb70c96 0x26440c280fb0ca6 0x238445b8c091192 0x1b340e7861d1082) (w 0x26c4567864b0dc2 0x150207dc65311c6 0x239c330801d1696 0x94412d8875009e))))) (q (q (q (q (w 0x92407782ef049e 0x2edc07d88e50422 0x26c4366867b159e 0x22dc47181cf0c96) (w 0xbec329884111c2 0x94412d8bfc81f7 0xaec12d85249323 0x17f4399863511ce)) (q (w 0xbec32986890c8a 0x291e2dc86e28d13 0x27ce29b89f30c71 0x27cc1fb8aef0ba5) (w 0x254c3c187c30576 0x1a2446489910ca6 0x254c3d6864b0dfa 0x23b407d85370ca6))) (q (q (w 0x1f0c15582488d13 0x464329864b0d9a 0x70c2d0872e9323 0x21d447386b50b62) (w 0x9e44c8825104b6 0x2394108811901de 0x2df433d8a8f0d12 0x194c42088e10c96)) (q (w 0x39c47680fb0a6e 0x2224450805f11be 0x2844f340e790de 0x3ee2938bdb16d6) (w 0x2f84344c1750a31 0x237e47688eb13b6 0x19a43ad852304c1 0x82400c86610cda)))) (q (q (q (w 0x24fc12482b7041e 0x9cc13b894f1396 0x158c4dc86f304f2 0x73c17d86530a4a) (w 0x27ce0ca85189323 0x3ea3ecc2590fb2 0x2c8a07dc8df136a 0x1400386d915b6)) (q (w 0x19ba1b9c52706e6 0x73405d875d041e 0x2d24545852105d6 0x23a44de827916e6) (w 0x2bfa46fc841116e 0x238c3e180fb06e6 0x272c4ae8a2111be 0x1f644c885250de6))) (q (q (w 0x22dc470884101ce 0xbec47589db0b02 0x2284444886f11da 0x2a8c0df861a81f7) (w 0x92417581c504e2 0x173c2a88c9286e7 0x27a455a85a1037a 0x3ec4738373040e)) (q (w 0x288450788df0a4e 0x238c4a789cb12ba 0x14944c886f30df2 0x238445b85810fb2) (w 0x194c43788891082 0x228447682fb01ce 0x149207dc9db11d6 0xf1c19a43738ebe)))))))) (q (q (q (q (q (q (q (w 0x73c3ec83728ebf 0x237e472821111da 0x1d6c2d581c30e5d 0x9dc330866d0cd2) (w 0x1cb417580ef04f2 0x7340e3895d0ee2 0xbec29283730de6 0x237c3ec872d8422)) (q (w 0x22dc4ed80fb11ca 0x21bc444884111c2 0x3ee45088ed01ce 0x150c2ae83d90689) (w 0x1d6c38785230a7e 0x1984336866f0cd2 0x272c49f82b70032 0x82413c827304ee))) (q (q (w 0x158c4dc86f3041e 0x194c3e1852506e6 0x2cba1a2c1cf05f6 0xf6612486c513be) (w 0x15761618bbb0ff5 0x210447088b7068a 0xd163ec858111da 0x87c30a85730da1)) (q (w 0x149c0da809f0a92 0x9e413b88e90cda 0x13c0e281cd038e 0xdcc17580ef05de) (w 0x210447088b70d86 0x257417d86531112 0x295a2b1c5250de6 0x181c2f445738a4e)))) (q (q (q (w 0x19b43ae81b50a42 0x7340e380bb0cde 0x2a2c13c8b731692 0x83c104857311d2) (w 0x28844ef8563040e 0x1bcc37a89cb12ba 0x210447088b70a4a 0x160417d86531112)) (q (w 0x1f641a2855d11c6 0xf621a2c8ed1112 0x1fec0c98515097a 0x194c1b982bb0586) (w 0x1574396437385f6 0x8443ec8373039e 0x39c07d834511ca 0x222442088e1116e))) (q (q (w 0x39e45088ed10de 0x83c0e681c702ed 0x125c28540fb8412 0x45e1088116868b) (w 0x14842f486110bd9 0x19a433886b50f3a 0xf66104824886e7 0x127a0f3c52703cd)) (q (w 0x167224fc6a90e72 0xbaa28ac2310476 0xa2c606855d8422 0xeec22286b10366) (w 0x25744ef86470c8a 0x75437986f506da 0xbec32f831b0f52 0x30413e41b38986))))) (q (q (q (q (w 0x2d2060c2ef05d6 0x2141ee41d580f2 0x18b4222860e84fb 0x2a3c2c742ef8c52) (w 0x15a22b1c51f16fa 0x29a22b9c6710ede 0xe1c546461184b6 0x20ac2ff882e8d53)) (q (w 0x1b16042824a8d87 0x23ea368c2c51029 0x2a02396c9330986 0x15c4f6473984b2) (w 0x1c1c1dd86468f53 0x11ba3e1c2bd12aa 0x1c2a3ecc321064a 0xffe242847f07fe))) (q (q (w 0xb04420c2630639 0xc2e377830a90df 0x29c2377c4c30c89 0xdec02448df867a) (w 0x1f5c1fb87e28093 0xfe44654295852a 0x238e28685110986 0x176a472c4c30ed5)) (q (w 0x1fca4a7c57704d6 0x27ea1deca5d077a 0x3455e499184b6 0x26f60e789d89373) (w 0x26b24ecc1f31925 0x26b6242847f09a6 0x276e12c808514a5 0x27b63f382c50fa1)))) (q (q (q (w 0x288618d831904b2 0x28524b5c25b12d5 0x130c3ed4a15870e 0xc244964a578fd2) (w 0x133c3854a8d9052 0x299c45f44cf89a6 0x1982269c3251172 0xf4c25684a90186)) (q (w 0x1bfa061c089010e 0x4cc40d43d384e2 0x7fc1364abd9196 0x14d4298862695b7) (w 0x2ede2b5863895df 0x303a1ffc67107fd 0x2f8632086450776 0x12b20eac26903a9))) (q (q (w 0x2df45ab89ef0766 0x2d8c5ea4bfd8982 0x303e03d815a9813 0x249260ac0e30245) (w 0xecc3d44a5f94be 0x305e07181268f53 0x2e8a60ec36f0d61 0x2642610c65904b6)) (q (w 0x9e437f49918cba 0x199c34881389847 0x5fc0c387ca8ccf 0xd161f983448d23) (w 0x309616b86150c69 0x18b254fc1cf153d 0x30a632f82c5090e 0x2352615c33d0a85)))))) (q (q (q (q (q (w 0x20b2616c8d30b46 0xb1446c46d18da2 0xb145664c31910e 0x10442f64acd92d2) (w 0x5fc53f4c3584f2 0x130c47a4a7f8cbe 0x8f40ad4c37924e 0x4dc3364c39861a)) (q (w 0xfcc5994c3b826a 0x10343804c3f87de 0x7fc11889b8881b 0x1c060e78a9683ff) (w 0x245c4908b191249 0x22c41088924952f 0x311e0ee8aa29633 0x23ea624c7bd17dd))) (q (q (w 0x2494499882d138e 0x84449049c79162 0x11ac2ec4c4f915a 0x31460c2880688d7) (w 0x312600784951891 0x314e3fc849b11b1 0xfe43f3849b0f91 0x314e286850f18a6)) (q (w 0x3156406849b1265 0x144428684c31531 0x314c2618c5498af 0x2143ed4c5598ae) (w 0x30b43234c579196 0xe7c36c4c5991b6 0x5f6224817c98bb 0x238a632c3f712b5)))) (q (q (q (w 0x315452b88fd0602 0x2904494430198a6 0xd5423d48e3925a 0x22cc108892698a7) (w 0x318c1d089ae98ab 0x2a8c1aa874f0ea6 0x1d3e471892a8743 0x360068009161d)) (q (w 0x1e841fe840302f9 0x254c5c78b2b147e 0xfdc3fc417d8aa6 0x28fe0d5859e91c7) (w 0x2c3e403848911cd 0x2282631ca0711ed 0x22c2244c7f50912 0x8145864b839706))) (q (q (w 0x1d9e0818766961b 0x2f9a5e0c4ff1781 0x13d45f84be78cba 0x25d632e897497e3) (w 0xa5a5bac4f916e9 0x195c1a242978caa 0x1d1e2988746868b 0xc7a606c5331819)) (q (w 0x14cc2d9431f834e 0x16d629985b48b67 0x146207dc1a501f5 0x6940bb4c69832e) (w 0x239632888e482ef 0x2caa231c4f508c5 0x195c0eb4c6b8ca2 0x30e27e80c283af))))) (q (q (q (q (w 0x320a00bc1a3002d 0x195c5ba4c6d8cba 0xd1627c834496eb 0x19fa27cc6510ddd) (w 0x14d418f467f89fa 0x1bbe17d8b98863f 0x1ce24b5c65d12d5 0x19645d147398cb2)) (q (w 0x2176327885c9733 0x1f0a27ac4f511c9 0x8dc4dc47c38ca6 0x239619b837c846f) (w 0x22824dcc5a31205 0x4cc417497f92fe 0x258c5208aa49747 0x25ce1fd897298df))) (q (q (w 0x22923ecc7d9116d 0x2b02450c8a1090e 0x1762637c96318de 0x31bc3a7457d8afa) (w 0x31be20287068e9f 0x31c6485848711d9 0x168c61681830e55 0x3662a9829701b2)) (q (w 0x19ca637c40118dd 0x25744d182ed178e 0x314c0fc83a0978f 0x25ca1d0c57b0ee6) (w 0x10ac25a425d84ba 0x25ce51b83348af7 0x241251bc9d716f5 0x31ce49588e7090e)))) (q (q (q (w 0x1b2a63fc8a11161 0x6ac55a46cb870e 0x32060c287f4956b 0x22b440382fb1795) (w 0x5145014bcb925a 0x18860cb8620828b 0x48a641c08f0f2d 0x562642c0df032e)) (q (w 0x1140594c8b832e 0x10f41438b42991b 0x2cac5fe86ff0806 0x4cc5fa8bf10632) (w 0x1bcc17c84c514fe 0xa1e3e2874312a6 0x29a417d84c30b95 0xb822e5c9530f5a))) (q (q (w 0xcc4550486190c2 0x69c2f64aa18872 0x1ac4c44b43834a 0x2a8655084769313) (w 0x186a420c2d11081 0x6b60d781bb035a 0xf9419783c315b9 0x17fc10a4ac7958e)) (q (w 0x325e1c388d09923 0x326606880d30bf5 0x326e0c381850f91 0x13a238cc17f0e31) (w 0x10542064c9d93ae 0x24cc01d880c881b 0x1b641ac852a993f 0xd66002839f14f2))))))) (q (q (q (q (q (q (w 0xc423d841f184d 0x14f402c862c984f 0x1bcc37b893f128e 0x30bc4a58401080a) (w 0xb4c324855304ce 0x23cc27e88d080b3 0x23dc27e88d48803 0x30be27e87da880b)) (q (w 0x112e22584fd0db9 0x205a36ec9f90ab9 0x18e45bd4a919522 0x2e7e2158b9f163e) (w 0x2a4654889f91459 0x2a42650c06507d5 0x11440924a9185a6 0x11e60a38478994b))) (q (q (w 0x316e19983c318b5 0x1fe2653c03b0ff1 0x13fc46c4ca989fe 0x2362475c8eb195f) (w 0x329e27f88d1194e 0x1502659c99f13a5 0x24fc2a983498692 0xf1c3d34cb58de6)) (q (w 0x1e9e563834b15ba 0x1fe440d85ff05e1 0x13fc46b88db11b2 0x5d40c9818f01ce) (w 0x123c65742f180be 0x39c65482f101ce 0xd7a178c05f0326 0x13f446d4ac786ee)))) (q (q (q (w 0x25c3cb4ca991fa 0x1c540e187128f2f 0x135c63786c10eb6 0x277c5078c5913ca) (w 0x1be42af86090ee2 0x1e1c4e686f30dea 0xc24133894b0b7a 0x206c58182d3091e)) (q (w 0x64c0c781950ff2 0x128402f864902ea 0x22d44678b0715fe 0x13fc46d8c2d1602) (w 0x2a540d7877289af 0x21c21aac35506ce 0x1f5a1b3c86d09fa 0x13f440f45bd985e))) (q (q (w 0xe9425a46c19036 0x81c2ce4713966e 0xb140e78ad48e2b 0xf0c08285d88f0f) (w 0x26bc3b986a70b7e 0xd52082c52d0742 0xf0e4d785bf072e 0x21344d783a306a9)) (q (w 0x283401281dc86ab 0x962b6854d06fa 0xf92011c0230669 0x14a41bb8b7b0962) (w 0x136c26e8c8f163a 0x48410082da90db 0xdf431c86310546 0x17c28c834d0ae2))))) (q (q (q (q (w 0x26bc1e085be8243 0x26bc56e47a78f4e 0x28f2438c3c1078e 0x131c4414a3d8c92) (w 0x226c43388930fa2 0x131e02f819502ea 0x2142634ad580fe 0x65444387d110ce)) (q (w 0x21412e44c780be 0x1f9c43f88b11256 0x97646c8933124a 0x22ca580c1cf0d9d) (w 0x5ec3e44b378612 0x32be27e88f4985f 0x30b62028c2d0b46 0x32e632484d31169))) (q (q (w 0xef2657ccaf11a5 0x32f602f8cbb9776 0x1ba2660c6891459 0x6c2661c05f15a2) (w 0x8bc20041b18a4e 0x15fc0f88261038a 0x1d6c0ef80390a46 0x2d3c24e8c6f1492)) (q (w 0x22d441e87cf0c5a 0x99c57d82c50c92 0x10142d18533128e 0x182c30485dd185a) (w 0x21143e74261948a 0x98427e8be71172 0x101452286090c16 0x28ac2c284ae84c3)))) (q (q (q (w 0x227c0378abd131e 0x28b429a88cb11a6 0x191c34d86f31346 0x192459c86f513be) (w 0x1bb2037c6c10612 0x6d401c81f1038e 0x13f442288f50b56 0x2bec02f870700de)) (q (w 0x28b429a86f71972 0x2ce437a89df0c8e 0x94436083090c92 0x6542de84590bb2) (w 0x112c30586090bfe 0x32bc2d48c2d0b42 0x2ce437a89df0c8e 0x64c52a849d0c92))) (q (q (w 0x1b041848a2d0c3e 0x1ba425e8ca910f2 0xb1402f851902ea 0x298c6618a4515f6) (w 0x277c32385a1185a 0x1b041848b390dea 0x192428c887902ea 0x291457d82c500be)) (q (w 0x1ba425e8cc31952 0x306456e82608073 0x277c50786470b42 0x1bd437b86f9127e) (w 0x28b452a85bd0de6 0x5d40c981951672 0x2bec16286490a32 0x1b0418484bd148a)))))) (q (q (q (q (q (w 0x32a402f86e910ee 0x330201cc0391986 0x1b0418480390896 0x32a437484bd10ee) (w 0x330c57d8a45058a 0x99c01d403980be 0x135c3fc8b030077 0x17c0ba8193032a)) (q (w 0x144a037c4ff160e 0x330c57f41f195a2 0x17f40d840398072 0x99c4e68a7d194e) (w 0x2c0c18480f5091e 0x64c0ca881b0ff2 0x13fc02f8175031e 0x13fc46d41b1858a))) (q (q (w 0x245c0a887de84c3 0x11ec48c8985104a 0xad436780ed039e 0x168c546440588b2) (w 0x19243228a970c82 0x17c0c983bd031e 0x1f440a888948897 0x10144458893102a)) (q (w 0x112c2fe85f504e2 0x1bdc4e589df128e 0x2abc18e86f30dea 0x1e9c4d785290dda) (w 0x12f401c86490782 0xef40ca818f02ea 0x282202c05f0326 0x10142df84f10a52)))) (q (q (q (w 0x101601c805f031e 0x112e0bc81810f95 0x146224ec09702e5 0x32d2202c05f080a) (w 0x22040e7878701da 0x5d44a589af123e 0x1fa4133889b058a 0x13c2257c05f032a)) (q (w 0x3841e08753094a 0x146402f8877095e 0x17c20287a7125a 0xef459c44058072) (w 0x129602f81750326 0x281c3dc86fd0a32 0x21dc495882d0612 0x101449989250f4e))) (q (q (w 0x101625e803900be 0x12be44a8b011231 0x101602f84050a25 0x2c54491815111f1) (w 0x135e36185ff08be 0x20942d185531479 0x28b41848a8d104e 0x74c29f44d789ae)) (q (w 0x147c3798059127e 0x24b448f894b154a 0x245444d89270fd2 0x29541d084d71262) (w 0x11641e784bd0f4e 0x6540c781750a5a 0x144c02f8193077a 0x1464202803900be))))) (q (q (q (q (w 0x41456e405980be 0x24ac4ef86470b42 0xc2425281510dea 0x20b458b87e714ba) (w 0x19240c78193032a 0x23ec202803900be 0x16449289331132 0x21fc08688b0820b)) (q (w 0x21dc495882d0b46 0x249408285170f4e 0x17c02c88fb1266 0x41c27940598072) (w 0x43661787ea820b 0x1e5c42681050359 0x2fb402f41518072 0x1fa454187ca8743))) (q (q (w 0x11341d0440588be 0x144c01c8871066a 0x3845fd445980be 0x14ac02f85130742) (w 0x1640a8845906aa 0x6e455a40398072 0xe6661803880b3 0x2b4401c803701cd)) (q (w 0x6ba01cc05f0a26 0x11ea0a8c529136a 0x227a1aac35102d2 0x21445a883d143a) (w 0xd9c23d8a33066e 0x5d457f8afb02d2 0xd9e02f81950b7a 0x116646b84fd11f1)))) (q (q (q (w 0xd5422fc3670801 0x32f45dd851915fa 0x2c4402f803915fe 0xdc073803900be) (w 0x13f6133866289af 0x247c48b89ff07f6 0x161646887df1232 0x24b45468b150c89)) (q (w 0x3645f388da8b53 0x277c50785a90aa6 0x192418e86f50df2 0x16a60b4868a81b3) (w 0x309c202842d01b1 0x9745578b9f08ee 0x5940b4816b0b0a 0x6540c78175065e))) (q (q (w 0x14a402f8193077a 0x64c16f85a916a2 0x17c2898355097a 0x106a06cc03909ae) (w 0x247448f891b13fe 0x191c2ff8a0082cb 0x63c0ba86491522 0x17c0c98a55097a)) (q (w 0x22040428a3284bb 0x101412e889b11b6 0x17c0ca818f02ea 0x1bbc458425d897a) (w 0x277c0b2825d1266 0x176c128831d0dea 0x14ac2cb8bfb0b42 0x5a423b8b1b0962))))))))) (q (q (q (q (q (q (q (q (w 0x63c0ba86490b52 0xd5425e8193077a 0x36401c805f0a26 0x6bc02c40d989ae) (w 0x17c06c851880b3 0x1e1c64788d081b3 0x13fc03780f504b2 0x5d407384c7160a)) (q (w 0xe402f81951606 0x64c52a80d911d6 0x1684377406f80be 0x96446d889f14c6) (w 0x39c58284ff091e 0xdf40fe804682cb 0x59447540478bb6 0xef40ca8b0302ea))) (q (q (w 0x64c52a84bd01b2 0x6c446d416580be 0x2c1c07384ff110e 0x1bc06c88eb02ca) (w 0x59613088ec80df 0x1be06c806f05e1 0x36640e84ff1035 0x1be02f806f0a25)) (q (w 0x235a0d8ca9b0de9 0x19da12ec8e909fe 0x59c561406f80de 0xe4037834b07d6) (w 0x17a0b3c05f0a32 0xe403784d710da 0x9b421881b684c3 0x176c0b185bb0976)))) (q (q (q (w 0x1e943cb837718f2 0x17c0ca839f1642 0xe4037867509ae 0x110c01c426184c2) (w 0x12c41f442df80de 0xbc61988b7b02d6 0x9c455480f501cd 0x14a4178435582ea)) (q (w 0x135c037803905be 0x207401d882485e3 0x63c0ba8309151a 0x63c18487cb00be) (w 0x6ba01dc05f032a 0x1e5c5e1816317a6 0xcbc1cf87a517fe 0xbc426b806f0072))) (q (q (w 0x99c64f416384c2 0x144a130c91f125a 0x281a0b1c05f02c6 0x5ac36342f18612) (w 0x29201cc06f0072 0x153c58a89471582 0xc6451686f70bfe 0xef40ba86490076)) (q (w 0x1e9201dc05f0326 0x98447640a582d6 0x63c0ba84050076 0x17c0c983bd032a) (w 0xc240d884a48077 0x24cc41689251256 0xb7c05280390076 0x1bc26b84bd14aa))))) (q (q (q (q (w 0x17c0c9818f02ce 0x19dc02f851302c6 0x1ccc60c8c2c8073 0x277c323845f0b42) (w 0x17f432483190dea 0xb0c0ba84bd145a 0xc2457d819315fa 0x17c289818f0d82)) (q (w 0x2dba01dc0391952 0xb0c0b78a2d0716 0xc2427f8259110e 0x2c0c0b280e7160a) (w 0x295419a8b1b01b2 0x5d425e84dd09b6 0x17c0ca8193031e 0x17c01c851302d2))) (q (q (w 0x1d9449a403b8076 0x222427f888680df 0x18d43df85f882c7 0x1c220b3c6130842) (w 0x25c56a8011153a 0x1f041f486ed00fe 0x6540ba816709e2 0x64c52a818f0aae)) (q (w 0x21341e18529020a 0x59e02f80390076 0x6bc0b48bdb1591 0x21340b3879700b2) (w 0x59e02f81050076 0x2a344ef8c5f104d 0xc7451686f50612 0x17c0c781750c92)))) (q (q (q (w 0xdc0b380e68363 0x8a0b3c05f0a26 0x8e02f84db09ba 0x17f415d81b11135) (w 0x17ec2f9863906aa 0xfac29484b106ee 0x5ac09083e9155e 0x2940ca8ad10b9a)) (q (w 0x295426d84dd097a 0x8c01c805f0326 0x17d2011c03b02ce 0xee31a8b2515e2) (w 0x3182011c0230dd1 0x147c29e844d066e 0x30b4655840108aa 0x15446548459195e))) (q (q (w 0x11ea090caff1436 0x5a42008aa70a8a 0x2bec1618aff06ce 0x48402f819314aa) (w 0x191c16d85a10382 0x24fc4ef8635164a 0x28b437986f50bfa 0x155c50d83091672)) (q (w 0x12f40ba86491952 0x2bec161818f0d82 0x48602f819314aa 0x48450d85a915a1) (w 0x72c0b7416780be 0x20f446888c91492 0x277c1fd8647116a 0x181c37a8267169e)))))) (q (q (q (q (q (w 0x28b418c8b070c0a 0xb0c1b28c890ae2 0x58c12e8ad10612 0x59c06c8b0302ca) (w 0x5d43248a1b0aa2 0x295425e8195031e 0xe402f81210326 0x36602f85130046)) (q (w 0x1d241d080e115c9 0xdc073802301b2 0x286c13f8ad0806f 0x36402f80370046) (w 0xbc445940238072 0xde40b88ab115a 0x146402f80230a25 0xc2427e402380be))) (q (q (w 0x17e13c88ac8073 0x36622a85271645 0x49409582a101d5 0x4861938c1281d7) (w 0x1b2a086c44b0219 0x236c47e8c55010a 0x58e01189270fd2 0x59632a864d1259)) (q (w 0x249c46d867f11f9 0x5be5d188fc82cf 0x11ea0d8cc6311e9 0x24aa016c02d0052) (w 0x24220e5c64d0c9e 0x265c180888d1732 0x97601189d30df6 0xc64128846b0de9)))) (q (q (q (w 0x20cc17d83bd04ba 0x986016835e84bb 0x234c5b782111509 0x61c287427f8046) (w 0xb7e011890b1066 0xc0646681870fad 0x1f7417d8ab109f9 0x1f8a1aac9051206)) (q (w 0xd9e17d8187140e 0x1f821bec1870fb5 0x96c373438b830e 0x4cc17f879e8743) (w 0xb9c50343c38046 0x1d0c3d6858d0cfe 0x2e843e289530eea 0xb9e01185a30c9e))) (q (q (w 0x6c2200c1851009 0x2d4c33941b185f6 0x1232202c4550812 0x13c21e9c02307a6) (w 0x306429383c713ae 0xbfc32983d28887 0x232c63d881b157a 0x2c8a225c4bd11b6)) (q (w 0x2df42048a8f14b2 0x8c1c3821114ce 0x117e09983d288b3 0x8c00a8459104e) (w 0xf0c4ed87ca88b3 0x11ae17d83870422 0x116617d84bd08b1 0xb1437e86891671))))) (q (q (q (q (w 0x207c47d888b0c96 0x17aa22cc02308b2 0x209c3f086730e76 0x276a235c02308d6) (w 0x23d43ed821105f6 0x65422a840908d6 0x116428c8bcd02ea 0x542258105097a)) (q (w 0x116632980230aae 0x31541c389f90f3d 0x116449388fd02de 0x8c00a844b097a) (w 0x15dc65f444b98f6 0x325456e859d0bb2 0x13c40ca8bad0782 0x110c22a844d0a32))) (q (q (w 0x112c63d84598aae 0x204412c81b28897 0x62c0c687f90fae 0x8c17d88b5119e) (w 0x11ae0118a688367 0x2b84120808d0371 0x12362ec83c70b82 0x11ac12882590fae)) (q (w 0x232c00a81b3020a 0x171422584ed119a 0x6ce01184bd0bba 0x1296197833109d1) (w 0x305a0d9c44b0366 0x9fc5aa8545044a 0x1234128826b04d2 0x11ec082801516a2)))) (q (q (q (w 0x6143fc80230206 0x13b40d981750602 0x112c4668833094a 0x19141288cb28367) (w 0xec1e385fd0bb2 0x2f34226852909d2 0x12f40b4825d08ee 0x6340c582fb1066)) (q (w 0x8444ed403b89da 0xea112c8f50fb6 0x2adc354403b8896 0x9642ec87e10b42) (w 0x89417d846b04a2 0x89617d8833097a 0x15742c78b9d0951 0x268c4ae83870422))) (q (q (w 0x123212ec0230ee2 0x11aa13fc105094a 0x89413f848d84a2 0xec00a81b30896) (w 0x61c4f0403b8046 0xaec2fe863513da 0x1bcc3d683170c8a 0xe2e1c58902844b)) (q (w 0x9743d68b8b0449 0xbec41984bd0716 0x2b340818c16844b 0xaec2fe8635077a) (w 0x1bcc3d683170c8a 0x9ac134825d92a6 0x89413f84c784a2 0x112c41984ed097a))))))) (q (q (q (q (q (q (w 0x5d417d80150366 0x131a0d9c0230076 0xdf413f802305f6 0xec0ba81b311de) (w 0x112c41984ed097a 0x6ce30a87328077 0x326c3ff81810fb9 0x17541188ada844b)) (q (w 0x13a41e3859d0bb2 0x131e252844d01c2 0x176206cc10501b1 0x113427483c7091a) (w 0xec22584a501b2 0x1454135825c891b 0xf0426385d904a2 0x36422684e9078e))) (q (q (w 0x20cc25284ed097a 0x5d417d803b0896 0x2e4a01dc023091a 0x58a12ec20704a2) (w 0x58e54c87e904b2 0x21cc2048c431019 0x226c13f825114ce 0x12f44938163031a)) (q (w 0x20cc47e890b09da 0xec46d80150896 0x97448f427f8046 0xf1c60c859d0bb2) (w 0x36422680e109d2 0x129400a827f1136 0x8c22588330076 0x2a6416f87e88077)))) (q (q (q (w 0x9f43f440d99216 0x97601188db1532 0x8c0e786c9049d 0x149c1e38c9c84fb) (w 0x20c4358427f9832 0x277c22283ef07e6 0x13d43a58b570dfa 0xb7e011864b16fa)) (q (w 0x28da225c2bb165d 0xf1c56e448d8a3a 0x135e17d8c58898f 0xb9a26ec2fb07a5) (w 0x139c54442e7870e 0xef4368810309ca 0x4cc32586fd1962 0x12f401d81cb09ba))) (q (q (w 0xb9c41344fd8046 0x1a2427e42e79052 0x13fe0118bea89fb 0x153e43b836518d9) (w 0x2434490892505f6 0xb9c191838710a6 0x277c09984a909ae 0x2df426e86fd13de)) (q (w 0x8c0e584bd0c96 0x14a44eb8b7b0812 0x6c227ec03b09fa 0x12f427e8585970a) (w 0x13f6011803b0396 0xa545ab83670715 0x8c5be89df06aa 0x24146218c5086ab))))) (q (q (q (q (w 0xd9e53385a30812 0x2484492834518d9 0x191c299890310a6 0x310c5e545a98396) (w 0x168c20489051256 0xbec32385a914ce 0x277c4cb84d709a6 0x192c5be87c50dfa)) (q (w 0x161425e80230396 0xec0e584bd09fa 0xbfc22f44fd8046 0x277c2a7881a88bf) (w 0x192c5be845f0dfa 0x20f445a88cf097a 0x235446c802305f6 0xeec619454f8396))) (q (q (w 0x14941158c0d076e 0xd943048895058a 0xbec43b86470c8a 0x153c2c088c11052) (w 0x1bf425e845f09fa 0x2df44ef89ef0c96 0xec0e587c50e42 0x74c078422b8046)) (q (w 0xcec29e8541102a 0x4dc09a85af0c16 0x191c3228c6d0aa6 0xbec633882507a6) (w 0x110c411880f1032 0x12f422f84fd0a9e 0x2df44ef864b0dfa 0xec0e589b1159e)))) (q (q (q (w 0x292229ec0230456 0x22f4427887706ca 0x1d74291878c86cb 0x24ec63686710676) (w 0x319c1b28553127a 0x30642d78533097a 0x19142d0860b0c12 0x16042ee84bd0c8e)) (q (w 0x2df44ef864b0dfa 0xd9601189b1159e 0x8c5898c4d1335 0x153c17d83648b0b) (w 0x8ac01d81cb09fa 0x31ec416422b8a7a 0x72c25e845f0456 0x9840b9422b8076))) (q (q (w 0x40c0c5826188f6 0xe3a1b2c9051796 0xd1431d438f907a 0x281229ec901109e) (w 0xcec61d888d03a6 0x24f431d81b5068a 0xc8c1c7853d0aa6 0x4dc22a84090952)) (q (w 0x16b42d7860b0a66 0x4bc1b28c670046 0x1bf41e986470c8a 0x2df44ef89ef0c96) (w 0x26c456787c5132e 0x74e0e582fb0046 0x202c130c10304c1 0xf4c0ba8185025e)))))) (q (q (q (q (q (w 0x24ac01182fb0b96 0x129413f81d31212 0x72c25e822b09da 0x74e27e85810076) (w 0x23cc381833b0721 0x16bc3058c19036a 0x191419483f50b42 0x1c846338c6d0c8e)) (q (w 0x2df43e286fd13be 0x22e42c084bd0c96 0xbec465884511e2 0x23ec47b81cb0046) (w 0x74e01d84fd03a6 0x1394273878f0c61 0x24841b382de8457 0x277c32385dd120a))) (q (q (w 0x1caa16fc02316fa 0x40c60d8173011a 0x240c2e58185100a 0x4140c682df0b46) (w 0x2df44ef82fb0c8e 0x17f411583550046 0x134c17382fb0c8a 0x117c09789df09ae)) (q (w 0xec25e84dd16fa 0xb7e01181d30c3a 0xdd4221887704fd 0x2bca16fc1d305be) (w 0x19142fe8c7b094a 0x74c26b82e705f6 0x2df44ef84bd08be 0xb9e011803b05be)))) (q (q (q (w 0x155c57982fb0e3d 0x2df44ef8c7b097a 0x17bc5fd43298046 0x1024254837f15e6) (w 0x2df44f784bd08aa 0xb7c19484a505ce 0xb7e011803b03a6 0xd44173c5ef0a95)) (q (w 0x8ac43b89730ae2 0x3343df432989ce 0xb7e32982de8677 0xd1631885450be5) (w 0x274c1aac25b0029 0xd9e011817506cb 0x1134229834508e5 0x1ee437e8366868b))) (q (q (w 0x12f422185190362 0xec1a2832911ee 0x198a0d8c2df03a6 0x9fc1fb88f506aa) (w 0x232c25e81b111de 0xb7c17d803b11ee 0x17f43b541b18046 0x193c25e855715e6)) (q (w 0x6c417d803b11ee 0x31ec01181d305be 0x1d5c37e836483a7 0x8c47b864f0a1e) (w 0xd7c0168bd0868b 0xdf44b3810308f6 0x13a41e4834502ea 0x6c425e8455089a))))) (q (q (q (q (w 0x74c47783f7094a 0xec16f88f71196 0x1e7c62a80148363 0x5bc4fc8927070e) (w 0x236c47e84bd0886 0x249a0e9c0230362 0x2df453389ef0b0a 0x15c417342df8046)) (q (w 0xd4420482df0456 0x1394273887712e6 0x23f446d84bd03a6 0xec0d8892d0cba) (w 0x6340b1801483a7 0x25420b1c0231216 0x40c406422b8046 0xf4046818502e6))) (q (q (w 0x58c115874d01b2 0x4143bf89a9027e 0x242c13f8927070e 0x236c25e81d309da) (w 0xec0d8892d11fa 0x155c202882e81b3 0x24b432e88fd097a 0x8c0d880d90076)) (q (w 0x4bc130416398f6 0x5d40c284ab101a 0x12f45be8b5713de 0x11541fb84090046) (w 0x23f40b184a51216 0x6c4496865d11b6 0x241201dc0d90076 0x86c2ce40d99372)))) (q (q (q (w 0x232c1fb88f682c7 0x74e1c38b408363 0x1024130c1051645 0xb9e1a9897c85bf) (w 0x240a1a2c02312a5 0x3fc09243558802 0x5fc40f436581be 0xdd6039899486cf)) (q (w 0x17d21c7c25b062d 0xef418e43918f7e 0x8c0998bc68793 0x194c32c893287a7) (w 0x9445cc88828803 0xec458802310a2 0x13b428c817509e2 0x11542a28b1c880b))) (q (q (w 0xccc22689d708e6 0x74a202c557080a 0x10243b88b7b0a3a 0xc2401b84ff0f5a) (w 0x22ac4598817115a 0xec25e8401113e 0x28d41784037880a 0x22cc40b88ad03a6)) (q (w 0x275c28e889f1156 0xec25e8405006e 0xbc62638cac806f 0xec00a8c211105) (w 0x13b2202c1750046 0x113422a44c78a32 0x22b420284c689a7 0x110c178803b1162)))))))) (q (q (q (q (q (q (q (w 0xec4518557006e 0x17f41c88634806f 0x12a44d187ad0c8a 0x205c1c386530612) (w 0x228c44f88ab1166 0x194c47e42f18046 0xec25e82f08723 0x115421784090a52)) (q (w 0xbc601b8557179a 0x22b43e983fb0071 0x227c45588b3102e 0xbc401d84bd032a) (w 0x267c5d8403989da 0x13b401c851885e3 0x101627684590073 0x101422cc97115e5))) (q (q (w 0x134c07084f1078e 0xdc01c844308aa 0x323c43b40378aae 0x10166228a668073) (w 0x110e44f88ab1706 0x131e134826b0261 0x22cc32984bd0885 0x2f3401d80370072)) (q (w 0x3202221c03b1146 0x227c45588a5080a 0xe42218833097a 0xec451803b006e) (w 0x14a416f8b308073 0x229444f88ab070e 0xdc01d8c7b1166 0xec451803905bf)))) (q (q (q (w 0x19045b0831e8073 0x283c3ba87ad03a6 0x12a418387411346 0x8c2d1838709fe) (w 0x13942738972880b 0x1eb40eb8a2e8887 0x1ddc3b889970f06 0x75e01183f70b46)) (q (w 0x22940eb848d03a5 0x22c420284090886 0x227c45588b3115a 0x74e2008537097a) (w 0x74a0ebc3f71241 0x74e01c80370076 0x75a194c4e50651 0x8c1f083df070e))) (q (q (w 0x36606c890a83af 0xfdc4f2822b0f05 0x229400a838704b6 0x227c45588b3115a) (w 0xbc4503422b8046 0x74c194822a85e3 0xe401b803b097a 0x37201cc03b1146)) (q (w 0xe416f40dd8ca6 0xda01cc03b1146 0x147436c403798f6 0xcdc1af8543000a) (w 0x129422a847b01c2 0x73c15b80ed159e 0x26c436d82c51152 0x5401c803704fe))))) (q (q (q (q (w 0xec45988b10c9a 0x38601d88830046 0x21442ce8251175d 0x11520e9c3c1078e) (w 0x540e781d308b2 0x8c45483c1078e 0xec441864b0d9a 0x9fc26984e901c2)) (q (w 0xdc41984a50072 0x73c44a40378046 0x5fc48240399232 0x8c36b403b9052) (w 0x1154269872481c3 0x8c23341d3806e 0x9fe01185108457 0x12b216fc0230a19))) (q (q (w 0x8c25543298046 0x101601184a886bf 0x142a221c0230a1d 0x8c23644598046) (w 0x11b6011846e88cf 0x260a234c02308d1 0x8c1ee446f8046 0xf7e01183de87bb)) (q (w 0xf821edc02307b5 0x8c4fe43e18046 0x12a60118b3c891b 0x2902255c0231655) (w 0x8c5d344ad8046 0x135e011895689a7 0x26c226ec0230c95 0x8c5be44e58046)))) (q (q (q (w 0x13b601187c489cf 0x2eaa27ec0231735 0x8c21f44ff8046 0xcb6011832c887f) (w 0x1aea157c023055d 0x8c00a450b8046 0x14360118a6a802b 0x256a088c0230221)) (q (w 0x8c08c450f8046 0x79601181e48233 0x2582288c0230ce5 0x8c65b453d8046) (w 0x153e01188728a97 0x2e1a2c2c02316ad 0x8c5a245a98046 0x16f601186fe8b57))) (q (q (w 0x2e3a2dfc0231731 0x8c5d045c18046 0x17360118a188b97 0x217208bc023022d) (w 0x8c30845f38046 0x181601189fa8bf3 0x158a308c02317e9 0x8c63545638046)) (q (w 0x18ee0118a848c3f 0x2ff2320c0231379 0x8c23a46498046 0x192e0118a7e88eb) (w 0x2642331c0231841 0x8c61146738046 0x5f6011817c8cef 0x1c6a33fc0230e9d)))))) (q (q (q (q (q (w 0x8c4b1469b8046 0x1b0601187d88d77 0x2182361c0231921 0x8c10a46c78046) (w 0x1b260118c64842b 0x24c2011c023050d 0x2b440e942878ca6 0x1b2e1618a7483a7)) (q (w 0x23b236bcba508cd 0x194c44d46e78ca6 0x1bb6329880c8dd3 0xf0a37dc653123d) (w 0x194c46d43c38996 0x16ec28a85d88dff 0x1754309875e8a2b 0x2bc42fb471b8c62))) (q (q (w 0x1cee309844d0c6a 0x2be437f833d0d95 0x3d439d83350782 0x64c37686e9002a) (w 0x15442bb856b0df6 0x1b9c28982870e36 0x31ec2ab46cb8a32 0x26a2365c5130d96)) (q (w 0xdc42681050f2e 0x1bb614385130d96 0x14a405087b50669 0x1c6c2b585190dda) (w 0x1b2c01b814d0aae 0x53632982870a26 0x6642ba834b008d 0x20ba023c8770336)))) (q (q (q (w 0x21340238653029a 0x1b2c14380370a32 0x194c43240478a26 0x2fcc03881fb0476) (w 0x15d431886390c2a 0x144c143804715a2 0x144c42884f0808f 0x6661c989ae829b)) (q (w 0x56a0cdc25b0029 0x126438541fb80e6 0xa8c16d42878926 0x124e19b83de85b7) (w 0x174224cc99904fd 0x1d343c18443077e 0x130422143bf87fa 0x78c12446cb87de))) (q (q (w 0x1b8c11d8b4683c7 0x126624c82e08477 0x6a376c1ed0e8d 0xbd418b401b83c6) (w 0x83c33681b5057a 0x92c0e381cd0412 0x78e37e86cd049a 0x29c186829f1909)) (q (w 0x37c0ad815d00f2 0x1bec25e8aea8df7 0x24a41a287ad1262 0x78c128831304b6) (w 0x4f40b9807f09ba 0x216c46189110172 0x21f445788970cbe 0x5fc41581870fca))))) (q (q (q (q (w 0x1bee0ba81851012 0x1bfe048808d0e21 0x1c6e22c83450e99 0x17544a385511851) (w 0x1d060ab80b28e77 0x4fc388803f024a 0x1f9437d86ff02e6 0x20240bf882b030e)) (q (w 0x119a37dc175030a 0x1d8c524848506d6 0x29223a3c5d30ba2 0x191c32284690882) (w 0x1d1c28385090806 0xbec29282bd0582 0x13b44cb8ba504b6 0x1eb43c184dd0dfa))) (q (q (w 0x230c498865f068a 0x40c47480ed10b6 0x21f449481851012 0x1d2608d80b28e8f) (w 0x1bbc37b85a10e75 0x18d449782c50a4a 0x2d40598251023e 0x56425e89c91262)) (q (w 0x22bc3a3874902b6 0x1c444748073027e 0x3f408081030dfe 0x20ac3f288970df6) (w 0x6140bf81871012 0x121c38d46ef82ea 0x120c19446f78cae 0x1bbc34489068df7)))) (q (q (q (w 0x1bfe4ef84e68ddf 0x56a388c6fd09b9 0x15fa38dc073027e 0x84427f473b837e) (w 0x1d3e1848bb08e8f 0xea23abc41101c1 0x194c45943c18782 0x19ec54586e88ebf)) (q (w 0x20bc0b785110e8a 0xe44208865313f2 0x20cc20080dd008e 0x1b9c28984bd0ebe) (w 0x3224568416f9066 0x11c2ee851302de 0x63c20080dd1066 0x2fa20b7c8330a32))) (q (q (w 0xe462898519089a 0x28a2288c16f1066 0x1b9e3b080af0382 0x18d430c81c104d9) (w 0x1f041f486e7015e 0x2b44288814d066a 0x32ac0e9851910f2 0x32242898a1b0aee)) (q (w 0x20cc02385dd02de 0x103a023c0dd0802 0x37631c80af8aee 0x5ca0b7c0f51129) (w 0x2634318426d8136 0x1c9421944018e66 0x10ce2b58bb4881f 0x220a288c3451879))))))) (q (q (q (q (w 0x18665de88a90c82 0x11b2373c41106bd 0x60436346e98822 0x1d1650784fc8e4b) (w 0x11b222fc4cb08bd 0x29cc27344cb974a 0x1dae5f184dc8ebf 0x13f23b8c39f0975)) (q (w 0x130c16f477795ea 0x1e3606f815a8f0f 0xb6e31882db0c71 0x2e323cfc77509f9) (w 0x1e9e2d1864f068a 0x279a3dac0950f49 0xe4e1f483eb0726 0x9fa3e2c0bd0cd5))) (q (q (w 0x131419447cb87ee 0x1f5e0f58c108f9f 0x1dda3ecc72109d9 0x1bfc3234777870e) (w 0x1f861d9838c8fb7 0x1f9623f84850e15 0x299227dc7d909f5 0x1612404c6f30f42)) (q (w 0x1f3a408c65109aa 0x11c30247cf8266 0x1c561bf87149037 0x1b5e19e86d709d9) (w 0x16a23edc2fb0fb5 0x2ccc115481d8bfe 0x148c0e88542903f 0x20ce28f89189057)))) (q (q (q (w 0x163a422c1d30a25 0xb14458479f8f3e 0x217611f8b3a90a3 0x922430c27909fd) (w 0x273c658486d84b6 0x11c31d48719692 0x11b421e841c90e7 0x1c44658441d88ce)) (q (w 0x11c45786ef1262 0x183221ec897058a 0xbec3ed86430892 0x1d64306c3450f5a) (w 0x32c415e86a50f32 0x94412982570de6 0x216c488846b068a 0x22bc44b80150dde))) (w 0x10f6498843d008e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600871),(7,98967590600851),(8,657604719695413264),(10,46),(11,24846642993039092099235815724867576661325478240270),(13,411078048925822023393198867443441444667426),(15,10847144907794660253719),(17,21269940092461194271025220169612132381),(18,132506654941382),(21,8523413693231168536719),(22,14429577351),(24,14430126215),(27,1094496220117393614),(28,1080990361922691111),(29,1080987066341130273),(30,12987016787981905813536),(32,12618090910408166268950),(35,129),(36,1049431081818857606),(44,1080993112984207494),(47,1080927140004159539),(48,13892804747),(49,1040455773166624902),(51,1058470171004977307),(55,8966158071747718054092),(56,136905372827849),(62,1121528813870399654),(73,127007485730951),(78,1049465171377447046),(79,136905574211810),(80,133605831221461),(82,129207314800801),(87,136905372410025),(96,52174511276858908223245567086349860904),(97,64640729236572871077548868048787881999),(106,129207784546474),(108,1080992568462647392),(109,1035951066040360999),(110,136905372795049),(112,576511335945879578),(115,1753174),(117,64078972100324597892792456),(119,11585118260682304167978),(120,29922832695026112912244742),(121,12322934001327489499150),(125,247607957310063223079140941863),(130,16309215379),(133,117657945956491),(134,85772108693537),(135,15089945614031377539106),(136,827016490278240978391219650574),(137,13577380161132188991535),(138,13577312604388730871887),(139,4722848401019082522671),(140,68723436568618),(144,32040297801453765893636102),(150,6789217058629136621704),(152,98967590600762),(161,1950160347168391206),(162,986399382491603083),(166,8892344073305158189212),(167,11693295535792812055505823179131254668426733699104),(168,1053967121267179658),(169,212523165492200682788326650029407069528578917757329434),(170,213862662881379),(177,1062978718233100426),(178,16107184249),(179,104580717454789896468922394),(183,1080925489058750487),(187,2028404386284037923462673126735878),(190,174245177351909006016041879820547385737248),(193,120410415939723),(204,1040451924875927757),(205,925745),(206,15100747921),(207,80273610948643),(212,91819019944070),(213,94018043199622),(214,1117026308049682566),(215,124804368777350),(216,8855419053355559501905),(217,1121529914053157045),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(225,194621209362531),(229,136355549028477),(233,8486515705333017067720),(234,8892109854235006476430),(235,827016490425324027076103684110),(236,123617129618052973334986786),(237,129206509478030),(238,11275657350),(241,589390329183402363656569190938310137233422),(242,4722780864068108902429),(243,73450914551752541345202310),(247,1094503917571063974),(248,15101288648),(253,66496823744058005491163275),(255,128105185681579),(262,145657470096019569166547312004427082432546),(266,316950433269001832383797231648),(267,2150183021712667094620374800023562),(268,10994736881380184383498),(269,11544125578),(270,15704883371),(274,123155504037921),(276,86322065752118),(277,1540279456911474758),(279,1094503917638443174),(283,130304208887976),(285,136905372786861),(288,1067448230181216398),(302,100952906644966426995671087),(304,133605831139538),(310,62265583361893805205831814),(311,8855211862487154671756),(318,4722830383870988599310),(319,12987084341976047943712),(321,12081062034),(322,16241819827),(323,123314123386405014953541657),(327,995415378779332754),(328,2434178864865948503441732438204450),(330,1080977169931051089),(331,13577348635934797389872),(334,1094498968963571858),(340,1008926723457204320),(343,1504253408134668358),(351,63145794043468081231188187460934246448),(362,123159933321309),(365,136904768290968),(367,12987084341976316444704),(368,11806492698715896414225),(371,118210990121095),(375,7627107077052457967525339045756980),(376,316950433158366403935934472224),(382,981868841540862042),(384,1008919575892967457),(389,2515266397298923014271456770277404),(399,37783396502000237560561704),(404,1558296054712582170),(406,7708172398800220013494626989596701),(413,12416606359),(418,3383424),(419,12027736546106405347334),(420,13208837113166275862566),(423,720662262109593742),(426,1053965468308422689),(427,2089335797133173826439968242941962),(428,8929282597998270988423),(431,1558296054712647706),(434,7932820613957418115208),(435,981870487184031777),(436,9003105606939157643476),(441,4125806661722910743014263376384913609589063714),(442,60149963191080102610976907),(446,981863890114265121),(450,11806425144171730042905),(453,1053965467771551777),(454,12175256455500821782538),(455,11806492730052850417711),(456,15101255893),(457,1040451924674601102),(461,16711065657),(464,34156139382759041467277326),(469,8634062630277010899082),(478,16644243513),(479,124524082295749764014538784),(480,995415378242396298),(481,4612095886679368613917),(484,11807033183453174956064),(489,1022612225890252600466699935773),(490,8670987641972084301962),(492,11142099159290017587238),(493,1504246261309063238),(494,1504246261309063182),(495,1504246261309030414),(496,1504245711217672206),(504,13577366650333038239821),(511,136129065463174158265326177157794008154129),(512,9187577559522016379086),(514,1558296054712647754),(518,19109680895795185690677187267669344262),(519,73148498570860252624437448),(524,1085496717980950733),(525,14020088512500852293692),(526,846853145309220564801958363154),(537,75264524642109967228846280),(539,1089992620221554834),(542,16242319474),(543,846853145309220565352855535686),(545,12987084341976316379168),(547,1116975727226069046),(549,114857139918467956908458041),(554,1035946125889749192),(555,9003002017000365203609),(556,12987084341976316444752),(559,8965694149300729634845),(561,2596433184796295188168745448374294),(563,1540279456911376406),(564,1540279456911474710),(565,68723436552224),(566,1540278906820018198),(567,124523824041332732282142752),(570,576493741612023834),(572,120960977641619),(576,122408203798455938494070850),(577,2028466291749516073564784185065478),(580,963853889651286074),(582,68722698223645),(585,1504311682318065678),(586,124806650757288),(588,316941969755170280864213106705),(590,932333094131908747),(591,2434136767347830231678982132613144),(594,123160135155913),(596,316950432973831408656149200956),(597,576514084792107040),(598,563016481593032760),(599,93700606493183583889801263),(601,129206173646957),(611,1085466478122246202),(613,1932092074401251350),(615,123314123386407213708361757),(617,576491542320398358),(619,576527280542253112),(620,2515266406971510306941989988876316),(622,3539072),(626,3440768),(627,3408000),(630,3506304),(631,136904701190297),(633,133605092409491),(634,563013731606028348),(635,100949106403997718168330257),(636,14020088509750865256508),(637,38689574294820702671994959),(638,3473536),(639,576493191252230170),(641,1121523315976560841),(645,454634856505781752285016908601761049657410),(646,846849518089030855946956030024),(647,576514084523606048),(648,70372502667296),(650,132506923385005),(653,1085497818096500936),(656,194620672491619),(657,194621209395299),(658,1441220604195176496),(660,15705358563),(661,16242229475),(662,16242262243),(668,132506856521931),(670,4722884455657577693222),(677,576524531696156754),(679,53330005327897),(683,121510666248348),(684,15100780689),(686,11585037196439035723823),(689,4722884455657577725994),(690,13282160193960348811304),(691,13282196222757367775272),(692,891425031574052344718489354278),(697,487304290122605574901487157182466651111458),(700,7416311777694326096017),(701,1094495670428688586),(702,74962293200719305290121384),(705,1121528813870399656),(706,576514084792041504),(724,576529479565672540),(725,563016481593065532),(728,1121528814205984944),(729,277331515939561726010775109666),(730,307042076882487431396084695084),(731,13429788193594314203180),(734,576493741612089370),(735,66524144861216),(736,544988887132012576),(739,1094495670428213395),(741,28455182449),(742,563012083009732650),(747,1896078671618916402),(751,1121529913650512103),(755,13651113095330339184727),(757,11806479189566281744401),(760,8707921672962785788108),(761,563012083009585200),(764,563012079788089376),(768,1950089428668301334),(770,70372771102752),(774,921066079466777105720622407732),(775,13724936101522781667380),(776,4722803382066648186909),(780,91282533493029285021474830),(781,1117026313418735794),(783,563003285909995552),(784,56825306493165181198278795),(793,136904768422005),(797,576487143736950822),(800,4722830383871055749134),(804,4722803382066446860314),(805,53330273763357),(816,14351864145614343323654),(817,544997681010171936),(818,14499438098204019736582),(819,163425615864559321056148537350),(820,14315123789751604543522),(821,2312442300355490579888528234397714),(822,14942159955973048975366),(823,15089733908562725388294),(824,15089887040847405711394),(825,62126433886240),(826,13893181575),(827,4722884429816101527578),(828,2810167),(829,3547451),(830,13893189647),(831,614091408353108355086780399672),(833,3318031),(835,3481873),(836,1843233),(837,128107534688406),(838,3121495),(839,3186971),(840,85771571437601),(842,3318043),(843,3350811),(845,4722911480553876947000),(846,3514653),(848,14499591230488700059682),(849,14647165183078376472610),(850,14794739135668052885538),(851,127008023109774),(852,109411771653779054783848495),(853,990912324880752787),(854,10884029392041627942946),(855,1094504467595583690),(856,297140974714950986839901093940),(857,1094492920844198035),(858,3187043),(859,3186987),(860,3252585),(861,576527279736946744),(863,3350827),(864,188030850195478),(865,2596457950851484390713205973286944),(866,11142189231282564972561),(867,576491541783379985),(868,4722875442959758254112),(869,106390194929469433955590176),(870,3547439),(871,1396182408629731366),(872,136349911293980),(873,1121530463137849543),(874,16711614581),(875,4722830402015615115286),(876,129207784521866),(877,3449143),(878,11585257898659300130863),(879,3449175),(880,3547447),(881,136905372827879),(882,3416379),(883,12765664863547799822362),(884,12618090910408099020822),(885,2842939),(886,297137347494716231541116469282),(887,16241279009),(888,80273610948709),(891,544988887400505424),(893,470967413034733159802024464445375066095622),(894,3547457),(895,3121280),(896,108203104088588605979025455),(897,3318091),(898,3318099),(899,14942313105852063088706),(900,1035908187906162790),(901,15052993570294320398402),(905,8117553796213143863435),(906,129758143275051),(907,1080944184179867760),(908,5756041752418271895585),(909,8117288054694178070667),(910,74962367014719950362837190),(911,14020628948305098539068),(912,3514703),(913,3187027),(914,576491541783322641),(915,1116972981198831736),(916,1058462474557808840),(917,1053922586415644778),(918,1117012562409168989),(919,13355929156955920621615),(920,129207784661199),(921,136905574195431),(922,4237315833064303522959802078134545244209348674),(924,11806461172968749006865),(925,1117024664621220021),(926,13892722759),(927,931005871208139946035394707552),(928,48362825760364177378099336),(929,3514715),(930,3022976),(931,4722848400468722704410),(932,48362678168397189192204428),(933,563003285842886688),(935,96718788498665282604367901),(936,8892398125847945208020),(937,127008023134415),(938,116009685147786),(939,4722884447410435317786),(943,576524531696025650),(944,123707474739368),(945,12987070831177098764368),(946,1040449725651321031),(947,118207634554904),(949,70372771168288),(952,1058466323049865370),(953,1040455773166624934),(954,3481963),(955,4722852930459380867114),(956,16174129201),(958,1085494518957547718),(959,15503908999),(960,136905573687442),(962,113809588076679),(963,106390195055573522862243872),(964,15053101674829869383732),(965,2150183023526277184971203076702218),(966,66496823744058005826723980),(967,1121524415823773900),(968,3416435),(969,3449203),(971,15772278923),(975,576519582752784426),(977,136905372541043),(978,129207314800782),(979,563013732679901244),(980,262473514573408822846990909467),(981,1094503917571096746),(983,15503909071),(984,1950089428668399638),(986,129207314800785),(989,100949475365906288218857546),(990,98968060395688),(991,12416606354),(992,15101173963),(993,284361177655804617240852458975203653532041354454360098),(994,2312442300355490579888528234397719),(995,11806492700365767835677),(997,106390195001530327132397600),(998,114852675792881974466011165),(999,12765583798203610259485),(1003,2271889873848535090615370587144226),(1004,2744448),(1005,576529479028670523),(1008,12175256457150223441930),(1010,123314123386405015691821122),(1015,684627416971264024),(1028,15201202550773226143769),(1032,563003285104230429),(1033,1441220608355901472),(1037,4026925088),(1038,4722929499351238410332),(1039,465522895143708307142464802077541291606022),(1045,886472062269703258505560317959),(1048,14020966716625668972576),(1049,8855473046524315656291),(1051,80273610948662),(1053,80273610948666),(1055,927821796849270862),(1056,11806492734449621663761),(1057,14315123807345938333762),(1058,1035951623783432392),(1059,981864992377716826),(1061,1008886590141939808),(1062,14430101639),(1064,136343334625335),(1066,14430126227),(1068,7564079388915934544008),(1070,130307833176253),(1072,4722884429266077171738),(1074,98967590600828),(1076,12618009843415447429145),(1078,1360149213027319846),(1079,11806492698165737947153),(1080,316950433231937187657113927702),(1081,26391433527334),(1082,14315123789751940145186),(1083,123709890822301),(1084,15101132957),(1085,11806492700365566509081),(1104,1008923972396064826),(1134,891353100192605840606174502952),(1135,108202661326189092844003375),(1137,7600743167640612773912),(1138,127556838817863),(1178,133605361377478),(1179,616566985867709923647262515232),(1180,12322934001327489499206),(1184,94902890714777104454901799),(1185,9150621011627119288416),(1186,123709286867144),(1187,3449209),(1188,3088705),(1190,1094503917638443206),(1191,136905372278929),(1194,14905419600110645796898),(1196,1121529914053189863),(1198,3383611),(1199,3481959),(1202,1058466873409683663),(1203,981868288160776225),(1204,98967590600758),(1205,13577312604388260962351),(1206,11142297321521979711530),(1207,2515288693821595256373964144181282),(1210,1441214006924009504),(1211,8855419025868775497821),(1212,1080949679992578107),(1213,14430027911),(1215,1117010365533331514),(1216,11142315338119512449038),(1219,120960977551507),(1220,13892935819),(1221,1121529913046376658),(1222,1049465171444646094),(1225,133605831139541),(1226,7342524800849396482188),(1227,3514721),(1228,2892097),(1229,8966198612941531087050),(1230,3481935),(1232,37783396492986987569217565),(1234,8634058125027981770890),(1235,8634058125027780444298),(1236,80273610948732),(1237,86322065752122),(1238,136129065544308750253478729796626371854365),(1239,127008023109834),(1241,297137346941367964621597106216),(1242,15503843463),(1243,3481903),(1245,120410952876179),(1247,123709756276893),(1248,815237854485643400),(1249,84122774093878),(1250,15101296785),(1251,94909827478771120194125871),(1252,134706416558269),(1253,3383607),(1256,968390482010407065),(1257,1441220604195110944),(1258,3088727),(1259,133605831188693),(1260,1044962122311016615),(1262,1117015867252219958),(1263,3416445),(1264,136354475016249),(1265,130306826453197),(1266,13577366650333239574576),(1268,1094504467595583658),(1269,1414224295265525810),(1272,1896072624640409638),(1273,1843345),(1274,136355549806721),(1275,990912328639307915),(1276,10469482555),(1281,986399382491603098),(1283,14020088508102268911676),(1284,132506722082989),(1285,118211795402899),(1286,16174620839),(1287,3481969),(1288,118211392708743),(1289,1441205211099496473),(1290,104576695564622343550132250),(1291,129206173802669),(1293,136905439903965),(1295,120410080493651),(1296,96723215802819613026541600),(1297,132503567728809),(1298,118211392684167),(1299,16644513965),(1300,101716705247376),(1304,1035947767102824487),(1308,616564261504849560192244039702),(1309,1058466873409659027),(1311,8670987639219748421766),(1313,508960090381549647),(1315,1121528814138876109),(1316,2535581007851665260734022372622370),(1317,78620316352528),(1318,136904701657257),(1319,11142315338119445266446),(1320,1117021357562339383),(1321,38687840053155602192662542),(1323,981863890114289680),(1325,13577312604388730871855),(1326,136349642858551),(1327,136355146301483),(1328,12212194965348715659298),(1331,4722848418613416312911),(1334,14020592919508079575100),(1335,616566985867709923647262523424),(1336,13208332681418425950255),(1339,129207784136843),(1340,1058466322848465038),(1341,129207784038539),(1344,11806492734450561318944),(1347,13651108582383788974135),(1348,1040449725651320982),(1349,11585073225236054728730),(1350,131951865233469),(1351,3416427),(1353,120406858768467),(1354,118210788909194),(1359,108202698242195238399959087),(1360,599232500292500697545736077446),(1361,9150666051479267508390),(1363,129758144512172),(1365,1094504467595583665),(1366,2028466290842674116885172300431366),(1367,16107307057),(1368,8265069165717538734161),(1369,131951059410991),(1372,13208990287230585815110),(1373,1062978718568890507),(1375,127007486189710),(1378,133605831123122),(1379,1049465170840576134),(1381,1094495120404332698),(1382,1116991675178483769),(1383,3449191),(1384,123709890977992),(1385,720662262310920328),(1387,118211393175753),(1388,120410617782426),(1390,1117025214578606280),(1391,8265109701964690702432),(1393,136905439903956),(1395,113643749955257344492765209),(1396,1843351),(1398,1085495069049110695),(1399,1693423836756484184),(1403,98416425255046),(1412,15101296793),(1413,13355924648408021327914),(1414,128103306305670),(1415,8855401009271242760281),(1417,9150679564477508780242),(1420,1117021358501781547),(1421,133605361377430),(1423,1094498968963555482),(1424,129207314800838),(1425,133605831098514),(1426,16712106153),(1427,1094498968963571890),(1428,133605361377415),(1430,3367548648892260790728930442054176270729756678),(1432,563003285842837578),(1433,2028466291749516060052333485178886),(1434,1099011915513651410),(1435,4094115869),(1439,8966104026352293486731),(1440,13356005721448725102666),(1441,203417369329699),(1443,136905372786864),(1444,11437499272096421175318),(1445,16174678121),(1446,16174096433),(1448,132506856521949),(1452,1040449725517127830),(1453,12685041810),(1454,900821639964467334),(1455,13893157009),(1457,15089999657227509891106),(1458,981902926401323098),(1459,1950088878576943126),(1460,16617114724944771795730637837180223498),(1461,127008761233542),(1462,11806492700365230940177),(1463,1035941169227751463),(1464,2434166482744992868098160277864488),(1465,11437499272096421175334),(1466,12987052816778052313120),(1467,130306021105806),(1468,6789122481387425939603),(1469,1117026313418997970),(1471,128646484713515),(1472,6288294741278460835101375423963174),(1473,9150593950445526794272),(1476,118207768813703),(1480,1630433370859986986),(1482,1117019159478525991),(1483,1666466566462398514),(1490,3514711),(1492,968389380619190406),(1496,11806492730052850343968),(1497,11437247068317056942099),(1499,136905372786872),(1500,4543799557155107736773363735101585),(1501,1843353),(1503,12081062027),(1504,12322888959833724805134),(1505,13893189767),(1506,122408351372412926619615298),(1508,130307229122760),(1511,747805852612901954708832616486),(1514,123315045737123898500644930),(1515,127007486197961),(1516,129207314800775),(1518,1085496716705767594),(1519,1085496717511073962),(1520,4237315833064222388369022851401518292576829506),(1522,121510733349021),(1523,1657386792259280913),(1527,8966135553199758000274),(1528,12765583798204147130397),(1529,136905372541104),(1531,940873120095320660024565923891),(1532,120960977617043),(1533,1080993118353596618),(1536,127008761372879),(1537,127008761258150),(1538,963137300016976988774896648198),(1539,2028466291749552967052931537059858),(1540,2535548817784198423396314847182882),(1541,1612416773058781222),(1543,66498483964537087903039633),(1546,55617266144289887205113992),(1548,73450951463264434129682638),(1549,127008022642823),(1550,2434178864865653283477311055216692),(1551,113813011087375),(1554,136905506594969),(1556,13872496536165609562167),(1557,13208332681419566997542),(1560,136353266909241),(1562,111829881506892948957519927),(1563,1053962166686457949),(1564,66497893758800371213615252),(1565,122407096840672632358789126),(1567,16617317566374386972368890591663177734),(1568,1612416766616059942),(1569,14430126233),(1571,9150666051479267508358),(1572,8966099522201434030248),(1573,1666456664415027250),(1575,1080992560945946667),(1576,1080947480969617441),(1577,127008023109782),(1578,128651182333995),(1579,8043708236831480209423),(1581,8929291605748087439565),(1582,1058470171944542346),(1584,1089990971021230278),(1588,123705595469969),(1592,1008923972597653593),(1593,9150666047630171045977),(1594,14430027929),(1595,14429659207),(1596,132506990485703),(1597,1843357),(1598,15100805213),(1599,1117015867252219962),(1600,83569393745953),(1601,129206508986507),(1602,55616380669045303061651592),(1603,1121529364297343187),(1604,136905439977673),(1605,56825306493165181198278796),(1606,7416311777693990502540),(1607,132506856513737),(1609,127558852821160),(1611,8486430074260350001227),(1612,133605830647955),(1616,113813078196363),(1617,1121528814004502732),(1618,7859263322892843270280),(1621,1121529364297343197),(1624,11806492736649853075488),(1629,16644841529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2398169 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10f449485f91261 0x10f63778015115e 0x15e2355c0cb0d55 0x96c2e94579832e) (w 0x4a405581268ddf 0x4a616182b68157 0x11a2388c3f70be5 0x139436f84ab1526)) (q (w 0x216e12d89e48eb3 0x13b2374c33d0dd1 0x364089487d808e 0x238a06cc047120a) (w 0x96c4964113830a 0xa54558890490ff 0x1d603a80b49103 0x1bb2444c3fb07bd))) (q (q (w 0x121c16f489786de 0x230e12d8c4e915f 0x2ec2464c6531961 0x63438d48cb8cba) (w 0x1e1e32887868e37 0x316a3e5c65b0f95 0x27dc38948d7878e 0x197632e874e8e27)) (q (w 0x21021dfc65b077d 0x194410a46598cb2 0xbc632782f0842b 0x1f5a10bc1a3042d) (w 0x194c438464f8a62 0x1b0e32686c28ca3 0x1d22206c3250819 0x59433f474f832e)))) (q (q (q (w 0x8e0bf802282cb 0xc6a33fc30f0f85 0x195434d47c3808e 0x1a6e326881c8cab) (w 0x1b22329c6530fb5 0x18740b2465b8cb6 0x8e32f802282cb 0xd1a364c2530c9d)) (q (w 0x4cc41043478a76 0xcee19d85f68a77 0x17c23ebcc811149 0x7fc2ea47db8b86) (w 0x7fe06a85b90bb2 0x135a40ecc3902b9 0x2efc10d48418592 0x24244a1873e90e3))) (q (q (w 0x220a39fc9f5120a 0xb14495485190a2 0xb1446448e3912a 0x23ae07f8c8491d3) (w 0x205a06bc0ff01ad 0x8aa07fc9f9166e 0x10dc25d48ed867a 0x8dc2cf44378972)) (q (w 0x10b442a42378b2e 0x20840bd87dc8b2f 0xe9459f459f8d22 0x21561fb88ac8d23) (w 0x23e62938a4d046d 0x17ea30ac615013d 0x12dc57b80cb035e 0x10ac01883a508ee))))) (q (q (q (q (w 0x64409249078af6 0xc8c285491b807e 0x8da1dac3db076a 0x2abc302450b8c2a) (w 0x9fc1f98bd48c0b 0x88410b492385be 0x85e17682eb00aa 0x2b5a0a9c36d02a5)) (q (w 0x2a2a110c34b1942 0x2a0449246eb8dd6 0x11c53349299126 0x139e02384e6925f) (w 0x7923abc0470ead 0xd447241e5808e 0x2f9c05188890aa2 0xfec5078687133a))) (q (q (w 0xa84092403584ce 0x84423a40a38256 0xfee12d85d08543 0x1a1e09982f908e9) (w 0x222648481870fcd 0xb0443a83d90cd1 0x21c13e43d9857a 0x3dc5d948e5841e)) (q (w 0xecc1dd85889263 0x24ee5f983348b13 0x11da49ec5271931 0x2a54601493f8842) (w 0x2b124a5c52706a2 0x284a4a8c4211752 0x1f5a4a9c80b14ba 0x255e023831d0a4a)))) (q (q (q (w 0x18ec37982ab0a49 0xbec1088345022e 0x464155863a92b7 0x25861a286f30a4a) (w 0x258e3f5817f0ffd 0x22a24b8c1791041 0x143a4b9c8ab0a3e 0x8444b6497d890e)) (q (w 0x261639083e09307 0x13942c38acf11bd 0xcf43ec83e104fa 0x16c40f985828b0f) (w 0x118415b41f380fa 0x148c3ae81d90d76 0x1b8427e895f0a7e 0x3ec23a41d989ba))) (q (q (w 0x27cc3ef40fb8b7a 0x6543ef4461810a 0xd60ba8461006a 0x146401a80a511a1) (w 0x197417886f9122e 0x247c184851902ea 0x2b4426f84bd104a 0x247c38f8630806b)) (q (w 0x96418d86f513be 0x15d402389f30fbe 0x14640ba891f0612 0x2b4441280351232) (w 0x12201ac4bd09be 0x130c37b4049840a 0x244080817285e3 0x3a4152815e8613)))))) (q (q (q (q (q (w 0x174a074c00b00e6 0x29841c6431b8e8a 0xe3629983b7045a 0x23c448885e711c1) (w 0x1b62230c5350a5e 0x17e448545b1872a 0x24b22f3c8a5120a 0x2e94234465d8232)) (q (w 0xa601487848deb 0x2aea37cca1702c5 0x32c3b843a38746 0x2624036471f819e) (w 0x23c030839700ee 0x1de12d851080c3 0x1dac255862309e9 0x15241018aa2811f))) (q (q (w 0xdec102857e872f 0x25d44cc87ca840b 0x4fc046817286f7 0x188e04a86a68aff) (w 0x1a9e5b584711645 0x2b64200861300dd 0x5b62158b1b02da 0x1006006849500f9)) (q (w 0x18d23a2c7af006d 0x108430984770676 0x86a3ecc3350f0b 0x23865ee83950a2a) (w 0x15fa06ec57701b9 0x1b4c2394577831a 0xcee19d86368aff 0x986239854504c1)))) (q (q (q (w 0x1784306c79d0c19 0x3bc2c58119021e 0x19ec2e587750b46 0x18de17d87a709ba) (w 0x173a306c10f0c19 0x46431b85e1183a 0x1dd450780ef0b16 0x112426e867b0b96)) (q (w 0x194c1dc82fb0f4e 0xdbc106458b8b46 0x173c16083b90b16 0x172c50785250be6) (w 0x1e9c22484dd0dfa 0x66c2d1865305f6 0x72c48988c510be 0x83645889250b8a))) (q (q (w 0x19ec1068a5f01dd 0x22c42e281cb09ba 0x12fc1f9870a8397 0x1b2c14384ab0a1e) (w 0x1442106c4ed132e 0x1262167c257059e 0xee60c282d30936 0x7b41b8862516e1)) (q (w 0xeee1dd896e83db 0xf6a24cc3f71021 0x5fc308449b8946 0x2d8c162876a8b17) (w 0x18961b7864e8bc3 0x2324322817518f9 0x202c32683bd05f6 0x193437f86fd0fea))))) (q (q (q (q (w 0x203432684dd1016 0x2ba458d46379016 0x1f341e987ac8da7 0x21dc2d087eb05fe) (w 0x12f43fa864d15ba 0x144c2fe86d30ffa 0x203431b85ff087a 0x8843f743d39016)) (q (w 0x21341e9864d8d66 0x10f428986d3006e 0x202c40686370bfe 0xdc0b48b1a87a7) (w 0x144c0e98c890a32 0x1934644463787a6 0x114c22685f68c9b 0x1fc432087f28d67))) (q (q (w 0x1f0412883e900fe 0x21dc1c88335029a 0x2134023864d03e2 0x200c1e986370a26) (w 0x7c649a8744829b 0x7c4630802515a1 0x962898473089a 0x7c60ba82511341)) (q (w 0x7c42ec85a10d35 0x1d1421e8cab1016 0x21dc56887eb0ffa 0x146425e802506a2) (w 0x960a6880d0a26 0x9440385f91019 0x9634487f10fea 0x53602383bd0ed5)))) (q (q (q (w 0x7c617d844b1191 0xf6a0f7c1ef0879 0xe4624285090906 0x1c8419e86d708da) (w 0x1bba1e9c4ed174a 0x202c2b588070226 0x197c2a685511852 0x141422e835e8897)) (q (w 0x11d4189863a86bf 0x22419f83de8a9b 0x11fc2828405155a 0x2dca31bc4850a12) (w 0x1304421464d87b2 0x2ec1af44bf897e 0xcf4476863708da 0x2f0404483d286bf))) (q (q (w 0x1d0c1af850908ba 0xd7e2768721174a 0x120a24dc49b08b1 0x30c1f083871056) (w 0xfbc28388430d6a 0x265c4af849b07e6 0x104443e84fd0e86 0x21f4390833d0816)) (q (w 0x20043fb87ed0fe2 0x1982061c7ff0cbe 0xadc15c83d9018a 0x1fcc07681cf11ca) (w 0x1fdc3f684770fae 0x1b8436684091002 0x1fec3ff865f09ba 0x29b440640c38186))))))) (q (q (q (q (q (q (w 0xc4c10388050b3a 0x93c1bf83870946 0x7441a083e1049a 0x1b343d680c30112) (w 0x21f426e83450e42 0x30e3f887ff0cbe 0x11cc3b3817106e9 0x1fc41af87fb08ee)) (q (w 0x197c40087ed0186 0x5d411287ff12c6 0x3a438d40c38812 0x2340ba8994818b) (w 0x11cc4b1822500e6 0x129c2de40e98812 0x1c840f183e10626 0xd0613c887d09ba))) (q (q (w 0xe1c40285270db1 0x21f439083e106fe 0x1fc1a0843d06bf 0x1fbc05c813d02e6) (w 0x1d9c23e833706b6 0x1f5c3f887f301d2 0x197c40087f70fda 0x10240ba87ff12c6)) (q (w 0x15da074c0c31006 0x30fc24d410b8216 0xd7c04480870722 0x104421e88010fda) (w 0x13b439083450e9a 0x18ea1a0c7f10cbe 0xadc18a83d9180a 0xcfc232844b038a)))) (q (q (q (w 0x1f5c3f88341066e 0xf3c40087f70fda 0x1b3406188030826 0x1e843c184dd0dc2) (w 0x197c3fd87f3068a 0x1ffc4b180e90216 0xc4c23a40c3844a 0x21c107813703c6)) (q (w 0x13041f7845881d3 0x10141e88458867f 0x8419c8661097e 0x1d0c31b84690456) (w 0x3a43a68721174a 0x197c26e834509da 0x3a409a80e081d3 0x95c2d943418cbe))) (q (q (w 0x3bc12d835f84a6 0x16842ce820712c2 0x19ec1bf8381100a 0x13745988a670ca6) (w 0x1fc4261865f0fda 0x1fcc061880d0fae 0x1ec4ca40c38ffe 0x2d7a1c8c3eb06eb)) (q (w 0x1fba202c3350696 0x26540398767069e 0x119604a8b5f1422 0x150a23ec5271349) (w 0x11f440181cf0e7a 0x128428e8c35087a 0x13f44af87f9012a 0x11f63f884e50f26))))) (q (q (q (q (w 0x20142cc82410b85 0x96c4368983040e 0x73c04a81750b8a 0x130c329449b8fe6) (w 0xeb42cc880d0b42 0x12840ea83e90436 0x142423344a78722 0x16840b983fb01da)) (q (w 0x1fbc03c8aa7027a 0x24c19b8995075a 0x1fc432f8b5f07d2 0x200c0ba80950722) (w 0x11f425388070936 0xe4423287fb0216 0x2543f987d70fe2 0xd143c184dd0d9a))) (q (q (w 0x30c3fc84ed174a 0x197c0ba822512c6 0x2032061c4a10ffe 0xeb63d288050b46) (w 0x1fbc19a8be508f1 0x17545af802906ee 0x16342d083ad100e 0x8441bf84fd0eea)) (q (w 0x20141f483910fae 0x197c04a87a502e6 0x30c3fe81410fe2 0x8943ff89630216) (w 0x112c401402982ea 0x1d542368337067a 0xeb607687f90812 0x1c41288a5d0a49)))) (q (q (q (w 0x2f9432985a10bb2 0xeb425b880d097a 0x1bf43c187a1174a 0x197c26e834509da) (w 0xeb63f981410fe2 0x112e13c894116e5 0x176440685a10ca5 0x112c21e85c7097a)) (q (w 0x78c1288313062a 0x1fc04887ef0172 0xeb4370867b02e6 0x20043fb87ed09ba) (w 0x1fcc0a087f10cbe 0x255c40643ad82ea 0xaec31c83bc88cb 0xc6c37e855108ca))) (q (q (w 0x96c3ff865f09ba 0xeb44038113100e 0x30c3fe87f10fae 0x1ffc4b187fb0216) (w 0x1fba014c029044a 0x11dc0b9842d0122 0x9e408c410b8ece 0x1b421e8207101a)) (q (w 0x176a089c691074a 0x96c0588807161a 0x14406895b04a2 0x2340398113100a) (w 0x1fc401487d70216 0x1fcc06187fd0282 0x5d4112865f12c6 0x2c9c21e40298ffe)))))) (q (q (q (q (q (w 0x44e0b788068217 0x10f20b7c65704fd 0x5dc175427f8bf6 0x14742f2827e875b) (w 0x27642a444658812 0x11e63c9837288db 0x10f223ecc190879 0x1eb45fb449b89e6)) (q (w 0x11c1a285bd01c2 0x8ec0d98400894f 0x174c18a86ba8367 0xd143c1855f07ea) (w 0x292415f43f5808e 0x11c18b82cd05a2 0x2cca087c70b021e 0x4215fc3f3026e))) (q (q (w 0x1c4445644c1830e 0x13b645988ab113e 0xc6a1c7c047071d 0x17fc2a5431b808e) (w 0x16a2279c0470822 0x132602384c90b5a 0x2cd22a5cc0707b9 0x85a2d4cb130c2e)) (q (w 0x85e0f48279057a 0x18e22e3c9e90879 0x10ac21e45e59882 0xa06140843c8857) (w 0x10f22fac5f50879 0x149c21e45f78bee 0x14b62ee852c8a4f 0xc722f7c5ef0879)))) (q (q (q (w 0x11c18b431d808e 0x10e62ee8438862f 0x18aa16fc04705bd 0x11c31645fb808e) (w 0x189e02386268c2f 0x10f2314c0470c51 0x109421e44218842 0x10a6214843c884b)) (q (w 0x10f2218c4310879 0x11c2e8442f885e 0x18ae02386468ba3 0x190a2e7c0470b9d) (w 0x11c221462d808e 0x116602384588887 0xa1231bc0470c89 0x184c21e42858bba))) (q (q (w 0xc6602383188c27 0x10f22e9c0470ba5 0x1774295463b9596 0x190e2ee8ae28a57) (w 0x12aa254c0470951 0x2c7c21e44ab808e 0x191e5bd843c8c8b 0x10f2269c04709a5)) (q (w 0x253421e46579626 0xd1602383448cbf 0x137226bc04709ad 0x11c27244dd808e) (w 0x13f602384fc89cb 0x10f227fc04709fd 0x2b1421e469b93ae 0xcb6023832c8da7))))) (q (q (q (q (w 0x10f2377c5dd1955 0x1abc21e46ff92b2 0x1cd602387348d5f 0x10f23a2c9350879) (w 0xda421e45df8bbe 0x1c7638e843c86d3 0x53a3aac04710f5 0x11c529414f808e)) (q (w 0xa7614e843c8f83 0x143a04fc09f0879 0x266c21e450f808e 0x1fc60238b6c8fdf) (w 0x27223fcc5dd1435 0x11c29e47fb8bba 0x286050843c8a7b 0x10f230dc61b0879))) (q (q (w 0x11c2c248119652 0x20ae4c9843c8b0b 0x10f243bc04715cd 0x11c2de487b9646) (w 0x231658d843c8b7b 0x10f208bc047022d 0x2fbc21e48f19556 0xbbe02382ee9223)) (q (w 0x10f2308c0470c21 0x11c2b147ab8f56 0x24d60238aee8ac7 0x1902170c04705c1) (w 0x11c5f04641808e 0x192602386489283 0x21ba23ac04708e9 0x11c231486f808e)))) (q (q (q (w 0x19de023867688c7 0x5920bec04702f9 0x11c35d41658bba 0x1f3602387cc8d77) (w 0x235a363c0470d8d 0x6b421e48d78bba 0x25362ee8aa0835b 0x10f21acc5dd06b1)) (q (w 0x11c13e4037806e 0xf2602383c884fb 0x10f22bdc57b0879 0x11c070406f80de) (w 0x416082843c81c3 0x117e21e804708bd 0x1b2a4abc5dd190d 0x312421e46cb808e))) (q (q (w 0x1446023851092b3 0x18620f1c04703c5 0x17742074619808e 0x1c960238724881f) (w 0x1f1a430c04710c1 0x11c51047c7808e 0x8be117843c92c3 0x1e7a36bc0470dad)) (q (w 0x11c3bb479f808e 0x13ee02384fa8eef 0x1d62457c047115d 0x11c3af4759808e) (w 0x258e4c5843c8ebf 0x10f221bc5dd086d 0x23e421e4907920e 0x185630a843c91f3)))))))) (q (q (q (q (q (q (q (w 0x1a1a302c0470c09 0x11c3b54687808e 0x1d1e02387468ed7 0x248a420c0471081) (w 0x1a4421e4923808e 0x24a602389288d23 0x2392285c50b0879 0x11c16748e5808e)) (q (w 0x252e4a5843c859f 0x3ea150c0470541 0x24f421e40fb808e 0x5b60b6843c927b) (w 0x1da1dcc0470771 0x11c2c34077808e 0x23e023808e8b0f 0x832230c5dd08c1))) (q (q (w 0x1a9c21e420d808e 0xcee19d843c8bbb 0x10f2353c7850879 0x24fc21e478592a2) (w 0xfee02383fa927f 0x18324a8c04712b5 0x98421e460d808e 0x76602381d884c3)) (q (w 0x17822c5c0470b15 0x11c4be45e1808e 0x79e0f3843c92b7 0x7c2359c6b30879) (w 0x11c1e941f1808e 0x1536023854c87a7 0x10f2023c047067d 0x6cc21e433f8fb2)))) (q (q (q (w 0x1f66612843c8367 0x1daa21ec5a90879 0x14f445445a98586 0xa4c3af453d9156) (w 0x137433d82750aba 0x174444b85ce84eb 0x22a438088828abb 0x61406147019156)) (q (w 0x25f613c84d2912f 0x201c44a89898586 0x1d1e13c87469317 0x13924c7c3450e99) (w 0x1cc4e149918dbe 0x1bca4c9c1730166 0x22324ccc317068a 0x266e40a817f0d12))) (q (q (w 0x48e0ba89c30245 0x1cc09181571325 0x264e4cd81750166 0x55c06f8309106d) (w 0x268611c830c933f 0x268e0468091106d 0x23409149a581be 0x266c4c989a51326)) (q (w 0x270c4cf81248247 0x264e4cd807302ea 0x2c44e089a11915 0x5d44e1808d027e) (w 0x48c08e89931336 0x5d44c980b28163 0x2c409280df1346 0x2de2058c99b02ea))))) (q (q (q (q (w 0x70416e89a301fa 0x49a08ec99b02ea 0x322c14f89a301fa 0x5d408e896901c6) (w 0xfc4cd82291336 0x38e05880a70086 0x22542d183870741 0x8fc50b85d91126)) (q (w 0x25a416b8126823b 0x2f941e0888b023a 0x220c4438c8b02b6 0x8a407e80df10ce) (w 0x38c4d1808d012a 0x1144cd889b02ea 0x2b403f8043007e 0x266a071c0b1014e))) (q (q (w 0x8e405a411d98d2 0x2d6c2fb82a712d2 0x106c34680408247 0x1fec31a8899088e) (w 0x2f94445828f0246 0x39c38d8073097a 0x46c08189c301fa 0x8a40b980ed023e)) (q (w 0x266c44d817505e6 0x2c4021803f008a 0x47608e888d01c6 0x5cc08d86211385) (w 0xfc4cd81750452 0x2c608e80e30162 0x1f440c38bbb1119 0x6043e840b18162)))) (q (q (q (w 0x2c43f9899b0ab2 0x38c0c2888c81c7 0x1daa071c0b10fe6 0x38c44d811b85f6) (w 0x15d416d411d9106 0x130c2c2411f81ba 0xb1452f82ea8247 0x8e626e876b0cf6)) (q (w 0x1902153c2ab0bd1 0x5fc452438780fe 0x31e43be43a1902e 0x1a364af84fc8c43) (w 0x95c2b9453f8a7e 0x14ee29d88ee8efb 0x1fee416813311f5 0xaca433cbbb14b9))) (q (q (w 0x195200fc2b5003e 0x1b8426e4655890e 0x264e4ca847292d3 0x112a4cac10715bd) (w 0x6144b8499b8626 0x5fc41249718052 0x33446248259202 0x20da085c29d0216)) (q (w 0x12dc0348811028e 0x6ba14ec42b0af6 0x52441b457b820e 0x14a43b8871f133f) (w 0x2044085842b0ea6 0x32c4cf4753918a 0x15ea065c8c51022 0x42c065863b074a)))))) (q (q (q (q (q (w 0x111a065c8c51022 0x265c01e889502da 0x38c31b82150f6e 0x1d4c44388c5097a) (w 0x205417f8ad1111a 0x14a41a8889b17ca 0x5b614e87450216 0x17f419d84470955)) (q (w 0x10ac071888302da 0x22342a288c5097a 0x42c294835115a2 0x32e065829d0e8a) (w 0x11b20b6c51d1571 0x8565a3856b0a5a 0x218214ec5b90799 0xa641424137826e))) (q (q (w 0x4c616b8130850b 0x212a14cc79309c9 0xdca19dc011030e 0xfc095454585ee) (w 0x2a343758bf08af7 0x18ee4568829112a 0x2422375c41110d1 0xb1418c472d8e5a)) (q (w 0x1ede208875e8ea7 0x139a219c7a30865 0x21a6503881193be 0x21f24cfc0771159) (w 0x65c0fd44cb8996 0x7ee55787c2832f 0x2daa4d0cc711265 0x9e42eb49a38a4e)))) (q (q (q (w 0x1c2441d851f09ca 0x12c4147451f8e56 0x26c61618510934b 0xcdc20480ed0995) (w 0x5c41f5847101ce 0x26e621c803688e3 0x26824dec6cd09b9 0x270631486170bfe)) (q (w 0x272619984e31371 0xa422beca230af9 0x21a43b5881b0892 0x3e423342918f4e) (w 0xca424183d10f4f 0x2e9428383f301c2 0xf7a194c87d0e86 0x8443cf44838a96))) (q (q (w 0x22741938323002a 0xc941938a868a97 0x22e41e18818939b 0x34434d864502c2) (w 0x231c19a8283018e 0x8cc11a81ff0c36 0x7cc55382070382 0x149c19185c70c42)) (q (w 0x3462a588bf113a 0x1ef42b78a0d045d 0x5862dd85270c36 0x22ec45c84c30951) (w 0x324c3a880a1084a 0x1bfc0b081bf087a 0x3442d088c705f6 0x22fc29383250646))))) (q (q (q (q (w 0x2732068c89d0a96 0x227406881618532 0x7ce346854281a3 0xc9c190886b039e) (w 0xcd2068c0d1117a 0xc8453842338c26 0x88c3c54235864e 0x22ec4e287d48533)) (q (w 0x26741f08939010a 0xc8c190803709fa 0x172c4634327879e 0x149c45e823512be) (w 0x230443583270216 0x5842a588bf01a2 0x58444e4327913a 0x1fdc5dd88ba82c3))) (q (q (w 0x132c4ce80f51272 0xc94191832109fa 0xc9c45b80d11182 0xc86293873081a3) (w 0x8d2193c5271801 0x21ac19388bd0d1a 0x22fc0b080d1116a 0x2eec3fb43278a96)) (q (w 0xc9c45b86c101ea 0x2cc445c43279322 0x22f42938731118e 0xc8c2728acf046a) (w 0x34445a886b064a 0x22ec2a588bf02c2 0x21ea068c885064e 0x2820b0c527000e)))) (q (q (q (w 0x23c42ec42358a4e 0x10d44a5871d0ea2 0x1c32f8161046a 0x184c4a24161800a) (w 0x58404f85710a16 0x7bc32f81f90a4e 0x10d443d41619346 0xd341a883a90016)) (q (w 0x149c06a87ab066a 0x7e629380a102c2 0x144a191c52710f5 0xd34394432588fa) (w 0x1abc0b08325064f 0x324a050c5270142 0xc961418527037e 0x8d611a8bc90141))) (q (q (w 0x300c1bb8aed0fdd 0x164c0b08527065e 0x28611a81f90142 0x134a0b0ca4d03b9) (w 0x1dda0fcc75f0736 0x180c32742358b42 0x11da1bbc6170bf6 0x18a1e1c4e9089a)) (q (w 0xa24338443d800e 0x134c3b582cf04a6 0x614161854f041a 0x149c30d428981a2) (w 0x12a60bc87c688fb 0x6c20c0c18105c1 0x6c6255850f098a 0x2c21787850cad))))))) (q (q (q (q (q (q (w 0x23a4456454b8a4e 0x15be49688951256 0xc96141873b0649 0xc9430d81bf188d) (w 0x21ec2108a89065e 0xc9660d854b0a4e 0xc922c9c93f1511 0x1ac35785930b72)) (q (w 0x35460d854b0356 0x23e2035c5270b26 0x149c2c9839d0c2a 0x6f4438406b80d6) (w 0x9fc117828103ba 0x1ac0d5842f04c2 0x149c2c980d51836 0x232c471876a80d7))) (q (q (w 0x1da0eec3450de6 0x1982130c8d51862 0xc960688089010e 0x19c21a7c18d069d) (w 0x836068820d059e 0xe7613885fd0be9 0x6840d38c2b109d 0x5be243816e8a97)) (q (w 0x13aa2c9c0d116d1 0x7ba275c03700c2 0xbe60d802f06b6 0x3020f7ca8d0ed5) (w 0x19ec3e1831903d2 0x41c46240c18dfa 0x44c587875883d3 0x171e0f488e7028e)))) (q (q (q (w 0x64403f846d016d 0xf842b88527008a 0xd8c1d5829506ba 0xdfc005800711aa) (w 0xcdc0a384310976 0x62c54681fa852b 0xf8c0b983638322 0x3f40f484bb052a)) (q (w 0x12dc25e85850b8e 0x13f44ce8431028e 0x197214ac3450de6 0x1e7c28e827f04e2) (w 0x1dc44908015189e 0x268c088446d915a 0xfbc4218015064a 0xa5423688d50756))) (q (q (w 0x12ac4ce836d08fe 0x2c00384fd0b0a 0xdfc48788570172 0x239c25b84bd0976) (w 0x10c40a3890503d2 0xa043b0429581a2 0x16162fb8635164a 0x18dc3dc86fd03f5)) (q (w 0xbfc4f985850bfa 0xa5426f8829125a 0x10c40a384b7097a 0x204431b4295915a) (w 0x24b42c282ff0bfa 0x12dc25e84df1052 0x16164568431028e 0x17f449682fb0c6d))))) (q (q (q (q (w 0x10c40a384b7097a 0x2f942bc809a8b8f 0x5cc628803b08da 0x171c2fb80c715ee) (w 0x2c00384e713be 0x10c425d837f096e 0x24140ba88ad028e 0x1f8a063c2950b0a)) (q (w 0x5e40bd8807033a 0x4420bcc8290076 0xeac29384fd133a 0x5cc03f80950c8e) (w 0x31440c380fd0fc6 0x5e427084df120a 0xdfc25b800b02ea 0x1dac0a384310976))) (q (q (w 0x22b4471892d05f6 0x31e06381e911ce 0x2c820bcc76f0ac9 0x19ec4f5417b869a) (w 0x24b43ca859d05fe 0xcd42f6882911ae 0x31740bd851d1406 0x102406388ad0016)) (q (w 0x5ee0a384b1084e 0x7a62c6863d1259 0x71c0e680f100ae 0x260452785ed044e) (w 0x9d44db87750f22 0x45c27e84e70ebe 0x5ec4908c4f0e8e 0x102425883e900fe)))) (q (q (q (w 0x31c45682790172 0x1c5b54227802a 0xf8c06387710a5a 0x25e213ac1470976) (w 0x12dc13a8abf17ca 0x7a213ac8ad028e 0x89c3af84b906fe 0x13f43ba82750812)) (q (w 0x14b46278117087a 0x22b413c81471242 0x5ea0f4c015018e 0x28ec1cf8771135e) (w 0x22b413c814703d2 0x313c439417b818e 0x5ec295803918ba 0x5400588951566))) (q (q (w 0x26f44c041e9818e 0x9d600a8921044f 0x9e40bd88330bd9 0x24842738791112a) (w 0x1ed406388ad0812 0x9e432e417b83d2 0x31c00a8c4f112a 0x22b40a3817b0ee2)) (q (w 0x78c18a899a82f7 0x5d40b9807f002a 0x232449641e981a2 0x22b41a286f3052b) (w 0x19b407c82b8869b 0xc3c175820f0486 0x1fc00a81e312aa 0x139c37284dd02e6)))))) (q (q (q (q (q (w 0x34415e84e50db6 0x143c4d684428757 0x2414440864b04be 0x3443f1890f10ae) (w 0x62c0c888290326 0xb0448788570756 0x26ec473425f857a 0x7a41a6825f07c7)) (q (w 0x243c42b80b904f2 0xd143a684dd02f6 0x1b6c27386e5115a 0x51c07e80c709ca) (w 0x2acc4d8417b912a 0x3b408983e284bf 0x31c456817b1316 0x5ee4be8894818f))) (q (q (w 0x24141a6c1330c75 0xf8e0c581931052 0x24145bc834d1051 0x5ec15d83e30a32) (w 0x23dc473841101fa 0x54a0bdc8ad018e 0xd143b5864b0d32 0x25dc0bf844305be)) (q (w 0x4cc546890f10ae 0x34447b88ad1052 0xd345dd8904869b 0xf545b5434d818e) (w 0x9d432089190a4e 0x2c0038095155e 0x5403f88ad112a 0x58447182b684eb)))) (q (q (q (w 0x225429381e7038a 0xe0423f81ec82c3 0x44454f86d7056e 0x235448789190072) (w 0x13f44af887d0e42 0x34444a84e50db6 0xcdc28e8b6a8223 0x248462781d71616)) (q (w 0x1dd436d811102c2 0x21f427e84e50e42 0x1464482827511aa 0x62c0b9807f002a) (w 0x31c47b8007069a 0x4460bd88e701fa 0x4420b0c17506c5 0x2540b94111931e))) (q (q (w 0xaec5bc417b8322 0x1464482818705c2 0xd1437987f11052 0x2abc3f18015115a) (w 0xffa0ebc0fd02f6 0xb7c22182bd060a 0x1d3417081fb10de 0x5448788570de6)) (q (w 0x25dc1a280d10fc6 0x62c0c98829120a 0x31c0bd81d702ea 0x75e473889501fa) (w 0xca20f3c2ad0755 0x11742418047057e 0x1c8407c80e90816 0x12aa023c0d110fa))))) (q (q (q (q (w 0x57433884bd0fca 0xc6436582f305ea 0x31a448281e7008e 0x94c12b834d01be) (w 0x1fc04d84dd03c6 0x1d340b08173115a 0x75c46a83450de6 0x2e40058007002a)) (q (w 0x31c47b890f10ae 0x44444a88e701fa 0x54c2c5404781a2 0x7bc4bb81330362) (w 0x243c42b8829151a 0x44606888ad11ee 0x37c05582bb0529 0x2ae06388ad0222))) (q (q (w 0x241405581e90209 0x1b9436d81e30a32 0x26c27384e509ba 0x5840b988ad00fe) (w 0x1c1a286f30d32 0x243c42b80b90016 0x54023889501fa 0x193445640ab81a2)) (q (w 0x1b6c04080830cc2 0x13f42728641136e 0x41462989190072 0x3f448788570172) (w 0x2abc0688895002a 0x11c055817b0fc6 0x2c24482404781fa 0x4f406384bd12ee)))) (q (q (q (w 0x12cc3e64081808e 0x81c62787ad06fe 0x23dc23a834503ca 0x22b417f80c7025e) (w 0x4f4414892d002a 0x1aa023c081008e 0xb0c0c04081820e 0x4462048c4a8157)) (q (w 0x2dca0b0cb5900c6 0x540b080390586 0x9e40238807000e 0x139c3c884dd0dc2) (w 0xd3c4144161912a 0x9d405584a90fc6 0xd1437980150586 0x11c4038161112a))) (q (q (w 0xb0c01c82b682c3 0xb0c2544181802a 0x11c40388290363 0x75e44a83450de6) (w 0x2ac13a834f0fc5 0x11c08988071316 0x239c44a83450de6 0x5860eb801502c2)) (q (w 0x269c1c882331255 0x17f429387e310ee 0x17dc13f80ab1052 0x262c00a82c30362) (w 0x1b840b4818102e2 0xd1426e86f30f42 0x334083889511ce 0x2c0b080ed019e))))))))) (q (q (q (q (q (q (q (q (w 0x2ae0638047100e 0x1c9448285590fc5 0x215c47381130512 0x235406388f7121e) (w 0x225416180150156 0x97a066c047100e 0x41c0b9834f02ea 0x11c403813d019a)) (q (w 0x832066c015112a 0x241462880cf8eaa 0x1bcc0f182530ab2 0x1fc04d834509ba) (w 0x225400a81d7019a 0x215c05c800b000e 0x23dc0238807121e 0x34405588d5018e))) (q (q (w 0xbec4964047915a 0x2ae06884808137 0x19b2001c0d10005 0x34433740cd81a2) (w 0x58606884d88227 0x210a0b4c0d10e0d 0x344385418181a2 0x75e06886608363)) (q (w 0x1cd20f2c0d10cc9 0x34435841e781a2 0x7ee0688a4883df 0xd5a0a7c0d1029d) (w 0x3445e2423381a2 0x9d60688b2c84bf 0x16d20bbc0d102ed 0x344267427f81a2)))) (q (q (q (w 0xafe068867e852b 0x30ea170c0d11281 0x344333430581a2 0x5f6068817c869b) (w 0xa1a011c0d10045 0x3440f1428781a2 0xd5e068849e83c7 0x54a1b1c0d10fc9)) (q (w 0x344491415381a2 0x3ee06880fa8757 0xd020f6c0d103d9 0x344074434181a2) (w 0xf560688c0881d3 0x12fa1d6c0d10759 0x34408743e381a2 0xe430084dc81a3))) (q (q (w 0x225a087c895002a 0x14c40f643ff8a02 0xa3e4dc828e83db 0x11446528b5d024d) (w 0x22ac47489248817 0x60a213c9271126 0x28ec51f4183812e 0x261c0c181af0306)) (q (w 0x117621584b6887b 0x32419a83531351 0x964362446d81ca 0x16e41d188e08903) (w 0x21f42f186f48747 0xb2407a884109a6 0x17ec2f182b48593 0x1541764483858a))))) (q (q (q (q (w 0x75c334449f85d6 0x2f641cf843c8963 0x12ee07e834e8967 0xbaa24ac495046d) (w 0x1b6c33d8b490622 0x12fe13c84e509ba 0x2ab2231c4c308c5 0x261443e44cf88fe)) (q (w 0x17c44a44d9867a 0xa341b886ec80bf 0x1d343e1831d0f96 0x193c31445858de6) (w 0x174411685848b6b 0x14d433445c78ba6 0x82410785e903ae 0x5da2e5c1a304f2))) (q (q (w 0xbb423a8209041e 0x13722e8c4dd0cf6 0x324a2f1c0db16ce 0x329423b46018a4e) (w 0x89c45240eb81d6 0x329421c42279206 0x1fa40c3890a8873 0x185e5a586ba8c07)) (q (w 0x11ec01384390061 0x5cc2cf8141000e 0x10e60ba81091712 0x18863df8c150505) (w 0x2140708a570fb9 0x282444040e198ae 0x18bc00480e107be 0xcd42f7861b05b2)))) (q (q (q (w 0x1024180887d0e42 0x22041bf829c8013 0x14a407083df07c2 0x4940ab80090bea) (w 0xc420480a30256 0x9c43e87210c42 0x1c0ba833706b6 0xdc180859f025e)) (q (w 0x26173893f066a 0x3863ef81871201 0x50421c800908f5 0x28940b980150b3e) (w 0x260ba81091712 0xb9c584877f03a5 0x246c3a080ea82af 0x2401f8173000e))) (q (q (w 0x4245c48a2502ae 0x1ec059400982ea 0x1f5c3a3835481d7 0x4bc07180090a32) (w 0x424016801502e6 0xd4c43c415782ea 0x894086810908f6 0xdd41d4410d8012)) (q (w 0x14644b8814108f6 0x28940ab86d9021a 0x5d4295802d02e6 0x1dfc0048109000a) (w 0x4362108030805b 0x434075c0eb0669 0x25c44bd802706a6 0x240ba80910a32)))))) (q (q (q (q (q (w 0x1464112402d805a 0x260ba8009005a 0x147a016cc7707c1 0xdfc50186d91806) (w 0x6a443e8721005a 0x11dc41f807f0812 0xa43b3817b02e6 0x61408580e30022)) (q (w 0x2442581af030e 0x4634481750b2e 0x29ec5138a290af9 0xf7c295812b1102) (w 0x1c8419b835106f2 0x1a2c43e8c750c86 0x19420f83011406 0x5cc23b857700fe))) (q (q (w 0x5d40c18103118a 0x15dc0768988805b 0x14a2086c029044a 0x1a4427084e300de) (w 0x38c086845d0216 0x1a24008802d0fae 0x23438c884a8023 0x25c42cf810302e6)) (q (w 0x5d42cb80090022 0x1c6415440118d12 0x1a2400881490282 0x25c2008c0090b2e) (w 0x440a580d31886 0xbe433b849a805b 0x2442588210a76 0x7a2037c9710206)))) (q (q (q (w 0x1b840bf880f1046 0x2e426e81050cf6 0xb4071806f0e32 0x40c1d080110012) (w 0x105c2f6402d92e2 0x71c0e6851d0b96 0xc444138b7314ee 0x1b843c9817f05ea)) (q (w 0x19dc43084dd09ca 0x1be097874704f2 0x1eb43a1862b02cd 0xd1443e80ff05aa) (w 0x1684120826f0b72 0x2cc0228335079a 0x24fc27583e9008b 0xe84008836700de))) (q (q (w 0x1a409780e3002a 0xb4046817300ba 0x5d44b881030b3e 0x19dc275804480df) (w 0x4bc071801107d2 0x2340b9805d00d2 0x25c4081859f005a 0x1bc41082f902ea)) (q (w 0x19dc49f40458742 0x1bc41082f9008a 0x2340b980e3025e 0xe842cf8103005a) (w 0x212a016c17512e2 0x1152022c995069e 0x25f441584210a4e 0x3b408180c30586))))) (q (q (q (q (w 0x229419880e30aee 0x282c425405d91de 0x2402e8069932a 0x254641804480bb) (w 0xb4008800900ba 0x20ac3d7852880bb 0x40c06182c312fa 0x254022857701da)) (q (w 0x23bc45280e30012 0x116016805d0022 0x1b410e823100e9 0x1a409f808d00e6) (w 0x5d402e8045074e 0xccc01680110012 0x1761ff8966808b 0x1cac3a3813503d1))) (q (q (w 0x211c378819f1076 0x19ec23b84230842 0x4400484dd0dc2 0x1d1c4154069802a) (w 0x4f44d581af0e56 0x2400a8069025e 0x2d92034c02d01c6 0x296a036c10307fe)) (q (w 0xd142a887170f06 0x16844a686310b06 0x6ac0dd859b05ba 0x10c211844f035e) (w 0x49409380151886 0x240ba893f01ca 0x17403683330752 0xb4008806d00d2)))) (q (q (q (w 0x40c02e4043808a 0x44021857700d3 0x1a2021c045005a 0x50a034c0450022) (w 0x1374072812704f2 0x540e783ff1056 0x1c244d58847035e 0x15dc3118173069e)) (q (w 0x114021809500d2 0x38c008800902ea 0x76c3954043805a 0x73c2a684050422) (w 0x1c2409789ab002a 0x15dc3118173069e 0x254071800902ea 0x1b40308404808b))) (q (q (w 0x12a022c011008a 0x12e05980b503fa 0x12a030c13f0189 0x2340398061094a) (w 0x240ba810300da 0x176008805c8097 0x8d2034c13d0f19 0xebc39583cd0422)) (q (w 0x6ac41d883f01aa 0x5d40348847035e 0x15dc02280110012 0x1caa036c01500f6) (w 0x166c13c82fb022e 0x6bc0d5883b1352 0x1b8433d81e880df 0x214c486807589ba))))))) (q (q (q (q (q (q (w 0x22aa05ac279022e 0x2d444f88a3125e 0xa1406b84090df2 0x4f406f8c8b05e6) (w 0xdc1e3806f0172 0x5403684bd0782 0x15dc071800900ba 0x4402180450096)) (q (w 0x1f5a02ec02d00f6 0x1b60ba883b00d2 0x1b64272851d0bad 0x9e40ae82f3016a) (w 0x54204842f0192 0x5d405c813d08ee 0x15dc00883a901c6 0xe3c1db835e80df))) (q (q (w 0x194c5988525125e 0x9cc23684c305f6 0x137437986e10566 0x1c2415d81cf068a) (w 0xde4204812b0af2 0x31d423b833506a2 0x67c41f83ff002a 0x240ba806f108e)) (q (w 0x15dc02280e30022 0xd3c0538364808b 0x11441d87d700da 0x12c2bb800902ea) (w 0x17401680110086 0x10c008805d09d2 0x4f403a8104808b 0x242bb884b0172)))) (q (q (q (w 0x229447f884901c6 0xda025c02d008a 0xe44202405d92fa 0xa403082c300ba) (w 0x3b4081899502e2 0x10c02288a50096 0xb4008817501c6 0x11609f849c8087)) (q (w 0x5432087af01c1 0x5cc03f80b10097 0x1f7412c884b027a 0x40c02280150012) (w 0x2b4a02ec175044a 0x94455985db0092 0x4f40b9807f0096 0x11402e80e30982))) (q (q (w 0x40c0048175002a 0x4f41364049844a 0x2419d800902ea 0x310a025c2250206) (w 0x12c00583c31392 0x12611281030092 0x57c152823f0619 0x40c0b9805b02b6)) (q (w 0x4fc0088049044a 0xb40ba80430096 0x5cc02d8065079a 0x4402482250206) (w 0x5d4021804b027e 0x176c559405d805a 0xd44070864104a2 0x17419a8c750d16))))) (q (q (q (q (w 0x1fc02d815b01ca 0x4fc00a817301c6 0x89408181750096 0x4401680430092) (w 0xd2c20583348097 0x240ba8c7508ee 0x1764559405b8206 0xe1c1f4405d84a2)) (q (w 0xf2c4d780e100ba 0x16c19d8069078a 0x12c022801501c6 0x10c11281030092) (w 0x440048175005a 0x96c4a840098d12 0xb60e589328023 0x10e33b831112f9))) (q (q (w 0xb0c5b2897d0215 0x11607687670512 0x1261a286f3019d 0x18e42c18ac708f5) (w 0x26a2025c2bb159a 0x1c5c025805b9192 0x6bc00a800904b6 0x6dc0dd83450de6)) (q (w 0x11ac4d4404b8372 0x20fc02280090096 0x6bc41d8837002a 0x1d9a022c19f0de2) (w 0x11ea025c0ed0252 0xaec56686391816 0x1b84567804b00b6 0xd1426e84e50de6)))) (q (q (q (w 0x6ec0db81b9039e 0x6bc02280630e12 0x2441b884b1076 0xc943344045802a) (w 0x95c46d891504fa 0x144417d82f705c6 0x9dc13981a50ed6 0x25a40e780090566)) (q (w 0xbec31c89328097 0xd2429885510ba2 0xb1416084e5159e 0x4c0e7804b0576) (w 0x4240b9812f144a 0x540228091031a 0xfcc22281ee8097 0x13e4253808f1062))) (q (q (w 0xbec26181230e96 0x1bcc27389df0c92 0x221c44d805b868a 0x12c445888d0012) (w 0x5cc0a0812f144a 0x114048818d0212 0x23cc02d891e8097 0x243bf890111a2)) (q (w 0x6340b9812f0282 0x12c0848091144a 0x1084075404b808a 0xd4c0138091031a) (w 0x21ec28e81f280b7 0x73c23d833700b6 0x220c084877f1152 0x21641d4405b802a)))))) (q (q (q (q (q (w 0xcdc013853d0db2 0x73c02d847b0a56 0x12c441877f1152 0x42451281730282) (w 0x540c680450122 0xea41e08c0e808b 0x1ec1e3815a8097 0x17642ed868b066a)) (q (w 0x16c12d804680b7 0x12c36c861904a2 0x108c06484dd0d9a 0x5424d84770a56) (w 0x1fc09e818d0b2e 0x12e083834f012a 0x11c33982f31771 0x6342cb80150012))) (q (q (w 0x1760648423027a 0xa7c37788eb0299 0x56c0ac800f05e6 0x2b4054826b04d2) (w 0x108c064805d00b6 0x4f40c68009085e 0x1140258107069e 0x116022810708ee)) (q (w 0x2c3431c820105b5 0xef408e404b8166 0x16e02285770206 0x2425e897d1705) (w 0x15dc08183bd01da 0x18202dc05b008a 0x1760c6871b08a2 0x113402d842b051d)))) (q (q (q (w 0x40c005847100ba 0x6344c980450aee 0x15dc0818073011a 0x140c6804b008a) (w 0x15dc0818073011a 0x27c4272404b808a 0x329421a405b83b2 0x116202ec00902ea)) (q (w 0x24344298329186e 0x265c46988f51126 0x18600480e710fa 0x121428286fb0681) (w 0x234c43e874300c2 0x54449890d10a6 0x23d400480e71156 0x14488815100c3))) (q (q (w 0x50409786210026 0x209c0ba80090612 0x4041c5803f02fe 0x2dca002c50106aa) (w 0x137433b86e10622 0x3a2031c917039e 0x24c469804301ee 0x23d4002841100c6)) (q (w 0x214c184812f0282 0x22ac00a8893121a 0xd541c5817f104e 0x14040ba800901ce) (w 0x82415582ea800b 0x78c192866907b2 0xc5416082bd0622 0x94c0bb40438d9a))))) (q (q (q (q (w 0xb940e381cd062e 0x4d402184d3056e 0xd1437984e70dca 0x182031c4dd0dc2) (w 0x1b9402182b7039a 0x234c26e86e109ce 0x243444980151156 0xc4415a406190a6)) (q (w 0x196498827701f6 0x1374370806300c2 0x224c486885311a6 0x3b402688ab002a) (w 0xe2c0bf88270aee 0x23d4280800901ce 0x2403280e680c3 0x322a031c4dd0dc2))) (q (q (w 0x1965ad82830536 0x12f42fe8637124d 0x7e4528406f85e6 0x17dc208827912fa) (w 0x1d240cb8c8b00de 0x18423884e713be 0x234455889311ea 0x1cc032857701da)) (q (w 0x39c002872b027e 0x5fc41381750012 0x18628083550716 0x65a032cc8d17c9) (w 0x1cc2bb808d0e92 0x209c002872b027e 0x5d41aa838b02fe 0x23403080650a02)))) (q (q (q (w 0x209c002872b00e6 0x5d41aa838b02fe 0x29c56940058a02 0x18609e80df1916) (w 0x176c14f8203001d 0x3e11e80a7190a 0x3c034885d0bb1 0x94412d892100c2)) (q (w 0x12ec03f84dd03c6 0x22ac00280b901fa 0x5fc4138893002a 0x243442983550716) (w 0x1792002c1750a02 0xadc23982bb066e 0x2cc2007c0ed08e2 0xf443e740618f52))) (q (q (w 0xa2c26940658c22 0x1be0b4879b0c1e 0x15602a80570f3d 0x16a202bc1690eb5) (w 0x9c4232407585f6 0x23e0e788df0572 0x1f0a00dc2f70035 0x120c23440a985ee)) (q (w 0x2b64a386db0dbe 0x2c645184631165 0x602059c251168d 0x13341f9843f0e46) (w 0x143c36f899d055e 0x2d627284fd0956 0x85a058c0b11149 0x100c28740c3861e)))))))) (q (q (q (q (q (q (q (w 0x11ac06188c8818b 0x139c37283450de6 0x2262067c5f90193 0x34e448888f02fa) (w 0xd7206ac2fb0521 0x223c05a40d7865e 0x1ab400f40e5910e 0x30612980c0803f)) (q (w 0x3a629181130eb9 0x3ae12788c30499 0x12a207dc9351225 0xc1c2da410785a6) (w 0x229450a88aa8213 0x24cc17d8a8a821b 0x6743fa41279132 0x1ebc07341298fa6))) (q (q (w 0x221c47488da827b 0x22ca09fc89f11b2 0x50e4588851095a 0x52e4528c7f0f0d) (w 0x15444e989490c4d 0x17fc2ec85d504a2 0x274c5a68626829b 0x1ee43d986fd128e)) (q (w 0xbec0a685a10c5a 0x304235414d8bfe 0xdbc1bb40c189ba 0x1b4c140881c82a3) (w 0x24f406f83270d36 0x320c0d68b6b0db2 0x11ba0abc0930a4e 0x31fa0acc267080e)))) (q (q (q (w 0x121c09e415d8f5e 0xfdc2c285d282bf 0xfbc268844282cf 0x19c414383aa82e3) (w 0x16aa0bec1710596 0x22cc40b80ff09aa 0x11ac2df889a832f 0x6ae06686bc833f)) (q (w 0x1e8424b83030211 0x20e41a281430ed6 0x22c445985ff10a2 0x2a43c181668213) (w 0x269432b40a98de6 0x6b629384db17f6 0x1914212893d0645 0x2f9421e41b78a4e))) (q (q (w 0x72e1b183aa8377 0x229444181090b7d 0x14c429981148213 0x6c424883aa822b) (w 0xf320e9c17116ea 0x193c35d407b80f6 0x684436885683b3 0x7ce2fc88da83b7)) (q (w 0x7e647182c50059 0xa5c2e9822d0775 0x154c16682d1061e 0xb7c1b682e083fb) (w 0x12f448342018886 0x14cc3164203807a 0x122c1fa42178a6a 0x6ca10ec00901ce))))) (q (q (q (q (w 0x99418e41b381ba 0x228c09188b28463 0x8f642a889e846b 0xcfa118c2c10461) (w 0x17642ed85b90aea 0x12da120c251047f 0x12e2132c6ef12ae 0x107c22a426797f6)) (q (w 0x2ce059846a84d3 0x206a135c119123d 0x9b61a287830b8e 0x114c3558713035d) (w 0x107c2bf84770062 0xc43c786428063 0x214c2e688628063 0x1d920d7c1a3034e))) (q (q (w 0x9be23b847b083e 0x2592140c6130c69 0x89a142c6ef12ae 0x1fd2113c981000a) (w 0x1448142878592 0x6dc20c8334800b 0x69c07442898a4e 0x31624b80c481d3)) (q (w 0x227a0d3c5750a35 0xa2e45488a30dd2 0x79604581e50d01 0x48461a428f8032) (w 0x2ec147412181f2 0x25453c4291809e 0x5743a588b2852f 0x4f20aec8a51146)))) (q (q (q (w 0x4f643e8997115e 0xf9214dc4111661 0x29c42a883370a72 0xa764b987011152) (w 0x52e451814b1165 0xed214fc1051075 0xfdc01e833d022a 0x8d2152c48508fe)) (q (w 0x3dc26742a9847a 0xfcc3a58b3101f2 0x227c11a88b30516 0x10445a1887d174a) (w 0x10da157c4e50f26 0xad60058149074a 0xb2621686ab08ed 0x3a407c808f0995))) (q (q (w 0xcf446f88e51262 0x13743708581039e 0x1e7a047c4e5159e 0xf4419e875b0386) (w 0x121c45780b504be 0x21f44cb8b7512b6 0x2d63a580b48597 0x17b2168c4d50f99)) (q (w 0x1b5431b42d38a42 0xd143d684d505fe 0x12f425982d485bb 0xb5643e899705be) (w 0xb863f5832d0ff9 0xb9640686eb11f9 0x22c2074c0f901d1 0xa1e073897f050e)))))) (q (q (q (q (q (w 0x2ac25682ad0081 0x13243db85210eb6 0x22c445185ff09e6 0x21f45d288ad1166) (w 0xb9e00480e68083 0x9e05b80270139 0x27646f88e501d1 0x2de398811112c9)) (q (w 0x2dc1cf8bd717c9 0x147461a8526816f 0x2dac06b83a881d3 0x172c17540d78db2) (w 0xbce07b84b08223 0x22b217fc3050369 0xc0645288a90caa 0xc0417386630029))) (q (q (w 0xc0642888b1115a 0x1b3410482550491 0x73c2a984dd00b6 0x183c220850c80b7) (w 0x1a9435087990e1a 0x213c17b82f50493 0x19542af8561071e 0x17212ac531090e)) (q (w 0xfc18485f70282 0x12bc38b80ed04e2 0x11c01d810f0fc6 0x1bcc37085fd04aa) (w 0x137435d84d7174a 0x5d41e7887d068a 0xa41738487030e 0xa94073405d830a)))) (q (q (q (w 0x112413f42038406 0x95417b896b1486 0x956243855f071e 0x235408789310139) (w 0x2b3c12a89190072 0x2e9437987830dc2 0x137427286bb09ae 0xb14180887d068a)) (q (w 0x26c0ee409d890e 0x26e00a83010cc6 0x3e4184812f0ba1 0x95c023810f00b2) (w 0xbec292838f1566 0xa40b2893500ba 0xb9c0ba8185090e 0x1e843798797058a))) (q (q (w 0x16a02cc015068a 0x240448280db16e6 0x5402c884911fe 0xb9c2c084dd0dc2) (w 0x16604d8301058a 0x239402dc0f90199 0x235408781b51262 0x95c42b89190072)) (q (w 0x1494305838f04a6 0x24d400a809d05f6 0x1604243816509ae 0xc0404d82c505ce) (w 0x1b841a287a10de6 0x34202ec05909ba 0xfc417d86090c16 0x250c485873f043a))))) (q (q (q (q (w 0x212447f8905119a 0x1e0c3d087ad00ba 0x26c18083450de6 0x17e400a405980b2) (w 0x75a02ec9331256 0xf64393820f0026 0xe3c25d893110da 0x1e5c00a8095039e)) (q (w 0x26e48e891310be 0xe3c04ec9310085 0x26c46c8015039e 0xb9c444817f105a) (w 0x1b8433d895300ba 0x137417d86f30d9a 0x24ac499891d068a 0x22c4484885f1226))) (q (q (w 0x24fc4e8405980b2 0x148c538405d872a 0x2dcc19b875d0137 0x2b3c17a83eb0ce2) (w 0x25412982570dc2 0x16fc26e84e50ed6 0x247c36381cf0fd2 0xb144598863122a)) (q (w 0x1e94022814a81a3 0x1dac641874d01fe 0x1b1c3e98a4b068a 0x54068811b079e) (w 0x31fa022c2c50b02 0x1f4c35d80d18096 0x74c2f082630ab6 0xd143b5874d01fe)))) (q (q (q (w 0x22a4459889f0b7e 0x43e1628839114e 0x1b3c07380f902ed 0x23940e7804b056e) (w 0x4fc48a891f0fd2 0x1bcc37080ff05f6 0x13743b5825304ae 0x5436385bf068a)) (q (w 0x11602282c5021e 0x114452811b1215 0x1fc13e4045858a 0x43e09782e902e6) (w 0x43c2a682e30ba1 0x1b3c15b80ed01f2 0x137435d86e10ab6 0x22cc48a891f039e))) (q (q (w 0x46e16282e702ea 0x19ac18382531331 0x182c36782b7017a 0x12b426b86e10ab6) (w 0x22a40e784dd0d76 0x5961628839114e 0x3e4087c10f0ba1 0x73c36782b701da)) (q (w 0x266412b84dd0dc2 0xbc421f41d3858a 0x25541b5836f0e0a 0x94c0e9884f0c9e) (w 0x2e9429886090c16 0x1aec25684d71332 0xbec162848710fa 0x171408d8165043b))))))) (q (w 0x54173848702ea 0x5208dc059008a 0x240448582fb03a6 0xb9c08d88a511fe) (w 0x22c04502ea 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805962143481282566),(2,128657893703713),(4,1761313),(6,98967590600871),(7,7261870236195220250834057556320294),(8,4612194984013112729647),(10,46),(11,24846642993039092099235815724867576661325478240270),(13,3367551376800415157656411500290138221190660130),(15,421967084667289578646179748031015021772834),(17,34155844189827211689476125),(18,123709487775768),(19,576949579437717825921834164366),(20,123155503128600),(21,8523413693231168536719),(22,1117021358502322231),(23,1058472920454586482),(24,75264155689210246304727155),(26,75264118786715999410110511),(27,995415378846400626),(28,1080990361922691111),(29,1080987066341130273),(30,12987016787981905813536),(32,41210936187413886117828652423627358263),(33,589421233734336549391709442841101262397458),(34,9150643532931240239159),(35,16107331696),(36,16617317566371968235132804166471385113),(37,123159732002961),(42,58830448975883),(43,1598832848935682120),(44,9150666053678559658039),(45,122406949217166702147682314),(46,71032324934667892685979762),(47,131949113770035),(48,170158797759894530105953503904390208618523),(49,247605841542268906194375720979),(50,856683826994272049810003722269),(51,1058470171004977307),(52,8117288054694513631372),(53,1058472920454709362),(54,554663634312837386727342948385),(55,20605407258870378477400997210175758358),(56,136905372827849),(58,562982392705581081),(59,62126165450784),(61,8707854107422428995729),(62,1121528813870399654),(64,1058472920454684786),(71,581866276650408881920485548079),(73,127007485730951),(77,886472062269703258505560383535),(78,39555389699230481628396695913810458646689918238753),(79,136905574072434),(80,1058472921126355058),(81,815239503753166984),(82,129207314800801),(84,68457675951880885720917219554778955808),(85,14942407690241203429452),(86,127243907144467899847467030),(87,136905372410025),(88,554663028300166861997882998806),(89,9187564043219535093792),(90,2535583481012140424776713698328608),(91,916146661986465927071563407410),(96,2535583481010775235092725908193312),(97,6368961373795883984928796530057262),(98,544997683828957216),(99,131956093378672),(100,309519770349819125342000234528),(101,120410952581174),(102,1823976541990764550),(103,309519770608100586511955058720),(104,9150593953197862887482),(105,5030607071604592314727772222570528),(106,2535598340524442599377111708090400),(107,581901642269121697734481494150),(108,111230030895666729744859183),(109,1035951066040360999),(110,16712081577),(112,1035951069262037025),(113,442401),(114,34230156474941688915078680511498338336),(115,1753174),(116,916146661986501892092209881143),(117,11142914413077152972814),(119,11585118260682304167978),(120,29922832695026112912244742),(121,12322934001327489499150),(125,206724829847640),(127,1278013),(130,14429610098),(131,1441218405171699737),(132,614085963796077076958104993824),(133,124259512541298),(134,856725237610634951045295849498),(135,217805639943657379109220082606414173110278),(136,33800726736819472334964161045312848277314386149382),(137,1841990940500246534),(138,1657386792058101839),(139,481918149437308975),(140,68723436568618),(142,458806),(143,136905372541080),(144,4125794409231288888138392282597397246993645578),(145,563003285842821152),(147,11585672236975601967130),(148,123698950635536),(150,6789217058629136621704),(152,9187311809207695777850),(155,4243160996958571937803),(158,8523328073703642333216),(159,1441288234025467936),(161,136347160084538),(162,986399382491603083),(165,106394622720074104971935776),(166,72842392862798617900441632),(167,156547503123621811077211596800599508926496),(168,4192704813099271214107045073969407627696111650),(169,3166841946426044148029137236295895989476368410),(170,213862662881379),(171,5030619483347182149321733811871858),(172,15200662114420499152913),(174,74961924220795239835058208),(175,1040445321497026649),(176,307039356319764441765379637276),(177,1062978718233100426),(178,69517846858843542249725999),(179,560846487607681651636061299322229667151904),(180,1824012830304206920),(182,13208990287238907355206),(183,12987052816778589241376),(184,12987070831176561827872),(187,247605841542286926641138581510),(188,15053047625036465766440),(189,932329795529916561),(190,479138343840596640478122039811007288967193),(192,1747451636638908488),(193,14698537099),(203,702628070041591866),(204,1040451924875927757),(205,925745),(206,15100747921),(207,66524413296672),(211,9187564046525453377748),(212,91819019944070),(213,1346594981489491974),(214,41210936229538910693161489344259833970),(215,15704399907),(216,1837523629186318408),(217,136905372786802),(218,14905419600110310195234),(219,1058472920723660914),(220,95117554827398),(221,71032472508619935760752774),(225,194621209362531),(229,8276094665860160089352909041008672),(234,8892109854235006476430),(235,1751918947952836614),(236,20106845318688828603590038584048320546),(237,1360219032015683619),(238,1117024653010133024),(241,8782530964222715566986650928168974),(242,23575307942155871548686342),(243,63140865398124028221031242144504447048),(244,4828538781645441308013817529345676446766735378),(246,4132543599405718667321),(247,36272091640008665385730100),(248,114859759901061978576609312),(249,7600567508011141423136),(252,1117024664687157303),(253,309519165997517732022256468002),(254,61147003124512628533347503399548428322),(255,1085496717980836020),(256,517287686287229437162144291390661566562336),(257,275402449259905034069914568412888987673142744322793504),(258,136355549880457),(262,16617317566371967976878387134537662489),(266,1121528814071767155),(267,208915598712892),(268,10994736881380184383498),(269,11544125578),(270,38218550373874499573148265308091768879),(272,118211393167499),(274,123155504037921),(275,747786514153224225637118779406),(276,86322065752118),(277,1540279456911474758),(279,1058473471284396146),(280,1441214006856851488),(281,255045873156951779398740230154),(282,981838050449899552),(283,1058470170803470504),(284,74962034162581921828585504),(285,136905372786861),(286,1080977166776803386),(287,9187564045424599105650),(288,9187564045424598597681),(292,255926110645628518909796914346370866223997352501641250),(302,100952906644966426995671087),(303,14942425704640249831496),(304,9150666037725439057952),(306,9187564043225844105331),(307,8855495625552529277082),(308,8486488680436583743688),(309,1035883993348063274),(310,2434168957718266375670545084858400),(311,1040451924875903126),(314,411077715827796721407849408258558233034758),(318,463901001343385614),(320,136903493353586),(321,12081062034),(322,75264524660127114852950131),(323,9150548914450796593207),(324,8892389116448727433330),(325,846820508149536170096906944534),(327,23575307964674969264316426),(328,2877845212730971258895),(330,15052993577442286829597),(331,1058466322848465041),(332,2150183024433192946639856491315210),(333,4612203985716957077578),(334,7261699395936880447103679129378863),(335,968349795180494906),(336,481918149437284378),(339,111829918476946136319320103),(340,8855419053355559239712),(343,313096003208609660131845580967407717376032),(346,1058466323317743731),(351,4237311745521495003116912528462460427499331618),(356,120960977658003),(357,170161290346365122795687037594315446894624),(359,25841274978329),(360,14020088505352818483229),(361,111838699127129623132520498),(362,71032656976035377176051744),(365,136904768290968),(366,9187307279764779655197),(367,1585320401323098144),(368,63145348290998604325354097906867986456),(370,846816878936737813310948958263),(371,704545),(375,931043344219167655751412285492),(376,4612231007314721300560),(377,16617114653136088087164933247317655558),(382,981868841540862042),(383,2028466283285891480484579008274438),(386,14942272559708702466054),(388,720660613043462279),(389,2515266397298923014271456770277404),(396,175925887434784),(397,62129386946608),(399,37783396502000237560561704),(400,1058472920723611762),(401,1058472920119132274),(402,14351922699557398528015),(415,1121514518407086194),(418,413),(419,98531328466168114862940166),(422,17530678889124769464139782),(423,707147614735442062),(427,297135835857889432578000748568),(428,8670956116770867437683),(433,15052993577442018517068),(436,9003029041347177382002),(441,4125806661722910743014263376384913609589063714),(445,34155733468823775514845216),(446,981863890114265121),(450,11806425144171730042905),(451,644071375254192175),(454,2211005499581924213504224828604426),(455,1441214007192518703),(457,1040451924674601102),(459,9150666051479267647654),(461,16711065657),(462,124252666609715),(464,123155771768865),(465,132506923425997),(469,1010265462141132823407404638240),(470,52174227224088951577941800193437548550),(476,4464548958985185861649),(478,16644243513),(479,15200626076826045120544),(484,1441288230401343520),(489,17115838926879030924528188660329398278),(490,309515236545922659105659748386),(492,7870322672225898957079418149060642),(493,1504246261309063238),(494,1504246261309063182),(495,1504246261309030414),(496,1504245711217672206),(497,14315123814493904920648),(509,1657386792527724591),(511,83569394016289),(512,9187564043223227007144),(518,2332724718724998253256490438705158),(519,69521278363136448215449715),(524,1085496717980950733),(525,14020088512500852293692),(526,846853145309220564801958363154),(530,120410819158130),(531,1441288235904745504),(532,117112149532786),(533,120410953375858),(536,120410684416114),(537,75264524642109967228846195),(542,8670960626971927199878),(543,846853145309220565352855535686),(545,1585320401323032608),(547,1116975727226069046),(549,6369444173129812637842476311650351),(554,1035946125889749192),(555,9003002017000365203609),(556,1585320401323098192),(559,563012631691485213),(560,1666451723256750181),(563,1540279456911376406),(565,68723436552224),(570,32989308600346),(572,4694475664285441633123424192337446827991564322),(574,9150643533478043730034),(576,1360130521329647633),(580,963853889651286074),(582,68722698223645),(585,1504311682318065678),(586,1058456975187476648),(588,4612194978516896579613),(591,1414163272303001611),(597,53332488683552),(598,563016481593032760),(600,247603725516224686323537100806),(605,707149264002883726),(607,4243016879570600337430),(611,1085466478122246202),(617,30790016974870),(619,66528238829624),(620,463918595677175822),(622,432),(626,420),(627,416),(630,8855491110949597167664),(631,136904701190297),(634,563013731606028348),(635,100949106403997718168330257),(637,3948067152569081397327),(638,424),(639,32438948806682),(641,1121523315976560841),(645,9187537018878160076914),(647,53332220182560),(648,3758489632),(650,132506923385005),(656,194620672491619),(657,194621209395299),(658,1441220604195176496),(659,129208120270962),(660,15705358563),(661,15436898419),(662,15705333875),(668,132506856521931),(671,57181517660198),(674,33798608172834084806772845579677294219875745857570),(677,1612415116274950179),(679,53330005327897),(683,121510666248348),(684,15100780689),(686,61146921975065661993044060364001869858),(689,517972787932512298),(690,13282160193960348811304),(691,13282196222757367775272),(692,891425031574052344718489354278),(695,1441288236307447840),(697,487304290122605574901487157182466651111458),(699,86321730297995),(700,7416298266895443984529),(701,6789122479188201316487),(707,32342566095827116572925966),(708,1630361895557537869),(709,53332421509149),(713,2028456387322359838346022978994186),(715,14698602643),(724,32989040082969),(728,1058470171139219594),(729,277331515939561726010775109666),(731,13429788193594314203180),(734,32989308665882),(735,66524144861216),(736,544988887132012576),(741,503637012683250568798615480422418822086662),(743,1657386792527921200),(744,247606143921333798935885725702),(745,1657386792259289136),(750,69823804979423094368157810),(751,1121525515402666098),(753,69521499201562003577888790),(754,13208990254245236752422),(755,1080987062314065952),(757,11806479189566281744401),(760,8707921672962785788108),(761,563012083009585200),(764,563012079788089376),(765,1693419988130136120),(768,1058473471284412530),(769,123154967003169),(770,131951059501088),(774,20771621605576233810990787261303758882),(775,13724936101522781667380),(777,136905641074802),(778,136904365744242),(779,1085464275340427320),(780,11142887389280432676878),(783,563003285909995552),(786,277330306866190676790396420130),(788,1693419988130267192),(790,1711436585663037500),(793,136904768422005),(800,463901001410535438),(801,136904768651379),(805,53330273763357),(807,277330306866150144393750085666),(808,37783174879837282938126358),(809,68726725247035),(810,4464621029226963460152),(811,9150643533480191475826),(812,1441218403963764753),(813,508960090113040416),(814,1080925487179907114),(817,544997681010171936),(820,14315123789751604543522),(824,15089887040847405711394),(825,62126433886240),(826,13893181575),(827,517946946456313882),(828,2810167),(829,3547451),(830,13893189647),(833,3318031),(835,50031738830877),(836,1843233),(839,3186971),(842,3318043),(843,3350811),(846,3514653),(848,14499591230488700059682),(849,14647165183078376472610),(851,136903627808882),(852,109411771653779054783848495),(857,121510330515570),(858,3187043),(859,3186987),(860,3252585),(861,66527433523256),(863,3350827),(865,309521584070576447957808676896),(867,30789479956497),(868,277330306866150144393750110242),(869,12986944727088460570656),(870,3547439),(871,1396182408629731366),(872,136349911293980),(874,16711614581),(876,129207784521866),(878,11585257898659300130863),(880,3547447),(881,136905372827879),(883,12765664863547799822362),(887,1121528813870358643),(891,544988887400505424),(894,3547457),(895,1121528814138876018),(897,3318091),(898,3318099),(904,4612194984015663063088),(906,129758143275051),(907,1080944184179867760),(911,1058466322848080019),(912,3514703),(915,1116972981198831736),(918,1117015867520909405),(919,13355929156955920621615),(920,129207784661199),(921,136905574195431),(924,11806461172968749006865),(926,13892722759),(928,48362825760364177378099336),(929,3514715),(930,120410953269362),(931,4243233054552609906714),(933,563003285842886688),(935,47455983803686217311174796),(937,1441218405239021600),(939,517964540790104090),(943,63779392602162),(945,12987070831177098764368),(949,4026990624),(953,1040455773166624934),(956,16174129201),(958,3991996744684384869592982791661288652735299618),(960,136905573687442),(964,15053101674829869383732),(969,3449203),(971,15772278923),(975,58830449360938),(977,136905372541043),(978,129207314800782),(979,12617969311017995788295),(983,15503909071),(984,1950089428668399638),(986,129207314800785),(989,100949475365906288218857546),(992,2213825487468602064910),(993,175925887369248),(994,2312442300355490579888528234397719),(995,1441184320109936669),(997,12987016787981637378080),(1003,123155503333409),(1004,136901345615986),(1005,72544220164525770350887084),(1008,12175256457150223441930),(1020,136904768725107),(1021,9150566931048664883227),(1028,15201202550773226143769),(1033,1441220608355901472),(1037,4026925088),(1039,465522895143708307142464802077541291606022),(1042,1035951070067343393),(1048,14020966716625668972576),(1051,80273610948662),(1053,80273610948666),(1058,1035951623783432392),(1062,14430101639),(1064,16643473465),(1069,13577366650333239574575),(1072,517946396431958042),(1074,98967590600828),(1075,136354541805623),(1076,563012083009683516),(1078,1360149213027319846),(1081,26391433527334),(1082,14315123789751940145186),(1084,15101132957),(1086,428),(1087,131949717233711),(1092,1117015862554853409),(1104,1008923972396064826),(1111,12987052816778924843040),(1122,120410952876146),(1124,1441220604195176480),(1131,1067473522573025395),(1134,891353100192605840606174502952),(1135,108202661326189092844003375),(1138,3800385095994014294027),(1140,11806479223651947700256),(1142,12618036865563303231567),(1160,8338910223695174844530),(1165,689133216293068935),(1172,11807033228531675299872),(1175,481935743771099215),(1176,11437373171306787553299),(1179,616566985867709923647262515232),(1180,12322934001327489499206),(1181,1121528812595151024),(1185,9150621011627119288416),(1191,136905372278929),(1192,4612167936026800947247),(1193,96723215838844014482128951),(1194,14905419600110645796898),(1195,1121528813870276723),(1196,8043744285425212391538),(1197,544988887064903712),(1198,3383611),(1199,3481959),(1200,11807033179050565034016),(1201,1121520566325100658),(1203,981868288160776225),(1205,13577312604388260962351),(1206,11142297321521979711530),(1207,2515288693821595256373964144181282),(1208,123155772538913),(1209,1053968764360220730),(1210,1441214006924009504),(1216,11142315338119512449038),(1217,91277847448039477437923375),(1222,1049465171444646094),(1227,3514721),(1228,4026990640),(1230,3481935),(1231,1080895800164605984),(1232,1117015867252506713),(1236,80273610948732),(1237,86322065752122),(1241,297137346941367964621597106216),(1242,15503843463),(1247,123709756276893),(1248,931005871208527255603281461304),(1249,84122774093878),(1251,94909827478771120194125871),(1253,3383607),(1256,968390482010407065),(1257,1441220604195110944),(1258,3088727),(1262,1117015867252219958),(1264,136354475016249),(1265,130306826453197),(1273,1843345),(1281,986399382491603098),(1288,118211392708743),(1295,120410080493651),(1299,16644513965),(1304,1035947767102824487),(1308,616564261504849560192244039702),(1313,508960090381549647),(1315,1121528814138876109),(1317,78620316352528),(1318,136904701657257),(1319,11142315338119445266446),(1323,981863890114289680),(1335,616566985867709923647262523424),(1336,13208332681418425950255),(1339,129207784136843),(1351,3416427),(1359,108202698242195238399959087),(1363,129758144512172),(1369,131951059410991),(1383,3449191),(1390,1117025214578606280),(1412,15101296793),(1420,1117021358501781547),(1424,129207314800838),(1432,563003285842837578),(1440,13356005721448725102666),(1443,136905372786864),(1444,11437499272096421175318),(1448,132506856521949),(1455,13893157009),(1457,15089999657227509891106),(1461,127008761233542),(1463,1035941169227751463),(1465,11437499272096421175334),(1466,12987052816778052313120),(1467,130306021105806),(1471,128646484713515),(1472,6288294741278460835101375423963174),(1480,1630433370859986986),(1482,1117019159478525991),(1483,1666466566462398514),(1490,3514711),(1499,136905372786872),(1501,1843353),(1505,13893189767),(1511,747805852612901954708832616486),(1515,127007486197961),(1516,129207314800775),(1519,1085496717511073962),(1522,121510733349021),(1532,120960977617043),(1533,1080993118353596618),(1551,113813011087375),(1556,13872496536165609562167),(1568,1612416766616059942),(1569,14430126233),(1575,1080992560945946667),(1578,128651182333995),(1593,9150666047630171045977),(1597,1843357),(1599,1117015867252219962),(1607,132506856513737),(1609,127558852821160),(1611,8486430074260350001227),(1617,1121528814004502732),(1629,16644841529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2398169 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23642a088dd07bd 0x3b4078817b0042 0x127c09780bb048a 0x9e433b81190572) (w 0x1a843b485690a46 0xaf41ec82530d6a 0x1dac23589610582 0x1bcc17d891310be)) (q (w 0x19ec37086cd068a 0x2b3c43e872109ba 0x95c087402189ca 0x266415980ed01f2) (w 0x3c626e86e1056e 0x12ec0f280130e4d 0x236403f820f0f2e 0xc54021864110e6))) (q (q (w 0x61c498882d01e2 0x5d4173888902fe 0x1b8433d89530042 0x2e541a284dd0de6) (w 0x24cc48e82fb002a 0x22c4484885f1226 0x160402c85c5008a 0x1161ce82b28043)) (q (w 0x1dac02ccc7b01fd 0x1a2401082c5021f 0x32ec464411b8042 0x1bcc499868903a7) (w 0x8408d88b1068a 0x18d45cb898c8043 0x3e413a411b8c72 0x25b415c89310346)))) (q (q (q (w 0x9561718245839e 0x19044b680510531 0xdca131c8391152 0x9e417b8245109e) (w 0x8c403b828d04c6 0xd14379825b0ce6 0x1e4c26e86e10d9a 0x14bc2f4427f89ca)) (q (w 0x3e40eb42998a6a 0x2f40d542a59262 0x640d182230432 0x2dcc15982b700a2) (w 0x6ae0e7864112da 0x2dcc17a81c706e5 0x22a4427827905ee 0x86612d838f0356))) (q (q (w 0xe3a174c1cf0a7d 0x2dca0d5c25b0356 0x61c0f2409d813a 0x20f41a180511262) (w 0x19044b6889f119a 0x1b340e788df14e2 0x139456784dd0dc2 0xaf4131430185ce)) (q (w 0x267c12d86730462 0xd1437988a7115a 0x75a131c4dd0d9a 0x190449882b90032) (w 0x8241b98669039e 0xaf424f82eb0346 0x96c10c83110582 0x6613c829905ce))))) (q (q (q (q (w 0x15043af85510c65 0x11ec23b83370812 0x137437082b901da 0xd5a10cc4e5159e) (w 0xe7c0dd430d8876 0x2f645fd843c8377 0x8640734317873e 0xaec48f827f039e)) (q (w 0xa6430e80770bf2 0x9fe13c84e50f26 0x3b418ec12f02f5 0xae43028677100e) (w 0x24b401c82fb00ea 0x1604131827904fe 0xc9e01084dd0dc2 0x194c16884c30275))) (q (q (w 0xaf434785b30176 0x239433b825304ae 0x23241ec82b902e2 0xe446a82fb08d6) (w 0x9fc49688571232 0x1b843c98299064e 0x1bcc3a687ad0d9a 0xd1426e84e504f2)) (q (w 0x160400a85e704c6 0x4042bd43278042 0x7ea194c7971076 0x2a7c4b587630aaa) (w 0x12ec194889f047a 0xb0415e864100fe 0x6ac12d87d30576 0x1f5c1d088ad030e)))) (q (q (q (w 0x20e445288a91166 0xc9c17381750b02 0xd143c1874d0de6 0x2b3c26e86e10d9a) (w 0x24b20d5c01509ca 0x1b341a286f30032 0x1e4c26e867b0dc2 0x3dc0f4401989ca)) (q (w 0x19ec37082e701da 0x1d7420a82d2865b 0xb4e338866903ae 0xb0415e81cf039a) (w 0x4bc19684d30572 0x19dc24f81a30412 0xa6400c82fb0232 0x19ec3c981ab04f2))) (q (q (w 0x5426e84e50dc2 0x18742c0832705ce 0x16a401240198042 0x14640c7819301fe) (w 0x6ae097832c804b 0x24c407c849f03ad 0x2324193c3d90572 0x215c01c80e705f6)) (q (w 0x1bcc13f8025125a 0x19ec37086cd068a 0x98c13c829909ba 0x642c084e50f26) (w 0x643448021002a 0x236c101865a8033 0x1604485891f125a 0x1c841a287830e9a)))))) (q (q (q (q (q (w 0x307a012c4a110fa 0x21fc5388641066e 0x80e2728acf123e 0x1f8c5388337052d) (w 0x80c2fc85eb1232 0x1bcc398839f0a3a 0x98c2728acf068a 0x231214bc581002a)) (q (w 0x201c04780e70206 0x17e403a891911aa 0x98c00c8297004a 0x80a012c581002a) (w 0x148c07380ed00ba 0xb8c35a82450572 0x8c41ec82bd101a 0x21b403b83850ce6))) (q (q (w 0x247c496887f039e 0x1bcc2c08863122a 0x137437086cd068a 0x11141b682be80bb) (w 0x13d4091874b0986 0x232442b890f11ee 0x1742fc82fb08d6 0x1761a287ad0de6)) (q (w 0x214073804b14ad 0x1904047803d105e 0x21fc46d88fd0046 0x218c48a891f125a) (w 0x194a01ec3450e9a 0x5c426182458b66 0x23dc1298257057a 0x11ac464885711aa)))) (q (q (q (w 0x9402e803d0bf2 0xd14379874d04c6 0x642c080150bce 0x16a40ce8806804b) (w 0xf607f86730c0a 0x31ec07f89f30c09 0x5b404f4025804a 0x150c19b8b2080bb)) (q (w 0x5b60e787310a3a 0x542728acf1152 0xc541c383ec833b 0x73c53880f1066e) (w 0x139456782e702ea 0x98c3da80e084c7 0x80c0ce82fb042e 0x94398839f0a3a))) (q (q (w 0x67600a83450f5a 0x21b4101c5a10e29 0x227c0e7896b0f76 0x1e0c45288a9115a) (w 0x1c8426e86cd068a 0xb9c0ce826390fa 0x236a14bc015004a 0xc02171c91f011e)) (q (w 0x20f418a83d902aa 0x16040e7808f01e2 0x85c26e86cd02ea 0x67414b82e305f6) (w 0x6401282e7002a 0x119a0aac3450f5a 0x7ec4d980f706e2 0x16b416082bd0086))))) (q (q (q (q (w 0x25ac1c787630ba6 0x2464468825b07ee 0x85c0aa884f1202 0x67414b82e305f6) (w 0x9417380190c3a 0x1eb43c1874d0de6 0x2e9426e867b068a 0x55600a802110fa)) (q (w 0x79415980bd056d 0x20ec19480130576 0x21b412684bb00a2 0x73c12d87d31496) (w 0x1f5c1d088ad030e 0x5d441c88a51152 0x5426e86e10d9a 0x1460128797079e))) (q (q (w 0x12ec0f280131351 0xffc4178931041e 0x73c4b68641012a 0x180c47e8023030e) (w 0x242c48f892d10fe 0x1b341738863122a 0x4e1e784dd0dc2 0x79435a801d0135)) (q (w 0x19040d1820f07b2 0x24c4078831512da 0x1b341738175039e 0x139456784dd0dc2) (w 0xe3c1cd84f48047 0x61c011891911e6 0x85c1e786f30b02 0x1eb43cb801305f6)))) (q (q (q (w 0x83c0eb409b868a 0x21b412683d90106 0x8c12d838f1262 0x2124480890501b6) (w 0x4c17d82170136 0x16041e7879700a2 0x1bcc01282e70032 0x1b8436683450f5a)) (q (w 0x55400a802109ba 0x9417382630027 0x23c0114051802a 0x7ba041c2e70b02) (w 0x11642d682bd090a 0xe3c26184f50ec6 0x23cc46883f712d6 0x18740c380831232))) (q (q (w 0x1e0c3a686f305ce 0xd143d682fb042e 0x240404788cc8137 0x144171809b011f) (w 0x8400a81550026 0x4e01282e70032 0x4e00986890049 0x108c2a085510c85)) (q (w 0x11ec23b883b066e 0x1374370884d001e 0x182007c4e5159e 0x39c208875708fe) (w 0x1d2c1b68797001e 0x73c45182350986 0x22a445980150e62 0xf3c2c088a7114a))))))) (q (q (q (q (q (q (w 0x4da007c0210a56 0x24c407c81d7041e 0xf6415d821901ce 0x23f40e78b730572) (w 0x1b843668863123e 0x1e4c13c829909ba 0xb7409d401989ca 0x130c0f8402591de)) (q (w 0x1461a287ad0de6 0x9402882191201 0x2ec0eb80f901ce 0x90c33482b90d1e) (w 0xaf433b849f0346 0x46412982570576 0x6423588c905f6 0x9e414c80150e62))) (q (q (w 0xd14379852b001e 0x1e4c26e867b0dc2 0x5b2007c02109ca 0xa7a030c4e5159e) (w 0x116c598409b909a 0x17f40f7805d0766 0x26c073847f0402 0x1d2c418836d0f2e)) (q (w 0x18445184c30246 0x229445488b3002a 0x171430e8581114e 0xd143d6874d0de6) (w 0x8400784e5159e 0x8844d4405d8026 0x18619f884d020a 0x25b414682c104a9)))) (q (q (q (w 0x1b84366881b0a22 0x16441f4409b89ba 0x184c04a85d9013e 0x94412c893b0fd2) (w 0x247c03080e70136 0x4c00a83a3122a 0x274408f40618042 0x24ea082c6a7067e)) (q (w 0x232412882bb0502 0xe8c02e806108d6 0x4c1a286f3001e 0x3d4058400f8042) (w 0x229407387f50912 0xb0c07a87b080bb 0x186172880d0e6e 0x2c61408ca30c71))) (q (q (w 0x2294459829b1145 0xdfc52583e8823f 0xf3c452811f030e 0xc7433b413785ce) (w 0x259c1be82fb05fa 0x2cc4101865282ab 0xb9c20882790232 0x643cb81550986)) (q (w 0x542958731026e 0x178a0aac021001e 0xbec33b84dd0356 0x640aa884911fe) (w 0x14ac398813704f2 0x556010800f002a 0x125404a87d90449 0xe7c3d280dd0a2a))))) (q (q (q (q (w 0x209404a81d482db 0x1544174817501c2 0x184c04f86310a3a 0x25642dd8071066a) (w 0x2405882d905ae 0xa2038c16d002a 0x240204fc071030a 0x17542a8809f05d2)) (q (w 0x256430a851d0b22 0x253c04a81d507d2 0x5b4038822512e2 0x2400a81550746) (w 0x84009800f02ea 0x16a412c8128801f 0x3fc4598817091a 0x1d0c03a82e080e3))) (q (q (w 0x137443e87ad0cf6 0x1c400c8bbb068a 0x54295873118f6 0x1c6010800f0d12) (w 0x184c35980070f01 0x155c1f584f106c2 0x144c052816b18f6 0x1c41d181050a32)) (q (w 0x3e0108013001e 0x1c63d182690669 0x1e4c14c80c911b5 0x194204fc27909ca) (w 0x2032052c2c301ea 0x1a4a07ac46b0a9e 0x3dc07c813b0006 0x19ec26985bd093e)))) (q (q (q (w 0xa9415c400389ba 0x44c0e5412987b2 0x44e0b8893101f2 0x23b4288847f03d9) (w 0xfcc2ed840d04a2 0xf6c04480870aa2 0xcf426c8a9f02e2 0x229c454889f1166)) (q (w 0xd143a685c51072 0x2b3c43e8ba50e42 0xc941ec415589ca 0x73c26c8b731262) (w 0x5ae46d8863123e 0x2554498805b0571 0xaf40d1820f0486 0x5ac464811908d6))) (q (q (w 0xd1437982790532 0x1e4c26e86e10d9a 0x554452405b89ca 0xad436c837f00b6) (w 0x8420c807101ce 0x54009852b001e 0x103c2d4830c80e3 0x1e8c025845501fe)) (q (w 0xfe41f980e70fa6 0x8d40b882af0e96 0x229c44f88a31166 0x5561a2874d0c3a) (w 0x2ec34a80510049 0x90c33b89550572 0xaec15e81a3041e 0x232408c82fb08d6)))))) (q (q (q (q (q (w 0x55413c80190532 0x137437083450de6 0x39a012c4e50f26 0x46c182815581f2) (w 0xaec15e867712aa 0x232417d846b0572 0x242c47780db04f2 0x94452884911fe)) (q (w 0x1b841a286f300e2 0x3c272879309ba 0x9600a80130042 0x20ec1f0807f0975) (w 0x50436c830906fe 0x227c3e982b5067a 0x5d429588a90742 0x2dba038c2e70012))) (q (q (w 0xae4283824707ba 0x4bc2d0832d0ca6 0x68c10386770b32 0xdfc0b5811905f6) (w 0x9e414c82b50db2 0x137437086cd00e2 0x13943c9887d0e42 0xa40c382e70012)) (q (w 0x3c00a852b030a 0xd343ab4071804a 0x130c1c480f901ee 0x228c459811f0516) (w 0x28c208dc839113e 0xb0415e81cd05fe 0x4bc1968b490572 0xbec0d182090cee)))) (q (q (q (w 0x46c13c80190232 0x1b840bf807108c2 0x1e4c43e8ba509ba 0x94173800909ca) (w 0x1c6010800f002a 0x23fc46680db0139 0xb9c03888a51092 0x137433d86e1004a)) (q (w 0x1d12012c00f002a 0x42c28e8a71066e 0x200a038c4e5159e 0x22a448f80751886) (w 0x1f0a04ec42b00e2 0x1f4c128804b01fe 0x22cc09183f9047e 0xd14379889f1146))) (q (q (w 0x16ec06e886481b7 0x46e30a81ff0be2 0x1fa41eb82590c81 0x194417804b04ba) (w 0x23f408d851d14e2 0x1d0c39088db123e 0x1962728acf10fa 0x36c032824108d5)) (q (w 0x3c0128013013a 0x1f72032c021002a 0x117c2f588210096 0x19447788a51216) (w 0x941a286f3013a 0x11fc02b4065802a 0x5c405a852306e2 0x22cc19e88df153e))))) (q (q (q (q (w 0x229c45288a9113e 0x139456783450e9a 0x2c42dc85d880af 0x232423582bb04a2) (w 0x160402b809d85c6 0x541a286f30026 0x39c0128021001e 0x237c44f405780ca)) (q (w 0x8c46840659152 0x131c2ed4023919e 0x14743e985510c2a 0x227c0328187153e) (w 0x2b3c00988a51152 0x15c173802109ca 0x2d60078015004a 0x184c21286b308ad))) (q (q (w 0x17640d385da81b7 0xc54001827101b6 0x36e25082e704a2 0x16e41cc84e300f5) (w 0x36c4cc82bb0162 0x409a85d080f7 0x1de44cc82c10086 0x1ec47984c30ca6)) (q (w 0x20c2a580e1104a 0x61c0bf80290046 0x137433d8581030a 0x85c17384e5159e) (w 0x23c1a287ad05f6 0x15c17380b505c6 0x4c0108015004a 0x1e8c4224001801e)))) (q (q (q (w 0x9607f85a88047 0x14640c9818f0fea 0x63c012880c8087 0x10c00040258326) (w 0xdfc15a86d88087 0x401180e700b6 0x54021852b0026 0x4a202bc021001e)) (q (w 0x232424f81a30486 0x6417d846b0232 0xa6401180e700ae 0x19ec3c9804304f2) (w 0x139437986cd0dc2 0x8400a834509ba 0x66000800f0026 0x8e2898071006d))) (q (q (w 0x144c0118035006d 0x8c04e80e68047 0x10c00a83450de6 0x3c00980210032) (w 0x600086890002 0xbd40f081a1003d 0x1dac2888b7305ee 0x1e4c14c84dd0dc2)) (q (w 0x22b2007c27909ca 0x4e00a88b10cc6 0xb0415e82f708f1 0x1dc2fc867309ca) (w 0x6642f89131256 0x198c1a286f30add 0x4c13c8019002a 0x5400085370b02)))))))) (q (q (q (q (q (q (q (w 0x2dc3ab88a28027 0x92c44f85070522 0x88c158896b07f6 0x3dc1858275045a) (w 0x2b4149856101f2 0x1aec3c186cd0f26 0x1374272899909ae 0x12b40c3817f068a)) (q (w 0x31fc45283a104b6 0x441c88a7115a 0x4c1738009002a 0x91c0f14019858a) (w 0x4bc2de88610626 0x2dcc14c81a103d2 0x19ec3c980ed01ee 0x137427284d30dc2))) (q (q (w 0x6400fc27905ce 0x661628013002a 0x266407f89bf0081 0x5d400085370b02) (w 0x64162801305ce 0x54456825b114e 0x19ec22585248033 0x8617d86fd0dc2)) (q (w 0x54162801f0031 0x10542f640198026 0x1ad40e68521019a 0xcb40da86690572) (w 0xbac24f812f0412 0x1b8433d87930b7a 0x139418882c1057a 0x244c13c801f09ba)))) (q (q (q (w 0xb9c00c88b110be 0x429b85810026 0x4244584013802a 0x662e280010a6e) (w 0x26844e0815112b5 0x218c3f4804b01ce 0x1ce412980ff1216 0xb142df875311d2)) (q (w 0x1bcc2e280150a6e 0x400c83450f42 0x1fec5ef826e8047 0x172a01ac04b0206) (w 0x2ec01a852102aa 0x90c33882b90eba 0x94c12b82bd040e 0x232408c87e712a6))) (q (q (w 0x49c2f582fb13a6 0x8c42f89091266 0x1b8433d87930532 0xd1426e84e50de6) (w 0x14dc2c0801904f2 0x4e00980150002 0x660098851021d 0x23a4011c0250a31)) (q (w 0x940e98932804b 0x4c00c83450de6 0x660a08a028027 0x482012c09906b1) (w 0x3dc3ca895d093e 0x232432880210de6 0x110a01ac2fb04f2 0x31fc0a14037857e))))) (q (q (q (q (w 0x73415c40418012 0xb1400f404381f2 0x16e10482d280af 0x46416082bd093e) (w 0x217c499801f05f6 0x1e4c021829900ae 0x137427286e10cf6 0x10413c82e70b02)) (q (w 0x4c00a80010a6e 0x245dd82868083 0x7a02bc0410026 0x104009801510ce) (w 0x2042ee401380ae 0xbe293802f00d6 0x404233833716d5 0xbd40ec404181da))) (q (q (w 0x1dac42b8c7304a6 0x15e16280770b7e 0x31cc4ad836f0d75 0x39c03b8057120a) (w 0x25bc2ae4057858a 0xdec44f406b85ee 0x39c2438057115a 0x572038c2c50bce)) (q (w 0x14dc038873100ae 0x4c00a802f0a4e 0x17e449940718002 0x5403888b11256) (w 0x1ee141847c80e3 0x15b42188c93037e 0x149c0db82890cae 0x256c3128c288103)))) (q (q (q (w 0xbec17a890b10c6 0x1e843b582530296 0xd1416285bf0e9a 0x5401780e70a6e) (w 0x4c03880810b8a 0x11fc15f40838002 0x11ac3b587ad090a 0xbec1a2874b0246)) (q (w 0x1eb401b87c2811f 0xbfa01bc6f30e9a 0x10c17582ed0412 0x24ca04cc9cb12ba) (w 0x217c4898909011e 0x20c47d872d1162 0xbc07380710102 0x1c60008013002a))) (q (q (w 0x195c21881ad0a25 0x1c405081b70102 0x1c60098001005e 0x137426b86e10089) (w 0x7142a8822e808b 0x20e29380450d76 0x81411781f71925 0x7d4006409d8a4e)) (q (w 0x3609580a3144e 0x3b40208679056d 0x102006c1c5001a 0x15440958c2913aa) (w 0xa4006822f072e 0x5d42938185090e 0x36162809d05ce 0xd1417d86f3071d)))))) (q (q (q (q (q (w 0x34452890b120a 0x4c00a8071058a 0x3f403d400d8002 0x266415d812b025a) (w 0x5fc17d8029105a 0x2424499825b030a 0x27400688b11256 0x4038801502ea)) (q (w 0x121c041400d8026 0x182c314407b85ce 0x1a7c35c86a30aca 0x96412982570312) (w 0xd1422f89990f42 0xb9c247848b05f6 0x212445285c50a6e 0x242c477808311fe))) (q (q (w 0x1c400a82c500f6 0x4009800d0102 0x17c4199836880f7 0x20b42d085fd02ae) (w 0xbec1ff865309ea 0x24cc47d872d02fe 0x1ec45889091112 0x4c293800d0102)) (q (w 0x1c400481750002 0x10c40d68516801b 0x2840db80810cae 0x1c40ba8009001a) (w 0x173a006c0010026 0x170c553401384b6 0xb2453b81a880e3 0x10cc01986ef04ca)))) (q (q (q (w 0x15ac03e82850a8e 0xce000800d00e2 0x10641cc806704cd 0x4bc50f40338066) (w 0x1e4c13c88610bda 0x96c136406789ca 0x22b444f823d00f7 0x1654033407d9072)) (q (w 0x58a041c51d040e 0x1f2a04ec183073e 0x2352051c93908b6 0x95c2e540ad83e6) (w 0x24b430389d30232 0x1bcc2f380ad0146 0x21f439083450e9a 0x17a426e86e10086))) (q (q (w 0x1e4c13c85ed082a 0xb0408840a389ca 0x19ec00f8311057a 0x9e4272879309ba) (w 0x71c07b8a38816b 0x15444d98593081a 0x16b404380890672 0x3cc49c87630636)) (q (w 0x227c11e825b12d6 0x229c45688a51166 0x39c006861d1072 0x17b420a80b4816f) (w 0x2dc13c80a30086 0xad410d859d06fe 0x1c843c98015013a 0x13943a687830dc2))))) (q (q (q (q (w 0x14741a284dd10fa 0xcc01880e70b86 0x12d2018c001001a 0xc2051c9570dde) (w 0x2d6000800d0dc6 0xc405a85910145 0xc60198001001a 0x227c24c8019102d)) (q (w 0x20c45688a51166 0x86c03381450742 0x14742ce809d040e 0xc41cc832f0066) (w 0x9e44b5889e8033 0x1e0c3c985ed00be 0x10242f3834509ca 0x235c4f180090332))) (q (q (w 0x400a80190b42 0x291c01880330a3a 0x66000800d0062 0x2292018c0611215) (w 0x2a449640338552 0x32406188631216 0x3c33d87930532 0xd1426e84e5013e)) (q (w 0x12ec41d400f84f2 0x1e5c4da87d31496 0xb0c07f84070fea 0x228c03b86730246) (w 0xf3c00088ad1166 0x23dc06788fc80bf 0x9e427287930532 0x8c415e854480c3)))) (q (q (q (w 0x218c49680770ce6 0x144033c2790532 0x1394379879300c2 0x187429b8581068a) (w 0xb0404c8036813b 0x11fc01a8485057a 0x130c17d8279029e 0x179c04e805e806b)) (q (w 0x16a01bc00d0002 0xb04175849f0346 0xa6400f8311057a 0x1b8433d87930086) (w 0x9e417384dd09ca 0x160401b813700b7 0x91201bc0010a6e 0x215c1048257057a))) (q (q (w 0x46423580210986 0x18403385f90d96 0x179c0198279015a 0x187400085370b02) (w 0xd143a686f309ba 0x3401b84e50f26 0x2f3c0e385668067 0xd8c0b486bf0eda)) (q (w 0xc6c1c085af090a 0x130c4b5876308b2 0x227c11e811f04b6 0x22b445288b31146) (w 0x24173846100b6 0x1e0c36687930066 0xd1426e84e50e9a 0x14dc2c08015006e))))))) (q (q (q (q (q (q (w 0x64006861d0002 0x2edc27781308067 0xcc3d7801900ba 0x24da02ec001001a) (w 0xb5c200405f8986 0xd2030cbb709de 0x1ff43ff88010fda 0x9e40308031014a)) (q (w 0xf3c3d7805d01ce 0xcc00c85370b02 0xc600a8001001a 0xd6081895708ed) (w 0x203407a82530091 0x10ca024c91510c6 0x12401a80e701d2 0x236c47e84e50f26))) (q (q (w 0x3400088b31216 0xc400a80330032 0x2edc09887f4806b 0xc0c183820d01ba) (w 0x228c44f84c314de 0x2cc41c88a7114a 0x340008031006a 0x6600a80330032)) (q (w 0x16a018c0610fad 0x6401885370b02 0x340008033002a 0x2f3c31e82a68033) (w 0x1b343c986b70aba 0x137427286690f06 0x19cc15e82c1068a 0x22b4459807704b6)))) (q (q (q (w 0x14dc2c08839114e 0xc6006861d0002 0x1bcc3c985f900cd 0x6e41a284e5018e) (w 0x60c28e8031004a 0x160400a80370e62 0x4006861d0a6e 0x3411d8019043e)) (q (w 0x9b2018c0190002 0x229444f823d0336 0x3a019c839115a 0x24b446d83f700f6) (w 0xb74414400f90c6 0x18143b582bb0096 0x3c17d80150bf2 0x14dc30e80330b02))) (q (q (w 0xd6000800d0062 0x23fc48580cf1209 0x83c08982b88093 0x243c3a686e10486) (w 0x1374235811910ae 0x542fc80ad068a 0x124007803501ce 0x14dc2c0803304f2)) (q (w 0xc4000800d0c3a 0x64000800d0476 0x61c52587a4801f 0x6ea018c3cf114a) (w 0xe7c417802517ae 0x68c10b81e88067 0x51c3d686e10cf6 0x137408c80b90e3e))))) (q (q (q (q (w 0xbec01281b9068a 0x9e40c1817f0066 0x400c800f0062 0xaf42d0855c8067) (w 0x20c00f87830b3a 0x2124482825b068a 0x8dc01880150066 0x429b839f050a)) (q (w 0x6f40e0800d0c3a 0xc60078019043e 0x1e403685510ff1 0x96c3e983090636) (w 0x540c382b50282 0x229411e87d70742 0xce0048175115a 0xa6417581a305a5))) (q (q (w 0xaf41608043093e 0x1b8433d87930622 0x5426e84e5003e 0xcc13c82e70b02) (w 0x6410f800d0a6e 0x8ec0188001001e 0xc600c8001001a 0x3400a823b006d)) (q (w 0xce01880190002 0x147409c827b0bd9 0x15441b18c930d2e 0x174c1c083890dce) (w 0x5fc261841108b2 0x227c11e811f04b6 0x22b445288b31146 0x1d0c3c9805b08c2)))) (q (q (q (w 0x21f4272874d0f06 0x14dc2c08015068a 0x2400c81bd0002 0xcc018800f05ce) (w 0x400680190476 0x6602c8672801f 0x3c00a8c7b0079 0x63c07f876a8063)) (q (w 0x1fe45db85170576 0x3c00080310ad6 0x1a240074031801a 0x10a44b1400f8062) (w 0x11fc0fd855c8063 0xc1c16084030f06 0x48c1a2874b0606 0x228c12d867300ee))) (q (q (w 0x14dc41c88ad1166 0xce000800d0c3a 0x8c41df82f500d5 0x24b443f867300ee) (w 0x1e0c3798863122a 0x130c0474035868a 0x17e410b885711ee 0xd143d6803505f6)) (q (w 0xbc07385e70066 0x14dc2c08317002a 0x400685270c3a 0x19c40e54033801e) (w 0x215c1298257057a 0x17e423588c9042e 0x2b401a817105f6 0x1bcc3a687ad00fa)))))) (q (q (q (q (q (w 0xbc07385e7068a 0x14dc2c08033002a 0x4006800f0c3a 0xcd42b885de805f) (w 0x6dc526850b0732 0x34293802f0142 0xcd2017c00f0002 0xc600580310b62)) (q (w 0x10d40e0833300e1 0xc419189110506 0xc629383170a06 0xce1d2814904cd) (w 0x15c430081bd00e1 0xcc36c8399066a 0x1f6a019c527036e 0x10d414183330382))) (q (q (w 0xd629383231222 0xd4003800b01ad 0x2401880330a4e 0x3c000800d005e) (w 0x4006800f0366 0x1e13c82390003 0x73c4c1830f16e5 0x227a005c279022e)) (q (w 0xdfc1eb807f07ce 0x29c45a080eb066e 0x22ac45688b3039e 0x137436688a912e6) (w 0x139c54784e5159e 0x109a006c0150002 0xd14379892104fe 0x3e00680150002)))) (q (q (q (w 0x9e4108800b04d5 0x73c19382e6805f 0x245c007802105f6 0xa640178853124e) (w 0x1e4c00a800d04f2 0x139436686e10cf6 0x76a006c00109ba 0xc1c2ae400f8346)) (q (w 0x198c15e88b30b46 0x22b412d89750ce6 0x3429b88391156 0x541a287830de6) (w 0x96c49440318002 0xd8c02040339242 0x1dcc01ac17301ce 0x1fc0c583bf04c2))) (q (q (w 0x27843688167038a 0x21b44c083c90ce2 0x96c11889750cc6 0xd143c186f30a6e) (w 0x1b34007887d174a 0xbdc17a82f909ba 0x2aca01bc21103ba 0x24ac2df80570096)) (q (w 0x1d1c09780371052 0x14b40ee82f90066 0xa641a286f30a6e 0xce272879304f2) (w 0xa6449080cf124d 0xde272879304f2 0x236c0c587af0069 0x18740b383bf01ea))))) (q (q (q (q (w 0x14dc29685e70066 0x21f45d28783001a 0x1d1c097867b0dba 0x1bcc49682310ce2) (w 0x13943c98299068a 0x3c08b82f705ea 0x46443f898100fe 0xc401b82790422)) (q (w 0x5400084dd0d9a 0x203426f8b088067 0x73418288fd0066 0x8c41c2886d036a) (w 0x46417a82f7125a 0x8443a381170dba 0x9e414c800f006e 0x1b341a286f30062))) (q (q (w 0x13943c984dd0cf6 0x12c2018c001002a 0xbd417b80f7038e 0x45c02784bf10da) (w 0x1411382110e8e 0x13943c982990d9a 0x137437082790086 0xce12d82e70002)) (q (w 0x152425d81830351 0x1f4c04a89b5026e 0x1f5c1d0818709da 0xc4006852d114a) (w 0x168c12d85cf0aa2 0xd143c188ab1166 0x1a244568001002a 0x84432e400d8062)))) (q (q (q (w 0x3c01880050066 0x5400084dd0d9a 0xc2006c00d04f2 0x187a006c00d0d12) (w 0xb043d683d503ce 0x19cc1a2840307fa 0x198c12d85f300ee 0x3445288b30b46)) (q (w 0x445588a71072 0x5400c8015115a 0x2f41474019915a 0x21a418882b70566) (w 0x84c42d87110a0e 0x73c320887318aa 0x5412d88391152 0xd143c18187115a))) (q (q (w 0x22ac45284dd0dc2 0x5ea018c0190002 0xcdc4d5846701da 0x17cc2848b5f136a) (w 0x2e9401888b309da 0xe840c387d310fa 0x445588a50fae 0x5412d801905ce)) (q (w 0x1a2400c4031915a 0xe0c0b040198062 0xc610886a90b1a 0x6044c080f70649) (w 0xc42d285c900de 0x1aec26b855f0892 0x139c54784dd0d9a 0x135c2af82488063))))))))) (q (q (q (q (q (q (q (w 0x1e842438c2901f6 0xb1443e8ba5068a 0x2ac40f838c8067 0x157c1a385a500a6) (w 0x70c177872f0b1e 0x6d43ae870f0f3a 0x1e8401988ff0ce2 0x139c547887d174a)) (q (w 0x7340e3825b1302 0x1374366821110da 0xb141c782f705ea 0x290a019c3450de6) (w 0x1e0c24381150062 0x7e403b4031868a 0x541a286f30ade 0x254448f40358002))) (q (q (w 0x4016865504b6 0x24b410e892a806f 0x40fc8019006e 0x24144a180d8806f) (w 0x141738175006e 0x541a28783006a 0xc401940378002 0xb9c016825b12a2)) (q (w 0x1374366800f03f2 0x5401b853702fe 0x3400c8001000a 0xdac3d3402d806a) (w 0xc7c3278055019a 0x95c150895504ee 0x46461485fb04a6 0x31cc4a882fb01de)))) (q (q (q (w 0xb4487892d1256 0x2e9410882e70012 0x7e433d87a110fa 0xd1401b8537001e) (w 0x1b3400c8035000a 0xb600a800109ba 0x4648280111215 0xd40028015005a)) (q (w 0x115a016c0010032 0xc630984e1084a 0x17e44938983123d 0x742f2403384b6) (w 0xaec13b804f03ae 0x9f408c847507b2 0x313c01c82fb1192 0xcc4878919125a))) (q (q (w 0x1bcc3668acf001e 0x641a284dd09ca 0xce0008015005a 0x13c18287e10a1d) (w 0x70c27f83630b1e 0x1ad40e682ab01ce 0x19c443687af0e06 0x260446d81b50cd2)) (q (w 0xb04493891518aa 0x2a3c05482f505ee 0x1dc2fc83bf0d9a 0x137427381af0ce6) (w 0x187400c800d068a 0xcc29b8001005a 0x107201bc01504b6 0x1ebc00e80e700a2))))) (q (q (q (q (w 0x1a0c38288d50116 0x255443a8325009e 0x9dc15582ad049e 0x1dac5d286cd04e6) (w 0x21f426e81190542 0x96417d890f10ae 0x24b44908c4f12a2 0x640068033006e)) (q (w 0x179c0008015005a 0x9cc001401d802a 0x130c2f983150c1a 0x6bc2d188690a0e) (w 0x1eb417d821702fe 0xe4a001c2e7068a 0x4d403140318062 0x1342bb81e501da))) (q (q (w 0xc447e80931352 0x1fc25d8915079e 0xbd417984d28063 0x169c1d681770622) (w 0xc446d896b010e 0x260c0e381cd123e 0x180c417886d044e 0x84448a892d10fe)) (q (w 0x19ec1a28783000a 0xb9c26e86cd001e 0x3400c802d002a 0xa40bf81870002) (w 0xada007c01d030a 0xeb40768031839a 0xc2438b804d0aee 0x95c01d812f008e)))) (q (q (q (w 0x85c18a8ab304a6 0xbec4a880030542 0x5d40c28029001e 0xd143d680050422) (w 0x5426e867b0dc2 0x3400c802d0c3a 0x54008801d0002 0x64000801d000a)) (q (w 0x201c3f680d48007 0xbec03a8217100a 0x8a007c3450f5a 0x5400180190bf2) (w 0x24b45dd800e8023 0x3430e80190022 0x3600080350006 0xa007c0f90061))) (q (q (w 0x2d7a001c00d0d12 0x185a006c5db004e 0x32008c7d301a2 0xc94527400d812a) (w 0x5cc04a802a8033 0x9dc1558018803b 0x1b3440d811710ea 0x1f4a00cc2bd09ba)) (q (w 0x61c53880650e7a 0x45a011c8a912e6 0x9e00f82790622 0xa6105825312d9) (w 0x26c0eb830f093d 0x86407380f91262 0x2c15c885307b2 0x19ec37086cd039e)))))) (q (q (q (q (q (w 0x1e4c13c829909ba 0x1f4a005c2bb09ca 0x1ce463f81970096 0xbc4588143114a) (w 0xd143798427002a 0x426e86e10d9a 0x1444181877c8057 0x2b3c1a286f30632)) (q (w 0xb042b9402d89ca 0x73c014802d057a 0x22ac4b988a91166 0xc2e28839114e) (w 0x139456784dd0d9a 0x2c010402d8002 0xbc493800b922e 0xac30e8015005a))) (q (q (w 0x426e86cd0dc2 0x229401180148057 0x1394567802b05ce 0xbc00a40238002) (w 0x137436686e10046 0x8e000802b000a 0x1d4c3e9855901fd 0x1bcc011802d0e72)) (q (w 0x109a011c015068a 0x8c01789270016 0x1b8436683450de6 0x2e00a800109ba) (w 0xc4b9829d00c9 0x5400084e5159e 0x75a011c00b05ce 0x73c1ec849f1262)))) (q (q (q (w 0x249c48b802105f6 0xa64021802f10a6 0x2c173802304f2 0x1b8433d8793002a) (w 0x426e84e50d9a 0x1f4c02580fe8017 0x59439c875318fe 0x1f12010c8b31162)) (q (w 0xacc15b830304ae 0xd1437983190a22 0x2dda011c4dd0dc2 0x228a015c5d9012a) (w 0x39c2fe810b09ea 0x227c1d583630c6a 0x94412c87d30056 0x19c43a685291036))) (q (q (w 0x2c41d882bd0582 0x1b3401480230576 0x22a40e788ab09ba 0x2c41c88a71166) (w 0x5445280210006 0xae00083450de6 0xfa419b8c410a71 0x12c073402d87d6)) (q (w 0xeac04283630fa6 0x186403f802d113e 0xec401580ff061e 0xc45280210162) (w 0x2b3c1a2874d0de6 0xb0433882bb09ca 0x22cc0e78023057a 0x54014800b114e))))) (q (q (q (q (w 0x22ac45484dd0d9a 0x1fd45dd88390002 0x73c01480230586 0x22ac45488b3002a) (w 0x1b340058839114e 0x18b2010c00109ba 0x8e2ec85a10daa 0x26840e782c50089)) (q (w 0x42c00a891f1266 0xae00580010a52 0x640c8800d027d 0x258442f880b04a2) (w 0x23a403a846b1192 0x42c01582fb042e 0x1eb400585290006 0x41a286f3084e))) (q (q (w 0x112015c0150042 0x1fa407f804b1342 0x73c16287390ea6 0x2c294891f1266) (w 0x5400083450de6 0x12c04780e6805f 0x217c4e3872d11f6 0x85c47489611212)) (q (w 0x1bcc015802f05f6 0x137433d83450f5a 0xae00a80210002 0xc940bb83d90565) (w 0x24c446d88e50112 0x14a408580e7005a 0x139456786e10016 0x73c48a88630006)))) (q (q (q (w 0x249c4c182570052 0x1fc26e86cd0042 0x462a891f04fa 0x1dec2db402f802a) (w 0x24c435484fb064a 0x12c00680e711b6 0x23f4343882f031a 0x94412c87e9005e)) (q (w 0x260c0e7802904fa 0x249c4318c55123e 0x137437086cd0b8a 0x8400084e7151e) (w 0x8a014c003002a 0x11ac12887ad05f6 0xd1437988c90576 0x84001802b0052))) (q (q (w 0x23f4343882e8047 0x462a802f18f6 0xa601180150042 0x2eec28c81950f91) (w 0x8c01480750bd6 0xd143798021002a 0x5d40e780f08043 0x254016402385ce)) (q (w 0xc00084e5159e 0x14e425c40299152 0xd32015c14116a2 0xf4c086892f017e) (w 0x154401588a30986 0x161c54f80870112 0x5fc3e98029113e 0x22941d081cf030e))))))) (q (q (q (q (q (q (w 0x229c00a88a91166 0x21f43a180031072 0x1417384e5159e 0x3c2014c0210002) (w 0x260c0e78313062a 0xb9c0ba8915123e 0x1e7c64b813a8057 0x70c0bf800d00aa)) (q (w 0x1ad434789010fbe 0x69413b88750046 0xa84128831504b2 0x85c4a8811901de) (w 0x54108802b05f6 0x2c00180050052 0x19ec36683450f5a 0x240ba800109ba))) (q (q (w 0x1a24010400b8042 0x944008400b8016 0x1d4c2df873901fe 0xd1437988b110a2) (w 0x72008c0150006 0x714076804b031a 0x1ce43678b490fd2 0x3fc0978933058a)) (q (w 0x1c3a3827905f6 0x1374370800b0a5a 0x41a286f3084e 0x5ba003c011002a) (w 0x1e7407382ef0c4a 0x95c3f486710096 0x242c17b80ff05ea 0x67c39c8863122a)))) (q (q (q (w 0x171416288e90ea6 0x1bcc00585370006 0x761a287a10e9a 0x70c1f4837f0f3d) (w 0x21d409f86b5012a 0x232407789610032 0x24cc42f82fb08d6 0x844003801d1226)) (q (w 0x19ec00585370022 0xd14379842709ba 0x1d4a003c0150002 0xd1437988b100b2) (w 0x21e407f4011800e 0x440e989330ea6 0x1bcc0058007191e 0x1e0008003068a))) (q (q (w 0x71c35d81eb10e5 0xdac21f4011858e 0x94c4aa864f0e0a 0x765b181788033) (w 0xdbc00e81c71701 0x644cc863f0dee 0x1b8436684a10282 0x30a443e8ba509ba)) (q (w 0xb142fd86090c16 0x79200cc3450f42 0x3dc2c4881f0b26 0x934109851d01f2) (w 0x71c0088c93056e 0x1b244cc801d03be 0x6445182f106de 0x17ec2a8860b0c12))))) (q (q (q (q (w 0x22840c38c290286 0x229c45988a50742 0x2c29b85c51072 0x1b8436683450f42) (w 0x2a3c43e8ba509ba 0x240ba800309ce 0x4002801505ce 0x1e2200cc2c5000e)) (q (w 0x94c36486710656 0x7608b899904e6 0x1e742b2832b0c1d 0xbdc17a86710ede) (w 0x30a42fd8011003a 0x218c48a890b1342 0x84416283450f42 0x15400783ac8023))) (q (q (w 0x19c43ae800f8386 0x95c1508217034a 0xbec08c80ef04a6 0x84400f801112a2) (w 0x14dc2e282c50032 0x1b841a287ad0016 0x2400184dd0cf6 0x4002801505ce)) (q (w 0x1ad40074009800e 0xc5412982570542 0xbec077802710ea 0x24cc42f8b1912a2) (w 0x1400488b11226 0x19ec370800b0a6e 0x1c173800109ba 0x160038689002a)))) (q (q (q (w 0xc000800b042a 0xc00580050366 0x1dc3c181fc8003 0x22442fc834503ba) (w 0x223c07188951132 0x540008883106a 0x158c06940038b02 0x6c4045849100a6)) (q (w 0x1a0c44680c502b2 0x6d45dd89810b4a 0x1e0c36680130ce2 0x72417a82f7077a) (w 0xd1426e855303a2 0x17e412d807710e6 0x2264448889303ba 0x223c071889516fe))) (q (q (w 0xf3c0008883106a 0x1b1a001c003002a 0x6340c587d1077a 0x16000822902e6) (w 0x4cc2c5815305bd 0xbe432587c7098a 0x1bcc43e89970d3a 0x1d2c44d4007868a)) (q (w 0x205400284470013 0x223c41a8883000e 0x43d2888b002a 0x22340e9889a8017) (w 0x1bcc441800b001f 0x1fca005c001068a 0x41c1508961063a 0x220c002881505f2)))))) (q (q (q (q (q (w 0xd1437980011132 0x40c0734005802a 0x202419b87f308ce 0xd1444c844707d6) (w 0x3c076887d174a 0xc0058893000a 0x41a286f31106 0x9341078232800b)) (q (w 0xbd417b80b90496 0x1f444b0883704b2 0x1403f8095012e 0xd1426e86f30d9a) (w 0x4448888f1106 0x9440064005802a 0x2e025818d033e 0x3e3e885eb1135))) (q (q (w 0x140400589dd05a9 0x74c446400b9132 0x3c508889b0016 0x2b72005c3450de6) (w 0x2dfc4498bc31722 0x1454786750016 0x54000888309ce 0xe00080e30006)) (q (w 0x6a002c2fb0d85 0x19cc03b86cd05ea 0x12005c25b09ba 0xe7c21e889b097a) (w 0xc0af8883004a 0x222a002c0011132 0x57c002800f8012 0x1600088990006)))) (q (q (q (w 0x57c0028321001d 0x223400088990006 0x53444d40058002 0x220c29b800b112a) (w 0xc0af888f106a 0x2e00a80011132 0x60c41b843117f1 0x4f425e89b5001e)) (q (w 0x2c000889902be 0x44468b7f0006 0x1daa001c005002a 0x31ec40a82f91976) (w 0x2e0008883000b 0xe00080e30006 0x94429c867d0f81 0x302007c56b168e))) (q (q (w 0x17e444d401185f6 0x540008883112a 0x63416888148027 0x1f442ec800d0b42) (w 0x11ac3d6825104b2 0xa14445400d868a 0x6644d86ff00be 0x1cc400dc0511115)) (q (w 0x444180030a56 0x741d18104803b 0x5444d8019001a 0x6600088830006) (w 0x7644d81830035 0x7441b85970035 0x3200dc89b109a 0x226c17d801b001e))))) (q (q (q (w 0x220c446801916fe 0xc00980150002 0x14640ca87d08007 0x205417c881b04b2) (w 0x31ec00a80011106 0xe00080e30006 0x4a006c00101c5 0x2552007c00101c6)) (q (w 0x204c17d841b04be 0x19c414a401388d6 0x2324129817c8033 0x7b42a0401b88d6) (w 0x760b8824308fe 0x1eb45ba80131135 0x22641a286f30e9a 0x20d4447888d110e))) (w 0x5400180011106 0x4e00080e30016 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,55),(1,207),(2,1117016406605873184),(3,30226724568576032986365981),(4,436899197540024352),(5,16644841504),(6,33),(7,240),(8,309519467896818642466153775136),(9,2031731),(10,46),(11,24846642993039092099235815724867576661325478240270),(12,2028481148842970277566170609762333),(13,3925366737142264389427441299876658459730771993),(14,2194797023610269693407933913362167188723557406057553027104),(37,123159732002961),(40,9187041551993199353888),(52,8117288054694513631372),(64,9150670557278254096498),(87,136905372410025),(101,120410952581174),(113,442401),(114,34230156474941688915078680511498338336),(115,1753174),(142,458806),(276,86322065752118),(277,1540279456911474758),(285,136905372786861),(357,170161290346365122795687037594315446894624),(359,25841274978329),(365,136904768290968),(366,9187307279764779655197),(388,720660613043462279),(402,14351922699557398528015),(418,413),(423,707147614735442062),(476,4464548958985185861649),(496,1504245711217672206),(497,14315123814493904920648),(512,9187564043223227007144),(565,68723436552224),(576,1360130521329647633),(585,1504311682318065678),(597,53332488683552),(622,432),(631,136904701190297),(635,100949106403997718168330257),(638,424),(647,53332220182560),(699,86321730297995),(700,7416298266895443984529),(736,544988887132012576),(805,53330273763357),(812,1441218403963764753),(870,3547439),(895,1121528814138876018),(921,136905574195431),(928,48362825760364177378099336),(935,47455983803686217311174796),(949,4026990624),(977,136905372541043),(1037,4026925088),(1051,80273610948662),(1086,428),(1111,12987052816778924843040),(1165,689133216293068935),(1199,3481959),(1200,11807033179050565034016),(1227,3514721),(1230,3481935),(1249,84122774093878),(1262,1117015867252219958),(1273,1843345),(1466,12987052816778052313120),(1471,128646484713515),(1490,3514711),(1499,136905372786872),(1522,121510733349021),(1597,1843357)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2398169 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x11ec04283f90925 0x39c02581030fa2 0x40018887111a 0x29c5f28068803f) (w 0x37c1a781250af2 0x860c588371386 0x1d3c0ad87a317c9 0x84046857700e6)) (q (w 0x8a40c58013001e 0x14444d40218002 0x1f44010888b0047 0x220c006801f09ee) (w 0x26744488c7b111a 0xc443801309fa 0x226a00fc0150002 0x1fcc167801b8036))) (q (q (w 0xd14379874d003e 0x223c41a8883001a 0xc4438c7b111a 0x100200fc0150002) (w 0x1ccc15184ef0476 0xb6a010c00f176e 0x15ac5db8021015e 0x7e0078013003e)) (q (w 0xfc48d87410611 0x86080818b0122 0x1f4412c846b1135 0x4441800d0042) (w 0x6a00fc01f002a 0xd1416786f30e9a 0x2234443801f0fe6 0x44418835111e)))) (q (q (q (w 0x5463d800d0006 0xaec16e889a801b 0x3440a82f90ed6 0x407180131106) (w 0x4c4f9888c8027 0xbe440d82590fa2 0x444180e3102a 0x1702006c015001a)) (q (w 0xbd412683b9002e 0x96432c83f90902 0x223c3e88961010a 0xd1434286f31132) (w 0xf82009c4dd0d9a 0xf8c20984a3064a 0x277419e88af0456 0x2dd4009804b01ce))) (q (q (w 0x21f43a6899d174a 0x220c445834509fa 0xc443888f106a 0x5e000888d1132) (w 0x277444d833d01c9 0x5c25080cb01ce 0x540018887001a 0x6200bc001111a)) (q (w 0x12ac12b8253059a 0xfcc17c864b0ed6 0x20d406589dd0a1e 0x540018887111e) (w 0x5c40a8899111a 0x6600680011106 0x20d444180071115 0x64003c001111e))))) (q (q (q (w 0x44468017102a 0x44418891000a 0x224c5bf82ca800b 0x223c00780811136) (w 0x128444c8003110e 0x5400080cb01ce 0x44468005001a 0x12c4ee8008800b)) (q (w 0x540038013102a 0x221c44180051116 0x2c000888d0006 0x392002c00101c6) (w 0x444cb895f003a 0x21f427e833d08d6 0x1bfc448889b023a 0x38c44788830b8a))) (q (q (w 0x39c2508003110e 0x1400a80010196 0x226a001c00f001a 0x2dfc071888f0022) (w 0x220c00680150006 0x220a001c001111a 0x1400080e30046 0x444680031116)) (q (w 0x1f4412c881a8007 0xbe407189f3002a 0x220c0018c7b102a 0x2) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h79 h95 h97 h104 h108 h114 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u95 (R u79 Z1595 79) 95) 127)
  have u91 := (R u127 (R u95 (R u79 Z1598 79) 95) 127)
  have u87 := (R u127 (R u95 (R u79 Z1599 79) 95) 127)
  have good : Claims4 f s2398169 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3932,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1010 82),Z2027,Z2968⟩,⟨⟨Z303,(R (R Z4033 u87 87) u126 126),Z303,Z303⟩,Z1271,Z2226,Z3384⟩,⟨⟨(R u79 Z543 79),Z4135,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u32 Z1512 32),Z2435,Z3632⟩,⟨(R u32 Z794 32),Z1854,Z2700,Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3952,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1077 18),Z2093,Z3086⟩,⟨⟨Z377,(R Z4054 u93 93),Z377,Z377⟩,(R u82 Z1328 82),Z2276,Z3488⟩,⟨⟨Z608,Z4158,Z608,Z608⟩,(R u34 (R u1 Z1663 1) 34),Z2511,Z3686⟩,⟨(R u18 (R u1 Z833 1) 18),Z1893,Z2753,Z3858⟩⟩,⟨⟨⟨Z176,Z3995,Z176,Z176⟩,(R u82 Z1121 82),(R u34 Z2125 34),(R Z3198 u61 61)⟩,⟨⟨(R u1 Z423 1),Z4095,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1399 32),Z2331,Z3528⟩,⟨(R u79 Z648 79),Z1765,(R (R Z2619 u55 55) u59 59),Z3738⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R (R Z2804 u114 114) u126 126),Z3883⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4014,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1197 32),Z2179,Z3317⟩,⟨⟨Z488,Z4116,Z488,Z488⟩,(R (R Z1445 u91 91) u96 96),Z2362,Z3579⟩,⟨Z722,(R Z1796 u97 97),Z2665,Z3787⟩,⟨(R u18 Z971 18),(R Z1984 u55 55),Z2921,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3937,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,Z2064,Z2977⟩,⟨⟨Z319,(R Z4039 u91 91),Z319,Z319⟩,(R u18 Z1293 18),Z2230,Z3422⟩,⟨⟨(R u79 Z556 79),Z4139,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u32 Z1516 32),Z2453,Z3639⟩,⟨(R Z799 u15 15),Z1867,(R (R Z2721 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3957,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1088 18),Z2100,(R Z3093 u59 59)⟩,⟨⟨Z382,(R Z4059 u93 93),Z382,Z382⟩,(R u82 Z1334 82),(R Z2297 u61 61),Z3495⟩,⟨⟨(R Z615 u108 108),Z4162,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u34 Z1719 34),(R (R Z2537 u97 97) u114 114),Z3706⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1900 u97 97),Z2761,Z3866⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3999,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2134 34),(R u63 Z3235 63)⟩,⟨⟨(R u65 Z441 65),Z4103,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1404,Z2337,Z3540⟩,⟨(R u79 Z659 79),Z1770,(R (R Z2642 u119 119) u123 123),Z3749⟩,⟨Z924,(R u98 Z1949 98),Z2872,Z3895⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4018 u87 87) u93 93),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1224,(R Z2193 u59 59),Z3323⟩,⟨⟨(R Z509 u66 66),Z4121,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1464,(R Z2376 u126 126),Z3594⟩,⟨(R u95 (R u79 Z756 79) 95),(R u34 Z1801 34),Z2673,Z3794⟩,⟨(R u18 Z981 18),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z2934 u59 59) u61 61),(R Z3917 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3942,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1038,Z2076,Z2991⟩,⟨⟨(R u79 Z331 79),(R Z4044 u91 91),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u18 Z1303 18),Z2235,Z3445⟩,⟨⟨Z580,Z4147,Z580,Z580⟩,(R u32 Z1618 32),Z2460,Z3654⟩,⟨(R u79 Z808 79),Z1877,Z2732,Z3835⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3981 u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1103 82),Z2109,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z400,(R Z4063 u93 93),Z400,Z400⟩,Z1355,Z2307,Z3503⟩,⟨⟨Z625,(R Z4166 u126 126),Z625,Z625⟩,(R u98 Z1736 98),(R u34 (R u18 Z2557 18) 34),Z3719⟩,⟨(R u18 Z891 18),Z1905,Z2769,Z3875⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4006,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1182,(R u98 Z2152 98),(R u63 Z3267 63)⟩,⟨⟨(R u65 Z449 65),Z4108,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1412 32),Z2343,Z3559⟩,⟨Z694,Z1780,Z2647,Z3760⟩,⟨Z936,Z1959,(R Z2883 u55 55),(R Z3901 u91 91)⟩⟩,⟨⟨⟨Z262,(R Z4024 u87 87),Z262,Z262⟩,Z1235,Z2211,Z3328⟩,⟨⟨Z520,Z4125,Z520,Z520⟩,(R (R Z1473 u31 31) u61 61),(R Z2380 u126 126),Z3613⟩,⟨(R u95 (R u79 Z767 79) 95),(R u34 Z1813 34),Z2681,Z3801⟩,⟨Z995,Z2014,Z2947,(R Z3922 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3947,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1048,Z2086,(R (R Z3016 u114 114) u126 126)⟩,⟨⟨(R u79 Z344 79),(R Z4048 u91 91),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u82 Z1319 82),Z2241,Z3451⟩,⟨⟨Z591,Z4154,Z591,Z591⟩,(R u32 (R Z1629 u31 31) 32),(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),Z3668⟩,⟨Z816,Z1886,(R (R Z2748 u119 119) u125 125),Z3847⟩⟩,⟨⟨⟨Z158,(R Z3985 u93 93),Z158,Z158⟩,(R u82 Z1113 82),(R Z2115 u97 97),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z406,Z4083,Z406,Z406⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3517⟩,⟨(R Z639 u15 15),Z1751,Z2597,Z3726⟩,⟨(R u82 Z902 82),(R u34 Z1916 34),Z2782,Z3879⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4010,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1190 32),Z2170,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z460,Z4112,Z460,Z460⟩,Z1440,Z2354,Z3574⟩,⟨Z718,Z1791,Z2655,Z3765⟩,⟨Z941,Z1976,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3907⟩⟩,⟨⟨⟨Z287,(R Z4029 u87 87),Z287,Z287⟩,Z1248,(R (R Z2220 u108 108) u123 123),Z3337⟩,⟨⟨Z532,Z4130,Z532,Z532⟩,(R u32 Z1503 32),(R u63 Z2390 63),Z3617⟩,⟨(R u32 Z789 32),(R u98 Z1829 98),Z2692,Z3809⟩,⟨(R u82 Z1000 82),Z2020,(R Z2962 u123 123),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3934,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1011 82),Z2028,Z2969⟩,⟨⟨Z306,(R (R Z4034 u91 91) u93 93),Z306,Z306⟩,(R (R Z1282 u91 91) u93 93),Z2227,Z3388⟩,⟨⟨(R u79 Z545 79),Z4136,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u32 Z1513 32),Z2446,Z3633⟩,⟨Z795,Z1855,Z2706,Z3826⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3953,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1081 18),Z2094,Z3087⟩,⟨⟨Z378,(R Z4055 u93 93),Z378,Z378⟩,(R u82 Z1329 82),Z2281,Z3489⟩,⟨⟨Z612,Z4159,Z612,Z612⟩,(R u34 (R u1 Z1666 1) 34),Z2512,Z3697⟩,⟨(R u18 (R u1 Z836 1) 18),Z1894,Z2755,Z3859⟩⟩,⟨⟨⟨Z184,Z3996,Z184,Z184⟩,Z1130,(R u34 Z2128 34),(R Z3199 u61 61)⟩,⟨⟨(R u1 Z424 1),Z4097,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1400 32),Z2332,Z3536⟩,⟨Z651,Z1766,(R (R Z2620 u55 55) u59 59),Z3739⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1937 98),(R (R Z2805 u114 114) u126 126),Z3884⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4015 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1199 32),Z2183,Z3318⟩,⟨⟨Z497,Z4118,Z497,Z497⟩,Z1452,Z2364,Z3589⟩,⟨(R u79 Z752 79),(R Z1798 u97 97),Z2666,Z3789⟩,⟨(R u18 Z972 18),Z1997,Z2922,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3938,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1027,Z2065,Z2978⟩,⟨⟨(R Z322 u15 15),(R Z4040 u91 91),(R Z322 u15 15),(R Z322 u15 15)⟩,(R u18 Z1297 18),Z2231,Z3424⟩,⟨⟨(R Z562 u91 91),(R Z4140 u126 126),(R Z562 u91 91),(R Z562 u91 91)⟩,Z1525,Z2456,Z3641⟩,⟨(R u79 Z804 79),Z1868,(R (R Z2722 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3958,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1089 18),Z2102,(R Z3094 u59 59)⟩,⟨⟨Z384,(R Z4060 u93 93),Z384,Z384⟩,Z1343,(R Z2299 u61 61),Z3496⟩,⟨⟨(R Z616 u108 108),Z4163,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u34 Z1720 34),(R (R Z2538 u97 97) u114 114),Z3708⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1901 u97 97),Z2762,Z3868⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4000,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1153 u31 31) u55 55),Z2140,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z443 65),Z4104,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1406 32),Z2339,Z3542⟩,⟨(R Z669 u93 93),Z1777,(R Z2644 u123 123),Z3756⟩,⟨Z926,(R u98 Z1950 98),Z2875,Z3896⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4020 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1227,(R Z2194 u59 59),Z3324⟩,⟨⟨(R Z510 u66 66),Z4122,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1469 u31 31) u61 61),Z2377,Z3595⟩,⟨(R u95 (R u79 Z758 79) 95),(R u34 Z1802 34),Z2678,Z3795⟩,⟨(R u18 Z983 18),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z3918⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3943 u87 87),Z88,Z88⟩,Z1039,Z2077,Z2994⟩,⟨⟨Z333,(R Z4045 u91 91),Z333,Z333⟩,(R u18 Z1306 18),Z2236,Z3446⟩,⟨⟨Z586,Z4149,Z586,Z586⟩,(R u32 Z1620 32),(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3661⟩,⟨(R u79 Z810 79),Z1880,Z2736,Z3837⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3982 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1107 82),(R Z2111 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z401 u104 104),(R (R Z4064 u93 93) u126 126),(R Z401 u104 104),(R Z401 u104 104)⟩,(R (R Z1363 u31 31) u59 59),Z2320,Z3505⟩,⟨⟨Z628,(R Z4167 u126 126),Z628,Z628⟩,(R u98 Z1739 98),(R u34 (R u18 Z2560 18) 34),Z3721⟩,⟨(R u18 Z894 18),(R u34 Z1906 34),Z2776,Z3876⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4007,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1184 32),(R u98 Z2160 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u65 Z450 65),Z4109,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1413 32),Z2344,Z3561⟩,⟨Z695,Z1781,Z2652,Z3762⟩,⟨Z937,Z1962,(R Z2884 u55 55),(R Z3902 u93 93)⟩⟩,⟨⟨⟨Z275,(R Z4025 u87 87),Z275,Z275⟩,Z1236,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3331⟩,⟨⟨Z521,Z4127,Z521,Z521⟩,Z1500,(R Z2381 u126 126),Z3614⟩,⟨(R (R u79 Z772 79) u111 111),(R u34 Z1814 34),Z2682,Z3803⟩,⟨(R u82 Z997 82),Z2016,(R (R Z2959 u123 123) u125 125),(R Z3923 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3949,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1070 u87 87) u93 93),Z2088,(R (R Z3017 u114 114) u126 126)⟩,⟨⟨(R Z349 u87 87),(R (R Z4049 u91 91) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,(R u82 Z1322 82),Z2242,Z3452⟩,⟨⟨Z593,Z4155,Z593,Z593⟩,(R u32 (R Z1630 u31 31) 32),(R (R (R Z2487 u104 104) u108 108) u128 128),Z3670⟩,⟨Z818,Z1887,(R Z2749 u119 119),Z3848⟩⟩,⟨⟨⟨Z159,(R Z3986 u93 93),Z159,Z159⟩,(R u82 Z1115 82),Z2117,Z3194⟩,⟨⟨(R u1 Z417 1),Z4085,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1394,(R (R Z2328 u111 111) u125 125),Z3521⟩,⟨(R Z640 u15 15),Z1752,Z2604,Z3733⟩,⟨(R u82 Z903 82),(R u34 Z1917 34),Z2783,Z3880⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4011,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1191 32),Z2172,(R u63 Z3272 63)⟩,⟨⟨Z471,(R Z4113 u126 126),Z471,Z471⟩,(R (R Z1441 u91 91) u96 96),Z2356,Z3575⟩,⟨Z719,Z1792,Z2656,Z3773⟩,⟨Z953,(R Z1979 u55 55),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3908⟩⟩,⟨⟨⟨Z288,(R Z4030 u87 87),Z288,Z288⟩,Z1251,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3339⟩,⟨⟨(R Z534 u15 15),Z4131,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u32 Z1504 32),(R u63 Z2394 63),Z3618⟩,⟨(R u32 Z791 32),(R u98 Z1841 98),(R Z2696 u114 114),Z3810⟩,⟨(R u82 Z1007 82),Z2021,(R (R Z2964 u123 123) u125 125),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3935,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),Z2030,Z2971⟩,⟨⟨Z310,(R Z4036 u91 91),Z310,Z310⟩,(R (R Z1283 u91 91) u93 93),Z2228,Z3392⟩,⟨⟨Z547,Z4137,Z547,Z547⟩,(R u32 Z1514 32),Z2448,Z3635⟩,⟨(R u32 Z796 32),Z1860,Z2710,Z3827⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3955,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1082 18),Z2096,Z3091⟩,⟨⟨Z379,(R Z4056 u93 93),Z379,Z379⟩,(R u82 Z1331 82),Z2283,Z3491⟩,⟨⟨(R Z613 u108 108),Z4160,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u34 (R u1 Z1668 1) 34),Z2513,Z3703⟩,⟨(R u18 (R u1 Z838 1) 18),Z1898,Z2756,Z3860⟩⟩,⟨⟨⟨Z185,Z3997,Z185,Z185⟩,Z1132,(R u34 Z2131 34),(R Z3200 u61 61)⟩,⟨⟨(R u1 Z426 1),Z4099,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1401 32),Z2333,Z3538⟩,⟨Z653,Z1768,Z2623,Z3741⟩,⟨Z917,(R u98 Z1938 98),Z2859,Z3885⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4016 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1200 32),Z2185,Z3319⟩,⟨⟨Z498,Z4119,Z498,Z498⟩,Z1453,Z2368,Z3591⟩,⟨(R u95 (R u79 Z753 79) 95),Z1799,Z2670,Z3791⟩,⟨(R u18 Z973 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2932,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3939 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1032,Z2067,Z2989⟩,⟨⟨(R u79 Z328 79),(R Z4041 u91 91),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u18 Z1299 18),Z2232,Z3434⟩,⟨⟨Z565,Z4143,Z565,Z565⟩,(R (R (R Z1548 u93 93) u96 96) u126 126),Z2458,Z3644⟩,⟨(R u79 Z805 79),Z1874,(R (R Z2724 u55 55) u61 61),Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3959,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1094 18),Z2103,(R Z3096 u59 59)⟩,⟨⟨Z385,(R Z4061 u93 93),Z385,Z385⟩,Z1344,(R Z2300 u61 61),Z3498⟩,⟨⟨(R Z617 u108 108),(R Z4164 u126 126),(R Z617 u108 108),(R Z617 u108 108)⟩,(R u34 (R Z1729 u2 2) 34),(R (R Z2539 u97 97) u114 114),Z3716⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1903 u97 97),Z2767,Z3873⟩⟩,⟨⟨⟨Z194,Z4003,Z194,Z194⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2148 98),(R u63 Z3265 63)⟩,⟨⟨(R u65 Z446 65),Z4105,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1407 32),Z2341,Z3543⟩,⟨Z671,Z1778,(R (R Z2645 u119 119) u123 123),Z3758⟩,⟨Z934,(R Z1955 u104 104),(R Z2880 u55 55),Z3899⟩⟩,⟨⟨⟨Z244,(R Z4022 u87 87),Z244,Z244⟩,(R (R Z1229 u87 87) u96 96),(R Z2195 u59 59),Z3325⟩,⟨⟨Z512,(R Z4123 u126 126),Z512,Z512⟩,(R (R Z1470 u31 31) u61 61),(R Z2378 u126 126),Z3596⟩,⟨(R u95 (R u79 Z762 79) 95),(R u34 Z1810 34),Z2679,Z3799⟩,⟨(R u18 Z985 18),(R (R Z2010 u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3944 u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1044,Z2080,Z2995⟩,⟨⟨(R u79 Z335 79),(R Z4046 u91 91),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1311,Z2239,Z3447⟩,⟨⟨Z588,(R Z4151 u126 126),Z588,Z588⟩,(R u32 Z1623 32),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3665⟩,⟨(R u79 Z812 79),Z1881,Z2745,Z3841⟩⟩,⟨⟨⟨Z141,(R Z3983 u91 91),Z141,Z141⟩,(R u82 Z1108 82),(R Z2112 u97 97),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z403 u104 104),Z4079,(R Z403 u104 104),(R Z403 u104 104)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3510⟩,⟨Z637,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u34 (R u18 Z2561 18) 34),Z3722⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),Z2778,Z3877⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4008,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1186,(R u98 Z2163 98),(R u63 Z3269 63)⟩,⟨⟨(R u65 Z452 65),Z4110,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1414,Z2345,Z3564⟩,⟨Z697,Z1789,Z2653,Z3763⟩,⟨Z938,Z1967,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3904⟩⟩,⟨⟨⟨Z276,(R Z4026 u87 87),Z276,Z276⟩,Z1242,(R (R Z2218 u108 108) u111 111),Z3333⟩,⟨⟨Z522,Z4128,Z522,Z522⟩,(R u32 Z1501 32),(R u63 Z2385 63),Z3615⟩,⟨Z777,Z1824,Z2690,Z3806⟩,⟨(R u82 Z998 82),Z2017,(R (R Z2960 u123 123) u125 125),(R Z3924 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3950,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1071 u87 87) u93 93),Z2089,Z3071⟩,⟨⟨Z357,(R Z4051 u93 93),Z357,Z357⟩,(R u82 Z1323 82),Z2243,Z3456⟩,⟨⟨Z594,Z4156,Z594,Z594⟩,(R u32 (R Z1631 u31 31) 32),Z2488,Z3680⟩,⟨Z821,Z1888,(R (R Z2750 u119 119) u125 125),Z3849⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3993,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1119 82),(R u34 Z2119 34),Z3195⟩,⟨⟨(R u1 Z420 1),Z4091,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1395 32),Z2329,Z3524⟩,⟨(R u79 Z645 79),Z1763,(R (R Z2615 u55 55) u59 59),Z3735⟩,⟨(R u82 Z906 82),(R u34 Z1918 34),Z2789,Z3881⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4012,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1192,Z2174,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z472,Z4114,Z472,Z472⟩,(R (R Z1442 u91 91) u96 96),Z2357,Z3577⟩,⟨Z720,(R Z1794 u97 97),Z2657,Z3774⟩,⟨(R (R Z964 u87 87) u91 91),(R Z1982 u55 55),Z2912,Z3909⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4031 u87 87),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1259,(R (R Z2222 u111 111) u123 123),Z3341⟩,⟨⟨(R u79 Z539 79),(R Z4132 u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1507,(R u63 Z2396 63),Z3619⟩,⟨Z792,(R (R Z1850 u104 104) u108 108),(R Z2697 u114 114),Z3813⟩,⟨(R u82 Z1008 82),Z2025,Z2965,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z2031,Z2972⟩,⟨⟨Z316,(R Z4038 u91 91),Z316,Z316⟩,(R u18 Z1290 18),Z2229,Z3395⟩,⟨⟨(R u79 Z551 79),Z4138,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u32 Z1515 32),Z2450,Z3637⟩,⟨(R u32 Z797 32),Z1866,Z2719,Z3828⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3956,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1087 18),Z2097,(R Z3092 u59 59)⟩,⟨⟨Z380,(R Z4057 u93 93),Z380,Z380⟩,(R u82 Z1332 82),Z2294,Z3493⟩,⟨⟨(R Z614 u108 108),(R Z4161 u126 126),(R Z614 u108 108),(R Z614 u108 108)⟩,(R u34 (R u1 Z1669 1) 34),Z2525,Z3704⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1899 u97 97),Z2757,Z3861⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3998,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1141,(R u34 Z2132 34),(R Z3201 u61 61)⟩,⟨⟨(R u65 Z440 65),(R Z4101 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1403,Z2335,Z3539⟩,⟨(R u79 Z657 79),Z1769,(R (R Z2641 u119 119) u123 123),Z3745⟩,⟨Z922,(R u98 Z1948 98),Z2871,Z3886⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4017 u87 87) u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1202 32),(R Z2191 u59 59),Z3321⟩,⟨⟨Z501,Z4120,Z501,Z501⟩,Z1455,Z2370,Z3593⟩,⟨(R u79 Z755 79),(R u34 Z1800 34),Z2671,Z3792⟩,⟨(R u18 Z974 18),(R (R Z2006 u104 104) u111 111),(R (R Z2933 u59 59) u61 61),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,Z2070,Z2990⟩,⟨⟨Z330,(R Z4042 u91 91),Z330,Z330⟩,(R u18 Z1302 18),Z2233,Z3441⟩,⟨⟨Z571,Z4145,Z571,Z571⟩,(R u32 Z1617 32),Z2459,Z3651⟩,⟨(R u79 Z807 79),Z1875,(R (R Z2726 u55 55) u61 61),Z3833⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3960 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1100,Z2106,Z3112⟩,⟨⟨Z387,(R Z4062 u93 93),Z387,Z387⟩,Z1349,(R Z2301 u61 61),Z3500⟩,⟨⟨Z618,Z4165,Z618,Z618⟩,(R u98 Z1735 98),(R u34 (R u18 Z2551 18) 34),Z3718⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1904 u97 97),Z2768,Z3874⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4005,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2151 98),(R u63 Z3266 63)⟩,⟨⟨(R u65 Z447 65),Z4106,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1411 32),Z2342,Z3553⟩,⟨Z674,Z1779,(R (R Z2646 u119 119) u123 123),Z3759⟩,⟨Z935,Z1958,(R Z2881 u55 55),(R Z3900 u87 87)⟩⟩,⟨⟨⟨Z261,(R Z4023 u87 87),Z261,Z261⟩,(R (R Z1230 u87 87) u96 96),(R Z2196 u59 59),Z3327⟩,⟨⟨Z515,Z4124,Z515,Z515⟩,(R (R Z1471 u31 31) u61 61),(R Z2379 u126 126),Z3602⟩,⟨(R u95 (R u79 Z764 79) 95),(R u34 Z1811 34),Z2680,Z3800⟩,⟨(R u18 Z986 18),Z2013,Z2946,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3945 u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1046,Z2083,Z3001⟩,⟨⟨(R u79 Z341 79),(R Z4047 u91 91),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u82 Z1316 82),Z2240,Z3449⟩,⟨⟨Z590,Z4153,Z590,Z590⟩,(R u32 (R Z1628 u31 31) 32),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3666⟩,⟨Z814,Z1882,(R (R Z2747 u119 119) u125 125),Z3842⟩⟩,⟨⟨⟨Z146,(R Z3984 u91 91),Z146,Z146⟩,(R u82 Z1109 82),(R Z2114 u97 97),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R Z404 u104 104),Z4081,(R Z404 u104 104),(R Z404 u104 104)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3512⟩,⟨Z638,Z1746,Z2594,Z3724⟩,⟨(R u82 Z901 82),(R u34 Z1911 34),Z2779,Z3878⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4009,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1187 32),(R Z2166 u108 108),(R u63 Z3270 63)⟩,⟨⟨Z455,Z4111,Z455,Z455⟩,Z1436,Z2349,Z3572⟩,⟨Z702,Z1790,Z2654,Z3764⟩,⟨Z940,Z1971,(R (R Z2907 u119 119) u128 128),Z3906⟩⟩,⟨⟨⟨Z277,(R Z4028 u87 87),Z277,Z277⟩,Z1247,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3335⟩,⟨⟨Z528,Z4129,Z528,Z528⟩,(R u32 Z1502 32),(R u63 Z2388 63),Z3616⟩,⟨Z788,(R u98 Z1828 98),Z2691,Z3808⟩,⟨(R u82 Z999 82),Z2019,(R (R Z2961 u123 123) u125 125),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3951,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,Z2091,Z3085⟩,⟨⟨Z366,(R Z4053 u93 93),Z366,Z366⟩,(R u82 Z1325 82),Z2247,Z3471⟩,⟨⟨Z599,(R Z4157 u126 126),Z599,Z599⟩,(R u32 Z1632 32),Z2499,Z3684⟩,⟨Z830,Z1892,(R (R Z2752 u119 119) u125 125),Z3854⟩⟩,⟨⟨⟨Z172,Z3994,Z172,Z172⟩,(R u82 Z1120 82),(R u34 Z2122 34),Z3196⟩,⟨⟨(R u1 Z421 1),Z4093,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1398,Z2330,Z3525⟩,⟨(R u79 Z646 79),Z1764,(R (R Z2616 u55 55) u59 59),Z3737⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),Z2795,Z3882⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4013,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1196 32),Z2177,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z486,Z4115,Z486,Z486⟩,(R (R Z1443 u91 91) u96 96),Z2359,Z3578⟩,⟨Z721,(R Z1795 u97 97),Z2664,Z3784⟩,⟨Z970,(R Z1983 u55 55),Z2920,Z3912⟩⟩,⟨⟨⟨Z300,(R Z4032 u87 87),Z300,Z300⟩,Z1260,Z2224,Z3357⟩,⟨⟨Z542,Z4133,Z542,Z542⟩,Z1510,(R u63 Z2399 63),Z3620⟩,⟨(R u32 Z793 32),Z1852,(R Z2699 u114 114),Z3816⟩,⟨(R u82 Z1009 82),Z2026,Z2966,Z3931⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
