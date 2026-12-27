import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2208169 : Store4 := (node (node (node (node (node (lf 155655) (lf 127008023044231) (lf 2039929) (lf 155655)) (node (lf 5570224147) (lf 50033618231379) (lf 3522875) (lf 5570224147)) (node (lf 88521223381137) (lf 68725718605901) (lf 119856431841296) (lf 88521223381137)) (node (lf 16241819827) (lf 136905372803273) (lf 16241819827) (lf 16241819827))) (node (node (lf 92919001391241) (lf 50033081294923) (lf 139104664395965) (lf 92919001391241)) (node (lf 1677910035) (lf 6241820755) (lf 3162451) (lf 1677910035)) (node (lf 6912532487) (lf 139103053717661) (lf 128653330300956) (lf 6912532487)) (node (lf 66524279119897) (lf 1941613) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 1155085) (lf 44535523106831) (lf 3326211) (lf 1155085)) (node (lf 6107127819) (lf 16711868629) (lf 3424615) (lf 6107127819)) (node (lf 876587) (lf 123709890896033) (lf 136353267253326) (lf 876587)) (node (lf 8389107741) (lf 132507057856689) (lf 8389107741) (lf 8389107741))) (node (node (lf 113259362508934) (lf 53331750395921) (lf 3309861) (lf 113259362508934)) (node (lf 8117414157133615890572) (lf 1117015867118911640) (lf 3187075) (lf 8117414157133615890572)) (node (lf 166029074677774) (lf 127558852821190) (lf 166029074677774) (lf 166029074677774)) (node (lf 1745097) (lf 134156727763122) (lf 1745097) (lf 1745097)))) (node (node (node (lf 1204363) (lf 1646665) (lf 16712114409) (lf 1204363)) (node (lf 12013723795) (lf 63227757748243) (lf 3227973) (lf 12013723795)) (node (lf 10805780625) (lf 53332555702301) (lf 136349106503696) (lf 10805780625)) (node (lf 4094074931) (lf 1117020816129196200) (lf 4094074931) (lf 4094074931))) (node (node (lf 1138699) (lf 12175328519691929477130) (lf 139104597278908) (lf 1138699)) (node (lf 5838659591) (lf 16443416787) (lf 3391835) (lf 5838659591)) (node (lf 3288670247) (lf 6510338127) (lf 1753174) (lf 3288670247)) (node (lf 12416524441) (lf 68727060930637) (lf 12416524441) (lf 12416524441))) (node (node (lf 94568470126730) (lf 12322848423038629232654) (lf 3547567) (lf 94568470126730)) (node (lf 85772310036618) (lf 16711868617) (lf 3457387) (lf 85772310036618)) (node (lf 4094042157) (lf 194620672491619) (lf 136354072559706) (lf 4094042157)) (node (lf 12684992669) (lf 132506990739632) (lf 12684992669) (lf 12684992669))) (node (node (lf 114910844559503) (lf 123709085573321) (lf 3457327) (lf 114910844559503)) (node (lf 1288081172622163990) (lf 12765570287955624935450) (lf 3416479) (lf 1288081172622163990)) (node (lf 11216124826914660876304) (lf 1908841) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 56630687899719) (lf 66528306159669) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 13355786375) (lf 1646791) (lf 136905574121656) (lf 13355786375)) (node (lf 14161436819) (lf 133605361361107) (lf 3162439) (lf 14161436819)) (node (lf 434221) (lf 139103322218715) (lf 113259898847256) (lf 434221)) (node (lf 12416622771) (lf 1630362445917470762) (lf 12416622771) (lf 12416622771))) (node (node (lf 10403029131) (lf 128656686538890) (lf 8658067569) (lf 10403029131)) (node (lf 101715094446217) (lf 16443482325) (lf 3244381) (lf 101715094446217)) (node (lf 15637749927) (lf 778331) (lf 1917034) (lf 15637749927)) (node (lf 4094058523) (lf 139104396091565) (lf 4094058523) (lf 4094058523))) (node (node (lf 122891) (lf 114363102445710) (lf 3359007) (lf 122891)) (node (lf 103914386186381) (lf 16711852185) (lf 3457393) (lf 103914386186381)) (node (lf 12685025453) (lf 16242229475) (lf 136354475212896) (lf 12685025453)) (node (lf 139100905906333) (lf 1990771) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 6493974569610265067656) (lf 123709085573265) (lf 3162419) (lf 6493974569610265067656)) (node (lf 1318945) (lf 120960977617050) (lf 3441023) (lf 1318945)) (node (lf 16174686377) (lf 66528037642313) (lf 16174686377) (lf 16174686377)) (node (lf 118211393167559) (lf 139104664576213) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 11208417415) (lf 15638077641) (lf 14020102025498824769596) (lf 11208417415)) (node (lf 99516339658901) (lf 981902380739747986) (lf 3359055) (lf 99516339658901)) (node (lf 1482925) (lf 139103053766813) (lf 113260167282716) (lf 1482925)) (node (lf 16443220149) (lf 129758144512202) (lf 16443220149) (lf 16443220149))) (node (node (lf 13624270987) (lf 7315497035) (lf 8657969249) (lf 13624270987)) (node (lf 237595) (lf 1540282755446358038) (lf 3490145) (lf 237595)) (node (lf 8560118009301034123400) (lf 12987084341976450695248) (lf 2064508) (lf 8560118009301034123400)) (node (lf 172626681348122) (lf 1974385) (lf 172626681348122) (lf 172626681348122))) (node (node (lf 113809185431691) (lf 53331750412361) (lf 3490079) (lf 113809185431691)) (node (lf 6936696433977169445004) (lf 1117015867253227720) (lf 3252619) (lf 6936696433977169445004)) (node (lf 15906349229) (lf 1612345848116297798) (lf 138554169589866) (lf 15906349229)) (node (lf 1450145) (lf 1666395090623021106) (lf 1450145) (lf 1450145))) (node (node (lf 7674638256168252850312) (lf 132505178546321) (lf 3359035) (lf 7674638256168252850312)) (node (lf 2214797329) (lf 53332555817045) (lf 83572547584016) (lf 2214797329)) (node (lf 1466419) (lf 132506789404873) (lf 1466419) (lf 1466419)) (node (lf 118210990497927) (lf 139104664330421) (lf 118210990497927) (lf 118210990497927))))) (node (node (node (node (lf 141838208024582) (lf 963883583378350214) (lf 1693423836756607080) (lf 141838208024582)) (node (lf 5570453523) (lf 63227757764691) (lf 3309885) (lf 5570453523)) (node (lf 10805813401) (lf 68725987057749) (lf 123154966773776) (lf 10805813401)) (node (lf 16241811602) (lf 136905372803241) (lf 16241811602) (lf 16241811602))) (node (node (lf 110511187435657) (lf 58829979639883) (lf 139104127525053) (lf 110511187435657)) (node (lf 1677910023) (lf 7852499029) (lf 3277139) (lf 1677910023)) (node (lf 1324114368224616454) (lf 1135030266232520916) (lf 131951865233436) (lf 1324114368224616454)) (node (lf 1405154423310975000) (lf 68727060930667) (lf 1405154423310975000) (lf 1405154423310975000))) (node (node (lf 86321394720907) (lf 12322848423588720623686) (lf 3350935) (lf 86321394720907)) (node (lf 745499) (lf 14430150809) (lf 3178857) (lf 745499)) (node (lf 7181000715) (lf 123709823778976) (lf 138552290541646) (lf 7181000715)) (node (lf 11658900734476825231388) (lf 132507057660081) (lf 11658900734476825231388) (lf 11658900734476825231388))) (node (node (lf 1187857) (lf 62128917192777) (lf 3326245) (lf 1187857)) (node (lf 2214813719) (lf 1794139) (lf 3219847) (lf 2214813719)) (node (lf 1450033) (lf 127558852821158) (lf 1450033) (lf 1450033)) (node (lf 1736904) (lf 133605831098546) (lf 1736904) (lf 1736904)))) (node (node (node (lf 9799024774) (lf 5436416071) (lf 136905641238713) (lf 9799024774)) (node (lf 14161207443) (lf 12470404365078758055954) (lf 3260741) (lf 14161207443)) (node (lf 123705863905425) (lf 68725987057693) (lf 138548129792016) (lf 123705863905425)) (node (lf 7852171315) (lf 1117024664621220008) (lf 7852171315) (lf 7852171315))) (node (node (lf 5033385995) (lf 129207314800843) (lf 139104060407996) (lf 5033385995)) (node (lf 117657878806662) (lf 1810645) (lf 3473755) (lf 117657878806662)) (node (lf 7046897705) (lf 794719) (lf 1785946) (lf 7046897705)) (node (lf 16711622825) (lf 68727060930605) (lf 16711622825) (lf 16711622825))) (node (node (lf 1171471) (lf 114363102478534) (lf 3383707) (lf 1171471)) (node (lf 1286173) (lf 14430052505) (lf 3506539) (lf 1286173)) (node (lf 7315365933) (lf 194621209362531) (lf 138553095848026) (lf 7315365933)) (node (lf 16980091053) (lf 132506990543024) (lf 16980091053) (lf 16980091053))) (node (node (lf 97316510998665) (lf 132505178595529) (lf 3506479) (lf 97316510998665)) (node (lf 1288081172622163982) (lf 121510733439131) (lf 3359103) (lf 1288081172622163982)) (node (lf 11879686289) (lf 66528037642343) (lf 11879686289) (lf 11879686289)) (node (lf 56630687948871) (lf 13724936101522781667380) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 10134610055) (lf 15638012103) (lf 2072701) (lf 10134610055)) (node (lf 1220629) (lf 133605361377491) (lf 3342663) (lf 1220629)) (node (lf 160532187676712) (lf 123709890977949) (lf 123155503644696) (lf 160532187676712)) (node (lf 12685058227) (lf 1630362445917274154) (lf 12685058227) (lf 12685058227))) (node (node (lf 13624254603) (lf 128657491845258) (lf 8658067553) (lf 13624254603)) (node (lf 12416393365) (lf 14832803989) (lf 3318163) (lf 12416393365)) (node (lf 11879653513) (lf 778327) (lf 1966192) (lf 11879653513)) (node (lf 172627352502314) (lf 131957302050988) (lf 172627352502314) (lf 172627352502314))) (node (node (lf 5301723147) (lf 113813011087502) (lf 3408159) (lf 5301723147)) (node (lf 103914386137229) (lf 16711950537) (lf 3482023) (lf 103914386137229)) (node (lf 11879686285) (lf 16242262243) (lf 138553498501216) (lf 11879686285)) (node (lf 1548465) (lf 1666395641519816786) (lf 1548465) (lf 1548465))) (node (node (lf 7674566190327676371080) (lf 132505178595473) (lf 3309875) (lf 7674566190327676371080)) (node (lf 2214830105) (lf 120960977551514) (lf 3473791) (lf 2214830105)) (node (lf 132503030800529) (lf 66528037642281) (lf 132503030800529) (lf 132503030800529)) (node (lf 127007486189767) (lf 139104664576181) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 13355901063) (lf 1908937) (lf 14020102025498287898684) (lf 13355901063)) (node (lf 117108525703317) (lf 1089988771796639890) (lf 3408207) (lf 117108525703317)) (node (lf 12081004712) (lf 139103322218709) (lf 117658213859356) (lf 12081004712)) (node (lf 16443154581) (lf 129758144512170) (lf 16443154581) (lf 16443154581))) (node (node (lf 11476885643) (lf 6241787981) (lf 3162371) (lf 11476885643)) (node (lf 6107144219) (lf 1540282755446259734) (lf 3514795) (lf 6107144219)) (node (lf 1400875) (lf 12987084341976450695200) (lf 119860592590926) (lf 1400875)) (node (lf 1548349) (lf 13577380161132188991536) (lf 1548349) (lf 1548349))) (node (node (lf 113809185431687) (lf 62128917192783) (lf 3522847) (lf 113809185431687)) (node (lf 8117288054694580748428) (lf 1117015867253227672) (lf 3375481) (lf 8117288054694580748428)) (node (lf 166029477363750) (lf 1612345848116297766) (lf 136355548954736) (lf 166029477363750)) (node (lf 12685090993) (lf 134706483716275) (lf 12685090993) (lf 12685090993))) (node (node (lf 7674638256168252833928) (lf 132506252353681) (lf 3391803) (lf 7674638256168252833928)) (node (lf 6509830169) (lf 53332555817037) (lf 85771570872336) (lf 6509830169)) (node (lf 7717953587) (lf 132506789404841) (lf 7717953587) (lf 7717953587)) (node (lf 127008023109831) (lf 1135043461982863540) (lf 127008023109831) (lf 127008023109831))))) (node (node (node (node (lf 1138823) (lf 1035941177416278150) (lf 1693423836756607032) (lf 1138823)) (node (lf 14161191059) (lf 63228026216531) (lf 3350935) (lf 14161191059)) (node (lf 10805813393) (lf 53332555767837) (lf 128652524994576) (lf 10805813393)) (node (lf 1482805) (lf 132506789159081) (lf 1482805) (lf 1482805))) (node (node (lf 110512261177481) (lf 50033081278475) (lf 139104597410012) (lf 110512261177481)) (node (lf 5838675991) (lf 1745107) (lf 3424599) (lf 5838675991)) (node (lf 11275657350) (lf 1008927827197329564) (lf 136349911810076) (lf 11275657350)) (node (lf 12416622745) (lf 62129722712141) (lf 12416622745) (lf 12416622745))) (node (node (lf 95118293082253) (lf 12322848423588720623630) (lf 3482023) (lf 95118293082253)) (node (lf 120407060603027) (lf 15101255881) (lf 3309929) (lf 120407060603027)) (node (lf 11544125578) (lf 1859683) (lf 123159932829786) (lf 11544125578)) (node (lf 12685058205) (lf 132506789224625) (lf 12685058205) (lf 12685058205))) (node (node (lf 82209907429036952849072140) (lf 53331750363153) (lf 3211559) (lf 82209907429036952849072140)) (node (lf 2214813711) (lf 51133398278171) (lf 3375485) (lf 2214813711)) (node (lf 3288702993) (lf 127558852591782) (lf 3288702993) (lf 3288702993)) (node (lf 1630279) (lf 2007157) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1543626759) (lf 7047094345) (lf 16712114361) (lf 1543626759)) (node (lf 12013756563) (lf 12470512453668838203410) (lf 3293509) (lf 12013756563)) (node (lf 15100813465) (lf 105181121517887267174711324) (lf 85772107743256) (lf 15100813465)) (node (lf 4094107701) (lf 1925227) (lf 4094107701) (lf 4094107701))) (node (node (lf 5033517067) (lf 120410416439435) (lf 25636634718) (lf 5033517067)) (node (lf 1253401) (lf 2007253) (lf 3490139) (lf 1253401)) (node (lf 11879653543) (lf 6376087639) (lf 1835104) (lf 11879653543)) (node (lf 16711622809) (lf 139104396091627) (lf 16711622809) (lf 16711622809))) (node (node (lf 139279) (lf 936862535504150670) (lf 3490065) (lf 139279)) (node (lf 85837127663781805736280084) (lf 16711950549) (lf 3285391) (lf 85837127663781805736280084)) (node (lf 12684992683) (lf 133606435250403) (lf 128657893703776) (lf 12684992683)) (node (lf 16980091037) (lf 132506722107568) (lf 16980091037) (lf 16980091037))) (node (node (lf 114910844559501) (lf 114912858284177) (lf 3522863) (lf 114910844559501)) (node (lf 1288081172622131214) (lf 120960977617098) (lf 3383707) (lf 1288081172622131214)) (node (lf 16174686381) (lf 66527500755017) (lf 16174686381) (lf 16174686381)) (node (lf 47834057990151) (lf 13724936103172250435636) (lf 47834057990151) (lf 47834057990151)))) (node (node (node (lf 11208351879) (lf 13490512009) (lf 14020102025498824900700) (lf 11208351879)) (node (lf 86321931657363) (lf 133605092909203) (lf 3162443) (lf 86321931657363)) (node (lf 1417385) (lf 139103053766869) (lf 131951596797976) (lf 1417385)) (node (lf 16443154611) (lf 1630361895557480490) (lf 16443154611) (lf 16443154611))) (node (node (lf 10403045515) (lf 5436448843) (lf 8658034801) (lf 10403045515)) (node (lf 6789122479188201341064) (lf 1761367) (lf 3375457) (lf 6789122479188201341064)) (node (lf 15637815465) (lf 778319) (lf 1982578) (lf 15637815465)) (node (lf 172627352502298) (lf 138554371817644) (lf 172627352502298) (lf 172627352502298))) (node (node (lf 122887) (lf 1712209) (lf 3440927) (lf 122887)) (node (lf 121508719730837) (lf 15101141145) (lf 3424627) (lf 121508719730837)) (node (lf 15906250925) (lf 1892455) (lf 131957099724906) (lf 15906250925)) (node (lf 1548449) (lf 1666395641519816754) (lf 1548449) (lf 1548449))) (node (node (lf 7674638247921714299016) (lf 132506252353737) (lf 3211577) (lf 7674638247921714299016)) (node (lf 2214830097) (lf 120410617757850) (lf 3506559) (lf 2214830097)) (node (lf 16174686353) (lf 13282160193960348811304) (lf 16174686353) (lf 16174686353)) (node (lf 113812943986823) (lf 139104933028053) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 13356032135) (lf 1646729) (lf 139104664527069) (lf 13356032135)) (node (lf 117110136348821) (lf 1089990970819895442) (lf 3457359) (lf 117110136348821)) (node (lf 1368103) (lf 123709890928797) (lf 119857237147676) (lf 1368103)) (node (lf 9002857885867424759956) (lf 129758144315562) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 13624369291) (lf 1695823) (lf 3187075) (lf 13624369291)) (node (lf 221203) (lf 118211594469526) (lf 3309923) (lf 221203)) (node (lf 7181017131) (lf 106390194929471084095471648) (lf 123159127523406) (lf 7181017131)) (node (lf 8389107765) (lf 13577380161132188794928) (lf 8389107765) (lf 8389107765))) (node (node (lf 79174434898054) (lf 53331750412305) (lf 3178789) (lf 79174434898054)) (node (lf 8117414157133615939732) (lf 1117010369560772760) (lf 3424633) (lf 8117414157133615939732)) (node (lf 166029477363726) (lf 128108608643271) (lf 138554572243056) (lf 166029477363726)) (node (lf 103366442483872) (lf 134156727894226) (lf 103366442483872) (lf 103366442483872))) (node (node (lf 1204243) (lf 1080987069898670280) (lf 3473723) (lf 1204243)) (node (lf 6509830161) (lf 68725987057755) (lf 1179664) (lf 6509830161)) (node (lf 1378164161628233746) (lf 136904835915977) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 118211393151111) (lf 1117027414004367540) (lf 118211393151111) (lf 118211393151111))))) (node (node (node (node (lf 1204359) (lf 1035945575462789254) (lf 1693423836756508728) (lf 1204359)) (node (lf 10403111059) (lf 50033618214931) (lf 3178821) (lf 10403111059)) (node (lf 15100813469) (lf 68725987057741) (lf 131951059927056) (lf 15100813469)) (node (lf 3825639475) (lf 1080992019110232232) (lf 3825639475) (lf 3825639475))) (node (node (lf 900812294652502150) (lf 12175256455500821782538) (lf 139104597409980) (lf 900812294652502150)) (node (lf 5838659603) (lf 14832804051) (lf 3490135) (lf 5838659603)) (node (lf 15436406918) (lf 6510338139) (lf 1687630) (lf 15436406918)) (node (lf 16711622837) (lf 68726792478765) (lf 16711622837) (lf 16711622837))) (node (node (lf 94567664820362) (lf 12322848423588720590862) (lf 3514795) (lf 94567664820362)) (node (lf 120407060603019) (lf 16711950551) (lf 3391851) (lf 120407060603019)) (node (lf 7315234859) (lf 63229100089443) (lf 131956025983066) (lf 7315234859)) (node (lf 16980091061) (lf 132506990739664) (lf 16980091061) (lf 16980091061))) (node (node (lf 97316511015053) (lf 62128917192721) (lf 3408175) (lf 97316511015053)) (node (lf 1812127759) (lf 12765570287955625000986) (lf 3391869) (lf 1812127759)) (node (lf 7583703057) (lf 127008761233574) (lf 7583703057) (lf 7583703057)) (node (lf 47834058006599) (lf 68727597867123) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 4764917767) (lf 14027399367) (lf 16712016057) (lf 4764917767)) (node (lf 14161240211) (lf 120410953392339) (lf 3342661) (lf 14161240211)) (node (lf 15100813457) (lf 123709890978005) (lf 1245208) (lf 15100813457)) (node (lf 7852204085) (lf 1630362445917470794) (lf 7852204085) (lf 7852204085))) (node (node (lf 9597722763) (lf 129207314768011) (lf 8658067577) (lf 9597722763)) (node (lf 101715094462601) (lf 1745045) (lf 3539291) (lf 101715094462601)) (node (lf 12416524455) (lf 6376087631) (lf 1884262) (lf 12416524455)) (node (lf 1116994424494424216) (lf 132507057873069) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 5301739535) (lf 114363102478478) (lf 3391773) (lf 5301739535)) (node (lf 103914386186389) (lf 15101239449) (lf 3375473) (lf 103914386186389)) (node (lf 15906218155) (lf 15705358563) (lf 131956428636256) (lf 15906218155)) (node (lf 139100905971869) (lf 1085497268139327664) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 114910844690577) (lf 132506252353743) (lf 3178801) (lf 114910844690577)) (node (lf 1288081172219478030) (lf 990912328639266970) (lf 3408255) (lf 1288081172219478030)) (node (lf 11879653521) (lf 66527500754985) (lf 11879653521) (lf 11879653521)) (node (lf 12027736546106405347334) (lf 139104933028083) (lf 12027736546106405347334) (lf 12027736546106405347334)))) (node (node (node (lf 13355835527) (lf 1712329) (lf 14020102025498824900668) (lf 13355835527)) (node (lf 99516339626131) (lf 133605361344659) (lf 3342667) (lf 99516339626131)) (node (lf 1482921) (lf 121510733455517) (lf 1277980) (lf 1482921)) (node (lf 16443187381) (lf 130307900334283) (lf 16443187381) (lf 16443187381))) (node (node (lf 11476787339) (lf 6241755211) (lf 8658034785) (lf 11476787339)) (node (lf 1269787) (lf 1540282755446358086) (lf 3408225) (lf 1269787)) (node (lf 12416524425) (lf 1843297) (lf 2031736) (lf 12416524425)) (node (lf 172627352436762) (lf 138554573168812) (lf 172627352436762) (lf 172627352436762))) (node (node (lf 647183) (lf 53331750412365) (lf 3473695) (lf 647183)) (node (lf 121508719730829) (lf 16711753881) (lf 3309941) (lf 121508719730829)) (node (lf 12684992653) (lf 57731273482279) (lf 136355146301546) (lf 12684992653)) (node (lf 1515697) (lf 1666395641519685682) (lf 1515697) (lf 1515697))) (node (node (lf 7674638256168252850316) (lf 123709085524113) (lf 3309881) (lf 7674638256168252850316)) (node (lf 6509830173) (lf 1810525) (lf 3539327) (lf 6509830173)) (node (lf 1080961228892078224) (lf 136905372803303) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 127008023060679) (lf 139104933028021) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 84122371432583) (lf 1663051) (lf 139104664527037) (lf 84122371432583)) (node (lf 1237015) (lf 1744981) (lf 3490127) (lf 1237015)) (node (lf 6912548903) (lf 139103322218653) (lf 123155772080156) (lf 6912548903)) (node (lf 1515577) (lf 129207784521898) (lf 1515577) (lf 1515577))) (node (node (lf 13624500363) (lf 44535523139655) (lf 3293443) (lf 13624500363)) (node (lf 221195) (lf 15101255893) (lf 3342691) (lf 221195)) (node (lf 352267) (lf 12987084341976450596896) (lf 131955220676686) (lf 352267)) (node (lf 8389107757) (lf 13577380161131920359472) (lf 8389107757) (lf 8389107757))) (node (node (lf 113259362508938) (lf 62128917192781) (lf 3195173) (lf 113259362508938)) (node (lf 8117414157133615939724) (lf 1117015867253129368) (lf 3449251) (lf 8117414157133615939724)) (node (lf 166029477330958) (lf 128108608413863) (lf 138555109113976) (lf 166029477330958)) (node (lf 178126521466952) (lf 134156727894194) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 3422740499) (lf 1728595) (lf 3506491) (lf 3422740499)) (node (lf 53328528777241) (lf 53332555816989) (lf 113259361976336) (lf 53328528777241)) (node (lf 12081062034) (lf 136904835915945) (lf 12081062034) (lf 12081062034)) (node (lf 127007486173319) (lf 1135043461982617780) (lf 127007486173319) (lf 127007486173319))))))
set_option maxRecDepth 65536 in
private def p2208169 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93a2b0c21703c5 0x5722b1c253041e 0x13b42284565809a 0x137626f84dc88a3) (w 0xd822b3c21705c1 0xb2c0f14569869a 0x15b61b584028ad7 0x10b22b7c4510969)) (q (w 0x13aa225c44b09d6 0x10b425a84eb89da 0x11e22b9c33f0ae3 0x13ac26d447989da) (w 0xbb22bac42d09d7 0x4c41c545778456 0x15e62b082508717 0x116a2bdc26d03c5))) (q (q (w 0x12ec226457d8892 0x13d627a842c889b 0x116c216844909ed 0x11a4269845688b7) (w 0x160606180ea8aff 0x11c22c1c14102b9 0x44c0be845d09c2 0x161610781e288e3)) (q (w 0x5fa2c3c57f01d5 0xeb41e345898322 0xd0c15285608b17 0x12ec25c458d85e2) (w 0x1276269849c8b1f 0x12ec24f459189e6 0x164e223847e893f 0x114c23dc4e908f5)))) (q (q (q (w 0x164e2c984ac8b2b 0x118c0ef8443091d 0x9a613481e28887 0x10b2231c1fb0495) (w 0xb3c0f144f189e2 0xc6c0f1459785aa 0x15ae161856a8b33 0x6d2234c44508d1)) (q (w 0x137c252459b82f2 0xaec2cec455094b 0x168604380aa8b3f 0x139a236c44908d9) (w 0x111c22c45a389d2 0x111c25c833c88b3 0x12e624381de888f 0x12622d2c3ef07bd))) (q (q (w 0x166224cc4b509da 0x13a425444ed84ea 0x16a60f882508b4f 0x154621a84390aa1) (w 0x16ae29684370a6d 0x944125803900b9 0x16be2cf80ec8b5b 0x3b22d8c22d05d9)) (q (w 0xf320afc15f0afe 0x8641c4457f8b0a 0x3b22c2c3cb0792 0x10dc2ad45b388b6) (w 0xf322a8c5510a9e 0x13422dac2170436 0x16de1df8445888a 0x6da0ffc1ff04a1))))) (q (q (q (q (w 0x6ba2dcc1c10282 0x13520d7c1150232 0x138421d44d589be 0x44c001845d0b77) (w 0x16f60a0816088bb 0x10ee21e843b0005 0xf5a21ec20f040d 0x10f412743d787ce)) (q (w 0x9ac0f1443d84a6 0x112622484808b7f 0xe7a23cc47909c9 0x101a01bc0370072) (w 0xeb41cd448186d6 0x170e0dd84288b83 0x14b22e2c3ad0849 0xc540f145c78656))) (q (q (w 0x10a22e5c2ed0b93 0x134c26445cd87ca 0x10922e8c47d0b9f 0xe4a2e9c42b0332) (w 0x13a426345d58282 0x175e154829a898f 0x6ca2ecc3a10855 0xac421545db8892)) (q (w 0x128627084a08bbb 0x9a224ac4e10929 0xfd421445df861e 0x106e1d1841a8bc3) (w 0xaf40f882bf03c5 0x178c15281e28bc7 0xa4c17a45e3858a 0x130626f84c08bcb)))) (q (q (q (w 0x78a26fc1fb04a5 0x17a610b85e78556 0xe222f5c1f10495 0x4d61e383cb026a) (w 0x78a2f6c2ad03c5 0x78a2f7c2ad043a 0xaf215fc2bf058a 0x9bc1e545f183fa)) (q (w 0x17d616981e28be7 0x78a2fbc21103c5 0xc3c0f145f9854e 0xc2dd8486861f) (w 0x9d40f1448783be 0x110e22181128b77 0xbb22fdc2ad0849 0x940f145fd854a))) (q (q (w 0x17fe133833e804b 0x10a2300c22b0495 0x84415e46038622 0x181e02684fc8c0b) (w 0x182619980a501d1 0x1012305c4e908a5 0xf9c275c42d09d6 0x183e2b8833a8c1b)) (q (w 0x184610c820f06c9 0x6da309c34d07b9 0x56421246158b2a 0xbb401e82308c2f) (w 0x5c41e4461985e2 0x4410a80268c37 0x9e1bb83cc8023 0x12a230ec0c301d1)))))) (q (q (q (q (q (w 0xa0424344a98c16 0xb342fa4281850e 0x88c05d82e8850f 0xf1c0aa83b48177) (w 0x134c25542cd879a 0x16d40f144c98992 0x15be2b7833e8b6b 0x13c12e85f581d6)) (q (w 0x187e05c80e88c17 0x167e30480a50b3d 0x182627c80f50a19 0xba2310c1fb0579) (w 0xd4127462385fa 0x12641214625807a 0x15bc0744627867e 0x18a612c833e8adf))) (q (q (w 0x10b230ec45b0c39 0xc2c307462b89de 0x18be17e860e8c5b 0x10b427384e909dd) (w 0x77a20ac41509cf 0x139420b448f891e 0x13ce279842c89df 0x12ec25344d389a6)) (q (w 0x6e422484f6894f 0x15d42b64631885a 0x93c00b824a8adb 0x18ce2b88338802f) (w 0x18d61258017040d 0x77a268c4d309a1 0x96c31944898912 0xd8c00e820289a7)))) (q (q (q (w 0xe2c1b3420386c2 0x30c0dc438b86c2 0x18de06182e88c67 0xffa246c48d03bd) (w 0xffe1ee83e3032a 0x1092256c4bb0959 0x18e61f884bb8636 0x10b231dc2ab0685)) (q (w 0x13c07545918b22 0x188e1938622809f 0x189a2ffc4390bfd 0xcd430546278652) (w 0x18be193862e8c17 0x15ba2cfc32b0b3d 0x10fc001456f8656 0xe2208002887f))) (q (q (w 0x44a220c45f0225 0x122c0ef411388c2 0x10b627b842c83bf 0x1242227c4e9089d) (w 0x138c220445f89c2 0x118626c84888883 0x10fa0efc4cd03bd 0x12cc246443f8966)) (q (w 0xe24280028913 0x18ba242c0fd0c15 0x3ec2cf448b8866 0x124608c817e891b) (w 0xf3224dc5a70935 0xed40aa81150712 0x7542144155826a 0xdb41b784428713))))) (q (q (q (q (w 0xdbe26883bc86db 0x92c259c0390465 0x64c0bf44cd84a2 0x10a40ac83b289b3) (w 0x3aa25dc4bb09c3 0x7b414044e388b6 0x13de22d80e889d3 0xdba2cfc27f07c1)) (q (w 0x3cc27b436f8746 0xea4221460b814a 0x138421244438756 0x10aa317c3f509c3) (w 0x6641fe463d8332 0x10aa0ccc4250856 0x4ac1ba463f839a 0x190619081e286eb))) (q (q (w 0x6642fdc2ab0bf5 0x7dc1bc83608c87 0xf2c10c83c883ef 0x191e0ba83cc8c8b) (w 0x100c203818f07d5 0x8ec11b8242831f 0xaec040828c846f 0x8bc1794081856e)) (q (w 0x100c1ba8404845f 0x1184258830c8487 0xf4c041828a851b 0x6540bf408387aa) (w 0x85c10d858a8517 0xbcc047829a861b 0xfae2dd834286eb 0xada202c2110ad1)))) (q (q (q (w 0xde4166446183d6 0x23c11882f28963 0xa6e30c829b0012 0x13d218bc31703c5) (w 0x740924447888e 0x78a00ec36306c2 0xb440f142c18582 0xb2416042d785ae)) (q (w 0xdf61be83608583 0x80a324c3030671 0xbb2101c3610422 0x314178437586ea) (w 0x193612d85728c97 0x193e27884d507a5 0xcea2c5c5bb0b15 0xa14230465181f6))) (q (q (w 0x644046817e88c3 0x195602280708ca7 0xd8232bc3b1084d 0x84431a465983f6) (w 0xa942bb46358496 0x53e0a781448cb7 0xf4c1ec818b07d9 0xf6631781e287a7)) (q (w 0x7ba1f6c31705e5 0x7be15c82b7001e 0xeb418685fb05b1 0x196e155865a8c5f) (w 0x106232ec0150249 0x86c1c5465f87ce 0x9ac1c082cc8717 0x17ec0f1466183c6))))))) (q (q (q (q (q (q (w 0x942331c3ad061a 0x118e0fd84630966 0x3ba259c37b0c35 0x12a606182e90952) (w 0x135a332c3ad0c89 0xda416646678912 0x761bb801c8cd3 0xd82335c2970c95)) (q (w 0x7cc1be438b8716 0x19b60f881e286fb 0xae2337c1f504a1 0xa1415b4671850a) (w 0xb0e16181e28ce7 0x13322c9c593036d 0x101a33ac211061a 0x86c0f144078aea))) (q (q (w 0x19de1f984288aeb 0x132a33cc3f3084d 0x11240db44cb893e 0x78c15286188cf7) (w 0x19fe1a6839e8cfb 0x7f4340c2a50af1 0xdcc22141fd8be2 0x88c295437386e2)) (q (w 0x2f405f80028887 0xc7618e81e28d07 0xf722f0c3210bc1 0xd34342c2ad054a) (w 0x1a260c984288d0f 0x1a2e179808f05d9 0x9122d7c0a50b5d 0x78416f44998932)))) (q (q (q (w 0x199c0c742db85b6 0xb7e1388342831f 0x1cc03b81330021 0x7240e2811a80ef) (w 0x16c02c800a8267 0x1a1c2ba82028ccf 0x55c0234575869a 0x46a0abc0db01ba)) (q (w 0x78a346c1a50352 0x11e420d468f83e6 0xbc220dc1c10b72 0x2a23cc1e30556) (w 0x8b417946918026 0xbd42fc82f28d27 0xf8c14583dc8bf3 0xe9e1d384168517))) (q (q (w 0x81615e82110409 0xf8a34ac29307c5 0x1a5e14983dd032a 0xa4c34b817f07c5) (w 0xd9c09881248d2f 0x53c1cc412586c2 0x181423c414f873e 0xd9e0fd836686c3)) (q (w 0x94c127820f0bf1 0x94e0fd8124841f 0x1176090811f08b9 0x18820adc46d02b5) (w 0x94223cc1fb0d02 0x9ae13582cd0426 0x81a2fcc37706c5 0x13427f42078422))))) (q (q (q (q (w 0x15c2d9460580ae 0x96c24c833e8c43 0x2e428c44998872 0x1a66185833a8d03) (w 0xa722edc5db0859 0xf2214ec2eb054e 0x17741fe469b876a 0x16ec1e643fb87f6)) (q (w 0xd2e25f834a8bbb 0xbd2102c2950409 0xd1c29742318462 0x8941108280852b) (w 0x167e1f2859e897f 0x78a34ec3b3084d 0x1724192427784ee 0x1a7e15886410b32))) (q (q (w 0x1a860cb819107bd 0x1a8e0f085bb0961 0x4be097812d03b9 0x17161d6863d0b89) (w 0x18f6213869f0855 0xba234fc1ab0821 0x9e40f146a58446 0x1a9e0a0839084f3)) (q (w 0x512202c21b0809 0x1c092403f807e 0xefc1b983bc828b 0x11a1dfc4f3088a) (w 0x1aa606e80e10062 0x1aae137827b0c09 0x1642356c3830d35 0xb40ae45918872)))) (q (q (q (w 0x1254279822908d2 0x192419c84b905fa 0x10e41de83a90ae2 0x91412381e709a2) (w 0x96c21c83290b22 0xef2016c25b06de 0x134c26782f70bb2 0xb429c825b0896)) (q (w 0x168406e402d80ae 0x944108801b0bce 0x14b42d5802d0a4e 0x14a42cb82d70b8e) (w 0x1ac2b58533016a 0x58c0ba806700da 0x1cc00985a08037 0x165c16c821d016a))) (q (q (w 0x3842f482ab0ad6 0xb5c0ee801b01b2 0x8a60b6811a805b 0x2dc27b436f82e2) (w 0xabc29c80dd0866 0x74c0ec81e30bc2 0xba21d4c2870a5a 0x87c061828105f6)) (q (w 0x149c2bb86350a56 0x16bc15c81eb04fe 0x8441b2852f0242 0x14c41d482090436) (w 0x11a40ae813f0282 0x115c08e85a7094a 0x3b40af845308aa 0xb0429480a502c6)))))) (q (q (q (q (q (w 0x143c143852d01f6 0x7fc005413f85ae 0x3740ce8387011a 0x78c15682af0822) (w 0x46c10880770066 0x5ac0b78251049e 0x15c303852702ea 0x75c0ec813f0096)) (q (w 0x149a09fc2d703a6 0xe1e02580570af2 0x14c429c830d0a65 0xcec0a084330872) (w 0x114423484b502ba 0x8441c380ed08ae 0xea617b82ab03c6 0x14ac10f82ff05d1))) (q (q (w 0x9fc29385770c6a 0x14bc2d782b903d6 0x129422985a70172 0x29407d861f08aa) (w 0x10e434c44d18a52 0xddc21485330a72 0xab42fb44098812 0x102420883650aef)) (q (w 0x4740a0853109a2 0x11a41d4815f02ba 0x187c22884b508ae 0x294143852d01f6) (w 0x12208ec2c10a52 0x93c03b815f8066 0x181c293816b04a2 0x145c08e804b00ae)))) (q (q (q (w 0x29407d83a9027e 0xb0414385290a5a 0x74c0eb81d902c6 0x14a203bc2d70a1e) (w 0x4762e38333058e 0x4ee298813b0739 0x115c29984330b6d 0x3b41b483c50a72)) (q (w 0x29407d84110852 0xb5c0f1850f055a 0x85c2f4825503ae 0x1dc29482870a5a) (w 0x4fe0b181d3023a 0x15bc1cec0b90a2d 0xabc05280fb01c2 0xb5c0f184390a1e))) (q (q (w 0x181c0ba806d0a66 0x14a4143852d027e 0x17a412a81d303b2 0xb0408e8077042e) (w 0x47606f851680ef 0x47209fc0b70172 0x10405b80b905ee 0x163c03280eb067a)) (q (w 0x13d4020c44d08b2 0x181c27e826700cb 0x5bc08d411d886a 0x58c08e416b82d6) (w 0x4760b5836f0a66 0x145c1d4c3130b19 0x160405b80b90a56 0x14b422d83c581d6))))) (q (q (q (q (w 0x10d40e981d9023a 0x1dc29b836f0a66 0x143a08ec16b0c0e 0x3e4296836f8b2e) (w 0x13f408e840981fa 0xafc294411d82d6 0xcce2e38333089b 0x2e4217841b0a65)) (q (w 0x145c29c8531059a 0x14ac18983110c02 0xe1c125821f0952 0x143c108821b014a) (w 0xafc294859703c6 0xbdc19980770a6e 0x182c28742cd8556 0x165c05c842f0a52))) (q (q (w 0xc4428b8539057e 0xaea1c3c5370626 0x169c25282e709d2 0x114c22a8221044a) (w 0xb7407784a90412 0x2b406182b5014a 0x14ac15582f7089a 0x15c1b78333070e)) (q (w 0x3be03b82cd0a4e 0x8862dd827702ed 0x149a077c5e901dd 0xf940ce422580ae) (w 0x6d420c809302f2 0x113c23d85a3019a 0xccc19d40938382 0x16ac29682f7019b)))) (q (q (q (w 0x9420dac07701de 0x12c02b85270422 0x15c40da42cd81d6 0x1dc07785ab0666) (w 0x145c04c802c836b 0x3ec07b84fd0a1e 0x3bc29681b501fa 0xccc08e81d303ae)) (q (w 0x2740f1402d83b2 0x149c312804701c2 0x14b408c84fd090a 0xa04ec0b70686) (w 0x28c075848f00a2 0x15f411d82630142 0x10b4307857309ee 0xb82050c29f01f6))) (q (q (w 0x14ca077c2af0132 0x5d428782e10142 0x38405b809d0036 0x74c0eb80ef01ba) (w 0x16ac2968333023a 0x1dc0ec802d0686 0x24c25b833a813b 0x10a429c80938616)) (q (w 0x4740e981d70336 0x2e403b85ab0666 0xb41a1852d01ee 0x2e404940a183b2) (w 0xfe40f1409381ee 0x24c29c80ef8852 0x74c0eb809d0a2e 0x16ac2968333023a)))))))) (q (q (q (q (q (q (q (w 0x1dc0ec802d0686 0x3dc05c82cd0127 0x76419983430a5a 0x16ac199845b005a) (w 0x1dc0ec802d0686 0x7c42468528813b 0x17d20cdc25103ca 0x66c293805704b6)) (q (w 0x6c299850f01f6 0xc4023817500ce 0x145c06e80e1016e 0x4640e981d7013a) (w 0x16ac2968333023a 0x1dc0ec802d0686 0x96c19f401b8126 0x11440ba84b50a66))) (q (q (w 0x15c24280eb09fa 0x66c02584e28063 0x24c2d580310a4e 0x26428780fb00ee) (w 0xccc08e80a10a2e 0xb41a1852d0036 0x15c24c403183b2 0x19c299866f0a4e)) (q (w 0xcc005804702ea 0x37c29582f3043e 0x3ec01880b70186 0x145c04c80970a1e) (w 0x14b4049801b0142 0x47408c81d30686 0x6e01681d90666 0xe840a0821f0275)))) (q (q (q (w 0x12741de815d048a 0xeda018c44508d2 0x13ca019c11901de 0x5d429984350062) (w 0xccc03b853702c6 0xc602b801b04aa 0x14b428782cf0441 0x46408b80fd01f2)) (q (w 0x24e00d8333023a 0x4fc295822f008d 0xccc27180b70186 0x1041e2852c808f) (w 0x5040ae846b08b2 0x10bc04980470a62 0x5dc1e1842b0a72 0x58c02b803109fa))) (q (q (w 0x45c03b853703a6 0x764199811d0232 0xc600d8255005a 0x9bc29685ab00c9) (w 0x58c27e81770126 0x46408b807703a6 0x9540ec8333023a 0x10601885270036)) (q (w 0x10ac14f83bf0a71 0x14cc01981e30b56 0xce0ba826d04e2 0x14dc0e981630082) (w 0xccc08e818500ee 0x149c00d8255005a 0xcc30340418062 0x95401885270082))))) (q (q (q (q (w 0x4740c2802d0036 0x74c03b85370666 0x17b4214401b82c6 0xa72016c2170bd2) (w 0xcc431b4031811e 0x106217865e8067 0x2ea023c32d0ce1 0xcd40274065865e)) (q (w 0x1de1988580809f 0x19d2049c32f08c1 0x4543564097842e 0x28621a856c813b) (w 0x134a05dc42f0c19 0x1403040dd8872 0xcb4339405f80be 0x37619480dc80c3))) (q (q (w 0xd6a06fc2f705e1 0x11d40d14117868e 0x179c1a1411d8882 0xe6c01f83988277) (w 0x4fe2648394807f 0x195a0bbc5e905e1 0x14da0c2c3b107f6 0x8442f3419b87ce)) (q (w 0x9320e9c2bd036b 0x9fc06f41f583ea 0x10bc273804081bf 0xb9c2cf84188443) (w 0x112c25684e5045f 0x5c42f9429d89ea 0x1a7c0d3811a853f 0x185c21442cd8822)))) (q (q (q (w 0x104420f83c88677 0xe1e01683cc86b7 0x78a1cdc1710706 0x179c21443b787ea) (w 0xe061c38381076e 0xe1e21383c10821 0x1dc1dbc0b90a39 0xe1c1c043bd81d6)) (q (w 0xe1c1fb811a870f 0xe061c0816d0736 0xe1e0e381cb0235 0x30c1db439b8702) (w 0x5c41c1835a876f 0xf221adc3810736 0x76e1ad81db081e 0xf221c0c40b084d))) (q (q (w 0xd6c0ed838103ae 0xe061d8811a83b7 0x76c1ad81ab034e 0x6ae0a08530834f) (w 0x14a20edc4370ae5 0x140a1adc50f014a 0xe4a1c1c0f901f6 0x10b21cdc3a1043e)) (q (w 0x9cc1e6415b82b6 0xd861498360877f 0x14c21e0c43109e5 0xe8c35343c38b06) (w 0xf9615682dc878b 0x3aa1fac59305d1 0x12221fbc0c3009a 0xc0c24743fb8606)))))) (q (q (q (q (q (w 0xc1c1fd440b860e 0x103e02d81fe87f7 0x1a2a208c5cf0721 0x8ac00b441b8456) (w 0x164116824e802f 0x113605f843a888b 0xf061d184110781 0x9bc1e6835d04a1)) (q (w 0x114613d83ca889f 0xd6222ac67b0859 0x169c117423f847e 0x41c2c6422f8b46) (w 0xb41a143138626 0xd0c167827688b7 0x11ae1f7842888c3 0x11d60ba8369077d))) (q (q (w 0xd6a226c0bd0899 0x18ec2da44858b2e 0x12660a085da891b 0x44c1a483e907a9) (w 0xdfc1664113897a 0x154028843e859b 0xdfe1f884288693 0x123216fc10f05bd)) (q (w 0xaac2da44a9821e 0x12f613783cc896f 0x8be17e80c3045d 0xe7c01b803b041d) (w 0x30c2cd822e806f 0x18ac2638394845f 0xe140f1439f868e 0x134611185d48993)))) (q (q (q (w 0x382085c10b08c1 0xdec1df4461808a 0x134e218854e877f 0x13dc25382e50571) (w 0x46a172c4f50c1e 0x5cc1df44e3832a 0xf240ac869a82e7 0xf261418486877f)) (q (w 0xca243c1410c65 0xb9a019c141027e 0x38e142804701c6 0x15642aa81a70aad) (w 0x3dc07e84fa827f 0x4640e3869c85cf 0x10e4219855c89cf 0x13e05c804e89d3))) (q (q (w 0x147a2a7c0f70c3d 0x294172451f81ea 0x12ce1d684b285cb 0x13e607e80fb09f1) (w 0x13da0a7c22b029d 0x63a2acc6210d02 0xeb401f418f8546 0xbbe06382ee8adb)) (q (w 0xe2a1afc35f0799 0x30c29d438b83f6 0x3a607680e900ae 0x1a6a203c36b080d) (w 0x45608a817106f6 0x136c12f8263031d 0x112c0ed860f0142 0x161c0ae418f86d6))))) (q (q (q (q (w 0x97e195854e83b7 0x12ea194c3290c51 0x4640c2432b8636 0xcd619a8620830b) (w 0x8ba071c32d01c5 0x10dc194422f864e 0xca619786a4864f 0xfda195c3f10655)) (q (w 0x10cc117432d8662 0x3be2e480ee845f 0x187a018c03103a5 0x18ec16e41d3814a) (w 0xcc607c84fa865f 0x187a1b5c5610685 0x3cc19843f781e6 0xc441a143318c12))) (q (q (w 0xb9c28f85028977 0xbb614982ec85cf 0x11c423280010245 0x5240c481290882) (w 0x160c24381b702c2 0x115c23d84690282 0x121a000c0c308a6 0x40406c412382f2)) (q (w 0x17040a681848253 0x65434441498ada 0xf401a843c829b 0x23404783e282c3) (w 0xa2614483c887c7 0x9a21e4c2730889 0x1812134c26f0656 0x7642bf443d821e)))) (q (q (q (w 0xa4430c44418426 0x8ce0028232888b 0x1cc03c81530091 0x14c42dc851680e7) (w 0x80e1bb820282a7 0xddc1b1812d0139 0x10bc2ae401d803a 0x10c42ad409d886a)) (q (w 0x5c408d412d885e 0x13e41c1851286c7 0xe0e199860e86ef 0xccc29e86510a21) (w 0x8be23d822e88af 0xd14224812307bd 0x88c1948033095e 0x2742af40338186))) (q (q (w 0xafc1558322813b 0x37407d85148247 0x112a06ec3330c1e 0xcc29e43238666) (w 0x4fa1efc54d0a8a 0x152421b85410066 0x6e2019c3df086e 0x10d42aa413f8b2a)) (q (w 0x10d42a341b98aae 0x5b41e743df8a92 0xc9416285988897 0x112a162c1230556) (w 0xc7c296444b8762 0xc92162c123058a 0x191c1bb43258556 0x86c2b382f70c1e))))))) (q (q (q (q (q (q (w 0xccc19b82ab05c2 0xfcc1b183ce86ef 0x112c1bb8033083a 0xbdc17085670436) (w 0xb1419b82ab0826 0xce2b581230772 0x13d42c780dd08ad 0x37619983370aa2)) (q (w 0xb1417b856b0066 0x198c2b580dc8067 0x48c17b82c50066 0xcc16383248067) (w 0x48c01982c90c82 0x276096809c8067 0x37627484d30aa5 0xada076c33301d9))) (q (q (w 0xccc19f41238666 0x3ae19980ea825b 0xcf215bc33305d1 0xccc19c42c58666) (w 0xaee19982ba858f 0x91215cc3330571 0xccc12342458666 0x9261998248848f)) (q (w 0x17fa164c3330b65 0xccc05d42e18666 0xba619984ea8177 0x13c2192c3330859) (w 0xccc31543398666 0xcfe19984f4867b 0x18c21bbc33309e5 0xccc040442d8666)))) (q (q (q (w 0x112e19984f68103 0x7ba11bc333046d 0xccc2b941ef8666 0x1196199864e88af) (w 0x282223c333088d 0xccc20a40a18666 0xef619983bc882b 0xfd2110c3330441)) (q (w 0xccc14e43f58666 0xf0619983c0853b 0xe7a234c3330931 0xccc0ad439f8666) (w 0x1156199845482b7 0x63a172c33305c9 0xccc0ed418f8666 0x101e199840683b7))) (q (q (w 0x74a1fbc33307ed 0xccc34c41d38666 0x11ee199855888e3 0x18b2074c33301d1) (w 0xccc32644998666 0xcce199861c895f 0x91a269c4a70575 0x2e4075424780ae)) (q (w 0xb1c19184b489d3 0x17a406d42c7886e 0x13c622c833e89d7 0x382279c5e900f5) (w 0xc7c22d44f580da 0x13de16a859888b7 0x10b227cc1cd0c05 0x844300442d8282))))) (q (q (q (q (w 0x59c2b24503842e 0x126e24d824482cf 0xae2288c4c90b15 0x8cc31a45138b3a) (w 0x81e26682c1040e 0x51e0a58147036d 0x3aa0a5c3110535 0xeb431e4233809a)) (q (w 0x7a60f483588537 0x150a1acc0a50571 0x9cc1e545158862 0xdee1bd83cc8a3f) (w 0x13ba29dc5cf06ed 0x13be1d184310646 0x942093c015024d 0xb1229ec57b0d1e))) (q (q (w 0x13dc08542c584ce 0x43c222836a8217 0xde42ee42df85be 0xa6227bc5990636) (w 0x23e15382eb011e 0x41c27e804f0a2d 0x92a027c0f1021e 0x8d411342eb8bd2)) (q (w 0x10d4240852e846b 0x134c19f44818a6e 0xf9c20a44d383d6 0x151613a830e882b) (w 0x98613082650971 0x6d612881b50685 0xe522a3c2870139 0x108c1da453b8a76)))) (q (q (q (w 0xbfc1c1442382b2 0x9410b80748a9b 0xd440a4407583c6 0xc3618685988293) (w 0x1222a7c4f101d5 0xbe03c807b005e 0x18fa01bc22b006d 0x1340ed40498632)) (q (w 0x2d410e85e683b7 0x9e42df805e8aa7 0x1be03784f480bf 0x1ea27ac0570491) (w 0x37c15c45558212 0x37e19c84a50706 0x3b210cc21904f9 0x13c403b40a5814a))) (q (q (w 0x16002816084fb 0x143428d804d0149 0x9c409d40a589f6 0x145429f413b821e) (w 0x29627480a482c3 0x16620edc0b903b5 0x9bc25d8343012e 0xae62178540812f)) (q (w 0xdaa25dc4c90bb9 0xa441f0436b855a 0x6a40ee44c987e2 0xfbc1ee44f182de) (w 0x13c608484f089f7 0x11c20e9c0f303a5 0x10e416244718866 0x14362d88618858b)))))) (q (q (q (q (q (w 0x1262172c0fb05c9 0x10d420344998866 0x10562178414880f 0x78a257c439095d) (w 0x6fc1d345158ac6 0x142421a8506874f 0xa9433186188a37 0x10bc2a543eb87d6)) (q (w 0x10bc284453f8a92 0x71c33b45098a16 0x126e24d82b68a83 0x148e29284350a45) (w 0x14961db86150779 0x912072c0e50489 0x7ac09144cb8996 0x7bc22f84c28a93))) (q (q (w 0x152e2a4852e8987 0x33409682590815 0x12060cf84808817 0x141628280f50a41) (w 0x960b78025005d 0xdea017c14108a9 0x18e4288416f82e2 0x30c29543ad875a)) (q (w 0x14862f280328a23 0xdfa102c0070409 0xa54298437f8642 0x196c28181e2852b) (w 0x92624f82488a07 0x1016343840503c5 0xada163c2fd058d 0x122408940e581ca)))) (q (q (q (w 0xade13f83d68227 0x7f21ebc09707d5 0xd9c129865d0032 0xd7404482bc8033) (w 0x12ea0fec3dd07c2 0xdc0a7425382e2 0x53e10f8622806f 0xa6a1afc35f04a1)) (q (w 0x17e4197429b8cca 0x704110432f84de 0x155e1f384ee87d7 0x13421e9c4d707a5) (w 0x6ec2e784270742 0x88c19483f50956 0xbec25c43298282 0x1a5429a42f985f2))) (q (q (w 0x8be117853485f7 0xfd629984390a59 0xf5a096c4370259 0xae42a143d78622) (w 0x142c21885068573 0x14cc21a85368863 0x14b42198538886b 0x10de0d385aa8867)) (q (w 0x94430244398866 0x10bc29b44ab8096 0x135e143842f8a72 0x138a0edc0f503b5) (w 0x16ec1e583b10976 0x121a25dc3f1086a 0x6e41ef83910ba2 0xd141a783a109ee))))) (q (q (q (q (w 0x180c1ee84270852 0x6040bf80910976 0x6e600d81790356 0x4fe1db813f0779) (w 0xf342cc82130956 0xc7c078810f0682 0x53434e81dd0c06 0x6e408c8191032a)) (q (w 0xa1c00d81790356 0x53421b83f4829b 0x5520cac433029b 0xa1c02b82b904d6) (w 0x420dcc04b0d56 0x7741288137035a 0x10c4087827100f2 0x27402b804d02c2))) (q (q (w 0x6419740118096 0x113c1af810f0b2e 0x15c02682b90a12 0x6e42588115004e) (w 0x4602580110d56 0x78c08c86850301 0x1c248404d876a 0xd7409d85ad076a)) (q (w 0x1a8c1e683cb009a 0x165c198813e809b 0x4fa04ec30f063a 0xd0c07881070cfa) (w 0x5e4351804d013a 0x86c0aa404d8952 0x1412026c3cd009a 0x4fc1db849b0446)))) (q (q (q (w 0xbdc2a2831d0a7e 0xae413d827504aa 0x55c198409d84de 0x165c1578009011a) (w 0x43e07881dd0b12 0x7740d782af0d51 0x60a09bc1070b2e 0x4fc30c84450122)) (q (w 0x16ec04e810f026e 0x5e4026826f04f6 0x6540088547050e 0x460d5801b029a) (w 0x92026c2690369 0x134302802584ee 0x3d4292409d8096 0xa1c28d8523021f))) (q (q (w 0x9402e804d0462 0x72c195811b013a 0x2340488547039a 0x13640c080070012) (w 0x64c0dd81ab03aa 0xcc405240258022 0x4941ed81fd0b2e 0x1aac15c824703ca)) (q (w 0x11441e5825504de 0x127422c8585077e 0x2440d9847d08fe 0x72426c8181000e) (w 0x5e40d5811b02b2 0x9400881930376 0x1a141ff4007850e 0x4541a784d90122))))))))) (q (q (q (q (q (q (q (q (w 0xa1c01280070022 0x1e00881930302 0x64c003815106c5 0xbc2003c0250022) (w 0xcc4292404d8622 0x9ec0d585bb059e 0x8141c282dc80bb 0xd0c14f83cf021a)) (q (w 0xf74210841f07e2 0x6ec02e837b069e 0xd8c08d804d034e 0x2440e6808d0112) (w 0x72c012818109b2 0x1360088193000e 0x107c1a1829f0879 0xd3c1ee86ab0842))) (q (q (w 0x46c02686ab06f6 0x13640c0809106c6 0x64c01280070396 0x10cc21b80078022) (w 0xb3408d4025800e 0x2441f784fb069e 0x3740e584d90302 0x1c01281930aa2)) (q (w 0x135c21940078022 0x961a583908023 0x1332026c26f049d 0xc6c18880970882) (w 0x13fa02ec0110b32 0x12dc0b1817503b6 0xc7c0d5805d0a32 0x12f202ec01109da)))) (q (q (q (w 0x149c008809703b2 0xafc1f283888123 0x149c04b85970436 0x440d3805d0122) (w 0x191431e405d8872 0x25e26583928123 0x27633c82290121 0xa6404281d70339)) (q (w 0x180c18d803307c2 0x1c08d83f30a82 0x8f421c809d0762 0x672052c01100ba) (w 0x13dc042834f0d42 0xc6c01983e10532 0x1c1f985410c06 0x4421c805d047a))) (q (q (w 0x2741d880a50236 0xe0400840078022 0x10a41fc85b48067 0xca429840858022) (w 0x14ac02e80110186 0x21417b8311083a 0xce01984390022 0x131c29884d10a55)) (q (w 0x6ac302815d08ce 0x58c1d0805d047a 0x52a019c03302ea 0xcc30182bf07f2) (w 0x8f400883b10236 0x1e003843900ba 0x1c00882750c79 0x86c2cc40338872))))) (q (q (q (q (w 0x1c019842b078e 0x441c380110872 0x16ec1c283ce800f 0x10e418d84230b32) (w 0xce008800702e2 0x2161a180f10a49 0x147204ec5050a49 0x25c1118501021e)) (q (w 0x21412a827b013a 0x10e402e81ab00ae 0x10941d081cd0376 0xf2a019c0110066) (w 0xcc20f81710b76 0x17ec21c8011000e 0xce0088033083e 0x10e401981d507ad))) (q (q (w 0x172c22140338022 0xe4c0f082a9043e 0x10ac21483a10b6a 0x194295408582e2) (w 0x131c04282f70622 0x13c28b84530b4e 0xb4246404f820e 0x1740d58531009e)) (q (w 0x1c0b880110872 0xa1c1fa40078066 0x1c21a4011800e 0xfcc27340078022) (w 0xb60e6845a8023 0x135c003830d0b89 0x13e14384348067 0x72c14d40338066)))) (q (q (q (w 0x1c027811b02da 0xce143842f0066 0x1c14384b30869 0x52202ec4d70066) (w 0x135c02e804f075a 0x1e00382870066 0x5d428f403387ea 0xcc0d38432809f)) (q (w 0x1e00385ab000e 0x153a019c22301c9 0x91202bc00700ae 0x79c25f828100a6) (w 0xc5c177405d83da 0xa4c29a4065845a 0x25e1f08534810b 0xff204ec34d0a69))) (q (q (w 0xf441a940a587a2 0x33600380cc81bb 0x14d2072c0070805 0xa5c29a410d8522) (w 0x45600383ba821f 0x1062092c007082d 0x1c1644137800e 0x4fe1e885d68277)) (q (w 0xe0a0a4c3d106a1 0x1c313414b800e 0x5461e88198829b 0xc8a0aac5690a69) (w 0x1c1744157800e 0x576003824282b3 0xce20b0c0070649 0x1c19e4171800e)))))) (q (q (q (q (q (w 0x606003833e82f3 0x112a0c1c00706ed 0xf441ba4193800e 0x6661e88642832b) (w 0x14d20cec66b0a69 0x1c22b41af8d2e 0x6d62ba85348367 0x14d20dcc00708c9)) (q (w 0x1c22341d58b4a 0x6161e8818483af 0x14d20ecc28b0a69 0x14d20edc007053a) (w 0x1c23441e786c2 0x7f6235853483db 0xe7a102c67f0a69 0x1c0ad4213800e))) (q (q (w 0x88e003833482b7 0xb92114c00708a9 0x1c0c74231800e 0x90e3098534831f) (w 0xcca122c00708f5 0xf8c29a4247800e 0x9ae176853484d3 0x14d2137c4fb0a69)) (q (w 0x1c269427585be 0xa06003853a84f7 0x37a145c0070a99 0x132429a40df800e) (w 0xa4e00383a68523 0x14d2018c3d10061 0x1c21642978a42 0x9f6003827c8533)))) (q (q (q (w 0x14d214dc0070815 0x1c017429d86fe 0xbe2028534800f 0x1042008c0110a69) (w 0x1a3214fc183068e 0x52a154c1cd08c2 0x3fc24c42af81ee 0x7ec33382508573)) (q (w 0x12bc133852709fa 0xdb411f42c984aa 0x50c09e83e9046a 0xa5414f8083071e) (w 0x5c426a84c10a5e 0x77c25181830b9e 0x20e1c684b9092a 0x149c09ec4af0a65))) (q (q (w 0x20c32c81f703bf 0x6cc15a838d01ba 0x77a041c21b0412 0x20c29886630c02) (w 0x14ac0d982550422 0x196c33181de8107 0xe3c0b7829483bf 0x46c0ef853109c2)) (q (w 0xcec2e581c7043e 0x78c156828f0852 0x14ac0cc83a10106 0xbfc184830504aa) (w 0x6cc2e7853905ee 0x14dc0c182b90296 0x145c15f852d01fe 0xc2c1f540838582))))) (q (q (q (q (w 0x20c2b5850e81ff 0x4e409380748107 0xdf4206811b02d6 0xecc0af81510ba6) (w 0x78c10d85ef01ba 0x64a03ac4e1055a 0x29416b80b906b6 0xab40ca80750232)) (q (w 0x149c27e850309c2 0xbdc1dc84af05c2 0x20c28b82ff0a56 0x87c0d5839280eb) (w 0x652052c3a10a62 0x60c2e780a50bfa 0x18bc0d381990106 0x20c03a8533034e))) (q (q (w 0xbfc29582f7066e 0x55c25a40758a2e 0x1d628b80f700ea 0x1d603a82af0a2d) (w 0x14b2052c10b09f9 0x4660418075090a 0x143c0c0845907ed 0x1d429685170b2e)) (q (w 0x2dc0c940758232 0x14b407b84988233 0x1d429c8517050e 0x14e407f8516824f) (w 0x1d6093853700ea 0x116428b81d30a1d 0x165c04185290302 0x77203ac0750a5a)))) (q (q (q (w 0xd140dc40838036 0xdcc29882a1007e 0xe8430d853309de 0x7240998041024a) (w 0x68408380830376 0x3941b485970a1e 0x55c0cf84db09ca 0xfe03a83e70176)) (q (w 0xfe01f82870a6d 0x64c078836b09f1 0x9fc29582f1016e 0x6042538359008e) (w 0x143c18f852906b6 0xafc03a803f0a72 0x12940b8403f8b2e 0x143c0d68082808f))) (q (q (w 0x52c29640ff81f6 0x1552093c2f7007e 0x714099816b0042 0x3fc28784fd01ae) (w 0x1d409380fb01fa 0x49e2f4803f0a5a 0x6ec0e680410a71 0x6fc0de811c8083)) (q (w 0x2ec11080e50256 0x14a208ec5370336 0x190429582cb01c6 0x143c08e85390632) (w 0x136c25384ad01f6 0x49c0ab81810296 0xfc296807505ee 0x20c05982a881c7))))))) (q (q (q (q (q (q (w 0x143c08e84fd0a72 0x52c02080fb01fa 0x14dc01f852d00ea 0x1060ab84e509b6) (w 0x4760cf85cd02b1 0x44a093c1cd0106 0x155c1b883ab02f6 0x186c29983730142)) (q (w 0x6ec09981250742 0x67c09583690106 0x2ec183830301ca 0x10409385390336) (w 0x14dc01f852d00ea 0x13540ab84e509b6 0x145a020c0e302e2 0x14b418f80a181e6))) (q (q (w 0x14b2089c50f01f6 0x29607b80f5014a 0x3f429640f58226 0x54607a8517063e) (w 0x14cc30884070a5d 0x19542aa805f0cba 0x694346816b008a 0x13c40418537033e)) (q (w 0x13f401181cd01fe 0x190418f852d02a2 0x44c07a85170642 0x47429b405f81e2) (w 0x3c40e680ff0106 0x17e085852d00be 0x17e02f80a50a2d 0x28602f80a10a1d)))) (q (q (q (w 0x28407d802d0a59 0xb6078805f0a1e 0x13f202fc5970a59 0x14b2016c02d0812) (w 0xdba050c51701ee 0x286050851701e6 0x5aa052c2b30aa5 0x6c03c40f38132)) (q (w 0x34c0ee407981e2 0x5da069c0a101e2 0xa9429581dd01a2 0x85c29b81e3058e) (w 0x14e4078852d05ae 0x1b40508255005a 0x7140b5406d8b2e 0x2842f4806f01eb))) (q (q (w 0x1e4036807101e6 0x4e2037c0a101e2 0x28409980150432 0x76a00ac0f103ba) (w 0x14ac17e80c30442 0x54005803905e6 0x35406784d90a6e 0x9e40ee82d70376)) (q (w 0x14e404d80950af6 0x14b40378069005a 0x5607880a10b2e 0x2d401a80870d21) (w 0x3c4036801509d6 0x4a200ac06f0142 0x284078807b01ea 0x104117817880d3))))) (q (q (q (q (w 0xb5c016853901e2 0x6ec06b82f10a56 0x14b4034806703ba 0x2c04580870b2e) (w 0x2d400980150142 0xa5a033c06f01e2 0xd405580db01c6 0x2402180590072)) (q (w 0x3c405a801300ce 0x1ea009c06f0142 0x4c00a80f101a6 0x284009809902d6) (w 0x4cc27980e08027 0x3c40d281a902d6 0x1a3402280b30142 0x282009c0130142))) (q (q (w 0x5600980210266 0x5407880af0105 0x3c407140218026 0xac432980968073) (w 0x29416c404383c6 0x28406c808f0086 0x3fc01c82c301e2 0x165c00a80f10a5a)) (q (w 0x8e01080130046 0x8c022868d0aa5 0x8601080a101e2 0x264058816b03b9) (w 0x772011c0a101e2 0x11403580398d1a 0x54011802101c2 0x4e05080f10026)))) (q (q (q (w 0x4c27e80fd00bd 0x5607883428027 0x14ac019830100b9 0x14bc121853104ea) (w 0xd6c1ac827b0576 0x60424f84a7095a 0x4c287802d0a72 0xa941568255007e)) (q (w 0x14a4138852704ee 0x120200ac015057e 0x20c097853306ca 0x11406b811b04a6) (w 0x55c26d816b00f6 0x86c1698211043a 0x5418e82ab0bd2 0x13f200ac0a101e2))) (q (q (w 0x4c287801501f2 0x5407d852c802b 0x143a00ac0130a1e 0x14b2010c01301f6) (w 0x14b2011c021007e 0x11c1ac40218042 0xafc04b852904fe 0x65c0c880210046)) (q (w 0x3c405081c50106 0x4e00a80130a1e 0x56009835b048d 0x41c1ad81190751) (w 0xafc00a852b0026 0x8613e852a802b 0x52011c1cd03f9 0x5b404840158b2e)))))) (q (q (q (q (q (w 0xce0e88184805b 0xb60e583b10059 0x79a021c51301d9 0x6bc17d82690112) (w 0x96c09a8532808b 0x14b4160814d04aa 0x149c1a782bf072e 0x17c40f281f90402)) (q (w 0x1140428013057a 0x64a023c26b043e 0x2dc023809f0026 0x25a023c08505e2) (w 0x21c04682bd0aee 0xbc401e80470016 0x52a01ec08504d6 0xafc29682f70026))) (q (q (w 0x1674075403d807a 0xc25080530102 0x2a424784b90d06 0xf40da4047814e) (w 0x95c0234059847a 0x4c29b81b3064e 0x163c01e852905c6 0xa842a440478302)) (q (w 0x14a40098047019a 0x6042c784a7007a 0x164297835b05ae 0xf42424047807a) (w 0xd6c023805e80b3 0x2e402b4047807a 0x14b402ec0150a2e 0x19e2998013095e)))) (q (q (q (w 0x78c086814503b1 0x2740aa806706f2 0x11c0f281eb0a5e 0x392023c03d0a52) (w 0xb0429b819b0cd2 0x19e0b884dd0826 0x18d410f81ab0425 0x140c298852f00ce)) (q (w 0x1ae262815c80d3 0x1374072820d0912 0x5c40d9823b0606 0x7429b819b0296) (w 0xfc296801306aa 0x7606e85330826 0x1a4036c2550365 0x4c2998503003a))) (q (q (w 0x1b200ec03f0a5a 0x1a601f852d0026 0x1a4207864b0015 0x1940d9826709fa) (w 0xbdc03a81e3054a 0x4c01f852d0296 0xe3c0a1822680cb 0x1b62978295053e)) (q (w 0x14c41d182e300ca 0x12540bc84c70a06 0x8ec18182630972 0x8f400981b30296) (w 0x14c2032c03f0a5a 0x14cc24a83a300da 0x8241be86610972 0x14c4293841303c2))))) (q (q (q (q (w 0x19400e406d81ba 0x8ec293850300da 0xc0c0bc84c70366 0x14b4245852b0296) (w 0x9ea00ec013007e 0x196294852f06b6 0x1a40328175004d 0x96c29982d70582)) (q (w 0x6cc00e825d09fa 0x7601f852d0026 0x152c04982830519 0x198c06e82030a5e) (w 0x8f412d82590a66 0xfc29680750196 0x14e416085290476 0x740d38538804f))) (q (q (w 0x3741be83d880cb 0x140c118852a80db 0xbdc032806d00df 0xb5c28782c10a52) (w 0x7401385270a72 0x52c0d98171094a 0x196009803f0a5a 0x143c160806f0a51)) (q (w 0x74013852705ae 0x52c0d98171094a 0x1b6009803f0a5a 0x6e2037c2e3040d) (w 0xf4a03cc2830546 0x1e41468489050a 0x32c131806d052a 0x6cc0a5823b00ea)))) (q (q (q (w 0x135401f852d0026 0xb04294840102e2 0x7a2036c065003a 0x1e4146807b841a) (w 0x14cc331806f052a 0x149c032852f00da 0x14a400e8539004e 0x1a403a80cb0582)) (q (w 0x4c0d9814b0476 0x1304252803f0a5a 0xa4c1b6401d82e2 0x2ec1ea80e5030e) (w 0x1e403d828d0336 0x1d4065852f052a 0x4c0d9814b0476 0x130426e803f0a5a))) (q (q (w 0x5e42d1817109aa 0x68a013c5310a6e 0x13140ae8557031a 0x834095848908ee) (w 0xc0c0cd80bb01ca 0x14dc11d803f0a5a 0x14a414281ee80cb 0xb8c1aa852708c6)) (q (w 0xfec0cd806a80db 0x4c400c406b8a6e 0x57200cc65906ce 0x1be15182a10986) (w 0xa3425c845f00d9 0x8ec00c852900de 0x6cc03484dd094a 0x198c06e814b02e2)))))))) (q (q (q (q (q (q (q (w 0x32c00983550826 0x149c01f852d00ea 0x1374035406d8772 0x1b429c814b02e2) (w 0x14b400983550772 0xb6a035c537007e 0x37432c8065015a 0x39428183690a62)) (q (w 0xd54245819b0a56 0x4c0d9814b0a4e 0x5c426e803f0a5a 0x49a032c01d0a6e) (w 0x99c27e82db0202 0xbdc29c80750366 0x14b429985370296 0xbe2036c013007e))) (q (q (w 0x14ac05180c10876 0x12c281813b01d6 0x94428780dd00fa 0x7ec2b5838b0592) (w 0x1164131806500da 0x6040d98069003a 0xfc29680130296 0x14aa036c5330a4e)) (q (w 0x46c03081cf01de 0x13f400c81730a52 0x99410580dd0066 0x14e403586630412) (w 0x74032806d094a 0x4c29381710366 0x6601f852d00ea 0x49c082832d09f9)))) (q (q (q (w 0x11640a582f700ea 0x14e400e85370302 0x14ac01f852d0916 0xa840dc40338026) (w 0xa54033828d0546 0x14cc29380190a06 0x13f4133825d04ca 0x1d40658041020a)) (q (w 0x74034803305c6 0x14b40a581b30476 0x102030c013007e 0x140c0134041803a) (w 0x13f412e85270032 0x14a416d80410202 0xcc171807500c2 0xfc29680130366))) (q (q (w 0x31c0054019803a 0x4f4296401d818a 0x14b2013c0130a4e 0xb42b6403383ae) (w 0xbcc34580c8805b 0x18607b828a8083 0x17240f8821704a1 0x14b416284fc80cb)) (q (w 0x85c12640678a66 0xbcc17a82a70cda 0x1ae116820e80d3 0x14a416a835b0085) (w 0xc3c009804b04fe 0x8b417a806b0d26 0x1a4c18785df0bd6 0x9540194043845a))))) (q (q (q (q (w 0x8b417982f70496 0xa3c33680130086 0x48a019c22d05ea 0x7942948181094e) (w 0xbcc13f803305d6 0x1452019c22d05ea 0xcc01a822d0cb6 0x116411984fc8087)) (q (w 0x134173806b8302 0x31c05b822d0792 0x12026c033006a 0xcc021834f008a) (w 0x125c1d28226800b 0x6ac00186a70502 0x29c14a85310a66 0x10aa001c179098e))) (q (q (w 0x14e41d081bb00ca 0x6ac0a986a7036e 0x31c05b82950a62 0x131c0b08449006a) (w 0x14a4021803302f2 0x1164075800d0006 0x8f400281810326 0x13405b802905c6)) (q (w 0xe00980330086 0xc05b853d00d5 0x160098033006a 0x1408685e90a19) (w 0x8b41028035049e 0x1600180330076 0x4fc0d585c30451 0x2dc00485cb0b92)))) (q (q (q (w 0x8b400184df0ac6 0xe0198005006a 0x145c29c81c10451 0x2dc00180058356) (w 0xe2818033018e 0x26001841b0015 0x452006c2410575 0x55c0ad84cf06ae)) (q (w 0x2600b80088053 0x5e0f582490301 0x93a019c3af0a3d 0x2dc06f40358af6) (w 0x4ec253800c8077 0x5a006c1b30302 0xa2402980eb0056 0x127411b82590a92))) (q (q (w 0x6cc054857d094a 0x5840b881830296 0x145a00bc1eb04f6 0xae295852d00c2) (w 0x10e297818f0a6d 0x14aa026c0470a4d 0x11ca029c51700c2 0x1fc030c17d0692)) (q (w 0x403b40658312 0xee01d81928003 0xbdc0d882b705e1 0x2dc1f38415024a) (w 0x1be00a852c80db 0x1d62bd85a903c5 0x4b417b82550011 0x2f422e4009819a)))))) (q (q (q (q (q (w 0x87c27a4077817e 0x60422c80e880f3 0x91405b831280f7 0x174293407d8326) (w 0x149c288805680bb 0xe8434180248103 0x6c1e580570356 0x6cc0bc8255098e)) (q (w 0x11c0548531004e 0x149c02e852d06aa 0x20400c803d0a52 0x149c02e852d001a) (w 0x20400c803d0a52 0x7bc10481e2801b 0xbc4249827f021a 0x6e11e80b70d06))) (q (q (w 0x23423882910a71 0x6740f182f10a2e 0x94400581f3021e 0x6c075804b03fe) (w 0x6cc066825505ee 0x11640ab84b506aa 0x17c0018181094e 0x73414e868e8037)) (q (w 0x122c12a853904a2 0x6400680530366 0x17c295827d0096 0x2a400c800d0036) (w 0x200dc52906b6 0x11e429585310096 0x27c00d803d005e 0x600c800d06aa)))) (q (q (q (w 0x2e428b803b00dd 0x3629481930a22 0xf400dc2470a55 0x600c8001001a) (w 0x40c29c81cd0105 0x9629580530916 0x1c432a80d10071 0x4c000401f803e)) (q (w 0x6ac1e085388003 0xbe14a85310a66 0x15ec03982150499 0x13a418a85c90096) (w 0x13f402485170082 0xe540b383a1043e 0x14bc14a8533053e 0x11b40c084590282))) (q (q (w 0xbc0bc84c702c2 0x1a201cc0030002 0x27c1ad804b0062 0x10412f84e90b92) (w 0x13f402481090a2e 0xe540b383a1043e 0xa542968533053e 0x60422c81410a5e)) (q (w 0x5e4263816108da 0xe40018001005e 0x12428b40318a62 0x89414f84e90742) (w 0x116401881410a5e 0x4298802f0302 0x70c21f84828063 0x154028807f02f6))))) (q (q (q (q (w 0x91c2438007028e 0x1444010829f0196 0x504297802b0a56 0x400981610892) (w 0xbc20980130062 0x7d2017c5310002 0x43c136800b0cce 0xe00182f507da)) (q (w 0x64c02d801f06b5 0x41400180b7003a 0x2c1ce80048017 0xe4c014821f02c6) (w 0x9c29c83a3078a 0x5e4263802f008a 0x14cc0b384fd0a5e 0x58423685310282))) (q (q (w 0x5fa002c001069e 0x14dc13781d5021e 0x142098011031e 0xbc297852d0a66) (w 0xbca002c001069e 0x2e18c80490736 0x1a002c0130009 0x84123829900ca)) (q (w 0xbc29885110a56 0x14ca002c013000a 0xbdc03340118086 0xe115800305e6) (w 0xc293804d0445 0x144428b8157096a 0xd2001c0b70172 0x14dc27e804b05a2)))) (q (q (q (w 0x1164004823301d6 0x55c0c0822b096a 0xf4023835b0a4e 0x73414e80748013) (w 0x149c02586070a72 0x15c015827d0916 0x4200ec52b0a5a 0x122c17b85390046)) (q (w 0x24295802b0296 0x1429680190006 0x6400181930002 0x181a001c013000a) (w 0x16f408b822508ea 0x89c14d8538800b 0x1a0c28b84970016 0x2e406180bf0a22))) (q (q (w 0x8e40ab84b5016e 0x131c0a0852f053e 0x149a008c00102f2 0x4402b806b009e) (w 0x130423680050242 0x5c40b082810742 0x14bc0a08295053e 0x9840d940058002)) (q (w 0x7b40c581370606 0x2a403b844d037a 0xf0c09d85bd02ca 0x139429784fd0c0e) (w 0x460b0846d02ae 0x4440df817d03d9 0x47c237847302d2 0xf0c2de844d087e))))))) (q (q (q (q (w 0x2fc29780e70152 0x11b401e8529017a 0x131c005853902c2 0x2e428b800102f2) (w 0x342888141016e 0x2c29c801100c6 0xf42948179098e 0x2dc05c85110a2e)) (q (w 0x140a080010772 0x62403080ea8017 0x1c0c9845900fe 0x2c003c1810532) (w 0x160018531000a 0xe62005c0df0a51 0x1a0c1d0800f00f2 0x14a2006c29b00da))) (q (q (w 0x3429b82c1002e 0x144401b85270446 0x14e40ab84e5096a 0x60424f8149005a) (w 0x36297817109aa 0x9cc295814f049d 0x149c27e804b006e 0x3402b823301d6)) (q (w 0x60429c8459095a 0x132006c149005a 0x144401e800b0a06 0x4001800d016e) (w 0xf400e400b800a 0x140008003001a 0x5d4019400f8016 0x8cc01284fd0d1a)))) (q (q (w 0x1164293835b0012 0x3c0c080570326 0x4002800d0016 0x6009852d0006) (w 0x2e40c9400380b2 0x400180150a2e 0x178c1ad40038032 0x6c000809f0b2e)) (q (w 0x13404040038006 0x2002c0030032 0xc002807b00fa 0x5400040038026) (w 0xfc05c8006800b 0xc00085310a2e 0x13000a 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2208169 : (runProg 5 (evenMask 217) (s2208169,get4 s2208169 0) p2208169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h27 h55 h59 h61 h95 h96 h97 h102 h108 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u23 := (R (R (R Z4017 u27 27) u87 87) u91 91)
  have u29 := (R (R (R Z4034 u27 27) u91 91) u93 93)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have good : Claims4 f s2208169 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1792,Z3071,(R u1 Z9 1)⟩,⟨(R u1 Z421 1),Z2065,Z3596,(R u1 Z421 1)⟩,⟨Z814,Z2337,Z3908,Z814⟩,⟨(R (R (R Z1283 u81 81) u91 91) u93 93),Z2690,(R (R (R Z1283 u81 81) u91 91) u93 93),(R (R (R Z1283 u81 81) u91 91) u93 93)⟩⟩,⟨⟨Z184,Z1854,Z3222,Z184⟩,⟨(R u15 Z513 15),(R u34 Z2122 34),Z3697,(R u15 Z513 15)⟩,⟨(R u23 Z936 23),Z2374,Z3956,(R u23 Z936 23)⟩,⟨Z1410,Z2753,Z1410,Z1410⟩⟩,⟨⟨Z247,Z1965,Z3327,Z247⟩,⟨(R u15 Z633 15),(R u108 Z2252 108),Z3787,(R u15 Z633 15)⟩,⟨(R u29 (R u23 Z1038 23) 29),Z2476,Z4112,(R u29 (R u23 Z1038 23) 29)⟩,⟨(R u29 Z1510 29),Z2898,(R u29 Z1510 29),(R u29 Z1510 29)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z2026,Z3495,(R (R Z351 u79 79) u87 87)⟩,⟨Z723,(R u108 Z2275 108),Z3866,Z723⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R Z2641 u119 119) u123 123),(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R (R u23 Z1155 23) u31 31) u55 55)⟩,⟨(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1799,(R u108 Z3111 108),(R u65 Z28 65)⟩,⟨(R u65 Z446 65),Z2080,Z3635,(R u65 Z446 65)⟩,⟨(R u96 Z820 96),Z2344,Z3916,(R u96 Z820 96)⟩,⟨(R u18 Z1293 18),(R Z2697 u114 114),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨Z194,(R Z1877 u33 33),(R (R Z3226 u125 125) u128 128),Z194⟩,⟨(R u15 Z530 15),(R u98 Z2151 98),Z3735,(R u15 Z530 15)⟩,⟨(R u18 Z971 18),(R u63 Z2390 63),(R (R Z4039 u27 27) u91 91),(R u18 Z971 18)⟩,⟨(R u96 Z1437 96),Z2767,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),(R Z1984 u55 55),Z3339,(R (R Z298 u66 66) u102 102)⟩,⟨(R (R Z665 u79 79) u93 93),(R u108 Z2257 108),Z3806,(R (R Z665 u79 79) u93 93)⟩,⟨(R u18 Z1087 18),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4131,(R u18 Z1087 18)⟩,⟨(R u96 Z1540 96),(R (R Z2907 u119 119) u128 128),(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨Z389,Z2042,Z3540,Z389⟩,⟨(R (R u15 Z747 15) u31 31),(R Z2300 u61 61),Z3875,(R (R u15 Z747 15) u31 31)⟩,⟨(R Z1208 u32 32),Z2647,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1754,Z2969,Z1754,Z1754⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u108 (R u98 Z1827 98) 108),(R (R Z3119 u123 123) u128 128),(R u65 Z118 65)⟩,⟨(R u65 Z452 65),Z2096,Z3642,(R u65 Z452 65)⟩,⟨(R u18 Z894 18),Z2358,Z3928,(R u18 Z894 18)⟩,⟨(R u82 Z1316 82),(R (R Z2722 u55 55) u61 61),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1901 u97 97) u102 102),(R u63 Z3266 63),(R u65 Z225 65)⟩,⟨Z605,(R u98 Z2160 98),Z3745,Z605⟩,⟨(R u82 Z1000 82),(R u63 (R u15 Z2398 15) 63),(R (R Z4045 u27 27) u91 91),(R u82 Z1000 82)⟩,⟨(R u29 Z1453 29),Z2794,(R u29 Z1453 29),(R u29 Z1453 29)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),(R (R Z2009 u111 111) u119 119),Z3460,(R u23 (R u15 Z314 15) 23)⟩,⟨Z705,(R u108 Z2265 108),Z3829,Z705⟩,⟨(R u82 Z1113 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4139,(R u82 Z1113 82)⟩,⟨Z1546,Z2912,Z1546,Z1546⟩⟩,⟨⟨Z400,Z2046,Z3553,Z400⟩,⟨Z777,(R (R Z2325 u111 111) u125 125),Z3883,Z777⟩,⟨(R u96 Z1226 96),Z2664,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1777,Z2997,Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1837 98),(R Z3200 u61 61),(R u65 Z128 65)⟩,⟨Z497,(R Z2112 u97 97),Z3680,Z497⟩,⟨(R u82 Z910 82),Z2365,Z3949,(R u82 Z910 82)⟩,⟨(R u82 Z1332 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1911 34),(R u63 Z3272 63),(R u65 Z233 65)⟩,⟨(R u29 (R u15 Z621 15) 29),(R (R Z2193 u44 44) u59 59),Z3762,(R u29 (R u15 Z621 15) 29)⟩,⟨Z1021,(R Z2456 u44 44),(R (R Z4049 u27 27) u91 91),Z1021⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),Z2859,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨Z330,Z2016,Z3465,Z330⟩,⟨Z718,(R u108 Z2270 108),Z3854,Z718⟩,⟨(R u82 Z1120 82),(R (R Z2615 u55 55) u59 59),Z4161,(R u82 Z1120 82)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z2938 u59 59) u61 61),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩⟩,⟨⟨Z404,Z2056,Z3589,Z404⟩,⟨(R u15 Z782 15),Z2330,Z3895,(R u15 Z782 15)⟩,⟨Z1235,Z2679,Z1235,Z1235⟩,⟨Z1781,Z3010,Z1781,Z1781⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1794 u97 97),(R (R Z3092 u44 44) u59 59),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z426 1),Z2067,Z3603,(R u1 Z426 1)⟩,⟨(R u96 Z815 96),Z2341,Z3909,(R u96 Z815 96)⟩,⟨(R (R (R Z1287 u81 81) u91 91) u93 93),Z2691,(R (R (R Z1287 u81 81) u91 91) u93 93),(R (R (R Z1287 u81 81) u91 91) u93 93)⟩⟩,⟨⟨Z185,Z1866,Z3223,Z185⟩,⟨(R u15 Z517 15),(R u34 Z2134 34),Z3703,(R u15 Z517 15)⟩,⟨(R (R Z941 u17 17) u27 27),(R Z2376 u102 102),Z3957,(R (R Z941 u17 17) u27 27)⟩,⟨(R (R Z1415 u27 27) u32 32),Z2755,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩⟩,⟨⟨Z275,(R Z1979 u55 55),Z3328,Z275⟩,⟨(R u29 (R u15 Z634 15) 29),(R u108 Z2253 108),Z3793,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u29 Z1043 29),(R (R Z2485 u111 111) u128 128),Z4113,(R u29 Z1043 29)⟩,⟨(R Z1526 u32 32),Z2901,(R Z1526 u32 32),(R Z1526 u32 32)⟩⟩,⟨⟨Z353,Z2028,Z3496,Z353⟩,⟨(R u15 Z725 15),Z2276,Z3868,(R u15 Z725 15)⟩,⟨Z1182,(R (R Z2642 u119 119) u123 123),Z1182,Z1182⟩,⟨(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),(R (R Z2964 u123 123) u125 125),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u34 Z1800 34),Z3112,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z447 65),(R Z2086 u33 33),Z3637,(R u65 Z447 65)⟩,⟨Z821,Z2345,Z3917,Z821⟩,⟨(R u18 Z1297 18),(R Z2699 u114 114),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1892,(R (R Z3227 u125 125) u128 128),(R u1 Z212 1)⟩,⟨(R (R Z564 u79 79) u91 91),(R u108 (R u98 Z2154 98) 108),Z3738,(R (R Z564 u79 79) u91 91)⟩,⟨(R u18 Z985 18),(R u63 (R u15 Z2392 15) 63),(R (R Z4040 u27 27) u91 91),(R u18 Z985 18)⟩,⟨(R u96 Z1438 96),Z2768,(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨Z300,(R (R Z2005 u111 111) u119 119),Z3341,Z300⟩,⟨Z671,(R u108 Z2258 108),Z3808,Z671⟩,⟨(R u18 Z1094 18),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4132,(R u18 Z1094 18)⟩,⟨(R u96 Z1541 96),(R (R Z2909 u119 119) u128 128),(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨Z391,Z2043,Z3542,Z391⟩,⟨(R (R u15 Z748 15) u31 31),Z2309,Z3880,(R (R u15 Z748 15) u31 31)⟩,⟨(R u96 Z1222 96),Z2652,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1763,(R Z2990 u50 50),Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1828 98),Z3177,(R u65 Z125 65)⟩,⟨Z459,Z2102,Z3651,Z459⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2359,Z3931,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1319 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1903 u97 97) u102 102),(R u63 Z3267 63),(R u65 Z227 65)⟩,⟨(R u108 Z607 108),(R u98 Z2161 98),Z3756,(R u108 Z607 108)⟩,⟨(R u82 Z1008 82),(R u63 (R u15 Z2401 15) 63),(R (R Z4046 u27 27) u91 91),(R u82 Z1008 82)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z2802 u102 102) u114 114),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z2010 u111 111) u119 119),Z3462,(R u15 Z315 15)⟩,⟨Z714,(R u108 Z2266 108),Z3830,Z714⟩,⟨(R u82 Z1114 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4140,(R u82 Z1114 82)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z2933 u59 59) u61 61),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩⟩,⟨⟨Z401,Z2047,Z3560,Z401⟩,⟨(R u15 Z778 15),(R (R Z2326 u111 111) u125 125),Z3884,(R u15 Z778 15)⟩,⟨Z1227,Z2665,Z1227,Z1227⟩,⟨Z1778,Z2998,Z1778,Z1778⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u108 (R u98 Z1839 98) 108),(R Z3201 u61 61),(R u65 Z129 65)⟩,⟨Z498,(R Z2114 u97 97),Z3682,Z498⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2367,Z3950,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1334 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1916 34),Z3317,(R u65 Z237 65)⟩,⟨(R u15 Z622 15),(R (R Z2195 u44 44) u59 59),Z3763,(R u15 Z622 15)⟩,⟨Z1023,(R Z2458 u44 44),Z4104,Z1023⟩,⟨Z1500,(R Z2881 u55 55),Z1500,Z1500⟩⟩,⟨⟨Z333,Z2019,Z3467,Z333⟩,⟨Z719,(R u108 Z2272 108),Z3858,Z719⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R Z2616 u55 55) u59 59),Z4163,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨(R u96 Z1643 96),Z2947,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨Z405,Z2057,Z3591,Z405⟩,⟨(R u15 Z784 15),Z2331,Z3896,(R u15 Z784 15)⟩,⟨(R u29 Z1242 29),Z2680,(R u29 Z1242 29),(R u29 Z1242 29)⟩,⟨Z1789,(R Z3013 u114 114),Z1789,Z1789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1795 u97 97),(R (R Z3094 u44 44) u59 59),(R u65 Z24 65)⟩,⟨(R u65 Z441 65),Z2076,Z3613,(R u65 Z441 65)⟩,⟨(R u96 Z817 96),Z2342,Z3913,(R u96 Z817 96)⟩,⟨Z1288,Z2692,Z1288,Z1288⟩⟩,⟨⟨Z186,Z1867,(R (R Z3224 u125 125) u128 128),Z186⟩,⟨(R u15 Z519 15),(R u108 (R u98 Z2145 98) 108),Z3719,(R u15 Z519 15)⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),(R Z2377 u102 102),Z3959,(R (R (R Z964 u81 81) u87 87) u91 91)⟩,⟨(R u96 Z1432 96),Z2756,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z287,(R Z1982 u55 55),Z3335,Z287⟩,⟨Z651,(R u108 Z2254 108),Z3799,Z651⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),Z2488,Z4124,(R (R (R Z1070 u81 81) u87 87) u93 93)⟩,⟨(R u96 Z1538 96),Z2904,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨Z377,Z2029,Z3500,Z377⟩,⟨(R u15 Z726 15),Z2283,Z3873,(R u15 Z726 15)⟩,⟨(R u23 Z1185 23),(R (R Z2645 u119 119) u123 123),(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨Z1746,Z2965,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u34 Z1811 34),(R u108 Z3113 108),(R u1 Z99 1)⟩,⟨(R u65 Z449 65),(R Z2089 u33 33),Z3639,(R u65 Z449 65)⟩,⟨(R u96 Z822 96),Z2354,Z3918,(R u96 Z822 96)⟩,⟨(R u18 Z1299 18),Z2700,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1893,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u1 Z213 1)⟩,⟨Z565,(R u108 (R u98 Z2157 98) 108),Z3739,Z565⟩,⟨(R u82 Z997 82),(R u63 Z2394 63),(R (R Z4041 u27 27) u91 91),(R u82 Z997 82)⟩,⟨(R u96 Z1439 96),Z2781,(R u96 Z1439 96),(R u96 Z1439 96)⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),(R Z2006 u111 111),Z3397,(R u23 (R u15 Z308 15) 23)⟩,⟨Z694,(R u108 Z2261 108),Z3823,Z694⟩,⟨(R u82 Z1107 82),Z2525,Z4136,(R u82 Z1107 82)⟩,⟨(R u96 Z1542 96),(R (R Z2910 u119 119) u128 128),(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨Z395,Z2044,Z3543,Z395⟩,⟨(R (R u15 Z749 15) u31 31),(R (R Z2323 u111 111) u125 125),Z3881,(R (R u15 Z749 15) u31 31)⟩,⟨(R u96 Z1223 96),Z2655,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1764,(R Z2991 u50 50),Z1764,Z1764⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1829 98),(R Z3198 u61 61),(R u65 Z126 65)⟩,⟨Z486,Z2106,Z3661,Z486⟩,⟨(R u82 Z906 82),Z2361,Z3936,(R u82 Z906 82)⟩,⟨(R u82 Z1323 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1906 34),(R u63 Z3269 63),(R u65 Z231 65)⟩,⟨Z612,Z2170,Z3758,Z612⟩,⟨(R u82 Z1009 82),(R u63 (R u15 Z2402 15) 63),(R (R Z4047 u27 27) u91 91),(R u82 Z1009 82)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z2804 u102 102) u114 114),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),Z2011,Z3463,(R u23 (R u15 Z317 15) 23)⟩,⟨Z716,(R u108 Z2267 108),Z3837,Z716⟩,⟨(R u82 Z1115 82),Z2594,Z4158,(R u82 Z1115 82)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z2934 u59 59) u61 61),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩⟩,⟨⟨Z402,Z2054,Z3582,Z402⟩,⟨(R u15 Z779 15),(R (R Z2328 u111 111) u125 125),Z3885,(R u15 Z779 15)⟩,⟨(R u96 Z1228 96),(R Z2670 u50 50),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1779,Z3003,Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u108 (R u98 Z1840 98) 108),Z3220,(R u65 Z130 65)⟩,⟨Z504,(R Z2115 u97 97),Z3684,Z504⟩,⟨Z917,Z2368,Z3951,Z917⟩,⟨Z1337,(R (R Z2750 u119 119) u125 125),Z1337,Z1337⟩⟩,⟨⟨(R u65 Z238 65),Z1958,Z3318,(R u65 Z238 65)⟩,⟨(R u29 (R u15 Z630 15) 29),(R (R Z2222 u111 111) u123 123),Z3773,(R u29 (R u15 Z630 15) 29)⟩,⟨(R u29 Z1032 29),Z2459,Z4105,(R u29 Z1032 29)⟩,⟨(R u29 Z1507 29),(R Z2883 u55 55),(R u29 Z1507 29),(R u29 Z1507 29)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z2020,Z3488,(R (R Z347 u79 79) u87 87)⟩,⟨Z720,(R u108 Z2273 108),Z3860,Z720⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2623,Z4164,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z2959 u123 123) u125 125),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩⟩,⟨⟨Z406,(R Z2058 u102 102),Z3594,Z406⟩,⟨(R u15 Z786 15),Z2332,(R (R Z3901 u27 27) u91 91),(R u15 Z786 15)⟩,⟨(R (R Z1259 u17 17) u27 27),Z2681,(R (R Z1259 u17 17) u27 27),(R (R Z1259 u17 17) u27 27)⟩,⟨Z1790,(R Z3015 u114 114),Z1790,Z1790⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1796 u97 97),(R (R Z3096 u44 44) u59 59),(R u65 Z25 65)⟩,⟨(R u65 Z443 65),Z2077,Z3632,(R u65 Z443 65)⟩,⟨(R u96 Z819 96),Z2343,Z3914,(R u96 Z819 96)⟩,⟨(R u18 Z1290 18),(R Z2696 u114 114),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1874 u33 33),(R (R Z3225 u125 125) u128 128),(R Z191 u66 66)⟩,⟨(R u15 Z525 15),(R u98 Z2148 98),Z3722,(R u15 Z525 15)⟩,⟨(R (R (R Z969 u81 81) u87 87) u91 91),(R u63 Z2385 63),(R (R Z4038 u27 27) u91 91),(R (R (R Z969 u81 81) u87 87) u91 91)⟩,⟨(R u96 Z1433 96),Z2762,(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),(R Z1983 u55 55),Z3337,(R (R Z296 u66 66) u102 102)⟩,⟨Z653,(R u108 Z2255 108),Z3803,Z653⟩,⟨(R u18 Z1083 18),Z2499,Z4129,(R u18 Z1083 18)⟩,⟨(R u96 Z1539 96),(R (R Z2906 u119 119) u128 128),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨Z382,Z2031,Z3538,Z382⟩,⟨(R u15 Z735 15),(R Z2299 u61 61),Z3874,(R u15 Z735 15)⟩,⟨(R u23 Z1192 23),(R (R Z2646 u119 119) u123 123),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨Z1751,Z2966,Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1826 98),(R u108 Z3117 108),(R u1 Z103 1)⟩,⟨(R u65 Z450 65),Z2091,Z3641,(R u65 Z450 65)⟩,⟨(R u96 Z823 96),Z2356,(R (R Z3923 u27 27) u91 91),(R u96 Z823 96)⟩,⟨(R u18 Z1303 18),(R (R Z2721 u55 55) u61 61),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1898,(R u63 Z3265 63),(R u65 Z221 65)⟩,⟨Z599,(R u108 (R u98 Z2158 98) 108),Z3741,Z599⟩,⟨(R u82 Z998 82),(R u63 Z2396 63),(R (R Z4044 u27 27) u91 91),(R u82 Z998 82)⟩,⟨(R Z1444 u91 91),Z2783,(R Z1444 u91 91),(R Z1444 u91 91)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z2008 u111 111) u119 119),Z3452,(R u15 Z309 15)⟩,⟨Z703,(R u108 Z2262 108),Z3826,Z703⟩,⟨(R u82 Z1109 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4137,(R u82 Z1109 82)⟩,⟨Z1545,(R Z2911 u128 128),Z1545,Z1545⟩⟩,⟨⟨Z399,Z2045,Z3545,Z399⟩,⟨(R (R u15 Z750 15) u31 31),(R Z2324 u111 111),Z3882,(R (R u15 Z750 15) u31 31)⟩,⟨(R u96 Z1225 96),Z2656,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R Z1769 u33 33),Z2992,(R Z1769 u33 33),(R Z1769 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u108 (R u98 Z1836 98) 108),(R Z3199 u61 61),(R u65 Z127 65)⟩,⟨Z491,Z2109,Z3670,Z491⟩,⟨(R u82 Z907 82),Z2362,(R (R Z3944 u27 27) u91 91),(R u82 Z907 82)⟩,⟨(R u82 Z1329 82),Z2732,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1910 34),(R u63 Z3270 63),(R u65 Z232 65)⟩,⟨Z618,(R (R Z2191 u44 44) u59 59),Z3759,Z618⟩,⟨(R u82 Z1010 82),Z2435,(R (R Z4048 u27 27) u91 91),(R u82 Z1010 82)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2805 u102 102) u114 114),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),Z2013,Z3464,(R u23 (R u15 Z320 15) 23)⟩,⟨Z717,(R u108 Z2269 108),Z3848,Z717⟩,⟨(R u82 Z1119 82),Z2598,Z4160,(R u82 Z1119 82)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z2935 u59 59) u61 61),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩⟩,⟨⟨Z403,Z2055,Z3586,Z403⟩,⟨(R u15 Z781 15),Z2329,Z3886,(R u15 Z781 15)⟩,⟨(R Z1231 u87 87),Z2678,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z1780,Z3004,Z1780,Z1780⟩⟩⟩,⟨⟨⟨Z172,Z1852,Z3221,Z172⟩,⟨Z512,Z2117,Z3686,Z512⟩,⟨(R u23 Z924 23),Z2371,Z3952,(R u23 Z924 23)⟩,⟨Z1394,(R (R Z2752 u119 119) u125 125),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z239 65),Z1959,Z3325,(R u65 Z239 65)⟩,⟨(R u29 (R u15 Z632 15) 29),(R u108 Z2250 108),Z3774,(R u29 (R u15 Z632 15) 29)⟩,⟨(R u29 (R u23 Z1037 23) 29),(R Z2460 u44 44),Z4110,(R u29 (R u23 Z1037 23) 29)⟩,⟨(R u29 Z1509 29),(R Z2884 u55 55),(R u29 Z1509 29),(R u29 Z1509 29)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z2025,Z3489,(R (R Z350 u79 79) u87 87)⟩,⟨Z721,(R u108 Z2274 108),Z3861,Z721⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2630,Z4167,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2960 u123 123) u125 125),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u1 Z420 1),Z2064,Z3595,(R u1 Z420 1)⟩,⟨Z790,Z2333,Z3906,Z790⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z2682,(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R (R Z1282 u81 81) u91 91) u93 93)⟩,⟨Z1791,(R Z3017 u114 114),Z1791,Z1791⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2208169 ok2208169)
