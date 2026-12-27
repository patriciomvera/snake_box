import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2576202 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 85771570872336) (lf 155659) (lf 155659)) (lf 35736342732825) (lf 102816351084699) (lf 1892455)) (node (node (lf 112711552966797) (lf 15369224222) (lf 112711552966797) (lf 112711552966797)) (lf 127005338443943) (lf 5839069255) (lf 64329148424243)) (node (node (lf 86321931657363) (lf 13087752250) (lf 86321931657363) (lf 86321931657363)) (lf 1433647) (lf 132505178579089) (lf 3326211)) (node (node (lf 102814874558611) (lf 16242221170) (lf 102814874558611) (lf 102814874558611)) (lf 7852204085) (lf 123709622509721) (lf 3293509))) (node (node (node (lf 1543626759) (lf 136349106503696) (lf 1543626759) (lf 1543626759)) (lf 106113677910161) (lf 106115557187765) (lf 136905372803303)) (node (node (lf 96217938927759) (lf 1597603) (lf 96217938927759) (lf 96217938927759)) (lf 7046897705) (lf 15638077641) (lf 68727597867061)) (node (node (lf 47832446984211) (lf 15369502784) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622121) (lf 14295916691) (lf 3326235)) (node (node (lf 51129237069837) (lf 16107143280) (lf 51129237069837) (lf 51129237069837)) (lf 1396146674501828646) (lf 14765670602) (lf 3473751))) (node (node (node (lf 92918464454791) (lf 131951596797976) (lf 92918464454791) (lf 92918464454791)) (lf 352291) (lf 11806208974138999439392) (lf 129758144512202)) (node (node (lf 114909770817679) (lf 1335420) (lf 114909770817679) (lf 114909770817679)) (lf 102816082665643) (lf 5436448781) (lf 1761463)) (node (node (lf 118208171532423) (lf 15705071722) (lf 118208171532423) (lf 118208171532423)) (lf 132504104607919) (lf 14832804051) (lf 3326247)) (node (lf 8117288054694580748428) (lf 31339772715033) (lf 123709890863261) (lf 3457383))) (node (node (node (lf 5033517067) (lf 128653330300956) (lf 5033517067) (lf 5033517067)) (lf 1876137) (lf 1663171) (lf 1657386792527921232)) (node (node (lf 5570224147) (lf 102266795671606) (lf 5570224147) (lf 5570224147)) (lf 4094042157) (lf 183623408467982) (lf 876603)) (node (node (lf 6789122479188201341064) (lf 136353804124246) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 102816619602099) (lf 53332287348821) (lf 3473719)) (node (lf 87971601793174) (lf 106115288604825) (lf 1013430876934635680) (lf 3342709)))) (node (node (node (node (lf 1335431) (lf 100065222246416) (lf 1335431) (lf 1335431)) (lf 53330676293661) (lf 103366643761306) (lf 1612345848116068390)) (node (node (lf 25840603766799) (lf 133051511095326) (lf 25840603766799) (lf 25840603766799)) (lf 127005338427527) (lf 1035937878814244998) (lf 16443662563)) (node (node (lf 954862087250813074) (lf 15369453626) (lf 954862087250813074) (lf 954862087250813074)) (lf 1360112928808026126) (lf 132506252353681) (lf 3514795)) (node (node (lf 12550643867) (lf 1876092) (lf 12550643867) (lf 12550643867)) (lf 12685058227) (lf 123709622493337) (lf 3342667))) (node (node (node (lf 9597689991) (lf 10939990040) (lf 9597689991) (lf 9597689991)) (lf 106113677893785) (lf 103916399599773) (lf 136905372803241)) (node (node (lf 783705509597364358) (lf 15033720928) (lf 783705509597364358) (lf 783705509597364358)) (lf 11342766217) (lf 15638012041) (lf 1117027414004498644)) (node (node (lf 47832446984199) (lf 133053792796736) (lf 47832446984199) (lf 47832446984199)) (lf 62125695688721) (lf 8929188018558074372242) (lf 3440927)) (node (lf 121506840682651) (lf 101717107957911) (lf 1810525) (lf 3375457))) (node (node (node (lf 92919001391241) (lf 86871887822876) (lf 92919001391241) (lf 92919001391241)) (lf 1400995) (lf 106115288670369) (lf 129207784521898)) (node (node (lf 114910844690577) (lf 11677491246) (lf 114910844690577) (lf 114910844690577)) (lf 102816082649227) (lf 14832738507) (lf 66528305946681)) (node (node (lf 1253401) (lf 16241942642) (lf 1253401) (lf 1253401)) (lf 132503030833297) (lf 16443482325) (lf 3326251)) (node (lf 1302559) (lf 66524816023605) (lf 1585320401323098192) (lf 3309929))) (node (node (node (lf 11476787339) (lf 10469998620) (lf 11476787339) (lf 11476787339)) (lf 1026919682631073954) (lf 11953940565911115726914) (lf 132507057856689)) (node (node (lf 10134659219) (lf 117659958689846) (lf 10134659219) (lf 10134659219)) (lf 7315234829) (lf 5436448785) (lf 8389566525)) (node (node (lf 7969822190145161576584) (lf 126458870415456) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 133603213631667) (lf 66526963769431) (lf 3350935)) (node (lf 1318945) (lf 9150449853405433594024) (lf 8634112179769926238370) (lf 3449251)))) (node (node (node (node (lf 1597579) (lf 13087408144) (lf 1597579) (lf 1597579)) (lf 53330676293649) (lf 68723839311931) (lf 15503777959)) (node (node (lf 3154239499) (lf 11678277678) (lf 3154239499) (lf 3154239499)) (lf 1384489) (lf 5973352521) (lf 16309313715)) (node (node (lf 30238247673875) (lf 133053390143546) (lf 30238247673875) (lf 30238247673875)) (lf 96768768688294) (lf 1080987069898653840) (lf 3211529)) (node (node (lf 10671579275) (lf 136354877866086) (lf 10671579275) (lf 10671579275)) (lf 12416622741) (lf 136904298930329) (lf 3490127))) (node (node (node (lf 11208351879) (lf 105563317338136) (lf 11208351879) (lf 11208351879)) (lf 123708011454621) (lf 864795044787683500) (lf 1925227)) (node (node (lf 82209907429036952849072140) (lf 15704809578) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15637815465) (lf 15772262603) (lf 2040039)) (node (node (lf 87421443301511) (lf 14362894422) (lf 87421443301511) (lf 87421443301511)) (lf 62126769446929) (lf 7852433491) (lf 3178789)) (node (lf 103914386186381) (lf 828762948696850582) (lf 53332555702301) (lf 3514795))) (node (node (node (lf 900812294652502150) (lf 102265050841116) (lf 900812294652502150) (lf 900812294652502150)) (lf 434221) (lf 106115489988768) (lf 110016824868412175078228012)) (node (node (lf 7674638256168252850316) (lf 11677769774) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 6862972516324592599178) (lf 15906513101) (lf 1693419988130136120)) (node (node (lf 84122774184073) (lf 1597564) (lf 84122774184073) (lf 84122774184073)) (lf 132504104607889) (lf 1540279456911474758) (lf 3506479)) (node (lf 1288047087694594070) (lf 106115288719541) (lf 12986944727638820388896) (lf 3375473))) (node (node (node (lf 13624500363) (lf 100066161770526) (lf 13624500363) (lf 13624500363)) (lf 30239724199943) (lf 1679561) (lf 1085497268139327664)) (node (node (lf 12013723795) (lf 126456051843126) (lf 12013723795) (lf 12013723795)) (lf 15906218155) (lf 7584096337) (lf 68726792364093)) (node (node (lf 17044376608779) (lf 136354475212896) (lf 17044376608779) (lf 17044376608779)) (lf 8929061900174174208146) (lf 66526963769429) (lf 3473729)) (node (lf 53328528793629) (lf 4094124075) (lf 827491) (lf 3162491)))) (node (node (node (node (lf 1105927) (lf 126453501706256) (lf 1105927) (lf 1105927)) (lf 123705863954589) (lf 35738221912093) (lf 66527500755017)) (node (node (lf 87420906365067) (lf 12483584058) (lf 87420906365067) (lf 87420906365067)) (lf 3825606697) (lf 7047028745) (lf 2007157)) (node (node (lf 30238247673863) (lf 13087801408) (lf 30238247673863) (lf 30238247673863)) (lf 1450033) (lf 47834460741651) (lf 3490073)) (node (node (lf 6862900449933387776138) (lf 136355146301546) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 9002857885867424759956) (lf 14832787659) (lf 3293523))) (node (node (node (lf 13356032135) (lf 123155503644696) (lf 13356032135) (lf 13356032135)) (lf 123708011454609) (lf 1441187618913452080) (lf 130307900334283)) (node (node (lf 114908697059469) (lf 16241680498) (lf 114908697059469) (lf 114908697059469)) (lf 8560118009301034123400) (lf 5436448843) (lf 1990871)) (node (node (lf 118207768879239) (lf 1876163) (lf 118207768879239) (lf 118207768879239)) (lf 106114751783081) (lf 7852499029) (lf 3309861)) (node (lf 121506572181645) (lf 66524279136309) (lf 15101304989) (lf 3309923))) (node (node (node (lf 2885804043) (lf 117658213859356) (lf 2885804043) (lf 2885804043)) (lf 1417379) (lf 614467) (lf 1067481769849749676)) (node (node (lf 1812111379) (lf 131953073193006) (lf 1812111379) (lf 1812111379)) (lf 3288703019) (lf 15906480269) (lf 1024107)) (node (node (lf 101715094446217) (lf 126458199326806) (lf 101715094446217) (lf 101715094446217)) (lf 8855301943827363070096) (lf 14564384979) (lf 3309875)) (node (lf 88521357615247) (lf 101717107875993) (lf 123709823844560) (lf 3506545))) (node (node (node (lf 42333143965709) (lf 13087522846) (lf 42333143965709) (lf 42333143965709)) (lf 88858040197222780681601030) (lf 1876173) (lf 1990771)) (node (node (lf 14161436819) (lf 136351656640566) (lf 14161436819) (lf 14161436819)) (lf 12684992653) (lf 62127843385361) (lf 3195139)) (node (node (lf 87421711769747) (lf 15705350250) (lf 87421711769747) (lf 87421711769747)) (lf 4094074931) (lf 66526963769369) (lf 3178821)) (node (lf 35736342749201) (lf 3959775259) (lf 1876195) (lf 3391869))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 86871082516496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53328528777241) (lf 846779546229620890) (lf 57731273252903)) (node (node (lf 918828891648401546) (lf 126454441230366) (lf 918828891648401546) (lf 918828891648401546)) (lf 100616656707719) (lf 6912925767) (lf 7718330419)) (node (node (lf 99516339626131) (lf 117660227125306) (lf 99516339626131) (lf 99516339626131)) (lf 1360113478899417126) (lf 132506252353737) (lf 3350935)) (node (node (lf 10537361555) (lf 16643981413) (lf 10537361555) (lf 10537361555)) (lf 4094074901) (lf 119311441666201) (lf 3342661))) (node (node (node (lf 2617368583) (lf 9664692240) (lf 2617368583) (lf 2617368583)) (lf 123705863954577) (lf 106115557187757) (lf 132506789404873)) (node (node (lf 96217938911371) (lf 14362001443) (lf 96217938911371) (lf 96217938911371)) (lf 7046766601) (lf 14027399305) (lf 112434676543674628493180980)) (node (node (lf 30238650327047) (lf 126456722931776) (lf 30238650327047) (lf 30238650327047)) (lf 62125695688745) (lf 16309215443) (lf 3391773)) (node (node (lf 85837127663781805736280084) (lf 136355683172466) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1396146674501828630) (lf 14765670554) (lf 3490135))) (node (node (node (lf 110510650499207) (lf 133051108442136) (lf 110510650499207) (lf 110510650499207)) (lf 417827) (lf 106115557171377) (lf 129758144512170)) (node (node (lf 114910844559503) (lf 100067235512366) (lf 114910844559503) (lf 114910844559503)) (lf 129204361732267) (lf 7315628109) (lf 1117025763931635894)) (node (node (lf 118209782210711) (lf 16107044931) (lf 118209782210711) (lf 118209782210711)) (lf 132503030849681) (lf 14832836821) (lf 3162411)) (node (lf 8117414157133615939732) (lf 66524279136297) (lf 1008927826794610844) (lf 3506535))) (node (node (node (lf 9597722763) (lf 131951865233436) (lf 9597722763) (lf 9597722763)) (lf 1482925) (lf 1728707) (lf 1657386792527921200)) (node (node (lf 3422773267) (lf 105565330604086) (lf 3422773267) (lf 3422773267)) (lf 3288702989) (lf 1712209) (lf 1702428836518248506)) (node (node (lf 7969714099905612644488) (lf 14362312790) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 102816485367955) (lf 66526426882133) (lf 3506487)) (node (lf 87971601793166) (lf 136902151184553) (lf 1859683) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 102264245534736) (lf 1597575) (lf 1597575)) (lf 35736342700049) (lf 102816283967642) (lf 1612345298024710182)) (node (node (lf 2080514063) (lf 136350046027806) (lf 2080514063) (lf 2080514063)) (lf 8486285992611741450374) (lf 1646665) (lf 16443662547)) (node (node (lf 954862087519248530) (lf 126456320278586) (lf 954862087519248530) (lf 954862087519248530)) (lf 97318524510351) (lf 1080987069898653896) (lf 3547567)) (node (node (lf 102815008776339) (lf 128658296356966) (lf 102815008776339) (lf 102815008776339)) (lf 12148170901) (lf 136903762026649) (lf 3359055))) (node (node (node (lf 10134560903) (lf 95667712540696) (lf 10134560903) (lf 10134560903)) (lf 123705863938201) (lf 106115557138589) (lf 132506789159081)) (node (node (lf 783713206178758790) (lf 1876003) (lf 783713206178758790) (lf 783713206178758790)) (lf 15637749927) (lf 8560262142083443769480) (lf 1103514964915290292)) (node (node (lf 87421443301523) (lf 136352327729216) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446957) (lf 1744981) (lf 3473695)) (node (lf 86322065875085) (lf 12416639155) (lf 68725987057749) (lf 3408225))) (node (node (node (lf 110511187435657) (lf 10940022812) (lf 110511187435657) (lf 110511187435657)) (lf 1466531) (lf 869298094524989600) (lf 1941613)) (node (node (lf 6493974569610265067656) (lf 13087653934) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 129205167055019) (lf 15906480331) (lf 66527500640313)) (node (node (lf 48929945346057) (lf 16643981379) (lf 48929945346057) (lf 48929945346057)) (lf 106114751733905) (lf 14832803989) (lf 3359023)) (node (lf 18144022454287) (lf 66524816023593) (lf 1585320401323098144) (lf 3342697))) (node (node (node (lf 13624270987) (lf 10603487262) (lf 13624270987) (lf 13624270987)) (lf 1368103) (lf 1646787) (lf 132507057660081)) (node (node (lf 10403094675) (lf 123157516910646) (lf 10403094675) (lf 10403094675)) (lf 11879686315) (lf 6510223433) (lf 8389501021)) (node (node (lf 7969822190145161560200) (lf 128657893703776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 133603213598867) (lf 53332287348761) (lf 3375425)) (node (lf 18144022470681) (lf 9150418326558640242840) (lf 8929260084949279064226) (lf 3473785)))) (node (node (node (node (lf 1335443) (lf 117657408552976) (lf 1335443) (lf 1335443)) (lf 88521357631641) (lf 68723570860061) (lf 1044962122311188646)) (node (node (lf 25840603750407) (lf 12214255651) (lf 25840603750407) (lf 25840603750407)) (lf 3288670247) (lf 7047094345) (lf 16309182643)) (node (node (lf 47830433718291) (lf 136351925076026) (lf 47830433718291) (lf 47830433718291)) (lf 96768768688270) (lf 1080987069898621072) (lf 3326217)) (node (node (lf 12550660251) (lf 15436054630) (lf 12550660251) (lf 12550660251)) (lf 16443187381) (lf 136903761928345) (lf 3539279))) (node (node (node (lf 13355835527) (lf 10201096216) (lf 13355835527) (lf 13355835527)) (lf 106113677861009) (lf 851282596235411612) (lf 7315742819)) (node (node (lf 82209907429036952849072136) (lf 16107044899) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12416524425) (lf 13758980235) (lf 2040023)) (node (node (lf 100615985504407) (lf 15033172035) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783085) (lf 6241853525) (lf 3195173)) (node (lf 121506572230797) (lf 1515577) (lf 68725987057693) (lf 3539297))) (node (node (node (lf 1138699) (lf 105563585773596) (lf 1138699) (lf 1138699)) (lf 827437) (lf 106115221553312) (lf 132507057873101)) (node (node (lf 7674638256168252850312) (lf 15369355310) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8633859947400709554314) (lf 14027432077) (lf 1693419987324829752)) (node (node (lf 101715094462613) (lf 123159664394326) (lf 101715094462613) (lf 101715094462613)) (lf 7084346957107568115856) (lf 1540279456911474710) (lf 3522863)) (node (lf 1288047087694594062) (lf 101717107974297) (lf 123709890961617) (lf 3441009))) (node (node (node (lf 7453250302387237781643) (lf 102265185058846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 56628540203047) (lf 1745097) (lf 132506990543024)) (node (node (lf 14161207443) (lf 128655075131446) (lf 14161207443) (lf 14161207443)) (lf 12685025453) (lf 6510223377) (lf 14020088509751603462204)) (node (node (lf 32437673631771) (lf 15033401440) (lf 32437673631771) (lf 32437673631771)) (lf 8929061901273685835922) (lf 53332287332377) (lf 3506497)) (node (lf 18144022437905) (lf 4094124059) (lf 860261) (lf 3187075)))) (node (node (node (node (lf 1006706695) (lf 128652524994576) (lf 1006706695) (lf 1006706695)) (lf 88521357598865) (lf 68723839311917) (lf 66527500754985)) (node (node (lf 96216999387275) (lf 12885426211) (lf 96216999387275) (lf 96216999387275)) (lf 3288670217) (lf 14027399367) (lf 68727597867123)) (node (node (lf 47832447000599) (lf 117660629778496) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622125) (lf 12470512450370236071954) (lf 3522841)) (node (node (lf 1286173) (lf 15704490090) (lf 1286173) (lf 1286173)) (lf 1499191) (lf 14832787611) (lf 3342675))) (node (node (node (lf 7305658333200028598407) (lf 15369175064) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7084274890716363292816) (lf 1441187618913452064) (lf 130307900334251)) (node (node (lf 97316511015049) (lf 16643981347) (lf 97316511015049) (lf 97316511015049)) (lf 1400875) (lf 6241755211) (lf 1990839)) (node (node (lf 100615985488019) (lf 15435874371) (lf 100615985488019) (lf 100615985488019)) (lf 97318524493969) (lf 6241820693) (lf 3326245)) (node (lf 121508719730837) (lf 35737953558569) (lf 14832803997) (lf 3342691))) (node (node (node (lf 5033287691) (lf 123155772080156) (lf 5033287691) (lf 5033287691)) (lf 1482915) (lf 680003) (lf 1080994217999302828)) (node (node (lf 3422724115) (lf 133052584837166) (lf 3422724115) (lf 3422724115)) (lf 4094009387) (lf 183623811153990) (lf 1024059)) (node (node (lf 119307280490633) (lf 128657222615126) (lf 119307280490633) (lf 119307280490633)) (lf 1466419) (lf 14430134423) (lf 3326259)) (node (lf 87421577519247) (lf 106115288703129) (lf 123709823844512) (lf 3539313))) (node (node (node (lf 86321394720907) (lf 117658348077086) (lf 86321394720907) (lf 86321394720907)) (lf 88859811084653856798556166) (lf 1876181) (lf 7852679267)) (node (node (lf 7748434236364146507923) (lf 12214829110) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906349229) (lf 62128917192721) (lf 3227907)) (node (node (lf 87421711769739) (lf 16107044965) (lf 87421711769739) (lf 87421711769739)) (lf 7852171315) (lf 123709622509781) (lf 3195205)) (node (lf 53328528793617) (lf 103916399648939) (lf 1908965) (lf 3416479))))) (node (node (node (node (node (lf 1138823) (lf 10939924496) (lf 1138823) (lf 1138823)) (lf 35736342732817) (lf 103366643826858) (lf 1612345848116297798)) (node (node (lf 918828892453707914) (lf 128653464518686) (lf 918828892453707914) (lf 918828892453707914)) (lf 100617059360903) (lf 118210990497927) (lf 7718199347)) (node (node (lf 99516339658901) (lf 123157785346106) (lf 99516339658901) (lf 99516339658901)) (lf 1360113478899417102) (lf 123709085524113) (lf 3449251)) (node (node (lf 102814874558603) (lf 16644874360) (lf 102814874558603) (lf 102814874558603)) (lf 7852236853) (lf 136903762043033) (lf 3162443))) (node (node (node (lf 4764852231) (lf 85772107743256) (lf 4764852231) (lf 4764852231)) (lf 123708011454623) (lf 106115557187741) (lf 132506789404841)) (node (node (lf 96217938911367) (lf 14362632278) (lf 96217938911367) (lf 96217938911367)) (lf 11879653543) (lf 15638143177) (lf 136905641320661)) (node (node (lf 47830836371463) (lf 128655746220096) (lf 47830836371463) (lf 47830836371463)) (lf 35737416622097) (lf 14430134419) (lf 3359007)) (node (node (lf 85837127663781805736280076) (lf 16241361010) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1396146674501730326) (lf 14765605018) (lf 3539287))) (node (node (node (lf 92919001325703) (lf 136349643374616) (lf 92919001325703) (lf 92919001325703)) (lf 811043) (lf 106115557171361) (lf 129758144315562)) (node (node (lf 97316510998665) (lf 102266258800686) (lf 97316510998665) (lf 97316510998665)) (lf 102815948431499) (lf 7315496973) (lf 2039929)) (node (node (lf 7896026202252887867526) (lf 16107724912) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106114751766673) (lf 16443449557) (lf 3244331)) (node (lf 8117414157133615939724) (lf 66524279136281) (lf 1843297) (lf 3539303))) (node (node (node (lf 11476770955) (lf 133051376877596) (lf 11476770955) (lf 11476770955)) (lf 1876141) (lf 1859779) (lf 1657386792527724592)) (node (node (lf 5570256915) (lf 12214362166) (lf 5570256915) (lf 5570256915)) (lf 7315267629) (lf 6510223437) (lf 8389566573)) (node (node (lf 7969822190145161576596) (lf 15033213024) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 133603213615283) (lf 48934106603545) (lf 3522871)) (node (lf 87971601760398) (lf 136902151184537) (lf 106994141370980030466244642) (lf 3375481)))) (node (node (node (node (lf 1204363) (lf 105562780467216) (lf 1204363) (lf 1204363)) (lf 53328528744465) (lf 1548349) (lf 128108608643239)) (node (node (lf 3154255887) (lf 10604216350) (lf 3154255887) (lf 3154255887)) (lf 8486322021408760414342) (lf 5973286983) (lf 16443662515)) (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (lf 97318524477583) (lf 1008921229187940496) (lf 3383707)) (node (node (lf 10671579283) (lf 131956831289446) (lf 10671579283) (lf 10671579283)) (lf 16443154611) (lf 136904298930377) (lf 3440975))) (node (node (node (lf 11208302727) (lf 100065759117336) (lf 11208302727) (lf 11208302727)) (lf 106113677893777) (lf 106115557073053) (lf 9150666052579048063176)) (node (node (lf 1187857) (lf 1876131) (lf 1187857) (lf 1187857)) (lf 12416589993) (lf 1663051) (lf 1117027413064843444)) (node (node (lf 100615582834835) (lf 12885917760) (lf 100615582834835) (lf 100615582834835)) (lf 35737416572945) (lf 5973385299) (lf 3490079)) (node (lf 103914386186389) (lf 100617327796375) (lf 53332555767837) (lf 3440993))) (node (node (node (lf 110512261177481) (lf 95667980976156) (lf 110512261177481) (lf 110512261177481)) (lf 1859747) (lf 106115490054320) (lf 68727060930637)) (node (node (lf 7674566190327676371080) (lf 117659421818926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 129204361715851) (lf 13758980237) (lf 1693419988130267224)) (node (node (lf 84628054252200188107210772) (lf 16644595832) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 132504104607913) (lf 1761367) (lf 3440943)) (node (lf 17044242358287) (lf 66524816023577) (lf 1585320401323032608) (lf 3244397))) (node (node (node (lf 11476885643) (lf 10940039198) (lf 11476885643) (lf 11476885643)) (lf 30239724216359) (lf 1679555) (lf 132506990739664)) (node (node (lf 12013707411) (lf 12214640694) (lf 12013707411) (lf 12013707411)) (lf 12684992683) (lf 7583965257) (lf 8389369917)) (node (node (lf 1269787) (lf 131956428636256) (lf 1269787) (lf 1269787)) (lf 6863008549520194945170) (lf 66526426882121) (lf 3408193)) (node (lf 18144022470673) (lf 1531963) (lf 8929278099347788546210) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 123154966773776) (lf 1597587) (lf 1597587)) (lf 88521357631633) (lf 35738221977629) (lf 1908841)) (node (node (lf 2080497671) (lf 12215148598) (lf 2080497671) (lf 2080497671)) (lf 3825541159) (lf 5436416009) (lf 133605898215603)) (node (node (lf 30238650343447) (lf 12483264570) (lf 30238650343447) (lf 30238650343447)) (lf 96768768655502) (lf 1728595) (lf 3457297)) (node (node (lf 12550627475) (lf 131957099724906) (lf 12550627475) (lf 12550627475)) (lf 12685058197) (lf 9150593986187843240136) (lf 3162451))) (node (node (node (lf 11208417415) (lf 13087473688) (lf 11208417415) (lf 11208417415)) (lf 123705863905425) (lf 864795044384964764) (lf 7315742795)) (node (node (lf 79724190736521) (lf 16107462768) (lf 79724190736521) (lf 79724190736521)) (lf 15637881001) (lf 15772246155) (lf 2039991)) (node (node (lf 118208171548823) (lf 15033983072) (lf 118208171548823) (lf 118208171548823)) (lf 97318524526737) (lf 7852466261) (lf 3227941)) (node (lf 121508719763613) (lf 35737953558581) (lf 15101305045) (lf 3162467))) (node (node (node (lf 1812045835) (lf 10469531676) (lf 1812045835) (lf 1812045835)) (lf 10773348927599370633250) (lf 1597507) (lf 132507057873069)) (node (node (lf 7674638256168252833928) (lf 126455514972206) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8633913991695749628042) (lf 15906611405) (lf 1121530463204868280)) (node (node (lf 119307280507029) (lf 14362124374) (lf 119307280507029) (lf 119307280507029)) (lf 8855301943827497320616) (lf 1540279456911376406) (lf 3162419)) (node (lf 1288047087694561294) (lf 106115288719529) (lf 123709890961569) (lf 3457393))) (node (node (node (lf 15944059559947) (lf 105563719991326) (lf 15944059559947) (lf 15944059559947)) (lf 56628003266567) (lf 1876169) (lf 132506722107568)) (node (node (lf 12013756563) (lf 131953610063926) (lf 12013756563) (lf 12013756563)) (lf 11879686285) (lf 7583965201) (lf 3162371)) (node (node (lf 32437673615371) (lf 15435874405) (lf 32437673615371) (lf 32437673615371)) (lf 1482805) (lf 66526963769417) (lf 3522881)) (node (lf 35736342749209) (lf 3959840811) (lf 893029) (lf 3219847)))) (node (node (node (node (lf 1543577607) (lf 131951059927056) (lf 1543577607) (lf 1543577607)) (lf 106113677910169) (lf 68723839311901) (lf 108807456308923179341512744)) (node (node (lf 87420906365063) (lf 12886237248) (lf 87420906365063) (lf 87420906365063)) (lf 7046832169) (lf 15638012103) (lf 66528306159669)) (node (node (lf 30238650327059) (lf 123158187999296) (lf 30238650327059) (lf 30238650327059)) (lf 26941189365777) (lf 14430150867) (lf 3162395)) (node (node (lf 33537051025429) (lf 133057014022256) (lf 33537051025429) (lf 33537051025429)) (lf 31339772796951) (lf 14832722075) (lf 3359063))) (node (node (node (lf 9740205152083657170950) (lf 126454038577176) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8265006124671624773776) (lf 1441187618913386528) (lf 130307900137643)) (node (node (lf 114908697059465) (lf 16644333688) (lf 114908697059465) (lf 114908697059465)) (lf 25841543503883) (lf 5167996941) (lf 1892567)) (node (node (lf 118208171532435) (lf 15436636262) (lf 118208171532435) (lf 118208171532435)) (lf 132503030849705) (lf 7852433429) (lf 3211559)) (node (lf 121508719730829) (lf 35737953558553) (lf 14832738461) (lf 3359079))) (node (node (node (lf 2885902347) (lf 15369207836) (lf 2885902347) (lf 2885902347)) (lf 1417385) (lf 811075) (lf 1974385)) (node (node (lf 1812127763) (lf 136351119769646) (lf 1812127763) (lf 1812127763)) (lf 3020251149) (lf 183623811153934) (lf 942187)) (node (node (lf 119309428007061) (lf 131955757547606) (lf 119309428007061) (lf 119309428007061)) (lf 63225610018867) (lf 972895731106496662) (lf 3359031)) (node (lf 720663361889681550) (lf 136902151184565) (lf 123709823778976) (lf 3277173))) (node (node (node (lf 95118293082253) (lf 123155906297886) (lf 95118293082253) (lf 95118293082253)) (lf 100617059377319) (lf 1026937276964864194) (lf 7852679251)) (node (node (lf 29139004497941) (lf 105565599039546) (lf 29139004497941) (lf 29139004497941)) (lf 15906218125) (lf 132506252353741) (lf 3285391)) (node (node (lf 102815008792731) (lf 16108003440) (lf 102815008792731) (lf 102815008792731)) (lf 4094107701) (lf 119311441764505) (lf 3227973)) (node (lf 53330676293663) (lf 103916399648923) (lf 1941733) (lf 3383707))))) (node (node (node (node (node (lf 1204359) (lf 95667175669776) (lf 1204359) (lf 1204359)) (lf 53328528777233) (lf 103366643826842) (lf 1612345848116297766)) (node (node (lf 1171471) (lf 131951999451166) (lf 1171471) (lf 1171471)) (lf 127005875364007) (lf 963880284776317062) (lf 63228563054643)) (node (node (lf 117108525703317) (lf 12483076154) (lf 117108525703317) (lf 117108525703317)) (lf 1360113478899384334) (lf 132505178546321) (lf 3482023)) (node (node (lf 10537361547) (lf 1015909) (lf 10537361547) (lf 10537361547)) (lf 12416622771) (lf 136904298930389) (lf 3244363))) (node (node (node (lf 2617434119) (lf 86871619387416) (lf 2617434119) (lf 2617434119)) (lf 88521223381137) (lf 103916399665309) (lf 136905372803273)) (node (node (lf 711647915559436422) (lf 15033172003) (lf 711647915559436422) (lf 711647915559436422)) (lf 12416524455) (lf 14564270217) (lf 134706483601589)) (node (node (lf 47832447049751) (lf 131954281152576) (lf 47832447049751) (lf 47832447049751)) (lf 62126769446959) (lf 16309182611) (lf 3408159)) (node (node (lf 103914654638235) (lf 16644014200) (lf 103914654638235) (lf 103914654638235)) (lf 1396146124410372118) (lf 14094516378) (lf 3318163))) (node (node (node (lf 110511187370119) (lf 10201563160) (lf 110511187370119) (lf 110511187370119)) (lf 1368227) (lf 106115557105825) (lf 1062978719843958954)) (node (node (lf 114910844559501) (lf 105564793733166) (lf 114910844559501) (lf 114910844559501)) (lf 129205167038635) (lf 14027432139) (lf 66528306077753)) (node (node (lf 7896026205551422750854) (lf 16241279043) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132504104607917) (lf 14564368533) (lf 3309867)) (node (lf 8117414157133615890572) (lf 35737953542169) (lf 53332287299617) (lf 3211625))) (node (node (node (lf 10403045515) (lf 136349911810076) (lf 10403045515) (lf 10403045515)) (lf 1876149) (lf 696397) (lf 1657386792259289136)) (node (node (lf 5570453523) (lf 13087719478) (lf 5570453523) (lf 5570453523)) (lf 4094009357) (lf 7583965261) (lf 8389566557)) (node (node (lf 7969822186296669536392) (lf 15369764960) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 102816619585683) (lf 53332287348809) (lf 3277117)) (node (lf 87421510402190) (lf 136901614182553) (lf 133606435250403) (lf 3424633)))) (node (node (node (node (lf 1335435) (lf 9664225296) (lf 1335435) (lf 1335435)) (lf 53330676293657) (lf 35738222026781) (lf 15504007335)) (node (node (lf 25840603750411) (lf 11677319203) (lf 25840603750411) (lf 25840603750411)) (lf 8486322024707295297670) (lf 7047028807) (lf 16309313747)) (node (node (lf 17044108140563) (lf 131953878499386) (lf 17044108140563) (lf 17044108140563)) (lf 96218744414351) (lf 1080978823225868432) (lf 3178761)) (node (node (lf 102815008776331) (lf 133056342933606) (lf 102815008776331) (lf 102815008776331)) (lf 12685090997) (lf 123709622395033) (lf 3457359))) (node (node (node (lf 10134610055) (lf 102264782405656) (lf 10134610055) (lf 10134610055)) (lf 123705863938193) (lf 7084401006900703232156) (lf 9150634525732254580904)) (node (node (lf 82208726765350394861289480) (lf 15436374118) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11879653513) (lf 12175328511995280900106) (lf 2040051)) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446953) (lf 6241820755) (lf 3522847)) (node (lf 121506572230805) (lf 12282388631) (lf 68725987057741) (lf 3490145))) (node (node (node (lf 900812294115631238) (lf 100066027552796) (lf 900812294115631238) (lf 900812294115631238)) (lf 368681) (lf 106115490054304) (lf 68727060930605)) (node (node (lf 7674638247921714299016) (lf 123156980039726) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 129205167022219) (lf 14832771277) (lf 1693419988130267192)) (node (node (lf 84628054252200188107210760) (lf 1015875) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 132503030800529) (lf 48934106587159) (lf 3457327)) (node (lf 10551681742394114621454) (lf 66524279021593) (lf 1585320401054597152) (lf 3285391))) (node (node (node (lf 13624369291) (lf 95668115193886) (lf 13624369291) (lf 13624369291)) (lf 56628540153895) (lf 1745091) (lf 132506990739632)) (node (node (lf 10403111059) (lf 15369420854) (lf 10403111059) (lf 10403111059)) (lf 11611234445) (lf 5436416017) (lf 68727329366077)) (node (node (lf 17044376608787) (lf 133055940280416) (lf 17044376608787) (lf 17044376608787)) (lf 8929043885775664726162) (lf 66526426882073) (lf 3440961)) (node (lf 35736342749213) (lf 4094124083) (lf 1876069) (lf 3539321)))) (node (node (node (node (lf 873787397950750854) (lf 15369109520) (lf 873787397950750854) (lf 873787397950750854)) (lf 106113677910173) (lf 68723839311925) (lf 66528037642343)) (node (node (lf 3154370575) (lf 12482723875) (lf 3154370575) (lf 3154370575)) (lf 7046766631) (lf 7047159881) (lf 1099011914909499570)) (node (node (lf 47830836387863) (lf 12885450816) (lf 47830836387863) (lf 47830836387863)) (lf 96218677297294) (lf 63227757764691) (lf 3490065)) (node (node (lf 12550627467) (lf 133056611369066) (lf 12550627467) (lf 12550627467)) (lf 16443220149) (lf 9150562459341049888920) (lf 3277139))) (node (node (node (lf 13355901063) (lf 117657945423896) (lf 13355901063) (lf 13355901063)) (lf 123708011454617) (lf 1581121) (lf 7181262891)) (node (node (lf 97316511015053) (lf 16241279011) (lf 97316511015053) (lf 97316511015053)) (lf 15637749897) (lf 1053954476615417994) (lf 1990887)) (node (node (lf 100615582834823) (lf 1876035) (lf 100615582834823) (lf 100615582834823)) (lf 132503030849709) (lf 5973385237) (lf 3260709)) (node (lf 103914386137229) (lf 31339772813337) (lf 15101305037) (lf 3260771))) (node (node (node (lf 1812062219) (lf 13087506460) (lf 1812062219) (lf 1812062219)) (lf 1384611) (lf 581699) (lf 132507057627309)) (node (node (lf 1204243) (lf 128654538260526) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 14832738445) (lf 1024115)) (node (node (lf 119309428007063) (lf 15369683030) (lf 119309428007063) (lf 119309428007063)) (lf 8855234388183685070992) (lf 1540278906820018198) (lf 3277107)) (node (lf 1288046537603203086) (lf 106115288719513) (lf 123709890896033) (lf 3482023))) (node (node (node (lf 24740957921293) (lf 10603749406) (lf 24740957921293) (lf 24740957921293)) (lf 56628540137479) (lf 1745101) (lf 1085497268139327664)) (node (node (lf 14161240211) (lf 133053121708086) (lf 14161240211) (lf 14161240211)) (lf 15906250925) (lf 62128917192781) (lf 3187075)) (node (node (lf 10404224881745549475850) (lf 15436914790) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 3825639475) (lf 53332287234073) (lf 3547567)) (node (lf 53328528793625) (lf 3959840795) (lf 958565) (lf 3342715)))) (node (node (node (node (lf 2617319431) (lf 133050571571216) (lf 2617319431) (lf 2617319431)) (lf 123705863954585) (lf 95509714816837451367415836) (lf 108807751488355205353373736)) (node (node (lf 96216999387271) (lf 1335363) (lf 96216999387271) (lf 96216999387271)) (lf 3825541129) (lf 14564335817) (lf 68727597867093)) (node (node (lf 47830836371475) (lf 12885729344) (lf 47830836371475) (lf 47830836371475)) (lf 62125695688749) (lf 16309199059) (lf 3244315)) (node (node (lf 51129237069845) (lf 136355548954736) (lf 51129237069845) (lf 51129237069845)) (lf 31339772698647) (lf 14161633435) (lf 3424599))) (node (node (node (lf 84122371432583) (lf 128653061865496) (lf 84122371432583) (lf 84122371432583)) (lf 319523) (lf 1441187618644951072) (lf 129207851638955)) (node (node (lf 97317584773263) (lf 1015843) (lf 97317584773263) (lf 97317584773263)) (lf 90068884532266470469812234) (lf 6241787981) (lf 1892535)) (node (node (lf 100615985488007) (lf 15704342595) (lf 100615985488007) (lf 100615985488007)) (lf 106114751783057) (lf 14564368595) (lf 3309863)) (node (lf 6936696433977169445004) (lf 66524816023607) (lf 123709890928797) (lf 3424615))) (node (node (node (lf 5033385995) (lf 126454307012636) (lf 5033385995) (lf 5033385995)) (lf 1482921) (lf 1630403) (lf 62129454063665)) (node (node (lf 3422740499) (lf 11677958190) (lf 3422740499) (lf 3422740499)) (lf 7315234859) (lf 183623811121166) (lf 942139)) (node (node (lf 119309428007049) (lf 133055269191766) (lf 119309428007049) (lf 119309428007049)) (lf 92487031319405306755432466) (lf 1777753) (lf 3424567)) (node (lf 720663361889681550) (lf 136901614280857) (lf 123709555343520) (lf 3309941))) (node (node (node (lf 112710479126669) (lf 10604027934) (lf 112710479126669) (lf 112710479126669)) (lf 96218610196615) (lf 1630279) (lf 7852679219)) (node (node (lf 46731190542357) (lf 12482797626) (lf 46731190542357) (lf 46731190542357)) (lf 8707709976289488486540) (lf 123709085556881) (lf 3293443)) (node (node (lf 10671595675) (lf 16241279077) (lf 10671595675) (lf 10671595675)) (lf 3825639445) (lf 123709622509769) (lf 3260741)) (node (lf 18143888220177) (lf 103916399583387) (lf 2007269) (lf 83572547584016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x231a4d4c5f50ca1 0x20324d5c3290662 0x26ae4d58807064e 0x11f24d6c4f109b5) (w 0x26ac33349af893e 0x26ce04483049363 0x1c924dac7fd0f79 0x26de3b587258ffa)) (q (w 0x1fa43a649b983a2 0x20f24dec7bf1377 0x270630b89bf8af2 0x21024e1c7fd0ed5) (w 0x27164cf896d0af2 0x1f0436787070fd5 0x1dd63858774938f 0x1fa439449c9887e))) (q (q (w 0x26fc4b449cb8f7e 0x1c243b949bf9322 0x101a4e6c72d087e 0x1fa43f349cf82da) (w 0x1b3c4e9c76f13a3 0x275e3f487d293ab 0x160c23e49d98fce 0x276e3fe874a8b07)) (q (w 0x27760ea87250fc9 0x1f9c4efc7e90f59 0x1b444f1c5cf13c3 0x279e0fe85ce93cb) (w 0x1ea24f4c6170d99 0x27b60ea89eb8e4a 0x1b424f7c7fd0fc9 0x1f924f8c7050fce)))) (q (q (q (w 0x27a430289f3936a 0x1fa43b749f58c2e 0x27e638387c093ef 0x1d724fdc9c30e95) (w 0x131c4d749fd93de 0x28063fe87d093ff 0x1e8c4f487090fd9 0x1cbe385872e9407)) (q (w 0x19443be87e30f99 0x1ec438b465188d2 0x281616583168e2f 0x1022503c2730605) (w 0xc9c21f4a098576 0x1d3c3eb872a9417 0x21bc1658872941b 0x26c630b89b0941f))) (q (q (w 0x28460fe81f91029 0x10fc2e786cb0ccd 0x284e3b587a90fa2 0x2856125836b002d) (w 0x1d5250bc22303c9 0x50c0f347558fe6 0x286e1df83a09433 0x1ef21c9c3930d59)) (q (w 0x126c24447bd9402 0x287e50681d2943b 0x10ec0e9840d139d 0x1c34383876b0e56) (w 0x752386c74b0e9e 0xdb23a5c1f7022a 0x8940f249cf870e 0x288e11b85da9443))))) (q (q (q (q (w 0x176c2ee853f13fd 0x752512c5a50b46 0x2452513c43d136e 0x9a2514c92d084a) (w 0x163c2ef4a2b87b6 0x4cc09a88e8945b 0x229400b4a2f83c2 0x28ce0518a319262)) (q (w 0x239c44a80a3002d 0x1ec43d74a359186 0x173451cc773146f 0x28f63eb878e9477) (w 0x177a51fc34d08a5 0x1ec43c84a418a06 0x137c521c7510f23 0x1c143af4a45860e))) (q (q (w 0x29264f585cc948f 0x292e0c18187002d 0x29364608951002d 0x227648c889d002d) (w 0x22a64548935002d 0x22664808899002d 0x1cec23487030f05 0x294617b8450949f)) (q (w 0x160a515c3e11455 0x1c1c3a7457d8afa 0x1d3e3b883070b07 0x66600880150331) (w 0x11f4456c8ad002d 0x6340c8801694a7 0x118423185a094ab 0x1d763fe875c94af)))) (q (q (q (w 0x1daa52cc9d30da1 0x29761d28a5b8eba 0xe9452fc7090ec5 0x1fa43cf4a618e5a) (w 0x1554532c72914c7 0x29a63fe879c94cf 0x291c3944a6b8fca 0x199c38587da94db)) (q (w 0x1cb452f83a694df 0x239c44a801694e3 0x1c2e385875294e7 0x155453aca630f19) (w 0x29e6199845094ef 0x246c47483bf12c1 0x23a42b488f894f7 0x29a43d44a7d91d6))) (q (q (w 0x1fe63fd87f894ff 0x1e72396c7090e59 0xefc4b849c39386 0x1732540c8eb123a) (w 0x9a2384c7090f5e 0x229446684210672 0x2a0e179890312ae 0x2a164c488c11455)) (q (w 0xccc1344a878846 0x2a264c488c111be 0x1d5a545c18f002d 0x1bf639b835f0dfa) (w 0x2a26544833911bd 0x2a364ab88a504d1 0x9a2547c77908d1 0x1cea460c9891182)))))) (q (q (q (q (q (w 0x1e0c381c2550e06 0x15521bfc46906fe 0x28c0f1473b8f3a 0x2a4e09581e09523) (w 0x23f444e8a958316 0x22944988a8a952f 0x11341758404914b 0x276c3d44a8b8846)) (q (w 0x2a5400b4a99860e 0x225647088e7112a 0x79a54dca390879 0xb2c1884a9d8326) (w 0x63c05181e6953f 0x2a8e16586449543 0x10f2552c3410899 0x6340f04aa78e9e))) (q (q (w 0x2aae3fe878a9553 0x2abe26f8aad8f52 0x1caa0e7ca6d039d 0x2ace26f8ab1947a) (w 0x18864ae862112b1 0x11424ddc9bb0ebd 0x6ec0854ab5868e 0x75255bc3950a96)) (q (w 0x752559c86f1566 0x21bc4668ab994ce 0x2ade0748ab69577 0x42a55ec7e90f19) (w 0x21a255fc0eb035a 0x237a560c411081e 0x266a561c84d083a 0x1822562c861083a)))) (q (q (q (w 0x27340ea4ac78c2e 0x224446580169593 0x152c0d7810a9597 0xe2c08540eb81d6) (w 0x2b361648312835f 0x2b3e1838a0d03a9 0xa2a50eca1d0ce9 0x1284317428b848e)) (q (w 0x217a568c6730cde 0x2b4e485888302e6 0x2b5621083610809 0x2b5e23a847b0b29) (w 0x2b6624f84a50ce9 0x237256dc7070fa9 0x191256ec8cd0ad2 0x196a56fc2ed05f6))) (q (q (w 0xfaa570c5fd09a2 0x10fa571c25d04c6 0x14542d34ae5864a 0x1a40654ae7895a) (w 0x134432c4ae980ca 0x98415a86750cde 0x2bb610981e095d7 0x98c1f44aef826a)) (q (w 0x15f42ae4af184ba 0x2bd628e847c95e7 0x10ca2e8c9e10ba1 0x1f943694af7871e) (w 0x19662fe865895f3 0x2bee35e86b9131d 0x2bf64ac86b712bd 0xe3c2034afb95f6))))) (q (q (q (q (w 0x64c0f14aff870e 0x2c0e4dd83089603 0x1cc4582c7f30de9 0x1b42583c2550006) (w 0x151c0854b098af2 0x5840b484211617 0xefc4924b0d889e 0x1acc4af4b0f9332)) (q (w 0x1ae44b04b118d5e 0x257a589cb111346 0x23da58ac8e90d76 0x2c5658a86c10d72) (w 0x2c5e18289fb0879 0x1bd637b86f50005 0x1bde1d289fd0da5 0x10ea58cc5410b85))) (q (q (w 0x92418b4b1b881a 0xefc4224b1d848e 0xefc4634b1f877a 0x64c2d14b219186) (w 0x2c9623f855c9647 0x2c22593c3c50da1 0x17462bc85d1078a 0x17aa584c2730c15)) (q (w 0x1d82594c24d0bf2 0x1bc3244b2b8e0e 0x192c3214b2d80da 0x19cc250850c965f) (w 0x1ac3244b318cde 0xefc21f4b3380d2 0x2cde4f086d2966b 0x1dc2500ca010f15)))) (q (q (q (w 0x21d2383c7d50e0e 0x1a40f14b39877e 0x1abc2f54b3b80da 0x1afc2f54b3d8d62) (w 0x14942d34b3f8d76 0x3cc0f04b41832a 0x2d1652d83a29687 0x73c1d14b478876)) (q (w 0x15720e7c3c5022a 0x2d2600a857d025e 0xc4a5a5c1950b45 0xc4a5a6c2ed05e6) (w 0xd41464b4f854a 0x2d461898317054a 0x169a3e0cb2b0f81 0x20da2adc1e70ab6))) (q (q (w 0xe6c53d83c5043a 0x2d4e1ea844c9657 0x19b25aac34b0195 0xaa43094b578c46) (w 0x1c143af83a096b3 0x27dc21d470586b6 0x118c2d3475f8ebe 0x1fcc3ca49f788c2)) (q (w 0x1e163f987848f2b 0x101a5adc22503c1 0x129c06a4b5d9636 0x2364192881c96bf) (w 0x2d8e180832716c3 0x1f425b0c9ab16c1 0xf144954b6594d2 0x2da629185a696cf))))))) (q (q (q (q (q (q (w 0x1efa5b5c25d0869 0x16dc23e4b6d8fd2 0x104e209885296df 0x1e2a5b8c54308f9) (w 0x79a4f7c6d113de 0x98c1ac4b73831a 0x19cc158862e96eb 0x15fc23e4b778cda)) (q (w 0x163423e4b798af6 0x2df62da8b6e96f7 0x102a5bfc56f0da1 0x1f041d24b8186b6) (w 0xbec52847c18c12 0x29bc3a94a5195c2 0x20d441480168ea7 0x29be52383a29053))) (q (q (w 0x2b86229838f08a1 0x11a40018b050ef1 0xdb41c4844e960b 0xe5c35649cf939e) (w 0x95e12b80169707 0x114422782ad07d5 0x2e1e281847c970b 0x78a5c4c4a108f9)) (q (w 0x133c2ed4b8b8132 0x11dc2cb8b8d8bbe 0xda42054b8f88e2 0x2e4e21184089723) (w 0x176a527ca4f04a9 0x78a5cac5dd093e 0x17a25cbc0990446 0x13423e45e98bf2)))) (q (q (q (w 0x2a6c2e5404d84c2 0x2e6627d85ce9537 0x2a525cdc7b10fb1 0x15ac2e54b9d843e) (w 0x2e8652d843e973f 0x19fc37ec6fd04a9 0x29942a94ba386f6 0x13242d14ba583a2)) (q (w 0x45c0e844c98b4e 0x8e427f85dc974f 0x1ae435e85ea9753 0x168403784b68bd7) (w 0x29b40ea406f8b46 0x107421d4bab8746 0x2ebe52c843a975b 0x102a5d8c193080d))) (q (q (w 0x64c2d38bb38c7e 0x2ede1a6866e976b 0x13745dccaad0b91 0x29fc2e74bbb89e2) (w 0x8a42274bbd8aaa 0x163c2c4847c977f 0xc6430a86749783 0x2f0e1e6843f0da6)) (q (w 0x2e1a5bdc58716f5 0xe5c2024b8789fa 0x27ac2e7438d871a 0x13cc5e3c1d3178b) (w 0x278c3694bc98116 0x299a4f1c6170af2 0x2e9e5d381170ad6 0x209257ac46115e9))))) (q (q (q (q (w 0x1425e5c7ff03da 0x14606a80d10052 0x7925a7cb4f062d 0x2e6c3d74bcd8436) (w 0x2e6e27886648f5f 0x17325e7c17f03c5 0x12d43244bd189e2 0x26410d81dc97a7)) (q (w 0x173c55684da97ab 0x297e52f87a297af 0xe8a5ecc40d0811 0x2f760e88bdb94da) (w 0x277e3cf89df0b95 0x2f7e2a98a6503a9 0x19825e2cbc503a1 0x299c0e84be189e2))) (q (q (w 0x2e425f1c12714cf 0x13ac2e74be5859e 0x2fa61a5845297cf 0xa2a5f5c4f3100d) (w 0x7c44264bed854a 0x181414b827897df 0x1e8c3d887c30c16 0x1cfc3cd851b0aa2)) (q (w 0x1bfc38087a70ed2 0x2324092811f0006 0x1b6c4624279911e 0xa5a39fc195052f) (w 0x1ff439d4bf1942a 0x2fce2128bbe8e77 0x114a3c1c78308d1 0x2fbc0e84bf58566)))) (q (q (q (w 0x172a5fbc16d0312 0x2fbe2d485bb17de 0xbc45fcc5e30c91 0x19843de860497f7) (w 0x2ff630b84f10f7b 0x177a5ffc7b10f45 0x49c5594c01846a 0x138c403886f0116)) (q (w 0x17640f48235043e 0x28ac2294c038bb6 0x2fbc4f581d09457 0x1abc4618add024e) (w 0x7c435c88cd0d76 0x21bc2da884d119e 0x29542d0816d1496 0x292e46588910b4e))) (q (q (w 0x185c4f489d90cc1 0x2eb24ecc8d511b2 0x213452ac7b30eea 0x84c2e588c71642) (w 0x30160f081e9043a 0x1d92603c1e903c5 0x2fc434b47658eee 0x20aa5f8c8cb0a92)) (q (w 0x15bc4678c099806 0x168a605c55f15ba 0x232c00b8bf10e7e 0x18e425a88df1122) (w 0x120c5fe473f9496 0x2762525c8cf11b2 0x32a4ecc8d909e2 0x201c04380450466)))))) (q (q (q (q (q (w 0xd345e48abb1056 0x10d409381f1174e 0x624437884d010a 0x233400284050326) (w 0x234c448826902da 0x2b744ec8655052e 0x120c46f88dd0c96 0x29da4ecc8d5119a)) (q (w 0x136c5d3c56f0236 0x176460184e31056 0x18f424189d9119e 0x1a342d085a3095a) (w 0x1a6435385450a92 0x1aec46188d508ee 0x1abc46e86b9119a 0x27660988c048d4f))) (q (q (w 0xd3433a82b508a5 0x2ff611b844e97e3 0x234c5258bfb0cb5 0xb42525c8d50c96) (w 0x2fee34886490802 0x49c5f789eb17ed 0x1b6c4628bb510de 0x292c32a8bfb0d2e)) (q (w 0x16d446f88cf15ba 0x11dc44885a70b42 0x233435d88c3000a 0x1a9c35788dd0d72) (w 0x280433049eb8e7e 0x1772525c4f1135a 0x19840e884e303d2 0x1ff43f487d10e52)))) (q (q (q (w 0x30225fdc79d0f3e 0x1552601c55f0ade 0x196a5fdc12717f6 0x21bc0c9836d04c6) (w 0x168c0b68c0317f6 0x185c52588cf0b6a 0x192c469889111b2 0x237435d88c308ee)) (q (w 0x233424186970d5e 0x2fdc2d1436d8d72 0x1fa43d4872917de 0x15543ce879f0ffa) (w 0x277c2aa4a4b824e 0x2134415811b0406 0x168c2d485bb13b2 0x230c525886f0326))) (q (q (w 0x23744668add052e 0x2c841a6844c93b3 0x1ec43b183a30766 0x21bc09385550f46) (w 0xd940c983fd04d2 0xd6c46188d31122 0x16d42d18c03052e 0x195446f89d9119e)) (q (w 0x18e434b848306da 0x237435389eb095a 0x1ae435788c3119a 0x235439f80070d76) (w 0x624426436d8d6e 0x2f1436d81f1118a 0x168231cc16d024e 0xdb423e84d50996))))) (q (q (q (q (w 0x15421b6c8d31196 0x13c4241866116ca 0x120c2a846a795ba 0x27ae09381d08e7f) (w 0x292e462819310dd 0x1de25b2c2351055 0x179423487b50fe6 0x27a430284ed0d3e)) (q (w 0x1f443f287c30cc2 0x1e743d187fd0f62 0x13b624186170aa2 0x18123bcc51f08f9) (w 0x275c330479d8c2e 0x13b42a884e70f3e 0x28aa276c6170906 0x231c403882b06a2))) (q (q (w 0x7a40fe81fb03ee 0x154a3cfc8d31122 0x1de23d1c7ad14c6 0x1df423449d78ca6) (w 0x120c60584ec8efb 0x223c46484d511be 0x2354325863111a2 0x13b646c88dd119a)) (q (w 0x185c466864b0d4d 0x1a9e46a88dd11b2 0x2c841e282371055 0x8d44d54a2b9186) (w 0x20ac11b88c7087e 0x1fac51586d30ade 0x19843ea87d70ee2 0x176c2ec81e909c6)))) (q (q (q (w 0x14fc2a086a7119e 0x236430b84ed08fa 0x192c33c88cb11a6 0x1adc46a836d0a2a) (w 0x1ae446686bb1186 0xdb44eb86af11ba 0x3321b6c8cb11a6 0x16dc2d044ed807e)) (q (w 0x22c43746a78962 0x155453f85c88fab 0x1e063c084688fd7 0x2e324ebc3cd1055) (w 0x80421d4a7f844a 0x27843664bf7879a 0x30260f885ca980b 0x302e26e8aad0b99))) (q (q (w 0x12b427981fb0116 0x1f5c39581d2981b 0x22c26f8c0f8f1e 0x2abe55785ce9823) (w 0x7ec4638351100d 0x65c2d34c1383fa 0x2ee65dc89ac982b 0x305e08b81f71779)) (q (w 0x27d260cc1270745 0x185c27887bd0dca 0x172a3dec8d511b2 0x1e7446c49f594aa) (w 0x274c21d4a5591aa 0x2af43df4c1b8da6 0x2f5c02d84de8f7f 0x1ff40f882790f16)))))))) (q (q (q (q (q (q (q (w 0x1fac3d4884d024e 0x14ac2d48bef0b76 0x97456842798906 0x2af6469879f1826) (w 0x2fec2aa86e51405 0x280e30b8483024e 0x280c4378193052d 0x16d42d18c0302da)) (q (w 0x237435d88c311b2 0x233424188df0d5e 0x292a501c8d50d72 0x1e842aa86db024e) (w 0x12b426d878f0fae 0x16d42d085a31806 0x120c5018b7709c6 0x1aec46188d511a6))) (q (q (w 0x1abc46e86b9119a 0x177a3c7c36d11be 0x101a501c5dd0a86 0x2fbe0be8a4b884a) (w 0x16a424184f11771 0x2ee62d385a3095a 0x2b7446e87bd11bd 0x1ae446684830d5e)) (q (w 0x276400b4bfb91aa 0x1a5c59680f511be 0x22442418bfb0bc6 0x2b7446c8bb91196) (w 0x235435c88cd0d5e 0x2ee63c788cf0d76 0x9e613c86390b45 0x9e44378bb5052d)))) (q (q (q (w 0x2b7433c85e30d22 0x230c35c88cd0d5e 0x3c40f042798d76 0x5c437829781ea) (w 0x2f5c4ec81e9157a 0x190434b8071095a 0x232c44882790c86 0x120c3578add0d76)) (q (w 0x237c46a86b9119a 0x233c5dc8b7709c6 0x1abc1b688d30f1e 0x1e3e353847c84f3) (w 0x224646988cb04f2 0x237c2f184830f79 0x233446a84b10c82 0x131c26785a08f7b))) (q (q (w 0x233c56e87bd16ee 0x234c13c847d1122 0x237435c836d1196 0x120c26d42798d5e) (w 0x1f9c3f4878d0f7b 0x176c2718a2b0d9e 0x1a642a285490bb2 0x1e3c46a88d90c2e)) (q (w 0x233435d88cb11a6 0x190425686af11ba 0xdb435c82790d12 0x300c4f784da8f1f) (w 0x15242ed84831456 0x2ddc2718b870a8a 0x235446588d30f1e 0x237446686bb1186))))) (q (q (q (q (w 0x190425686990d5e 0xdb435c82790d12 0x224624189ac8f1f 0x27a43f387e90f1a) (w 0x17223f3c4ad0d32 0x5fc3d4884d0b66 0x18e43c5886f0ffa 0x12b424185a309b6)) (q (w 0x131c23e854911be 0x1f9c46c8b7709c6 0x19043c788cf15ba 0x232c46982790d12) (w 0x1aec46188d506da 0x1ae435788dd119a 0xfec17682d084f3 0x9e635b82788c73))) (q (q (w 0x1a260f0806703c9 0x74a3c5c3cd175d 0xef421f478f8116 0x1fa62328b288fcf) (w 0x17a20d7c0ed035d 0x92c1b845e9849a 0xa3e123828e86e3 0x1aaa354c5ff0d51)) (q (w 0x9342f646ab8bfe 0x121e22f84868bdb 0xb421b7c24b06dd 0x92416942d18492) (w 0x14a6231852885a7 0xdca146c2470519 0x117c24443738496 0xe4e2ff83928913)))) (q (q (q (w 0xb52356c5ff0d59 0x118425b42d58492 0x1ff623089fe896f 0x196a316c5fb0c59) (w 0x17ec317465b8bfa 0x276621b8b608c5f 0x2cfa4f7c24d1679 0x15245c149ff849a)) (q (w 0x17ae12685ea9653 0x187231cc24b0c71 0x17dc351461d8be6 0x12be22c84ae8d47) (w 0x187a15fc241057d 0x90c1af461f8be6 0x146e22d851a86bf 0x179213dc23f04f5))) (q (q (w 0x2cac4b045e5848a 0x2c7658e8b509657 0x2e8a4e7c24b139d 0x117c50e45f78bee) (w 0x1bfe37f800288bf 0xa380c7010005 0x1bec00146f98df2 0x1bee39882548007)) (q (w 0x952398c73304a9 0x1cdc12a47338e6a 0x95639c82548e6b 0x11a239bc77b08d1) (w 0x1fdc37144698efe 0x1b8e3f886e28e73 0x1c52391c7fb0e45 0x1ec438c47158fae)))))) (q (q (q (q (q (w 0x1c6e3bb871a8e33 0x1c723bbc7f30f69 0x1fcc3a1471d8fe6 0x1b8e3f986e28e87) (w 0x1cc237cc7f50df1 0x1fd439b47318fea 0xe3f180028e6f 0x1df2399c7e30e65)) (q (w 0x1f3c3db477b8fc6 0x1cd63e787348efb 0x1e62234c7cf08d1 0x1e9c37f477f8f4e) (w 0x1e063d387808dff 0x1c82389c7690e25 0x1da43a047218ed2 0x1d263b487488e83))) (q (q (w 0x1c023adc7690eb5 0x91c00b47018ed2 0x96e12d8016848f 0x5a126c24d002d) (w 0x92c00b42498492 0x96612c80168497 0x5a3b4c89f002d 0x22bc00b479990da)) (q (w 0x1ec645c80168f4f 0x5a3dac8b5002d 0x22f400b47b79096 0x1f5e45880168f9f) (w 0x9a200bc805002d 0x3c13440098012 0x4e0098268801f 0x1792134c8a104d1)))) (q (q (q (w 0x22b22f2c5f108ba 0x11942f445f19272 0x17b62fc85ec8fc7 0x27fa3f8c46513dd) (w 0x17fc59447f388ca 0x17ae23285ea8feb 0x1da2126c4650499 0x24e4134476988aa)) (q (w 0x1e6643c879884d3 0x1ec23d3c93d0f4d 0x25143da47b19292 0x1ede42b87b68f6b) (w 0x1f5a3e7c94d0f9d 0x204400b47d79282 0x17de12185f6802f 0x9e23fbc1fb1791))) (q (q (w 0x1fee46988cb0ef2 0x20162b685630f01 0x1902425c7b90bc9 0x1fec347886d8962) (w 0x92a44fc27906da 0x10ea450c00f0012 0xf3421f48ad881e 0x186430d8a4e915f)) (q (w 0x22c601781448c33 0xb4a45ac06d05a5 0x102c20388b985da 0x27be00680f7117b) (w 0x27fe21e87070cc9 0x1d6250ec08b1575 0x1b6446f4abb8dfe 0x1b4453585529653))))) (q (q (q (q (w 0x155453a84e0967b 0x235a59fc10d010e 0x138244fc89f1652 0x5f42034b29981e) (w 0x2d8620d870296a3 0x2e0e4d58ac30879 0x5ec0f180630381 0x2ee621684509747)) (q (w 0x71407483950211 0x17725e4c1e10382 0x170427f8bfb845e 0x307603482d29827) (w 0x10fc4e9c9d30da5 0x4c0048aca983f 0x13d43324c21801e 0x303e60784dc9847))) (q (q (w 0x3042612c08b09ea 0x4342ab4c2783da 0x2cf608d8b3c9853 0x10940e280c708a1) (w 0x30b632586409857 0x154a617c2f10cb5 0xc41234c318236 0x2cf61e28b3c9867)) (q (w 0x11063ba840d0881 0x187261ac7810f91 0x30de39887c78f8e 0x79261cc56f13e1) (w 0x19fc3674c3b813a 0x30f652389d10746 0x30fe1d186810da1 0x21c620c10d03c9)))) (q (q (q (w 0x193c3268a4e9887 0x114c18c8666988b 0xd5a363c3b30d8e 0x311e229844f05e6) (w 0x1f443f286c70da5 0x782363c7e50d9a 0x310c2aa4c49821a 0x108c2284c4389be)) (q (w 0x5b42d24c4b868e 0x1682627c4ad189b 0x199a628c515095a 0x20aa629c43f0e0e) (w 0x8ac46389ab115e 0x22be11781e90462 0x315621283d7177d 0x315e0f081550381))) (q (q (w 0x1872610c8d31841 0x83c21d4c598542 0x317635e8b7698b7 0x1f1a62fc35108a1) (w 0xf6c61047378e6e 0x126c33647c787c2 0x12843374c61893a 0x1dfc3dc4c638ce6)) (q (w 0x319e1a8867498cb 0x1a8a634c5e70c81 0x31ae36686d30702 0x31b625f84bb09b5) (w 0x136c02d80210e01 0x38428d4c6f89be 0x1e6a638c5510aaa 0x1554070851b18de))))))) (q (q (q (q (q (q (w 0x132c25b40e18aa2 0x9e4245846898e7 0x154463885150f2e 0x31d646d88c911a2) (w 0x31663668c590da1 0x114a436c65310d9 0x16c2574c7786a2 0x172a63cc4df09b6)) (q (w 0x78263dc43b1472 0x12d42d24c7d8326 0x31bc3c44c7f832e 0x12b426e4c6f98f2) (w 0x236c36b88de9903 0x1e8e3d185ca9907 0x237a642c6b71905 0x230a643c8c50db6))) (q (q (w 0x21bc0f886bb17c6 0x5b40c48193109a 0x321c46a84830b46 0x233456e8c83190a) (w 0x154429889e8990f 0x2aac53489d101c2 0x13c42e487a90f5a 0x2cfc0f04c898906)) (q (w 0x2fac5eb4b3f83c6 0x2cfe59f81e9042a 0x172c55e86550f3d 0x49c2aa8a630f5a) (w 0x230c2418b3f10de 0x16a464488d90d76 0x2b7433c8c8511aa 0x232444788dd119a)))) (q (q (q (w 0x170c0c485a7095a 0x235c13c847108e6 0x17146438c830db2 0x9e646f86db118a) (w 0x302255ec3970d59 0x64c426886f0b66 0xc640694b3f8312 0x1ba421d843903d2)) (q (w 0x1dd44638b210da2 0x2c8653487e50f4a 0x33c32a822d0109 0x2c841a88c6301a6) (w 0x138c27988070086 0x136c3fd88d9010e 0x12b4258889109c2 0x31fc56585a50d76))) (q (q (w 0x28f4641852711ba 0x2cfc36c88d70f42 0x1eb446f86db118a 0x9e428a855114c6) (w 0x233464288d50906 0x27459047fb95ba 0x170c021886f084a 0x13541b6879f1596)) (q (w 0x102c3208adf059e 0x1714349868f080e 0x235c36d88c50d76 0x138c2e588df0db2) (w 0x298c3d685a90b92 0x172446c84f3100e 0x16a42cc859b1912 0x154453187ad0ff6))))) (q (q (q (q (w 0x9e428a851f0a4e 0x19e464288d50906 0x237444788c91906 0xdba021cadd119a) (w 0xdb620482798712 0x1ae4641479f8816 0x742021c0430ff7 0xf141d14acb9492)) (q (w 0xda61ad83691186 0x2b7616781850811 0x14a2590c10101f5 0x1a9c07bc5a501ee) (w 0x2cfe23b85b70962 0x27ba5f5cb870bb9 0x2e0c46349ef81f2 0x21345618bf69707))) (q (q (w 0x235424185549587 0x1aec46186b70236 0x231c1028b8297ef 0x2d925c1c807109a) (w 0x2d964638b831586 0x2d92604c2c70cb5 0x18ec34b48af915e 0x108420384050b36)) (q (w 0x231c34c834d1842 0x1f9456183690da2 0x1e9453487750eca 0xf1408d86550aaa) (w 0x129456c882b0cda 0x177c2dc855f0b1e 0x11cc46988cb17d6 0x1aec461889f0a06)))) (q (q (q (w 0x10fc4e1855486d3 0x2b6441583190236 0x140c2ec8c030b1e 0x158c3cd851a8c77) (w 0x15542ab80950e02 0x49c0ea817102de 0x15bc5fb48cb93d6 0x232c437821f1056)) (q (w 0x2eb43b5872514d2 0x232431d85b9109a 0x7a4461889f111e 0x236c35d88dd1456) (w 0x287231dc043119e 0x20ac40381270ade 0x89411b823910de 0xda40f4863b118e))) (q (q (w 0x230c35b88d50906 0x235c46688dd0d76 0x236c36d88c50db2 0x10c46788df0dae) (w 0x1fbc3ba8ac286d3 0x157c2c786d31056 0x2e0c38389b08c77 0x18ea383c4e30a0a)) (q (w 0x1c1c2ef858f13ae 0x16e435b88d50c2e 0x236444f88dd172a 0x3024320463b918e) (w 0x18ec46d47078c92 0x10c46788df0dae 0x2adc0b5463b86d2 0x21ba447c44f02d2)))))) (q (q (q (q (q (w 0x232e0b68193184e 0x234e21182c70811 0x1f523e3c7c7111d 0x2aac53484df1886) (w 0x1f1c415856f0d8e 0x128c40388cb11a6 0x23742ef84e30a0a 0x233c5ca85b9109a)) (q (w 0xf1457c47c78086 0x1aec5fb88c314d2 0x1f1c2af858f1056 0x1adc46a84830c2e) (w 0x235c46688dd0c76 0x227c36d88c50db2 0x233c46f86d711b6 0x18ee1b488d90086))) (q (q (w 0x139e273864d0cc1 0x201463a869f13d1 0x29542f287b909ce 0x1adc46a84830c2e) (w 0x29a44da89d115b6 0x22bc3b5876f0ee2 0x233446e88c911a2 0x1b5c46d86d911ae)) (q (w 0x236402188cf11be 0x2352273c63b06d2 0x13d455984830d6e 0x20ac40381170116) (w 0x89411b823910de 0x236431d81e909ce 0x233436b88db06d2 0x10e46f8043119e)))) (q (q (q (w 0xda65f5857b0bb5 0x1692021c7fb0085 0x12dc2d244e7895a 0x5ac074810a8c77) (w 0x145461440e982d2 0x16f42dd847c8f73 0x192426a8c2e8f8f 0x1e1454747d58c82)) (q (w 0x14542d0478598f2 0x2016313847c8ff7 0x201e2d585610b91 0x162e2c9858b08f9) (w 0x12ba2c9c3e508a5 0x133c4d7482b8f12 0x194c336484d8a86 0x3de07b85a090df))) (q (q (w 0xdba44fc4110875 0x22be202840901ea 0x30b2462c7010f11 0x1aaa465c661095a) (w 0xbac1a946ab872e 0x23462718674919f 0x173a437cb8710dd 0x4540e848d59472)) (q (w 0x2366267847c91af 0x12ba4d7c1930811 0x842338519118a 0x137c070855100b6) (w 0x1ea45558a69135a 0x16e27885c90fd6 0x10e02186af1905 0x1bea462c4230899))))) (q (q (q (q (w 0xb424ebc5e50eee 0x15ac6184a1d85e2 0x29563d786649457 0x1542559c7c70b49) (w 0x27842e54ab794d2 0x186c137860693c3 0x2b0e0b681d28c37 0x75257cc6810745)) (q (w 0x38c37a4b65824e 0x11dc2ca4b838df6 0xe5c2274bf788e2 0x1142601c6ad0726) (w 0x18945db4c09842e 0x309e1b5840a9843 0x30a633087af0b9d 0x13a616c5690b9d))) (q (q (w 0x30142e74c2f8176 0x1ebe3d78666980b 0x77a618c4fb1732 0x4ec0f04c4382f2) (w 0x320e21581be98eb 0xe92642c1151755 0x29545cc4c878eca 0x17943024a5589f6)) (q (w 0x322e0ae81c69913 0x323637d8743057d 0xb8c260853706fd 0x68e0d281a30532) (w 0x2382171c17914e5 0x27d21bfc6db0326 0xf3447c44c18b66 0x27d618080a88a6f)))) (q (q (q (w 0x922647c2cb0815 0x179c3244c9180da 0x325619f83149927 0xb8a64bc4f30b99) (w 0xb3c20542e382f6 0x326e36d88e09933 0x32762bc83cd18f5 0x10ea64fc6d911e5)) (q (w 0x1bea650c3c9082e 0x11f2651c31b0642 0x952652c5c10b7e 0x169a653c31b0642) (w 0xe242054ca98326 0x29ca656c4091957 0x32be4778013001e 0x1022658c4f31011))) (q (q (w 0xd041884cb38312 0x32be0048cae996b 0xc4a65bc09f0629 0xb2c2044cb98686) (w 0x63409581e69977 0x2dbe2a18b6e997b 0xc5255cc1171571 0x8640f14cbf8686)) (q (w 0x2022661c17d1983 0x1b0a662c1e30142 0x10122f4c5e90d2e 0x62c5394cc786ca) (w 0x2ab426e4cc9831e 0x32be4778cae9997 0xd2c666c3e108a5 0x33461ed844e999f))))))))) (q (q (q (q (q (q (q (q (w 0xd145dc4cd38856 0x3356215844e9773 0x335e216842b195d 0x307e1938617183d) (w 0x1822308c6110519 0x185c4f9c6d313e6 0xadc254805099b3 0xaac14642b781aa)) (q (w 0x336e4e889e88953 0xc4266ec22108a5 0x3d42024cdf8502 0x2846584ce18812) (w 0xbe40414cb19186 0x32ba671c1c10386 0x1a8a672c3db07c2 0x1d643ef835f0db6))) (q (q (w 0x81c4244ce786f6 0x33ae325866499d3 0x33b6078802f0495 0x33be12e833715a1) (w 0xc1a678c7d10ccd 0x4f45b947538ea6 0x33ce1c4843496e7 0x297421f4cf585e6)) (q (w 0x33de078824a94bb 0x169c2d2854111b1 0x33e609e8aa891b3 0x1e7a16dc2db160d) (w 0x91c18b4cfb8592 0xef452e4cfd8492 0x103c102843c94bb 0x102c210836e881f)))) (q (q (q (w 0x135432d4cff8812 0x192450e86409a03 0x340e09e81e0943b 0x341641b813d1051) (w 0x2e02683c3291015 0x2e0618183a70576 0xc0a3f3c3270fcd 0xd1c4624d0993f6)) (q (w 0x1dac3ae83a09a17 0x101c03488b89a1b 0x343e17d865a9173 0x34460c680f303cd) (w 0x344e09f813b1461 0x305429485410b49 0x1400681449a2b 0x34662a085289a2f))) (q (q (w 0xdc268dc27312d1 0x1dc58343718712 0x132c324407580ea 0x13d460844cb8c86) (w 0x23404b88029a3b 0x348624184de9a3f 0x30a2691c4f50ccd 0x346c4754c2989e2)) (q (w 0x349627a88149a37 0x13c4665cccb0b9d 0x34a60938ace9a4f 0x154a695c4831571) (w 0xdfc47d4d2d824e 0x21d40fd880c9a5f 0x16dc2d24d31923a 0x1b6c4b94d338962))))) (q (q (q (q (w 0x16cc2e54d35920a 0x34e632a86429a6f 0x7a406a8a111a61 0x34f60938baa9a77) (w 0x102269fc4f109b9 0x343e26586431a1e 0x1d1a6a0c09710e9 0xcfc4944d438dfe)) (q (w 0x243d84d45903e 0x226a3c981001e 0x351a6a4c3390666 0x22826a5c3390666) (w 0x22626a6c3390666 0x353e484800f0012 0x7926a8c1930815 0x2a4a6a9c131014a))) (q (q (w 0x91c1884d55831a 0x9a400780090492 0xc440338c329aaf 0x4c6a74c338626) (w 0x35660c784089a9f 0x355a6adcce11865 0x356c2044d578026 0x220a6aec2c11ab7)) (q (w 0x3c3cc4d5f8906 0x220400988810012 0x3c009889c9ac3 0x22726b1c9210012) (w 0x134432c4d65814a 0x79a6b3c66f0cea 0x35926b4c12b0316 0x27843684d658146)))) (q (q (q (w 0x62c0c7889c93c3 0x248c241891a9ad7 0x35be35b86b91adb 0xc426b8c38f0809) (w 0x30ea6b9c2ad054e 0x2ab42e74d758436 0x169c26484b6955b 0x79a6bbc0f9096f)) (q (w 0x120c55b4d798152 0xb045a68408956f 0x35c61c38d70969b 0x2b426bdc21f03c9) (w 0x173a6bec2650caa 0x11dc2864d7f89e2 0x360e5c386749b03 0xa326c2caab09b9))) (q (q (w 0xc4c18880a5054e 0x36260bc8d029b0f 0x17042ee84d3038d 0x340e0c58d029b17) (w 0x29405080a3002d 0x363e05281e69b1b 0x149425b4d918282 0x27dc6c882491b27)) (q (w 0x365616582c90326 0x365e1ee83e30011 0x35e26ccc36f080d 0x2bfc6cc4d9b99ee) (w 0x208c34d881e9b3b 0x368603484089b3f 0x101a6d1c18f03c6 0x1cea676c1e319da)))))) (q (q (q (q (q (w 0x120c5de473b8906 0x34c26980849b4b 0x368c6764da78196 0x5a4585816099db) (w 0x113a022c131008a 0x4ac0ee4b0b8842 0x135c0414da98316 0x19226d5c1bf0386)) (q (w 0x1adc2f44dad8596 0x10846b98d568bd3 0x2d0c25b4daf8846 0xf8c2294b43801a) (w 0xc441658d669b63 0x36d62cd86969b67 0x11f265bc27f196d 0xc526dbc4ff0a0a))) (q (q (w 0x34e26dcc02f006a 0x61c2d24dbb8586 0x11cc6c04dbd896a 0x144423885129b03) (w 0x220443c8b7c8a23 0x36fe30b86628a27 0x17626e0c6df1111 0xc945224dc3970e)) (q (w 0x11f2522c48304e6 0xc644e44dc58a0e 0x371e0c485a29393 0x22326e4ca43060d) (w 0x15bc59e4dcb8db6 0x194c311847c967b 0x372e6e588729b9b 0x373e489856f105d)))) (q (q (q (w 0x374647c856f1059 0x374e414856f0f9d 0x37562b4856f1071 0x3754422856b12e1) (w 0x254c2bc88369baf 0x376e1ea84529bb3 0x25826eec4830c11 0x25ba6efcdd71bb2)) (q (w 0xc426f0c8430ad6 0xa1c5684de380d2 0x97417682fb0622 0x379e251804e9bcb) (w 0x29026f1cde30629 0x35826f4c4711782 0x22226f5c34d068e 0x7ac46b4ded8d6e))) (q (q (w 0x37be0518acc91af 0x33da6f8c363080d 0x37ce20384090592 0x19926fac5a90b45) (w 0x1ea43e885c90dd6 0x1bac2e44df79556 0xafc3a487889bf3 0xc1436d8061095e)) (q (w 0x193c6fc87b30e16 0xafa326c6650c9a 0x1e243bd874904a6 0x1842d784af0f0e) (w 0xc1436d88070b92 0x1f6c3ec870b146e 0x137c22c84810c9a 0x94e2788df709ba))))) (q (q (q (q (w 0x19361f28425089d 0x2844401821110f9 0x1f66165838c8ef7 0x75a403c4f111e9) (w 0xd2c6574a11812e 0x16e45124df7868a 0x37ee5bc85de9bf3 0x7526fec10502d5)) (q (w 0xf7c6fe4dff812e 0x4c453943df8b16 0x11942f64e018256 0x1fc62fc87f08bdb) (w 0x17aa3f9c5f90fe5 0x152435545eb8bf2 0x344e0a18d128d57 0x34c2672c3d719c9))) (q (q (w 0x8a4669477b8ef6 0x333e1198cce99a7 0x376201cc0390c21 0x8a432646119baa) (w 0x34c60998e008c9b 0x339a450c0131141 0x4c46ba4ce78cfe 0x37362fe8dcc9aeb)) (q (w 0x31726eaca5700dd 0x15ac60b4c5d8d66 0x34ee0e48d3a982f 0x35f246cc9f711b1) (w 0x97c0224d7d84ba 0x2d0e0c68b42808b 0x31121efc26707bd 0x17cc30c4c458bea)))) (q (q (q (w 0x228613488a08c33 0x33ea677c26519dd 0x1c0224cfb801a 0x30ae1168c2a808b) (w 0x137a64ec20f1939 0x376624184f3011a 0x1fa2700c4210d59 0x21a2701c60f0d22)) (q (w 0x353a702c97303e2 0x5e46d549099212 0x40e006842b0206 0x20026a7c4f31045) (w 0xf442264dab89e6 0x382623886589c0f 0x1792705c26b0629 0x1b6c4b14e0d8f76))) (q (q (w 0x17ec2fe866e9c1f 0x384e24189929c23 0x385612f86bf0515 0xbc1d886bb06e1) (w 0x38243174371800e 0x385e0bc8c749c13 0x30ca70cc20310a5 0x12b469f4e1b80da)) (q (w 0x264c30b89a69c3b 0x38860bd81e29c3f 0x4cc0f04e238146 0x389e10b8cd49c4b) (w 0x196a50bc0a1142d 0x268a714c6430996 0x33f2715c98f0c2e 0x35240078e2d8026))))))) (q (q (q (q (q (q (w 0x38be199833904d2 0x1f3a363ca690d8d 0x2614004800f0026 0x33ae56d8cea9c63) (w 0x38ce4af869b12c5 0xc4271ac483131d 0x13640424e378586 0x108c2108d5689b3)) (q (w 0x38ee07784069c73 0x2d4a45ac8b5080d 0x13e46224b53869a 0x260434d898889f3) (w 0x1a6c6a34c45930a 0x3c00987cf149a 0x93234dcc450012 0x17e4004800f0026))) (q (q (w 0x38f615d8404988b 0x91a71fc3611141 0x13d440f4e418026 0x1d9e39a87669c87) (w 0x1b3a6e8cdd111d1 0xb2c6ad4e458c2e 0x118423687069c8f 0x5bc3804e4988ca)) (q (w 0x6242d24e4b82e2 0x393e119844e9c9b 0x108c210834b1ac1 0x155a728c44f08a6) (w 0x39444014e5397fe 0x82443a81e9040e 0x395625a8c149ca3 0x102c20484291c7d)))) (q (q (q (w 0x396604f83169caf 0x190a72dca371afd 0x359a72ece2905ee 0x14546fa4e099c12) (w 0x398636c88849cbf 0x181a731c6d71111 0x1aec7314e658c2e 0xce466f4e63911a)) (q (w 0x39441f088269ccf 0x358421288490406 0x21ea728c4230842 0x30ca734c5690d72) (w 0x120c0704e6b832a 0x222c34f8e6901c3 0x220c35c887b0d5e 0x1bcc36b88890d6e))) (q (q (w 0x21ac43b866f0c96 0x10846b0834d081a 0x1ea45348aab0846 0x138c2e687ab0ff2) (w 0x223443e85b31ca2 0x382734c4251092 0x21ec2b486cd0d3e 0x220c36b88890d72)) (q (w 0x185431486251116 0x2aac53489d11cd2 0x138c2e687a90f5a 0x10846b0886b10ee) (w 0x212444685b30846 0x39a643e8e51084a 0x8cc40184f301c1 0x1b4c34f83c5104e))))) (q (q (q (q (w 0x29a43fc89d10de6 0x1ea43d587ad1556 0x1ae443d85690b96 0x2224441886b10ee) (w 0x192c229888b0dae 0x185415a86290c4a 0x103473486750ce6 0x22342d98e6310e2)) (q (w 0x35841a684251092 0x21f472884230842 0x15a4357888a9ca3 0x1ae443d848300b6) (w 0x21dc36b86d91112 0x223443e85b310d6 0x394444384251092 0x1b5c6f64e519106))) (q (q (w 0x39464468e511cd3 0x114c2ed82af111d 0xb2c7334e6d846e 0x39c611b84529cdf) (w 0x175436a4e7387c2 0x46c37b46ab8d56 0x311237bc3c50ade 0x2da26b9cd711ae6)) (q (w 0x3412036c06d00e2 0x10e2682c54d0282 0x4c4144e758e9e 0x20ec004883b001e) (w 0x3c00487d69cef 0x92273cc9790026 0xc1a73dc0130012 0x30d430f49bd937a)))) (q (q (q (w 0x39f6280847c986b 0x143273fce111aad 0x2341844e818182 0x3a1636f88f69d07) (w 0x3a1e0938115106d 0x22a23e0c2730f81 0x3a2600780130012 0x3a1c416811711d1)) (q (w 0x7cc0fb88149d17 0x3a3e00780169d1b 0x1e32744c9671d11 0x243d34e91948e) (w 0x25de4bb800f0026 0x2b3a6a3c0131a8d 0x290c26e4e9384e6 0x9cc4c84a43860a))) (q (q (w 0x49c4704e9591f2 0x3a5e35c86bb1206 0x3a665e8809713d9 0x120c74dc09709c1) (w 0x3a7e09383a49d3b 0x181a750c22108a1 0x3a8e367867b8cf6 0x782752c09710f9)) (q (w 0xc9c21e4ea7805e 0x4bc09c82489d53 0x3ab604b8ace9d57 0x3abe4b986d712dd) (w 0x3ac619280891591 0x13a3adc75b0fc1 0x249a05ec4a3017a 0xd523f0cb631356)))))) (q (q (q (q (q (w 0x24c45e049ab855a 0x16044ab88590b82 0x20f40fa888296c7 0x3ad619f84509d67) (w 0x2d161de8b450fcd 0x114275bc0a11971 0x87c5164eb9868a 0x3aee13f8314945b)) (q (w 0x78a75ec08903a5 0x22443d4ebf844a 0x275e35089d69d83 0x2d82761c5ab0f01) (w 0x5ec5184b61882e 0x33b40f04ec583c6 0x356a763c17d19db 0x3b1c43d4ec985f6))) (q (q (w 0x3b3602c82be9d97 0x16ae2d785ab0f05 0x3b361818ecd060d 0x3b0a2bac57517cd) (w 0x2846614be78b5e 0xf0c1dc87029d87 0x3b4604b887a9d9f 0x198a769c1811461)) (q (w 0x2a4a377c6cf0dde 0x149c5a54ed582f2 0x3b6605081e29daf 0xc4a328c4c30ca1) (w 0x26c5664edb859a 0x3b760bd8b8a959b 0x10940be821719d9 0x1a5c31f85a69dbf)))) (q (q (q (w 0xcdc5464ee18a4e 0x1a843674ee3867a 0x194c25886449dcb 0x176c2df8db69dcf) (w 0x304c5e08ee98bbe 0x254c40988591dd7 0x7a40fe81f903de 0x7d441b893112ae)) (q (w 0x2cbe2f18b2e9ddb 0xe9a621c12b1885 0xf845464eef84d6 0x1144229842d1de3) (w 0x389a779c22919a6 0x1abc53d4ef587ba 0x3be624d86749def 0x176a77dc1230de9))) (q (q (w 0x4040a34efd9782 0x3c0633c8afa9dff 0x12a2781c7250f1d 0xfbc5374f058062) (w 0x1b52537c1d10e52 0x28ca783c3e70c52 0x28ce0f081e30256 0x3c266218d531d89)) (q (w 0x28cc05181791461 0x28ce1098d531e12 0x36da784c547038d 0x3c2e2ed85dd0b12) (w 0x33325fec3db17f9 0x13c44f14ccd843a 0x1ecc397878e93c7 0x123c30f4f0d8b9a))))) (q (q (q (q (w 0x11f230fc6070c16 0x2b663398ad909aa 0x187a77dc11d1df5 0x16dc5e0461f8bca) (w 0x3c461ee844e9e1f 0x177a789c3190609 0x17045bd4f1596f6 0x240a78bc5dd0bbe)) (q (w 0x1f743514e0f9c1e 0x3c6e75088129e33 0x177278ec21d03c9 0x21ea78fc2230a12) (w 0x150c56c4f219d16 0x3c8e506830495b3 0x1912792c6d712bd 0x2012793c2eb05ee))) (q (q (w 0x195e33986750cae 0x2a32402c5011b89 0x256a6e2c34f0692 0x1b7c58a4f298db2) (w 0x234618c88d09e57 0x1b3c36985350d45 0x3cb604688128a6b 0x17625fdc5b917f5)) (q (w 0x18ac23e4f2f9782 0x3cce5bd85da9e63 0x3c9a785c2351e15 0x81442c4f3580d6) (w 0xc9404683049e6f 0x266436c89a69e73 0x3cf61df843a9e77 0x23ea55dcabb06bd)))) (q (q (q (w 0x1b9c5d74c9f993e 0x3d065b288e29e7f 0x2cd27a1c2c11acd 0x27b42e74b35864a) (w 0x3d160438a2693db 0x207a7a3c6d71251 0x29b474f4f498dae 0x395e0c48e5694db)) (q (w 0x10d27a5c6d711ed 0x3d36203840b05da 0x5da7a7cbd1133d 0x38c38fc0030e3e) (w 0x3d4e04b8ac89ea3 0x754506ca0d0611 0x3d5e36b89a29eab 0x74a7acc6dd1335))) (q (q (w 0x1b5c1af4f5b936e 0x5dc390879a9ebb 0x155a072c0e50a36 0x10a390c45708b6) (w 0x38c55d4f5f8596 0x30cc0214f618486 0xeec196843e9ec7 0x49c5ed89ea865b)) (q (w 0x3d4602b8f509ecb 0x289a20fc767083d 0x1b5c4cb47678112 0x120c5844f678db2) (w 0x3aee19d8eba9ed3 0x102a7b5cb4d0085 0x3db6165840919e6 0x2ef272cc2cb1cb1)))))))) (q (q (q (q (q (q (q (w 0x1206240856709d6 0x1d9a777ca471ddd 0x3bbc3944767864a 0x3dbe2b485ca9ddf) (w 0x325c2e585691041 0x219c6d58c2c992f 0x269c6a78c2c9ee3 0x325e64b8f710b66)) (q (w 0x3dc627984f11039 0x29347b9c6d70f61 0x3dde36c896a9eeb 0x22327bcc6d91035) (w 0x3df64448f7b8dae 0x26927bfc6d911f5 0x3d5c4d34f599eb2 0xef408d8b469eaf))) (q (q (w 0x20241de87fe9f03 0xb0419a83129f07 0x3e1e03f847c9f0b 0x20fa7c4c09710e1) (w 0x22327c5c8470db2 0x14dc4164e619cc2 0x2d9c4184537963e 0x46c4134b1f963e)) (q (w 0x34e25b3c54d1d16 0x1b5c4234f8d858e 0x3e4636b88429f1f 0x211a7c9c1171bfd) (w 0x1b5c4604f959f22 0x9a40078e7a9f2f 0xd241a788a09cf7 0x3e661bd8f608693)))) (q (q (q (w 0x351a45ac8b50809 0x23440f4d479302 0xc940468b169f37 0x20841df88089f3b) (w 0x3e8636e88f69f3f 0x31ce038863d18e5 0x35027d1c4f1124d 0x1ebc5e84fa5864e)) (q (w 0x3ca44b147af89e2 0x2f4451c8a0a9f4f 0x16c42d687829f53 0xc244dd8a1a9f57) (w 0x3ebe2d485cc9f5b 0x256a7d8c6dd12bd 0x1b5c4b94fb38dba 0x3ede36d88fa9f6b))) (q (q (w 0x34824dec9bd0c11 0x2eb26e4c2731b92 0x138c6904fb9936e 0x15a41df8c7a9f77) (w 0x3ef607385f698f7 0xafa7dfcaab1bb1 0x1b6c4114d439a86 0x3f0e15d83089f83)) (q (w 0x3f1637a829f0df5 0x3cfa7e3c2c7115d 0xb142044f3f8dda 0x3b4e0c28ed2858b) (w 0x1f5a7e4c0490195 0x1c7a7e5ca4d0db2 0x3d244114fcd80ba 0x3f3e36b899c9e93))))) (q (q (q (q (w 0x3a3e00480131d1d 0x23ca7e8c5b310c9 0x3d9c7ac4fa19f42 0x3d9e79289629eb3) (w 0x3f4e4d086db121d 0x7027eac07f0381 0x202a7ebc5bb020e 0x1b6c5264fc19f82)) (q (w 0x4400a8fd99132 0x1b843eb4fdb8016 0x1b5c4884fdd9132 0x2c0e58183a69fbf) (w 0x5827f0cf2303ad 0x8444004fe38092 0x37644c84fe58412 0x3fa609687989fcf))) (q (q (w 0x3fae5558a6901c1 0x26526eec2731bb9 0x1b4a4cac9a10db2 0x101a7f6c3bf0ad2) (w 0x1ddc6514fef86ca 0x130610484c09fe3 0x776098809d03b9 0x2a327f9c84d0381)) (q (w 0x41c0b54ff5884e 0x2400987b69fef 0xecc7d44ff9801e 0x3ff6241890a9ff7) (w 0x15425eac17b17a9 0x1f445348feb0a5e 0x13c430b805b0cce 0x359a02dc4830ad2)))) (q (q (q (w 0x1bfa7ffc66f05f6 0x394c3b150018122 0x400e5588b649ca7 0x214a802c2cf17a5) (w 0x3d1c496500783e2 0x402636d88fc9e8f 0x2142805c2eb1cf5 0x3ecc4af500d83e2)) (q (w 0x403e0b981d29f67 0x242c4878e451225 0x221437088729c8b 0x7c40fd8800a023) (w 0x1b6436d890ca027 0x242436d88c0a02b 0x1b8436c8914a02f 0x406e702888ca033))) (q (q (w 0x241280ec6d91cf1 0x31da80fc96b0dc2 0x1b6c4cd4c778466 0x200a80cd019121a) (w 0x21ca674d01319d2 0x341c4875021812e 0x408e36d89a49a0f 0x3f7c48a50258dbe)) (q (w 0x48c6a14fdfa04a 0x2f426a1c06101ba 0x39a444650278b66 0x40a60f6885a9cd3) (w 0x95a815c79309b9 0x3ae2816c461096a 0x7dc4184eb98846 0x83c413502f83fa)))))) (q (q (q (q (q (w 0x7c4412503183fa 0x80c424503383ee 0x2632819d033104e 0x370443950358906) (w 0x40de1a28ea09b83 0x204a81cc22117d1 0x3a3a81dc837041a 0x80c7fc503d902e)) (q (w 0x185c491503f9cee 0x211c2bc89a6a083 0x211c7c9888ca087 0x411e2d98866a08b) (w 0x258a824c4f112f9 0x269a825c8470ad6 0x3af443d5047a08e 0x1b5c6a3504d9026))) (q (q (w 0xd2c1168db0a09f 0x414e1168452a0a3 0x2712822d04512c5 0x17142e585cd09e2) (w 0x7ec1068826938b 0x200c0fb87fea0ab 0xf5451f5055a0aa 0x41660be8408a0af)) (q (w 0x40fc73b820310b9 0x20847f38960a07f 0x416e804892c9fcf 0x6fc0e2854b0211) (w 0x417e1a2844aa0bb 0x10ac6a35061845a 0x419635f8e12a0c7 0x419e0fb80971572)))) (q (q (q (w 0x34aa834c22d18bd 0x1b5c4c7906b812e 0x15ac0fb90670d7e 0x1a543ea50678d76) (w 0x4182836c5a50b4e 0x18a415c5061885a 0x41c61168bb8a0df 0x2672827d04f1181)) (q (w 0x13cc40f507389e2 0x244c36d89a6a0eb 0x3f3e7e789a0a0ef 0x3f7a83cc0971a4d) (w 0x10340e1507b8d76 0x25c27889eca0fb 0x41fe1b0904e93db 0x258a840c4f11f9d))) (q (q (w 0x421658a90838dae 0x419e833839b0d82 0x36163d484f31b09 0x3902843c2cf0c91) (w 0x390600782690012 0x70a844c6df1345 0x18946b3508b845a 0x423e12e834d211b)) (q (w 0x398a848c4f1110d 0x1b6c4235067a0ce 0x334c7475093905e 0x205e0fd9013102e) (w 0x3fe2618c3291861 0x42244894e8f8696 0x1aec35a8f56a027 0x211c35d8f90a113))))) (q (q (q (q (w 0x346472a4f91a0ce 0x2fa2833cf5918fe 0x287c18250958466 0x287c0448f48943f) (w 0x101c15d831902da 0xd842108ad51c0e 0x41ec68586bb209e 0x381e7c883d718ee)) (q (w 0x11327a4c85d1ff1 0x3fe61ab904f0842 0x231646282c71cb9 0x413c7fc84211c9d) (w 0xc047038f59118a 0x1fa47c883d720f6 0x1ea2462c6bf0d76 0x16cc2e58e079f7e))) (q (q (w 0x1b5c432898f103e 0x208c7038c969c9f 0x1b142b48e4f1326 0x2fcc844839b210a) (w 0x1afc35d907b07ae 0x3e444628ccf0d82 0x12c43ea80f6918b 0x8a42254e4f88ee)) (q (w 0x108c82f4ff9884a 0xf5c5f98ce8a0bf 0x421683d8f91118a 0x114c21084231d1d) (w 0x7c462a885d089e 0xf5c46281e9210a 0x1c7a462d07b1f22 0x398a62ac05d01ba)))) (q (q (q (w 0x16cc6d548c5918a 0x2cec1684dab9a9e 0x208c61889a085a3 0x78a59dc9a11c3e) (w 0x30ea618c0990322 0x1b5c5264e63827e 0x3e460c68c749d1f 0x413a55ac42d1569)) (q (w 0xbf426c5085868a 0x2f601480bc85fb 0x341226cc3010fc1 0xe6c5b347e1826a) (w 0x310e1098c4296cf 0x21ba682c2151db9 0xc41b8486f88f2 0x38ee0788e3a86e3))) (q (q (w 0x37a2081c2630205 0xf847364de988d6 0x3b7600690669cdb 0x1942568ce1115a1) (w 0x89c77546518bea 0x1d9e0fc87669dd7 0x2aca758c1f91d61 0x99432b4ab393ee)) (q (w 0x419e10b8bce8caf 0x40a236c46d10dd 0x11d46f44103842e 0x37a676e8fde90df) (w 0x393a56cce1115b1 0x37a47ba4e4f90da 0x4ec09f86bb1dbb 0x36ac6655089918a))))))) (q (q (q (q (q (q (w 0x425e2d485a5095a 0x1134203834d20fd 0x13cc26e50999a16 0x3f9c3668d9f2137) (w 0xfec30a8649095a 0xc400483b10572 0x108470880a90052 0x342c5999099088e)) (q (w 0x1ea455586bf0fd2 0x425c2e587ad13a2 0x64c84481e7010e 0x377c0f482170442) (w 0xc0483d86bb0d6a 0x367e462821d0b8a 0x36ae2e78dab0b95 0x34527f3c4f31a41))) (q (q (w 0x1964598509780d6 0x425c25b852908ee 0x1024205844706ce 0x64c0f38d9f183a) (w 0x88418085c50d76 0x41ec6859089118a 0x10142fe88a08cb3 0x101a56acad50c86)) (q (w 0x1964222907b0756 0x1b04462907b0326 0x10841a6904e8757 0x1966625844f08a6) (w 0x367e7a4903f1a6d 0xea403182490805 0x78c0f0905d005e 0x367c0be84251c2e)))) (q (q (q (w 0x377c36887ed146e 0x9a44608e310d36 0xecc1ea83d119ca 0x1aec35a839b0cb2) (w 0xeac62585c5118a 0x50c63e43a9a0f6 0x41ec46283ab0752 0xea635d8f588287)) (q (w 0xeae09f813b0491 0x18e43858f130899 0xc46d583b10f66 0x377c110821703d2) (w 0x21c15d821d0d6a 0x343c16783ab03ce 0x171435d86bf0fd2 0x41ec0a18e490602))) (q (q (w 0xeac0f380a9118a 0x1fa47248d0f059e 0x1afc180907b0d76 0x3d6446282210286) (w 0x11dc31d41438d76 0x14a625b85290a82 0x231483d81930285 0x101c469907e8287)) (q (w 0x11141ea83a90326 0x231483d86bb0286 0xeac125840a8287 0x78463a802f212e) (w 0x18e60c989f703c6 0x1aec462907b0286 0x18ee21190368287 0x39ea0a1c6c10285))))) (q (q (q (q (w 0xbac16942f185e2 0x367e1a58dda8cb3 0x1a8434f83cf09f1 0x1b3436986630cce) (w 0x13e60069096879f 0x1aec0a182251d5d 0x36ae5008d208cc7 0x50c7574ddb8cce)) (q (w 0x384c68f8ab88287 0x1b5c35f888d108e 0x1afc71583ce9d5f 0x1ca439589d115b6) (w 0x224194811703aa 0x207c45b8843133a 0x3abc4448947134a 0x3e521e7cf571ece))) (q (q (w 0xf3c7b38f138ade 0x1afc71a43cf9eae 0x207c42180891572 0x3d9c7898eaf1112) (w 0x8e411b8f571d5f 0x198e33181e90286 0x198a789c1891495 0x3de441146638d76)) (q (w 0x36ae6d58d229eaf 0x198a7bcc0971571 0x28f469046638d6a 0x41761e88b0aa06f) (w 0x165a83fc6630c71 0x143c2cbc5df1406 0x373c4815089971e 0x41fe83f8fdea12f)))) (q (q (q (w 0xec284cc421209d 0x176a1c4c3891c2a 0x200270ac5bf1e12 0x2f2c4134f0983e6) (w 0x22340f588689797 0xf3c5e586d7213b 0xbac5c98189213f 0x113c22883d506ae)) (q (w 0xd5e83f86630602 0x428644381eb10c5 0x427a851cb952111 0xd5e83f8357084a) (w 0x113c22883d12109 0x108c84c50859b3e 0x38c284fcd9f210a 0xd5a852c4230842))) (q (q (w 0xf3a1abc663213e 0x2224421881f03e6 0x108c2108d46879f 0xf3c6cf9085213f) (w 0xd5e83f866306ae 0xf3e2ee87fd01ed 0xf3c5b786d712a1 0x984736858f0b12)) (q (w 0x113c2108423209e 0x2dbc1e7508587ae 0x351c736858f0b12 0x108484289811292) (w 0xd5c1eb844f0846 0x32ca0a1c6630286 0x50c7ef4357884a 0xf3e5e085de8287)))))) (q (q (q (q (q (w 0x3c2c2da85b71b6e 0x4216215844a9967 0x3aba853c3d1209d 0x38c473b81eb06a2) (w 0x10942108f491bd6 0x312c853844f08a6 0x198c83f814320ae 0x2f2c0f58f089bd7)) (q (w 0x37ae6f58fde9d5f 0x3c262ed858917d5 0x114c17990991fbd 0x415c6f583d7089e) (w 0x50e35a81430cc6 0x36aa1ebc4f51a41 0x1c84497466389ea 0x177c5af80508e43))) (q (q (w 0x2d7e17d8e2880a3 0x36ae4ad856f107d 0x10a0a1c6bb0285 0x41fe0a18deb8672) (w 0xdc41168217014d 0xc446f182cb0866 0x97c021827d062a 0xdc61ea844d04ba)) (q (w 0xdc26f1c27d153d 0xdc683f8f590286 0x2b5283fc3670495 0x15a44824ad58596) (w 0x2b547ef50999206 0x2b563f4844d0666 0x39261658e491ab5 0xdc456a84491fbe)))) (q (q (q (w 0x1afc7ac81430086 0x108c1658e2886e3 0x1fa47ac8fdf15ab 0xdc40a180430d7e) (w 0x355c32a8f5886e3 0xd041e88ad11c22 0xdc45a98043154a 0x3d621e8c6bf0286)) (q (w 0x10c7088e391bc6 0xf4422383710286 0xf467048ad086e3 0x113a1b8c3711fbd) (w 0x2b461998339214e 0x1fa45688ad51eb1 0x108c1ea904e95a3 0x2b44570845108a6))) (q (q (w 0x2b462b48cda87ab 0xdc435f83d50085 0x40a443e43d58286 0x3f7a56acce9102a) (w 0x7ac44143d587aa 0x379c0b54b5390be 0x2b8473f4cdb8bbe 0x33a682b80430682)) (q (w 0xd1c2288de50085 0xdc41ea8ce904ca 0x15a44b141438286 0x1aec0a1437192e6) (w 0xf562168a788287 0x268253cd0a11081 0x1b5c4d34ce98dae 0x379e0f5885a9bcb))))) (q (q (q (q (w 0x50a704c19316b5 0x22c41141438d82 0x7ac4324e7f911a 0x3ddc4b950299086) (w 0x21240ff88029eef 0x35825e5ceaf1796 0xd1473b8f4903d6 0x15a47444e779796)) (q (w 0x25b2757ca8d1c62 0x415e4cf895d0ad2 0x244a850c4f11779 0xce422950a7a132) (w 0x42ae1a5844aa153 0x3b6a856c2c11cf5 0x9247144edb8136 0x20a41e68c1ea15f))) (q (q (w 0x42c63d3889d0f6a 0x40c443a50b39bd2 0x37a47b950b5a05e 0x377c85980429ee7) (w 0x2032859c1430b8a 0x18e485a50b7841a 0x50c859863983d2 0x263c02d895ea167)) (q (w 0x3f3c36b88b7128e 0x101c17682d30c62 0x2cec26c81950816 0x2daa02dc043001a) (w 0x854145840704be 0x4ec0c58c750762 0x3a64444428b86ce 0x1ecc39790450dae)))) (q (q (q (w 0x3cc5a585a90b96 0xc2259dcfcf021a 0x1d425b5c3031f4a 0xec41358b6b1cb6) (w 0x65420582bb1676 0x50c02d828b1f9e 0x377c859804306ce 0x62c63a405b8b8a)) (q (w 0x42cc02d81e9216a 0x4104369405b8286 0x1eb43ba89d11416 0x420431c85cf0f66) (w 0x16c1d980431f9e 0x17146ef81431fbe 0x35941088d8c80b7 0x18e61658d0e8517))) (q (q (w 0x65420582cb1eb1 0x3f7c02d8edd06ce 0x2cee10a8c7480b7 0x16e36086bb00b5) (w 0x2a525b5ce5b0ee5 0x2dac21e4d8d8436 0xd9c0ca8407081a 0xc9c3608de91eea)) (q (w 0x396e02181431e8e 0x3df276ec6c11bd1 0x7f476e8f75152a 0x3d1c02d8e5b03d2) (w 0x343a02dcfcf0286 0x1fa41648f59165a 0x3d640ca86389cb7 0x16c3f48e5b1eea)))))))))) (q (q (q (q (q (q (w 0x2c5436b837080b7 0x15a42e2839b0d82 0x1b9c54d405b80b6 0x1aec02d46398dd2) (w 0x2845e6405b9fbe 0x16e35d805a9537 0x396e15d840d162d 0x92276ec40b080e)) (q (w 0x3e96204840706ce 0x3fa2675cceb0c89 0x342421e4fe98266 0x14542d487a29a13) (w 0x24a23d1c5a70b4a 0x42dc41850418dbe 0x7a47128b8b2103 0x1e647f481e0a167))) (q (q (w 0x80c4184fe99052 0x5ec0f288530266 0x21d285bc06703d2 0x4cc4125007a00e) (w 0x2adc3d450b982f6 0x2f4e1668bd2956f 0x102a85dc227037d 0x102a85ec2cb06ce)) (q (w 0x42fe4fb824b0492 0x43063d48aab1121 0x401c10481fd1091 0x248c0fe8882a00f) (w 0x3fa61078fe8a187 0x431644e81fd0f31 0x2862863c1870306 0x12d44cc4a198146)))) (q (q (q (w 0x1aec4d18d150dba 0x20aa864d077001a 0x2f44448870118da 0x2aac51b80910906) (w 0x10f413a876b0ee6 0xc9c76e8d090c62 0x252c45d88dd05a6 0x1f3c06b89611322)) (q (w 0x268a13ac40b0576 0x42f44cc86dd0d76 0x103420582ed04ea 0x1f3c4a68fa506ce) (w 0x267c0a1892b2192 0x43045e8427580b6 0x168c2d385a9095a 0x1f3c13a90130a4e))) (q (q (w 0x26444cf89612192 0x1f3a13ac6c100b6 0x9d402d8195032e 0x9d435d901284eb) (w 0x34143e7427580b6 0x219c410888b1c2e 0x7a4104821103fa 0x50c02d892b04ea)) (q (w 0x9d604d8cb880b7 0x92a1c4caff0711 0xb2c205864908c2 0x9f4188482ba17a) (w 0x1954677427d867a 0x1c40068d1490cf 0x22464fb8fa50812 0x318c5f682ad0761))))) (q (q (q (q (w 0x18f4827826108fa 0x1484205838905da 0x3e9485f836701e6 0x27dc2d185a518fe) (w 0x1fa47ac886d1fbe 0x1b5c64e88429177 0x4b42aa90451ada 0x10d246ec10d0756)) (q (w 0xbb407d83890376 0x411207dc3670816 0x1cbc53488dd1e4a 0xeac2e587b30f52) (w 0x3ec0968ddf025a 0x42fc20683670816 0x27dc72a8fa50d82 0x16a40218fdf1eb2))) (q (q (w 0x50c2e2805b1176 0x384c36b8e3481f7 0x3d9c2b489df0aa2 0x16a407d85150d82) (w 0x20aa07dc05b1176 0x3f7c7ac80fb17a6 0x13425540fb8fd2 0x1b6c7fe412d8c56)) (q (w 0x1aec07d43679c26 0x24b42d9885281f7 0x2cb40ca8f749177 0x3f7c7ac87e901f6) (w 0x23764e487b281f7 0x372a07dc6bb01f5 0x83c3ff49c9812e 0x4cc5c589df8422)))) (q (q (q (w 0x22725c5c1e92166 0x31d40f08b8b1fd2 0x42e25c5c1e90392 0x42dc0f28209041e) (w 0x1eda5f6c1e900ce 0x2fb444e817f0412 0x1ede0f48f911716 0xfb444886d71451)) (q (w 0x3df2448c9290d82 0x1edc803889103fa 0x224482088fc9123 0x3702514c14301f6) (w 0x1edc4488a2903fa 0x431c35d814301f6 0x3ec0a187b7200e 0x214c103880c81f7))) (q (q (w 0x7f449047b79fca 0x12c73e48919102 0x26c5748fd701a2 0xd0c008827500f6) (w 0x28a61c783b084eb 0xc5418b82ad2159 0x1f94377843895d3 0x1f144da87750fa2)) (q (w 0x340cb8d148873 0x2e2e16583528ddf 0x2fb62fd85fd0cd9 0x16921d7c3af0815) (w 0x1222259c4b3032e 0xc9c3a7449d893a 0x14945a5474f9416 0x33be385830898c7)))))) (q (q (q (q (q (w 0x15665bc85590d4d 0x3c8268ac33118a5 0x64c6764b6796ce 0x38d610287fe9b83) (w 0x2f2261dc1411875 0x147c6ea4e7d82f2 0x82c4004dd588ee 0x1fd42274f218402)) (q (w 0x38d671a88249e4b 0x79a7bac259215d 0x9347ba4f7d9a2e 0x308e1988c229eeb) (w 0x2e2a7ebc2a708a5 0x190c33682b105d6 0x1b644b14b8b8ce6 0x3ff610f85da9fd3))) (q (q (w 0x1ed2809c2250bb5 0x2bda820c18b031e 0x4116229845115c6 0x25164be894508f9) (w 0x2e5a856c1311af5 0x2ccc0f150af831e 0x5a41c8810aa167 0x1e452750b782c6)) (q (w 0x38d203bc1a500ee 0x2c7c47140799e42 0x248c74988e2834b 0x2002527c8751a82) (w 0x21f271ac1f903de 0x3a3682a88391d1a 0x3c864b581fd1249 0x221282ac2111035)))) (q (q (q (w 0x10ac78850b99e42 0x20c40f588749e23 0x7d441250bf90a6 0x2494107883ea183) (w 0x43261a580d4a18f 0x173282ad05512d5 0x13cc0468d859b0a 0x20e41058814a197)) (q (w 0x83c45449df93be 0x433e1a68db0a19b 0x177a786c4f31e19 0x9bc1d250d18a0a) (w 0x45474c50d38786 0x334c46050d583ee 0x208c4239071199e 0x43060f790c0a1af))) (q (q (w 0x5a86cc3391b61 0xf8485450db811a 0x334c1ea8c452153 0x141460050dd8452) (w 0x431e863896a9803 0x247442d81ef10f9 0x29840e85007a00e 0x277c840891ca1bf)) (q (w 0x434611c90d0a103 0x10fa870c79d1105 0xd2c6d850e38a6e 0x209c1008848a1cb) (w 0x24b285fd0bf2182 0x33c2860c86903de 0x33c64ed84f50652 0x2022873c273154d))))) (q (q (q (q (w 0x2282874c81904e6 0x4232875c3650582 0x43ac203508d84ba 0x285445e50eb8812) (w 0x1ec03e82d2a1db 0x2bbe0be8aeea1df 0x20a2878c5371ce9 0x4546ff50f39a0a)) (q (w 0x3fe61f08ff8a1eb 0x356a87bc2c90491 0x43e621d8319081a 0x321287dc1f91105) (w 0x9cc47a50fd812e 0x54c0df50ff931a 0x29865308dfea203 0x440e28282230bbd))) (q (q (w 0x1d4a319c6331b7d 0x203426c84f5011a 0x4545305105924e 0x21241028802a20f) (w 0x2f3609a8bcca213 0x222a87cd0f9087d 0x21c2885c97103fa 0x441a886c8eb03fa)) (q (w 0xf14530510f84e6 0x38d48845111822a 0x444e1568d46a213 0x433c55a8f111a8d) (w 0x400e8018d209e23 0x21c2867c3130085 0x2c0a5b3ce8b16ce 0x29942ab511584e6)))) (q (q (w 0x44662418556a22f 0x446e01980290955 0x3772643cc870f49 0xc4146511d8f7e) (w 0x44861398eaca23f 0x3c161888f050625 0x21ec4748e9312b1 0x3b0676088129d27)) (w 0x1e0a891c08b03a9 0x43522b9c5730aee 0x5778b66 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(28,109413622153383),(33,1425454),(34,55616823422433217888854151),(38,7822338328240803946633),(40,557135888315051691075982991500),(45,9150666050926625734753),(54,133605092581515),(55,1053963273178284226),(58,16616688715103144019930474951534026758),(59,212523165492193875645485026686786584676457498682802193),(60,702645114417717281),(94,114910240563337),(112,56831271426894235268499945912483201058),(114,34457485285851971472023562),(116,534854176828936409132123234440),(117,121508115734677),(123,1089992070465749194),(125,9150620989088540336225),(129,7121258451406152687760),(150,40047374898444427758836872034806734993),(161,16644579511),(204,878304192523108507),(209,212523165492200682788326650029407069528578917757329434),(210,9150449851754151936057),(215,116560246309013),(231,299598114081900267279946555406),(238,5903674260600472608903),(291,873790146729820294),(292,873792345753075846),(293,873796743799586950),(294,124804368777350),(297,2535581006945450583438105581576206),(298,14905419600110310195234),(299,873791246241448070),(300,873793445264703622),(301,873797843311214726),(308,107214464712872),(314,4888625268034374978970069171839115),(316,1089975025887764626),(317,10847144907794660253702),(318,1085468127255675049),(325,58034896418080613427060769),(326,1035927981128999046),(327,1035927981531652230),(331,98417029406867),(347,70427603630808318149271692),(351,10994736881380184383498),(354,846779545893945483),(360,6862972516324592582815),(361,1053937981860438154),(362,1053944579064422538),(365,16616688737389691836617105506075492358),(369,6715331001493094449206),(376,1067478468093370536),(382,130302598029450),(406,11806208971389213605905),(420,8892357563211104788625),(427,106115422830749),(431,11289920815357093109778),(435,126456320155719),(436,72846193360509896198996128),(438,73146911988722182323912850),(439,1089971177462849682),(440,1008923972597653593),(441,1089973376620322962),(447,819742553758736438),(452,467997858884264306003884032134),(454,134702725243050),(457,136355885252793),(468,1917111),(469,7158160953350030549130),(471,842273747041992855),(487,68917073689727917956006041),(488,74962293200719305290121384),(490,869290946961080477),(491,12322934004626560786446),(495,616555801939071663091001532552),(519,11806208973588706598929),(521,7084252354570109820987),(527,2515266397298923014271456770277404),(540,888878731603387024313852297264),(544,15975731583899931115552),(559,8892375605098747134086),(564,14794739153262386675778),(566,8892389116998885998797),(576,436896997509955606),(579,117661167575174),(580,126457260597382),(590,128108541304966),(596,1049465169229701254),(599,1486246156249423882),(601,120960037904523),(603,128656954572938),(608,4612122915974116999197),(612,14094540954),(613,129207784546474),(620,1080969473349263407),(627,14765211723),(630,62870046267194771252543623),(636,8929188004810353401995),(648,131956429430928),(649,1013431425616298014),(653,1522279351851835410),(660,8929278091646307811466),(666,931043344219167655751412285492),(667,1116992773347090489),(684,8670996659068152242370),(685,968384981230633102),(697,123314123386405014953541657),(698,1585333595798052896),(699,309519165554665256118728761369),(702,8412692696941886718105),(705,3481903),(709,9187505488733100589209),(713,1121502421899804825),(715,74961702814824861019668632),(725,123315045737123898500644930),(744,299616551934913576221182001177),(754,194621209395299),(756,5030641769895663112414069523923122),(757,1859799),(758,16242262243),(760,125903880405126),(763,4316799350066922192914),(776,1008923974476701785),(780,2454431560583041301546289728946210),(781,13208413748962376736809),(782,13282160193960348811304),(783,59822521789457141373682874577469112358),(784,9187528005075795230806),(790,1117024664621465800),(791,1117020816129196200),(793,111225640025577310462435376),(796,37783248837967956473675808),(797,869297544030838929),(806,1121502422637977753),(808,307042076882487431396084695084),(811,75264524556531677361733805),(812,1053939631262097546),(813,131957301805228),(817,34155991790799199368519694),(829,13208395741161340067878),(836,87971601760395),(845,9150675030637351862389),(849,13724936101522781667380),(851,129207717478605),(852,136355885498580),(853,616567288136508743590943850657),(854,136355885252788),(867,849285203524070375709834149968),(881,1751968432419323962),(887,1089988771125354635),(890,14351864145614343323654),(891,4464580488031405129753),(892,14499438098204019736582),(893,14315123789751604543522),(894,2312442300355490579888528234397714),(895,14942159955973048975366),(896,15089733908562725388294),(897,15089887040847405711394),(898,1896113853172211750),(899,8855495625551522644155),(900,1932097572630560800),(901,3547439),(902,750248187656341085507639566350),(905,3350793),(906,3481873),(907,3514641),(908,3514649),(909,3547417),(910,3186971),(911,163425615864559321056148537350),(912,188030850195478),(913,3416349),(914,3383583),(918,3514655),(919,3547423),(920,14499591230488700059682),(921,14647165183078376472610),(922,14794739135668052885538),(923,2271889873848535144671761798807592),(924,1837536825339363386),(925,1860043276859138070),(927,1540287703315832914),(928,3350823),(929,3186987),(932,3350827),(933,10551974489564368805902),(935,34154552733070276633559054),(937,34155991687194967395319822),(938,3186995),(941,3055923),(942,3383607),(943,1400655222267117600),(946,3547447),(947,2398346971400487747601),(948,80273610948675),(954,3547457),(955,3187043),(956,8966144556550051135682),(957,1008911880251637793),(958,3285347),(959,3318099),(960,14942313105852063088706),(961,15052993570294320398402),(962,6774587281134231325916529580097602),(965,36574286084320138514137113),(967,1288047087694594065),(968,3514703),(970,3187027),(972,711649014735487006),(974,13208413754460270772294),(975,8929066404872709161106),(977,61056435924611024069853206),(979,1035908187906162790),(983,4169432588352093552672),(984,1089951383434608754),(986,1080944184179867760),(987,864776900026572833),(988,1540347081171591238),(990,1504258906229702730),(991,2941263),(992,31435871654542306642878486),(995,1026942224498704541),(999,1116972981198831736),(1002,1080993118353596618),(1003,1053922586415644778),(1004,1103511113872875695),(1008,968361341193633816),(1009,15705358563),(1011,96718234826095207838384153),(1012,16242229475),(1013,29319845722928921377816598),(1016,2040035),(1017,1859767),(1018,136355885326525),(1019,436897544447148049),(1020,3416445),(1021,14765604947),(1022,1026940026280878283),(1026,8892357580805304238225),(1027,1080963972637270070),(1035,477896845173195353846318374943),(1044,684627416971264024),(1045,581900129672843494267743715462),(1061,222109000089699),(1062,1026942225639678146),(1075,9150670557278186627245),(1078,132506923581645),(1079,1085491218744606873),(1095,66801121396443998319747208),(1096,1031429878388105249),(1098,450658537199416747288189943862),(1100,837749804301860922),(1102,864771402066083904),(1103,11806479192865622130720),(1104,1026919683100868776),(1106,64684431147823790921138262),(1108,1008886590141939808),(1110,11806208973589243494429),(1111,8929070911221921120426),(1112,7896026202252887867535),(1114,8633923006042299809964),(1116,70729060331475776753057935),(1117,864776896872423488),(1118,8633918497494601515146),(1120,98967590600828),(1122,869295344000442415),(1125,111229846392136172734906443),(1127,7084346957107501006992),(1128,132506721067057),(1129,1058452027854921882),(1130,1445708812606111776),(1131,10551785325185745502233),(1132,1026935627563204762),(1134,1589867979603378208),(1156,837768498281513018),(1186,1080980472493310064),(1211,1035926881885814886),(1226,16108044400),(1236,13429788191944845393964),(1237,8855301948225745174700),(1238,1504264404458881094),(1239,103366643761311),(1240,911181903773496907051444265040),(1241,11142049619144025038865),(1242,3383655),(1243,2629919),(1244,1445673074652561430),(1245,2548015),(1246,31435871654537908059422734),(1247,9150621011629736509529),(1248,69518842983037269615321177),(1249,2810177),(1250,106394622792095407274688544),(1251,1616858794464968760),(1252,102265184968719),(1253,2941215),(1254,1292568830941724704),(1255,7121280982050149761170),(1256,3449209),(1257,1445722007819452472),(1258,1445722008624889912),(1259,20771641895413779856041442210100871202),(1260,1080959577744744497),(1261,3383599),(1262,1697874653785276430),(1263,1008889889078911009),(1264,36574286124867380446691360),(1265,36574175471427282584993817),(1266,36574286124865180886564896),(1267,12986944725439260139551),(1268,13872496542763753201752),(1269,10551929453568162258970),(1270,34155733468806181718056982),(1271,1053958323832209555),(1272,1896081971361808440),(1273,36573843430029008950460454),(1274,648596970684858415),(1275,1597594),(1276,3481959),(1277,2629935),(1278,3088695),(1279,34156139261156903793066016),(1280,3023183),(1281,123709354016928),(1282,1058448728514674830),(1283,11142297321521979711530),(1284,103366643630123),(1285,11806425149669892284448),(1286,1292558934397468686),(1287,8670739917045080899614),(1288,1288055334031802390),(1289,1020099166546597742856454406176),(1290,8965991420966902775942),(1291,1013406134097330321),(1292,7932924206644854997131),(1293,11437526296992653131814),(1294,8670987639222433071242),(1295,14508844018487257410519054),(1296,1013416029701980302),(1297,1013430876934512793),(1298,8412728728487013384346),(1299,19647258394216945615552526),(1300,6973693518111768363158),(1301,12618009843415447429145),(1302,1013424278857834649),(1303,5903674260600472125494),(1304,963850593868234838),(1305,7895994680904189681750),(1306,55011991514685236757053486),(1307,3514721),(1308,2892097),(1309,1445708812874547232),(1310,3481935),(1311,1085473625417785504),(1312,1085491219751575712),(1313,2951812344557387202574),(1314,255041945181136770822800809998),(1315,3449143),(1316,1292586425543950368),(1317,869297544366366874),(1318,80273610948732),(1319,4665429632826924035383116312084502),(1320,1080994216724144288),(1321,64080595611984007657504902),(1322,34156139337730741036646417),(1323,1802435),(1324,1445722008624758840),(1325,2629943),(1326,19647073926779507122053142),(1327,2810167),(1328,16926990828142991851642902),(1329,3449175),(1330,2810143),(1331,26599578080260235488083990),(1332,3383639),(1333,3088727),(1334,10588822942266880737311),(1335,151046518514938761147261861910),(1336,1292563332980850710),(1337,819735405792378934),(1338,2810191),(1339,1508754259519782934),(1340,8855148809893817745441),(1341,9150548936445525671993),(1342,9150593984536427307062),(1343,1013428677173059743),(1344,9150593972441799458873),(1345,64684652643872754857623598),(1346,869296444452053116),(1347,7121294495598213537916),(1348,869293696008290350),(1349,869297544769192109),(1350,963869287847886934),(1351,14315123807345938333762),(1352,788217906391629963),(1353,720663361889706131),(1354,842261101920067731),(1355,475417337985124352786172477498),(1356,1589797059895279630),(1357,788217356233130129),(1358,102815008735374),(1359,1058448728581857446),(1360,842269348257251467),(1361,1062978718233223343),(1362,1085473625686343855),(1363,19647258394225192422604814),(1364,87971601760403),(1365,3383631),(1366,1508759207389298720),(1367,3579064711052024610830),(1368,2744607),(1369,1026931779137937562),(1370,1085473624679514269),(1371,1589827299216908370),(1372,26599578080260235488075790),(1373,2312358120432819174024336059219974),(1374,136355885252797),(1375,954867036932235413),(1376,85766269542459),(1377,1288114707726852110),(1378,1053928081825734717),(1379,13208413754460270542886),(1380,19647110820264355939139598),(1381,29319845686869884500394006),(1382,842269899086766219),(1383,14508844000472858901004302),(1384,127243907148985244444270679),(1385,8486340030308973068315),(1386,1008893188419747873),(1387,1117018616703426774),(1388,8892326058356624605360),(1389,3481969),(1390,1058449279075721355),(1391,129206173802669),(1392,106115020226720),(1393,1116994424628682904),(1394,11806208971939372072977),(1395,10335445067),(1396,68915671633582329186009230),(1397,8892384587557446713513),(1398,716158662750707862),(1399,968376734893449369),(1400,1116998273120780461),(1401,564565645425489045818807885974),(1402,8412683687543608795336),(1403,851282596570955932),(1404,93696068076206599713513494),(1405,7651246166),(1406,117655395418198),(1407,102816753819802),(1408,102815075917966),(1409,16624574905800796888285198),(1410,2028448957264014187361744988487686),(1411,2028404384168011861222355525255174),(1412,13208332681418425950255),(1413,869297544769216672),(1414,3914968098695956487066825440510088),(1415,9150639008432972570679),(1416,16711041110),(1417,8053997654),(1418,7651115062),(1419,19647258394225192691040270),(1420,1008927826727501980),(1421,1441255788969918496),(1422,8486322025257252348046),(1423,1116998270905163831),(1424,63475173277808086433841299),(1425,120960373448863),(1426,972895731106103367),(1427,13872496542762075086873),(1428,2730433392477196206094),(1429,74961296747737513472761911),(1430,129207784136843),(1431,129204025663587),(1432,8892393616199057277072),(1433,129207784038539),(1434,96718529974000387191210001),(1435,1589837195895308344),(1436,7084261359569871495198),(1437,6752224489640446550161),(1438,4464634531228745654297),(1439,1090000317541171405),(1440,118211057508499),(1441,128653599170707),(1442,279794095952431733781381193750),(1443,19647258430258388293386262),(1444,68916704763853643288092819),(1445,120960373448851),(1446,842269349196808334),(1447,96218677321870),(1448,846779546229530781),(1449,8486213928416270622745),(1450,58336906516558436010918024),(1451,1085497268072218825),(1452,8560329705973257412745),(1453,1013416029702013078),(1454,96720965453179301778620448),(1455,8855504637700055998634),(1456,123617277192009961460531234),(1457,8302030247994227081244),(1458,10551929453568162258958),(1459,963870386419859479),(1460,133605092835482),(1461,1445717609303179296),(1462,3449191),(1463,8412728729038313029826),(1464,8412710712439907877058),(1465,118208171499662),(1466,8855301946026721869968),(1467,74962293209726508034818248),(1468,8412728726839155589314),(1469,9187505493132019597506),(1470,1026944424931295426),(1471,13872496542762007986201),(1472,6288294749438710112992674367979542),(1473,16616688715106468934918845048620662790),(1474,74960522106096258303393944),(1475,8892357587952331268290),(1476,8597209675625951494338),(1477,596758434229898198144056254608),(1478,123709555318944),(1479,9150598488137598763160),(1480,1094477526070542490),(1481,869297544030929050),(1482,123709823721632),(1483,1013397337668722827),(1484,12987016787981636993041),(1485,1657386792527863856),(1486,1013412731167121555),(1487,12986944727638752886809),(1488,1400655221998616608),(1489,8117288055794293702795),(1490,26599578134303431016529942),(1491,12359863512773765292057),(1492,1013430876196315281),(1493,16926990841650492131688462),(1494,11806479192865420607517),(1495,36574286084320138514333728),(1496,103366643826847),(1497,8670992143371883397274),(1498,8670992147220174094495),(1499,1085497268139204777),(1500,869289846577012881),(1501,4169401060405654667278),(1502,29319698144468883111936022),(1503,869298094524833945),(1504,8412728726838417309849),(1505,7626978365443625745080110658355225),(1506,29319698112917294823981078),(1507,29319698112917294823981070),(1508,544757696257681158551681302668),(1509,711654513233231905),(1510,968361341327909006),(1511,87971601817742),(1512,1585329197751697440),(1513,129207784300683),(1514,5866771764703841624203),(1515,3579064711052293357600),(1516,102815746965565),(1517,1292563883072307222),(1518,16926990841650492131721238),(1519,26599578134303431016497166),(1520,1657386792527921249),(1521,26599578080272879938953242),(1522,8966176068551893532811),(1523,122408351372412926619615298),(1524,869295894494970001),(1525,72846193360509895997669536),(1526,16175112400),(1527,869297544366383261),(1528,1085481872358973600),(1529,869297544769020057),(1530,869291496448458889),(1531,1117015867454570701),(1532,129206173646947),(1533,123709018054801),(1534,1013416031648391321),(1535,3514711),(1536,1013428676904296593),(1537,1117027411990945952),(1538,36574286156395326617550880),(1539,87421510336545),(1540,869298093987979421),(1541,3579082725450802528270),(1542,914284056844427281),(1543,2951812335760220307470),(1544,2951794321361710825489),(1545,123708816728209),(1546,115462278439051),(1547,3579060207452397232153),(1548,11437373169657520209951),(1549,36573843362462369485094944),(1550,1053937981860438159),(1551,299615645461891771489036132384),(1552,1085497268072095913),(1553,1657386792527601681),(1554,4169297444625050714129),(1555,1094477525197996179),(1556,4169450606599229603872),(1557,66498631687124958158471313),(1558,12987052816778589241376),(1559,7379494858986439647366),(1560,87971601719435),(1561,7158129430352400441490),(1562,2434166482744992868098160277864488),(1563,2271889873848535090615370251567138),(1564,15532703509395867631641),(1565,968361891486376071),(1566,127243907144476693860114454),(1567,7626953570371634206016490371997718),(1568,87971601694743),(1569,716158662683549838),(1570,124806650757288),(1571,72542670448848202592682128),(1572,87971601793047),(1573,1085473625619144864),(1574,14765604891),(1575,14764564507),(1576,14764630091),(1577,34155991687204313848217632),(1578,163425616196627736531044589574),(1579,544759207414955676838149693580),(1580,931039717331005828323848421448),(1581,11806353092076122865689),(1582,8892393618398818992328),(1583,1085473625686147217),(1584,132506990485703),(1585,120960708993171),(1586,2908499),(1587,1085495067505336465),(1588,1094504467595583690),(1589,931043344219167655751412547668),(1590,183624683593798),(1591,6774587275089307034896707971375122),(1592,103375628089503363965288518),(1593,15906463915),(1594,824246703410593939),(1595,1085473625417654417),(1596,12323911287394498347078),(1597,299610809352780439751368302624),(1598,102815075917974),(1599,129207381745803),(1600,183632065593358),(1601,58337349238422802915295372),(1602,16926990841650492131713038),(1603,1544765462204956694),(1604,108211921663782136115421254),(1605,544759208448090440205664985228),(1606,2150183023526277184971203076702218),(1607,1058448728716075162),(1608,873792346357121158),(1609,1094503917571096746),(1610,869290946491195534),(1611,106394622413788640529014816),(1612,1058448728715903115),(1613,102266796220470),(1614,4464548965583463874585),(1615,15704965174),(1616,11806479223652350337056),(1617,117269494144196338226946082),(1618,8412728729037172129949),(1619,122105197422654854925770786),(1620,115462278439071),(1621,851283146058317978),(1622,102816485294234),(1623,819754099772031030),(1624,55011991501149145550733358),(1625,8412728714191080464529),(1626,1085473624813813926),(1627,792729753027223687),(1628,1085463728873414798),(1629,1058449279075868826),(1630,87421443268750),(1631,1085463728604979342),(1632,1013397337870123150),(1633,1013412731167154318),(1634,55012581873554787681091600),(1635,1094478076094881962),(1636,6899902026121131114550),(1637,3579064711052293046286),(1638,869291496448450713),(1639,106114214731921),(1640,869298094323531929),(1641,106115020071065),(1642,869295895300276381),(1643,7121294492848293650486),(1644,36574175471422335722389542),(1645,4564077006535383658608659358941318),(1646,869295894964723857),(1647,1040428282691272873),(1648,103366643761299),(1649,544755278406032920444406988938),(1650,869296444452053046),(1651,1819518576525467666),(1652,16107069552),(1653,128457039213589584102948912),(1654,7158183480144327598234),(1655,1950084479993561102),(1656,1364652816479936529),(1657,864795044317855900),(1658,864795044317896860),(1659,873796744135131270),(1660,118208238706835),(1661,8929066404873044705419),(1662,7158124910807975280774),(1663,73147133372170714242826386),(1664,131957301944492),(1665,968376734960574611),(1666,87421711687819),(1667,8855274904080005603375),(1668,19647258394225192691089440),(1669,1085473625619234989),(1670,1445686270402904102),(1671,8855495625550381531290),(1672,116009148244110),(1673,824246153117778006),(1674,34155991687204313848086545),(1675,963870386017198219),(1676,1089992620221554834),(1677,8486511180284925698087),(1678,4169279430226541232145),(1679,86871082655759),(1680,1504258906229702670),(1681,1657386792259026961),(1682,1008885488952279121),(1683,4169401058205691543566),(1684,215418191336774990135071858702),(1685,31133086873864435977625614),(1686,12617969311018801094687),(1687,100066229706806),(1688,716156463526002742),(1689,129207717437594),(1690,15033909344),(1691,12987070831177165439005),(1692,1085496717980573866),(1693,554660008826812758685718421535),(1694,26296202859679909463449614),(1695,1504264404458881038),(1696,864777994169081871),(1697,144292186425721043604700185687782081126423),(1698,8929021365024385925136),(1699,1089970077414260850),(1700,8412584591307564245127),(1701,73147133340642768407642226),(1702,564559297937638673671957897362),(1703,79173159493713),(1704,102816283967647),(1705,788217906391621767),(1706,87971601784979),(1707,8412526042313250930856),(1708,846779545692659851),(1709,7158183480145401471146),(1710,7158183480145401471149),(1711,1035914781552861214),(1712,810742502202261534),(1713,864790096045736000),(1714,7084337941660231131200),(1715,1085496168627437740),(1716,842260551761551502),(1717,7084391984856363483200),(1718,1035945574924869696),(1719,133603548258368),(1720,102816753819818),(1721,8375664084311025746090),(1722,87421443252359),(1723,1053940729431351434),(1724,52594139911488624389079174),(1725,1013397337601654926),(1726,9150670557278186635437),(1727,1585329197751664672),(1728,123159598211216),(1729,72846340947976033335263408),(1730,29319845686892974311612430),(1731,69520060742900351029821599),(1732,968361891486474387),(1733,8301958174457740894356),(1734,842260551761551505),(1735,788217356300238983),(1736,968370137823658119),(1737,1053960520640651402),(1738,968376735967305887),(1739,9187505475537685807239),(1740,73146948904729977818398866),(1741,480374841093338395980164317318),(1742,73146948904731627220058258),(1743,869295344739156113),(1744,846779544618786955),(1745,846779545021571211),(1746,31133418919791602235080726),(1747,435806883542358030672054009992),(1748,6899802946929194852494),(1749,8634040080387332194393),(1750,1058470170803527855),(1751,564558995558641345920847175850),(1752,1121502421899878560),(1753,72846340763301508094984358),(1754,9003105606939358675099),(1755,8412728724089973784721),(1756,96768768532615),(1757,1085496717980590253),(1758,129207381500043),(1759,13577348635934797389872),(1760,873801694353555615),(1761,72846193360509896266252482),(1762,8892294512816187121750),(1763,120960373448861),(1764,31133049948863736691679246),(1765,12483543070),(1766,72846525446946367144100034),(1767,9150422813659485626426),(1768,9150548930945954291766),(1769,74959009283906837427200087),(1770,133606368051413),(1771,1117015863091470423),(1772,12322888965331752443921),(1773,34155991790799201516257294),(1774,13208337187767973240879),(1775,1117015867252736089),(1776,8929233021562488823895),(1777,8670811988390934077609),(1778,16643981427),(1779,8264843959342521901081),(1780,16242098315),(1781,106114751733806),(1782,127004197142558),(1783,842269899086880907),(1784,846779546430816403),(1785,58639839069350577686372486),(1786,14094123101),(1787,7121262966551994310710),(1788,8412728714191080497306),(1789,68917073721255315042222240),(1790,65288783476248604570755208),(1791,1288055334098952214),(1792,9150688559029829476539),(1793,15235178663),(1794,1008892086759727135),(1795,13023865240132715405329),(1796,1013416031581102230),(1797,96768768458791),(1798,224308023345251),(1799,14362820694),(1800,16175112368),(1801,126452159406151),(1802,8301994203254759858316),(1803,824246703410618515),(1804,7084252339176946802713),(1805,7158129430351393734795),(1806,1504313883556061198),(1807,1117019159747502185),(1808,720663362090942603),(1809,788217906391654539),(1810,824246703410593945),(1811,869295895300268189),(1812,1080993118353195178),(1813,9150675058121249792105),(1814,4624869764775942602002249773301894),(1815,8412584591307564245134),(1816,1116991675178483832),(1817,1089988765688963158),(1818,702640711069343775),(1819,1058442681200779430),(1820,68915893012529460567990440),(1821,103366643605651),(1822,103366643826731),(1823,8412557571359201657000),(1824,1026919682631073959),(1825,1089950282312196177),(1826,931005871798895159290219675704),(1827,8670843516337842946223),(1828,8855495604659660652719),(1829,123615100178952994481725446),(1830,120959836577949),(1831,1090000317608280269),(1832,8265010643666361106462),(1833,1400667318371532822),(1834,129206710657163),(1835,8412557571358597644445),(1836,8670811983992216232071),(1837,57128054056024804384047118),(1838,1080993118353236138),(1839,10335526995),(1840,15704768542),(1841,824246703410520199),(1842,13208413754460270772262),(1843,1040437628540108969),(1844,15503441950),(1845,7158178970498392998043),(1846,1013428676367556761),(1847,8671010152272834715817),(1848,1013416031379914905),(1849,1013416030842986649),(1850,19647258430254539801411598),(1851,477899263356943538126392066081),(1852,1053941280395296874),(1853,1026919682631098536),(1854,544757696257681158551547043980),(1855,86871083286543),(1856,8265082709507608682639),(1857,1360112928808026129),(1858,133053121257526),(1859,963853886832238615),(1860,1008905284121591904),(1861,963870386016215063),(1862,1008893188151312417),(1863,80273610948723),(1864,2744631),(1865,38219645765129442846264554911344803854),(1866,9150620988537844391975),(1867,1094476967924981783),(1868,34155733486820580227538966),(1869,1504242962169978911),(1870,12322888959833321889823),(1871,11437373169657520111647),(1872,869298093987979409),(1873,931039112868091513011654033446),(1874,1008893184392421391),(1875,720663361889624199),(1876,11806425149670160719904),(1877,7932973744041330139274),(1878,1771099121151472033814),(1879,74961665921321318558793817),(1880,2398328957001978265617),(1881,8486213926217247629345),(1882,869298093920878737),(1883,1085463728873529489),(1884,869297544030847121),(1885,788222853254332551),(1886,10551749296938616569873),(1887,1013416029702013070),(1888,7895918111459421577231),(1889,8301877102517555536017),(1890,529886699713699103678827380822),(1891,7158183480144327598237),(1892,71636012991137276994363562),(1893,529896976653212099988375126046),(1894,747805852612901954708832616486),(1895,123617129618052973334986786),(1896,963857187447627791),(1897,7896048723000072126550),(1898,720663362091032723),(1899,133605428256915),(1900,788217906391629969),(1901,1058442681200550027),(1902,463043377573595008880301309966),(1903,873804443132616861),(1904,73753441172555982942978195),(1905,8892294512816187367510),(1906,13872514559910437388341),(1907,132506923409578),(1908,68917073725751215135105169),(1909,8412728714190879137937),(1910,963817603619627039),(1911,1292624905967648790),(1912,64684652625860011387723862),(1913,7896075755043331186774),(1914,1121502422235340957),(1915,8966081495708430155833),(1916,1085495067035623600),(1917,117570471175457090184601610),(1918,68917073743771113484451993),(1919,529893348768813499840763961478),(1920,16308289622),(1921,1860004240370647057),(1922,8597218666330316988586),(1923,9187577559522083152025),(1924,72846193360509894789431449),(1925,8412728728487013326993),(1926,3579082699059637731345),(1927,8412728729038312980633),(1928,75264561580615965355516018),(1929,106115422896285),(1930,75264044999732556740444320),(1931,75264044999732556069077149),(1932,14757953769650516557876),(1933,64684652639368610373615632),(1934,869282149525799054),(1935,1085491220019667089),(1936,8634085138372831223839),(1937,1292559484488859662),(1938,9150688563977631760544),(1939,129206173704365),(1940,128657222770774),(1941,5771845686),(1942,963849490866233359),(1943,68917073743773313179074713),(1944,72846377841457033391915177),(1945,75264044999739153810210976),(1946,1058443230822129803),(1947,7895909072372920229905),(1948,1360122824748253201),(1949,16644915320),(1950,11806461178467179749408),(1951,37783396393906147640672288),(1952,708159737625585710627062800398),(1953,72846414752945833545949355),(1954,43221496398194943306489878),(1955,16241918016),(1956,810742502202245148),(1957,133053121798198),(1958,7084391996402779259034),(1959,106394622792077815088644128),(1960,163425616491775641710397349894),(1961,19647110820272602343530518),(1962,14206428078128464511811598),(1963,15704653840),(1964,1982698),(1965,1445673074652561422),(1966,11289970354952994185234),(1967,129205167022126),(1968,282270278373146871828672757766),(1969,7158129427602614665262),(1970,26296202859679909463449626),(1971,16242098262),(1972,13208332681419566800943),(1973,842268248410013742),(1974,71031476294353117611524250),(1975,12987052816778924843040),(1976,131951059804241),(1977,1089988767366824061),(1978,8855495607955443761286),(1979,15705309280),(1980,26599578080268481892442137),(1981,10604142622),(1982,64684246680382504472526987),(1983,12214689846),(1984,26296534923593984359268377),(1985,6715299469142836846608),(1986,842269349196734606),(1987,68916594038347704447410317),(1988,819741997224288271),(1989,15704719384),(1990,1085496717980688557),(1991,10201489432),(1992,100616052662419),(1993,10551929449170115747865),(1994,16241590296),(1995,98967590600819),(1996,289712426013869455805281026054),(1997,1089950282311655439),(1998,2398346971401226027025),(1999,9150404794861318774800),(2000,133056611926070),(2001,1080969470195408960),(2002,58639839069354975732777094),(2003,15705227350),(2004,34155733486830477442932768),(2005,123314123386407213708361757),(2006,299601136580997818180438376462),(2007,1585388571379499040),(2008,133055269134422),(2009,133056612188246),(2010,15033327712),(2011,12214296630),(2012,10588994084000590200861),(2013,1504317181419773966),(2014,4316911943906366947368),(2015,15237474528977861599249),(2016,12483428368),(2017,1360181098864492558),(2018,16616688727486171559200521059907477510),(2019,73148682903179255057121453),(2020,53198971783200660266270860),(2021,128652659474566),(2022,163425616196627736531044548614),(2023,16242311280),(2024,8928926761944420720733),(2025,16107651184),(2026,66498483964537087903039633),(2027,869291496448516256),(2028,102264380407942),(2029,1597626),(2030,1053944577185104006),(2031,1982650),(2032,14508844018486707319128078),(2033,55616823422429918951276689),(2034,702640713217089569),(2035,12322888965331752198158),(2036,14362173526),(2037,8376917447770183825685918350065698),(2038,113643491624268673533354039),(2039,1094478076094881946),(2040,107295856132375647535620130),(2041,4624926718783162843926515575586956),(2042,64684505060910222651138134),(2043,65289853400915678606860424),(2044,7121285482350571135129),(2045,55916988558237003441102880),(2046,1013430876934234265),(2047,1085496168627544240),(2048,122406174417886808991981574),(2049,31133049948863735617806350),(2050,129207784398987),(2051,1008911880251736097),(2052,105565599539264),(2053,1026919682966642856),(2054,6862891410292029530143),(2055,10551803340134145040398),(2056,128655343992862),(2057,1013430876934512799),(2058,15704998013),(2059,102266662387880),(2060,1917114),(2061,1008893188419584033),(2062,1053941280395296893),(2063,128657894359136),(2064,837756396002205711),(2065,16241279035),(2066,1982523),(2067,12987070839973862440989),(2068,8928926776787827171359),(2069,237499880914958),(2070,1058457524204880006),(2071,864774697848676383),(2072,711652310518341665),(2073,711654513232846881),(2074,1080990361923018823),(2075,1914086472320417806),(2076,869295894494961809),(2077,7895891089862395871265),(2078,810742502202146832),(2079,54408008319310178454085665),(2080,8855279415932480438384),(2081,1116976278793887833),(2082,614076597019353569527541760152),(2083,1116978477548707933),(2084,131956764057681),(2085,963853891463290969),(2086,708166385832406592823859871770),(2087,133052987965608),(2088,1121502421430018193),(2089,869295894964707473),(2090,8634085111984552419361),(2091,9150666047630171045977),(2092,846779545692659869),(2093,12886425664),(2094,869297544702107808),(2095,7121285486748886106257),(2096,869295894763380881),(2097,73147133381172415805235314),(2098,100613636153415),(2099,106113543676046),(2100,1085473625686122641),(2101,31133086873872682381991961),(2102,8966198612939584725146),(2103,75264524430413293931511944),(2104,106114483200145),(2105,1090003058870198353),(2106,1089950282312065105),(2107,16644522104),(2108,34155733468821026131673119),(2109,1523895),(2110,8117288054694580748349),(2111,7158178974346951868550),(2112,1008911879848984609),(2113,14362239062),(2114,7121271974300937879709),(2115,1058470170803527819),(2116,614090803336724207551904940176),(2117,66498041368780108440174737),(2118,1085496168560328873),(2119,1085496168560468137),(2120,1080950778497736734),(2121,12483493912),(2122,869295894494912657),(2123,9150548933144977547322),(2124,8265105217604838694970),(2125,1504255606821888014),(2126,711654511353274393),(2127,8929093430319905046642),(2128,34155733468828174500757526),(2129,614090803336751236846250557584),(2130,9150454359204419666040),(2131,9150593984536695742522),(2132,869290946692645017),(2133,7121289990348245041297),(2134,1013397337601589383),(2135,1013412731167056011),(2136,326709291443578763060133405436107263696928),(2137,8670987616130876784779),(2138,864778000075071521),(2139,534854175943384603354314457224),(2140,8634085138376321482785),(2141,56825306493165181198278796),(2142,8670811988390866796691),(2143,864778000343957537),(2144,864776898683871263),(2145,8486367051903113371681),(2146,58034269170230913495998497),(2147,8634085138375918829601),(2148,62871263824369476659413128),(2149,3579082722150455705617),(2150,67705232969259177191153689),(2151,96768432914478),(2152,1013428676904624273),(2153,11437526317883373985814),(2155,869281048066981904),(2156,1121502421832769696),(2157,5387097863744825712655),(2158,1022423230030520473),(2159,16926990787607296603275286),(2160,886434587192676242981432901662),(2161,96723215973969593341706272),(2162,1121502421430042769),(2163,255035295351214087569393582094),(2164,8486322008206566809616),(2165,73450656103665879947215002),(2166,601709588411321238805166506118),(2167,8633859946850014077069),(2168,5030488237821493635886841556418574),(2169,48060594291948071934803992),(2170,10551785333982039891993),(2171,7158178969948368552070),(2172,792340264944765192415425789984),(2173,8486213898726973644817),(2174,16926990841658738536079385),(2175,8855473083357954695207),(2176,465521373494125413362618785932),(2177,1013428676904345745),(2178,72542633375177580191539238),(2179,16926990828142991851642905),(2180,711654512695713825),(2181,9150593953745940783137),(2182,8264961087019841667105),(2183,31131906138136776894832665),(2184,36572035396880715940618265),(2185,8929057396574412701810),(2186,31131869222130632009891854),(2187,1292580927314640918),(2188,1540287703248683030),(2189,8560262142083443318919),(2190,12359786960377333866543),(2191,1035927981128999055),(2192,31131869213123432084135958),(2193,1288047087694561297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576202,get4 s2576202 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576202 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7940a0813d0f61 0x103a86ac2171c42 0x177a207c1731eb6 0x41d42e6512595b2) (w 0x1992894c7a9224f 0x1ea43e885cd0986 0x25c44444f789ee 0x44b627d80b2a257)) (q (w 0x752889c2eb2225 0x44be0448f239e46 0x2c12898c0971ea9 0x3f1229dc53b01b2) (w 0x37402a82e7003a 0x75405880b303a6 0xb6a02ac37d0112 0x37402e8027052a))) (q (q (w 0x7540e98307060a 0xa561be872f0e16 0x374013805d0e01 0x37fc0e98307060a) (w 0x17604b872513b6 0x78216dc8d515c9 0x2692173c17d042a 0xa5421e437d8de2)) (q (w 0x74214ac775087e 0x366087814d01b2 0x35d40f081790f61 0x2643d8410f97aa) (w 0x201406646f1813a 0x844087881e91ab 0x83c421820910ca 0x43e0f481fd1112)))) (q (q (q (w 0x23560a8810711a9 0x4ac0988d050f61 0x210c432881f021e 0x83c10482111112) (w 0x1ac44c7410f83fa 0x252476f8fde960b 0x1ec25eac10f1252 0x351a7e2c1310256)) (q (w 0x10b421581b116aa 0x2d562128fde8363 0x210c40f8c311f89 0x2f544328203040e) (w 0xd2c6a34bd583d2 0x54c08280cb20c2 0xf6c6a3513382a2 0xd141a5816b226b))) (q (q (w 0x33406581c7109a 0x44de4a489812266 0xdcc1cc85450d51 0xf6c1ef816b0312) (w 0x6c44a4834b1a8e 0x21940d5807f00fa 0x44d61f09134a273 0x44dc03e91390896)) (q (w 0xbc09b802b0362 0x24a407781870f62 0xae432881f1086 0x1f489bd13508a5) (w 0x18c404b8252a273 0x3c41b98cff21de 0x257c4d286a90732 0x422c2af85430afa))))) (q (q (q (q (w 0x10ac1ef8dfd118a 0x236c4ce8d47020a 0xcfc1a8834b018a 0x1fc89a91390632) (w 0x22244a4898100fa 0xd2c7e4437390ca 0x6fc216842b1a8e 0xdce43283732266)) (q (w 0xe660e0884d02d5 0xd2c6a381051905 0x4182354d137016e 0x1aa403e842d2202) (w 0x207c432802b06e6 0x7dc0fd81f11086 0x24a40f48bd51112 0x2fa46a3402b821e))) (q (q (w 0x2ee489a810506e7 0x6fc02490628d53 0x2ee489a86a902c2 0x23168558d468d53) (w 0x2f5689a8105036e 0x12406290851a8d 0x44d43548bd502c2 0x7c440f88651772)) (q (w 0x7a40f0888903f6 0x1aa6015810f1252 0x5840248cd31a8d 0x4144624bb9a26a) (w 0x6b689a8bb9035a 0x23160b1884d01a9 0x351a0d6d0710359 0x6b44324bb99fc6)))) (q (q (q (w 0x7a40fd81f1103e 0x1aa4015810f1252 0x207c0c686f0821f 0x7940bf8865040e) (w 0x7a4354810f1112 0x1bc40f2410f8056 0x207c43281e102f2 0x7dc10682031112)) (q (w 0x7a4015810f1086 0x176c8688ca48057 0x174c0d980cc821f 0x6ce06381c6835b) (w 0x129c0d645d38bba 0x174c22841ad994a 0x43c2ee8db70a8e 0x25240f4802b12de))) (q (q (w 0xacc6a345d39302 0x6b42e9842b0362 0x7a4015896f021e 0x3f7a0d6c9811292) (w 0x25bc0f485dd1856 0x2b8c0d685b90056 0x7a40878b7b0286 0x2524015896f1826)) (q (w 0x6f422841ad9302 0x16e42ee41b181aa 0xac4b781e90ba7 0x2e45aa8e148d53) (w 0x25240d686a91b6e 0x7a4015896f1302 0x2d566e38fde835b 0x36dc4268bd58a7e)))))) (q (q (q (q (q (w 0xac4b781e9021e 0x351a5f4c9811292 0x129c0d8834b19aa 0x41845f485970bba) (w 0x43c5bc8b7b035a 0x7a44a489811826 0x351a087c02b12de 0x6b61ea8ef521b2)) (q (w 0x1ec20d8c49f2111 0x28c05284d31cfa 0x6c486a8b790af6 0xac4b781e9035a) (w 0x43c40f81f31112 0x1aa4426865d1086 0x2f220d6c9811292 0x2de42bd84d302fe))) (q (q (w 0x2224015896f03d2 0x1aa4426884303e6 0x43c40f89811292 0x25bc0f490888363) (w 0x1aa424f865d0056 0x265a0d8c1b1021e 0x1b8416885978c8a 0x4244888d8b085a)) (q (w 0x134c5e4817902fa 0x2dec2c384c709a2 0xac4b781e91dea 0x213442181f31112) (w 0x6b44c089490d52 0x4260d8810f103e 0x151c5d1817f19c5 0x26041b48beb171e)))) (q (q (q (w 0x4244ce8f111292 0x7cc444802b12de 0x7a4421810f103e 0x43e1a68ad88213) (w 0xac4b785b90211 0xac2dc896e8213 0x25bc0f481090bb6 0x16d42ed41098056)) (q (w 0x207c4a48db703d2 0x210c084886503fe 0x6b64c0802b12de 0x213429f8b231fbd) (w 0x25244c08db7035a 0x40a4444802b12de 0x42443281ff103e 0x432484f41ad9086))) (q (q (w 0x16dc2538ced010a 0x18ec5b781931862 0x207c4a489811fbe 0x2224421886503fe) (w 0x17742ef81092052 0x6b40f4802b12de 0x6b65be85dc8213 0x9740d8d09f1fbd)) (q (w 0x176c075816285a3 0x269436c859681d7 0x2f407585890ffa 0x78412e82631302) (w 0x42417582f703d2 0xbde015896f1442 0x114417b8a2d0359 0x7a44a4898105a2))))) (q (q (q (q (w 0xb46084802b12de 0xbde09a8de91f89 0x3262168c10905a2 0xbdc0844597831e) (w 0x39b405e888e85ef 0x30ba354c5db0bbe 0x351c1ca81610052 0xabc55f8160945b)) (q (w 0x163c2c48a2d04be 0xbdc51081e10d52 0xb4489a8453089e 0x424015896f03d2) (w 0xbde5f98fde85a3 0xd2c40f81ed10ca 0x114c16888890212 0x7a422781b103d2))) (q (q (w 0x207c0f688648d53 0x7a422183451b16 0x25244c08bc1226a 0x4240ae802b12de) (w 0x207c4628f0a9443 0xbe4216886503da 0x5740af8a2108a2 0x25bc0f489491302)) (q (w 0x44d416888890056 0x3f7a0afc1090d52 0x16e44324a218846 0xd1440f81ed145b) (w 0x176c5108451157f 0x7a4354913502be 0x2224084802b12de 0x2afc444415f85a2)))) (q (q (q (w 0x55c2ed913505a2 0xac4b781e902be 0x2884228415f8212 0x4240f4913502be) (w 0x207c1a581b082bf 0xb44444886503da 0x7a40af8453089e 0x426084815f05ee)) (q (w 0xac4b782051459 0x57e40f81091252 0x1ec20d8c1e91862 0x6c4168cfc51552) (w 0x6c60f4815f1aea 0x22240f78eeb10c9 0x25bc4a489810362 0x57c08489290056))) (q (q (w 0x6c659f8f5882bf 0x35217bc00d1c35 0x56e03f81c102b6 0x25bc4a489811e15) (w 0x315a354c15f0056 0x21940fc888909a6 0x2f04354881f040a 0x7a42ed89491302)) (q (w 0x24a4015896f02be 0x25bc0f485dd0212 0x21940bf815f0056 0x207c0fc8889040a) (w 0x57e08489290d52 0x1aa62ed91031949 0x57c42182011459 0xac4b781091252))))))) (q (q (q (q (q (q (w 0x1ec0bd81c09443 0x17745ea8db6945b 0x207c43286a91442 0x7d410582011112) (w 0x424494815f1086 0x26040f4802b12de 0x45458a402b9292 0x57e1658b4e8213)) (q (w 0x2dac5054a218086 0x2afe35f88f69553 0x191415d8c4d143d 0x12b40158635132e) (w 0xfe439c46358c96 0x17418281d30c6e 0x1f6c3e8870b0e5e 0x22dc4a386350cca))) (q (q (w 0x2aba31ac4dd0056 0x1d6c1af463789e2 0x124c63546a38d46 0x107475444938f06) (w 0x1b8e3718a8e8e73 0x26ca3adc21d03c1 0xc647a249978652 0x64c2d249b39252)) (q (w 0x2dae5348552955f 0xc5a5b7c0f3096d 0xeb471f83111e6a 0x3ec49543ad8592) (w 0x2fa628f8b2297ab 0xb245a68b4f001d 0x30be50084dc97d7 0x248a626c4f31b09)))) (q (q (q (w 0x19546874c6b8d6e 0x445c0eb4c838c86 0xbcc17c80d49933 0x33566dc81e685f3) (w 0x361600780091c59 0x362e04482731a51 0x9e26f4cd71115d 0xc5c0214e1581e2)) (q (w 0x1a5c3f985e89c37 0x20c408d88e28bd3 0x69629b81a49c5b 0x39f61118db70bb9) (w 0x10a77ac1f51f25 0x42c0b14f11940a 0x1374558878e9e6b 0x155c62884e09e8b))) (q (q (w 0x1ca43958a63147a 0x1382628cb65024e 0xd477f4fc9895a 0x1acc15c816b02d2) (w 0x1ad41a783e70092 0x138c26e4eff8c52 0x1cac2d48a3d0bb2 0x357619b8d5c9fc7)) (q (w 0x418608a81f514b9 0x154a831c0331409 0x114a842c56f022e 0xb2c1a08d5b1b5e) (w 0x255c4988b7c9b5f 0x422e2828b7ca113 0x3bda855c9571262 0x43267b38ef78d76))))) (q (q (q (q (w 0x17343d98775175a 0x1f1c42c89630412 0x11cc2d489571262 0x3cdc48d50d5886e) (w 0x20da79bc421084e 0x7fc48d895317fa 0x3b2a86cc205040e 0x3b2e0f489311dda)) (q (w 0x43be5188ed31be1 0x142478f810f0bbd 0x80c0f5895310f6 0x2a3442c83e1106e) (w 0x317c5708453084a 0x7a449883511d72 0x449478f410f9c1e 0x44064a9887b0a12))) (q (q (w 0x7a4498820f03ea 0x28c2899c10f1236 0x44de6ba8d051b1a 0x44dc776ceed10f5) (w 0x20dc087891b1c1e 0x7bc8805133a266 0x24c489988590412 0x4406087891b03d2)) (q (w 0x2e746ba90af1461 0x7bc857c95310f6 0x43c48d8e0f0412 0x43c765891aa267) (w 0x383c8808dc5084e 0x20dc89b887a9d97 0x44064a9820f03fa 0x21641009133106d)))) (q (q (q (w 0x43e087891b1d96 0x3ae46cf905d1519 0x37026cfc1e91c1e 0x24c40f48e0f0842) (w 0xaec04b8fe09d97 0x2d9c57f816d1ae2 0x233418c8ecb10f6 0x113c1ed8ae1067e)) (q (w 0x367c0f48e0f0842 0x3cc8558b4a9b3f 0x2740428a3101aa 0xacc75f8b5b172e) (w 0x36c40f5887b171e 0x109442c820312a6 0x114c1f0883708a2 0x3ae46cf8a8d0696))) (q (q (w 0x32a765c1e91c1e 0x62c0428a31013a 0x21ec5c78ecb031e 0x20dc10181eb12a6) (w 0x10941f082b310b2 0xd2c6d8845108a6 0x383c75c8d9f151a 0x42bc41b4d9f83d2)) (q (w 0x383c100820903de 0x2bf2765cd9f1236 0x258c57ec2730dae 0x233420690f11fc3) (w 0xc9c5188e3b11d2 0x21c04e8d1316f6 0xb9c60986a9119a 0x3b0c7758cc3172e)))))) (q (q (q (q (q (w 0x25740f489571262 0x367c48d8e0f021e 0x3f52087cecb10b2 0x43c77646a98b82) (w 0x383c0c48d9f1236 0x21648808ecb10b2 0x367c707891b1d96 0x7a46218ec4821f)) (q (w 0x81c42c81fb10f6 0x43c4a9903b1026 0x344e21284089887 0x28c403380691c1e) (w 0x7ec43d8ed51886 0x84448d820710b2 0x43c4a9903b1026 0x5f47074c4383d2))) (q (q (w 0x310c098875b1b3f 0x7ec48d885910f6 0x254c10882072076 0x782621c10f1026) (w 0x3b0e0f481311b3e 0x383c2128c8b17e5 0x2f045b185dd09a6 0x310c0f489571262)) (q (w 0x16e42ed4c8b8336 0x7e448d8c8b1d8b 0x204c0f48ec310f6 0x383a645cc43021e) (w 0x21ec09881e10326 0x7a4645885903da 0x330a645c10f1026 0x21ec707817d1d4e)))) (q (q (q (w 0x21640f48c4303e6 0x204c645883703fe 0x1ad40a14c8b821e 0x216482c887a8287) (w 0x20dc80581ff03e6 0x204c4ab83e507ba 0x113c1568e0f021e 0x28c2761c1e908a2)) (q (w 0x322c0f48a951ab2 0x3b4c2044ecb9c1e 0x3b2c43d81ed10b2 0x204c4ab8b852016) (w 0x50c7078c8b021e 0x7a4228844f055a 0x40c0a24ec39d86 0x7cc769887b03c2))) (q (q (w 0xf6c86c883710b2 0x204c0f4844f1d86 0x50c7078c8b021e 0x1b64699895a8207) (w 0x39b45188bc1031e 0x7fc43d8837152a 0x2164546896303da 0x40c2128f370846)) (q (w 0x7a44ab89311c1e 0x322c621810f1026 0x21bc6528f088207 0x2d8c0aa8ba29d87) (w 0x2a540f08a311d8a 0x20dc42c887b1da6 0x246c105820503f2 0x310c64581031c1e))))) (q (q (q (q (w 0x40e0f4810f1026 0x315a087c2131d89 0x134c707817d0426 0x43c5e08b630bba) (w 0x84c0cd89571262 0x1dd45ec843c821f 0x16a45574b63864a 0x17345b187b29747)) (q (w 0x2e8c68981031236 0x28c4034806b09e6 0x7840f188130262 0x84c7078a95226e) (w 0x43c4a98a33119a 0x624707410f9b3e 0x2d8e1f08bf29467 0x2e8e4ae8dc501a9))) (q (q (w 0x3fd24e6c9cd03a5 0x24c47754bd98852 0x2e47f94c4392ae 0x1bec3aa8f5c8173) (w 0x10ec1bc82e1083e 0x51c39280d70ed6 0xbc0ea8bab1592 0x5ac0b183b3021a)) (q (w 0x23a408188a312aa 0x246c148819b07da 0x21c43d8e0f16c6 0x3ea42d48e4c98af) (w 0x354466880512ba 0x26c03583b3055a 0x51c12b816900f6 0x246c08189571262)))) (q (q (q (w 0x4040838e0f16c6 0x310c4a9804918ae 0x12ac7c34c8b844e 0x4747e64d9f81aa) (w 0xc143928dff03a6 0x25741938a1313b6 0x25846cf84e3100a 0x5a41f382ad056a)) (q (w 0x27c0178033119a 0x315c0838c8b0032 0x255c49788a31262 0x66c1f688e90206) (w 0x1246218953044e 0x21ec7078b631236 0x1743c1411d810e 0x10fc368876b0a72))) (q (q (w 0x56c2c5896114f6 0x13942d4895d1b8a 0x172c27184eb09e2 0xa543d987ef0b9e) (w 0x24bc45189551262 0x254c113810312ae 0x2d8c48d825f1886 0x1762af8a331c1e)) (q (w 0x12940b081070b29 0x2e433a415b856a 0x89c0ad82b902ba 0xf9c83745958092) (w 0xc64193895d0b2a 0xbc01888cd00ba 0x310c4ab8931013e 0x383c5b1891b0092)))))))) (q (q (q (q (q (q (q (w 0x3522cac0871466 0x2012280c07f0a02 0x284e11380b9020e 0x56c369810d13b9) (w 0x29ec50986750c2a 0x24c4280858b12c2 0x310c113810312ae 0x28cc7078b630092)) (q (w 0x21ec08e855f010e 0x337c1658fb282b7 0x18e44b149dd8d6e 0x25644ee88cd064e) (w 0x40c36886d30c2e 0x10342d481c28c73 0x1dd451b843b0b96 0x29ec31c87ef0fda))) (q (q (w 0x95c2c5810112c2 0x255c498806300fe 0x310c4a982270206 0x28cc7078b631236) (w 0x21ec08e85950abe 0x233231cc15b12ba 0x95c3ba809b1d52 0x71408087b3081a)) (q (w 0x138c42680b913ce 0x56c4ae863901aa 0x89c08189571262 0x246c0248c4312a6) (w 0x157c5198e0f16c6 0x56e43d811d0b2a 0xc6419d805d1199 0x21ec043811d02b6)))) (q (q (q (w 0x254c0818d7e80bb 0x25c14a411d9886 0x255408e87b302b7 0x246c081892f1146) (w 0xc6443d8e0f16c6 0x366208ec33b119a 0x282c2068a7b0d5e 0x246c70781031d52)) (q (w 0xecc0b581010b2b 0x18e648d81031416 0x9fc01d81530571 0x11f412b84a10936) (w 0x3d82250c1070202 0x15c01183850cfe 0x7544f283a3074a 0x43421d8961178a))) (q (q (w 0x5ac0b183b307ce 0x24c431c80430942 0x23a40818957125e 0x1cbc3ba825f07da) (w 0x138c4f387b30eca 0xf9e7078b631236 0x29ec083907d0875 0x213424f858b08fa)) (q (w 0x279c3d9877507ce 0x32c271807b00fe 0x255c498811d01a6 0x310c4a982270206) (w 0x383c5b1891b0092 0x47602e887b1466 0x162c0e18a7b1635 0x40c4ab8931109a))))) (q (q (q (q (w 0x2ba402143e79236 0x58c153810d1bfe 0x1dd439783e702d6 0x20144f381070f66) (w 0x371428080d309c6 0x255c498811d12ba 0x310c4a982270206 0x2d8c48d804904be)) (q (w 0x17443d8a331c1e 0x15c1bc8b82823b 0x7541d183a50046 0x2b2c3d9872f0eca) (w 0xb840e185a90b9a 0xf9e21f843b081a 0xe8c1d280231ea1 0x1c943ae81d503a2))) (q (q (w 0x34c27183e70ed6 0x58c1d982ad021a 0x24bc451895502d6 0x66c1f688e90206) (w 0xa446218953044e 0x383c5b1891b0092 0x157c02e887b1466 0x126c01d44a1823a)) (q (w 0x1ec03f825708fa 0x54c15682a70196 0x4040838049044e 0xae403f8b888077) (w 0x1c946ff46398196 0xcec46685950ed6 0x4340a380350c72 0x20144ae803b02d2)))) (q (q (q (w 0x89c08189571262 0x1247078b6304be 0x157c02e887b1466 0x12840808107023a) (w 0x11f401b84aa8077 0x1ec03f816904ae 0x34c06682ad0562 0x128408381010076)) (q (w 0x24c402e811d0abe 0x43c024822712ae 0x255c8758fb2806f 0x2f6465d8e0f17b2) (w 0xee5198e0f006e 0x6fc08082c51461 0x383c01b8bd900fa 0x34a02ec2271466))) (q (q (w 0x157c42685cb11ba 0x1ec877411d8b52 0x28cc5468105037e 0x383c01b8bd9044e) (w 0xc841f3405d80ba 0x17343d98775087e 0x34c18c8f52858b 0xf6c48d82c509c6)) (q (w 0x24bc45189550766 0x44dc43d88e90206 0x2a342d4810d119a 0x70c02e803f00fa) (w 0x89c01d8a33037e 0x254c707803717b2 0x29ec08e42c59886 0xb146fe8bf31236)))))) (q (q (q (q (q (w 0x135c03e8a8d07be 0x255c49881c3037e 0xdc5ec89530206 0x89c6218a331c1e) (w 0x2572162c05d007e 0x71446a85a91d32 0xb140828a8d00fa 0x40c4ab8931021a)) (q (w 0x2f6489b887b12a6 0x28cc4668e0f006e 0xb161138c430076 0x5a44ae8ffb1235) (w 0x16a44268805068a 0x1f40e280cd0196 0x24c40838105151a 0xf9e113810312ae))) (q (q (w 0x2a341ed811d1235 0x5840b1807d0766 0xb141f381c3037e 0x255c498805d007e) (w 0xdc5ec89530206 0xec51988cd1c1e 0xd7a01dc2271886 0xa4c37d87552106)) (q (w 0x10ec1d183a505c2 0xf7c48d8a7b087e 0x2d4546845106ea 0x6fc26b807d016e) (w 0x404523876b0386 0x51c394872501ae 0x43401781d51da6 0x40c45189551262)))) (q (q (q (w 0x21ec11383ed11d2 0x383c01b8bd9226e 0x107a02ec03b010e 0x1b4c170829d0dd2) (w 0x1dd44e8843f0876 0x172c4f087b30f5a 0x157c1d989611236 0x5841ba83df07b6)) (q (w 0x1f405a8a8d02c6 0x70c0df85a909ae 0x40c45189551262 0x254c113819b07da) (w 0x383c01b8bd91886 0x2e8a02ec05d0076 0x257208ec4e309e2 0xc6419380d5100a))) (q (q (w 0x4742e687b3052a 0x24c401f809f119a 0x255c49788a312aa 0x28c208ec0870206) (w 0x41c448d811d1b42 0x2a3403e81c50b52 0x1740838101020a 0x44dc43d803b1466)) (q (w 0x310c4a9803717b2 0x42a01bce0f044e 0x127c79a403b8a96 0xdc41b405d88e6) (w 0x97c13183548217 0xb4c60e8f7c823b 0x108c1998d5a8387 0x108c54642c58582))))) (q (q (q (q (w 0x2f6c46b43558842 0x20dc474887b16ce 0x107e1938f5287cf 0x21c5a3835b1db9) (w 0x33b40f1810d081a 0x447c188449f83c2 0xc414744a18626 0x152e1aa844e851f)) (q (w 0x2a722cac2212072 0x40c41b8a5d021a 0x78a31cc327010e 0x35a410d8d75114a) (w 0x9cc31c8f2d114b 0x383c04388cd11d2 0x1c2c3b28b808c73 0x17342d9896291ab))) (q (q (w 0xca427d88d50f66 0x216408682211026 0x64c83381e703c6 0xd2c2a548d58206) (w 0x18e446a891a8a97 0x233447482731c1e 0x9441af4639810e 0x276c3ae8ecd0742)) (q (w 0x9461938a0b0ed6 0x18e646686391da1 0x8e42a5c54b08a5 0x23764668f2d11ab) (w 0x1bfc3a3875904a1 0x20dc0868a5c84a3 0x40c11188a503ca 0x246c1938f2d1da2)))) (q (q (q (w 0x21c31c895311ba 0x233447482731c1e 0x74c0b88efa8c73 0x24bc451887b1d26) (w 0x28c23a3c8e90206 0x86c54a8d751b46 0x216420c86fb0e8e 0x103441b872d006e)) (q (w 0xef41dd83b50ea2 0xc9c3a78307154e 0x228c4aa8e0f1236 0x23a413986010206) (w 0x15dc4b143bb919a 0x8cc43d8859106e 0x152c4a98221045a 0x23a470783bb11aa))) (q (q (w 0xf21ddc639119a 0x44b43a982a30932 0xc1c3a8871709f6 0x3c3c73642a38652) (w 0x254c11b8c47144a 0x1d3a2a5c9571262 0xcb420c8255076a 0x228c4aa891b154e)) (q (w 0xc1c4ed876b0206 0x1bfc151854b0652 0x228c3a381710e1e 0x3740b6865d125e) (w 0xc1c3a8872d209a 0x4540918b6704e6 0x204c19486391d26 0x40c30088cd0776))))))) (q (q (q (q (q (q (w 0x15212ac87b11d2 0x246c3a78aa709ea 0x2d9c12a885917e6 0x2554707887b1d26) (w 0x1804081892f1146 0xc1c3a8872d0e2e 0x9cc1dd88130652 0x15631c88cd11d2)) (q (w 0x164427a89b112c1 0xa40228169188e 0x35ec0f080671462 0x1974087821f173a) (w 0x382448d410f9026 0x40c08788370fce 0x1e0a087c10d119a 0x52c29982a30e26))) (q (q (w 0x1d4c2e6801d0932 0x13ec27b912d1732 0x24bc4aa810f12a6 0x1d4451b87170206) (w 0xc1c4ed87d10ed6 0x233413988130652 0x26a43578fb0803b 0x43c36b8b10821f)) (q (w 0xba44b087330f9a 0x1d4c3328617098a 0x276c3e888a312aa 0x2c414f8273060e) (w 0xc1c3a887170166 0x13d408182730652 0x741d283a706ee 0xc1c3a68a4700aa)))) (q (q (q (w 0x18e41dd88130652 0x23344748e0f04e6 0x256435b8f66803b 0x3c8a00ec01d00ab) (w 0x42a087c2bb012e 0xdba085c859077a 0x13ec2e6414b81f2 0xa7e796830684ab)) (q (w 0x2982151c58f1801 0xca478d42e996ce 0xf9c42c432d8632 0x5b41ad81930312) (w 0x741d98b93080a 0xf6c77843bb9c1e 0x40c174887a87cf 0x13ec3a942e991d2))) (q (q (w 0x254c4098ec10652 0x106610e82370466 0xc1c3a687050809 0x3ae418c8813011a) (w 0x233430b841908a2 0x383c1d988e900aa 0x741f2896107ce 0x10641638f288833)) (q (w 0x741f389631c1e 0x106646688e91fc2 0x13164668fe111d1 0xe941ad8bb116cd) (w 0xc0c3a68a470742 0x741d988cd11d2 0x13de26284191c1e 0x185c6df86e50d9d))))) (q (q (q (q (w 0x258456d87e50a97 0xe841f187610eba 0xeec1ad8a8d12b2 0x37a42028d710d6e) (w 0x258c00e83b311d2 0xaec26284191c1e 0xcb417443bb89ee 0x233420c84c50776)) (q (w 0x1b3a196c01d0766 0x27e43f2860713ae 0x2d9a1ddc7610eba 0xeec1d2810d18fa) (w 0x1b6435b89590c2e 0x228c4aa8f670dae 0xf9c4b183b311d2 0x36c44b082910846))) (q (q (w 0x110c7078355088a 0x2d9a20cc01d065a 0xe94043810d03ca 0x1f6c3858765060e) (w 0xc7c32789591b7e 0x23a47b384190d6e 0xf9c4b183b3119a 0x11146d889610846)) (q (w 0xcb42218e0f06aa 0x23344748afd003a 0x84128432d92c6 0xe841d2805901be) (w 0x1d74262874f0606 0x1dac36b86d913b6 0xcb448d83271416 0x233400e83b312c6)))) (q (q (q (w 0x23a4081892f1146 0x1bf200ece0f07da 0x1fbc3ba843b06f2 0xcbc19585f70d9e) (w 0x2b6c319860684a3 0x10fc3b58771136a 0x1abc4b0861704a2 0x40c451895501be)) (q (w 0xcae4ac895b12be 0x9443038b2f1b7d 0x1dc430b89b515b6 0xb2c87c8b130ed6) (w 0xe841d280df0656 0x40c1f689591262 0x43e2128c9551146 0x1dac7d3832b8596))) (q (q (w 0x40c49882510eba 0x23a44af86b71dee 0x94648d8e0f003a 0x942196c7f10c85) (w 0x2e5423e4251a106 0xcbe11c8ba91baa 0x323c2028a831cd5 0x19741f68e290d22)) (q (w 0x3e9c16282cb0602 0x383c4988251003a 0xd947b342519ece 0xce45418a8d080a) (w 0x24c416582c50622 0x383c00e830107da 0x10667d3825104d6 0xc4432e87f11cb9)))))) (q (q (q (q (q (w 0x9441358e0f0596 0x131600e8fe912b6 0x3d9c33c854b15f5 0xb2c188831912c6) (w 0x27444b0825104d6 0xcac3b88adb0ede 0x3fa44ad84c514f6 0x40c00e84191236)) (q (w 0x30da00ece0f1262 0x3b246b34251853a 0x27545d6429d8cde 0x1b14081891b14f6) (w 0x13161158ec28833 0x98c1e882cb0941 0x107408544f784be 0x23a4081843d087e))) (q (q (w 0x15cc5b08c5a8217 0x216401b8837077a 0x228c4aa85af0b66 0x30aa2a5c8e9125e) (w 0x41322bbc8590312 0x18ce081816d0326 0x2abc2d28ac310f5 0x48c72546398206)) (q (w 0x2a72327c1d303aa 0x1de434b4705810e 0x256c1ad85e310da 0x26d436c83a10c0e) (w 0x10ec139876b0eba 0x18943158a7b12b2 0x23a408189310c52 0x25744b18f6712ae)))) (q (q (q (w 0x1c3e48d8615003a 0xd7c2f2877d0ead 0xe841d2860701be 0x1b6457d871384e6) (w 0x1d1e4da875d0cf2 0x178c54682ed1a71 0x9cc389860706ea 0x185433c86b712b2)) (q (w 0x1b644ad89b50eba 0xfb40818bad0ed6 0x2f6442c891b12c6 0x3d9c474870f1dee) (w 0x1034707801d12ba 0x12b40b685a68e1f 0x11f428f90cb1e1a 0x255c08189311dce))) (q (q (w 0x38323a9c81312a6 0x2db439686070c9e 0xaec184874d0ea2 0x254c76085b30ea6) (w 0x20dc43d8e7318ee 0x24bc45183c51656 0x258c7b386790206 0x18a44b0862b0c2a)) (q (w 0x9cc1a682b508a6 0x744ae862512b2 0x1d4a3bcc95b11d2 0x1f142d9870b1f86) (w 0x1794739860712a6 0x193c0ea87bb16ce 0x19e4081892f1146 0x18ac30a89631ece))))) (q (q (q (q (w 0x18944ac8273069a 0x256c474801d12ba 0x1c4a3a9cec110f6 0x291c5b686cf0d42) (w 0x377c69b477d93a2 0x3334112878392a6 0x8cc3c147cd8206 0x1f343a9810311aa)) (q (w 0x1de43be87290f5a 0x3d9c33c83ed11d2 0x18a44b0861512c6 0xd3470782b508a6) (w 0x744ae862512b2 0x109442c86d90ea7 0x383c4b1870f06aa 0x1de61658f288e1f))) (q (q (w 0x2a0c1aa86251e0a 0x744ae896307da 0x1e0e707870f0086 0x186c34f86e700ed) (w 0x2c4c31784190916 0x5b44da87230d5e 0x323c3b5876d0bc6 0x10f440983750c86)) (q (w 0xd0c771866919ea 0x25544ac84a10632 0x23a4081892f1146 0x25744b18f670cf2) (w 0x246c2068615003a 0x3fa44ad82cb0f06 0x2f6442c870f0086 0x1de7b386b71c1e)))) (q (q (q (w 0x1dc19e82ab0621 0x10c7f4895b0596 0x744ae8e0f0e1e 0x2f6420c885880ef) (w 0x1884312896106aa 0x744ae8e0f12b2 0x1dc34c861512c6 0x10ec3be876e8c37)) (q (w 0x23a4081891b14f6 0x258c7b3867907da 0x2162310c9611c1e 0x18bc31084250ea6) (w 0x185470786ad08e6 0x180403b8397081a 0x131c32b470f8c36 0x2a3423e82f315be))) (q (q (w 0x1c3c31486270d4a 0x25744ab893112b6 0x1dc1cb8f67003a 0xb2c7d346a59fd2) (w 0x1a940218ee31e0a 0xe5c707801d12ba 0x1de30d860100ee 0x377c42c8b371a6d)) (q (w 0x89410e821712a6 0x1df21cbc9610206 0x282230dc3ed0db2 0x1d3439483090c66) (w 0x1adc4ac82730c36 0x357440988cd0112 0x23a449883e70466 0x25744b18f670cf2))))))))) (q (q (q (q (q (q (q (q (w 0x383c03b8615003a 0x9cc57d461b8766 0x13da352c679119a 0x5b486f86a50d6e) (w 0x186c5b383eb15fe 0x11341d9839710f6 0x3d9c474810308a2 0x383c00e895d12c6)) (q (w 0xe5e4b080770c2a 0x2eb435087470ed5 0xfb447481030832 0x185470789631ece) (w 0x274477244199236 0x2cd43b5876f0e8e 0x106442c80371026 0x3d9c1f688e90206))) (q (q (w 0x246c30a8e0f12c6 0x15c071817689ef 0x1d940e881d50746 0x1ba436787ef0e5e) (w 0x438c5d68ca30e3a 0x3d820bbc43b1942 0x1b3c02b80230d42 0x7440ea83a3074a)) (q (w 0x1dbc392875d13a2 0x255474581770ed6 0x23a4081892f1146 0x258c7b3867907da) (w 0x246c4b086151c1e 0x106442c417794f6 0x1dc707840702fa 0x256c16389ae8833)))) (q (q (q (w 0x10641b28a8d0db2 0x258c7b3817710f6 0x29ec4b080771c1e 0x5de53d896109ee) (w 0x5dc02187791ab5 0x383c4b18931072e 0x271c389439780ee 0x106c20b86e90776)) (q (w 0x391c46682730c42 0x246c53d86d912b6 0x189415a8959089a 0x25544b083970522) (w 0xfb447489311146 0x25744b18f670cf2 0x1dc30a8e0f003a 0xeee2588e4c872f))) (q (q (w 0xe5a20bc6af1ecd 0x18ca1cbcf670d5e 0x9cc18187510e5a 0x101420382bb15f6) (w 0xd44181ca8d06ca 0x19e44748177068e 0x383c00e895d1ece 0xe5c158831900ee)) (q (w 0x1de42024177882e 0x10c77183650563 0x3d9c03b839702ee 0x383c00e895d12c6) (w 0x64c3c7887a80ef 0x256c647816d0206 0x10f43b58fe90e4a 0xd9418c8103081a))))) (q (q (q (q (w 0x204c7b38e0f1dc6 0x25741a0891b0686 0x3b8c1b282b1003a 0x383c7b3801d12ba) (w 0xd54181417792c6 0x23a41a6834706a2 0x744ae8f670cf2 0x5dc46683191c1e)) (q (w 0x15471e8a068563 0xd4c085876b13b6 0x258c474825f04c6 0x5dc46683191c1e) (w 0x187a181c2b11236 0x1dac3dd87cb166a 0x1d344ed8b6116da 0x402c5038d090522))) (q (q (w 0x255413984050576 0xc644ab81031146 0xd564ae8dc51026 0xaec760817d0815) (w 0xbcc21a8d09154e 0x40c6e28355081a 0x246c18c895d12c6 0x37c55d435584e6)) (q (w 0x43241d283a10042 0x2a9c3b580590eba 0xd4c206810b1a12 0x97c13183750606) (w 0x40c49788a306aa 0x258c7b3867907da 0x18c418c8e0f003a 0x9cc158891b1f4e)))) (q (q (q (w 0x5dc46688e900aa 0xd5650d8b128607 0xe5e183874d148e 0xd6c1b283491e5a) (w 0x246c02a82730606 0xc640bb88cd0562 0x3d9c33c895711d2 0x156707801d12ba)) (q (w 0xd520bbc273072d 0x3cb4085876b0eba 0x258c7b3867902ee 0x42e1ad88e904e6) (w 0x14244a990d517d1 0x24c433a84e3100a 0x25c43d817792ae 0x279c2a585cc8563))) (q (q (w 0x258c081876b0f52 0xc246a184dc8607 0x276c55581d303aa 0x254c36c83030e4a) (w 0x5dc271850910f6 0xc8440982b10cea 0x228c085831b064a 0x383c1f68103125e)) (q (w 0x258c7b3801d12ba 0x23a4139805500ee 0x165463b8b668217 0xe841d383b30563) (w 0x383c00e895d11d2 0x16a42d985768607 0xd5627181030b9a 0x19d41aa850912a5)))))) (q (q (q (q (q (w 0x258c1818763146e 0x1dc707801d12ba 0x39cc41b435580aa 0x5b443d8a8d039e) (w 0x168c59186551626 0x40c498851f00de 0x2e1c1ad866f0cf2 0x422427e89571262)) (q (w 0x2574409808d0a06 0x1dc7078f67003a 0x42c48d835500aa 0x19d4474827306b6) (w 0x15403b801d12ba 0x18418e8c8c80df 0x23484d83070612 0x2aac3fc86f30702))) (q (q (w 0x16cc2e687a90f56 0x1134206842510b2 0x1c2c3b283a10766 0xfb408188a312aa) (w 0x9cc27186311026 0x377c6cb8a14839f 0x10947798add089a 0x17342e785b310b2)) (q (w 0x2a3414881cf0f66 0x19bc3258fa70caa 0x1bc4a9867509c6 0xd6c085891b06aa) (w 0x3d9c4ab81031262 0x383c00e895d12c6 0x23a4139805500ee 0xc947968aa680df)))) (q (q (q (w 0x42e1398103015a 0x5dc41b83bd05d1 0x246c0858813006e 0x16cc42c81891496) (w 0x19d427185cd0dda 0x258c7b381030f66 0x1dc707801d12ba 0x42e474827300aa)) (q (w 0x10ec174840d16a1 0x40c01b8837077a 0xa7a01bc8e91c1e 0x9cc01b8813064a) (w 0xde385877511d2 0xdc42c8ef71759 0x258c7b381031236 0x21ea01bc10b0eea))) (q (q (w 0xecc1ce85951bfe 0xac44ae41778206 0x312a0e7ce0f003a 0x31f214fc3e70466) (w 0x73c14f82e90442 0xc0c0bb83a5021a 0x23a4139801d12ba 0xaec74141779c1e)) (q (w 0x5dc40986330816 0x1c2c3978765006e 0x23a41398e0f0216 0x21c75f8ec0806f) (w 0x18cc20582bb0612 0x1682085c70b0e5e 0x422428f808d1902 0x19d46c184e30a06))))) (q (q (q (q (w 0x24c4056810b0f26 0x1424633410b92ae 0x19d20bbc10b1026 0x1bc01b89530a12) (w 0x744ae807700aa 0x1cb431e8638839f 0x1d444ad829f880a 0x2a9c18386d9081a)) (q (w 0x19d42819089011a 0x73c40983250cde 0xdc4a981771236 0x258c7b3810300de) (w 0x1dc707801d12ba 0x1be474827300aa 0xc1c206829f0ea1 0x140c844808d154e))) (q (q (w 0x40c33786751ace 0x42c48d832504e6 0x254c33a85091026 0x1bc1318365006e) (w 0x3d9c00e895d04e6 0x23a402a80771c1e 0xa7201bcf671e02 0x60421a406f9e86)) (q (w 0x28545188daf0816 0x128413f80c104be 0x19d44ab86b71db6 0xc4433786551c8e) (w 0x1dc03782cb0626 0x257402a89311ece 0x383c01b88cd003a 0x30cc0c580a68217)))) (q (q (q (w 0x2cca0bbc31305ee 0x5dc6478a150d22 0xc4418980310216 0x3d9c03b806f0596) (w 0x15400e895d1262 0x767078037119a 0xde21484271aad 0x3d1202acb7d0bb5)) (q (w 0x1abc294406f8116 0x1de00380050d66 0x42e3b587e51785 0x2814647803519ed) (w 0xa7631e8b30839f 0x402a14fc6b71d09 0xac6228844f055a 0x23ea174c73b0f51))) (q (q (w 0x1adc58e42f79e96 0x184a181c2c919f6 0x173a1aac6b70bda 0x69445643818ad6) (w 0x326a1cbc1e9043e 0x79c25b88fb039e 0x239c006818d1a22 0x345c038855a873b)) (q (w 0x78c0f3821f163a 0x2d3c14643e78322 0xf9c5394417862e 0xf9e470829f073a) (w 0xf9c66483031541 0x3e821cec39d14e6 0x11043d243e78d6e 0x6943498555080e))))))) (q (q (q (q (q (q (w 0x14a403b84b71ba2 0x744718007000a 0x73c1f388f10906 0x4340f4800511ce) (w 0x1de6dc8319003a 0x1dc0e7cfb711c1 0x79c75f821f0282 0x1de697839d03c6)) (q (w 0x294051818d14e5 0x323c5a1439d80ee 0x239c67b8fb711c2 0x28c539839d03c2) (w 0x23ca1f3c077014a 0x154220ccc8f0dba 0x2aac53484e115ce 0x1abc1cb8dd10ed6))) (q (q (w 0x23c424186df11ee 0x7411288e3043e 0x3caa14fc087053e 0xbda14fc29f0a9a) (w 0xbde25b82cb184e 0x149c07c841911ed 0x149c25b42f785ee 0xa7c17b88e0872f)) (q (w 0x294539839d07ce 0x1de42780770146 0x338c2ee84d30381 0x239c4778df8853f) (w 0x1dc0bf80770432 0xbde36b88fa80ef 0x35546a98a35179d 0x834103882d109e)))) (q (q (q (w 0xe7603b88eb0602 0x62c61382cb072d 0xe5e17b88f7001a 0x33c17384710109) (w 0x9fc01680350c5e 0xb2418a867514e6 0x23d47c28eb70686 0x32c427984f11012)) (q (w 0x1dc475830109c6 0xbdc47b86af0d6e 0x29453943e7872e 0xe5e1cb8aa1153a) (w 0x2ef40f4839d1989 0xf9c0c98397021a 0x1ae43578a7d11d6 0x1adc478848300ee))) (q (q (w 0x73c17b8b1511ee 0x119c28c8c6e80ef 0x2aac5348feb0aa2 0x120c2e787a90dc2) (w 0xb841c18b06872f 0x3640a6829b0036 0xa6e0ea814f087e 0x3f3a1c1c50316f9)) (q (w 0xa6c21d439d8d76 0xf9e4dc843a8537 0x106643081ef1249 0x110648983bf11f9) (w 0x23dc444802b16c9 0x13de817891c88cf 0xdb227ecc8f0085 0x168a1b6c597059e))))) (q (q (q (q (w 0x1a2c28cc4070fea 0x337a294c6af0d1a 0x14b428d454b867a 0x351a2bbc5550aae) (w 0x3d6c21e43df87be 0x35403180848b2b 0x30bc332461381a6 0x6544f784b68c37)) (q (w 0xd346a3461f801a 0x15340844621868e 0x18961158b948213 0x290a317c2191729) (w 0xa543d946338576 0x18e604b832717a2 0x25c14a87930c69 0xac4bf8947116e))) (q (q (w 0xefc5d08a1a8c6b 0x1a3625690ca8d17 0x2efa352c1931db1 0xe1c15846dd950a) (w 0x7d4642470f889e 0x129c5b84713877a 0x356238ec16102ca 0x1a1459e473b859e)) (q (w 0x185c3e047478cfe 0x32606481b28ea7 0x3a8a0d9cdff0085 0x2d923b6c7c50fde) (w 0x211a3bcc127222e 0x7a4101901b1aaa 0x169a3c1c97310d2 0x2b623d5c5a51632)))) (q (q (q (w 0xcdc45047cb909a 0xd8413e83110f9b 0x120c0fb8f788fcf 0x21f40fa84f68fdf) (w 0x3cca27bd0b51072 0x204e6528c13045e 0x217c40c841d0ecd 0x24b242cc9231326)) (q (w 0x3a6a451c9a1064e 0x259a452cdff1562 0x34944b648919122 0x1b5c49648ad9ee2) (w 0x23561658642919b 0x264a46ec2bb2261 0x137a474c90b0db6 0x22c404493189ea))) (q (q (w 0x8e419f845292a7 0x256608d855492ab 0x14545d249618ad6 0x26c61ff8e6a9353) (w 0x449a4dcc08b08cd 0x360a4e3c773146e 0x65c3d849d59e62 0x27762b489e893af)) (q (w 0x282a4ebc19513ad 0xc0430f49ef9a1a 0x28261a186748c3f 0x284e192808921cd) (w 0x19d2519c48318a1 0x13942e64a7b8c52 0x4d410d81e09507 0x4fc0f34a858326)))))) (q (q (q (q (q (w 0xec2558c193014a 0xa0e09b828307b2 0xf664f486170cf5 0x79a33dc2850085) (w 0x36ac2a949e99c76 0x17f41784abb92b6 0x2b0e5b5876a85e3 0x67444b88ff0e3d)) (q (w 0x5341f980570036 0x10ec0ea80d9029e 0x1e943ba872f0e36 0x45c0fa8ba50aa6) (w 0x38d44ec8aa6833b 0x313c27049d98086 0x2b663578f589597 0x112a56ecc311fb9))) (q (q (w 0x203256fc34b07c2 0x4424429887503da 0x22d475a8bca95cf 0xbac0c4819307b6) (w 0x114420384050562 0x4072574c1e9089e 0x2bf61808a890672 0x7fc73086a51035)) (q (w 0x39e41f0883f03d6 0x108c21081e910c2 0x1a944114b19884a 0x2a1c42381ff213a) (w 0x114c58c86d910d2 0x108c21081e915fa 0x30c445e4b19884a 0x208c58ec1931637)))) (q (q (q (w 0x2a1c42381ff213a 0x2cae21281e910d2 0x7fc7308b1d1035 0x39e41f0883f03d6) (w 0x7a459586d910c2 0x406421284230842 0x102c45c8ebe963b 0x25ac73088b98326)) (q (w 0xd2c40d820703da 0x2cae80c88611cf2 0x7b44b988b91119 0x23041a58823040e) (w 0x114c59586d910d2 0x108c2128b19163a 0x22e680c81e90842 0xbac1338afd1169))) (q (q (w 0x22e4228840515d2 0x2c6a175d01903d2 0x223441181930d4a 0x1a960f481ef040a) (w 0x1a40178b4304ad 0x208a45ccbcf03c2 0x7e44b988471dd6 0x22e473081fd03ea)) (q (w 0x109c214840b1182 0x24b435288690312 0x40640f489511312 0x37e479046a585d6) (w 0x102c73c88b91cc2 0x7a40c484270852 0x1b644a089792032 0x1f5a214c2eb0d4a))))) (q (q (q (q (w 0x35546ba88b99862 0x814730883f1036 0x10a443081ef0402 0x7a435286d9124a) (w 0x7f44b9442985d6 0x1a9679086d9125a 0x2b7a236c47708d9 0x5e459d4adf8466)) (q (w 0x28b610a8a2c95d3 0x1aa258cc2131da9 0x39dc85f46a9845e 0x1b7621286dc9637) (w 0x2dda3e5ce110f95 0x7ec7864b1d97da 0x9a61348d849657 0x942207c1ef081d))) (q (q (w 0x128c02e42518be6 0x284e0fc8a1280bb 0x3bfa096c4730259 0x63c5f54b2f844e) (w 0xdb6006836c966f 0x18e213ac22704e9 0xb2c189463983fa 0x3ee36280fa9677)) (q (w 0x4b227cc19709f1 0x28c59b412d8a0e 0x61e0c38274966f 0x101a13ac2cb1905) (w 0x10625a7d0190852 0x2d3c0c490c10db2 0xbac2148bb11cc2 0xc942ca42eba032)))) (q (q (q (w 0x1ae400e44198112 0xea47ac89eb0853 0x1abc4cc459585d6 0x1c943b5843b077e) (w 0x23cc20e8595169f 0x3d64492899b10c2 0x6240b682eb0752 0xc9c13d4b51a032)) (q (w 0x155c2b6860304a2 0xd7c29a80e71a5a 0x1cc43ab87dd0e7a 0x3a7c7b282930e6a) (w 0x105435c801d024e 0xefc21f843b05c2 0x298c3b58ad9134e 0x1ca439289d1148e))) (q (q (w 0x23ec45f89870b2a 0x2d4436c892d10d2 0xbac7ac86790752 0x640c4816d07da) (w 0x40640cb81951f96 0x17a41c9888e8527 0x166c2da8b7d0946 0x211c11b85db0bbe)) (q (w 0x3d642af83710ade 0x65c0ca8fcb0016 0x269c4c4854d2032 0x8dc79285da85c3) (w 0x9ec4f6861c8727 0x146c07383a70c06 0x11a43a087c90f2e 0x16c42978fab0f02)))))))) (q (q (q (q (q (w 0x380213dc48f0b96 0x8dc1c9844f0a8a 0x211c13d8973091f 0x1b4415083b3078a) (w 0x14542f486990d9a 0x269c170855314ce 0x2c1758f590cf2 0x291c4e882930032)) (q (w 0x298c39087250f52 0x6547e585950e52 0x1534093816d032e 0x261c80c818910d2) (w 0x1b4213dcf590d5e 0xac2170c5531f7a 0xb842b4896b046e 0x1014160804304da))) (q (q (w 0x98c16b842315c6 0x26644bc83ed0752 0xf6c00442d78766 0x1a642f4453587c2) (w 0x2aec41f851516fe 0x3d9416b85350c3b 0xbac7ac83b31d3e 0x25e4093854d0016)) (q (w 0x18747ac42d79332 0x25aa30ec9990a9a 0xe4e2af85690726 0x1cc64cc86990da2) (w 0x157c2b48a2312d5 0x166e28a859b1a5a 0x3d6430e87310bd2 0x18764cc81270a9a)))) (q (q (q (w 0x25aa1c9c3931331 0x17a41c98d37091e 0x18741e2883f0b36 0x218456c899905ae) (w 0x298c3d4827b0db2 0x1ca439289d1148e 0x5b41758f590b2a 0x6547e5800b0312)) (q (w 0x153480c8293032e 0x3d6428c85e884f7 0x3d32149c9512032 0x1c7c7b0819b06ea) (w 0x2d940718057004a 0x2d1c3b5872513d6 0xefc203840d0876 0x253c09383ed125a))) (q (q (w 0x128c5be4025917e 0x176c2ef8a87111e 0x9416bc237080e 0x211a012c9511312) (w 0x157c1b88025210a 0x49c2a68d2d0aae 0x24b41df8b5c804b 0x15bc42382d785ae)) (q (w 0x26242a6855f06e2 0x262416b439392a2 0x8d427642d792a2 0x131c26691231046) (w 0x2df425985a51f96 0x49c16b858f1782 0x1dd429389511312 0x1e943978b65010e))))) (w 0x15341498515004a 0x19e480c827b134e 0xbac1d48c9f1eb2 0x5af))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,14362787926),(18,3813681989737640123512322913251381512625192991),(21,16241279009),(27,68915745429563624255717533),(28,109413622153383),(29,995394484165582994),(33,1425454),(34,55616823422433217888854151),(38,7822338328240803946633),(40,557135888315051691075982991500),(42,8412728726288393060512),(45,9150666050926625734753),(46,517519691585273118271856623762),(54,133605092581515),(55,2951812335760220307473),(58,16616688715103144019930474951534026758),(59,100067303481398),(60,702645114417717281),(92,37887399680271670017446015595208384655),(94,114910240563337),(100,66498631664601462463430801),(108,708186330525489717430808944659),(112,56831271426894235268499945912483201058),(114,34457485285851971472023562),(116,534854176828936409132123234440),(117,557138306314228841378277933192),(123,1089992070465749194),(125,1035928528602734689),(129,14362001441),(132,968336594128019479),(133,1020135437826175646525613670425),(135,6309002671831451426838),(142,1080969475833340078),(150,596752388456989396940082192529),(161,1581239),(165,1089987120515678387),(173,8782530966338704686193726175051807),(175,1058448728514699406),(187,480377259018836667924221132934),(195,72846193135295276053045387),(204,878304192523108507),(206,460540294192295783837110362137),(209,212523165492200682788326650029407069528578917757329434),(210,1116998272919207993),(214,8412728721890346549408),(215,116560246309013),(216,133056008208589),(217,1288125153087315990),(225,4746613740603850056077746822660248),(231,12483739702),(238,5903674260600472608903),(291,873790146729820294),(292,873792345753075846),(293,873796743799586950),(294,124804368777350),(296,277330306866150144393750085666),(297,2535581006945450583438105581576206),(298,12987016787981905428497),(299,873791246241448070),(300,873793445264703622),(301,873797843311214726),(308,8412526041763293757582),(314,8670987630975357657242),(316,1089975025887764626),(317,8633877952447732178975),(318,1085468127255675049),(321,824256599686324359),(325,58034896418080613427060769),(326,1035927981128999046),(327,1035927981531652239),(329,74962034856219285826781308),(330,71946493676246668789299004826024402958),(331,98417029406867),(333,239478555724302879372056982676053456799775627191435274),(334,596758131592515842923497349264),(335,557139514502165181710097055882),(337,123708548259985),(344,8412584595705812050080),(347,70427603630808318149271692),(351,10994736881380184383498),(354,873804443132747949),(360,73145915760945114779795570),(361,1053937981860438154),(362,1053944579064422538),(363,614088989947832630180617838623),(365,240186966941167111731060932625),(368,511841506800300719987525046715560516452374),(369,6715331001493094449206),(371,842260552030011537),(372,1589827299216908310),(373,15704932385),(376,130304208887976),(379,12214755382),(380,7674696810111240904840),(382,130302598029450),(385,56523997470041351514079371),(405,792352656692724705340707766304),(406,136905037275306),(407,601709589665870997894708338833),(420,8892357563211104788625),(426,1053969871657287846),(427,106115422830749),(431,11289920815357093109778),(435,126456320155719),(436,72846193360509896198996128),(438,73148682898672905106964619),(439,1089971177462849682),(440,1008923972597653593),(441,599221316474133020535635976306),(446,1089933789302071357),(447,819742553758736438),(448,12986944724889504055321),(449,8892357587952935248066),(452,467997858884264306003884032134),(454,134702725243050),(457,53172913082745719983509616403505668128),(459,155185875094005305429377068496044394020887),(460,310372248648528833011484091986929035346056),(462,16107626608),(468,1917111),(469,7158160953350030549130),(470,4766930814040091064588401508540555),(471,842273747041992855),(477,1058466872469971101),(487,68917073689727917956006041),(488,74962293200719305290121384),(490,869290946961080477),(491,12322934004626560786446),(492,931039112868091517959456620582),(495,338961450738219135184869013297597974118514),(499,19647258430245742634549270),(519,19647221500728248306376718),(521,7084252354570109820987),(523,8486322025257252274310),(524,19647258389713345988214801),(527,34154552733070276230897686),(532,16308944982),(540,888878731603387024313852297264),(544,9150449853946866901047),(559,8892375605098747134086),(563,86447125146319662665621518),(564,14794739153262386675778),(566,1085496718383653069),(576,436896997509955606),(579,117661167575174),(580,126457260597382),(585,4549863866991713334727723922855662039916445762),(590,128108541304966),(591,264090190680628968118910224740688704430112),(592,8486322025807343861928),(596,1049465169229701254),(599,1486246156249423882),(603,128656954572938),(608,4612122915974116999197),(610,8892357587951122882713),(612,14094540954),(613,129207784546474),(620,1080969473349263407),(627,14765211723),(635,1008911880251703329),(636,1089988770118361227),(638,1058448728715903022),(640,72845344589573134576918664),(648,131956429430928),(649,1013431425616298014),(653,1522279351851835410),(660,134706483388570),(666,8412584594056007590023),(667,1116992773347090489),(669,16617236399593237087901235419493253126),(677,1085494515534741673),(684,8670996659068152242370),(685,968384981230633102),(697,123314123386405014953541657),(698,1585333595798052896),(699,103375628089502813068115986),(702,8412692696941886718105),(705,3481903),(709,9187505488733100589209),(713,1121502421899804825),(715,1058448728715944075),(725,123315045737123898500644930),(744,299616551934913576221182001177),(745,123709018079389),(754,194621209395299),(756,614092012926716688527108096178),(757,1859799),(758,16242262243),(760,125903880405126),(763,4316799350066922192914),(776,1008923974476701785),(777,515044718053547161499015979144),(780,2454431560583041301546289728946210),(781,4169450593403546238990),(783,128655411011631),(784,8929309605300572397682),(786,1013430875927584921),(790,1117024664621465800),(791,1013430875927601309),(793,6309146801864008130574),(794,40213609309650096820791241441123098655),(795,4169401058205423108110),(796,2292159902540341457798651953037343),(797,869297544030838929),(806,1121502422637977753),(807,8296213649545309759541139105619982),(808,307042076882487431396084695084),(811,75264524556531677361733805),(812,1053939631262097546),(813,131957301805228),(817,34155991790799199368519694),(829,100616522227758),(836,87971601760395),(837,36572404367797585294180384),(838,7489814993670622150673),(845,9150675030637351862389),(849,307044495029234019142147137554),(850,1053965470992179231),(851,129207717478605),(852,8301958157414907936913),(853,616567288136508743590943850657),(854,136355885252788),(867,849285203524070375709834149968),(878,7121285480150742540412),(881,2515301073221988146218706173182010),(887,1089988771125354635),(888,8928940284290255675506),(890,14351864145614343323654),(891,4464580488031405129753),(892,14499438098204019736582),(893,14315123789751604543522),(894,2312442300355490579888528234397714),(895,14942159955973048975366),(896,15089733908562725388294),(897,15089887040847405711394),(898,102815008735247),(899,8855495625551522644155),(900,1932097572630560800),(901,3547439),(902,750248187656341085507639566350),(903,8412584595705744941216),(905,2398324455051618361358),(906,3481873),(907,3514641),(908,3514649),(909,3547417),(910,4624936620792319960538468557439124),(911,163425615864559321056148537350),(912,188030850195478),(913,3416349),(914,3383583),(918,3514655),(919,3547423),(921,14647165183078376472610),(923,2271889873848535144671761798807592),(924,96718677764131256539545629),(925,1058449279075737739),(927,1540287703315832914),(929,3186987),(931,4464630027627306311705),(932,3350827),(933,10551974489564368805902),(935,34154552733070276633559054),(937,299615645461810701747874029590),(938,3186995),(941,869282149592932502),(942,3383607),(943,1400655222267117600),(946,3547447),(947,2398346971400487747601),(948,80273610948675),(950,130568453148416927244681254),(954,3547457),(955,3187043),(956,26297162157928485549760526),(957,1008911880251637793),(958,573056277536748356194017755358364885770287),(959,3318099),(960,14942313105852063088706),(961,1008892088303976481),(962,6774587281134231325916529580097602),(965,36574286084320138514137113),(967,1288047087694594065),(968,3514703),(970,3187027),(972,711649014735487006),(974,13208413754460270772294),(975,8929066404872709161106),(977,61056435924611024069853206),(979,1035908187906162790),(981,1008918480274292890),(983,4169432588352093552672),(984,1089951383434608754),(986,1080944184179867760),(987,864776900026572833),(988,1540347081171591238),(990,1504258906229702730),(991,2941263),(992,31435871654542306642878486),(995,1026942224498704541),(997,1085489020795371696),(998,72846193157825370428661928),(999,1116972981198831736),(1002,1080993118353596618),(1003,1053922586415644778),(1004,1103511113872875695),(1008,968361341193633816),(1009,15705358563),(1011,596756014607177867081553363110),(1012,16242229475),(1013,29319845722928921377816598),(1015,31133418919791600020480025),(1016,2040035),(1017,1859767),(1018,136355885326525),(1019,436897544447148049),(1020,3416445),(1021,14765604947),(1022,1026940026280878283),(1026,8892357580805304238225),(1027,1080963972637270070),(1033,75264044999728158022541457),(1035,477896845173195353846318374943),(1044,684627416971264024),(1045,581900129672843494267743715462),(1061,222109000089699),(1062,1026942225639678146),(1068,569510452266649154075951882262),(1075,9150670557278186627245),(1078,132506923581645),(1079,1085491218744606873),(1095,66801121396443998319747208),(1096,1031447472856350753),(1098,450658537199416747288189943862),(1100,837749804301860922),(1102,864771402066083904),(1103,11806479192865622130720),(1104,1026919683100868776),(1105,1080969472007086127),(1106,2730433400723600564246),(1108,1008886590141939808),(1110,131956428898385),(1111,8929070911221921120426),(1112,7896026202252887867535),(1114,8633923006042299809964),(1116,70728064121712008609448042),(1117,864776896872423488),(1118,8633918497494601515146),(1120,98967590600828),(1122,310374242490502703344517289643383903584392),(1125,111229846392136172734906443),(1126,12885844032),(1127,7084346957107501006992),(1128,132506721067057),(1129,1058452027854921882),(1130,1062978719843836079),(1131,10551785325185745502233),(1132,1026935627563204762),(1134,6308998163284021731350),(1140,15436562534),(1156,837768498281513018),(1176,1504264402646474766),(1186,1080980472493310064),(1193,819734300642762767),(1194,1013416031379906705),(1196,12617969311017995788313),(1200,12618009843414642122777),(1211,1035926881885814886),(1226,16108044400),(1227,11142342353119804121105),(1236,63774084003459423694700566),(1237,8855301948225745174700),(1238,1504264404458881094),(1239,103366643761311),(1240,7158187983745028841627),(1241,4908818546559033628816563004235798),(1242,3383655),(1243,2629919),(1244,708174849198650676556771614737),(1245,2548015),(1246,31435871654537908059422734),(1247,9150621011629736509529),(1248,69518842983037269615321177),(1249,2810177),(1250,106394622792095407274688544),(1251,97025225896786691707600928),(1252,102265184968719),(1253,2941215),(1254,19647110820264355939172366),(1255,7121280982050149761170),(1256,3449209),(1257,1445722007819452472),(1258,596756016009261034817843495081),(1259,1089973924563828850),(1260,4868209155163492134113735046586382),(1261,3383599),(1262,113643491678320666228826199),(1263,1008889889078911009),(1264,36574286124867380446691360),(1265,36574175471427282584993817),(1266,36574286124865180886564896),(1267,12986944725439260139551),(1268,6936818032266620067982),(1269,10551929453568162258970),(1271,279794095989347741577211330592),(1272,1896081971361808440),(1273,36573843430029008950460454),(1274,648596970684858415),(1275,1597594),(1276,3481959),(1277,2629935),(1278,3088695),(1279,34156139261156903793066016),(1280,3023183),(1281,123709354016928),(1282,1058448728514674830),(1283,11142297321521979711530),(1284,1085495067505189009),(1285,11806425149669892284448),(1286,1292558934397468686),(1287,8670739917045080899614),(1288,1288055334031802390),(1289,31132238202052500856758289),(1290,8965991420966902775942),(1291,1013406134097330321),(1292,7932924206644854997131),(1293,11437526296992653131814),(1294,8670987639222433071242),(1295,14508844018487257410519054),(1296,1058448728111824942),(1298,8412728728487013384346),(1299,19647258394216945615552526),(1300,6973693518111768363158),(1301,12618009843415447429145),(1302,8117283551094550700171),(1303,5903674260600472125494),(1304,963850593868234838),(1305,66494720499927195075207182),(1306,55011991514685236757053486),(1307,3514721),(1308,2892097),(1309,1445708812874547232),(1310,3481935),(1311,1085473625417785504),(1312,1085491219751575712),(1313,2951812344557387202574),(1314,255041945181136770822800809998),(1315,3449143),(1316,1292586425543950368),(1317,869297544366366874),(1318,80273610948732),(1319,4665429632826924035383116312084502),(1320,1080994216724144288),(1321,64080595611984007657504902),(1322,34156139337730741036646417),(1323,1802435),(1324,1445722008624758840),(1325,2629943),(1326,19647073926779507122053142),(1327,2810167),(1328,16926990828142991851642902),(1329,3449175),(1330,2810143),(1331,26599578080260235488083990),(1332,3383639),(1333,3088727),(1334,10588822942266880737311),(1335,151046518514938761147261861910),(1336,1292563332980850710),(1337,819735405792378934),(1338,2810191),(1339,1508754259519782934),(1340,8855148809893817745441),(1341,1121528812326486185),(1342,9150593984536427307062),(1343,1013428677173059743),(1344,9150593972441799458873),(1345,1585320401323008032),(1346,968376734893416593),(1348,869293696008290350),(1349,869297544769192109),(1350,963869287847886934),(1351,14315123807345938333762),(1352,788217906391629963),(1353,720663361889706131),(1354,842261101920067731),(1355,475417337985124352786172477498),(1356,1589797059895279630),(1357,788217356233130129),(1358,102815008735374),(1359,1058448728581857446),(1360,842269348257251467),(1361,1062978718233223343),(1362,1085473625686343855),(1363,19647258394225192422604814),(1364,34155733468816078933450784),(1365,3383631),(1366,1508759207389298720),(1367,120959836577951),(1368,842273747377578119),(1369,1026931779137937562),(1370,1085473624679514269),(1371,1589827299216908370),(1372,26599578080260235488075790),(1373,846821716927538641056337379350),(1374,136355885252797),(1375,133056410042422),(1376,85766269542459),(1377,1445703864736694294),(1378,1053928081825734717),(1379,13208413754460270542886),(1380,19647110820264355939139598),(1381,1504323226518642702),(1382,842269899086766219),(1383,14508844000472858901004302),(1384,127243907148985244444270679),(1385,8486340030308973068315),(1386,1008893188419747873),(1387,1117018616703426774),(1388,2040042),(1389,3481969),(1390,70729023356914588026282118),(1391,869298093518168209),(1392,106115020226720),(1393,1116994424628682904),(1394,11806208971939372072977),(1395,864778000343892001),(1396,824246153520504977),(1397,8892384587557446713513),(1398,716158662750707862),(1399,968376734893449369),(1400,1116998273120780461),(1401,564565645425489045818807885974),(1402,8412683687543608795336),(1403,851282596570955932),(1404,93696068076206599713513494),(1405,7651246166),(1406,8633945520192078864556),(1407,102816753819802),(1408,102815075917966),(1409,16624574905800796888285198),(1410,136905438937190),(1411,2028404384168011861222355525255174),(1412,13208332681418425950255),(1413,869297544769216672),(1414,3914968098695956487066825440510088),(1415,9150639008432972570679),(1416,16711041110),(1417,8053997654),(1418,7651115062),(1419,19647258394225192691040270),(1420,87421711753363),(1421,54408192786752015330115617),(1422,9150670557827942711496),(1423,1116998270905163831),(1424,63475173277808086433841299),(1425,120960373448863),(1426,972895731106103367),(1427,13872496542762075086873),(1428,2730433392477196206094),(1429,436899743470403601),(1430,129207784136843),(1431,616566985314505793359047762065),(1432,8892393616199057277072),(1433,129207784038539),(1434,96718529974000387191210001),(1435,8412557569709665673355),(1436,7084261359569871495198),(1437,1058448728581857422),(1438,4464634531228745654297),(1439,1090000317541171405),(1440,118211057508499),(1441,128653599170707),(1442,279794095952431733781381193750),(1443,19647258430258388293386262),(1444,68916704763853643288092819),(1445,120960373448851),(1446,842269349196808334),(1447,710651033426903510309187018784),(1449,8486213928416270622745),(1450,133055672631453),(1451,1085497268072218825),(1452,8560329705973257412745),(1453,1013416029702013078),(1455,8855504637700055998634),(1456,123617277192009961460531234),(1458,10551929453568162258958),(1459,963870386419859479),(1460,133605092835482),(1462,3449191),(1463,1053926985334677642),(1465,118208171499662),(1466,8855301946026721869968),(1468,8412728726839155589314),(1469,9187505493132019597506),(1470,1026944424931295426),(1471,13872496542762007986201),(1474,74960522106096258303393944),(1475,8892357587952331268290),(1477,596758434229898198144056254608),(1478,123709555318944),(1479,9150598488137598763160),(1480,1094477526070542490),(1482,123709823721632),(1483,1013397337668722827),(1485,1657386792527863856),(1486,1013412731167121555),(1487,12986944727638752886809),(1491,12359863512773765292057),(1492,1013430876196315281),(1493,16926990841650492131688462),(1494,11806479192865420607517),(1495,36574286084320138514333728),(1496,103366643826847),(1497,8670992143371883397274),(1498,8670992147220174094495),(1499,1085497268139204777),(1500,40212879281571180919325734689263722610),(1501,4169401060405654667278),(1502,29319698144468883111936022),(1504,8412728726838417309849),(1506,29319698112917294823981078),(1507,29319698112917294823981070),(1508,544757696257681158551681302668),(1509,711654513233231905),(1510,968361341327909006),(1511,87971601817742),(1512,1585329197751697440),(1513,129207784300683),(1514,74961887183172657987985472),(1515,3579064711052293357600),(1517,1292563883072307222),(1518,16926990841650492131721238),(1519,26599578134303431016497166),(1520,1657386792527921249),(1521,26599578080272879938953242),(1522,8966176068551893532811),(1523,122408351372412926619615298),(1526,16175112400),(1527,869297544366383261),(1528,1085481872358973600),(1529,869297544769020057),(1530,869291496448458889),(1531,1117015867454570701),(1532,129206173646947),(1533,123709018054801),(1534,1013416031648391321),(1535,3514711),(1537,1117027411990945952),(1538,36574286156395326617550880),(1539,87421510336545),(1540,869298093987979421),(1541,3579082725450802528270),(1542,914284056844427281),(1543,2951812335760220307470),(1544,2951794321361710825489),(1546,115462278439051),(1547,3579060207452397232153),(1548,11437373169657520209951),(1549,36573843362462369485094944),(1550,1053937981860438159),(1551,299615645461891771489036132384),(1552,1085497268072095913),(1553,1657386792527601681),(1554,4169297444625050714129),(1555,1094477525197996179),(1556,4169450606599229603872),(1558,12987052816778589241376),(1560,87971601719435),(1561,7158129430352400441490),(1562,2434166482744992868098160277864488),(1564,15532703509395867631641),(1565,968361891486376071),(1566,127243907144476693860114454),(1567,7626953570371634206016490371997718),(1568,87971601694743),(1570,124806650757288),(1572,87971601793047),(1573,1085473625619144864),(1574,3579082722149448949774),(1577,34155991687204313848217632),(1578,163425616196627736531044589574),(1580,931039717331005828323848421448),(1581,11806353092076122865689),(1582,8892393618398818992328),(1583,1085473625686147217),(1584,132506990485703),(1585,120960708993171),(1586,2908499),(1587,1085495067505336465),(1588,1094504467595583690),(1589,133603548512320),(1590,183624683593798),(1592,103375628089503363965288518),(1593,15906463915),(1594,824246703410593939),(1595,1085473625417654417),(1596,12323911287394498347078),(1597,299610809352780439751368302624),(1598,102815075917974),(1599,129207381745803),(1600,183632065593358),(1602,16926990841650492131713038),(1603,1544765462204956694),(1604,108211921663782136115421254),(1607,1058448728716075162),(1608,873792346357121158),(1609,1094503917571096746),(1610,869290946491195534),(1611,106394622413788640529014816),(1612,26297162157915291007500302),(1614,4464548965583463874585),(1615,15704965174),(1616,11806479223652350337056),(1617,117269494144196338226946082),(1618,8412728729037172129949),(1619,122105197422654854925770786),(1620,115462278439071),(1621,851283146058317978),(1622,102816485294234),(1623,819754099772031030),(1625,8412728714191080464529),(1626,1085473624813813926),(1627,792729753027223687),(1628,1085463728873414798),(1629,1058449279075868826),(1630,87421443268750),(1631,1085463728604979342),(1632,1013397337870123150),(1633,1013412731167154318),(1635,1094478076094881962),(1637,3579064711052293046286),(1639,106114214731921),(1640,869298094323531929),(1641,106115020071065),(1642,6494042131302062342279),(1643,7121294492848293650486),(1644,36574175471422335722389542),(1645,4564077006535383658608659358941318),(1646,869295894964723857),(1647,1040428282691272873),(1648,103366643761299),(1649,544755278406032920444406988938),(1650,869296444452053046),(1651,1819518576525467666),(1652,16107069552),(1653,128457039213589584102948912),(1654,7158183480144327598234),(1655,1950084479993561102),(1656,1364652816479936529),(1657,864795044317855900),(1659,873796744135131270),(1660,118208238706835),(1661,8929066404873044705419),(1662,7158124910807975280774),(1663,73147133372170714242826386),(1664,131957301944492),(1665,968376734960574611),(1666,87421711687819),(1667,8855274904080005603375),(1669,1085473625619234989),(1671,8855495625550381531290),(1672,116009148244110),(1673,869297543829495962),(1674,34155991687204313848086545),(1675,963870386017198219),(1676,1089992620221554834),(1677,8486511180284925698087),(1678,4169279430226541232145),(1679,86871082655759),(1680,1504258906229702670),(1681,1657386792259026961),(1682,1008885488952279121),(1683,4169401058205691543566),(1684,215418191336774990135071858702),(1685,31133086873864435977625614),(1688,716156463526002742),(1689,129207717437594),(1690,15033909344),(1691,12987070831177165439005),(1693,554660008826812758685718421535),(1694,26296202859679909463449614),(1695,1504264404458881038),(1696,864777994169081871),(1698,8929021365024385925136),(1699,1089970077414260850),(1700,8412584591307564245127),(1701,73147133340642768407642226),(1702,564559297937638673671957897362),(1703,79173159493713),(1704,102816283967647),(1705,788217906391621767),(1706,87971601784979),(1707,8412526042313250930856),(1711,1035914781552861214),(1712,810742502202261534),(1713,864790096045736000),(1714,7084337941660231131200),(1717,7084391984856363483200),(1718,1035945574924869696),(1719,133603548258368),(1720,102816753819818),(1721,8375664084311025746090),(1722,87421443252359),(1723,1053940729431351434),(1724,52594139911488624389079174),(1725,1013397337601654926),(1726,9150670557278186635437),(1727,1585329197751664672),(1728,123159598211216),(1729,72846340947976033335263408),(1731,69520060742900351029821599),(1732,968361891486474387),(1733,255041944258723001544604901393),(1734,842260551761551505),(1735,788217356300238983),(1736,968370137823658119),(1737,1053960520640651402),(1738,968376735967305887),(1741,480374841093338395980164317318),(1742,73146948904731627220058258),(1746,31133418919791602235080726),(1747,435806883542358030672054009992),(1748,6899802946929194852494),(1750,1058470170803527855),(1751,596758131740044754020080148640),(1753,72846340763301508094984358),(1754,9003105606939358675099),(1755,8412728724089973784721),(1757,1085496717980590253),(1758,129207381500043),(1760,873801694353555615),(1761,72846193360509896266252482),(1763,120960373448861),(1764,31133049948863736691679246),(1765,12483543070),(1766,72846525446946367144100034),(1767,9150422813659485626426),(1768,9150548930945954291766),(1769,74959009283906837427200087),(1771,1117015863091470423),(1772,12322888965331752443921),(1773,34155991790799201516257294),(1774,13208337187767973240879),(1775,1117015867252736089),(1776,8929233021562488823895),(1777,8670811988390934077609),(1778,16643981427),(1779,8264843959342521901081),(1780,8929070911222122463402),(1781,106114751733806),(1782,127004197142558),(1783,842269899086880907),(1784,846779546430816403),(1785,58639839069350577686372486),(1786,14094123101),(1787,7121262966551994310710),(1788,8412728714191080497306),(1789,68917073721255315042222240),(1791,1288055334098952214),(1793,15235178663),(1794,1008892086759727135),(1795,13023865240132715405329),(1796,1013416031581102230),(1797,96768768458791),(1799,14362820694),(1800,16175112368),(1801,126452159406151),(1802,1089975025887764631),(1803,824246703410618515),(1804,7084252339176946802713),(1805,93469629595694),(1806,1504313883556061198),(1807,1117019159747502185),(1808,720663362090942603),(1809,788217906391654539),(1810,824246703410593945),(1811,869295895300268189),(1812,1080993118353195178),(1813,9150675058121249792105),(1814,7084369463005371957271),(1815,8412584591307564245134),(1816,1116991675178483832),(1817,1089988765688963158),(1819,1058442681200779430),(1820,68915893012529460567990440),(1821,103366643605651),(1822,103366643826731),(1823,8412557571359201657000),(1824,1026919682631073959),(1825,1089950282312196177),(1826,931005871798895159290219675704),(1827,8670843516337842946223),(1828,8855495604659660652719),(1829,123615100178952994481725446),(1831,1090000317608280269),(1832,8265010643666361106462),(1833,1400667318371532822),(1834,129206710657163),(1835,8412557571358597644445),(1836,8670811983992216232071),(1837,57128054056024804384047118),(1838,1080993118353236138),(1839,10335526995),(1840,15704768542),(1841,824246703410520199),(1842,13208413754460270772262),(1843,1040437628540108969),(1844,15503441950),(1845,7158178970498392998043),(1846,1013428676367556761),(1847,8671010152272834715817),(1848,1013416031379914905),(1850,19647258430254539801411598),(1852,1053941280395296874),(1853,1026919682631098536),(1854,68917073743775511530954897),(1855,86871083286543),(1856,8265082709507608682639),(1859,963853886832238615),(1860,1008905284121591904),(1861,963870386016215063),(1862,1008893188151312417),(1863,80273610948723),(1864,2744631),(1866,9150620988537844391975),(1867,1094476967924981783),(1869,1504242962169978911),(1870,12322888959833321889823),(1871,11437373169657520111647),(1872,869298093987979409),(1874,1008893184392421391),(1875,720663361889624199),(1876,11806425149670160719904),(1877,7932973744041330139274),(1878,1771099121151472033814),(1879,74961665921321318558793817),(1880,2398328957001978265617),(1881,8486213926217247629345),(1882,869298093920878737),(1883,1085463728873529489),(1884,869297544030847121),(1885,788222853254332551),(1886,10551749296938616569873),(1887,1013416029702013070),(1890,123709554950301),(1891,7158183480144327598237),(1895,123617129618052973334986786),(1898,720663362091032723),(1899,133605428256915),(1900,788217906391629969),(1901,1058442681200550027),(1902,463043377573595008880301309966),(1903,873804443132616861),(1904,73753441172555982942978195),(1907,132506923409578),(1908,68917073725751215135105169),(1909,8412728714190879137937),(1911,1292624905967648790),(1914,10551929459066727030809),(1916,1085495067035623600),(1918,68917073743771113484451993),(1921,1860004240370647057),(1922,8597218666330316988586),(1923,9187577559522083152025),(1924,72846193360509894789431449),(1925,8412728728487013326993),(1928,1058448727910498350),(1929,106115422896285),(1930,75264044999732556740444320),(1931,75264044999732556069077149),(1932,14757953769650516557876),(1934,869282149525799054),(1935,1085491220019667089),(1939,129206173704365),(1943,68917073743773313179074713),(1948,1360122824748253201),(1949,16644915320),(1950,11806461178467179749408),(1951,37783396393906147640672288),(1952,708159737625585710627062800398),(1955,16241918016),(1956,810742502202245148),(1958,7084391996402779259034),(1959,106394622792077815088644128),(1961,19647110820272602343530518),(1962,14206428078128464511811598),(1963,15704653840),(1964,1982698),(1967,129205167022126),(1968,282270278373146871828672757766),(1969,7158129427602614665262),(1970,26296202859679909463449626),(1972,13208332681419566800943),(1973,842268248410013742),(1974,71031476294353117611524250),(1975,12987052816778924843040),(1977,1089988767366824061),(1978,8855495607955443761286),(1979,15705309280),(1981,10604142622),(1983,12214689846),(1984,26296534923593984359268377),(1985,6715299469142836846608),(1986,842269349196734606),(1988,819741997224288271),(1989,15704719384),(1990,1085496717980688557),(1991,10201489432),(1992,100616052662419),(1993,10551929449170115747865),(1994,16241590296),(1995,98967590600819),(1996,289712426013869455805281026054),(1997,1089950282311655439),(1998,2398346971401226027025),(1999,9150404794861318774800),(2001,1080969470195408960),(2002,58639839069354975732777094),(2004,34155733486830477442932768),(2005,123314123386407213708361757),(2006,299601136580997818180438376462),(2007,1585388571379499040),(2010,15033327712),(2012,10588994084000590200861),(2013,1504317181419773966),(2015,15237474528977861599249),(2016,12483428368),(2018,8928940288138948984946),(2019,73148682903179255057121453),(2020,183632065511438),(2021,128652659474566),(2023,16242311280),(2024,8928926761944420720733),(2025,16107651184),(2027,869291496448516256),(2028,102264380407942),(2029,1597626),(2031,1982650),(2033,10589444526978938519566),(2034,702640713217089569),(2035,12322888965331752198158),(2037,8376917447770183825685918350065698),(2038,113643491624268673533354039),(2039,1094478076094881946),(2040,107295856132375647535620130),(2043,65289853400915678606860424),(2044,7121285482350571135129),(2046,1013430876934234265),(2047,1085496168627544240),(2048,122406174417886808991981574),(2049,31133049948863735617806350),(2050,129207784398987),(2051,1008911880251736097),(2052,105565599539264),(2054,6862891410292029530143),(2055,10551803340134145040398),(2056,128655343992862),(2057,1013430876934512799),(2058,15704998013),(2059,102266662387880),(2060,1917114),(2061,1008893188419584033),(2062,1053941280395296893),(2063,128657894359136),(2064,837756396002205711),(2065,16241279035),(2066,1982523),(2067,12987070839973862440989),(2068,8928926776787827171359),(2069,237499880914958),(2070,1058457524204880006),(2072,711652310518341665),(2073,711654513232846881),(2074,1080990361923018823),(2075,1914086472320417806),(2076,869295894494961809),(2078,810742502202146832),(2079,54408008319310178454085665),(2080,8855279415932480438384),(2081,1116976278793887833),(2082,614076597019353569527541760152),(2083,1116978477548707933),(2084,131956764057681),(2085,963853891463290969),(2087,133052987965608),(2088,1121502421430018193),(2089,869295894964707473),(2090,8634085111984552419361),(2091,9150666047630171045977),(2093,12886425664),(2095,7121285486748886106257),(2096,2398324453952576544793),(2097,8670866033785418596487),(2098,100613636153415),(2099,106113543676046),(2100,1085473625686122641),(2101,31133086873872682381991961),(2102,8966198612939584725146),(2104,106114483200145),(2105,1090003058870198353),(2106,1089950282312065105),(2107,16644522104),(2108,34155733468821026131673119),(2109,1523895),(2111,7158178974346951868550),(2112,1008911879848984609),(2113,14362239062),(2114,12618117929806504124441),(2115,1058470170803527819),(2117,8412728729037776109713),(2118,1085496168560328873),(2119,1085496168560468137),(2120,1080950778497736734),(2121,12483493912),(2122,869295894494912657),(2123,9150548933144977547322),(2124,8265105217604838694970),(2125,1504255606821888014),(2126,711654511353274393),(2127,8929093430319905046642),(2128,34155733468828174500757526),(2129,614090803336751236846250557584),(2130,9150454359204419666040),(2131,9150593984536695742522),(2132,869290946692645017),(2134,1013397337601589383),(2136,326709291443578763060133405436107263696928),(2137,8670987616130876784779),(2139,534854175943384603354314457224),(2140,8634085138376321482785),(2141,56825306493165181198278796),(2142,8670811988390866796691),(2143,864778000343957537),(2144,864776898683871263),(2145,8486367051903113371681),(2146,58034269170230913495998497),(2147,8634085138375918829601),(2149,3579082722150455705617),(2150,67705232969259177191153689),(2151,96768432914478),(2152,1013428676904624273),(2153,11437526317883373985814),(2155,869281048066981904),(2157,5387097863744825712655),(2158,1022423230030520473),(2159,16926990787607296603275286),(2160,886434587192676242981432901662),(2161,96723215973969593341706272),(2162,1121502421430042769),(2164,8486322008206566809616),(2166,601709588411321238805166506118),(2169,48060594291948071934803992),(2170,10551785333982039891993),(2171,7158178969948368552070),(2173,8486213898726973644817),(2174,16926990841658738536079385),(2175,8855473083357954695207),(2177,1013428676904345745),(2178,72542633375177580191539238),(2179,16926990828142991851642905),(2181,9150593953745940783137),(2182,8264961087019841667105),(2183,31131906138136776894832665),(2184,36572035396880715940618265),(2185,8929057396574412693618),(2186,31131869222130632009891854),(2188,1540287703248683030),(2189,8560262142083443318919),(2190,12359786960377333866543),(2192,31131869213123432084135958),(2193,1288047087694561297),(2194,72846082662024456953004192),(2196,124528288293019505432166432),(2197,1089957978893049871),(2199,14508844018487257410486289),(2202,8929093428119875035250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576202 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30641bd801b1ec1 0x49c1e28b3d029e 0x8c7cc448f80ae 0x15c74f8c190da2) (w 0x3f2c16488de8967 0x133680c80190126 0x1bfc38087df0925 0x21a40b785ad099a)) (q (w 0xefc4968a4b0816 0x172c2e784bf0966 0x123c42382d712e6 0x27ac5b280570726) (w 0x1c6c3b287a90fca 0x1e9453487750e5e 0xa4c28a8527004a 0xbac7ac8679134e))) (q (q (w 0x9ec2a6901907da 0x22fc4a783a9193e 0x967ac86af130e 0x3d5413986b71315) (w 0x3d6420582bb012e 0x49c13d901905d6 0x9436c83a9193e 0x3d645a781d48527)) (q (w 0x3d8439289ea85af 0xefc5d68b470ed6 0x1abc213899910c2 0xfb47ac867906ea) (w 0x103436c893f024e 0xbac04582d68727 0x9ec203840d024e 0x249480c83a9193e)))) (q (q (q (w 0x3d6216bc0250db2 0x14a434b448f8d6e 0x3f2c04f8eba8927 0xb247ac84930a4e) (w 0x3ee2259d0190816 0x5c44cc89eb077e 0x109c1c986af10c2 0x3f2c00c84b31cf2)) (q (w 0x123c3f184930a4e 0x3d6449282d71036 0xbb401286d905d6 0x9ec20582c9080e) (w 0x10c80c83a9193e 0x2bf465b42d78526 0x120c04587788727 0x123c1c9881a891f))) (q (q (w 0x124c28a85271f96 0xbac7ac87e31316 0x1b644bc8e7b0592 0x101c1768421004a) (w 0xea464f827b0816 0xb5c14980432032 0x3d642148f590d6e 0x1b445e40258752)) (q (w 0x64c2058f591b2a 0x1b680c80251cc2 0x24b41de8ac30875 0x363a13dc8470236) (w 0xb247e582938262 0x269a16bd0190326 0x9ee423827b0ade 0x46c21d89c31575))))) (q (q (q (q (w 0x1b6441f89251332 0x3f2a13dcb1f04f6 0x8945ad802f1686 0xe4e80c81931d7e) (w 0x3d6459187f50bd1 0x40640c989f71762 0x2b6403680251cc2 0xe4c16b827a8853)) (q (w 0x102c64f82eb117a 0x39845d8840d0326 0x1b400e9019004a 0x149c28a8ad90752) (w 0x78a1c9cf590852 0xb2403481c3043e 0x2ec417683a90726 0x9473081930816))) (q (q (w 0x1e8a0e1c06d2032 0x1c40f38393821a 0xbb417588bd183a 0x39840c9840b1762) (w 0x3cec2b49019004a 0xea4036801d15b2 0x3352038c1c31eee 0x9ec052842115fa)) (q (w 0x1c416482d71f96 0x2b6421485150a4e 0x1034176806d003a 0x39840c98bb10816) (w 0x3d6480c8c9f004a 0x1a8a012c2eb0752 0xe8c1bd853d01b6 0x46c1e28b27029a)))) (q (q (q (w 0x1e943b2871b0ade 0x2bb2036ca690fca 0x1b8447f407182fe 0x185c37b41c3927e) (w 0xb5e2b489e084f7 0x21c20cec56f0339 0xc6c12842eb9672 0x10ec51c8f6e86f7)) (q (w 0x4462214c87510fa 0x8c7b044b3824e 0x3a7c60c841500ae 0x1d9421d8b6513d6) (w 0xac2011c7750e5e 0x2a2a20accd30452 0x8c42ed44cd95c6 0x1466315867689db))) (q (q (w 0x14f60c982251449 0x221c4418d5f158d 0xf5a2cac87b1116 0x240c046848314ee) (w 0x208a1ebc80b1216 0x25c046888d0442 0x17a624188a48b37 0x18768198de71071)) (q (w 0xf52189ce5d0625 0x10945c2462b8452 0x1cc65388dfe8d47 0x29a39ac2c30941) (w 0x3d8239ec007001a 0x442c495474186ee 0x1f76175888a8eaf 0x267a220c44111c1)))))) (q (q (q (q (q (w 0x1f7e47a8927077e 0x34922a2c5450d59 0x952452c4dd1a7e 0x27fc3b986eb146e) (w 0x221a198c331087a 0x107448a4903812e 0x1f324c4cac110a2 0x3b8420547cd867a)) (q (w 0x169a4e1c19506d6 0x19224f6c5a51a32 0x2b1a178c64105e2 0x2272511c4df0f7e) (w 0xe9a512c191031a 0x1ea42e64a399ca6 0x23c4093888294ef 0x9fe13f8042950f))) (q (q (w 0x154c478811b1079 0x81440a4a8b8e7e 0x1ede3db885b123a 0x2aee4c386db120d) (w 0x405a560c4f1121d 0x2b0e133826104ca 0x3a7a53dc33d14f5 0x1b6c4344aed9d22)) (q (w 0x96c80b4b1f90a2 0x12ec22c87849673 0x96459c4b3d89b6 0x2d3e3578fde9673) (w 0x2a1a5a8cdc91319 0x2a1e2a985510906 0x2f3a55bcab71afd 0x13ac2d54b5d8426)))) (q (q (q (w 0x68a2d5c5cb0b9e 0x48458341a38922 0x323a583c3c30252 0x6246fc4b6381f2) (w 0x3c5c282881296d7 0x3c2c15185129027 0x6b25b8c8791102 0xa2418b41ad8546)) (q (w 0x144e2898f0a862f 0x376a5bbc2bb0c91 0x7b47a44b818c2e 0x120c09387c09707) (w 0x20246e488188f83 0x2341948dc89713 0x5a41c881629727 0xd2c02686129733))) (q (q (w 0x184e1ad8024809b 0x24625d0c4a302d5 0x42a42bc85703de 0x7e4404410b8ade) (w 0x19844a24ba391c6 0x134632584e309a2 0x221c4458d5f21c1 0x11b62368b788cc3)) (q (w 0x251623284610c91 0x2efe1958ba58596 0x101c20483650561 0xf761ee8b0a9787) (w 0x29a43ae8af90aa5 0x3d641b2802495f3 0x9540d080b09617 0x68627d8717146e))))) (q (q (q (q (w 0x209441c82091061 0x216e100885a8e2f 0x13cc04590370e55 0x21c6424bd9a246) (w 0x125624a853a97d3 0x324229dc5eb0c91 0x3b6475b8d530256 0x1b644964beb9536)) (q (w 0x304e357892a9803 0x30044924c2b9ede 0x246c62485569803 0x5fc2d38b690a2a) (w 0x1ea42e681e90f6e 0x137c3c68aab14c6 0x13cc2d480871ade 0x1c226fc91d101a))) (q (q (w 0x24b436d8a97005e 0x7a410687b71062 0x137c256806b189a 0x24742d48087101a) (w 0x28545da849289bf 0x30be15d8cee952f 0x30de2938a9720b5 0x27404c889d144a)) (q (w 0x138226fc91909be 0x248c6b68615223a 0x17542eb86b72236 0x29447181e10086) (w 0x23f454b86bb005e 0x137c5be892d0db6 0x246c04389191242 0x238a2eac599095a)))) (q (q (q (w 0x13d45c98c438d76 0xe92623c80d124e 0x87c5238e2d034a 0x9cc18484df0e9a) (w 0xaec35781e111c6 0x1adc49186490d76 0x359444e8043005e 0x21c2ea85a70a4e)) (q (w 0x15a460945d59236 0x1cfc2af8dc3123a 0x311c270878d14c6 0x27435b89231ada) (w 0x147c6b2889d0086 0x168c25685150a4e 0x246449085d50b4a 0x33ca2eac91b010e))) (q (q (w 0x2abc2dc86af1afa 0x12b448e89af0816 0x13846ec82bb0632 0x1c2c3c88309060e) (w 0x9cc7b487c50f86 0x311c40686bb11c6 0x294021809d1246 0x179c6b6905b010e)) (q (w 0x246c00285d50bc6 0x33cc17d86468bab 0x23f42cb873b0d2a 0x137c2dc892d0db6) (w 0x1a403585a70b4a 0x137c61b889c89bf 0x137e35c89190baa 0x137e26f819320b5))))))) (q (q (q (q (q (q (w 0x1bf43a18001057d 0xc6469d45d58df6 0x191e35c891a8bcf 0x74c3958a3d1a42) (w 0x16842d48c2a8e77 0x30ae3bc8c429827 0x3a742568c130a2a 0x13cc406809f0086)) (q (w 0x1c9451e87a90e76 0x21d404381d30e56 0x35b4491891b09be 0x172a39dc6b70d72) (w 0x1cbc3d481d50a9e 0x16a427087931556 0x14542d385a3095a 0x1cec0b68c2b1827))) (q (q (w 0x246c26f8875010e 0x1cee35b86b91ada 0x1e4c39786bb1e81 0x21c2d384ad09c2) (w 0x310a61bc6b91236 0x145461b816d17c6 0x246c43a80871856 0x1ddc6444c478d72)) (q (w 0x2df42558a8f0c2a 0x168427184b90922 0x2db451e84ad1a42 0x5b4394872b1652) (w 0x153c2968c3703aa 0x18c433c80870a2a 0x245c48f89191242 0x248c48d88750052)))) (q (q (q (w 0x1cec623855f123a 0x1adc26f86b91ada 0x21c6b68c2b0066 0x1ae448d84df10ea) (w 0x163c85b44918d6e 0x16d42dc8b7d217e 0x14b60f489191242 0x1cbc51e8acb03ad)) (q (w 0x153e2aa87a50f42 0x157c2a781271885 0x21d46b6852d0bb6 0x153e0f486b71236) (w 0x3a7c51c805f0e81 0x49c139851503ae 0x1aec0c488e30b4e 0x138436d84ad11fa))) (q (q (w 0x1e843978765147a 0x245c33c80870f4a 0x163e35c891b0032 0x5a469083b315d9) (w 0x9cc2aa855f0b8e 0x163c35d88e3024e 0x27c6b68043125a 0x24743bd900709ee)) (q (w 0x246c24881e90a9e 0x248c26f88750d72 0x1c01780290d6e 0x60c44e4491810e) (w 0x2854647418380ce 0x246405590090a9f 0x1ac2c7c92d0922 0x12440c184df0b4e))))) (q (q (q (q (w 0x138c2f383068e77 0x28f40218d2104e6 0x1e8404d804b0e16 0x155c3bd84f70f4a) (w 0x18c04381270ef2 0x2f545f28b4e8137 0x12446b6809b11c6 0x2474300854d10ea)) (q (w 0x1ac6de8ab30b72 0x1cec28a8527113a 0x137c24889210306 0x28f425c8d208137) (w 0x403c594872b095e 0x12c5be418382e6 0x60c57390070a5a 0x49441887010f12))) (q (q (w 0x32640868117023e 0x245c48c892102e6 0x60e42988751136 0x42fc296c2a316f9) (w 0x238c3bc8ae7200e 0x35b40c188fd1722 0x1ac2d385a50a2a 0x21c006805300d2)) (q (w 0x21d448c89210c62 0x26c300854d09be 0x416a029c4df0b1e 0x14c033889d032a) (w 0x14e3238c6b0922 0x137204dc6b91e8d 0x10847f741839196 0x163e2108cc689bf)))) (q (q (q (w 0x28522f3cba310e1 0x3d645858e41196e 0x2cec7c28315004a 0x3a9c5e74647959a) (w 0x22414a473b82fe 0x251c444881f052b 0xa5619282949197 0x2ace4c9841d10bd)) (q (w 0x2b2e42281f51115 0xcc21e9c3d30761 0xbe4218433189f6 0x23e047829a85f3) (w 0x20417f84d50389 0x15bc4e98a0a8537 0x18443c542ff879a 0xb0419b831089ab))) (q (q (w 0x7bc42e4611850a 0x1520f7c9211102 0x97c5ba40558546 0xaa407d828c8f17) (w 0x1ba421d4921805a 0x190a4e9c7b30eea 0x2640ef4acd96be 0xb246554aed82f6)) (q (w 0x1d6a5afcdf3166e 0x8545764b75826a 0x10ac216801295db 0x30ae10f8e249747) (w 0x88418a8fd70519 0x1c0a1833f0142 0xc4c2c787e8851b 0xb2c59d83411c5e)))))) (q (q (q (q (q (w 0x28065008d228627 0xd0448786170cc5 0xad46ab46638632 0x38442298ae11896) (w 0x20e437b8970986f 0x1dfc28d4c4391d6 0x31260738c4799ce 0x1d9408d8a2b0746)) (q (w 0x313e3d48a690f66 0x44d41ed84231f8d 0x40041844c518286 0xaec088811919ce) (w 0x9cc29d83a50742 0x251c45b8dad11b6 0x4463b2870b1eb2 0x236c04b8b011111))) (q (q (w 0x21c4a489811b5e 0x19bc31e8de88233 0x137408c8449088a 0x38ac7e78111095a) (w 0x38cc35e898f0fd2 0x23dc6288f95189e 0x10ec30a89290286 0x3f7c7ac83b30da6)) (q (w 0x1dd434f86c50dd2 0x27443d48aab0f66 0x269437385cb0f5a 0x88444441118056) (w 0xc4c46d8f9b012e 0x1af44c080870232 0x1eaa08ccfdf1eb2 0x432c59584ad02da)))) (q (q (q (w 0x31dc11b881f12de 0x4444421913517e6 0xac0a188f71fbe 0x1eac346896e888b) (w 0x8840c98225103e 0x9cc22288891dbe 0x50c47b8fdf1292 0x126c74044458056)) (q (w 0x19d42eb87cb0aba 0x3c142928c6301e2 0xd04735879f0816 0x111402182cb0626) (w 0x2bec0a189491302 0x21b47c686bd0a9a 0x11167ac8fdf0bd6 0x12b43d98c2f0a75))) (q (q (w 0x3d6483a8c4d0b9a 0xe0c6fd4449903e 0x6240e2436986d2 0x31fc4328083084a) (w 0x3d6422485a90b66 0x15e408840838056 0x16cc2718f950ba2 0x114c4328bf107c2)) (q (w 0x317c1a88425213e 0x26041b4896f0106 0x50c47b89a51292 0x20e08c8fdf0056) (w 0x4461e2835b1909 0x3b7c7ca84071112 0x219411484250312 0x252408c84450b66))))) (q (q (q (q (w 0x2c4c015814311ee 0x25bc7ef89a50a9a 0x236c13980828893 0x26047ef8f8d1b5e) (w 0x2bec0a188f71292 0x17ac436854d1626 0x2247aa40839eb2 0x36b415d88db04e6)) (q (w 0x2bec0158f590a76 0x448a2e8c5eb0a9a 0x12b408c84451fc6 0x2c4c0158fdf0ba2) (w 0x25247ac85590a9a 0x45411c881f1302 0x50c47b82371086 0x20c22482251112))) (q (q (w 0x236c5c9881e8107 0x2dec4c788d521a2 0x3d643588b110fe2 0x2df42db814311ee) (w 0x1ec208cc9811292 0x7940f18141031e 0x1ec41b68f58888b 0x111470481db005e)) (q (w 0x76e0a182251a06 0x3db46478e031f19 0x3f7c1658e6b153e 0x2b3472e8e48888b) (w 0x12b467544498596 0x390c3c7806f0e56 0x624444886503da 0xb2c204816d135e)))) (q (q (q (w 0x392418c833f1a8a 0x267421b8e6f213e 0x1ec22acc4490fd2 0x28c3d845d18316) (w 0x88405445d7814a 0x62c006800703c2 0xdbc0c580f103ce 0x10844d7468d8286)) (q (w 0x894676468d8d1a 0x340788d788dcf 0x10040a18d9d000e 0x1a341fd870f0442) (w 0x16cc865478f9302 0x20c4f689a5095a 0x1e3c226862106c6 0x85c1108865103e))) (q (q (w 0x1b9c4b7870f03d2 0x2604346840107f6 0x25ba346c8db1292 0x169437385a904aa) (w 0x1d442568279146e 0xca41828a43000e 0x207c7218f9b1b36 0x236c346899d1292)) (q (w 0x50c7ac819306da 0x38540f0468d8056 0x1b9e0c9814319da 0x1a3400382bb19fd) (w 0x3d640c9836d1b36 0x252437382210286 0x1d438a80b08d1b 0xf041db872b04e2)))))))) (q (q (q (q (q (q (q (w 0x4546428dff159e 0x8c411b88651086 0x23dc4bf8947116e 0x1d60f480890286) (w 0x168c2d385a91819 0xca4721807512de 0x35c444835b11b6 0x1a3440f80f901ea)) (q (w 0x1ea46fa85cc80eb 0x35e83a8dff0e4a 0x49c138c08312bd 0x50c47b80d70dcf) (w 0x168a06bc1e91112 0x11346a386290d56 0xf141d989a31a16 0x25bc11b8843190a))) (q (q (w 0xd6c0a188f701ae 0x207c04480f901ea 0xd8c31081e91112 0x236c3468075133a) (w 0x109420a8d1280eb 0x7b40f988651086 0x9cc58240d79302 0x1ca452383a70d57)) (q (w 0xf146ff89a30f1f 0x50c47b8115190a 0x13c15784528f5b 0xabe0b08165094e) (w 0xabc89a88d31eb1 0x1d406b87ad1086 0xd6c46d881f0112 0x3d4003868d1112)))) (q (q (q (w 0x44d203ac0ed01e2 0x2ee207ac2331d72 0x3d611980f520be 0x37fa157d05f06e5) (w 0x369a1b9c1150056 0x1a8c421902917d2 0x351c1a583e30566 0x3ae40a188f70766)) (q (w 0x1e3c1b942af855e 0x7a487e83c51346 0x3d44218115055e 0x3c41b180ed00ea) (w 0x50c47b88db001a 0x1d6346888906b6 0x3b60a1810f0f3d 0x113c0f4844d0632))) (q (q (w 0x222447b88db022a 0xdbc1c382790d1a 0x34da07ac14300ea 0x6843a8410f8ad2) (w 0x2241948997143e 0xc6409380ec8343 0x2674041844d12be 0x21943cf82bb0342)) (q (w 0x23dc1198229103e 0x113c01588890286 0x3d44218bfd12de 0xe1c13c868d11b6) (w 0x3b60a1807506de 0xf141398b051345 0x1ca452383a3074e 0x50c47b811511ae))))) (q (q (q (q (w 0x1c942d9912881eb 0x25bc40f8ebd134a 0x3d44218bfd0466 0x22241ad88db089e) (w 0xdbc1c382790d1a 0x21940b6814300ea 0x1d601580ed0312 0x45446b83c517b5)) (q (w 0x16040d88bc081db 0x113c84f8e6d01eb 0xac813896f046e 0x3d6462889491302) (w 0xabe39287a9134a 0x1d44c084150809 0x43c4b74363884a 0x267431082711ce2))) (q (q (w 0x25bc087827086e7 0x7b415783728b03 0x269489a9095103e 0x268c211909f0842) (w 0xd8c43287250f52 0x7a411b858086e7 0x160466882b08b03 0x1014157899d134a)) (q (w 0x268c03a898106e6 0xd8c43287250f52 0x113c84a909e855f 0xd8e1198eb9226a) (w 0x207a1b9c1ed1d79 0xabc46d837306c6 0x334c20a88ae8b03 0x26042c08865084a)))) (q (q (q (w 0x105420145818286 0x2db47324403884a 0x1b643a6899d0bca 0x2bec13983090106) (w 0x50c47b846712be 0x207c04489a30392 0x102c32782bb0f76 0x35c2018865055e)) (q (w 0x22dc1b1881f0112 0x23dc46d8981128e 0x16040b689a50286 0x3f143ad40d780ea) (w 0xabe7ac85970326 0x78c7e2813509f1 0x2c32201c21d0eb6 0x794014817d18a2))) (q (q (w 0x100c0c787b11f8a 0x35c444821d152a 0x101432c8450882b 0x44d4022458180ea) (w 0x160410e8423213e 0x5f40c787b1082a 0x222410e8a950806 0x1d415740d781ae)) (q (w 0x9cc694895e855f 0xc64358898f0d66 0x7b40a188f70b26 0x2224044864d10ca) (w 0x35c1b1881f055e 0x2a6412a440391b6 0x138c52442558652 0x18a4588867508ce)))))) (q (q (q (q (q (w 0x263c1398255133a 0x111c4d286b10b66 0x7b40a188f7213e 0x2b3a20ac8890112) (w 0x50c47b82730dce 0x222404481ed160a 0x25bc20a844d0632 0x207c1578403046e)) (q (w 0x236c326886506c6 0x6822c0c0d707ca 0x10542c0899d1c7a 0x7b4201823712de) (w 0x219440f82af1112 0x236c06b864d06c6 0xddc2ea40d780ea 0xe9c1d2831f0646))) (q (q (w 0x25fc45b8acf1eaa 0x6860ea8729148e 0x2dfc0738531188d 0x321435e895f210a) (w 0x263c35889a3078a 0x274453181a104e6 0x7547ac87290c62 0xfb40a188f7022a)) (q (w 0x36dc02641a19086 0x427c2da802f0152 0x2ec429e81e103c6 0x2fbc26685970326) (w 0x50c4a489811eb2 0x76c1128b8f00ea 0x236c0d0888901ae 0x36c2fb42af81ae)))) (q (q (q (w 0xc140a683a3063e 0x2784385871b0eca 0xa4469b85b30f66 0x102c84f89a50576) (w 0x2fbc0c98bb110ca 0xf14157896f0af2 0xfb40a188f71346 0x684444884300ea)) (q (w 0x207a06dc8db01ae 0x16cc13982552072 0x427c4d2898f07c6 0x2fbc5d888650d62) (w 0x684444814311ee 0x176c5d48b7a84ab 0x234c32d81188523 0x29fc4ce8f590326))) (q (q (w 0x8942ef84e30bb6 0x4640d88b7a8233 0x36c12a896f03b6 0x222403a89491302) (w 0x236c06b899d0342 0x279437289a481b7 0x207c19484fb14aa 0xf142bc8c7d0442)) (q (w 0x76c4b782551346 0x36c086811b12be 0x50c47b81a11112 0x267406b884300ea) (w 0x3e6a06dc02b11b6 0x21c0c981e30442 0x36c89580db11b6 0x109483440db91b6))))) (q (q (q (q (w 0x6866f082708233 0x427c0d8c63d1841 0x2ec44c78ca90816 0x222424185150326) (w 0x29a47c989611456 0x1ecc3d4895f0e5e 0x23dc2e58f590106 0x16cc4d240838286)) (q (w 0x210c4b781a10106 0x1d406b802b01b6 0x16dc026408391b6 0x317c2ee8a03213e) (w 0x20c28482391896 0x36c4a4811910ca 0x76e1a689d48343 0x19cc33a8dcd131d))) (q (q (w 0x44bc7aa831904e6 0x22d444482bb022a 0x76c84f8bb1080a 0x1d40a188f711b6) (w 0x36c1c180d71086 0x16d44c089490b6e 0xd1c32b84cc84ab 0x26041c185b504aa)) (q (w 0x35c03a81431292 0x1a7c624425581b6 0x2dfc8428c19055f 0x263c35889a3078a) (w 0x298c1388a33134a 0x448c39489d1148e 0x95429e8889022a 0x50c47b89491302)))) (q (q (q (w 0x35c01580db1086 0x236c0d08f9b103e 0x3c4c041886481af 0x39b203ac0d700ea) (w 0xdd46a340838b22 0x1d603a8fde81af 0x36e4378b7d1e11 0x26920d0cf3f1349)) (q (w 0x278464e82558dd2 0x83c1e685790342 0x68603a89291086 0x9c60c4821519d9) (w 0x222408a808f0e95 0x219435a88f704e2 0x251c45b89a50982 0x83c46d894912fe))) (q (q (w 0x24a462d840d169e 0x1ad447b408f80ea 0x24a404783bd04e3 0x1dd4397871b00ea) (w 0x24a410785cb0f66 0x3784588408f80ea 0x268c42185c5011e 0x46c643408f8342)) (q (w 0x2c8c28a8b131456 0x236c35591071112 0x24a41de85a9041e 0x2d3c191c9a300ea) (w 0x268c04786b511ee 0xb6a047c8430342 0x68610783cd0af2 0x1dcc51b83230b99))))))) (q (q (q (q (q (q (w 0x2d3c10783bd15ca 0x24a427981a11346 0x268c13888db00ea 0x24a440f84f30342) (w 0x210c04788db00ea 0x1d2481282be811f 0x12f416e84af0f12 0xc1426e80b100c2)) (q (w 0x1dc44ed8aab0e2a 0xc943188ae50ed6 0x2c646d80751252 0xf3447b86b51345) (w 0x3e6c05881a1877a 0x210c40f820b11b6 0x210a058c0751252 0x9c603a89290342))) (q (q (w 0x154c36985310e6d 0x257c2b78b270236 0x263c35886bd1346 0x25fc4a3826d04e6) (w 0x1dbc4e8876b14d2 0x1d4494820b15ca 0x192216dc81f11b6 0x1fcc4c784831f92)) (q (w 0xb6c47b86bf162a 0x13bc18283070576 0x2aac7218f9b09d2 0x9c4572876b13b6) (w 0x207c192820b0162 0x210c03a892911b6 0x3e447318f728163 0x3bd44448223134a)))) (q (q (q (w 0x236c1cd86c1162a 0x2c442180751252 0x127a138c08f12de 0x22241118fdf0326) (w 0x1c9413888f721ea 0x24a44a4843f0ed6 0x23c4b7884300ea 0xb6e01588db0162)) (q (w 0x2524191d1250bb9 0x23da1a3c08f12de 0x1dac392827121ea 0x8bc4448865175a) (w 0xc644d283470446 0xac46d850905b6 0x24a4421808f12de 0x257a138c0b100ea))) (q (q (w 0x1c9477a8dff0212 0x9c44ce8a0b0ed6 0x24a4421802b11b6 0x127c7ef410980ea) (w 0x25240c68f9111ee 0x24a401588db064e 0x64c7ef42db80ea 0xb6c37881e3068f)) (q (w 0x2c408488890446 0x23c4b78271133a 0x1d449488430342 0x10744d2408f9eb2) (w 0x12b446c816d0832 0x1764271850309ba 0x224262886501ea 0x87c44482950f26))))) (q (q (q (q (w 0x24a445b894712fe 0x36c11a881f00ea 0xac04789811292 0xf405740b191b6) (w 0x1c4415f824f05ba 0xf600186f90e8a 0x9c06e81710e2a 0x2c5c20c8aa70ee2)) (q (w 0x269420e843d144e 0x103c0588b7d0916 0x222440f8089064a 0x131410f823510ca) (w 0x26044a388b701b6 0x1d449488db1292 0x3d64318808f0292 0x5c401e40af8056))) (q (q (w 0x10644ec802701ba 0xc9c0448997144e 0x30ac13c8edc807b 0x2e740c98dc11f36) (w 0x1c5401e8889043e 0x10743b5877113b6 0xa8c432881f0e72 0x22dc5be85b90916)) (q (w 0x5244a48981128e 0xac7ac8631011e 0x24a4057899d064e 0x3f7c4d288db00ea) (w 0x126405940b1a04a 0x1dc44ed8715007a 0x1ce420e86670ed6 0x232c43280890fb6)))) (q (q (q (w 0x87c11584e31112 0x3c2c2ed85d9103e 0x22dc4d290250162 0x18c40a4897f128e) (w 0x23c07a802b1eb2 0x267419389811292 0x236c03a8929015e 0x16a42d98634807b)) (q (w 0x251c45b84f10c72 0xc9c01e896f12fe 0x2be46d80751252 0x1e4c2d484e71a7d) (w 0x62404b815b0c72 0x22dc05788651fbe 0xac4b7897f128e 0x1d44948327007a))) (q (q (w 0x6e40b540af91b6 0x1f40968d468163 0x34c06a847d0066 0x25244c0803f0a02) (w 0x49c7aa4033844e 0x23dc292827312be 0x1c0ca80fb0b4e 0xf4015896f11b6)) (q (w 0x1fa432482bb131e 0x444c01940b39eb2 0x89c2be81691732 0x1eac2d289ed0a82) (w 0xf44a489810b4e 0x172a019c08f007e 0x1ea4379843b0d92 0x16cc20e87f90ed6)))))) (q (q (q (q (q (w 0x74c43287270e4a 0x1ec4019816d0312 0x1924320864b0166 0xf4015896f210e) (w 0x236c04b80751252 0x26747ac87e910da 0xce7ef89a5015e 0x11fc2418af312bd)) (q (w 0x26040b6859f1652 0x25c047802b1292 0x1fa4436898f11b6 0x12b4057899d1eb2) (w 0xc243be874c8167 0x1e7c25582bb0c2a 0x1b0457a83bf04e6 0x24a446d855d162a))) (q (q (w 0x26042be854d00ea 0x1e7a084c949011e 0x12143608c5d18e6 0x1ec44c789810212) (w 0x3a7453a873e8213 0x25c24185691826 0x139430c8604825b 0x16ac2e685e50ae2)) (q (w 0x15d43818be70eee 0xc6c1908ca71946 0x1dd40ad87a91942 0x22dc27087931556) (w 0xac4b7897f128e 0x18c403a8929007a 0x68646d80971eb2 0x2bd4292804b0211)))) (q (q (q (w 0x682084c08f1302 0x157423f84e10f7e 0x4b44af857d0212 0xcc25684b50166) (w 0x26044d28fdf204a 0xf4015896f1292 0x236c04b8631011e 0x3d643f4886d131e)) (q (w 0x1552019c0af133a 0x1ec2059c4830ad2 0x257c09c812f200a 0x1ca45318fdf0166) (w 0x1fa4019810d1bfe 0xac4b7808f131e 0xce46d8f59007a 0xde418d82510d9d))) (q (q (w 0x2eac21d843f04aa 0x25c05788b7077e 0x1ca44e880330c02 0x1c943d485750ed6) (w 0xac4b788db1bfe 0x2afc03a8929007a 0x49c57d41098066 0x180408486bf11ee)) (q (w 0x32044f640338066 0x2f1c3d4816d1556 0x14844af85690b9e 0xf4015896f0a3a) (w 0x25244c0880509c6 0x2bc4ce8033012e 0x16a4605410991b6 0x4b62d385a3095a))))) (q (q (q (q (w 0x219439285b314ed 0x4b40b6818903a6 0x25c4d28fdf0212 0x25bc46d803309c6) (w 0x1682019c03d0056 0x1c9425687a91f5e 0x4b40b681d3181e 0x16cc2d686e28213)) (q (w 0x3d64318897f128e 0x2eb40d1843c8343 0x1ea40d085cb083a 0x1c9c39287230ed6) (w 0x5b40c481d310ca 0x25bc4bf8947116e 0x1d4494803d0056 0x268c5a789a507da))) (q (q (w 0x35c65341a38066 0x152455387811e0e 0x21942e1841d0a56 0x236c4bf8947116e) (w 0x1d4494803d0056 0x2604047858b134a 0x12c1ef40d79292 0x35c11387c7165e)) (q (w 0x263c3f482731f1a 0x168c264858b0d62 0x42427284eb0346 0x236c4a48981012e) (w 0x23dc0e4802b12de 0xf47ac8b4f0d6a 0x267401989a3011e 0x120c58240af815e)))) (q (q (q (w 0x23dc0158b130ef2 0x145401989a30d6a 0xce46d8097015e 0x106458b802718a9) (w 0x16cc3768aa7144e 0xc9414a87b30b9a 0x22dc4d290250112 0x25bc0158033103e)) (q (w 0x236c03a8929007a 0x25bc83a894712fe 0xb42013c033007a 0x23c10d8d751862) (w 0x3b1a019c0271112 0x107448888650426 0x24a44a4840d0822 0x9c444808f00ea))) (q (q (w 0x2a5439d8f728113 0x84c36d891115de 0x9e0138889011e 0x207c19289c70879) (w 0x24a401588db0066 0x21942d9808900ea 0x269401e896f004e 0x125c3658c34804f)) (q (w 0xdf433240338542 0x183c3f4403d8fa2 0x22635e895e80eb 0x50c0af89b31bc5) (w 0x323c3cf840d075a 0x3408689811976 0x24a2047c0270592 0xbc50240af887a))))))))) (q (q (q (q (q (q (q (q (w 0x3bc64740d7806a 0x35c4a487b119ee 0x23c44441a3804e 0x35c4a4898116be) (w 0x2812047c1a3004e 0x23c0338b2d00ea 0x3d6401580270346 0x23e1e283a480eb)) (q (w 0x2ba0d1c60f1b75 0x2562057c3190682 0xc6473541b98ade 0x74c392876b087a) (w 0x57c04381d91112 0x97c12e842f0596 0x5b40f480271292 0x89e49481a7081a))) (q (q (w 0x19ac11e8f2f0475 0x132c735859d0686 0x1fa422488d51b5a 0xb2c0d389491302) (w 0x3d40b3424f804e 0x8f411d838f072a 0x281472c8d470052 0x39ac06b828905e6)) (q (w 0x69c4a4898113ae 0x93c01382cb044e 0x2bc01340f58326 0xd6c77781d4815f) (w 0xb2c64780870622 0x69e0938f590c8e 0x1ea421e803d0b99 0xd0c839403d8ed6)))) (q (q (q (w 0x3d6465d8fde844f 0xcd419d8d46847b 0x227c488424f804e 0xac01389490656) (w 0x8a48544255877e 0xa1414380fa84e3 0x3f7c2ac802684f3 0x138c09642879eb2)) (q (w 0x102c155814b0cea 0x2a7c7358421010e 0x391c59d82cb1c72 0xac4a489811fbe) (w 0xa1c0a180271eb2 0x286c1df875e850f 0x9ac13c835b11ee 0x39ac2068311191e))) (q (q (w 0xac4a48e470596 0x268c7ef80271eb2 0xa1c494854d1622 0x2840d3888884f3) (w 0x3e409688f720ea 0x102c01887b1217a 0x13e473580870622 0x257c7ef8b3b0596)) (q (w 0xac4a4898104f2 0x41d2096c0271eb2 0x1c220d3c027044e 0x27fc4d287730dd6) (w 0xd0c6a2899d087a 0xc640158027015a 0xd62113c40d025a 0x9e6179825f0842))))) (q (q (q (q (w 0x192c5558e1d1545 0x24a404389ff007a 0x9e46a3833902be 0x3d6401580270cba) (w 0x89c179840d0632 0x1732113c12d034e 0x28dc21389a51fa2 0x2bc19e87731a8e)) (q (w 0x9c0d38227133a 0x4b4179840d0056 0x13cc781803c815f 0x352c40f899d1252) (w 0xac4c0824f0f9a 0x1014670812d0632 0x26bc4448cbb02da 0x9c7ac82cb015e))) (q (q (w 0x120425d81a0807b 0x207c83a84dd1656 0x9ac5028e59010e 0x1cac5238a3d074e) (w 0x23dc09389eb0e52 0xfb4015803d06c2 0x10141ad89d702da 0x219416589af1112)) (q (w 0x3d640578cbb0312 0x12340d0403d804e 0x2cac60887f70b62 0x22240b683ed0056) (w 0x62443282cb135e 0x9c7ac80af1976 0x59a0d0c12d034e 0x1a2c42189a30b0a)))) (q (q (q (w 0x3964135802d20c2 0xac013881f1a8a 0x23dc03a83191eb2 0x93c1b08d710716) (w 0xf44af81a1103e 0x26bc4eb835b1112 0xb2c0578cbb080a 0x3f7c0968f59004e)) (q (w 0x2be8118910807b 0x3962096c1a30621 0x1b945bf41a18512 0x2e7440f88431846) (w 0x2b6c23385d7142e 0x1dc4043872513a2 0xefc502876b0ede 0x1ac44d1860f04aa))) (q (q (w 0x2674044803d12de 0x24a422489a500ea 0x23dc7ef80270ab2 0x46c42141a38d7e) (w 0x1d742eb8d7b0746 0x10fc7b2876b1112 0x5b41ad8929077e 0x101467083190682)) (q (w 0xac4a48e471976 0xb2c03a803d12de 0x2942e841a7804e 0x27ac4448aa103ca) (w 0xac013816d01ea 0x1f34096407580ea 0x1d46478cad1a8e 0x24a412a876b0e4a)))))) (q (q (q (q (q (w 0x23dc0d3909f134a 0x1ac435f854b1346 0x22401389810596 0xcdc09640758346) (w 0x1d603a80ae8113 0x190a044c2c30111 0x3d62057c66f0c1a 0x8dc1e7407580ea)) (q (w 0x68e2248fde825b 0x69e01380750fd2 0x3d6401e896f0a06 0x93e0d38f58844f) (w 0x11c41a081db0941 0x16747b641db88e6 0x6d40d48cba84ab 0x163436141a984aa))) (q (q (w 0x6a42ec857f04ab 0xb2c6d68f8d03b6 0x25244c0824f1fbe 0x1d43f4803d12de) (w 0x89c0138f590736 0x29046fd82548353 0xf44b789491302 0x89c238839b00ea)) (q (w 0x1fa401381a30352 0x22220d1cf5900ea 0x12b440f806f068e 0x1684271850902da) (w 0x15ec28e85d90b46 0x69c436847d0d86 0x25244c086c516fa 0x1fa401e896f0056)))) (q (q (q (w 0x68c7ac839b00ea 0x207c4dc888880df 0xef44218235043e 0x1e4c3ba872f0656) (w 0x176c24184e309b6 0x132c2568b7b0bb2 0x2df41658dad1626 0xac4a48981169e)) (q (w 0xe6c03a87e9131e 0x268c0d180271eb2 0x24a401e896f00de 0x28cc0438312834f) (w 0x2df429e8b131112 0xac4a48981169e 0x9c7ac8075131e 0x25bc03789a30346))) (q (q (w 0x3c12015c1a7007a 0x19ac2ee406f8cd2 0x323c222859d01ea 0x9f471f8e57080a) (w 0x36b416584490caa 0x26047ac8fdf11aa 0xf44b780271292 0x23dc0a180750fd2)) (q (w 0x280449840278056 0xf635c8f948057 0x9a03ac6b91eb1 0x5e412440f58d6e) (w 0x362441441a382f6 0x2bb20d3cd051876 0x385c87941a99a2e 0x1abc01341db9cc6))))) (q (q (q (q (w 0x93e2e38554844f 0x424a12acb6f1051 0x1b5c12a8027152e 0x20a40798847106a) (w 0x277c0ed81a90e76 0x40c40bf81e903c2 0x69c21b87171072 0x10dc4ef90310e2e)) (q (w 0x9a0d3c83903d2 0x27f460c41a98d72 0x25a44568b9283b7 0x956475881512da) (w 0x25a44b686171885 0x23d213cc9711a36 0x2ef2143c8410236 0x1ea2144c48309e6))) (q (q (w 0xa864f285cf15f2 0x9b474f8299060d 0x1cac2c18729148e 0x345c01780a884db) (w 0x2a60a18b5b1d7e 0x23d440e808d16a1 0xaae08a803c8533 0x1a1c11342c396ce)) (q (w 0xd44284832285a3 0x190c256863285b7 0x25c80142dd8c82 0xd4466e431389c6) (w 0xd1e22f855c8657 0x3ffa155c2ab1d0d 0x2a421acc451186e 0x112457e43618322)))) (q (q (q (w 0xccc19c8421188a 0x3114224901c86c7 0x2ec21bcc8c106eb 0x113c1bc837d870e) (w 0xd8e19c833306c6 0xde6210837d089d 0x37041bec19313ed 0x124c82743838886)) (q (w 0x31140a28cf701e6 0x78c5cb834b013a 0x64c05489f703c2 0x13d45c943878286) (w 0x113c2118386875b 0xde40a483630706 0xde6538912286c7 0xe0e25b80f91aa1))) (q (q (w 0x1c0128a151eb1 0x8c45b54387801a 0xf7e6138026879f 0x2b9c0f781e91965) (w 0x215c02a4403a17e 0x7bc57390bf200e 0x21e402a440f83d2 0x2b9c0f781e9081e)) (q (w 0x6b2207d007217e 0x7a443c84119b6e 0x103c2c48ae703de 0x104220ad0bf200e) (w 0x103c2c4841510ae 0x42fc57381ef03d2 0x21bc28941efa00e 0x1b644c5440f90f2))))))) (q (q (q (q (q (q (w 0x10562418e130823 0x20c2217ca7b0085 0x7e44914443834e 0x7d43ff44459032) (w 0x7e4413445f9006 0x2c0a22fc45f0416 0x90e1208243047e 0x405a233c3371c6d)) (q (w 0x88404381e30326 0x40f46b0834b068a 0x21e21a2c08d012e 0xf745a74471812e) (w 0x127e3b2876c891b 0x9a255c523004d 0xd9401344bb8d76 0x12f634b802686cb))) (q (q (w 0x17b2260ca15004d 0x1a5401344cd8cf2 0x13be347802689cf 0xdba280c691004d) (w 0x147c013436f8cf2 0x147e29380268a27 0x1b0a291c693004d 0xdac01345278cf2)) (q (w 0x15065b4802686d7 0x9a2acc6790fd1 0x31a4013458197ca 0x3de33c80f68b0b) (w 0x33fa2d6c679167d 0x19e467d45b18cf2 0x17466da80268b8f 0x1a6a2eac6791b39)))) (q (q (q (w 0x3a5c01345d78cf2 0x17de64980268bdb 0x22ba306ced7004d 0x19e47ef46218cf2) (w 0x18d683680268c67 0x13e231cc6791c9d 0x19e47b944f98cf2 0x195e33c86ee8c9b)) (q (w 0x2d5232cd0ed004d 0x2e4401346698cf2 0x1a1e33c8de88cdf 0x9a197c32f004d) (w 0x19e41b645298a52 0x1a3633c879e86db 0x9a347c6791eb1 0x19e44f644938926))) (q (q (w 0x1a4e5e180268d23 0x9a34ac9c3004d 0x163c01344df89be 0x14e02980268b1f) (w 0x52a2a7c54f004d 0x1244013414b8cf2 0x8f633c823c804f 0x3c2a248cf9f1019)) (q (w 0xb7c503452d8a5a 0x19e60c98d9085bf 0x30cc12683410891 0x2e94165818b031e) (w 0x39bc2ac854e8d2f 0xb142fc8c45166e 0xb2c34b8cad174a 0x318c6c085c28d37))))) (q (q (q (q (w 0x89412384a90cea 0x3adc65a8b370d7a 0x11242fe83411b5e 0x32b434d88d50996) (w 0xb2c5d28edf0d2e 0xd62254c1430cf2 0x97457543598682 0x1a8e82189728d2f)) (q (w 0x12da254c4a900e9 0x1a342a744ab8956 0x3be2355c2cb174a 0x1abe2ae8489093a) (w 0x1da35bc6c114e5 0x1adc00a8387217a 0x3db203bc1930cf2 0x6d42ac88d505f6))) (q (q (w 0x153c65d8c630d7a 0x19e400a8d03070e 0x12aa17dc1930952 0xe6c17d86ab0d1e) (w 0x1de0c9867900ee 0x286455080a30605 0x105a03bc19300ee 0xb3600280a3059a)) (q (w 0xaaa17dca7103ad 0x13c45eb4303846e 0x21840f88884882f 0x11dc25880f68953) (w 0x35546188a728957 0x20b440486799aea 0x7c4101820710e2 0x168429f80f68d57)))) (q (q (q (w 0x11f42698bc881ef 0x345c05c8ce28b43 0x168423b857b0a8e 0x18bc2ee8cc103c2) (w 0x168610c817f0b72 0x238c8288cd71d41 0x18be0fb820f10e2 0x339235bc1e90b25)) (q (w 0x341469846b9a0e2 0x33403d8d308d77 0x35d417146c383be 0x1b262f184bc8d8b) (w 0x131c371caaf039d 0x6b2373c1e90bba 0x7b4416880909fe 0x23bc373887103d6))) (q (q (w 0x13fe42781e911ce 0x13fc355c6ab11d5 0x19e227fc84f03d2 0x2c8c822467983d2) (w 0xa442ed8e7d0a7e 0x23ac47381e911de 0x213c33c882d0406 0xd8e1b181ce8dcf)) (q (w 0x3c7c2ed857b0dce 0x20b410188eb1cfa 0x7a447388ef0cf2 0x2f047fe457b909e) (w 0x7fc103882d11d6 0x239c477857b1012 0x202227fc4ff109e 0x7b441688eb1e16)))))) (q (q (q (q (q (w 0x13fc43881eb03e2 0x13fe42788e711de 0x15ee42781e90d55 0x1aae47388ef0a59) (w 0x16dc27f46e78af6 0x422c78a46ef8af6 0x15ec27f88e711de 0x132378c1e90dde)) (q (w 0x1bce5be85b50a0a 0x2b843788ae307d6 0x7a447388ef08a6 0x1bbc373857b09fe) (w 0x15fc0f4836287d7 0x239c4778b7d2206 0x1b9c416857b09fe 0x42b21b1c3eb06a2))) (q (q (w 0x223c251804f017a 0x20c2c883e50bbe 0x23ec1bf8ebe809f 0x16dc09640838af6) (w 0x7fc41688e711de 0x13fc2bd83631012 0x161447843eb909e 0xca47bf8b8111e6)) (q (w 0x4c436b806b146a 0x23d4528805d1a62 0x745be80db1aaa 0x21c02788f911f6) (w 0x2f444783db09c6 0x7a4041857b1cda 0x239c27f83eb109a 0x20240ff882d11de)))) (q (q (q (w 0x28ba027c84f06c6 0x13c2a6813501d6 0x39b405e888f07b6 0x20b404183eb109a) (w 0x23bc1b1880903fe 0x213c27f81e911ce 0x213402a404f8af6 0x20240f488e711de)) (q (w 0x6b40f5882d03da 0x7b440488ef09fe 0x15ec47381eb105a 0x13c438884f03d2) (w 0x20b4473852c809f 0x23ac10288090402 0x213c02788e30412 0x2c42f0404f91de))) (q (q (w 0x1b6412940559782 0xcfc47a88c31f12 0x7488688e306a2 0x5842af857d1a62) (w 0x7a447388ef02d6 0x20e475831911f6 0x37dc361910d11c5 0x15404181050356)) (q (w 0x334069807f00f6 0x13c0f488e711de 0x238c0ee910c8107 0x6ac080844b14e6) (w 0x13c03d81e9036e 0x443422988e28163 0x7a405881611a62 0x2f6063804f00f6))))) (q (q (q (q (w 0x2f45e08ff71b6d 0x7a447388ef09a6 0x10ac6fb40bd809e 0x44345168d30818f) (w 0x213406480c711c6 0x239c477816b02c2 0x301a075c04f03d2 0x37dc471910d0d8a)) (q (w 0x32c77580eb020a 0x239c4778083017a 0x29ca041c04f03d2 0x335a075c099013a) (w 0x4434471844b199e 0x20c061810101d6 0x239c0f4804f1dd6 0xbc53940c391de))) (q (q (w 0x6b603380ef026b 0x2f4061839902c2 0x13c0f488e711de 0x1aa45e040bd8106) (w 0x35406390ba8187 0x2e8a063c04f03d2 0x31c05b844b199e 0x3bc061910d11c6)) (q (w 0x239c4778d3114e6 0xbc0b580bd009e 0x30e04181e902c2 0x19c0a382f70a81) (w 0x30c006809900d6 0x20c0f48161005e 0x31e775910c8187 0x239c4778df711c6)))) (q (q (q (w 0x15405841b7809e 0x239c47780d500fe 0x30c05e804f03d2 0x13c08281b680ab) (w 0x30c08080eb00aa 0x71a02ac04f0106 0xf846fb8cd7118a 0x7a447388ef07b6)) (q (w 0x20e0ae8157009e 0x32c06688051355 0x2e41c782f88163 0xb9c0bc81df2176) (w 0x31c05cc15d02ae 0x13c0f488e711de 0x32ba05ec8e300aa 0x71c061c2ad071e))) (q (q (w 0x36dc2e08af101aa 0x7a447388ef1026 0x3220dbc477009e 0x334058884d05e6) (w 0x443454d80eb0196 0x23bc23b80bd036e 0x55c02781e911ce 0x2f6471805502ba)) (q (w 0x443405c80eb03c9 0x239c47780bd1782 0x1540ab804f03d2 0xb9c0e740b991c6) (w 0x2e403f8bc1221a 0x13c47388ef11c6 0x20a03fc05502ae 0x13c03f8ce500fa)))))))) (q (q (q (q (q (w 0x774539407f80aa 0x34c40b181010356 0x13c03d807f03d2 0x1f467288e3018e) (w 0x15402788e711de 0x61409a80ca80f7 0xe3c6578431055a 0x2bc40e081c701de)) (q (w 0x239c47788130b7e 0x4432041c04f03d2 0x13c21b80830d76 0x20e02a815300f6) (w 0x335c06581ad037d 0x7a41ed83e11bee 0x35205cc153009e 0x36dc85d8af10186))) (q (q (w 0x29cc88680ef1026 0x7a447388ef1a62 0x238c0418153009e 0x2f602a807b0172) (w 0x19c0a386d70a81 0x2f4006809900d6 0x2c2033c8fb005e 0xb8c71190bb05e6)) (q (w 0x36dc8868d310262 0x20c03380cb019a 0x23bc0a980b911c6 0x15402781e911ce) (w 0x794886406780f6 0x239c47780cd1b6e 0x19c0b1810700f6 0x20e027807f03d2)))) (q (q (q (w 0x36dc1f482ad01a9 0x20c075910d1026 0x15447388ef086e 0x4040838b9900f6) (w 0x1fc0f4806702c6 0x1ae402a4067809e 0x156027806711c6 0x23ec033c6d70351)) (q (w 0x29cc034829a80f7 0x6fc083810108fa 0x13c0f488e711de 0x1c7403d8bf680ff) (w 0x4040b281c100f7 0xfa488680eb0256 0x98c03f8cd711c6 0x13c0f488e711de))) (q (q (w 0x4ac03d816480ff 0x10ac471910d01d6 0x41485d81c1071e 0x239c477807f195e) (w 0x112a03dc04f03d2 0x44344718cd70d72 0x13c0f4807b05c6 0x2ec024803f0096)) (q (w 0x2a4a03dc055016a 0x238c88680eb05c6 0x13c0f4807b0d6e 0x3bac02a80bb007e) (w 0x1ee02788e711de 0x238c88682e303c5 0xfc02781e919ae 0x1aac03d80550092))))) (q (q (q (w 0x23bc3e3804e8093 0x12e47380550096 0x4140ac8df70895 0x112a03dc04f03d2) (w 0x71c03e80c519ca 0x4434471807b0096 0x15435580490cf2 0x73a024c04f03d2)) (q (w 0x156027804b97e6 0x21c40fd8efd11d5 0x71c17a80811812 0x23bc02a8ce5085a) (w 0x202402781e911ce 0x1ff437140558092 0x23ac7fe85dd0b12 0x15447185e70422))) (w 0x12440481e911de 0xab 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,14362787926),(17,589388002770738417019819339684221330645021),(18,1917106),(19,8670834484396086411328),(21,4169432573505733533710),(25,277330306792439746886575341625),(27,68915745429563624255717533),(28,109413622153383),(29,995394484165582994),(30,14429650968),(33,1425454),(34,55616823422433217888854151),(36,819739254552182817),(37,7121271974849418567734),(38,35228761134636006231303454306778448017),(39,100066027552801),(40,557135888315051691075982991500),(41,1058451475145834560),(42,8117387131686956220449),(45,9150666050926625734753),(46,517519691585273118271856623762),(51,1761405),(54,6957173539756478022558477596229657),(55,72846525437937515333279914),(56,87421711753366),(58,1917143),(59,118210050777247),(60,702645114417717281),(68,1085496718316134573),(71,11437526291493953937430),(77,14429978688),(84,557137702330997432574012489872),(87,72846488553457116522037415),(89,12618117938603604238358),(107,1058448728514551943),(108,708186330525489717430808944659),(109,8892357587951122907289),(112,56831271426894235268499945912483201058),(114,34457485285851971472023562),(116,534854176828936409132123234440),(118,36572035410387666330664985),(122,1892466),(123,990911229396074611),(125,1035928528602734689),(129,14362001441),(132,7748069404104479465486),(133,1020135437826175645975857856537),(135,106390084357094681826557981),(136,54103894787536067051593742),(140,1085473625619013777),(142,1080969475833340078),(150,68917073689727917956276377),(161,1581239),(165,950359589014364275),(173,8782530966338704686193726175051807),(175,1058448728514699406),(187,480377259018836667924221132934),(193,911224822890965294150505332750),(195,72846193135295276053045387),(204,878304192523108507),(206,460550267830307604527801688089),(208,8671010148973494280327),(209,7158106903557298151558),(210,1116998272919207993),(211,1008889883777048600),(212,1761394),(215,116560246309013),(216,72846451641939178571522217),(217,1288125153087315990),(220,12618117929805699014681),(225,15704997955),(231,12483739702),(237,13909236875534600126495),(238,5903674260600472608903),(247,105563720744993),(275,2039922),(286,103365838323827),(289,247723820377620494),(291,873790146729820294),(292,873792345753075846),(293,873796743799586950),(294,124804368777350),(295,103366736637258796590440470),(296,277330306866150144393750085666),(298,594280740356571452454466150447),(299,873791246241448070),(300,873793445264703622),(301,873797843311214726),(308,8412526041763293757582),(310,86743637538542289527496718),(312,869290946692620441),(314,8670987630975357657242),(316,5030631862445970836595770831593519),(317,36574175471421784959795225),(318,1085468127255675049),(319,92919940833326),(321,824256599686324359),(323,8855256894083166822423),(324,31133418919791599013773329),(325,58034896418080613427060769),(326,8486371564852415193233),(327,1035927981531652239),(328,616563056637863142515623067793),(329,788217356300263559),(330,8782530966338704681682979587874833),(331,98417029406867),(332,4868347812305910135883642096189487),(334,596758131592515842923497349264),(335,557139514502165181710097055882),(336,20106906153538239719257918478580187158),(337,123708548259985),(341,83566574952471),(343,4612231018311381049395),(344,8412584595705812050080),(347,70427603630808318149271692),(351,10994736881380184383498),(353,6715326495137976279063),(354,873804443132747949),(358,8671005642625087955083),(360,136895842115635),(361,1053937981860438154),(362,1053944579064422538),(363,36574286124867380379582496),(365,8892344060109743456401),(366,71335294344835264269377550),(367,91277921235013572783104045),(368,511841506800300719987525046715560516452374),(371,842260552030011537),(372,1589827299216908310),(373,7084369466306188484638),(376,1058470170803470504),(379,12214755382),(381,16624574865262352122691598),(382,130302598029450),(383,299615645498780756036223762457),(385,8301904116411758010391),(393,63170174495986965851406367),(395,1040427732599685255),(401,8892344067806392090784),(405,1085473625417703569),(406,136905037275306),(407,579424855459301734268649218162),(408,37783101264002722077868049),(418,58337312421504096437395471),(419,4888635188179485578289241243435142),(420,8892357563211104788625),(426,1053969871657287846),(427,106115422830749),(428,8892384591956231446688),(431,11289920815357093109778),(432,96218006151307),(434,102816485367922),(435,126456320155719),(436,72846193360507146681729184),(437,102816350888050),(438,71031291804385585078034547),(439,819754100241612915),(440,1008923972597653593),(441,10551749296388726538257),(442,72542449069905469592895613),(444,16624574865262902214049809),(445,2271889873847502041422045460684834),(446,13087760543),(447,819742553758736438),(448,12986944724889504055321),(449,70729060295438732255977610),(451,128655881101459),(452,467997858884264306003884032134),(454,134702725243050),(457,61056436167810351817744416),(459,155185875094005305429377068496044394020887),(462,16107626608),(468,1917111),(469,7158160953350030549130),(470,4169428079252425007121),(471,842273747041992855),(477,1058466872469971101),(487,8412728714193295335581),(488,74962293200719305290121384),(489,6752323580377926148246),(490,869290946961080477),(491,4665484103397062123594149892841494),(492,931039112868091517959456620582),(494,1121502422638174368),(495,842266599142613106),(499,19647258430245742634549270),(513,8301908637060728848417),(519,596756016009026822345701072926),(520,128658296512614),(521,7084252354570109820987),(522,128658296201287),(523,4169401058205691854880),(524,19647258389713345988214801),(527,34154552733070276230897686),(532,37222278495847171376844260680000602142),(535,1121528812326428718),(540,888878731603387024313852297264),(544,9150449853955188408377),(545,1008911879848075288),(546,8486367044206531452959),(548,1080993118353318063),(559,711652313672458273),(563,1085496714558021798),(564,14794739153262386675778),(566,596758131887771846591286796482),(568,107212987293711),(576,436896997509955606),(579,117661167575174),(580,126457260597382),(582,136902151151776),(583,31133049957870934872547345),(584,9150449851753615007760),(585,8338874180054748971122),(586,136128400686889749762659555718424179056646),(590,128108541304966),(591,93998447105074394709819430),(592,8486322025807343861928),(596,8633787881006215995425),(597,1058466873074098291),(599,1486246156249423882),(601,12618036865013211652127),(603,128656954572938),(605,1499250),(606,1099002567986659442),(608,7158178972145177116786),(610,8892357587951122882713),(612,14094540954),(613,129207784546474),(614,15705333875),(616,111230030909170938604486760),(618,4543789635498434097596882393235481),(620,1080969473349263407),(623,869297544567668850),(627,124808731189362),(630,1013430876934512797),(631,15235440754),(635,1008911880251703329),(636,963873134192189555),(638,1058448728715903022),(640,15235178610),(648,131956429430928),(649,14295916658),(652,8892393607402762928297),(653,1522279351851835410),(655,14161174642),(657,14161436786),(659,1117019165787865203),(660,134702725021810),(662,1026944423118971025),(666,8412584594056007590023),(667,1116992773347090489),(669,129207046324394),(670,68917073743765615859425439),(674,136355885293748),(677,1085494515534741673),(679,581890458266250536891381235826),(684,15436898419),(685,968384981230633102),(697,123314123386405014953541657),(698,1585333595798052896),(699,103375628089502813068115986),(702,8412692696941886718105),(704,8670811988389457387634),(705,3481903),(709,9187505488733100589209),(711,869297544567799922),(713,1121502421899804825),(714,886440030384621484789832400926),(715,1058448728715944075),(717,869283247090425871),(720,564568667998247454628962869400),(725,1010265462141132823407404531744),(726,1058469621853167731),(728,58337570698438026057629811),(739,6899902034917157068915),(744,9003029042994028437618),(745,123709018079389),(746,56826413437437135541125235),(747,9150395803062139527283),(754,194621209395299),(755,7084369466307731963937),(756,31133049921837739807072278),(757,1859799),(758,837732206746263575),(760,125903880405126),(763,1058472919582457970),(774,120958829617266),(776,8892172917275381571719),(777,1916979),(780,2454431560583041301546289728946210),(781,4169450593403546238990),(782,8264852999535111446559),(783,128655411011631),(784,6936818044912748806259),(786,1013430875927584921),(789,869290946961055897),(790,1117024664621465800),(791,5050770654682094807741033244532761),(793,1523827),(794,8855495612355704995954),(795,4169401058205423108110),(796,1058470171608981619),(797,869297544030838929),(803,68915929897004361351045262),(806,963850593599725683),(807,8296213649545309759541139105619982),(808,307042076882487431396084695084),(811,963881383482187891),(812,579414578187675272741955616882),(813,131957301805228),(816,886440030384621453999480692766),(817,32071398364781043520711941290664796174),(820,120960373203059),(823,842273747041992818),(829,100616522227758),(835,6936818046562150465651),(836,87971601760395),(837,36572404367797585294180384),(838,6899902032168378056819),(839,1917043),(840,963881381267652723),(841,68915893008025859866706034),(842,1099007514245226610),(843,1085496165473321129),(845,71032767593466472315478150),(849,1117015863091757145),(850,1053965470992179231),(851,129207717478605),(854,136355885252788),(855,596756620140142962901867741318),(867,849285203524070375709834149968),(868,1098993769745629283),(878,7121285480150742540412),(881,990902980911030326),(889,310374907652194990020594129629866609574033),(890,14351864145614343323654),(891,4464580488031405129753),(893,14315123789751604543522),(894,2312442300355490579888528234397714),(895,14942159955973048975366),(896,15089733908562725388294),(897,15089887040847405711394),(898,102815008735247),(899,8855495625551522644155),(901,3547439),(902,750248187656341085507639566350),(903,8412584595705744941216),(905,2398324455051618361358),(908,3514649),(909,3547417),(911,163425615864559321056148537350),(912,188030850195478),(914,3383583),(918,3514655),(919,3547423),(920,16624574905798597462450198),(921,14647165183078376472610),(922,71032878224385271357874344),(924,96718677764131256539545629),(925,87971601817735),(926,86871284777103),(927,1540287703315832914),(928,282270278373169389826809610246),(929,3186987),(931,4464630027627306311705),(933,10551974489564368805902),(935,34154552733070276633559054),(937,299615645461810701747874029590),(938,3186995),(939,9150593972440189042721),(941,869282149592932502),(942,3383607),(946,3547447),(947,2398346971400487747601),(948,80273610948675),(950,130568453148416927244681254),(954,3547457),(956,26297162157928485549760526),(957,1008911880251637793),(959,3318099),(960,14942313105852063088706),(961,1008892088303976481),(962,6774587281134231325916529580097602),(965,1080969475833340048),(968,3514703),(970,3187027),(972,711649014735487006),(974,13208413754460270772294),(977,61056435924611024069853206),(979,1035908187906162790),(981,1008918480274292890),(983,4169432588352093552672),(986,1080944184179867760),(987,1008911880117420065),(988,1540347081171591238),(990,1504258906229702730),(992,31435871731103500308176927),(995,1026942224498704541),(997,1085489020795371696),(998,8892357563211104788655),(999,1116972981198831736),(1002,1080993118353596618),(1003,1053922586415644778),(1004,1103511113872875695),(1006,9150449851754554531870),(1007,9150666030035837517881),(1008,968361341193633816),(1009,15705358563),(1011,596756014607177867081553363110),(1013,29319845722928921377816598),(1015,31133418919791600020480025),(1016,2040035),(1018,136355885326525),(1021,14765604947),(1026,8892357580805304238225),(1027,1080963972637270070),(1033,75264044999724857205956753),(1035,477896845173195353846318374943),(1045,581900129672843494267743715462),(1061,222109000089699),(1062,1026942225639678146),(1068,569510452266649154075951882262),(1069,8264843959344669401113),(1075,9150670557278186627245),(1078,132506923581645),(1095,66801121396443998319747208),(1096,1031447472856350753),(1098,450658537199416747288189943862),(1100,837749804301860922),(1102,864771402066083904),(1104,1026919683100868776),(1105,1080969472007086127),(1106,12323433926726932578318),(1108,1008886590141939808),(1110,131956428898385),(1112,7896026202252887867535),(1114,8633923006042299809964),(1116,70728064121712008609448042),(1117,864776896872423488),(1118,8633918497494601515146),(1120,98967590600828),(1126,12885844032),(1127,7084346957107501006992),(1128,132506721067057),(1129,1058452027854921882),(1130,1062978719843836079),(1131,10551785325185745502233),(1134,6308998163284021731350),(1140,15436562534),(1153,1080950779504091151),(1156,837768498281513018),(1168,1035919732711039073),(1186,15772180650),(1193,819734300642762767),(1194,1013416031379906705),(1200,12618009843414642122777),(1211,1035926881885814886),(1220,102265050898493),(1226,16108044400),(1236,63774084003459423694700566),(1238,1504264404458881094),(1239,103366643761311),(1240,7158187983745028841627),(1242,3383655),(1243,2629919),(1245,2548015),(1246,31435871654537908059422734),(1247,9150621011629736509529),(1248,69518842983037269615321177),(1250,106394622792095407274688544),(1252,102265184968719),(1253,2941215),(1254,19647110820264355939172366),(1255,7121280982050149761170),(1256,3449209),(1257,13023964330318157512736),(1258,596756016009261034817843495081),(1261,3383599),(1262,113643491678320666228826199),(1264,36574286124867380446691360),(1265,36574175471427282584993817),(1267,12986944725439260139551),(1268,6936818032266620067982),(1269,10551929453568162258970),(1271,279794095989347741577211330592),(1272,1896081971361808440),(1273,36573843430029008950460454),(1274,648596970684858415),(1275,1597594),(1276,3481959),(1277,2629935),(1281,123709354016928),(1282,1058448728514674830),(1283,11142297321521979711530),(1284,1085495067505189009),(1285,11806425149669892284448),(1286,1292558934397468686),(1287,8670739917045080899614),(1288,1288055334031802390),(1289,31132238202052500856758289),(1291,1013406134097330321),(1293,11437526296992653131814),(1294,8670987639222433071242),(1295,14508844018487257410519054),(1296,1058448728111824942),(1297,36574175471417937675730958),(1298,864778550032515136),(1300,6973693518111768363158),(1304,963850593868234838),(1307,3514721),(1308,26297162157928486757777430),(1309,1445708812874547232),(1310,3481935),(1311,1085473625417785504),(1313,2951812344557387202574),(1314,255041945181136770822800809998),(1315,3449143),(1317,869297544366366874),(1318,80273610948732),(1319,4665429632826924035383116312084502),(1320,1080994216724144288),(1321,64080595611984007657504902),(1323,1802435),(1324,1445722008624758840),(1325,2629943),(1326,19647073926779507122053142),(1327,2810167),(1328,16926990828142991851642902),(1329,3449175),(1330,2810143),(1331,26599578080260235488083990),(1332,3383639),(1333,3088727),(1334,10588822942266880737311),(1335,151046518514938761147261861910),(1337,819735405792378934),(1340,8855148809893817745441),(1342,9150593984536427307062),(1344,9150593972441799458873),(1345,1585320401323008032),(1346,968376734893416593),(1347,103371643899066700337438802),(1348,869293696008290350),(1349,103371643899063401802555474),(1350,963869287847886934),(1351,14315123807345938333762),(1352,788217906391629963),(1354,842261101920067731),(1358,102815008735374),(1360,842269348257251467),(1361,1062978718233223343),(1362,1085473625686343855),(1363,19647258394225192422604814),(1364,34155733468816078933450784),(1365,3383631),(1366,1508759207389298720),(1367,120959836577951),(1368,842273747377578119),(1369,1035913683047817277),(1370,1085473624679514269),(1371,34155954870290006558785568),(1372,26599578080260235488075790),(1373,1523813),(1374,136355885252797),(1376,1080966171660525626),(1377,1876154),(1378,1053928081825734717),(1379,13208413754460270542886),(1380,19647110820264355939139598),(1381,9150296712871999447073),(1382,1080993118353334442),(1383,14508844000472858901004302),(1384,127243907148985244444270679),(1385,8486340030308973068315),(1386,1008893188419747873),(1387,1117018616703426774),(1388,2040042),(1389,3481969),(1390,70729023356914588026282118),(1391,869298093518168209),(1392,106115020226720),(1394,11806208971939372072977),(1395,864778000343892001),(1396,824246153520504977),(1398,716158662482206859),(1400,1116998273120780461),(1403,851282596570955932),(1406,8633945520192078864556),(1407,102816753819802),(1411,164713282704414588596787910232872816140298),(1412,13208332681418425950255),(1413,15705006261),(1415,9150639008432972570679),(1419,19647258394225192691040270),(1420,87421711753363),(1421,54408192786752015330115617),(1422,9150670557827942711496),(1423,12483526684),(1424,63475173277808086433841299),(1425,120960373448863),(1426,972895731106103367),(1427,13872496542762075086873),(1428,2730433392477196206094),(1430,129207784136843),(1432,8892393616199057277072),(1433,129207784038539),(1434,96718529974000387191210001),(1435,8412557569709665673355),(1436,7158174462498772697222),(1437,1058448728581857422),(1438,826975986466621506997858140230),(1440,118211057508499),(1441,128653599170707),(1442,279794095952431733781381193750),(1443,19647258430258388293386262),(1444,68916704763853643288092819),(1445,120960373448851),(1446,842269349196808334),(1447,2039994),(1449,8486213928416270622745),(1451,1085497268072218825),(1452,8560329705973257412745),(1453,1013416029702013078),(1454,87421711753358),(1456,123617277192009961460531234),(1457,8670920076980946944147),(1458,10551929453568162258958),(1459,963870386419859479),(1461,8412728714192892461213),(1462,3449191),(1464,1013396787845799966),(1465,118208171499662),(1466,968380033428308121),(1467,129207784521771),(1468,8412728726839155589314),(1470,1026944424931295426),(1472,36574175471421786637598734),(1473,54408008319310170467590161),(1474,74960522106096258303393944),(1475,8892357587952331268290),(1476,4665404862538723675837768451358734),(1477,596758434229898198144056254608),(1478,123709555318944),(1479,9150598488137598763160),(1482,123709823721632),(1483,1013397337668722827),(1484,7969808679346279465096),(1485,1657386792527863856),(1486,1013412731167121555),(1487,12986944727638752886809),(1488,65289705903537476936605844),(1490,129205704024239),(1491,12359863512773765292057),(1492,1013430876196315281),(1493,16926990841650492131688462),(1494,11806479192865420607517),(1495,36574286084320138514333728),(1496,103366643826847),(1497,8670992143371883397274),(1498,8670992147220174094495),(1499,1085497268139204777),(1501,4169401060405654667278),(1502,29319698144468883111936022),(1503,96722736381154319414001696),(1504,8412728726838417309849),(1506,29319698112917294823981078),(1507,29319698112917294823981070),(1509,711654513233231905),(1510,968361341327909006),(1511,87971601817742),(1512,1585329197751697440),(1513,129207784300683),(1514,74961887183172657987985472),(1515,3579064711052293357600),(1516,31133418915257762749530129),(1518,16926990841650492131721238),(1519,26599578134303431016497166),(1520,1657386792527921249),(1521,26599578080272879938953242),(1523,122408351372412926619615298),(1525,72844938756699913473695889),(1526,16175112400),(1527,869297544366383261),(1528,1085481872358973600),(1529,869297544769020057),(1530,869291496448458889),(1532,129206173646947),(1533,123709018054801),(1534,1013416031648391321),(1535,3514711),(1536,15705047104),(1537,1117027411990945952),(1538,36574286156395326617550880),(1540,869298093987979421),(1546,115462278439051),(1547,3579060207452397232153),(1548,11437373169657520209951),(1549,36573843362462369485094944),(1550,1053937981860438159),(1551,299615645461891771489036132384),(1554,4169297444625050714129),(1556,4169450606599229603872),(1557,1013410532143874201),(1558,12987052816778589241376),(1560,87971601719435),(1561,7158129430352400441490),(1564,15532703509395867631641),(1565,968361891486376071),(1566,127243907144476693860114454),(1567,7626953570371634206016490371997718),(1568,87971601694743),(1570,124806650757288),(1573,1085473625619144864),(1577,34155991687204313848217632),(1580,931039717331005828323848421448),(1581,11806353092076122865689),(1582,8892393618398818992328),(1583,1085473625686147217),(1584,132506990485703),(1585,120960708993171),(1586,2908499),(1587,1085495067505336465),(1590,183624683593798),(1592,103375628089503363965288518),(1593,15906463915),(1594,824246703410593939),(1595,1085473625417654417),(1596,12323911287394498347078),(1597,299610809352780439751368302624),(1598,102815075917974),(1603,1544765462204956694),(1607,1058448728716075162),(1610,869290946491195534),(1611,106394622413788640529014816),(1614,4464548965583463874585),(1615,15704965174),(1618,8412728729037172129949),(1619,122105197422654854925770786),(1620,115462278439071),(1622,102816485294234),(1623,819754099772031030),(1627,792729753027223687),(1628,1085463728873414798),(1629,1058449279075868826),(1630,87421443268750),(1631,1085463728604979342),(1633,1013412731167154318),(1637,3579064711052293046286),(1639,106114214731921),(1640,869298094323531929),(1641,106115020071065),(1644,36574175471422335722389542),(1645,4564077006535383658608659358941318),(1646,869295894964723857),(1647,1040428282691272873),(1648,103366643761299),(1650,869296444452053046),(1652,16107069552),(1654,7158183480144327598234),(1656,1364652816479936529),(1657,864795044317855900),(1659,873796744135131270),(1660,118208238706835),(1662,7158124910807975280774),(1664,131957301944492),(1666,87421711687819),(1667,8855274904080005603375),(1671,8855495625550381531290),(1672,116009148244110),(1674,34155991687204313848086545),(1675,963870386017198219),(1677,8486511180284925698087),(1678,4169279430226541232145),(1679,86871082655759),(1680,1504258906229702670),(1683,4169401058205691543566),(1685,31133086873864435977625614),(1688,716156463526002742),(1689,129207717437594),(1690,15033909344),(1691,12987070831177165439005),(1694,26296202859679909463449614),(1696,864777994169081871),(1700,8412584591307564245127),(1702,564559297937638673671957897362),(1703,79173159493713),(1704,102816283967647),(1705,788217906391621767),(1706,87971601784979),(1707,8412526042313250930856),(1711,1035914781552861214),(1712,810742502202261534),(1713,864790096045736000),(1714,7084337941660231131200),(1717,7084391984856363483200),(1718,1035945574924869696),(1720,102816753819818),(1721,8375664084311025746090),(1722,87421443252359),(1723,1053940729431351434),(1724,52594139911488624389079174),(1725,1013397337601654926),(1727,1585329197751664672),(1728,123159598211216),(1729,72846340947976033335263408),(1731,69520060742900351029821599),(1733,255041944258723001544604901393),(1734,842260551761551505),(1737,1053960520640651402),(1741,480374841093338395980164317318),(1746,31133418919791602235080726),(1747,435806883542358030672054009992),(1748,6899802946929194852494),(1750,1058470170803527855),(1751,596758131740044754020080148640),(1753,72846340763301508094984358),(1755,8412728724089973784721),(1760,873801694353555615),(1763,120960373448861),(1764,31133049948863736691679246),(1765,12483543070),(1767,9150422813659485626426),(1768,9150548930945954291766),(1769,74959009283906837427200087),(1771,1117015863091470423),(1772,12322888965331752443921),(1774,13208337187767973240879),(1775,1117015867252736089),(1778,16643981427),(1781,106114751733806),(1782,127004197142558),(1783,842269899086880907),(1784,846779546430816403),(1786,14094123101),(1787,7121262966551994310710),(1788,8412728714191080497306),(1791,1288055334098952214),(1794,1008892086759727135),(1795,13023865240132715405329),(1797,96768768458791),(1799,14362820694),(1800,16175112368),(1801,126452159406151),(1804,7084252339176946802713),(1805,93469629595694),(1807,1117019159747502185),(1808,720663362090942603),(1809,788217906391654539),(1810,824246703410593945),(1811,869295895300268189),(1812,1080993118353195178),(1815,8412584591307564245134),(1816,1116991675178483832),(1820,68915893012529460567990440),(1821,103366643605651),(1823,8412557571359201657000),(1826,931005871798895159290219675704),(1829,123615100178952994481725446),(1832,8265010643666361106462),(1834,129206710657163),(1835,8412557571358597644445),(1836,8670811983992216232071),(1837,57128054056024804384047118),(1839,10335526995),(1840,15704768542),(1841,824246703410520199),(1842,13208413754460270772262),(1843,1040437628540108969),(1844,15503441950),(1845,7158178970498392998043),(1847,8671010152272834715817),(1848,1013416031379914905),(1850,19647258430254539801411598),(1852,1053941280395296874),(1853,1026919682631098536),(1854,68917073743775511530954897),(1855,86871083286543),(1860,1008905284121591904),(1861,963870386016215063),(1862,1008893188151312417),(1863,80273610948723),(1866,9150620988537844391975),(1869,1504242962169978911),(1870,12322888959833321889823),(1871,11437373169657520111647),(1874,1008893184392421391),(1876,11806425149670160719904),(1877,7932973744041330139274),(1878,1771099121151472033814),(1879,74961665921321318558793817),(1880,2398328957001978265617),(1881,8486213926217247629345),(1882,869298093920878737),(1883,1085463728873529489),(1884,869297544030847121),(1887,1013416029702013070),(1890,123709554950301),(1891,7158183480144327598237),(1895,123617129618052973334986786),(1898,720663362091032723),(1901,1058442681200550027),(1903,873804443132616861),(1907,132506923409578),(1908,68917073725751215135105169),(1909,8412728714190879137937),(1922,8597218666330316988586),(1928,1058448727910498350),(1929,106115422896285),(1931,75264044999732556069077149),(1932,14757953769650516557876),(1934,869282149525799054),(1939,129206173704365),(1948,1360122824748253201),(1949,16644915320),(1950,11806461178467179749408),(1951,37783396393906147640672288),(1956,810742502202245148),(1958,7084391996402779259034),(1959,106394622792077815088644128),(1961,19647110820272602343530518),(1962,14206428078128464511811598),(1963,15704653840),(1967,129205167022126),(1968,282270278373146871828672757766),(1969,7158129427602614665262),(1970,26296202859679909463449626),(1972,13208332681419566800943),(1973,842268248410013742),(1974,71031476294353117611524250),(1975,12987052816778924843040),(1978,8855495607955443761286),(1979,15705309280),(1981,10604142622),(1984,26296534923593984359268377),(1985,6715299469142836846608),(1988,819741997224288271),(1989,15704719384),(1990,1085496717980688557),(1991,10201489432),(1995,98967590600819),(1998,2398346971401226027025),(2001,1080969470195408960),(2002,58639839069354975732777094),(2004,34155733486830477442932768),(2005,123314123386407213708361757),(2006,299601136580997818180438376462),(2010,15033327712),(2013,1504317181419773966),(2015,15237474528977861599249),(2016,12483428368),(2021,128652659474566),(2025,16107651184),(2028,102264380407942),(2029,1597626),(2034,702640713217089569),(2035,12322888965331752198158),(2037,8376917447770183825685918350065698),(2038,113643491624268673533354039),(2040,107295856132375647535620130),(2044,7121285482350571135129),(2049,31133049948863735617806350),(2051,1008911880251736097),(2054,6862891410292029530143),(2056,128655343992862),(2057,1013430876934512799),(2058,15704998013),(2059,102266662387880),(2060,1917114),(2061,1008893188419584033),(2063,128657894359136),(2064,837756396002205711),(2069,237499880914958),(2070,1058457524204880006),(2073,711654513232846881),(2074,1080990361923018823),(2078,810742502202146832),(2079,54408008319310178454085665),(2080,8855279415932480438384),(2082,614076597019353569527541760152),(2083,1116978477548707933),(2084,131956764057681),(2085,963853891463290969),(2089,869295894964707473),(2090,8634085111984552419361),(2091,9150666047630171045977),(2093,12886425664),(2097,8670866033785418596487),(2098,100613636153415),(2099,106113543676046),(2101,31133086873872682381991961),(2104,106114483200145),(2107,16644522104),(2108,34155733468821026131673119),(2109,1523895),(2111,7158178974346951868550),(2112,1008911879848984609),(2113,14362239062),(2114,12618117929806504124441),(2115,1058470170803527819),(2118,1085496168560328873),(2119,1085496168560468137),(2120,1080950778497736734),(2121,12483493912),(2123,9150548933144977547322),(2124,8265105217604838694970),(2125,1504255606821888014),(2126,711654511353274393),(2128,34155733468828174500757526),(2129,614090803336751236846250557584),(2130,9150454359204419666040),(2131,9150593984536695742522),(2132,869290946692645017),(2134,1013397337601589383),(2136,326709291443578763060133405436107263696928),(2137,8670987616130876784779),(2139,534854175943384603354314457224),(2140,8634085138376321482785),(2144,864776898683871263),(2145,8486367051903113371681),(2146,58034269170230913495998497),(2147,8634085138375918829601),(2149,3579082722150455705617),(2150,67705232969259177191153689),(2151,96768432914478),(2152,1013428676904624273),(2153,11437526317883373985814),(2155,869281048066981904),(2157,5387097863744825712655),(2158,1022423230030520473),(2159,16926990787607296603275286),(2161,96723215973969593341706272),(2162,1121502421430042769),(2164,8486322008206566809616),(2170,10551785333982039891993),(2171,7158178969948368552070),(2173,8486213898726973644817),(2175,8855473083357954695207),(2177,1013428676904345745),(2178,72542633375177580191539238),(2183,31131906138136776894832665),(2184,36572035396880715940618265),(2186,31131869222130632009891854),(2192,31131869213123432084135958),(2193,1288047087694561297),(2199,14508844018487257410486289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576202 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238c10885b911d5 0x1540248809009e 0x13c2dc851080f7 0x339203ec0550092) (w 0x1434251816b156a 0x13c0f4807d098a 0x239c426807b0092 0x1f602a84cf11de)) (q (w 0x73a03fc5c10259 0x18c0df8081884a 0x21c40f4817b1c42 0x1f403f88eb03f6) (w 0x239c027805500f6 0x18e024880911de 0x21c40318d3100e1 0x1f403f88eb03f6))) (q (q (w 0x239c477805500f6 0x1560248809009e 0x23ec0f4837f03c1 0x10240e740639a62) (w 0x84447585db0376 0x7840aa80491012 0x7a40f1806900aa 0x1b8a03dc04f02f6)) (q (w 0x1ac03d88e3111e 0x78c0a8815502a6 0x7a4031817b03c2 0x3b12031c055009e) (w 0x7ec475807b83d2 0x2024027806310e2 0x574025407d8092 0x18c2f3805500fa)))) (q (q (q (w 0x21c2024c04f0092 0x20b447181f50b42 0x13c47788e70092 0x12c1e781ce8097) (w 0x12e02788e711de 0x156025807b009d 0x37dc31780811709 0x238c0f4820d1012)) (q (w 0x20b402a88eb041e 0x302202ac04f0092 0x7dc47188710856 0x124416804f041e) (w 0x2dc0df406380aa 0x389c1c8817f20ce 0x238c40488710856 0x83c10681f700c6))) (q (q (w 0x20b402781e911d6 0x37e2024c0550092 0x12c2ed405582fe 0x7a402780490b72) (w 0x12e1178ee88093 0x36dc29f884d1b8d 0x73c47788e70096 0x152027c22f0ba6)) (q (w 0x23bc47380558432 0x239c4778b6a80c7 0x2efc64f407b839e 0x3ac439288c30ed6) (w 0x6940d48b672246 0x73c03188710092 0x238c027880905ee 0x89c03d822b0462))))) (q (q (q (q (w 0x1094349404f85ee 0xb042504063845a 0x7c442e407b84ba 0x3a03ec9671102) (w 0x5a03fc3db07c2 0x216a00bc8a903f6 0x386448e4081841e 0x21f2040c4430102)) (q (w 0x81c7a44083a066 0x81c40d40b1a07a 0x30740f140b590c2 0x63c2e385970d1a) (w 0x12b404d8690816f 0x64c34682bb1486 0x2e40138c008173 0x231c32e84d9010e))) (q (q (w 0x27440684f51aca 0x248c5c0891a8173 0x1ad435f892b0d82 0x203426c84f50172) (w 0x231c043865d013a 0x192c32240b99aca 0x1b0432b866e8177 0x17dc60040bd9ad6)) (q (w 0x35ac034806b0d1a 0x22740358069017a 0x26c48d40c38172 0x238c0618923075a) (w 0x1ac034880d017a 0x231c05c889d0132 0x14c439f40b99aca 0x2f653484f11fd6)))) (q (q (q (w 0x22a2061c52f0e7d 0x31605180a50516 0x27a2063c0a5062d 0x3260c58ce1061e) (w 0x63c68b821d1521 0x1b644bc40cb9542 0x2a246228e2f0892 0x3361a083390842)) (q (w 0x281406480c71ee9 0x33434782cb174a 0x3260a180cb0682 0x3260648b3b0d1d) (w 0x32ec8468aff1aad 0x3844552845103b2 0x39bc84740cd8682 0xd0470880cd1c72))) (q (q (w 0x3ae737868e819b 0x62c1aa830f0705 0x17ec2f88449090e 0x3ac6ab8c4508ea) (w 0x33405281430196 0xdd454440eb8842 0x33421080eb0672 0x76422740eb8192)) (q (w 0x3be0a184090d0e 0x1752082c69b0999 0x11440ec84071aee 0x1124077830b089a) (w 0x29406680eb020a 0x3260a180cb0192 0xc44066c2cb0d1d 0x3ac18589ae81d7)))))) (q (q (q (q (q (w 0x7840da866881d7 0x1a3421a814b01e2 0x1afc0c98cad0816 0x33606680eb0192) (w 0x5dc70880371ed9 0x26bc3478ba50892 0xa0405080a50c1e 0x324066830d061e)) (q (w 0x1a3c0c98f6c806f 0x33f45d2868e819b 0x62c0c783ff018e 0x3ae21380cc818f) (w 0x38c413484d51075 0x1a3a077cd630bae 0x330c10980ef02be 0x78c0f480eb086a))) (q (q (w 0x8f2063c40d018e 0xdc06680c702fa 0x10c35880378192 0x2624209892c818f) (w 0x3367cb82268193 0x3ae132826104ce 0x99c13282611f2d 0x233c1a28a4281df)) (q (w 0x384428484e30632 0x98423a8267163a 0xaec07585fd04ca 0xee458341058086) (w 0xe841d3831f0122 0x1c2c3b28a070612 0x4144be8ac70f8a 0x12f4139835b0906)))) (q (q (q (w 0x12b42cc82bb0086 0x25e4178864311aa 0x25dc47790170db2 0x17e407780f50976) (w 0x22ac2fe85ef0bfe 0x23040758985126e 0x41e133826504c2 0x2304083806712ad)) (q (w 0x19e133826504c2 0x35d43c88e9d1ac1 0x1bdc81e87c31076 0x10c13983ad1bba) (w 0x235425a8249095a 0x25e430682f10c86 0x7430b90170db2 0x3bc07a81a912ee))) (q (q (w 0x24e42fe85f90736 0x98446080eb130a 0x19e033826704ca 0x19c4778f970975) (w 0x19e133826504c2 0x190c46a84ad0209 0x1b6407a897905e2 0x17f42fc90170dae)) (q (w 0x99c13282611182 0x10a033c06712fa 0x2fb4824410580ee 0x41e033896709c6) (w 0x9841338f9701e9 0x12b43de413584ca 0x1ea44bc8aab05e2 0x2a3475785cf0db2))))) (q (q (q (q (w 0x4d44bb80ef0352 0x19c4b385f9020e 0x99c13282611182 0x1ba463d40eb81d6) (w 0x38441a8850c81df 0x17ec23c84750cda 0x405a083c0670bfa 0x99c40b88811dbe)) (q (w 0x259c49c826504c2 0x294a0a8c0eb00ce 0x11d458c873b1a0a 0x54e49c847b08f2) (w 0xecc1ad81db0da5 0x35845618bf31e26 0x994130826702a6 0x50c47780eb03d2))) (q (q (w 0x109480b415182a2 0x3ac0f48151170a 0x185c0a180671d5e 0x25dc546810712fa) (w 0x99c1308265026a 0x30c45294107930a 0x1f40588d551aea 0x11d41338107207e)) (q (w 0x11ec23c826504c2 0x7a403389671272 0x4ac0b2407d81d6 0x3ec2f883e90202) (w 0x20ec81e8d051aea 0x824107821110ba 0x2b5c03e8d631122 0x259c132826104ce)))) (q (q (q (w 0x261407581e900ce 0x3e5c0d44067826a 0x99c132826100ce 0x9941308267019a) (w 0x1f62dc8dc680cf 0x2c6139848319b1 0x295a066c10d142d 0x22a2075c1990b72)) (q (w 0x29ac3694101a18a 0x4d61b889a6820f 0x326064898911f9 0x20ba00bc0170f31) (w 0x388a0a8c87303ee 0xf8451f41538426 0x19c3158d5682ab 0x1a5c3298bb682af))) (q (q (w 0x1a3a0acc2b5069a 0x19c23e415d90da 0x596033857c82c7 0x2de20b5c0671691) (w 0x19c5c3417780ce 0x6160338bc082f7 0x3a009c0670025 0x19c004400f80ce)) (q (w 0x6660338c5c8013 0x162a0d5c0670f8d 0x19c45041ad80ce 0x6ee0338d4c836f) (w 0x36da0dfc0671a91 0x19c6c141c180ce 0x76e0338d56838f 0x38fa0efc0671c5d))))))) (q (q (q (q (q (q (w 0x19c78b422b80ce 0x94e0338eea847b 0x61a130c0671cf5 0x19c1a4418780ce) (w 0x99e0338b7c84cb 0x2012140c0671949 0x19c134428b80ce 0xa6e0338e7c84d3)) (q (w 0x395a156c067166d 0x19c26242b580ce 0xbc6033832e85c7 0xac217ac0671b5d) (w 0x19c4ea42b180ce 0xc2e03387e685f3 0x14f2186c0671bf1 0x19c29a430f80ce))) (q (q (w 0xc7e0338b6a862f 0x204a197c06708d9 0x19c3e6434580ce 0x36e03380da8693) (w 0xda21aac0670e1d 0x19c148436380ce 0xda603386468523 0x103a1bac0670a59)) (q (w 0x19c1e7438380ce 0x4b6033812c8723 0x12a1ccc0670de5 0x19c02a404b80ce) (w 0x18e033806280ab 0x23a033c06700fd 0x2a0460c407f8236 0x53424a814e811f)))) (q (q (q (w 0x1b5c2c743cf897e 0x223436c8885141e 0xccc6b088730602 0x35c436a43e98672) (w 0x49c390438d871a 0x334c0ab43eb925e 0x23fa207c34104e2 0x1b5c4a744138db6)) (q (w 0x203a216c0f50857 0x22c27186151412 0x27e427084db0c0a 0x49c39087a1147a) (w 0x24bc22e845908ae 0x253a218c42d1276 0x2814236c8ff0db6 0x138423ac26b010e))) (q (q (w 0x1e843b28a3d074a 0x116422b87210f4a 0x138423a860a88f3 0x115c3d08a3d13f2) (w 0x252a23ac45d08b2 0x35ec4998569044e 0x23fc3ec869488f7 0x253c19e86db0026)) (q (w 0x9ac30a84670cea 0x1e345b6860b0c0a 0x21c05284e10ed2 0x154422e845908f6) (w 0x116e22b845b08ea 0x104e4a78db30825 0x84442a82e31265 0x245c407843f040a))))) (q (q (q (q (w 0x104c18c83410686 0x1814135861508ce 0x1e343ba8b6d0c16 0x116c27184db0f26) (w 0x11e4086811b1066 0x24bc2188877059a 0x117422a845908ae 0x6a4216893b0736)) (q (w 0x2a7443b44138856 0x116422b80871d36 0x1f0c3c8845909c2 0x1d9423683a5021a) (w 0x115c22e860b0f8a 0x24ec20988c904e6 0x4c3264413885a 0x1acc1c682270012))) (q (q (w 0xef44a58833035a 0xcf43298917077e 0x19b44a783370682 0xb2c20984550cea) (w 0xefc3f8894a835b 0x1bc1a088d5122e 0xb2c216839b1e0a 0x116e21581a8871b)) (q (w 0x2db4305839f0e42 0x6b427184db0f1a 0x116422b8475071a 0x10b449d841308ba) (w 0x86c6208720835b 0xcac48b438d979a 0x203c1c68833077a 0x3a6c043808d10ee)))) (q (q (q (w 0x1e441d9845909c2 0x9cc30587c317fe 0x24ec22b845d1192 0x6b4209832b885a) (w 0x148c25b41ad88da 0x21dc6f78193073f 0x2c2c1a481a90862 0x6b40e180250d1e)) (q (w 0xd6c19583a08387 0x182c3e28765004a 0x6b40e188c904e6 0x117422b842d1276) (w 0x24ec3ce894a835b 0x117422b80f5044e 0x21c1c688328387 0x13840dc880f10ee))) (q (q (w 0x1e445ff83ad1d36 0x3d44a587c31276 0x116422b82270386 0x23240d68943125e) (w 0x70e22d894f0dae 0x21da195c6df0351 0x70c1f58721019a 0x1564224868e819b)) (q (w 0x11b40e181ad0352 0x13d4066880e871b 0x2ffc4d684db1266 0x250c22c84570f22) (w 0x153a066c38d035a 0xb3405287690316 0x1e3453183eb10ee 0x1164502808709c2)))))) (q (q (q (q (q (w 0x11b40e1839b08aa 0x1f0c305826b071a 0x24ec22b845d019a 0x253c36c86d7127e) (w 0x12ec47240cd885a 0x21c5e740cd819a 0x33621580cc8317 0x2e944158195048d)) (q (w 0x30120d6c28517a6 0x13c430b8ab70cfa 0x197422486328387 0x37c2123c6010ab2) (w 0xa2c339438d884e 0x25c18c8a1e8743 0x104e514840487d7 0x1b4c368869d04a1))) (q (q (w 0xefc36088fa884f 0x10b62dc85e08857 0x10c60cb82cf0d19 0x3e3c1e2849f0749) (w 0x343c6f28e1f1d56 0x9cc67489510d66 0x1a3c2ac84490086 0x43436b89930c66)) (q (w 0x115636b88fb0d7a 0x3a6c04381e71119 0x1f0c38587910612 0x379415d8ac70f8a) (w 0x11fc3598d0f095a 0x264c2af855d0b4e 0x11240218ce90dae 0x18cc34786bd0ab2)))) (q (q (q (w 0x208c70f8cf088af 0x21c04e86b30612 0x33a434681e70576 0x10c13984570a4a) (w 0x18cc34785590892 0x1b5c47d86bd1326 0x208c1ba897288b3 0xf1427a84f1108e)) (q (w 0x1e443e8876d0306 0xc243a889db0e16 0x343c6f28e1f0576 0x9cc67489510d66) (w 0x1a3c2ac84490086 0x60e36b89930c66 0x10c22c888d012e 0x18cc34785590892))) (q (q (w 0x293436b88fb0d7a 0x9cc22a84570a4a 0x1a3c2ac84490086 0x23ec35e89930c66) (w 0xfc85b44558dae 0xdcc42381e91046 0xdce43488d703a6 0x160c18482bb0995)) (q (w 0x1a3c23b83730e56 0x264c13985590abe 0x25c38386d70d7a 0x1af42ac84490086) (w 0x38121b9c6330d1e 0x11fc59481e90bb6 0x12b42cf859d0aba 0x6240b6855f06e6))))) (q (q (q (q (w 0x11240218097032a 0x223434786bd0ab2 0xdce36b86330326 0x2db430386b31c3d) (w 0x75c17d87290d06 0x223404b8373021a 0x5b40ca8193149a 0x1124021827308aa)) (q (w 0x1564319868f19d2 0x1b5c47d86bd1326 0x44443598de486e7 0x10c7c78273213a) (w 0x264c34780d70272 0x64c44681890d7a 0x2ca222ac6d70c66 0x1924256859f164a))) (q (q (w 0x1cac2c183090576 0x5b4139809703a6 0x157401c906288af 0x36b4619859f067a) (w 0xd8c70240398596 0x115c22cc95103d2 0x223422a80390086 0x254431981890326)) (q (w 0x1b5c47d89930abe 0x1af42ac868f10da 0x24b459a882288ab 0x116e4a8823706ea) (w 0x15c47d58a83151d 0x5c437a845b12e6 0x22fc43490b70c9e 0x33404b855f130e)))) (q (q (q (w 0x3eb41ad870c82e3 0x5c436e892d0856 0x3d5406e8847008e 0x122c00c81d32222) (w 0x1dac3a88a370e5a 0x11e04b830913b6 0x5c60fe86dd1259 0x116418689730d46)) (q (w 0x379415d804703d2 0x147435981630d1a 0x18cc7c689510aba 0x157c22a855910da) (w 0x1af44c982730d1e 0x422023c6d711f6 0x11644b9819909c6 0x6ac133868d18e6))) (q (q (w 0x58c28e85a30b4e 0x18cc04b8047090a 0x1af42ac886d12a2 0x11e36b868f08aa) (w 0x24b45ad821d0d45 0x37944ed876b166a 0x27435983091046 0x79c0f482bb010e)) (q (w 0x11c44681e10d1a 0x1af44c9863304e6 0x11e22a86d711f6 0x66634782cb0d19) (w 0x10ae0fa83bd14c1 0x1a8c7aa81e906c5 0x24b42d886b30576 0x3e3c44680970856)))))))) (q (q (q (q (q (q (q (w 0x11c08681390282 0x11540cc804304e6 0x264c4a88633149a 0xdcc43686d711f6) (w 0x11e35e85590d1e 0x292c6f284592221 0x2234215892d0d66 0x4bc09e80f11f1e)) (q (w 0x1b5c3198195021a 0x24b4509888c825f 0x9941a688231b36 0x32b42068f9704cb) (w 0x19d4639840b0812 0x122424e849b18c2 0xc04139812f0aba 0x1b5c4c9855f12a2))) (q (q (w 0x1564347886d1f1a 0x14942d380070d7a 0x29a097c633032a 0x57c33a84890a0e) (w 0x1bc7cb83490aba 0x323c46a8cad01e2 0x4bc02180770596 0x11c00381950a4a)) (q (w 0x18cc34783731f1a 0x23ec35e85590abe 0x3421840478dae 0x1b04319868f008e) (w 0xd243e58346808f 0x1564321844900de 0x1c63185250d7a 0x323c0cc8cad01e2)))) (q (q (q (w 0x1b0436b89510c66 0x1f2c357412f8d1e 0x264c7c688c104ca 0x1c63186bd0ab2) (w 0x32b434680f10296 0x23ec4a886330816 0x1a3c25a86d70d82 0x2b32097c12f0086)) (q (w 0x1a3c206812f0bd6 0x59409c8456825f 0x9cc8888199908e 0x2732132c4b112a2) (w 0x24b40b2808b0a6e 0xc641a080391046 0x10c73580d70686 0x2b346f2845904ca))) (q (q (w 0x1af42f586b31326 0x6540c98a4d111a 0x18cc097816d0312 0x12c436088fb12a2) (w 0x4be36b868f096a 0x59409c80390085 0x3b422c884704ca 0x3794131835b0cb6)) (q (w 0x188420289930c86 0x254435e85eb0d66 0x223425886c111f6 0x21a40b6812f135e) (w 0x18cc0ca8a4d0312 0xe636b868f096a 0x1ca433f89d1164d 0x4bc01c8408868f))))) (q (q (q (q (w 0xd1c07640398c66 0x64c434888d11ae 0x18cc36b816d0312 0x1a3c01c853a81db) (w 0x3b422c81988073 0x1b0447d80470312 0x2d0412482cb0086 0x264c01c82cf12a2)) (q (w 0x17ac38386d70d7a 0x1acc6f2868f0c66 0x444422d884681db 0x25443d5845906c6) (w 0x172c0b88846825f 0x4bc2dc89730e96 0x276c3968a370ed6 0x16a404b83090ea2))) (q (q (w 0xaec02380ed0b4a 0x37942f58707058e 0x1af44c982730d66 0x18cc01c82cb0086) (w 0x1b5c36088fb0d1e 0x25cc5ad892c81db 0x28dc3b585cb166a 0xc24411875113b6)) (q (w 0x21c04e85a903d2 0x156c557814103c2 0x9cc076888d0326 0x1af435989931bca) (w 0xaec36088fb008e 0x2d0412482cb0086 0x18cc16786d712a2 0x33a2076c0390d1e)))) (q (q (q (w 0x18042ac815d07b2 0x264a097cb6d13a2 0x11c09781718d7a 0x1acc6f280ed0dae) (w 0x9cc0b8412f8e9a 0x1b0447d812f02e3 0x1a3c36b82cb0086 0x23ea097c6330072)) (q (w 0xb2c02186c102e2 0x18cc01c868f0dae 0x208c61d888c8333 0xc2404680970b36) (w 0x10c15d812f0332 0x25445a082490596 0x1a3c31982cf0dae 0x19fc7d6412f8072))) (q (q (w 0x25cc0f4808713c2 0x34cc0f081e70b52 0x11c0c98aaf0282 0x92416580430576) (w 0x18cc16789511682 0xefc07680390d1e 0x1b0447d812f125a 0x3b63598de50dae)) (q (w 0x3eb43a6867f13e1 0x22320ccc3bf0612 0x11c0cc809701da 0x10c15d86c111f6) (w 0x1a3c31980390596 0x4bc49686b31bca 0x2740f340ed8dae 0x3b21a3c141025f)))))) (q (q (q (q (q (w 0x18cc165804302e2 0x1b0447d80390d1e 0x2e2c67440ed8dae 0xc9416e84e309ea) (w 0x25c639863f125a 0x18cc01c82cb0086 0x1b5c411868f01da 0x3d54181836286e7)) (q (w 0x264c13282730306 0xe4443486bd03da 0xaec36088fb12a2 0x10c04b863f0962) (w 0x379436b88230596 0x1a3c07683730d66 0x2ab2132c6330072 0x25cc84d8d4f03f6))) (q (q (w 0x12b4023882304ca 0xe41658043012e 0x1b5c34780ed0c66 0xd440cc892c84cb) (w 0x5c435986731bca 0x41e46748ccb09c6 0xaec36088fb008e 0x10c04b8c73095a)) (q (w 0x3b431980390596 0x66613286d70d1e 0x4e401f8b9906dd 0x24b40c48a4b02ca) (w 0x7dc0fe8e05108e 0x18cc2e2819903d2 0x12c436086d712a2 0x994003868f01da)))) (q (q (q (w 0x42741c8892c8273 0x5960e4895103ea 0x5940b8c1711ea9 0x25cc1ba8f8f0586) (w 0x23ec4a882650272 0x25c0e482bb0d82 0x18cc01c82cb0086 0x5c209cc6d70d1e)) (q (w 0x5944b94171812e 0x5c608a817103ee 0x122424d866d0305 0x211c0b586bd093a) (w 0x29340ca852502e2 0x1b0447d80970272 0xb2c02182cf0576 0xe463984b10c66))) (q (q (w 0x4e636b868f01da 0xc944b98d4f05b9 0x208c496821f010e 0x2a143ad81e103ce) (w 0x5ae0c988470fc2 0x138c6a780bf0ce5 0x11c6938ccb19d2 0x3b401c8c73095a)) (q (w 0x64c0f081e903ce 0x1b5c09c888d0c66 0xc144fd90e2808f 0x24b441183250d66) (w 0x11c4b98b5b0446 0xaec36081e103d2 0x22340b581490326 0x3b431f8c730272))))) (q (q (q (q (w 0xe416782cb0086 0x11e34786d70c66 0x3b60a0813d1499 0x3b40f38087008d) (w 0xb3c09c888d0326 0x1b5c34786330072 0x2d3465682688073 0x982023c2cb02be)) (q (w 0x97439a40ed85da 0x3a7c02b87408273 0x1d944f58b65074e 0x21d20afc0cd0e5e) (w 0x117c418880d03e6 0x2464108881082d7 0x2d944734171926a 0xcec021418390f2))) (q (q (w 0x1c5748d788333 0x5e609d8179001a 0xc320bbcba902ed 0x21a44b9888d02fe) (w 0x2544100820f03ea 0x2e9c270426583d2 0x169c07a84ad1c26 0x7844d3814501e6)) (q (w 0x21c5a786330e76 0x25448338edf02fe 0xb764b181490736 0x26843f28e1f0da5) (w 0xf1429589931fd6 0x157c07a84e30a12 0x176c2ee89a702c6 0xd145d48633172a)))) (q (q (q (w 0x25cc41181650b72 0xb7444681f703e6 0x258c0f48951117e 0x5960668265125a) (w 0x384c46f87531341 0xcfc1a883c51326 0x18cc82289a701ea 0x46c0a4839b169e)) (q (w 0x16dc1cc88c085bb 0x3704187863b0842 0x25cc41182dd12a2 0x21a484e820303fe) (w 0x7a4132892d02ca 0xe40d4416592c6 0x40620b2c16503ff 0x82c5724265870e))) (q (q (w 0xb762568cca8417 0x27ac043816d008d 0xe14128430396ca 0x6547e942518636) (w 0x25b41ba881c8677 0x221c53c81f103da 0x2ecc249436390c6 0x3f4c00a80070982)) (q (w 0x3419d851f0b4e 0x147c19d800d096e 0x58a1b9cce90677 0x6ac2d184ab0a42) (w 0xef410541ab802a 0xe16139807e8417 0xe1e79e89b716c9 0x1bfa001c0cd0005))))))) (q (q (q (q (q (q (w 0x3343804391819a 0xf6606684688733 0x2a3a215c0cd0f01 0x3343c24431819a) (w 0x115e066861888ab 0x2f9a22cc0cd1c95 0x334070445b819a 0x1176066865081c3)) (q (w 0x3d8222fc0cd0e3d 0x3342b94469819a 0xe5e066839688db 0x56a011c0cd0045) (w 0x3342d5415b819a 0xce066803288eb 0x2f214ac0cd0529 0x3341e740bd819a))) (q (q (w 0x20c0e4861c819b 0xf3e0a189ce8107 0x2e12019c5f30065 0x72416144778286) (w 0x55e13881568587 0x1fba065c1430195 0x97402642718ad6 0xde03b8036809b)) (q (w 0x222a03bc1432089 0xa22214c7dd0852 0xf140664479872e 0x11ee2dc84ec819b) (w 0x13b223ec95106e9 0x7e4434892d0b7e 0x223423e882303da 0x24b223ec951030a)))) (q (q (q (w 0x7b40fc886908f6 0x25440c2888d1046 0x11f44a881630546 0x50c0b288fa88f7) (w 0x11ec42381f5125a 0x234665447b911a 0x258c825828888fb 0x258c423811b08ff)) (q (w 0xc646e48a88890b 0x173c09a859307ba 0x258c6908aab0f52 0x12560a188fb0b8a) (w 0x10c09880cb1499 0x21c0468da91e3a 0x50c47d8485092a 0x63c52640cb9326))) (q (q (w 0x36a402181e31aa6 0x2a4224ac087011a 0x2a546a98a4d031e 0x126c52280428937) (w 0x258c065892d092a 0x2912065c993090a 0x2d3c09a4495811a 0x2aac3d485cf0937)) (q (w 0x644526449d8b8a 0x354c0f281e30256 0x34840438dd90086 0x180427980cb093a) (w 0x1ca065c48512c6 0x1eac26b8a4d21ee 0x25440c98aaf0526 0x171424d4073997a))))) (q (q (q (q (w 0x1cc48a86df08f2 0x171445f84db095a 0x125402182130906 0x1214065821d125a) (w 0x2c8a039c96309e6 0x17342d48a9d0f72 0x2aac24e8a630f52 0x120c27980730f1a)) (q (w 0x2d8c6fa407392c6 0x12743d485cd04ca 0x2946908a4d1556 0x1cc04381d90146) (w 0x87449684950086 0x258c27989510196 0x49c5ec4073890a 0x1ce4b18073111a))) (q (q (w 0x279c051c6b50269 0x39fc6908aab0f52 0x13cc05685c5111a 0x23ec0a1892d12c6) (w 0x28c2e740cb80e6 0x28e2e28aab0f52 0x13cc05187051a41 0x32c03988fb12c6)) (q (w 0x23ec086907b0147 0x28c5a741d980e6 0x11fc1448133026a 0x1cc47d80cb03b2) (w 0x1f22039c5c512c6 0xefc61f40a38856 0x4ce10f80da8197 0x9f418584130011)))) (q (q (q (w 0x11220ecc2850c22 0x12ec0ec86bf0ab2 0x766017907b0596 0x18ca149c63d1639) (w 0x12ec14281d9140a 0x10941aa840883b3 0x172a142c17d17de 0x29a451b85531cbe)) (q (w 0x117a165c76b0ee6 0x15c0a780d90036 0xf6c1f0903c8037 0x22340fe892c81b3) (w 0x104e278810887c3 0x10ae52686d701e9 0x11c216aca1d05a9 0x117e23084631952))) (q (q (w 0x11e6241856b1571 0x11fe012840113ed 0x934124846105aa 0x75c0718576890b) (w 0xdf43cc8127222a 0x2ffc396877f08be 0x185c3da437d8906 0x3444a6850909a2)) (q (w 0x330c11182fd044e 0xc64043847121b6 0x1c2c3e88a070612 0x11bc23587c5136a) (w 0xdf4425446b84e6 0x18c40d48a311ed2 0x29cc242864108d6 0x93423082d50976)))))) (q (q (q (q (q (w 0x10ac3d380431d1e 0xc221bec2bb0492 0xaec1be875108be 0x1e9c25d8a7304e6) (w 0x3a3c16a80430856 0xdf61248461049a 0x34840c18127049d 0x6a451841838906)) (q (w 0x298c39687910306 0x11c4184874d0ea2 0x10c53982730f32 0xaec1be8ca91152) (w 0x118416a84bb08c6 0x1e9c747824d0492 0x3ac4fb41838856 0x93e7ed824881d7))) (q (q (w 0x9241278ba508fd 0x93e00a81838306 0x2f7216aca59087d 0x58a1bec3c5022a) (w 0x4034439442b8ca6 0x18e0c4806288bf 0x118650389bb0749 0x176a231c57f21a1)) (q (w 0x21a20bbc26702ee 0x7c4744446b8dae 0x25aa238cf491ac2 0x3c00b447f8952) (w 0x8444b440178012 0x25a2242c9231032 0xf844b94495a186 0x126e75b804287c3)))) (q (q (q (w 0x24aa24ed0c11119 0xd0c021449f9596 0x128631981a88687 0x2d2254c6d907c1) (w 0x2d60f482851862 0x1f5c0f08131107d 0x218405a81930406 0x940f4836b050a)) (q (w 0xa5c1e740b58d1e 0x2d601281e9016a 0x41c46698ccf1cf1 0x7ec0fb881b107e) (w 0x171405a888508fe 0x355439d8adc816b 0xdac39d88b88407 0x415410488610406))) (q (q (w 0x2d449290b9218e 0x7a42e280250d1e 0x946aa83ce816b 0x1f5a101c3ed043a) (w 0xbcc05b8e79008a 0xf74113844f06de 0x2a540a183e50b26 0x1164a08edf043a)) (q (w 0x15a44ad819316e9 0x2432022c0451332 0x874098820318fa 0x1ac3d1895a816f) (w 0x1d6c0f18b75021a 0x2dc54a87d7031e 0x2d4101890d008a 0x1e1c2574045843a))))) (q (q (q (q (w 0xce47fc40038006 0xbbc0328e7905a6 0x6241b28409038a 0x40641148f13084a) (w 0x16a434785b310c2 0x2b644cc40659336 0x2de03a895b0ad2 0x155424180f51315)) (q (w 0x172c3d48a690d1e 0x23cc0938065016a 0x256c02288850286 0x2ca022c0b700ea) (w 0xe8c4c5876317fe 0x94347835b01ea 0x256c08d8999078a 0x50c4798045107e))) (q (q (w 0xe02022cad900ea 0x1963b184e3146e 0x126425f83d91e31 0x2c9c36980ff01fa) (w 0x53c2e785cb1a6e 0x1c6451b87e5029a 0xd6c1d187630eba 0x15e41e280250d1e)) (q (w 0x2de19b804280eb 0x10a07ec2c50085 0xb441d340ff8582 0x2ef20c7c2731ed2) (w 0x1ba416b41c5872e 0xf3479f8c9d0407 0x172c00f80cc852f 0x1d943d4814f074a)))) (q (q (q (w 0x1e9453481750e36 0x7e4b08be3182e 0xa12066c3030085 0x11c021414f842e) (w 0x6c0cf85ca808f 0x1cbc38d87a9029a 0x2ae400f87a514d2 0x6e1e2896117c6)) (q (w 0x6e200fc3030365 0x32c2a9414d94ca 0x32e4e88a4714c6 0x209427980630ffd) (w 0x1c943d4810f0b9e 0x20b44229093003e 0x5d641388470286 0x10c20cfc2470085))) (q (q (w 0x4e20d9cc710f2a 0x2efa10bc1430666 0xe32123c303136e 0xcdc03d42858302) (w 0x90411f830880f7 0x5e0098016847f 0x90640183ad1105 0x73a09cc3350271)) (q (w 0x29b45b242c1824e 0x17941cc87ba858b 0x49c0d48e0e85a3 0xc0e0dc883085df) (w 0xcd627285af0b99 0x1c0c19bc46d08e9 0x3d219cc335078e 0x49c06543818c66))))))))) (q (q (q (q (q (q (q (q (w 0xf1e7b78f4e871b 0xf762f985f517c1 0x208a091c12303a9 0x6140b343e580e6) (w 0x18dc0e68bbc82cf 0x208a0e6c56909e2 0xbbc5a344099f3a 0x41ec4d381cf077e)) (q (w 0x18cc48a83f707e6 0x10c627d8d1487e7 0x2ca236ca6f07cd 0x35fc4c6447f824e) (w 0x11b224cc5690166 0x269c47d83bf05de 0x18cc1f9907b122a 0x27e04f804285df))) (q (q (w 0x138425c805f0005 0x17e09280039a42 0x3be79f80ef13c1 0x383c4898905214e) (w 0x58c312909287e7 0x168c28a8513033a 0x1e6a0cecd330b72 0xd9c13b857708b2)) (q (w 0x1dac3d2875d1d3e 0x214479e816f0046 0xfcc80a819d0192 0x5b42508e0f024e) (w 0x225c480863305de 0x23841c0890b1226 0x373a011d07b0882 0x298c1708e4505c6)))) (q (q (q (w 0x106c374826f13a2 0xf9c86f87290192 0xfcc09389eb1eca 0x110401184a11c1e) (w 0x2404489890b11c2 0x1b6c1c0907b05de 0x2f12011d05b05de 0x383a0b7c569072e)) (q (w 0x7f469a419d8942 0x94c849426f8046 0x9bc07581ef1f82 0x8c0fc81f50392) (w 0x1f4c05e8ad08047 0x416a129c5690fa2 0x25409140238046 0x9be3ea85a48247))) (q (q (w 0x9de2ed90d104cd 0x9da170c2310619 0x11480f42778472 0x2d9c207884e85df) (w 0x36e11b80da861b 0x2eac39486811871 0xf140938b6517be 0x5c19f81da872f)) (q (w 0x7a41ea8cd32152 0xf560f6846a802f 0x9dc148858d04cd 0x17745ca850e8523) (w 0x21442848bfa87e7 0x20bc0f981eb1016 0x112a0f9c90101b6 0x2d44b5441b862e))))) (q (q (q (q (w 0xbbe37082ee816b 0xbec0eb83f51419 0x25aa236c09708b3 0x2cc4cf4045808a) (w 0x12b470984168957 0x383c5a781350f46 0x49c4d0816d0702 0x1b6c36f81a91c1e)) (q (w 0x105e0a18d35039e 0x2d3c47480b320ed 0x31b42998454895f 0x13c424184811afe) (w 0xe044c88983078e 0x2d3c24c8e0f0c62 0x26321e3c3811c1e 0x28f43d483c70956))) (q (q (w 0x1ca4395872514c6 0x6a4707812713d6 0xf1e69a8b4f0702 0x23e4707880702dd) (w 0x23c444988eb0352 0x1b7c5a78417078e 0x5be17783810286 0x41da122c24505a1)) (q (w 0x3b3c3c442d1969e 0x1f941728c790da6 0x199c3f584c3147a 0x13c45f087a114d2) (w 0x15a41b3855504a6 0x22fc70f8abb11d2 0x49c31882d11fa6 0x50c02481ff0206)))) (q (q (q (w 0x94e69a8381169e 0x5bc17786df0db6 0xb461c088e882df 0xb96168827308d9) (w 0xc321e3c6270855 0xc360e48143024e 0xdc4207801b02e9 0x41dc1b38b1f117e)) (q (w 0x2d3c1c081c91576 0x5cc18682ef0db6 0x5bc36f81a91c1e 0xb0200dc143039e) (w 0x5d60d48e0f0286 0x6a47078381095d 0x7443948a630583 0x6e36f801b02ea))) (q (q (w 0x23a40e789c92229 0x10c1c081c90286 0x1b7c1fb83f902ea 0x103e36f8174861b) (w 0x23a44e4827308b1 0x12bc70744178392 0x1ca453183810656 0x6c186840f03a2)) (q (w 0x10cc0ab88468037 0xd04433845115c2 0xbbc36d8b4f0702 0x6c0fb81e902de) (w 0x445416841579a6a 0x49c0e583f707f2 0x6c02481ff0206 0x55c02181431a6a)))))) (q (q (q (q (q (w 0x40c09382e482df 0x34d400d804903fe 0x5bc0ab80430286 0xe941bb84688037) (w 0x15c1398093074e 0x6c31985ec80af 0x55e01c85268127 0x5be5a783810286)) (q (w 0x6a470790a71b49 0x2414560809302de 0x6c5a783811216 0x74402b81d482df) (w 0x94a02bc72f0eca 0x1f945f089dd0dca 0x2cc3d08a6915b6 0xe04485890f0c2e))) (q (q (w 0x40c0938b4f1226 0x18cc0a188e103fe 0x406400d890502de 0x57e705815e82df) (w 0x383c0ea8123010e 0xb043d281a90e5e 0x24140a188e10682 0x6c0b786330126)) (q (w 0xafc000835e8247 0x291c3a18755074e 0xee41e187290df6 0x29846ff8f5505b2) (w 0x10c13990211d5a 0x72404986330246 0xe044858897120e 0x2d3c489814311c2)))) (q (q (q (w 0x1bf2049c6310036 0xe9416c80e306ee 0xc1c50890d3074e 0x1c2c39787650612) (w 0x9cc81080b30f4a 0x5c09386330086 0x7fc081845f02a2 0x225c48381c90126)) (q (w 0x50c47083811216 0x6c5a78913120a 0x49c0ce4017a032 0x2b8200dc14311c2) (w 0x202c484808b0cc6 0x5c11b83752152 0x22e1c0890b1202 0x425c1e281070371))) (q (q (w 0x24e7078913105e 0x6a470784830116 0x23841c0890b042e 0x22e5a789130286) (w 0x44446838375105d 0x22c02182731d5a 0x244c30b801b0c66 0x242c470890f169e)) (q (w 0x5c1c081431202 0x2f8a071c32b0037 0x176c0b6855f06ce 0xe0411885b905c2) (w 0x48e0e4801701d6 0x48e0918173163d 0xfcc2af89a90d4d 0x39fc7dd41518bb6))))) (q (q (q (q (w 0x5442db812d11d2 0x1b6c1c0823706ea 0x28f40e4801701d6 0x383c09181d10e56) (w 0x6c36f817501c6 0xd9c0dc909282a3 0x1ca4531815120ee 0x38c707812303a2)) (q (w 0x1b7c0ba8b4f0702 0x9dc40440e38036 0x120c5338d1d0abe 0x6a44278e0f02e6) (w 0x38c47888f5009e 0xe040e4814301d6 0x6c36f8175002e 0x2541a0815e8037))) (q (q (w 0x2ae402187a5010e 0x425c241906b0aaa 0x2d3c1c0890b105e 0x5340e840959c1e) (w 0x73c70780950246 0x383c83b83672126 0x50c0ba80db0352 0x2d3c00d80170702)) (q (w 0x36200dcfdb0c66 0x223c85483db1706 0x143c2dc84a31796 0x7242ef85db171a) (w 0x984714409583d2 0x36686e8cd32152 0x242c48986170115 0x11ea045cb4f0702)))) (q (q (q (w 0x95c19d808b0db6 0x2e3c1c781db196e 0x255475a833f1db6 0x85c5a781c906ea) (w 0x6c0f481ff0c66 0x428a045c381002e 0x190206cc5b901b2 0x12c42ee84ef14a2)) (q (w 0x2f2c0c285b70d4e 0x18cc045809501b2 0x7fc5a781c9042e 0xe0400b801b03d2) (w 0x105c30b80928117 0x23a47e9907706ce 0x40c09382e102da 0x7fc5a781430092))) (q (q (w 0x24e1c080170036 0x24c58f81eb2125 0x105c1eb40938036 0x176c0b68fd30abe) (w 0x40c09385b905c2 0x7a40ff81430092 0x24c1ba83810036 0xeb44054095802e)) (q (w 0x445456940d99216 0x217a071c3f707f2 0x43a4139812383da 0xd8c06c80e308b2) (w 0x24c1ba8d1f012a 0x5c0e4808b0086 0x7fc08181270702 0x22e0a1801b0092))))))) (q (q (q (q (q (q (w 0x7cc36d81652125 0x6c024801701b6 0x724075808b0286 0xcfc03b4017802e) (w 0x2a1a00dc3750522 0xfcc2af84c70ff6 0x22e0a185db0bba 0x2cf200bc0172031)) (q (w 0x13c45e8848307ba 0x42ca049c5670ac2 0x28464a4095965a 0xd446ba807681b3) (w 0x1a4203bc73b192e 0x38e0068191096a 0x50c1a08d8708a5 0x2b84076845081d7))) (q (q (w 0x372a076c34101d6 0x6441c9414d802e 0x1d941c241518d12 0x22fc05e415f8f4a) (w 0x30a460287a90dca 0x6a47078569185a 0x3f4c47484f10c2e 0x2d3c69a863320ee)) (q (w 0x2ef205ec63301ea 0x2fc484984e30236 0x3efc7e0416f82aa 0x1de03b8d750f52) (w 0x2ce20a8c4b502a1 0x6e203bcd5500ee 0x424c0b9c38514be 0x3b4021815100ee)))) (q (q (q (w 0x41dc1b3856902de 0x89c07a814d11d2 0x18cc05e81a91c1e 0x5c80840779a6a) (w 0x2d0c1e78024802f 0x5e03b8017017b 0x1de2198c5f2079 0x5e0a18017039d)) (q (w 0x2c00881831289 0xbbc00b8151802a 0x71200bc0171202 0x46c144416f8906) (w 0x377c47490931f82 0x87431981a91c1e 0x2d3c00b814d0442 0x46c03a40178702))) (q (q (w 0x5e00b8d3482eb 0xd846aa8d531ee9 0x6e42b786c6833b 0x6747e0909309ea) (w 0x6e1128fd30036 0x1bdc7e083752125 0x10c13981c5875a 0xd9c30b801b8036)) (q (w 0x383c47490771fa6 0x18cc0a681a900aa 0xf3c2e841c9802e 0x544fb8a571806) (w 0x18cc0e4846508de 0x72600b814d044a 0x40620e5c33f0085 0xa7a0e4cb4f0392))))) (q (q (q (q (w 0x29480981a30a8e 0xa9c57b83150502 0x114c228850302f6 0x3b410b82cd0646) (w 0xb6c0a1834101d6 0xd9c0b941a3844a 0x6a406d8e0f2126 0x68c021863320ee)) (q (w 0x5c0a681a391d2 0x2d3c7ed90190392 0x29605280428393 0x10a0edc3110085) (w 0xd0402141eb867a 0x7ce18082d283db 0x10a10bc30106a5 0x28402142318592))) (q (q (w 0x2ae18080aa8143 0x10a129c3330085 0x33f402142819546 0xa462e380428513) (w 0x10a0ddc1bb0085 0x337c02141bf837e 0xb066a98042853f 0x10a0efc1df0085)) (q (w 0x35cc02142c99972 0xb4e735804285a3 0x307216dce590085 0x9f402142e18602) (w 0xb96180838884fb 0x10a177cbd30085 0x61c021430d90ce 0xc4675a8042830f)))) (q (q (q (w 0x196218ac3011179 0x3c14021432b8602 0x9a613480428667 0x10a19dccbb0085) (w 0xab4021427584ea 0xbd617a8042855b 0x10a19ec3011169 0xc04147433f91aa)) (q (w 0x476180811c851f 0x10a1a0c54b0085 0x26c402143539562 0xc2e185804286c3) (w 0x10a1bbcafd0085 0x22402143498692 0xa3614680428113 0x10a1c4cbeb0085))) (q (q (w 0x153c021438f997e 0xf0e22480428727 0x10a1e7cf6d0085 0x35c021436986d2) (w 0x1be037804281af 0x2a20d0c1a10085 0x119c02140a98602 0xf7687b804287af)) (q (w 0x10a0a9c1530085 0xb34021407b80f6 0xde01b8042859b 0x10a062c0c50085) (w 0xfa4021435986b2 0x6b60d6804287d3 0x10a0bcc30102f1 0x76402143019cce)))))) (q (q (q (q (q (w 0x91e123804283b3 0x10a075c0eb0085 0x4e402140d981b2 0x3b607680428273) (w 0x93a021c19d0085 0x40a0cec00b0022 0x16a43f5410383fe 0x6340f085a3021a)) (q (w 0xd40f2424f8a3e 0x36405081511eea 0x35d47ec4035851a 0xa360f48c311aaa) (w 0x41dc7e9827b2125 0x30c401a8273051a 0x53400b810303d2 0x424c1068fc0806b))) (q (q (w 0x7a40a880431a6a 0x3f4c1d68fc084f7 0x5c081803504f6 0x60a01ac8e9029a) (w 0x18f40f085a701e6 0x364598817f0e76 0x1144153815915ee 0xb3407580ed08a6)) (q (w 0x3660a181ed061a 0x5fc12b825900ed 0x7940f0809d031a 0xd445708c31015a) (w 0x15542b48d3480ef 0x1d8c5ff836720ee 0xecc03b810d074a 0x40c0f4835119ba)))) (q (q (q (w 0x2ce203bc14d002e 0x424c58f81550e76 0x8342798207049e 0xd9c83b8fc10ad2) (w 0x169a056c10303d2 0x12d40c8809509de 0x9cc03b8d35015a 0x50c0a8852701b2)) (q (w 0x53400b81ff03d2 0x2f45a788e9006a 0xe0400b81e9029a 0x78445881e2802f) (w 0x73a01ac1ff03d2 0x6a00bc0170286 0xd9c83b861700aa 0x53400b8fd311d2))) (q (q (w 0x5c0d181c90206 0x3f6c5a78381029a 0x5e0a181cf2032 0x172408180c301c1) (w 0x2aac5348a371afe 0x185c36987e50fda 0x5c0118dca8037 0x307c0d490a68047)) (q (w 0x5c1cd844111fa 0x31414440779226 0x69c1608d55015b 0x2f60f48017041e) (w 0x1dc50383f513dd 0x1dac4ed832704e6 0xefc05840779416 0x3b5405640b18ad2))))) (q (q (q (q (w 0x69c1c482c11fca 0x416a056c1e9041e 0x86c02140c3802e 0x278c21890931f82) (w 0x3f6c47480770c2e 0xefc3198d351fa6 0x2f203bc0230186 0x3f6c47480b1059a)) (q (w 0x40c0618d351fa6 0x41dc011839b00ee 0x7484c80ee80ef 0x245425083bf0736) (w 0xbf433840b18186 0x34c0678615042a 0xe3c135892113e6 0x3f0427183430142))) (q (q (w 0x4d40398e1302de 0x18cc16684a1003a 0x2f636d88bf11d2 0x1dac29c8a690365) (w 0xefc79e8c7b175e 0x8540c58fac818b 0x31406483ef07e2 0x5bc7e084e509d6)) (q (w 0x7409a80731c26 0x22fc05e82730942 0x2aec47480b10db6 0x8c1cd80170c66) (w 0x34d406183bf00ee 0x67424d817080e7 0x2c82056c2cd015a 0x2bb452680b18a3e)))) (q (q (q (w 0x286c1d2835b021a 0x146a05ec17f077e 0x1794090853118ca 0x3da42aa85510da2) (w 0x1d744fc8bff0fca 0x2262062c7610ec6 0x43436d8aed0162 0x286c1d280bd06b6)) (q (w 0x5fc0ee8367018a 0x23a458f8fc104e6 0x83c0d380ad0c66 0x30c1df82090422) (w 0x5c318839b0ad2 0x40c0f480770046 0x1ce83b8d3500e6 0xc0a03bc21f0085))) (q (q (w 0x15bc08340ad9ada 0x91473240b18372 0x8402c80df121e 0x1a2c18383a507ea) (w 0x1d744ed8273140e 0xefc21f876b136a 0x16624180b08043 0x164058c1a90039)) (q (w 0x3f4c03b86172126 0xefc7ed86330736 0x180c0dc40778186 0x1dac3ae8a6900fe) (w 0x3242b78f3d1836 0x6a402a9093003a 0xe6c00b80770266 0x30c1df8fdb0c66)))))))) (q (q (q (q (q (q (w 0x3f4c193802080ef 0x2c2010c0c30c66 0x3cf43b5875d00fe 0x4cc02a90930192) (w 0x30c03b82730042 0x5c3198fdb11d2 0x8c03986310736 0x185c02c9092802f)) (q (w 0x30c7e98043077e 0x40c0f48fdb11d2 0x342010c023002e 0x21428483430142) (w 0x4cc5c7805500f2 0xc3416681ff03d2 0xe6c0108fdb0186 0x8600b802300e6))) (q (q (w 0x3f4c13986170389 0x40c0398fdb11d2 0x2062010c021002e 0xc6419283230a12) (w 0x80458f4043927a 0x30c09980552126 0x8c00b80211fb6 0x5e5a7907700e6)) (q (w 0x19d2010c5610065 0x8e14583a1078e 0x54c1608ed51499 0x81441140598426) (w 0x46c065407390d2 0x1e610d8d1680ef 0x208a00bc381002d 0x223424e81f9068a)))) (q (q (q (w 0x21a203fc1e912a2 0x218202cc3e100b2 0xc8a058c81b040a 0x406205ec5090686) (w 0xb8c5734017802e 0x5e00b81ce8187 0x27d2064c9f51979 0x2f3c39d85a500d6)) (q (w 0x34610c85b902fe 0x200a00bd07b002d 0x99c2ed40d38056 0xa6a06cc2232206) (w 0x3642c3858d04ce 0x34e68f80d281b3 0xcda075c2350705 0x3ec45440ed866a))) (q (q (w 0x398c68290cc820f 0x4860f490810886 0x24ac48e810f1259 0x54e1f28992829b) (w 0xf0a0acc3ed002d 0x18d20b7c0170ab2 0x9fc1c984fd096a 0x31146f581db05a6)) (q (w 0xf0c7af80fd0b1e 0x22ec3d74171802e 0x433c0c48319200e 0x248c0298617008e) (w 0x5c4493892b123a 0x5fe00b8f5f02de 0x221c3ef824712b9 0x5c21b88f50352))))) (q (q (q (q (w 0x6a4123801c8307 0x10dc475887d1502 0x1bac47d418d802e 0x19845cd8bd1019a) (w 0x1c944da8adb146e 0x6343b587710ee6 0xc64803843d0306 0x102c20683610312)) (q (w 0x6a4280801d080a 0x3d7c0b783c30bc6 0x33600b817f086e 0x186a0bfc19f0739) (w 0xc640bf896909e2 0x3c440ed84ad010e 0xcfc0d686490c96 0x3341ce8f5f0ab2))) (q (q (w 0x33606684bb002e 0x336066816f044d 0x12da0b7c357002d 0x32b420582910296) (w 0xd9400b417f802e 0x6462108016831b 0x5a0cec2c7002d 0x3d7c00b41a3859e)) (q (w 0x6ce2608016834f 0x5a0cbc197002d 0x62400b4195832a 0x64e0c980168313) (w 0x5a0e2c401002d 0x5f400b41c987fa 0x73e212801682fb 0x5a0c0c181002d)))) (q (q (q (w 0x101c00b41dd880a 0x7e6205801683cb 0xd7a100c159057d 0x3fc00b420582b2) (w 0x81e118801681ff 0x5a104c423002d 0xfec00b420d86d6 0x8661ff80168423)) (q (w 0x5a118c1591129 0x2ed400b424f973a 0x9ee2c0801684b3 0x5a146cc4b002d) (w 0xa0400b429b91a6 0xa9e5a580168503 0x5a15fc3df002d 0x305400b42c19a1e))) (q (q (w 0xa461488016858f 0x5a167c9af002d 0x3c4400b42fd99da 0xc1e7b580168607) (w 0x5a186caff002d 0x8ac00b43239ae2 0xcd672a80168457 0x5a19bce51002d)) (q (w 0xb4c00b42d185a2 0x3960ac80e485a7 0x5a16dc2db002d 0x3ae400b4357a14a) (w 0xd9627c801686bf 0x5a172c2e5002d 0x3e9400b43679b1a 0xe067a6801686d7)))))) (q (q (q (q (q (w 0x5a1c1d041002d 0x53c00b43899d8e 0xc5618a8016829f 0x5a195c32b002d) (w 0x19bc00b438fa10e 0xb9e17380168737 0x5a1d0c621002d 0x165c00b433b8676)) (q (w 0xf7e27e8016878f 0x5a1f2cb23002d 0xab400b427584ea 0xebe1d78016855b) (w 0x5a15ac2b5002d 0x370400b43ed955e 0xfc6525801687df 0x5a17ac2f5002d))) (q (q (w 0x14a400b433d867a 0xcfe19f801687e7 0x5a1faca21002d 0x38ec00b43f78c3e) (w 0x3f607e801687f3 0x5a1b6c36d002d 0x32a400b43fb98c6 0xd4e1a9801687fb)) (q (w 0x5a1b0c361002d 0x1a3400b430b8616 0x10060ac86fc87ff 0x5a202cf8d002d) (w 0xc3c00b44079762 0x1b60ac806c861f 0x5a205c493002d 0xc7c00b440f9616)))) (q (q (q (w 0x105e34a8016863f 0x5a08cc119002d 0x163c00b442189be 0xe4e1c980168847) (w 0x5a1e1c3c3002d 0xf3c00b44259e26 0xda61b48016879f 0x5a06bc0d7002d)) (q (w 0x32b400b41a18342 0x10c66a880168857 0x5a1eec3dd002d 0x1f400b407b80f6) (w 0x416082801680fb 0x5a01bc037002d 0xeec00b40c7818e 0x2e605c80168777))) (q (q (w 0xfa21acc359002d 0x6b400b43e982b2 0x10ce83f8016835b 0x5a142c285002d) (w 0x7c00b4047808e 0x91e1238016803f 0x15a00bc063002d 0x334347405782b2)) (q (w 0x6cc28f840a80c7 0x43c427415987ba 0x24b221fc8f911f6 0x2f8a220c6d9077e) (w 0x3cec20a8569039a 0x327c4ca8f771cc2 0x33403181a9003a 0x6a031c063044e))))) (q (q (w 0x222c84887dd0ad2 0x6e443886b1106 0xddc108841b108d 0x9436c8fcb02ca) (w 0x1240f48265081e 0x81c07f80cd016a 0x33405a84a900c6 0x1b6480d41cd80c6)) (q (w 0x162108c0b502de 0x7bc27b819b0db2 0x33405a81cd0422 0x16606683a900c6) (w 0x15a444584b31321 0x18e00e8a8714fa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,55497419014480169582861145540393025542),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,106113409359986),(13,41210936217147721686862669113056747550),(14,14362787926),(15,86446866464004035779485718),(16,33853797202363193859080249),(17,75264524660116667814510737),(18,1917106),(19,8670834484396086411328),(21,4169432573505733533710),(25,4132543599405718667321),(26,6715330999843625779233),(27,9150625486642531426350),(28,1761395),(29,995394484165582994),(30,14429650968),(33,596756620471936598868056481839),(34,128657894416490),(35,129202952192046),(36,12214255649),(37,1013428676434567313),(38,4300385880692871854405510078103697),(39,123707273224246),(40,557135888315051691075982991500),(41,1058451475145834560),(42,123708078547101),(43,1072090532207275337998464704534),(44,8855473106453202714670),(45,9150666050926625734753),(46,517519691585273118271856623762),(47,454634856566621549222798522286246581125134),(49,6937198172229856566662895749570642),(50,11474816119501614219289),(51,869296444452053131),(54,849264348114804446112893894681),(55,72846525437937515333238830),(56,87421711753366),(57,702640715029028897),(58,4746383458970722347661785047441430),(59,1042382087327481035551121268761),(60,64684246689392452439253131),(61,1085493966248714286),(62,15101214877),(63,75263934170621833619447841),(64,1008911880117485601),(65,1008893188419813409),(68,1085496718316118062),(69,56829365167630458233604423643787558999),(71,51512615428902368443526764086327394335),(73,61151628041264717849776158832480411680),(74,1058470167984726155),(77,14429978688),(79,79724190687278),(80,87420906364974),(81,1625854446699905096),(82,87420772081710),(84,557137702330929875830688579631),(85,711647365468045359),(86,6937153601551558143637048504352823),(87,72846488553457116522037415),(88,8633778867209891225633),(89,12618117938603604238358),(91,132503030833198),(92,7084265876919166050368),(93,129206173646957),(94,8892344060107528740910),(97,596755108171108093991903690785),(98,423331371335540864638721484560500032725039),(99,8523359626942741372974),(100,48060446695476384140148783),(101,1042382087327481035551121268758),(104,1013397337870041135),(105,391232577913118867024146456606),(107,129202750808110),(108,1121520015293800593),(109,1085491218275115161),(112,6937411062853300203674309803769890),(113,1058463570847686771),(114,4206235996806088712202),(116,534854176828936409132123234440),(117,8892344040315849678878),(118,123323420671525002856890393),(119,2535600811265664009480567834206240),(122,1892466),(123,990911229396074611),(125,1035928528602734689),(126,106665581322286),(127,11611234350),(128,67706930159792552986853409),(129,704545),(130,14429708334),(131,69521499593425204844478585),(132,7748069404104479465486),(133,1020135437826175645975857856537),(135,106390084357094681826557981),(136,54103894787536067051593742),(140,132504104444049),(142,1080969475833339951),(144,4543735175507282780123184111296545),(145,8486204891525571403793),(150,8301971694054998024345),(151,716157013214765191),(153,1085491218274836633),(154,1117015867252506713),(156,8671005642624953622574),(161,1581239),(165,950359589014364275),(166,871584749322729904521200533533),(167,12953313437),(168,1925315),(169,8486466123399810523168),(170,1085473624411078809),(171,136354878374003),(172,559607536968723297195954946094),(173,1072086299564922611997169942559),(174,132506319429747),(175,103669853607938883508887577),(177,116561924391106),(178,68173412179993),(179,557134680053386916845965181064),(181,864778000075456545),(183,12953403549),(184,8855495607958597681198),(185,36573806464473370882072601),(186,4746383458970722491789617708376089),(187,68010010354101177239732369),(188,824246153520504879),(189,1085491219483205826),(190,10671595675),(191,8633895975097075654702),(192,10537361555),(193,41210936229524098879525560265788997664),(194,1013429226861772953),(195,8892037792791872495662),(196,1286299),(197,87971601817615),(198,12148170866),(199,7261870236191087639692204715663382),(200,12953559221),(201,1302683),(202,1269907),(203,1269899),(204,97318121644078),(206,15772000427),(207,1058409141934809134),(208,1058472915756965934),(209,15771984011),(210,1116998272919207993),(211,15771983918),(212,1761394),(213,71032288009629259174928499),(214,1058470169528295470),(215,116560246309013),(216,72846451641939178571522217),(217,873796743262683250),(219,98968060395688),(220,12618117929805699014681),(221,58640023505268317957013550),(223,869293696008380462),(224,1013426478418247825),(225,299616250293804031866558930976),(226,12013887643),(227,8892375602350840627376),(228,12685041819),(229,106114751537198),(231,12953559197),(236,129204898291758),(237,96768433111086),(238,12617924778),(239,869293696008437806),(242,12617924762),(245,132503030800430),(246,132504104607790),(247,105563720744993),(249,1053936882281431087),(252,11946770586),(255,215),(256,1342130966025822218),(257,309521583406471140555536924704),(258,1378164161628233746),(259,11476754478),(260,12953559213),(261,11806208971389616201745),(262,12013690994),(267,7084346956007787855919),(268,12684976283),(275,2039922),(277,100617327837352),(280,55012028466725677159202870),(286,9187491972985744785565),(287,166029410197518),(288,569500175954320952124688949278),(289,247723820377620494),(290,4206335084793312657414),(291,581858114999034308788169736223),(292,873792345753075846),(293,873796743799586950),(294,124804368777350),(295,123705729687699),(296,19442231328228242143259605249863049250),(297,106114751766574),(298,594280740356571452454466150447),(299,873791246241448070),(300,1058470721096138911),(301,873797843311214726),(304,98967590625448),(306,15705063571),(307,123709890822338),(308,810742502202130478),(310,86743637538542289527496718),(311,1080993118353440922),(312,3800466176179932749849),(314,1058470168857100334),(315,1013428676434862225),(316,5030631862445970836595770831593519),(317,1058446528081911922),(318,1085468126920122414),(319,92919940833326),(320,129758144315438),(321,824256599686324359),(322,12147990675),(323,8855256894083166822423),(324,7157994304219489812526),(325,1085484072456175761),(326,132504104575136),(327,1035927981061693487),(328,819739803905843246),(329,614091105937186054678360162475),(330,1072086299564918101250582765585),(331,309521583406453126157295681561),(332,4868347812305910135883642096189487),(333,129205569691802),(334,596758131592515842923497349264),(335,1040428282355720238),(336,20106906153538239719257918478580187158),(337,123708548259985),(339,14765670547),(341,83566574952471),(342,98966717947950),(343,4612231018311381049395),(344,869298094256513184),(346,100616723824797),(347,70427603630808318149271692),(351,93468824330354),(352,1080993118353178778),(353,819738698756382743),(354,26296202859673312393682958),(355,14094516363),(356,1085460978416599086),(357,97021979058146242017361942),(358,8671005642624014049326),(359,12617859231),(360,1022418831782789166),(361,873795096142897198),(362,36574286084320138245832736),(363,36574286124867380379582496),(365,1058437181629063214),(366,7489814991473813487630),(367,91277921235013572783104045),(368,1053936882281472047),(369,1085491218274820249),(370,57128497300358411217584175),(371,87421711728785),(372,1589827299216908310),(373,7084369466306188484638),(375,129207784005678),(376,70730462473187559621140594),(378,8892389096106017161262),(379,12214755382),(380,72846082621489861283414185),(381,16624574865262352122691598),(382,873801692541608090),(383,299615645498780756036223762457),(384,1040437628204556334),(385,129203757498414),(387,95118091730990),(389,8892154900677513232430),(390,12416622746),(391,1013430875458117791),(392,869298092914122798),(393,63170174495986965851406367),(394,1053940179675463727),(395,869296444452053127),(399,123708078555293),(401,12416622762),(405,70729318477786623937232943),(406,136905037275306),(407,72846451646454874437771458),(408,37783101264002722077868049),(409,8597218666330316947502),(410,15772303499),(411,1008912432087941150),(412,479138343840596636246881671159805177495577),(413,129205233991726),(414,1053945678844493871),(415,129758144512046),(416,1085494515199189038),(417,132503030603822),(418,9187491965286881665169),(419,968361341395017863),(420,1085466478256726062),(425,100615985356846),(426,869298094189404320),(427,1116998823144915064),(428,1085496166010060846),(431,106114483224721),(432,873802243371130926),(433,8855310940580183146529),(434,117657341878387),(435,87421443268753),(436,873795094465069102),(437,7158183477944901517446),(438,8670789457197181001843),(439,819754100241612915),(440,1008923972597653593),(441,16107331696),(442,123708078497937),(443,8633945520192078839854),(444,16624574865262902214049809),(445,2271889873847502041422045460684834),(446,36572035410388216220696601),(447,819742553758736438),(448,864790096448290970),(449,1080951332146298992),(450,93696215596118192817561625),(451,299607786041985620508739362830),(452,873801692541608093),(454,1042382087327481035551121268767),(455,129207784521867),(456,1823976541990764550),(457,71031549932690281230909486),(459,2454456314850465771467085281697806),(460,1841990940500246534),(461,100616723710066),(462,16107626608),(463,1053940729431277682),(464,846776797584769139),(468,1917111),(469,7158160953350030549130),(470,4169428079252425007121),(471,100616723710103),(477,129207381893277),(481,131957167767598),(483,129204562944139),(487,8670834500340414627886),(488,74962293200719305290121384),(489,6752323580377926148246),(490,702624766003240977),(491,1085496714423746606),(492,1805998431794724936),(494,873792345753042990),(495,129204562903086),(496,1008911880251473953),(498,14765670559),(499,19647258430245742634549270),(500,869292045465141278),(501,6530359094367559606298),(502,14765605023),(503,106665245671583),(504,106114818744474),(505,16442933362),(506,129203958825006),(507,15704678447),(508,12617703571),(509,14765711507),(510,14094516383),(511,819748601005752435),(512,282280554021248159845097685010),(513,8301908637060728848417),(514,132506923581613),(515,12617924767),(516,43525904591423894540599328),(517,1017928976453288050),(519,1917109),(520,128658296512614),(521,7748141471044366229518),(522,128658296201287),(523,134156190376050),(524,19647258389713345988214801),(527,34154552733070276230897686),(528,106115020046450),(529,106115020177522),(530,12953469085),(531,511804786755282129721090455014657052999714),(532,41210611604507597074156980532410581022),(533,12148097178),(534,1013428677374115997),(535,1121528812326428718),(536,11946770591),(537,873798945037435014),(540,888878731603387024313852297264),(543,871584747773041278242114682912),(544,864757656089731127),(545,1008911879848075288),(546,8486367044206531452959),(555,299613227610234533879222730786),(557,14942425704640249831496),(558,37480722275694266527842348),(560,255032575083620988169172074518),(561,1013428127148810385),(565,10469924892),(568,67706487500997274711064609),(570,123323420671525002857349152),(571,9150454358654194024600),(572,31133418915257762749554702),(573,1013422076948611105),(574,29319698112940385641955345),(575,103367622153040725920899103),(576,436896997509955606),(578,8486511185785705512993),(579,117661167575174),(580,126457260597382),(582,136902151151776),(583,31133049957870934872547345),(584,9150449851753615007760),(586,8486511185786645037089),(590,864778000343728161),(591,9150449838560012861473),(603,128656954572938),(605,1499250),(606,1099002567986659442),(612,14094540954),(613,129207784546474),(620,1080969473349263407),(627,124808731189362),(631,15235440754),(635,1008911880251703329),(640,15235178610),(649,14295916658),(652,8892393607402762928297),(653,1522279351851835410),(655,14161174642),(657,14161436786),(659,1117019165787865203),(667,1116992773347090489),(674,136355885293748),(684,15436898419),(698,1585333595798052896),(705,3481903),(714,886440030384621484789832400926),(726,1058469621853167731),(754,194621209395299),(756,31133049921837739807072278),(777,1916979),(790,1117024664621465800),(796,1058470171608981619),(813,131957301805228),(816,886440030384621453999480692766),(829,100616522227758),(837,36572404367797585294180384),(839,1917043),(840,963881381267652723),(850,1053965470992179231),(851,129207717478605),(854,136355885252788),(868,1098993769745629283),(891,4464580488031405129753),(897,15089887040847405711394),(901,3547439),(905,2398324455051618361358),(914,3383583),(918,3514655),(919,3547423),(920,16624574905798597462450198),(921,14647165183078376472610),(924,96718677764131256539545629),(926,86871284777103),(927,1540287703315832914),(931,4464630027627306311705),(933,10551974489564368805902),(935,34154552733070276633559054),(939,9150593972440189042721),(942,3383607),(947,2398346971400487747601),(954,3547457),(956,26297162157928485549760526),(957,1008911880251637793),(961,1008892088303976481),(965,1080969475833340048),(968,3514703),(977,61056435924611024069853206),(979,1035908187906162790),(981,1008918480274292890),(986,1080944184179867760),(987,1008911880117420065),(992,31435871731103500308176927),(999,1116972981198831736),(1006,9150449851754554531870),(1009,15705358563),(1016,2040035),(1018,136355885326525),(1027,1080963972637270070),(1068,569510452266649154075951882262),(1078,132506923581645),(1105,1080969472007086127),(1106,12323433926726932578318),(1108,1008886590141939808),(1110,131956428898385),(1120,98967590600828),(1126,12885844032),(1128,132506721067057),(1134,6308998163284021731350),(1153,1080950779504091151),(1193,819734300642762767),(1211,1035926881885814886),(1226,16108044400),(1242,3383655),(1246,31435871654537908059422734),(1247,9150621011629736509529),(1248,69518842983037269615321177),(1250,106394622792095407274688544),(1253,2941215),(1254,19647110820264355939172366),(1256,3449209),(1257,13023964330318157512736),(1261,3383599),(1269,10551929453568162258970),(1274,648596970684858415),(1276,3481959),(1277,2629935),(1281,123709354016928),(1285,11806425149669892284448),(1288,1288055334031802390),(1293,11437526296992653131814),(1295,14508844018487257410519054),(1297,36574175471417937675730958),(1298,864778550032515136),(1307,3514721),(1308,26297162157928486757777430),(1309,1445708812874547232),(1310,3481935),(1313,2951812344557387202574),(1315,3449143),(1319,4665429632826924035383116312084502),(1325,2629943),(1326,19647073926779507122053142),(1328,16926990828142991851642902),(1329,3449175),(1330,2810143),(1332,3383639),(1337,819735405792378934),(1342,9150593984536427307062),(1344,9150593972441799458873),(1347,103371643899066700337438802),(1349,103371643899063401802555474),(1363,19647258394225192422604814),(1364,34155733468816078933450784),(1365,3383631),(1369,1035913683047817277),(1374,136355885252797),(1378,1053928081825734717),(1380,19647110820264355939139598),(1383,14508844000472858901004302),(1386,1008893188419747873),(1388,2040042),(1389,3481969),(1391,869298093518168209),(1392,106115020226720),(1394,11806208971939372072977),(1400,1116998273120780461),(1412,13208332681418425950255),(1415,9150639008432972570679),(1419,19647258394225192691040270),(1421,54408192786752015330115617),(1427,13872496542762075086873),(1432,8892393616199057277072),(1433,129207784038539),(1442,279794095952431733781381193750),(1449,8486213928416270622745),(1451,1085497268072218825),(1452,8560329705973257412745),(1453,1013416029702013078),(1454,87421711753358),(1456,123617277192009961460531234),(1458,10551929453568162258958),(1459,963870386419859479),(1462,3449191),(1464,1013396787845799966),(1465,118208171499662),(1467,129207784521771),(1472,36574175471421786637598734),(1476,4665404862538723675837768451358734),(1479,9150598488137598763160),(1483,1013397337668722827),(1485,1657386792527863856),(1487,12986944727638752886809),(1488,65289705903537476936605844),(1493,16926990841650492131688462),(1494,11806479192865420607517),(1495,36574286084320138514333728),(1501,4169401060405654667278),(1507,29319698112917294823981070),(1509,711654513233231905),(1514,74961887183172657987985472),(1515,3579064711052293357600),(1519,26599578134303431016497166),(1530,869291496448458889),(1532,129206173646947),(1533,123709018054801),(1534,1013416031648391321),(1535,3514711),(1536,15705047104),(1551,299615645461891771489036132384),(1554,4169297444625050714129),(1557,1013410532143874201),(1558,12987052816778589241376),(1560,87971601719435),(1566,127243907144476693860114454),(1570,124806650757288),(1577,34155991687204313848217632),(1580,931039717331005828323848421448),(1581,11806353092076122865689),(1583,1085473625686147217),(1587,1085495067505336465),(1593,15906463915),(1594,824246703410593939),(1595,1085473625417654417),(1603,1544765462204956694),(1611,106394622413788640529014816),(1615,15704965174),(1619,122105197422654854925770786),(1623,819754099772031030),(1639,106114214731921),(1640,869298094323531929),(1645,4564077006535383658608659358941318),(1646,869295894964723857),(1650,869296444452053046),(1652,16107069552),(1657,864795044317855900),(1659,873796744135131270),(1660,118208238706835),(1664,131957301944492),(1672,116009148244110),(1675,963870386017198219),(1677,8486511180284925698087),(1678,4169279430226541232145),(1679,86871082655759),(1680,1504258906229702670),(1685,31133086873864435977625614),(1689,129207717437594),(1694,26296202859679909463449614),(1696,864777994169081871),(1703,79173159493713),(1706,87971601784979),(1711,1035914781552861214),(1718,1035945574924869696),(1722,87421443252359),(1727,1585329197751664672),(1728,123159598211216),(1733,255041944258723001544604901393),(1737,1053960520640651402),(1747,435806883542358030672054009992),(1764,31133049948863736691679246),(1768,9150548930945954291766),(1769,74959009283906837427200087),(1771,1117015863091470423),(1772,12322888965331752443921),(1774,13208337187767973240879),(1775,1117015867252736089),(1778,16643981427),(1781,106114751733806),(1782,127004197142558),(1791,1288055334098952214),(1795,13023865240132715405329),(1801,126452159406151),(1805,93469629595694),(1807,1117019159747502185),(1810,824246703410593945),(1812,1080993118353195178),(1837,57128054056024804384047118),(1840,15704768542),(1844,15503441950),(1848,1013416031379914905),(1850,19647258430254539801411598),(1860,1008905284121591904),(1861,963870386016215063),(1862,1008893188151312417),(1866,9150620988537844391975),(1869,1504242962169978911),(1870,12322888959833321889823),(1871,11437373169657520111647),(1874,1008893184392421391),(1876,11806425149670160719904),(1878,1771099121151472033814),(1880,2398328957001978265617),(1881,8486213926217247629345),(1887,1013416029702013070),(1907,132506923409578),(1939,129206173704365),(1948,1360122824748253201),(1949,16644915320),(1951,37783396393906147640672288),(1961,19647110820272602343530518),(1962,14206428078128464511811598),(1963,15704653840),(1969,7158129427602614665262),(1970,26296202859679909463449626),(1972,13208332681419566800943),(1975,12987052816778924843040),(1978,8855495607955443761286),(1979,15705309280),(1981,10604142622),(1984,26296534923593984359268377),(1985,6715299469142836846608),(1988,819741997224288271),(1989,15704719384),(1991,10201489432),(1995,98967590600819),(2001,1080969470195408960),(2004,34155733486830477442932768),(2010,15033327712),(2021,128652659474566),(2035,12322888965331752198158),(2038,113643491624268673533354039),(2040,107295856132375647535620130),(2049,31133049948863735617806350),(2051,1008911880251736097),(2061,1008893188419584033),(2069,237499880914958),(2070,1058457524204880006),(2074,1080990361923018823),(2083,1116978477548707933),(2085,963853891463290969),(2089,869295894964707473),(2091,9150666047630171045977),(2098,100613636153415),(2101,31133086873872682381991961),(2108,34155733468821026131673119),(2112,1008911879848984609),(2113,14362239062),(2114,12618117929806504124441),(2128,34155733468828174500757526),(2134,1013397337601589383),(2136,326709291443578763060133405436107263696928),(2149,3579082722150455705617),(2151,96768432914478),(2155,869281048066981904),(2157,5387097863744825712655),(2159,16926990787607296603275286),(2161,96723215973969593341706272),(2162,1121502421430042769),(2164,8486322008206566809616),(2170,10551785333982039891993),(2173,8486213898726973644817),(2175,8855473083357954695207),(2178,72542633375177580191539238),(2183,31131906138136776894832665),(2192,31131869213123432084135958),(2199,14508844018487257410486289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576202 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3a05ac1a70049 0x7141cf80cd834e 0x2d60d38207016a 0x10d40de81b501a9) (w 0xbd41e741bd98ce 0x6f414580c10b76 0x4c15381db0552 0x10ac39e80f90692)) (q (w 0x3e6023833b07fe 0x10f447189eb10e9 0x24720dec7750e5e 0x23ac43e8a81048e) (w 0x740de87b3192e 0xc640f683430352 0x10340b6818906c2 0xe3a0e6c1dd03f2))) (q (q (w 0xe4c816833509de 0x6dc0ed8f6304fe 0x7340c6820d0692 0x2d402c807b02ae) (w 0xb1a0e6c68f02af 0x9fc12b806b0a46 0xd240db81db219e 0x734012818d041a)) (q (w 0x16403d80b502ae 0xccc07c8392816b 0xd0c164809f07be 0x401c3bd8189030e) (w 0x1ec0d382f509ee 0xda20abc1e900b2 0x12dc28f8101013e 0x6240c383430d1e)))) (q (q (q (w 0xd6427b90070ef6 0x16405a81e902ae 0x69c07c83de813f 0x4060a98972816b) (w 0xb4c1a181878dae 0xcb40ab806f016a 0x89c359807b034e 0x27a05ac09f00b2)) (q (w 0x6b204fc0b515b2 0xf7c1cd830b0ab2 0x19ec1d840b5834e 0x10d4191825b01ae) (w 0xb4c05b822b03ba 0xad405a8197032a 0x2d60a181a704fa 0x27c02c81578752))) (q (q (w 0x27e08387ce80b3 0x582083c183124d 0x5860d380d70646 0x11a049c0931afd) (w 0x7440ea816d010e 0x238c23f89228307 0x41429341ad9256 0x11a0e8c059039b)) (q (w 0x7561668393014a 0x103c29182ad096d 0x754108c193004a 0x74602c81d10326) (w 0xe4a036c06d0371 0x25a41d4819f04f6 0x64c0ab839d00b6 0x16e0e8805906a6))))) (q (q (q (q (w 0x10ba090c1210101 0x6d42e18e291b02 0x3c42d181b703c2 0xffc050814b04ea) (w 0xcec21585590c72 0x69c0ea804707be 0x1640c9805b020a 0x16456c805a80b3)) (q (w 0x2861d581e680b3 0x16602d86b500b1 0x16e0d38d9307b9 0x16d4680819905f1) (w 0x9d41fd8013014e 0x10ac02384cb067e 0xa4402d817f07fe 0x16e2ac80590a4e))) (q (q (w 0x16c00380cd07fd 0x16d428985a280b7 0xcd427782ee82af 0xf0c273807c82ff) (w 0x6fc1798349079e 0x5fc1c9803103b6 0x11c1ef833b0856 0x5620cfc059034e)) (q (w 0xa941344159840e 0x10ac18390cf1c36 0x56429181f8836b 0x74602d819f0fc6) (w 0x7442d3806b0369 0x56415f81f90496 0x56602d819f0fc6 0x148c02d819f0049)))) (q (q (q (w 0x67c0ac8005096e 0xdd4248405b80b6 0x6d60c88bfc82b3 0x10ac00941d1837e) (w 0x23ec20e843c83ab 0x81e471804f109e 0x19ac293832f0bb1 0xb4c2ce83c300de)) (q (w 0x156402c8649067e 0x8ae066805b0d1e 0x238a123c78b0869 0x2d9c0d283e721be) (w 0x92c11a81608497 0xe5416d826b005a 0x103417984350f16 0x4e40cc81b682c3))) (q (q (w 0x8d661284908273 0x21c02984ad139a 0x6dc32d83f50502 0x27ac4a94053831a) (w 0x8d47b2424b83a6 0x92c392876b040e 0x4e40298f27095a 0xd6c0c684e70d4e)) (q (w 0xc640d3816103ba 0x6a400e81070786 0x4e630b843880a7 0x19841758875111a) (w 0x7402988831116 0x5c42f181a9020e 0xb4c18c83c31eea 0x1640c48197032a)))))) (q (q (q (q (q (w 0x69c115805b02da 0xc0c871802680a7 0x437c392826b0ed6 0x9e0d282ab0306) (w 0x17642ee81850475 0x192419f859d0cd6 0xd0c0f68ee70312 0xc0a083c1a705a6)) (q (w 0x238a014c029005a 0x9e0d2802707ce 0x222c6af81b9104d 0x1e945b3802710e2) (w 0x103401481bd02ce 0x31140ee80d7072a 0x41c1688501049a 0x3b9c18c81ed03d6))) (q (q (w 0x5b40cb819505a6 0x7403d81a700b6 0x8ac02c80530352 0xb60e28024804f) (w 0xb4c029c05b004e 0x94c1bb416180b6 0x9c115842302c2 0x724012416180a6)) (q (w 0x34740ac8f8a82e3 0x327c20a837d1eca 0x56600e8f3b132a 0x5620c1c441161d) (w 0x5b40b881dd06b6 0x9c0d4805302c2 0x398402c805b0456 0x6341a44159804e)))) (q (q (q (w 0x564029802505a6 0x9e013822b00b6 0x108c0ef8009014d 0x7bc0e58deb04a6) (w 0x67c0bf818905a6 0x69c01381ff0a4e 0x2f4061816a80a7 0x7445e540bd83d2)) (q (w 0x8641ee84510622 0x30e0ca818903d2 0x940e481bb08a1 0x7a40ca80c30846) (w 0x16c1158053004e 0x6240f7405380b2 0x9e013805b00a6 0xf7c19f806f01f1))) (q (q (w 0x16e0d48b6680a7 0x1be2ac83c30d1d 0x1ec2ac81a700a5 0x1a3a029c06f0d1e) (w 0x164029806f020e 0x9e01382270ab2 0x67c1084053839a 0x14e013819300a6)) (q (w 0x33ca037c0ad1255 0x1540528cf716b6 0x9d402383df0676 0x9c02c87f1059a) (w 0x9e013819300a6 0x9e0138ad900a5 0xe6c21985591665 0x9c0ec804707be))))) (q (q (q (q (w 0x65c7ba4053834e 0x9c0ec8059832a 0x14e01380b500a6 0x9a03dc31f0805) (w 0x1e9a013c0530752 0x3d2029c195032e 0x23aa052c027019a 0x99c2d1408f811e)) (q (w 0xbcc30781da815b 0x10ac19d8013016b 0x9c05283c307fe 0x30c0cc829e8187) (w 0xa441ff8007014e 0x1a3c0528027008e 0x2ba023c02701ea 0x6dc1a483d70caa))) (q (q (w 0x11c1a083df0856 0x11e34780cd004e 0x3d2052c3bf0589 0xb4023c027008e) (w 0x164023402d834e 0x91c0c881be80b3 0x325c7da40af85e6 0xfa412587250f52)) (q (w 0x33a461288228187 0x19142568e690dae 0x1e2c06185ad0cb6 0x7405783a104c6) (w 0xb4c02c81a10d7a 0x11c0b680270312 0x6446224059805a 0x16434740af81fa)))) (q (q (q (w 0x29e053828880b3 0x1dac206843d1199 0x6947b240c38e4a 0xe2c047820702ce) (w 0x325c06181dd06b6 0x1c94523876b0f52 0x39a4191824b0e52 0xa400486bd003a)) (q (w 0xd0c05b80a701ae 0x3b9c169831903da 0x5b40c48195032e 0xb402c8341008e) (w 0x113a014c68f004e 0x3f41e182d1015e 0x1660f480270602 0x1640c486d70939))) (q (q (w 0x1a3c014802d008e 0x23e05e877a80b3 0x3d8a053c2f506b1 0x23c80383430302) (w 0x7a402c80a7017a 0x3d401680470052 0x1ac401386bf004e 0xdc07a4029804e)) (q (w 0xa401380ff005b 0xf0c05a83a0806f 0xa401b8105018e 0x9c07a868f004e) (w 0xdc131802c806f 0x9c3588029004e 0x41404480c6805b 0xb401480270d1e))))))) (q (q (q (q (q (q (w 0x9c35f802701ea 0xa611682b0804f 0x33a44b9856920f1 0xe46f290830dae) (w 0x1b5c80d402d895a 0xdc016826e806f 0x5da016c559066e 0xb411c852708c6)) (q (w 0xeb44114037804e 0x1b5c67488fb1326 0xda023c0392106 0x9c02381e507e2) (w 0xa201bc68f06de 0x9a014c047039e 0x2fd46d3402d805a 0x34055802d0472))) (q (q (w 0x674009834b000e 0x9c01b8029008e 0x22341388992805b 0x7413c86d71f1e) (w 0x150c23984890aba 0x1c15384c90b86 0x6740098adf0052 0x7940a583f9008e)) (q (w 0xa411c82b08053 0xdc0138047005a 0x412c83c40298d1e 0x3ed425686d719d2) (w 0x333c2ac86b304de 0xd2c226833703d2 0x11c872823907c6 0xa4013819d04c2)))) (q (q (q (w 0x156416040298d1e 0x238a014c68f0052 0x35046b688750ef2 0xefc3e0402d803a) (w 0x22344c9892d1c3e 0x420c36b8ce911f6 0x288a01bc0391bca 0xdc013404789e2)) (q (w 0x49c89040598052 0x23ec451888d1326 0x9c01c90830dae 0xaec0fc40898052) (w 0x24b403f83e0811f 0x16404486d700ff 0xc4c33a40298052 0x2304293834d0c52))) (q (q (w 0x101436b80392106 0x379202cc68f0ab2 0xe4841892d014a 0x22601380970dae) (w 0x400c31488d1159d 0xe484188c1024e 0x9cc34784050dae 0x1640448097004e)) (q (w 0x264c2ac802704e6 0x1b5c17b888d0dae 0x5547c740598052 0x7a436b81651182) (w 0xb8c7c740898092 0x1b5c0b283e1093a 0x1640248089014f 0x1564014868f080a))))) (q (q (q (q (w 0x10ac09388dc8053 0x264c13980392106 0x223401380290dae 0x16636b88fb0dae) (w 0x2260c8830d089d 0x1240f48029014e 0x1fc01b40a780b2 0x7a401480890dae)) (q (w 0xa601380a700b2 0x25c3bc868505f5 0x23ec7098273024e 0x1660c78556806f) (w 0x420c4c980371119 0x5b401386d70072 0x1f4404940298052 0xdea01bc791146e))) (q (q (w 0x267c36886cf0ada 0x2b24505867f06ba 0x1ca44e881271a7a 0x1fe5b287250ed6) (w 0x24e7da81351afd 0x199415d84ad0175 0xca427a912f09ba 0x157c1cb8846814f)) (q (w 0x29c411827706ea 0x28f43d4892d0126 0x1b5c6748de515b6 0x49c5b2872b0e4a) (w 0x1ac40138039003a 0xefc03f40938052 0xe46f288bf12c6 0x9c35880930dae)))) (q (q (q (w 0xa473480290c02 0x24e2b7839680ff 0x19f462c84e50145 0x2f7c2408c2d0a2e) (w 0x3e3c06d813512e6 0x27443d489870126 0x1ca439286d71bca 0x1af400e812716ca)) (q (w 0x1ac432e8601119a 0xdea049c02900fe 0x2b2461e856d06ba 0x37941df838d1a7a) (w 0x49c5b282430e52 0x18040138039003a 0xa404986b10cba 0x25c0148e6900fe))) (q (q (w 0xa60148e69004e 0x1a3a03fc3751041 0x53442940298052 0xa601482f68127) (w 0x1b0401440a38d7e 0x2ae35a8028814f 0x25ca057c5690385 0x420c4c981350386)) (q (w 0x2ac36b8ce91bca 0x176205ac0a3014e 0x348425684e301ee 0xdd47c740b79d3a) (w 0x25c01582ff1046 0x24b44518e1f1c26 0x1b5c6748de52106 0x29c05a80ab004e)))))) (q (q (q (q (q (w 0xae05180290286 0x21ec35a80af1115 0x28c44180290d82 0x34a053c02b110e) (w 0xbfc6af882716e2 0x222c360861710f6 0xc9c05188830d6a 0xa40a18875110e)) (q (w 0xac053887d004e 0xce45b0843a8057 0x29e076831b0642 0x24b2057c76b0f52) (w 0x2d601486d70286 0x2ee6ff8a650165 0x1cfc1e4851708ad 0x274453186d10d9a))) (q (q (w 0x3a745eb878d09ca 0xc41e940bd8906 0xa0c27180cf04c2 0x6240e28bc7010a) (w 0x14348864902da 0xc601f8137000e 0x1e3433e8a630e7d 0xc42568e9d017a)) (q (w 0xc604b83190636 0xc2568b77143d 0x56c001c7931d36 0x3e3c05d811f0062) (w 0xdc4080848308f2 0x22fc4c380392106 0x1014318815d1326 0x6401380970ab2)))) (q (q (q (w 0x664b989a701f6 0x99c41182a31f1d 0x155405b8f390ade 0x298c2c18a3d0576) (w 0x12b4394872b0c92 0x9c04b85e91bfe 0xa018c9630906 0xdd44118295064a)) (q (w 0x49408b811f1f1e 0x9c04b86310062 0x258c24188bf130e 0x269c4c980190d82) (w 0x2ac01580290ab2 0xe34780b50146 0x6606e848300bd 0xe7bd86d70005))) (q (q (w 0x2472014c55f0095 0x11aa015c14317aa 0x7c40fd892d21ae 0x1b5c001897303ee) (w 0xc7c1ea88228063 0xc40b2884706ea 0xc02481e90dae 0x5bc0e783548063)) (q (w 0x1fc422404b884a 0xf842d6847a80bf 0x10dc00181ff0dae 0xd7c23840318062) (w 0x1a3a03fc1e915aa 0x1b5c1f040318062 0xc0f4807b0286 0x19da001c0310286))))) (q (q (q (q (w 0xc7bd4031869e 0x1ee12483fe8007 0x78c0f0802f13e9 0x27d467b81e68147) (w 0x396c0f240ab804e 0x3ea468d40b58862 0xef4165843a816f 0x79c03c81e2817b)) (q (w 0x98c0f940798132 0x26618a83ff06de 0x27d403d813d03cd 0x30e001836d004e) (w 0x23ec825811b2141 0x1b5c7c789731c26 0xd9c01c80c7803a 0x31c67440cd86e6))) (q (q (w 0x1ec6ba8347018f 0x1ac4001836d019a 0xe40c340cd8d1e 0xc0c980cd0d62) (w 0x33e05c8926819b 0x39d2066c6b50199 0x83c19383bd1a36 0xdcc6aa8443119a)) (q (w 0xfbc03d840d0d62 0x1240ff802706ca 0x7840f1802f010e 0x1ad4066800303d2) (w 0x1a3a066c0030326 0x34e001807b06da 0x26c0d280b70e9d 0x30c2d4821b010e)))) (q (q (q (w 0x1af41fd8cf916e6 0x26e001802707ee 0x2de6eb81a51551 0x32600683670191) (w 0x25c447580771071 0x375c87180b70ede 0xdcc06688cd064e 0x1de01380030192)) (q (w 0xdcc03b809b0039 0xa8203bc0cd01a6 0x4c400e8ddf034a 0x2e40f3810d0282) (w 0x24744718fa31256 0x290a04dc007124e 0x4c445681e7010e 0x26c19380b71aea))) (q (q (w 0x4346eb80ca816f 0x21c40a81e71aea 0x1dbc4ed83051e72 0x2a044758a0b0ed6) (w 0x1a4425680b712e2 0x9c1938039003a 0xffc15d80cd0136 0x33a40018077000e)) (q (w 0xaa03bc0030326 0xae03b80cd0d7e 0x2d421880870141 0x9c01c80e30866) (w 0x1b5c451868f0006 0xae0158077004e 0xc1420682bb059d 0x26e3ba870b1d52)))))))) (q (q (q (q (q (q (q (w 0x1b0434884ad2056 0x4fc0f38087000e 0x33c09788ad09b2 0x286003813f03ce) (w 0x1b0482b82dd0d21 0x25b44568087000e 0x4fc0f3812f0142 0x33400180270056)) (q (w 0x1afc04f402b80ee 0xc0c9802a80ef 0x16a45dd8fb48057 0x377c1fe83e5095a) (w 0xd9403d80c901e6 0x21c0ff80cd004e 0x64c0f081e3005e 0x33a4001802b03d2))) (q (q (w 0x389409080ce813f 0x27c0f481e318ea 0xae01580030326 0x3e3c47d904b0179) (w 0x7408683f9081a 0x10ac7cb409f8dae 0x19cc31487ab18e6 0xb9c06080bf0cea)) (q (w 0x32404f81e703c2 0xfdc3f88639080a 0x4044b98003004e 0x27e01586b10dae) (w 0x19cc3148c7303a9 0x30405f87ab0cea 0xfdc3f8840505ce 0x27d40f081e7004e)))) (q (q (q (w 0x36006802703ce 0x34c359809f1199 0xc1b6807a813f 0xc6c3f2842680f7) (w 0xb2c1d190e30eba 0x22fc08d87470902 0x37947c7892d11f6 0x1974050c1a50dae)) (q (w 0xac01c8ddf003a 0xc06980c9013e 0xe42938601004e 0x321a04fcfb5013e) (w 0x46c1de855504e6 0x23ec8258e131326 0x233400e86d71f1e 0x2de35986b1004e))) (q (q (w 0x85c12f836f0701 0x35d409880711662 0x1a44436863d016e 0x1c1ff819d004e) (w 0xac3f886b3013e 0x377c05040718006 0x11f2050c01d1aea 0x2de09a88231a9e)) (q (w 0x12b405080b98dae 0x149a050c0070d22 0x9c01c80a10c02 0xac04f865d0006) (w 0x1c67da868f00e2 0xb941c0409f8d82 0x10cc1b5813b02f2 0x1de35a802700ee))))) (q (q (q (q (w 0x4bc34884ad0171 0x38c03b8007027e 0xc35a8027013e 0x1b04071407180e2) (w 0x3ed203bc00300ee 0x162038c68f00e2 0x64c03840598906 0xc413040718006)) (q (w 0x6ac14285070c46 0x2041fe819d0c7a 0x33dc06480f30862 0x1dc071807b0146) (w 0xbc0ff802b004e 0x1c40f481e103c6 0x141c28c40318006 0xd3c1fe81ab0c7a))) (q (q (w 0x3cc040828504c2 0x33dc0fc82490192 0x156420280950146 0x7fc01580270062) (w 0x7a40f081e3005e 0xffa015c00300e2 0xac347403180d2 0x33e2015c0030326)) (q (w 0x1ec00180c30442 0x2d6406a40718286 0x11cc243850b056e 0x4c04285c30696) (w 0x64426483e504b2 0x78417e80f301e2 0x3240a7829b0442 0x2dc4b94077804e)))) (q (q (q (w 0x27e25686d7012b 0x1dc4fa8d1107fa 0x50c03d807106da 0xac35880270006) (w 0xff40d881f880ef 0x22407980f10026 0xff2044c29b03c2 0x344422384c9053a)) (q (w 0x2ac4fa81e503f2 0xdb403b80890442 0x9c001814300f6 0x50c06340778056) (w 0xf8c36a40898056 0x170c2a185490c52 0x3cc0c883e50026 0xa6c436800d07f2))) (q (q (w 0x15640448527029e 0x1ec064807100ee 0xac0a18003004e 0x2740f1400d8d1e) (w 0x1a4203bc22100e3 0x1c0c386b1013e 0x9c00680770072 0xc0c980030056)) (q (w 0x53c36b8782801b 0x78c017814300f6 0x7a4015800303c2 0xc404c400d801a) (w 0x64c006868e8057 0x88c67c400d8006 0x34001807b0186 0x88c0f040318d82)))))) (q (q (q (q (q (w 0x3444079803993ea 0x2d5c08e80508113 0x214028c52704be 0x7e41c0819d0c7a) (w 0x3640e081e119ee 0x2b42398d330446 0x38c03d808907fa 0xc013800d0062)) (q (w 0x1b5c204892c8113 0x7940fc840d0576 0x38c01380890156 0x79a044c0030062) (w 0x10cc0fc83ab0072 0x9c01880e30112 0x7e2018c00d0006 0x2e5c0f084330756))) (q (q (w 0xe600680030446 0xa044c24903f1 0x1a3c018800d00aa 0x1c611180708063) (w 0x208c10589fb1e71 0x233436b8f8f11f6 0xaec0068071004e 0xc018800707fe)) (q (w 0x29a483285508133 0x2b9416a876b0cfa 0x208c1e6856f064a 0x37948418f8f125a) (w 0x1ad403886c10dae 0xc00680310132 0x1ec0154031804e 0x93c0f081310057)))) (q (q (q (w 0x34615821f03c6 0xc404cc0270006 0x35428280ac8063 0x33745c782b3010a) (w 0x53c1b6834b21ca 0xbf40c8801301e6 0xbc03d8cf90536 0x341128b5b1d7e)) (q (w 0x33e405481430006 0x8940a1802700f6 0xc5ad8ebf005e 0xaa03dc68f001a) (w 0x3afc5ad802f049e 0xc03d800d004e 0x364006402b8286 0x1414028407b8006))) (q (q (w 0x2b404284350c7a 0x9c69980550b4e 0x7e40ce82fd03fe 0x3cc0068b9719ee) (w 0xbc01c807b006a 0xc40f481e103c6 0x1a3c01580990006 0xdb40d183ae801b)) (q (w 0x78c017802713ea 0x7a4001800d03c2 0x36347802b0062 0x248c40683ad124d) (w 0x64c006402b91c6 0x3611380038006 0x6a2018c0030975 0xc07a40398006))))) (q (q (q (q (w 0x238c887892280a3 0x42c43e7407b90ea 0x1ec41840999ba6 0x209c1de887080f7) (w 0xb6438180ec813b 0x1c945278f550f52 0xf041db811504e6 0x3504491807b0e96)) (q (w 0x24744718831125a 0x13dc43a889b123e 0x25d40538992813f 0x298468d8273107a) (w 0x1ea43b580971592 0x23ea050cdff0e4a 0x23b4475882d014e 0x1dac3d4823f0142))) (q (q (w 0x37fc39587250b06 0x2022050c0971592 0x9c18c83250046 0xe943ae80ae8047) (w 0x28401340a794ba 0x223413980a68143 0x209c43e88711106 0x9c050886b10fe)) (q (w 0xef402c883c8143 0x2db45318a47004e 0x20b413888f080b3 0x37fc394805911d6) (w 0x28404e8537004e 0x27c01c801d16ce 0x27e028802709ee 0x1d1420080010401)))) (q (q (q (w 0xb645238733074e 0x9cc52787291eaa 0xf0416183b721ea 0x20c46a0892300f6) (w 0x21d444d891f11c6 0x213a000c0270006 0x1ee47d804f175a 0x43a4559822f0085)) (q (w 0x1ec53090ff04e6 0x2b24392876b0876 0x25c6ff841f1d62 0x10c0d48e8a8087) (w 0x27c0008003004e 0x2122021c63100a2 0x1dac2848bad17f6 0xc943ae88871006))) (q (q (w 0x9c52e83a5064e 0x220c139805b111a 0xc021882710e2 0x14404f8001004e) (w 0xf441b40438c62 0x176201ec3bd00b2 0x8c28485870b6a 0xc9c19288f51f06)) (q (w 0x1c943b5803d040e 0x14dc0138dff0e52 0x4021800300b6 0x27404f863100a2) (w 0x14431880010086 0x248c0af806e8003 0xa42aa40239062 0x120c1d2876317fe))))))) (q (q (q (q (q (q (w 0x127c0118eb304e6 0x5ac5b38345034a 0x7fc08181ef0092 0x14404f800103d2) (w 0x692000c031004e 0x184c5a24029844e 0x3e2c1ad8712807b 0x9c04b8c9f004a)) (q (w 0xd6c0148baa8087 0x9c4718d41004a 0xe45b380010006 0x3e2a014c0010086) (w 0x40148c0103ea 0x41d480011cc2 0xd4003832a8003 0x204840817d00f2))) (q (q (w 0x8a003c003004e 0x74006892b01ea 0x238c01380030072 0x33c51281e28047) (w 0x8e01880228053 0x396a021c5a907d9 0x79c0f281f9010e 0x83c2214059804e)) (q (w 0x117416f88f880b7 0x26fc29984971382 0x13c45548b9b18a6 0x1dac4ed8327138a) (w 0x1dcc51b877115b6 0x1b44cf406f9416 0x1bc47a8841206a 0x1b601382790006)))) (q (q (q (w 0x2aa44208297133d 0x3d413c805b00da 0x69401c801d1bbe 0x8c0018631001a) (w 0x46c01e406d804e 0x2654554883911d6 0xe400e80071bbe 0x9c036800d034a)) (q (w 0xe8a01ec0230002 0x18f41ad867300ca 0xc6420682cf080e 0xb2c3d190e318b6) (w 0x2112032c1930236 0x196032884701de 0x25a41c284830189 0xc013883912e2))) (q (q (w 0x1b402d806480db 0x377c00e81a50046 0x3401c80510c62 0x23ea01ec001007a) (w 0x20b447588f9052e 0x8c01e804900b7 0x3401c8ddf003a 0x21a410a8094807b)) (q (w 0x103403a84ad07de 0x46c7c089870f46 0x3cec7c5835b052e 0x9c6ef80251eee) (w 0x3400e80230326 0x401c803d000e 0x377c00e802300b6 0xe401e8007001a))))) (q (q (q (q (w 0x23405a40078002 0xe8c1d2835b21d2 0x1ffa01ec193004e 0xa1c08d883d075a) (w 0x438c52d803c80b7 0x8c26c805b007b 0x16e0138001034a 0x264032cabd082d)) (q (w 0x88c5cb807107de 0x64c0ab802700b6 0x14400181a9003a 0x16e0008007001a) (w 0x88c038814503c1 0x43a430a86f680df 0xc6419281c71042 0x55c08d803d004e))) (q (q (w 0x39d201ec0030326 0x10741398325011a 0x211c41e88250ffe 0xfcc20b806f007a) (w 0x74028805b00aa 0xc01381930352 0x69400380230002 0x19401a403d801a)) (q (w 0xc0c983ef02ae 0x1c000803d03d2 0x13a41ec403d801a 0x146c40480e10f2e) (w 0x2a2c037869f0226 0x29a420b8baf0aaa 0x42c1f9841d1556 0x122c47a817b11f6)))) (q (q (q (w 0x37440b18483183e 0x34cc0d48157003a 0x224c02480270326 0x213c47c882d11da) (w 0xc07a88f1009e 0x400681a5007a 0x3ce201ec0070046 0x1d8415d88230b06)) (q (w 0x2b141d182cf0db2 0x3e2c7c0811b081a 0x69401a80230c26 0x1bc068801d001a) (w 0x401e83f70326 0xf464f8007004e 0x601880030352 0x101c0f182ed05c1))) (q (q (w 0xd2003c1930862 0x9c0c98007041a 0x421415783a2800f 0x26442b783c5164e) (w 0x298c52389d11326 0x197c25c80328047 0x34847568a610aca 0x9cc2f4906b1bba)) (q (w 0x1cac5b68a3d0046 0x9c04b801f0e52 0x2d9c006801d0006 0x14400081430072) (w 0x15543658ddc803f 0x15c16287a50f8a 0x20f404b82730906 0xc013801f108a)))))) (q (q (q (q (q (w 0x50c01c8b67003a 0x7e00680510002 0x357c44181731115 0x144013801f104e) (w 0x40a18039003a 0x3744695401f801a 0x21c47c4882d11e2 0xe400e800d003e)) (q (w 0x40a1802700a2 0x8e2088992803f 0x3cec01281111f15 0x7c64f8027012e) (w 0x39840008143001a 0x432c40c401f803e 0x264c3d385b300ee 0x3141c2403390be))) (q (q (w 0x9c8238483078a 0xba45cf403d8006 0xfcc20b8033007a 0x46c3d184ad096a) (w 0x18c4001814f004e 0x40a1801d00a2 0x64c00680391bbe 0x8840f04033803e)) (q (w 0x15543ff803d821a 0x1ea45558a691bb2 0x20f44128483021e 0x9c0198847108a) (w 0x50c00e8051029e 0x3401c8ddf0002 0x1b2019c01f0326 0xcc41c8971078a)))) (q (q (q (w 0x50c00e80510c62 0x3401c8ddf0002 0x261c0ba88688067 0x747c589731e76) (w 0x6a402286d90286 0x7c0a7800d0066 0x1ba019c0010006 0xfbc05487f5082e)) (q (w 0x50c0138193061e 0x1160008003044a 0x51202ac00d0072 0x2d6c75f802f0352) (w 0xcc02a82650326 0x4001801f0286 0x345c017832a8067 0xc0138b5b1d7e))) (q (q (w 0x32ba02ac0010286 0x50c110835f21ca 0x15c6ec880880af 0x202202dc143004e) (w 0x50c6ec80b3007a 0xdfc210805b11f2 0x2aac534805111e2 0x15ac2d985cb0f52)) (q (w 0x23ac01c801d11f6 0xcc427882d004e 0x50c001801f029e 0xdfc054403d8002) (w 0x894013848d00ae 0xe447d801f007a 0xce01980010286 0xcc0c9804500a9))))) (q (q (q (q (w 0x7e01c803d003e 0x20c7468003002d 0x35200bc001003e 0x129c0078b1b010a) (w 0x2e3c0e08163009a 0xd7c13b81ff001a 0x7c0f4804b1796 0x1982019c001002e)) (q (w 0x1d8c4fc872d03ae 0x2d4c41e403d8ec2 0xecc01e83a4808b 0xd2c6d38453010e) (w 0x178c1268c450082 0xcd40b681c9097a 0xcc20b851302ae 0x2d9c08184770a8a))) (q (q (w 0xd7c13b81ff001a 0x12c02282731796 0x5c00180f503d2 0x40a1801f0092) (w 0xecc230403d804e 0x108c22783190576 0x7a4001819115c2 0x12413981ff16ce)) (q (w 0x9c0008143003e 0xf42848a028083 0x2f2c02280410066 0x3d400f81e90096) (w 0xf600080170006 0xcc0c681910679 0x2f2c1af82f10b6a 0x7a400180270096)))) (q (q (q (w 0xf40008017003e 0x3cc12c840a802f 0x64c01a81e1041a 0x50c00f801703d2) (w 0x1a019c0030002 0x7a400081430006 0x60198017003e 0x3a944b68327159d)) (q (w 0x1e43e891d1a36 0x26345b289cb1611 0x5e4438903206a 0x2b3c2f283b51fe1) (w 0x1454209401f858a 0xce0138d41005a 0xd63e189b5006d 0x25ec00b8127003d))) (q (q (w 0x249c48188b321fe 0x5e0138003110e 0x3ab200fc5bd0775 0xc9c7a983bf1d2a) (w 0x49c0038033006f 0x21f2003c01d004e 0x7400b80070036 0x14431880030072)) (q (w 0x2e0400e4007801a 0x23c47c48327100e 0x23ac0d488f911ea 0xc013800711c6) (w 0x248a003c00d00a2 0x1b4200dc92b0176 0xe1c7f68f5304a2 0x12044c883bf0ad2))))))))) (q (q (q (q (q (q (q (w 0x1ca44e880970486 0x1552019c1271bfe 0x120c6ee8a610042 0x424272803304e6) (w 0x298c5b680630a2a 0x9c04b8dff0e52 0x9c00d801d024e 0xe400e81270cba)) (q (w 0x1e028800d000e 0x1c5408d1b14c1 0xe400e8027024e 0x10a2003c051001a) (w 0x15a44468f3f0406 0x21d43ee887d1116 0x3401c801d000e 0x172c4e982d6800f))) (q (q (w 0x640e9401b9e7e 0x1ecc3d4872f1556 0x329c15e8b168043 0x116c37683990e06) (w 0x842ba8f6f08ea 0x23ec00d83cb0792 0x3e2405d811f024a 0x23ac47c8a7d11e2)) (q (w 0x21c444988ed11c6 0x9c01c801d000e 0x12ec00680510c62 0x28ec39c40078006) (w 0x15a400d40338b66 0xf625a838e8037 0x663c980190831 0x49c0138037002d)))) (q (q (q (w 0xc740738400806f 0x1061bc826d0772 0x49c5b282c5149e 0xdd400e802d101a) (w 0x40018d410072 0x24ac48f889b000e 0x1444918273001a 0x17a016c02711c6)) (q (w 0x9cc0528acf064a 0xb8c1ba8d1f10b2 0x40a48127006e 0x643b34037804e) (w 0x10741ba8809052a 0x13c4788f89109e 0xdc44988ed11f6 0xe400e8001004e))) (q (q (w 0x1c3188051005a 0x185c8824019801a 0xefc74a402d924e 0x10741718848806f) (w 0x347c1d68aa7110e 0x200c19282730002 0xc9c09c4045804e 0x3ac00b804d8b2a)) (q (w 0x222c01c801d008a 0x4446800d0fba 0x9cc43a80070c62 0x21c40018ded1106) (w 0xc25d80270032 0xaec2568bf8800f 0x27e41848e9d1ed2 0x1e943d0870b147a))))) (q (q (q (q (w 0x9cc08181ad1a82 0x3401380070092 0x1c48e8051092a 0x1842b180e4802f) (w 0x284418485550aae 0x2ffc75284831d3a 0x1d8c2c18a3d0e5a 0x1d5c5408e9f0ec2)) (q (w 0x14424a8d1b001a 0x9c093801703fa 0x12400181ef0336 0xc2200bc0070206) (w 0xd6c0138273011e 0x1a6428a86c88033 0x2db43688a871ed2 0xc01389d114c6))) (q (q (w 0x1f9435086d0808b 0x3da43ac89b5040a 0xc01382450722 0x13c0488018809f) (w 0x37c09480450e9a 0x31450d83a506b6 0x7bc31881891abe 0x9cc43a886b07c2)) (q (w 0x1240018ded1106 0x1d5c2b487dd004e 0x21f40038103001a 0x372487d4017802e) (w 0x136401584e31712 0x1441a2823d1a3e 0x12408181e9004e 0x4018801705c6)))) (q (q (q (w 0x111200cc00703de 0x3d468f84d91b92 0x61421684e30382 0x9c0c4801f02ae) (w 0xb8c024810303d2 0x7bc0008031002e 0x13200fc003000e 0x1f74443888b04e6)) (q (w 0x21d46f68883111a 0x5c1718019003e 0x7fc0f780310092 0x40018027000e) (w 0x5e0c18f3a800f 0x25c39880371755 0x3ddc05d80228033 0x327c01381271e76))) (q (q (w 0x1c00181a9003a 0x398200fc00d00a2 0xea200fc01f000e 0x1a9200fc01f000e) (w 0x1c730801f000e 0x740938018803f 0x3004028800d0352 0xd6c0018027193e)) (q (w 0x1c7308007004a 0x145420a8a388033 0x8c1ad807d04e6 0x7bc0038027004a) (w 0x40c0248127003e 0x1c73080510032 0x10a003c0070752 0x1ecc45285cd095a)))))) (q (q (q (q (q (w 0x234193809b0f26 0x1e43da401989f6 0x7e1b98d750706 0x8c404384f11b91) (w 0x9c03c81e30f4e 0x41b38d750436 0x64c03c88a9003a 0xe400f8029064e)) (q (w 0x9c10d8d7506ce 0xae02880070002 0x248c49582730059 0x6cc05a402d91c6) (w 0x3240c9800321b6 0x922018c0270002 0x402c81f90256 0x7a01bc0030366))) (q (q (w 0x7e00080030352 0x86c0c98c31006d 0x200201bc0011aea 0xcc45c440198032) (w 0xe245ae840d010e 0xcc00080190426 0xc9c01b4019804e 0x35d41b3801f0052)) (q (w 0x9c00380010436 0x95400c8298803f 0xb401c801d0202 0x13640288007115a) (w 0x66013800d003e 0x1edc456818b1b91 0x124015848509b2 0x9c00c81e90206)))) (q (q (q (w 0x22200cc051000e 0x64c03c802b8366 0xd9c6ba80030072 0x24a016c0070002) (w 0x2474491880d1c0e 0x2084248801a8067 0x139c01e4037902a 0xa4a01ec3c7066a)) (q (w 0x170c16784731b02 0x21b41fe83e519e6 0x89c2808523080a 0xc94018813100b2) (w 0x9c0008033006e 0xe4080801d044e 0xf40c9802d00a2 0x84c00180070032))) (q (q (w 0x9c0c9803d0146 0xb400380010006 0x54c00d801c8033 0x30040d48c9f002e) (w 0x640068f3b1eee 0x5e01680510006 0xd6c51c851507f9 0x434035806903f2)) (q (w 0x78405181e30906 0x40c024817d04e6 0x5c24287b703d2 0x1c0138051005a) (w 0xa406790ac802f 0x336a00cc21f049e 0x33cc0d7825d15e2 0x28c0c28131078e))))) (q (q (q (q (w 0xfbc068815703c2 0xc01381931a66 0x1c00b8001043e 0x4cc006801f0037) (w 0x7e0008007002e 0x9cc1ad83270d15 0x944ca8c9f1e76 0x9c00c82270046)) (q (w 0x5c00380010006 0x5c0998051003e 0x2c200fc001000e 0x9c06880730db2) (w 0x64c5cb802a804b 0x412780031aea 0xa4006801a8053 0x640128007002e))) (q (q (w 0x5c00f80290002 0x4cc0004019800e 0x12ec00380170032 0x108400740078006) (w 0x3e0038003032e 0xae40b484a50c59 0x4013828f005e 0x369a00bc0070286)) (q (w 0x241a5801720a6 0x8cc002803f062e 0x3dd2002c001000e 0x146678013001e) (w 0x4001829b0842 0x8cc1af4009800e 0xfaa007c0070002 0x644211844b0576)))) (q (q (q (w 0x9c0018317000a 0x1600380010466 0x1f3c009c1270175 0x140298a731152) (w 0x50c00e8027001e 0x65c0ca816d000e 0x14400680390012 0x185c01a8608800b)) (q (w 0x222c4438d5f04e6 0x9c438887d1106 0x14003814300a2 0xe400e800d0c62) (w 0x3a22002c0070286 0xcdc1ab89770026 0x55414683db19ca 0x9c0028c7718be))) (q (q (w 0x34000823300a2 0x1c0a18039003a 0x1fc0c88cd0800b 0x40038233199e) (w 0x340048189001f 0x3a004c00500a2 0x1c00280090232 0x327c0098f3a800b)) (q (w 0x9c73080231eee 0x6a400e80070286 0x260018051001a 0x3e0038143000a) (w 0x10541398097008d 0x8c7bb89951e76 0x7400780491cc2 0x3401380030352))))))) (q (q (q (q (q (w 0x1c0a18051000a 0xa341a883d0801f 0x14006800f02aa 0x14400380010466) (w 0x220c1d68886800b 0x3f9c441400f9006 0x1cbc5558b651006 0x12a009c7b30f52)) (q (w 0x5e00380010452 0xb12009c013192d 0x2d942478ead0082 0x25a44b88d1b024e) (w 0x21f44b288a7102a 0x1468f80030026 0x14401c801d004e 0x1c00b8143001a))) (q (q (w 0x10fc01080ba8027 0x224c47588f911e2 0x1468f801310e2 0xe400e8631004e) (w 0x5c0a1800d00a2 0x1400b8ad5000e 0x2600381430012 0x240f4804b15a9)) (q (w 0x10c2002c007000a 0x355400182490366 0x8740c981e10262 0xff2004c001000e) (w 0x1a403584310a46 0xc0c981e30012 0x140008007043a 0x327c1948d8a800b)))) (q (q (q (w 0x3d5c7308023132a 0x360038143004e 0xd6c104819d03b9 0xecc0a38d3d062e) (w 0x128c20b80e900ba 0x99c09681850d5a 0x298c04585b70b6a 0x5c0da8b650e52)) (q (w 0x50c00e80db044e 0xc11b81a91a3e 0x1c002800106ea 0xca45c04013804e) (w 0x23d447c88f109ea 0x36c11380271012 0x141ba81a9003a 0x1c0a180010006))) (q (q (w 0x64009800e8033 0x9c028800d1a3e 0xdd40d4801d01b6 0x50c0008003000a) (w 0x48c40c400d800e 0xecc18c8e70801f 0x185c24187c1137a 0x6a400e82271042)) (q (w 0x4001800506ea 0x9c13980070286 0x740138d1f075a 0x50c02480030352) (w 0x14400780db06c6 0x5c0008375001a 0x1441208007000a 0x9c006804906c6))))) (q (q (w 0x6a400e801701b6 0x4001800506ea 0x2e82001c0070286 0x824033812d030a) (w 0x242db82670076 0x6d411b830f07de 0xc1278007029e 0x2c000c001000a)) (q (w 0x1600880008007 0x2003c0150001 0x1c0018fcb02a2 0xa) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h39 h55 h59 h61 h95 h109 h123 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576202 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3896,(R u1 Z12 1),(R u1 Z12 1)⟩,Z789,Z1490,Z2594⟩,⟨⟨Z293,Z3974,Z293,Z293⟩,Z950,(R u39 Z1751 39),Z2922⟩,⟨⟨Z486,Z4052,Z486,Z486⟩,Z1129,Z2053,Z3327⟩,⟨⟨Z650,Z4148,Z650,Z650⟩,(R u18 Z1303 18),Z2256,Z3639⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3916,(R u1 Z99 1),(R u1 Z99 1)⟩,Z811,Z1527,Z2678⟩,⟨⟨Z334,Z3992,Z334,Z334⟩,(R u18 Z985 18),(R u98 Z1837 98),Z2978⟩,⟨⟨Z528,Z4072,Z528,Z528⟩,Z1187,(R u109 Z2097 109),Z3449⟩,⟨⟨Z680,(R Z4164 u126 126),Z680,Z680⟩,(R (R Z1363 u31 31) u59 59),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3721⟩⟩,⟨⟨⟨Z173,Z3936,Z173,Z173⟩,(R u18 (R u1 Z836 1) 18),(R Z1632 u64 64),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z388,(R Z4016 u126 126),Z388,Z388⟩,Z1051,(R u34 Z1918 34),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z556,Z4094,Z556,Z556⟩,Z1217,(R u98 Z2148 98),Z3506⟩,⟨Z719,Z1402,Z2370,Z3789⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3956,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z909 82),(R u98 (R u65 Z1692 65) 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4034,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1087 18),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z612,Z4122,Z612,Z612⟩,Z1262,Z2224,Z3577⟩,⟨(R (R Z773 u95 95) u111 111),Z1437,(R Z2487 u128 128),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,Z793,(R (R Z1497 u95 95) u125 125),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z308,Z3978,Z308,Z308⟩,Z962,(R Z1795 u103 103),(R u123 Z2940 123)⟩,⟨⟨(R Z509 u66 66),Z4058,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2057,Z3337⟩,⟨⟨(R u109 Z654 109),(R Z4152 u126 126),(R u109 Z654 109),(R u109 Z654 109)⟩,(R u82 Z1319 82),Z2262,Z3670⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3921,(R u65 Z115 65),(R u65 Z115 65)⟩,Z815,Z1534,Z2691⟩,⟨⟨(R Z349 u103 103),Z4000,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u82 Z999 82),(R u98 Z1841 98),(R Z3012 u126 126)⟩,⟨⟨Z532,Z4076,Z532,Z532⟩,Z1192,Z2114,Z3463⟩,⟨Z701,Z1370,Z2329,Z3758⟩⟩,⟨⟨⟨Z184,Z3940,Z184,Z184⟩,(R u82 (R u65 Z862 65) 82),Z1649,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z399,Z4020,Z399,Z399⟩,Z1063,(R u98 Z1936 98),Z3087⟩,⟨⟨Z565,Z4098,Z565,Z565⟩,Z1224,(R u98 Z2160 98),Z3525⟩,⟨Z724,Z1407,(R (R Z2456 u47 47) u64 64),Z3799⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3960 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 (R Z1729 u2 2) 34),Z2898⟩,⟨⟨(R u65 Z434 65),Z4039,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1095 18),(R u39 Z2015 39),(R u61 Z3184 61)⟩,⟨⟨Z616,Z4135,Z616,Z616⟩,Z1274,Z2229,Z3613⟩,⟨Z777,Z1442,Z2537,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3905,(R u65 Z30 65),(R u65 Z30 65)⟩,Z797,Z1504,(R u123 Z2640 123)⟩,⟨⟨(R u39 Z316 39),Z3982,(R u39 Z316 39),(R u39 Z316 39)⟩,Z970,(R u34 Z1810 34),(R u123 Z2953 123)⟩,⟨⟨Z515,Z4062,Z515,Z515⟩,(R (R Z1177 u95 95) u119 119),(R Z2061 u103 103),Z3352⟩,⟨⟨(R u109 Z659 109),Z4156,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u82 Z1328 82),Z2268,Z3686⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3925,(R u65 Z126 65),(R u65 Z126 65)⟩,Z819,(R Z1548 u126 126),Z2700⟩,⟨⟨Z377,Z4008,Z377,Z377⟩,(R u82 Z1009 82),(R u109 Z1886 109),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z543,Z4082,Z543,Z543⟩,Z1202,(R u34 Z2125 34),Z3488⟩,⟨Z705,(R Z1388 u95 95),Z2344,Z3763⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3945,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z894 18),(R (R Z1656 u95 95) u128 128),Z2778⟩,⟨⟨Z403,Z4026,Z403,Z403⟩,Z1070,(R u98 Z1943 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z593,(R Z4102 u126 126),Z593,Z593⟩,Z1228,(R (R Z2191 u47 47) u59 59),Z3542⟩,⟨(R (R Z747 u31 31) u47 47),Z1421,(R Z2461 u64 64),Z3826⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3964,(R u65 Z239 65),(R u65 Z239 65)⟩,Z934,(R u98 Z1735 98),(R Z2908 u119 119)⟩,⟨⟨(R u65 Z446 65),Z4044,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1109 82),(R u39 Z2019 39),Z3197⟩,⟨⟨Z620,Z4139,Z620,Z620⟩,Z1286,Z2235,Z3617⟩,⟨Z781,(R u61 Z1456 61),(R u34 (R u18 Z2551 18) 34),Z3865⟩⟩⟩,⟨⟨⟨⟨Z88,Z3912,Z88,Z88⟩,Z807,Z1514,Z2655⟩,⟨⟨Z328,Z3986,Z328,Z328⟩,(R u18 Z981 18),(R u34 Z1815 34),Z2965⟩,⟨⟨Z520,Z4066,Z520,Z520⟩,Z1182,Z2068,Z3437⟩,⟨⟨Z665,Z4160,Z665,Z665⟩,Z1337,(R u109 Z2307 109),Z3704⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3931,(R u65 Z130 65),(R u65 Z130 65)⟩,Z823,(R (R Z1628 u31 31) u64 64),Z2732⟩,⟨⟨Z383,Z4012,Z383,Z383⟩,Z1021,(R u34 Z1906 34),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z547,Z4090,Z547,Z547⟩,Z1213,(R u34 Z2134 34),Z3495⟩,⟨Z715,Z1398,(R u109 Z2359 109),Z3773⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3950,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z902 82),(R u34 (R u1 Z1666 1) 34),(R Z2804 u126 126)⟩,⟨⟨(R u1 Z411 1),Z4030,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1077 18),(R u98 Z1950 98),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z605,Z4118,Z605,Z605⟩,Z1234,(R u123 Z2199 123),Z3560⟩,⟨Z752,Z1428,(R (R Z2482 u111 111) u128 128),Z3831⟩⟩,⟨⟨⟨Z262,Z3968,Z262,Z262⟩,Z938,(R u98 Z1740 98),Z2912⟩,⟨⟨(R u65 Z452 65),Z4048,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1119 82),Z2030,Z3319⟩,⟨⟨Z645,Z4144,Z645,Z645⟩,(R u18 Z1293 18),Z2242,Z3632⟩,⟨Z785,(R u61 Z1467 61),(R u98 (R u82 Z2577 82) 98),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3897,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z790,(R Z1494 u95 95),Z2604⟩,⟨⟨(R Z296 u66 66),Z3975,(R Z296 u66 66),(R Z296 u66 66)⟩,Z951,(R u39 Z1763 39),(R u61 Z2930 61)⟩,⟨⟨Z491,Z4054,Z491,Z491⟩,(R (R Z1151 u31 31) u55 55),Z2054,Z3328⟩,⟨⟨(R u109 Z651 109),Z4149,(R u109 Z651 109),(R u109 Z651 109)⟩,(R u18 Z1305 18),Z2258,Z3641⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3917 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,Z812,Z1528,Z2679⟩,⟨⟨Z340,Z3995,Z340,Z340⟩,(R u18 Z986 18),(R u98 Z1838 98),Z2990⟩,⟨⟨Z529,Z4073,Z529,Z529⟩,Z1189,(R u109 Z2102 109),Z3452⟩,⟨⟨Z694,Z4165,Z694,Z694⟩,(R (R Z1364 u31 31) u59 59),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3722⟩⟩,⟨⟨⟨Z174,Z3937,Z174,Z174⟩,(R u18 (R u1 Z838 1) 18),Z1643,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z389,Z4017,Z389,Z389⟩,Z1053,(R u34 Z1922 34),(R u123 Z3068 123)⟩,⟨⟨Z557,Z4095,Z557,Z557⟩,Z1218,(R u98 Z2154 98),Z3517⟩,⟨Z720,Z1403,(R Z2381 u126 126),Z3791⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3957,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z910 82),(R u98 (R u65 Z1694 65) 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4035,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1088 18),Z2011,(R u61 (R Z3149 u45 45) 61)⟩,⟨⟨Z613,(R Z4123 u126 126),Z613,Z613⟩,Z1267,Z2226,Z3578⟩,⟨(R (R Z774 u95 95) u111 111),Z1438,Z2488,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3902,(R u65 Z27 65),(R u65 Z27 65)⟩,Z794,(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨(R u39 Z309 39),Z3979,(R u39 Z309 39),(R u39 Z309 39)⟩,Z966,Z1799,(R u123 Z2941 123)⟩,⟨⟨(R Z510 u66 66),Z4059,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1158,(R Z2058 u103 103),Z3339⟩,⟨⟨Z656,Z4153,Z656,Z656⟩,(R u82 Z1322 82),Z2265,Z3680⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3922,(R u65 Z116 65),(R u65 Z116 65)⟩,Z816,Z1538,Z2692⟩,⟨⟨(R Z352 u103 103),Z4002,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u82 Z1000 82),Z1850,(R Z3016 u126 126)⟩,⟨⟨Z539,Z4077,Z539,Z539⟩,Z1197,Z2117,Z3464⟩,⟨Z702,(R u123 Z1371 123),Z2341,Z3759⟩⟩,⟨⟨⟨Z185,Z3942,Z185,Z185⟩,(R u82 (R u65 Z864 65) 82),(R Z1653 u95 95),Z2753⟩,⟨⟨Z400,Z4021,Z400,Z400⟩,Z1064,(R u98 Z1937 98),Z3091⟩,⟨⟨Z574,Z4099,Z574,Z574⟩,Z1225,(R u98 Z2161 98),Z3536⟩,⟨Z726,Z1412,(R (R Z2458 u47 47) u64 64),Z3800⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3961,(R u65 Z233 65),(R u65 Z233 65)⟩,Z917,(R u98 Z1730 98),Z2901⟩,⟨⟨(R u65 Z437 65),Z4041,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1103 82),(R u39 Z2016 39),(R u61 Z3185 61)⟩,⟨⟨Z617,Z4136,Z617,Z617⟩,Z1280,Z2230,Z3614⟩,⟨Z778,Z1444,Z2538,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3907,(R u65 Z31 65),(R u65 Z31 65)⟩,Z804,Z1510,(R Z2643 u119 119)⟩,⟨⟨Z317,Z3983,Z317,Z317⟩,(R u18 Z971 18),(R u34 Z1811 34),(R u123 Z2954 123)⟩,⟨⟨Z516,Z4063,Z516,Z516⟩,(R (R Z1179 u95 95) u119 119),(R Z2062 u103 103),Z3359⟩,⟨⟨(R u109 Z660 109),(R Z4157 u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u82 Z1329 82),Z2269,Z3688⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3926,(R u65 Z127 65),(R u65 Z127 65)⟩,Z820,(R Z1551 u126 126),(R u61 Z2705 61)⟩,⟨⟨Z378,Z4009,Z378,Z378⟩,(R u82 Z1010 82),(R u109 Z1887 109),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z544,Z4085,Z544,Z544⟩,Z1210,(R u34 Z2128 34),Z3489⟩,⟨Z706,Z1394,Z2345,Z3764⟩⟩,⟨⟨⟨Z194,Z3946,Z194,Z194⟩,(R u18 Z896 18),(R (R Z1657 u95 95) u128 128),Z2782⟩,⟨⟨Z404,Z4027,Z404,Z404⟩,Z1072,(R u98 Z1944 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z594,Z4115,Z594,Z594⟩,Z1229,(R (R Z2193 u47 47) u59 59),Z3543⟩,⟨(R (R Z748 u31 31) u47 47),Z1423,Z2472,Z3828⟩⟩,⟨⟨⟨Z244,Z3965,Z244,Z244⟩,Z935,(R u98 Z1736 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4045,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1113 82),(R u39 Z2020 39),(R Z3203 u64 64)⟩,⟨⟨Z621,(R Z4140 u126 126),Z621,Z621⟩,Z1287,Z2236,Z3618⟩,⟨Z782,(R u61 Z1457 61),(R u34 (R u18 Z2557 18) 34),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3913,(R u1 Z89 1),(R u1 Z89 1)⟩,Z808,Z1515,Z2656⟩,⟨⟨Z329,Z3987,Z329,Z329⟩,(R u18 Z982 18),(R u98 Z1826 98),Z2966⟩,⟨⟨Z522,Z4068,Z522,Z522⟩,Z1184,(R Z2089 u45 45),Z3439⟩,⟨⟨Z671,(R Z4161 u126 126),Z671,Z671⟩,Z1341,(R u109 Z2309 109),Z3706⟩⟩,⟨⟨⟨Z139,Z3933,Z139,Z139⟩,Z824,(R (R Z1629 u31 31) u64 64),Z2733⟩,⟨⟨Z385,Z4013,Z385,Z385⟩,Z1023,(R u34 Z1910 34),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z550,Z4091,Z550,Z550⟩,Z1214,(R u34 Z2135 34),Z3496⟩,⟨Z716,Z1399,(R u109 Z2362 109),Z3774⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3952,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z903 82),(R u34 (R u1 Z1668 1) 34),(R Z2805 u126 126)⟩,⟨⟨(R u1 Z414 1),Z4031,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1081 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z606,Z4119,Z606,Z606⟩,Z1235,(R u123 Z2212 123),Z3561⟩,⟨Z761,Z1432,(R (R Z2484 u111 111) u128 128),Z3832⟩⟩,⟨⟨⟨Z275,Z3970,Z275,Z275⟩,Z940,(R u98 Z1742 98),(R u61 Z2917 61)⟩,⟨⟨Z455,(R Z4049 u126 126),Z455,Z455⟩,(R u82 Z1120 82),Z2031,Z3321⟩,⟨⟨Z646,Z4145,Z646,Z646⟩,(R u18 Z1297 18),Z2250,Z3633⟩,⟨Z786,Z1478,(R u98 (R u82 Z2583 82) 98),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3899,(R u65 Z24 65),(R u65 Z24 65)⟩,Z791,(R (R Z1495 u95 95) u125 125),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R Z298 u66 66),Z3976,(R Z298 u66 66),(R Z298 u66 66)⟩,Z960,Z1781,(R u61 Z2931 61)⟩,⟨⟨Z497,Z4056,Z497,Z497⟩,(R (R Z1153 u31 31) u55 55),Z2055,Z3333⟩,⟨⟨Z652,Z4150,Z652,Z652⟩,(R u18 Z1306 18),Z2259,Z3661⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3918,(R u1 Z101 1),(R u1 Z101 1)⟩,Z813,Z1529,Z2680⟩,⟨⟨Z343,Z3996,Z343,Z343⟩,(R u82 Z997 82),(R u98 Z1839 98),Z2994⟩,⟨⟨Z530,Z4074,Z530,Z530⟩,Z1190,(R u109 Z2103 109),Z3460⟩,⟨⟨Z695,(R Z4166 u126 126),Z695,Z695⟩,(R (R Z1366 u31 31) u59 59),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3724⟩⟩,⟨⟨⟨Z175,Z3938,Z175,Z175⟩,(R u18 (R u1 Z840 1) 18),Z1644,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z391,Z4018,Z391,Z391⟩,Z1057,(R u34 Z1924 34),Z3071⟩,⟨⟨Z562,Z4096,Z562,Z562⟩,Z1222,(R u98 Z2157 98),Z3521⟩,⟨Z721,Z1404,Z2435,Z3792⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3958,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z912 82),(R u98 (R u65 Z1695 65) 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4036,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1089 18),(R u39 Z2013 39),(R u61 Z3182 61)⟩,⟨⟨Z614,Z4133,Z614,Z614⟩,Z1268,Z2227,Z3579⟩,⟨(R (R Z775 u95 95) u111 111),Z1439,Z2513,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3903,(R u65 Z28 65),(R u65 Z28 65)⟩,Z795,Z1500,Z2624⟩,⟨⟨(R u39 Z310 39),(R Z3980 u126 126),(R u39 Z310 39),(R u39 Z310 39)⟩,Z967,(R u34 Z1801 34),(R u123 Z2942 123)⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,Z1161,(R Z2059 u103 103),Z3341⟩,⟨⟨(R u109 Z657 109),Z4154,(R u109 Z657 109),(R u109 Z657 109)⟩,(R u82 Z1323 82),Z2266,Z3683⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3923,(R u65 Z117 65),(R u65 Z117 65)⟩,Z817,Z1540,Z2694⟩,⟨⟨Z353,Z4004,Z353,Z353⟩,(R u82 Z1007 82),Z1852,(R Z3017 u126 126)⟩,⟨⟨Z541,(R Z4078 u126 126),Z541,Z541⟩,Z1199,(R u34 Z2119 34),Z3465⟩,⟨Z703,Z1381,Z2342,Z3760⟩⟩,⟨⟨⟨Z186,Z3943,Z186,Z186⟩,(R u82 (R u65 Z866 65) 82),(R (R Z1654 u95 95) u128 128),Z2767⟩,⟨⟨Z401,Z4023,Z401,Z401⟩,Z1065,(R u98 Z1938 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z588,Z4100,Z588,Z588⟩,Z1226,Z2170,Z3539⟩,⟨Z735,Z1413,(R (R Z2459 u47 47) u64 64),Z3813⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3962,(R u65 Z237 65),(R u65 Z237 65)⟩,Z922,(R u98 Z1731 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4042,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1107 82),(R u39 Z2017 39),(R u61 Z3187 61)⟩,⟨⟨Z618,Z4137,Z618,Z618⟩,Z1282,Z2231,Z3615⟩,⟨Z779,Z1447,Z2539,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3909,(R u65 Z32 65),(R u65 Z32 65)⟩,Z805,Z1512,Z2647⟩,⟨⟨(R u39 Z318 39),Z3984,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u18 Z972 18),(R u34 Z1812 34),Z2958⟩,⟨⟨Z518,(R Z4064 u126 126),Z518,Z518⟩,(R (R Z1180 u95 95) u119 119),Z2064,Z3395⟩,⟨⟨(R u109 Z663 109),Z4158,(R u109 Z663 109),(R u109 Z663 109)⟩,(R u82 Z1331 82),Z2270,Z3697⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3927,(R u65 Z128 65),(R u65 Z128 65)⟩,Z821,(R Z1552 u126 126),(R u61 Z2708 61)⟩,⟨⟨Z380,Z4010,Z380,Z380⟩,(R u82 Z1011 82),(R u109 Z1898 109),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z545,Z4086,Z545,Z545⟩,Z1211,(R u34 Z2131 34),Z3491⟩,⟨Z713,Z1395,(R u109 Z2356 109),Z3765⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3947,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 (R Z900 u2 2) 18),Z1659,Z2783⟩,⟨⟨Z405,Z4028,Z405,Z405⟩,Z1075,(R u98 Z1948 98),(R Z3123 u128 128)⟩,⟨⟨Z595,Z4116,Z595,Z595⟩,Z1230,(R (R Z2195 u47 47) u59 59),Z3553⟩,⟨(R (R Z749 u31 31) u47 47),Z1425,Z2474,Z3829⟩⟩,⟨⟨⟨Z249,Z3966,Z249,Z249⟩,Z936,(R u98 Z1737 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4046,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1114 82),(R u39 Z2021 39),Z3317⟩,⟨⟨Z632,Z4141,Z632,Z632⟩,Z1288,Z2240,Z3619⟩,⟨Z783,(R u61 Z1465 61),(R u34 (R u18 Z2560 18) 34),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3914,(R u1 Z90 1),(R u1 Z90 1)⟩,Z809,Z1516,Z2670⟩,⟨⟨Z331,Z3988,Z331,Z331⟩,(R u18 Z983 18),(R u98 Z1828 98),Z2969⟩,⟨⟨Z524,Z4070,Z524,Z524⟩,Z1185,(R u109 Z2091 109),Z3441⟩,⟨⟨Z677,Z4162,Z677,Z677⟩,Z1344,(R u109 Z2311 109),Z3716⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3934,(R Z165 u2 2),(R Z165 u2 2)⟩,Z827,(R (R Z1630 u31 31) u64 64),Z2736⟩,⟨⟨Z386,Z4014,Z386,Z386⟩,Z1026,(R u34 Z1912 34),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z551,Z4092,Z551,Z551⟩,Z1215,(R u34 Z2137 34),Z3500⟩,⟨Z717,Z1400,(R u109 Z2364 109),Z3784⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3954,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z906 82),(R u34 (R u1 Z1669 1) 34),Z2859⟩,⟨⟨(R u1 Z417 1),Z4032,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1082 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z607,Z4120,Z607,Z607⟩,Z1239,(R Z2218 u111 111),Z3572⟩,⟨(R Z771 u95 95),Z1433,(R (R Z2485 u111 111) u128 128),Z3847⟩⟩,⟨⟨⟨Z287,Z3972,Z287,Z287⟩,Z948,(R u98 (R Z1745 u66 66) 98),(R u61 Z2918 61)⟩,⟨⟨Z471,Z4050,Z471,Z471⟩,(R u82 Z1121 82),Z2051,Z3324⟩,⟨⟨Z647,Z4146,Z647,Z647⟩,(R u18 Z1299 18),Z2253,Z3635⟩,⟨Z787,Z1479,(R u98 (R u82 Z2586 82) 98),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,Z792,(R (R Z1496 u95 95) u125 125),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z300,Z3977,Z300,Z300⟩,Z961,(R Z1794 u103 103),Z2932⟩,⟨⟨Z498,Z4057,Z498,Z498⟩,(R (R Z1154 u31 31) u55 55),Z2056,Z3335⟩,⟨⟨(R u109 Z653 109),(R Z4151 u126 126),(R u109 Z653 109),(R u109 Z653 109)⟩,(R u82 Z1316 82),Z2261,Z3665⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3919,(R u1 Z102 1),(R u1 Z102 1)⟩,Z814,Z1532,Z2690⟩,⟨⟨(R Z348 u103 103),Z3999,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u82 Z998 82),(R u98 Z1840 98),Z3001⟩,⟨⟨Z531,Z4075,Z531,Z531⟩,Z1191,(R u109 Z2109 109),Z3462⟩,⟨⟨Z700,(R Z4167 u126 126),Z700,Z700⟩,(R (R Z1367 u31 31) u59 59),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3756⟩⟩,⟨⟨⟨Z176,(R Z3939 u126 126),Z176,Z176⟩,(R u82 (R u65 Z859 65) 82),Z1646,(R Z2751 u125 125)⟩,⟨⟨Z395,Z4019,Z395,Z395⟩,Z1058,(R u98 Z1932 98),Z3086⟩,⟨⟨Z564,Z4097,Z564,Z564⟩,Z1223,(R u98 Z2158 98),Z3524⟩,⟨Z723,Z1406,Z2453,Z3794⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3959,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z914 82),(R u34 Z1723 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4037,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1093 18),(R u39 Z2014 39),(R u61 Z3183 61)⟩,⟨⟨Z615,Z4134,Z615,Z615⟩,Z1273,Z2228,Z3602⟩,⟨(R (R Z776 u95 95) u111 111),Z1440,Z2525,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3904,(R u65 Z29 65),(R u65 Z29 65)⟩,Z796,Z1503,(R u123 Z2635 123)⟩,⟨⟨Z314,Z3981,Z314,Z314⟩,Z969,(R u34 Z1802 34),(R u123 Z2952 123)⟩,⟨⟨Z513,Z4061,Z513,Z513⟩,Z1167,(R Z2060 u103 103),Z3351⟩,⟨⟨Z658,Z4155,Z658,Z658⟩,(R u82 Z1325 82),Z2267,Z3684⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3924,(R u65 Z125 65),(R u65 Z125 65)⟩,Z818,Z1547,Z2697⟩,⟨⟨Z374,Z4006,Z374,Z374⟩,(R u82 Z1008 82),(R Z1877 u45 45),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z542,Z4081,Z542,Z542⟩,Z1200,(R u34 Z2122 34),Z3467⟩,⟨Z704,(R u123 Z1383 123),Z2343,Z3762⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3944,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z890 18),(R (R Z1655 u95 95) u128 128),Z2768⟩,⟨⟨Z402,Z4025,Z402,Z402⟩,Z1069,(R u98 Z1942 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z590,(R Z4101 u126 126),Z590,Z590⟩,Z1227,Z2174,Z3540⟩,⟨(R Z745 u31 31),Z1414,(R (R Z2460 u47 47) u64 64),Z3823⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3963,(R u65 Z238 65),(R u65 Z238 65)⟩,Z926,(R u98 Z1732 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4043,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1108 82),(R u39 Z2018 39),Z3195⟩,⟨⟨Z619,Z4138,Z619,Z619⟩,Z1285,Z2233,Z3616⟩,⟨Z780,(R u61 Z1454 61),Z2541,Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3911,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z806,Z1513,Z2652⟩,⟨⟨(R u39 Z320 39),Z3985,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u18 Z974 18),(R u34 Z1813 34),(R Z2963 u125 125)⟩,⟨⟨Z519,Z4065,Z519,Z519⟩,(R (R Z1181 u95 95) u119 119),Z2067,Z3397⟩,⟨⟨(R u109 Z664 109),Z4159,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u82 Z1332 82),Z2273,Z3703⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3929,(R u65 Z129 65),(R u65 Z129 65)⟩,Z822,Z1606,(R u61 Z2720 61)⟩,⟨⟨Z382,Z4011,Z382,Z382⟩,(R u82 Z1012 82),(R Z1901 u103 103),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z546,Z4088,Z546,Z546⟩,Z1212,(R u34 Z2132 34),Z3493⟩,⟨Z714,Z1397,(R u109 Z2357 109),Z3771⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3948,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z901 82),(R u34 (R u1 Z1663 1) 34),Z2795⟩,⟨⟨Z406,Z4029,Z406,Z406⟩,Z1076,(R u98 Z1949 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z601,Z4117,Z601,Z601⟩,Z1231,(R (R Z2196 u47 47) u59 59),Z3559⟩,⟨(R (R Z750 u31 31) u47 47),Z1426,Z2476,Z3830⟩⟩,⟨⟨⟨Z261,Z3967,Z261,Z261⟩,Z937,(R u98 Z1739 98),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4047,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1115 82),Z2025,Z3318⟩,⟨⟨(R Z643 u45 45),Z4142,(R Z643 u45 45),(R Z643 u45 45)⟩,(R u18 Z1290 18),Z2241,Z3620⟩,⟨Z784,(R u61 Z1466 61),(R u34 (R u18 Z2561 18) 34),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3915,(R u1 Z91 1),(R u1 Z91 1)⟩,Z810,Z1525,Z2673⟩,⟨⟨Z332,Z3991,Z332,Z332⟩,(R u18 Z984 18),(R u98 Z1836 98),Z2977⟩,⟨⟨Z525,Z4071,Z525,Z525⟩,Z1186,(R u109 Z2096 109),Z3445⟩,⟨⟨Z678,Z4163,Z678,Z678⟩,Z1349,(R u109 Z2320 109),Z3719⟩⟩,⟨⟨⟨Z172,Z3935,Z172,Z172⟩,(R u18 (R u1 Z833 1) 18),(R (R Z1631 u31 31) u64 64),Z2745⟩,⟨⟨Z387,(R Z4015 u126 126),Z387,Z387⟩,Z1048,(R u34 Z1916 34),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z555,Z4093,Z555,Z555⟩,Z1216,(R u98 Z2145 98),Z3505⟩,⟨Z718,Z1401,Z2368,Z3787⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3955,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z907 82),(R u98 (R u65 Z1689 65) 98),Z2878⟩,⟨⟨(R u1 Z420 1),(R Z4033 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1083 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z611,Z4121,Z611,Z611⟩,Z1260,Z2223,Z3575⟩,⟨(R Z772 u111 111),Z1436,(R (R Z2486 u111 111) u128 128),Z3848⟩⟩,⟨⟨⟨Z288,Z3973,Z288,Z288⟩,Z949,Z1746,(R u61 Z2919 61)⟩,⟨⟨Z472,Z4051,Z472,Z472⟩,Z1126,Z2052,Z3325⟩,⟨⟨(R u109 Z648 109),Z4147,(R u109 Z648 109),(R u109 Z648 109)⟩,(R u18 Z1302 18),Z2254,Z3637⟩,⟨Z788,Z1481,(R u98 (R u82 Z2587 82) 98),Z3895⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
