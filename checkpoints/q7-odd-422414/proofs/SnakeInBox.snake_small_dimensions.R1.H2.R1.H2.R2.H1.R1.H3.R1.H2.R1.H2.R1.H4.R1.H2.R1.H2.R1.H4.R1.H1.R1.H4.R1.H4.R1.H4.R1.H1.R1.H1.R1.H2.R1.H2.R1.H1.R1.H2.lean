import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2573631 : Store4 := (node (node (node (node (node (lf 155659) (lf 1360113478899417102) (lf 14564368533) (lf 3350935)) (node (lf 116560313417877) (lf 1499191) (lf 53332555816989) (lf 3277173)) (node (lf 8117288054694580748428) (lf 35738221912093) (lf 7315742763) (lf 131953610063926)) (node (lf 1368103) (lf 15705260235) (lf 942187) (lf 1368103))) (node (node (lf 13490069641) (lf 35737416572945) (lf 1777753) (lf 3342667)) (node (lf 118209782161559) (lf 1515577) (lf 1843297) (lf 95667175669776)) (node (lf 87971601760398) (lf 1441187618644951072) (lf 131957301805228) (lf 128655746220096)) (node (lf 15503646887) (lf 14832738445) (lf 3227907) (lf 15503646887))) (node (node (lf 25840603766799) (lf 132504104607889) (lf 136904298930391) (lf 3244381)) (node (lf 7969822190145161576584) (lf 106115288719513) (lf 16242262243) (lf 117657945423896)) (node (lf 53328528777233) (lf 6912925767) (lf 63228563054643) (lf 131956428636256)) (node (lf 8560118009301034123400) (lf 123709085556881) (lf 3359007) (lf 8560118009301034123400))) (node (node (lf 7674638247921714299016) (lf 4094074931) (lf 6241869899) (lf 3539303)) (node (lf 119857371906203) (lf 3959840811) (lf 66527500755017) (lf 105563719991326)) (node (lf 88521223381137) (lf 14564270279) (lf 136905641320629) (lf 88521223381137)) (node (lf 7315267629) (lf 133605361377491) (lf 3244331) (lf 7315267629)))) (node (node (node (lf 1368201) (lf 792729753094504590) (lf 9003002018649834406036) (lf 3506497)) (node (lf 30238650343447) (lf 1396146674501730326) (lf 123709890978005) (lf 3424633)) (node (lf 8117414157133615890572) (lf 106115557187741) (lf 129758144512202) (lf 117660227125306)) (node (lf 1324087980348211239) (lf 7315497035) (lf 876603) (lf 1324087980348211239))) (node (node (lf 110511187435657) (lf 97318524526737) (lf 53332287348761) (lf 3490127)) (node (lf 14429905047) (lf 35737953558569) (lf 1585320401054597152) (lf 119856431841296)) (node (lf 18144022470673) (lf 12953526433) (lf 1657386792527724592) (lf 123159664394326)) (node (lf 3825606697) (lf 183623811153990) (lf 3350935) (lf 3825606697))) (node (node (lf 3154370575) (lf 1466419) (lf 136903762043033) (lf 3473761)) (node (lf 17044376608779) (lf 136901614297241) (lf 1612345848116297766) (lf 131951596797976)) (node (lf 53330676293657) (lf 15503794375) (lf 134706483585203) (lf 131956831289446)) (node (lf 102816082665643) (lf 132506252353681) (lf 3522847) (lf 102816082665643))) (node (node (lf 1543675923) (lf 7852204085) (lf 6107521051) (lf 3342697)) (node (lf 85837127663781805736280084) (lf 103916399648923) (lf 13282196226605859799080) (lf 131951999451166)) (node (lf 123705863938193) (lf 15638143177) (lf 66528306077753) (lf 123705863938193)) (node (lf 11611234445) (lf 1744981) (lf 3440943) (lf 11611234445)))) (node (node (node (lf 1630351) (lf 96218677297294) (lf 1540279456911474710) (lf 3195205)) (node (lf 47830836371475) (lf 101717107859607) (lf 121510733389981) (lf 3162491)) (node (lf 1288047087694594070) (lf 106115557073053) (lf 129207784521898) (lf 128655343566906)) (node (lf 11745435815) (lf 14027432139) (lf 2040033) (lf 11745435815))) (node (node (lf 2885902347) (lf 132503030849705) (lf 53332287332377) (lf 3293523)) (node (lf 101715094462613) (lf 66524279136297) (lf 15101272273) (lf 131951059927056)) (node (lf 35736342749209) (lf 696397) (lf 1085497268139327664) (lf 1753174)) (node (lf 12416524455) (lf 1712209) (lf 3547567) (lf 12416524455))) (node (node (lf 11745353871) (lf 133602945179827) (lf 136904298930377) (lf 3162467)) (node (lf 32437673615371) (lf 136902151184537) (lf 127558852821190) (lf 102265050841116)) (node (lf 106113677910173) (lf 5436416071) (lf 134156727763122) (lf 136355146301546)) (node (lf 102266259734699) (lf 1080987069898621072) (lf 3260709) (lf 102266259734699))) (node (node (lf 5570224147) (lf 12148170901) (lf 120410684874907) (lf 3375473)) (node (lf 121506572230805) (lf 103366643826842) (lf 136904835915977) (lf 131953073193006)) (node (lf 8265006124671624773784) (lf 1663051) (lf 1693419988130136120) (lf 8265006124671624773784)) (node (lf 15906250925) (lf 7852466261) (lf 3277107) (lf 15906250925)))) (node (node (node (lf 891803995751956616) (lf 35737416622097) (lf 972895731106496662) (lf 3342661)) (node (lf 100615985504407) (lf 101167352135830) (lf 1008927827197329564) (lf 3383707)) (node (lf 88521357615255) (lf 1581121) (lf 132507057873069) (lf 117660629778496)) (node (lf 15503532199) (lf 14832771277) (lf 1843393) (lf 15503532199))) (node (node (lf 112710479126669) (lf 106114751766673) (lf 123709622509781) (lf 3473751)) (node (lf 119309428007049) (lf 106115288719541) (lf 194621209395299) (lf 86871619387416)) (node (lf 53330676293663) (lf 1745101) (lf 7852679219) (lf 131956025983066)) (node (lf 15637815465) (lf 7584096337) (lf 3424537) (lf 15637815465))) (node (node (lf 114910844559501) (lf 133053122248883) (lf 9150593986187843240136) (lf 3359079)) (node (lf 120407194837147) (lf 1531963) (lf 127008761233574) (lf 131951865233436)) (node (lf 123705863954585) (lf 7047159881) (lf 66528306159669) (lf 1966192)) (node (lf 3288703019) (lf 12470512453668838203410) (lf 3211559) (lf 3288703019))) (node (node (lf 46731190542357) (lf 16443187381) (lf 120410617757850) (lf 3506545)) (node (lf 103914386137229) (lf 35738222026805) (lf 1080992019110232232) (lf 117659958689846)) (node (lf 1417385) (lf 12175328519691929477130) (lf 16712016089) (lf 1417385)) (node (lf 8707709976289488486540) (lf 16443416787) (lf 3473719) (lf 8707709976289488486540))))) (node (node (node (node (lf 17314234378) (lf 1360113478899384334) (lf 16443482325) (lf 3375425)) (node (lf 1237015) (lf 31339772698647) (lf 53332555767837) (lf 3309941)) (node (lf 8117414157133615939732) (lf 11658617006051033448476) (lf 130307900334251) (lf 136351656640566)) (node (lf 30239724216359) (lf 1679437) (lf 942171) (lf 30239724216359))) (node (node (lf 11342651529) (lf 62126769446953) (lf 53332287348821) (lf 3359055)) (node (lf 12282224791) (lf 35737953558581) (lf 1585320401323098192) (lf 100065222246416)) (node (lf 87421510402190) (lf 12953559225) (lf 1974385) (lf 131954281152576)) (node (lf 3288670247) (lf 15906480269) (lf 3285391) (lf 3288670247))) (node (node (lf 2080514063) (lf 8855301943827497320616) (lf 123709622509721) (lf 3318163)) (node (lf 7969822190145161560200) (lf 136902151184567) (lf 1892455) (lf 119856968712216)) (node (lf 53330676293661) (lf 1468229559387750471) (lf 13651113095330339110962) (lf 136354475212896)) (node (lf 1400875) (lf 132505178579089) (lf 3440927) (lf 1400875))) (node (node (lf 7674638256168252850316) (lf 7852171315) (lf 6241869851) (lf 3178857)) (node (lf 119859250954395) (lf 3959840795) (lf 66527500754985) (lf 117658348077086)) (node (lf 106113677893785) (lf 15638012103) (lf 134706483601589) (lf 106113677893785)) (node (lf 7315365933) (lf 119861130461395) (lf 3309867) (lf 7315365933)))) (node (node (node (lf 1630345) (lf 96768768688294) (lf 1761367) (lf 3522881)) (node (lf 47830836387863) (lf 1396146124410372118) (lf 123709890977997) (lf 3449251)) (node (lf 1302559) (lf 103916399665309) (lf 129758144512170) (lf 119859250413626)) (node (lf 1324114368627277863) (lf 6241787981) (lf 745531) (lf 1324114368627277863))) (node (node (lf 1812062219) (lf 132503030849709) (lf 66526426882121) (lf 3539279)) (node (lf 1253401) (lf 35737953558553) (lf 15101305049) (lf 123154966773776)) (node (lf 35736342749213) (lf 12953460897) (lf 1657386792259289136) (lf 126458199326806)) (node (lf 7046832169) (lf 183623811153934) (lf 3449251) (lf 7046832169))) (node (node (lf 10671497359) (lf 63225610018867) (lf 136904298930389) (lf 3490145)) (node (lf 32437673631771) (lf 106115288703129) (lf 1612345848116068390) (lf 136349643374616)) (node (lf 53330676293649) (lf 15503909063) (lf 133605898215603) (lf 136354877866086)) (node (lf 129204361732267) (lf 1080987069898653896) (lf 3178789) (lf 129204361732267))) (node (node (lf 3422724115) (lf 7852236853) (lf 12765561280206010400794) (lf 3244397)) (node (lf 88521223397525) (lf 103916399583387) (lf 136905372803303) (lf 136350046027806)) (node (lf 123708011454621) (lf 14564270217) (lf 66527500640313) (lf 123708011454621)) (node (lf 15906218155) (lf 6241820755) (lf 3457327) (lf 15906218155)))) (node (node (node (lf 1368215) (lf 1450033) (lf 1540279456911376406) (lf 3227973)) (node (lf 47832446984211) (lf 100617327796375) (lf 123709890928797) (lf 3187075)) (node (lf 1288047087694594062) (lf 864795044787683500) (lf 1941613) (lf 131953878499386)) (node (lf 127005338443943) (lf 14832738507) (lf 2040001) (lf 127005338443943))) (node (node (lf 5033385995) (lf 106114751783057) (lf 66526963769417) (lf 3342675)) (node (lf 119307280490633) (lf 66524279136281) (lf 15101272225) (lf 136349106503696)) (node (lf 53328528793625) (lf 178126521466952) (lf 1990771) (lf 123159932829786)) (node (lf 15637749927) (lf 6510223437) (lf 3383707) (lf 15637749927))) (node (node (lf 1187857) (lf 133603213615283) (lf 123709622395033) (lf 3228003)) (node (lf 50029859659787) (lf 136901614182553) (lf 127558852821158) (lf 105563585773596)) (node (lf 123705863954589) (lf 7047028807) (lf 133605831098546) (lf 1917034)) (node (lf 128654538801323) (lf 1728595) (lf 3309861) (lf 128654538801323))) (node (node (lf 3422773267) (lf 16443154611) (lf 120960977617098) (lf 3441009)) (node (lf 103914386186381) (lf 103366643761306) (lf 136904835915945) (lf 1425454)) (node (lf 8265006124671490523280) (lf 6107537483) (lf 1693419987324829752) (lf 8265006124671490523280)) (node (lf 12684992653) (lf 7852499029) (lf 3309875) (lf 12684992653)))) (node (node (node (lf 1188989886728962057) (lf 62126769446959) (lf 118761685926038) (lf 3211591)) (node (lf 118208171548823) (lf 828762948696850582) (lf 1008927827197264028) (lf 83572547584016)) (node (lf 720663361889681550) (lf 1441187618913452080) (lf 130307900154029) (lf 119859653066816)) (node (lf 12282355879) (lf 15906513101) (lf 136355549806784) (lf 12282355879))) (node (node (lf 112161729937549) (lf 132503030833297) (lf 136903762043093) (lf 3490135)) (node (lf 6789122479188201341064) (lf 101717107974297) (lf 133606435250403) (lf 100065759117336)) (node (lf 35736342732825) (lf 14228750536) (lf 64329148424243) (lf 136354072559706)) (node (lf 12416524425) (lf 6510223377) (lf 3490073) (lf 12416524425))) (node (node (lf 114910844690577) (lf 133053390684339) (lf 9150593986187708924056) (lf 3424615)) (node (lf 120409073885339) (lf 4094124083) (lf 1908841) (lf 1277980)) (node (lf 106113677910161) (lf 5973286921) (lf 66528305913909) (lf 1982578)) (node (lf 4094009387) (lf 120410953392339) (lf 3309863) (lf 4094009387))) (node (node (lf 99516339658901) (lf 12685058197) (lf 1810525) (lf 3539313)) (node (lf 121506572181645) (lf 35738222026797) (lf 1117020816129196200) (lf 123157516910646)) (node (lf 1482921) (lf 129207314784459) (lf 16712016057) (lf 1482921)) (node (lf 1433647) (lf 14295916693) (lf 3506487) (lf 1433647))))) (node (node (node (node (lf 1171593) (lf 1360112928808026126) (lf 14832803989) (lf 3440961)) (node (lf 17044108140563) (lf 1396146674501828646) (lf 53332555702301) (lf 3252619)) (node (lf 8117414157133615939724) (lf 106115557187765) (lf 130307900137643) (lf 1490998)) (node (lf 56628540153895) (lf 5436448843) (lf 942139) (lf 56628540153895))) (node (node (lf 13490135177) (lf 62126769446929) (lf 53332287348809) (lf 3440975)) (node (lf 14429708439) (lf 31339772813337) (lf 1585320401323098144) (lf 102264245534736)) (node (lf 1318945) (lf 12953559201) (lf 1657386792527921232) (lf 136352327729216)) (node (lf 3825541159) (lf 8707854109071898132620) (lf 3293443) (lf 3825541159))) (node (node (lf 3154255887) (lf 8855234388183685070992) (lf 136903762043081) (lf 3375457)) (node (lf 1269787) (lf 101717107875993) (lf 57731273252903) (lf 123155503644696)) (node (lf 35736342700049) (lf 127008023060679) (lf 134706483716307) (lf 1835104)) (node (lf 58827026571307) (lf 123709085524113) (lf 3473695) (lf 58827026571307))) (node (node (lf 7674638256168252850312) (lf 4094107701) (lf 6107586635) (lf 3211625)) (node (lf 119859250970779) (lf 3959775259) (lf 13282160193960348811304) (lf 123155906297886)) (node (lf 123705863938201) (lf 14564335817) (lf 136355885252788) (lf 123705863938201)) (node (lf 11879686315) (lf 133055269994707) (lf 3359023) (lf 11879686315)))) (node (node (node (lf 1237135) (lf 96768768688270) (lf 48934106488855) (lf 3547567)) (node (lf 47832447000599) (lf 101717107957927) (lf 123709890977949) (lf 3506553)) (node (lf 17044242358287) (lf 103916399599773) (lf 129758144315562) (lf 123157785346106)) (node (lf 1324114369164148775) (lf 7315529805) (lf 1702423338423107642) (lf 1324114369164148775))) (node (node (lf 2885804043) (lf 106114751783081) (lf 66526426882073) (lf 3162451)) (node (lf 84628054252200188107210772) (lf 66524816023607) (lf 15101305041) (lf 126453501706256)) (node (lf 53328528793629) (lf 869298094524989600) (lf 16175177905) (lf 131955757547606)) (node (lf 7046897705) (lf 183623811121166) (lf 3482023) (lf 7046897705))) (node (node (lf 11745239183) (lf 11289920815357093109778) (lf 123709622493337) (lf 3514795)) (node (lf 50029859676187) (lf 136901614280857) (lf 1612345298024710182) (lf 1245208)) (node (lf 88521357631641) (lf 126458200129735) (lf 134156727894226) (lf 1884262)) (node (lf 129205167038635) (lf 1008921229187940496) (lf 3195173) (lf 129205167038635))) (node (node (lf 1812127763) (lf 12416622771) (lf 121510733439179) (lf 3342701)) (node (lf 103914654638235) (lf 102816351084699) (lf 132506789404873) (lf 1294366)) (node (lf 106113677861009) (lf 15638012041) (lf 1693419988130267224) (lf 106113677861009)) (node (lf 12685025453) (lf 7852433491) (lf 3506479) (lf 12685025453)))) (node (node (node (lf 1630359) (lf 35737416622125) (lf 1540278906820018198) (lf 3260741)) (node (lf 47832447049751) (lf 828762948696850582) (lf 123709890863261) (lf 3219847)) (node (lf 1288047087694561294) (lf 851282596235411612) (lf 1639370194860736556) (lf 136351925076026)) (node (lf 12282306727) (lf 15906480331) (lf 1974497) (lf 12282306727))) (node (node (lf 5033517067) (lf 132504104607919) (lf 53332287234073) (lf 3359063)) (node (lf 119309428007061) (lf 66524816023605) (lf 1013430876934635680) (lf 1179664)) (node (lf 35736342749201) (lf 1679561) (lf 7852679267) (lf 126458467762266)) (node (lf 12416589993) (lf 7583965261) (lf 3326217) (lf 12416589993))) (node (node (lf 82209907429036952849072136) (lf 133603213631667) (lf 136904298930329) (lf 3309923)) (node (lf 85232590957988797898440714) (lf 9150449853405433594024) (lf 1044962122311188646) (lf 123155772080156)) (node (lf 88521357598865) (lf 4899528713) (lf 2007157) (lf 133057014022256)) (node (lf 128655344107691) (lf 63227757764691) (lf 3326245) (lf 128655344107691))) (node (node (lf 5570453523) (lf 12685090997) (lf 120960977617050) (lf 3457393)) (node (lf 121508719730843) (lf 102816283967642) (lf 1117024664621465800) (lf 102266795671606)) (node (lf 368681) (lf 7181393995) (lf 16712114409) (lf 368681)) (node (lf 15906349229) (lf 14564368595) (lf 3359031) (lf 15906349229)))) (node (node (node (lf 10268844169) (lf 62125695688721) (lf 118761685827734) (lf 3162443)) (node (lf 12282175639) (lf 101167352037526) (lf 995415378645057692) (lf 85771570872336)) (node (lf 87971601793174) (lf 1441187618913452064) (lf 131957302051020) (lf 123158187999296)) (node (lf 127005875364007) (lf 14027432077) (lf 3162371) (lf 127005875364007))) (node (node (lf 112161730035853) (lf 106114751733905) (lf 119311441764505) (lf 3539287)) (node (lf 7969714099905612644488) (lf 136901614297269) (lf 15705358563) (lf 102264782405656)) (node (lf 53328528777241) (lf 1630279) (lf 7718330419) (lf 1785946)) (node (lf 15637881001) (lf 7583965201) (lf 3244315) (lf 15637881001))) (node (node (lf 6493974569610265067656) (lf 1482805) (lf 1794139) (lf 3457383)) (node (lf 120409073901723) (lf 4094124075) (lf 66528037642343) (lf 100066161770526)) (node (lf 123705863954577) (lf 7047028745) (lf 1675403390463148084) (lf 2031736)) (node (lf 7315234859) (lf 133605092925651) (lf 3326247) (lf 7315234859))) (node (node (lf 117108525703317) (lf 16443220149) (lf 53332555817045) (lf 3391859)) (node (lf 121508719730837) (lf 35738222026781) (lf 1117024664621220008) (lf 126456051843126)) (node (lf 1482925) (lf 14631403723) (lf 136904835801273) (lf 1482925)) (node (lf 26941189316623) (lf 14832836821) (lf 3522871) (lf 26941189316623))))) (node (node (node (node (lf 1237129) (lf 97318524510375) (lf 16443416725) (lf 3473729)) (node (lf 30238247673875) (lf 1396146674501828630) (lf 12839352759550854397980) (lf 3375481)) (node (lf 8117414155484147122316) (lf 106115557187757) (lf 129207851638955) (lf 105565599039546)) (node (lf 56628540203047) (lf 6241755211) (lf 876635) (lf 56628540203047))) (node (node (lf 92919001391241) (lf 106114751783085) (lf 66526963769431) (lf 3457359)) (node (lf 118209782210711) (lf 66524279136309) (lf 1585320401323032608) (lf 105562780467216)) (node (lf 18144022470681) (lf 12953526449) (lf 1657386792527921200) (lf 1572928)) (node (lf 2751782921) (lf 5033746447) (lf 3326211) (lf 2751782921))) (node (node (lf 2080497675) (lf 8855301943827363070096) (lf 119311441666201) (lf 3440993)) (node (lf 17044376608787) (lf 136901614297257) (lf 1612345848116297798) (lf 126454038577176)) (node (lf 53328528744465) (lf 14430052551) (lf 134706483716275) (lf 128658296356966)) (node (lf 10994736881380184383498) (lf 132505178546321) (lf 3490079) (lf 10994736881380184383498))) (node (node (lf 7674638256168252833928) (lf 3825639445) (lf 6107586587) (lf 3309929)) (node (lf 1286173) (lf 103916399648939) (lf 13282196222757367775272) (lf 126454441230366)) (node (lf 106113677893777) (lf 15638077641) (lf 2039929) (lf 106113677893777)) (node (lf 12684992683) (lf 133055538430163) (lf 3408175) (lf 12684992683)))) (node (node (node (lf 1368207) (lf 96768768655502) (lf 1540279456911474758) (lf 3178821)) (node (lf 30238650327059) (lf 101717107957911) (lf 121510733455517) (lf 3539321)) (node (lf 10551681742394114621454) (lf 106115557138589) (lf 1062978719843958954) (lf 126456320278586)) (node (lf 100617059377319) (lf 7315628109) (lf 2040049) (lf 100617059377319))) (node (node (lf 5033287691) (lf 97318524493969) (lf 66526963769429) (lf 3277139)) (node (lf 84628054252200188107210760) (lf 31339772715033) (lf 15101304993) (lf 128652524994576)) (node (lf 18144022437905) (lf 696393) (lf 16175145137) (lf 136353804124246)) (node (lf 11879653543) (lf 183623408467982) (lf 3514795) (lf 11879653543))) (node (node (lf 96217938927759) (lf 102816619602099) (lf 136903762026649) (lf 3539297)) (node (lf 32437673615379) (lf 106115288604825) (lf 128108608643239) (lf 86871887822876)) (node (lf 88521357631633) (lf 1646665) (lf 134156727894194) (lf 131957099724906)) (node (lf 129205167055019) (lf 1080987069898653840) (lf 3227941) (lf 129205167055019))) (node (node (lf 3422740499) (lf 12685058227) (lf 121510733439131) (lf 3285391)) (node (lf 103914386186389) (lf 103366643826858) (lf 132506789404841) (lf 105564793733166)) (node (lf 123705863905425) (lf 8560262142083443769480) (lf 1693419988130267192) (lf 123705863905425)) (node (lf 11879686285) (lf 6241853525) (lf 3522863) (lf 11879686285)))) (node (node (node (lf 1630375) (lf 35737416622121) (lf 118761685926086) (lf 3293509)) (node (lf 10671562903) (lf 101167352135846) (lf 1008927827197329612) (lf 3416479)) (node (lf 1288046537603203086) (lf 864795044384964764) (lf 132507057873101) (lf 1523770)) (node (lf 127005875314855) (lf 13758980237) (lf 1974465) (lf 127005875314855))) (node (node (lf 95118293082253) (lf 132503030849681) (lf 66526963769369) (lf 3424599)) (node (lf 119309428072601) (lf 66524816023577) (lf 1859683) (lf 85772107743256)) (node (lf 53328528793617) (lf 1745097) (lf 7852679251) (lf 128657491050586)) (node (lf 11879653513) (lf 6510223433) (lf 3457297) (lf 11879653513))) (node (node (lf 114908697043081) (lf 102266796671155) (lf 136903761928345) (lf 3342691)) (node (lf 102815008792731) (lf 9150449853405299277976) (lf 127558852591782) (lf 128653330300956)) (node (lf 106113677910169) (lf 7047094345) (lf 66528306159701) (lf 136355548954736)) (node (lf 1417261) (lf 47834460741651) (lf 3162407) (lf 1417261))) (node (node (lf 29139004497941) (lf 12416622741) (lf 120960977551514) (lf 3482023)) (node (lf 121506840682645) (lf 1548349) (lf 1117024664621465768) (lf 105565330604086)) (node (lf 160532187676712) (lf 6107521035) (lf 16712114361) (lf 160532187676712)) (node (lf 15906218125) (lf 14832804051) (lf 3424567) (lf 15906218125)))) (node (node (node (lf 11342585993) (lf 62126769446957) (lf 118211594469526) (lf 3244363)) (node (lf 14429659287) (lf 100617260679318) (lf 1008927826794610844) (lf 86871082516496)) (node (lf 87971601793166) (lf 1441187618913386528) (lf 131957302050988) (lf 126456722931776)) (node (lf 15503581351) (lf 15906611405) (lf 3187075) (lf 15503581351))) (node (node (lf 1171471) (lf 132503030800529) (lf 123709622509769) (lf 3359067)) (node (lf 7969822186296669536392) (lf 106115288719529) (lf 16242229475) (lf 105563317338136)) (node (lf 35736342732817) (lf 5839069255) (lf 7718199347) (lf 126458870415456)) (node (lf 15637749897) (lf 62128917192721) (lf 3522845) (lf 15637749897))) (node (node (lf 7674566190327676371080) (lf 3825639475) (lf 6241869907) (lf 3506535)) (node (lf 102265185861787) (lf 4094124059) (lf 62129454243913) (lf 102265185058846)) (node (lf 123708011454623) (lf 14027399367) (lf 136905641320661) (lf 123708011454623)) (node (lf 4094042157) (lf 133605361361107) (lf 3162411) (lf 4094042157))) (node (node (lf 116560313385109) (lf 16443154581) (lf 53332555817037) (lf 3178869)) (node (lf 6936696433977169445004) (lf 35738221977629) (lf 1925227) (lf 128655075131446)) (node (lf 12081004712) (lf 15705145547) (lf 1121530463204868280) (lf 12081004712)) (node (lf 1360113478899417126) (lf 16443449557) (lf 3277117) (lf 1360113478899417126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bba3afc3e1082d 0x1a9a377c21d044a 0x1a8637786a10436 0xcea377c3b90751) (w 0x1a6432c476186ca 0x170634c85c08ec7 0x1d9e08887658c06 0x196c3b4c68b0bd1)) (q (w 0x1db634c86028ed7 0xc84305c5b10c15 0x196c34585c28edf 0xc842d786088ee3) (w 0x31417847738b8e 0x1dde34586888eeb 0xd9422d47798c0a 0x1df625d84d08ef7))) (q (q (w 0x17923bfc4470675 0x170434347818d32 0x1a2434586468f07 0x12a23c3c4a90f0b) (w 0x13742b647898272 0x1e362e086448f17 0x1a64343478f822a 0x16ac34485708f23)) (q (w 0x1e4e34c86448d13 0x18123cac7630d0d 0x16b432e47978d16 0x1db63b685e48f33) (w 0x13f23c8c7910be9 0x1a64338479b8366 0x17262d885c88f3b 0x14542e786850cd5)))) (q (q (q (w 0x1e860e782108f3f 0xa623d1c18703fd 0x95417747a584aa 0x1ea610d83208f4f) (w 0x1eae2f586770b89 0x1c2a3d6c09f0839 0x1aaa3d7c5870b12 0x135a3d8c139026a)) (q (w 0x57409047b3833e 0x1ede05381228f6b 0x15923dcc2ad0509 0xd9420e47bb84f2) (w 0x1e7432c436586be 0x1ef63d581128cb3 0xc7408982f70ee9 0x16cc2d686030b8a))) (q (q (w 0x4522d9c5e50bd6 0x95a2f2c1330112 0xca4090477584da 0x1f060af81208f7f) (w 0x4523e1c19d09a5 0x1c5a3e2c31f0eca 0x4823e3c7270612 0x193432547c98136)) (q (w 0x129c3e6c6090f97 0x189e33b86268f9f 0x17b4314c64d0c51 0x1f4e2d585f68fa3) (w 0x18fa3eac78d094d 0x1f3c18f463f8d32 0xccc2d486188f9f 0x10f43bf47d78baa))))) (q (q (q (q (w 0x17ae2d685ea8eff 0x17d23ecc6070406 0x1de42b847db8d32 0x1f7e3ed86028fbb) (w 0x16bc2fd47e18512 0x1f962e382890fc7 0x170c31bc68b0c6d 0x18d23f4c4130fcf)) (q (w 0x1fae34386358d32 0x19ea3f6c7d30b85 0xa2a3f7c52b0b62 0x17ba3f8c5c70fc6) (w 0x67414f45b18b62 0x1be421387028fe7 0x18d432247f58df6 0x16be2d785c68fef))) (q (q (w 0x1bec38e82ad0e85 0x1fe6113817e8b8f 0x168c2f847fb8de6 0x1bca2d1c5d1049a) (w 0x1fee3fd87fd845a 0x17523ffc60f0665 0x19122d4c1770b52 0x200610185d58f02)) (q (w 0x48a401c7cd063d 0x73c286480581ba 0x1e7e3cf8176900f 0xc7a404c4bb0a15) (w 0x1a64311480b8fb2 0xeb4406c6450d33 0x43e3f6810e901f 0x20463a684eb0eb1)))) (q (q (q (w 0x1712409c65b0995 0x205e1d688158c4e 0x135a2d5c5ab1025 0x18e2409c19309de) (w 0x1da42fb48198f32 0x101407e80808ed3 0x1fa408a40fd84f6 0x1c442c58736880b)) (q (w 0x1a2c31247118f5e 0x1ebe0ce84d68e6f 0x1c8a40dc2fd0db5 0x16442ca872509ba) (w 0x207e26e84ca903b 0x202410c7730229 0x1eac08a482384e2 0x93c17748258406))) (q (q (w 0x16b433a4827860a 0x1432415c52b1053 0xc82416c1e703ea 0xf4c23c482f8432) (w 0x53408e483186e2 0xb5241ac09b1067 0xdba41bc17902fa 0x1a1c2b94839837a)) (q (w 0x9b413a82f09077 0x20fe3b48204907b 0x172c420c6930b39 0x15c2421c1770006) (w 0x1a5c33e4845886e 0x8043b6831e8cfb 0x167c2ce80028d2f 0xa243c885728b3b)))))) (q (q (q (q (q (w 0x7560f281d48b3f 0xc723c8c3f7093d 0xab4365484785ee 0x37423a48498556) (w 0x106619e84189097 0x2112426c2b30ae1 0x61c26648458566 0x21462d685f8909f)) (q (w 0x188a429c2ad0641 0x1e7629586238f3a 0x16b633a85ad0c0d 0x1f7c14346758642) (w 0xa1a42bc31d10ab 0x43e1598089021e 0x21660f381ed0419 0x197242dc1af0419))) (q (q (w 0x8bc030465d90a2 0x17dc3cb831c90a3 0x1e5e0c382848bef 0x15c2316c6930c59) (w 0x1a4c30e485d8aaa 0x217e04686c48c3b 0x1ac2423c84705e1 0x7ec10d86f10432)) (q (w 0x218615987248de3 0x196a431c0130245 0x122c19d48658d16 0x21a600b841e90cf) (w 0xff419d486b8026 0x21be1b0841a90db 0x91a438c39308e9 0x10fc19d487382fa)))) (q (q (q (w 0x11c420d48758872 0x21e6228833a90ef 0xcea43dc17905ad 0x1224433487d87ee) (w 0x132c32e828890ff 0x220e2aa856e9103 0x183a2f7c7ef0bdd 0x183e19980031082)) (q (w 0x153a13ec27d0ac9 0x95414f47ef896e 0x221612a82f49083 0x5da443c30705e5) (w 0x200c25247d78fae 0x126419c849a9007 0x126e1df84a88933 0x106a33cc64d0cf1))) (q (q (w 0x1dfc3d6488987c2 0x222e201854c8f5b 0x1292446c3df08ea 0x21bc20f488f8852) (w 0x22463ef832090df 0x168c0bb4893850e 0x4443f384108b47 0x21c64388478912b)) (q (w 0x183a44bc08b0221 0x135a1b9c37306ee 0x4521bbc36706be 0xc72307c2870fda) (w 0x37417848998fba 0x22763fb84a89137 0x113419d489f8826 0x112c43c444d88a6))))) (q (q (q (q (w 0x1e363c684a890f3 0x1e1c2b948a18226 0x228e26e84370f0f 0x229619d83db06f9) (w 0x229e033800500c5 0xc5a42dc85b0421 0x19e432548a98b32 0x19e612a854e8c97)) (q (w 0x129a455c0d9023d 0x20341d448ad8772 0x1f8c31d48af8952 0x22c617b82f28fc7) (w 0x452459c7ed050d 0x44245ac4110fce 0xee429248b78f1a 0x1fa63f481109173))) (q (q (w 0xedc25448bb812a 0x654162829c917b 0x186630c8332917f 0x134a460c01d0175) (w 0x17d2461c4d1002e 0x196426345f58f26 0x193431d46598a4a 0x17f630685fc8c77)) (q (w 0x105e20b80150835 0xa723c9c0150245 0xa62462c017002a 0x442463c2970026) (w 0x190c34148c9812a 0x232e199855d0c2e 0xa72466c4dd098d 0x18dc20848cf836a)))) (q (q (q (w 0x184c19948d18c8e 0x13443cd84d88c27 0x234e161829c8f37 0x17a46ac1570241) (w 0x122c23948d7803a 0x27414c48d986f6 0x1fdc25148db8592 0x185c19948dd8826)) (q (w 0x237e1bd84728c2f 0x15342a982730ac9 0x238e3c2856c91c3 0x23961d5880d094d) (w 0x12a2473c4610755 0x254143480f901e 0x102603e840891d3 0x1422475c439082d))) (q (q (w 0x60414b48ed86fa 0x23c61ff841691df 0x23ce2b987790639 0xbc232dc7370cb5) (w 0xd0437747378612 0xb9c0f381d091eb 0x23e6021811291ef 0xc8247dc33d0759)) (q (w 0x205c08948fd8556 0x166440e48178086 0x23fe201827c903b 0xa45fc09d117d) (w 0x169c00145a58b4a 0xe2d080028b4f 0x5da2d0c5cb02ed 0x173c0bb45cb8b9a))))))) (q (q (q (q (q (q (w 0x173e2e881768b9b 0xcca0bbc5d302ed 0x185419945d18c22 0x1636348858c8667) (w 0x16da2dcc68b0b71 0x19342dd45b78cee 0x16fe30685be8b77 0x175a2e9c6930ca1)) (q (w 0x1a4c2ef45d78d26 0x1636349858c8bbf 0x17422e5c6950b95 0x1a1432945d18d2a) (w 0xe34280028c1b 0x184a2e6c6850b99 0x19bc2e746118d0a 0xcce33783328b9f))) (q (q (w 0x1692309c6430c61 0x190c30b45a58c86 0x16d630085b48c2b 0x169a2eec6010bb9) (w 0x206426345a78c02 0x185e1a583e28c03 0x1f5a318c2fd0639 0x74a321c4e109c6)) (q (w 0x193617a82f103ce 0x194618f85ad0a51 0x10422f9c5a50be5 0x222a329c5710fd6) (w 0xfe42a9466f87ee 0x205408943f98a9e 0x169a342c3af0cef 0xa72345c1150122)))) (q (q (q (w 0x1de42b946918342 0x19dc1d546938642 0x1a5602183bd0cef 0x22523bcc2490fdd) (w 0xd2c20f47d78116 0x194e04686528fd7 0x14443f7c1eb0a41 0x222e041841c9033)) (q (w 0x194a480c08d0821 0x185433346538566 0x172c33284e49207 0x241e0258120920b) (w 0x11ca484c0dd08ed 0x14aa485c3d306e2 0x422486c3210b5a 0x4420f490f80fe))) (q (q (w 0x244e0d684e49223 0xc7248ac09b0835 0x26c20e49178292 0x184e30986549233) (w 0x142232ac4bb11c1 0x9a42ae491b8976 0x135a134c56d0ae6 0xe1c1d4491d868a)) (q (w 0x624266491f8716 0xea401785a68313 0x1c41ec4921875a 0x18ca491c40f0826) (w 0x104c03883d91242 0xe541bf4071881e 0x24961a4877c8c67 0x244e2b689130ae1))))) (q (q (q (q (w 0x121e3088641090d 0x184628b837b0a11 0x19061a5809f083d 0xeb41d4802f06f1) (w 0x24a61cb805e924f 0x105a495c0a90fd5 0x16a4334492d87c2 0xc743e684a48cd3)) (q (w 0x24c601381c0925f 0x1362490c9210c41 0x24ce0d083498692 0x23b2468c8d10949) (w 0x24d625d891b0726 0x24de19e8083083d 0x96249cc34b0839 0x24ee17a82f304de))) (q (q (w 0x44249ec3470839 0x14e4143493f8faa 0x250e15988a29283 0x251619c83e511b1) (w 0x103a4a3c33d09a1 0x734290494987a6 0x253604e80c09297 0x252e288894b0a11)) (q (w 0x253e18381cd05e5 0xa5a4a8c37f08ed 0x123c19d495384aa 0xe7c3f749558922) (w 0x24e23f7c5090a22 0x18743ff4957814a 0x3408f461d924e 0xfc08f4959823a)))) (q (q (q (w 0xa74136825a92b7 0x28c0d0895d853e 0x107401f88fa92bf 0x10ec19d48fb8246) (w 0x146c0e84961888a 0x24e24b1c5090a22 0x113c19d49658152 0xe643b0444f88ae)) (q (w 0xf94239476187fa 0x25a612c82ee92cf 0x25ae099808b113d 0x20824b6c5a70c41) (w 0x12ec461496f8086 0x25ce0e682ee92e3 0x11ca4bac0890221 0x1a424bbc39f072a))) (q (q (w 0xe6419d4979813a 0x25f612a82f092f7 0x25fe2b082530aa1 0xde24c0c0d912b1) (w 0xcc41eb837992da 0xeb4038840f005e 0x191434c86350dde 0x172017c3b90946)) (q (w 0x954463496d806e 0x26160f581d09307 0x1a2a480c4291201 0x11da345c1130192) (w 0x1e14252498792aa 0x138c0c284c88f0b 0x14ee29d8286830b 0x4424c4c0950229)))))) (q (q (q (q (q (w 0x135a4c5c41108ce 0x157c2a6498d89b6 0x1dbe3b7864e931f 0x116619a833908b1) (w 0x12a243ec39310f9 0x264e29289918c96 0xf9a4cac4270951 0x238c254499787ea)) (q (w 0x192e325852a91c7 0x246224dc3bf0936 0x23414449198efe 0x110424589669333) (w 0x224307487990f2 0x266e04c812092cf 0x13f24cec0b50211 0xea4cfc3690372))) (q (q (w 0x12ec3cd403b872e 0x83c0cf84bc9343 0x29409149a3839e 0x269e3b784a8934b) (w 0x1c0a4d4c4430839 0xcf440749ab856e 0x26b620d841f0842 0x14424d7c1cf05e9)) (q (w 0x8cc10749b18976 0x10dc15b892e9367 0x26d63b68200925f 0x26de06780d10b4d) (w 0x26e610a82170b41 0x26ee24a84930675 0x26f610a821702ed 0x26fe179826f05e9)))) (q (q (q (w 0x15324e0c0db05e5 0x83a1ffc3ff07ea 0x43444f49c3809a 0x271611b820c821b) (w 0x14424e3c1cf05e5 0x12ec1ff49c9897e 0x219e1fe88669397 0x75610781d50421)) (q (w 0x83a202c08b0809 0x11ec25249cd846e 0x20ee31a883a939f 0xdf24e8c25305dd) (w 0x14444e9c50b072a 0x275e40683aa93ab 0xc3e188830f02fd 0x1a4e10d84dd0d25))) (q (q (w 0x1e562b987950995 0x20624ecc7770f15 0xcea40cc91b0976 0x12ec4e588c306d2) (w 0x94c2b0854e9397 0x484008841c93b7 0x277e0c9820a93bb 0x2786106800f0415)) (q (w 0x278e16582cf02fd 0x14924f2c0cd0225 0x18a41da83a90712 0xe263b186710cbe) (w 0x10721dac1410d9d 0x6042cf45258026 0x134626884d909b6 0xc5a2f7c5ef0405))))) (q (q (q (q (w 0x27a60f689e784de 0x10723f0c7e10641 0xfdc4bd49eb932e 0x95a4bdc47908ee) (w 0x27b62a9854d04e6 0x154a4f7c7770add 0x9cc2a949f187c2 0x210a139c3e10a9a)) (q (w 0x95c2a9484383b6 0xa72139c3e104e6 0xaac3f049f3833a 0xbf409f831e8fc3) (w 0xbd4182825893eb 0x261428449f785e6 0xda426b49858a22 0x27ee1a2833a93f3))) (q (q (w 0x23f22efc5df0b41 0xd8c20e48fd8436 0x1f6c14249fd86d2 0x1fbc23b49ff8c06) (w 0x11dc1cf850e9403 0x7d4290450f86f6 0x3c00884d89407 0x281e210841c940b)) (q (w 0x48a504c01509b1 0x28c14e4a0b8146 0x283e1fb83e4941b 0x1442508c1870e7d) (w 0x205a1cac50b072a 0x284e35286df077a 0x285602280490d3d 0x14aa50bc3410759)))) (q (q (q (w 0xee44c94a19877a 0x284650886fa9327 0x12a250dc3bd0d55 0x28761dc89d793ae) (w 0x19a50fc0950821 0x4dc3534a218072 0x11da511c71d0dc2 0x472512c37b0916)) (q (w 0x32c36c4a2781ae 0x2082514c7130dd2 0x14642854a2b8112 0x28be04a860e945b) (w 0xbca518c3b90755 0x280e1ca850b1406 0x23d42d5c5ab0c49 0x1243704a338682))) (q (q (w 0x1fe611687f8946b 0x48251bc0dd05e9 0x28ee04b8a3980a2 0x1b9a51ec1c913c1) (w 0xfe43dd4a3f8682 0x2dc0904a418a9e 0x1e142b840b7922a 0x290e25d84d8922b)) (q (w 0x1c6638f83410e31 0xbba522c4bb09a5 0x6c41054a4784ea 0x5544834a49836a) (w 0x29361fb83e29497 0x293e23c887106fd 0x752528c0250179 0x48a529c2110396)))))))) (q (q (q (q (q (q (q (w 0x21641794a5580a2 0x9b45234a578392 0x296624086da948f 0x48252dc19b0421) (w 0x26405b4a5d82b2 0x297e1dc84a8816f 0x29861dc85970e25 0x1b0e39d84370d85)) (q (w 0xa7a531c9fd09f5 0x3c3df4a6584da 0xa7c17682108f7f 0x29a60528a5494cf) (w 0x66c14f4a6b81ba 0x29be06e82f294db 0x29c605280110245 0x227a52cca590e79))) (q (q (w 0xd0437e4a738682 0x1941ce803c94eb 0x73c4ea439d80ba 0x29de009812093ab) (w 0x237253cc1cf0a21 0x29643a24a7b8852 0x29fe0c889c294fb 0x1341044a8182fe)) (q (w 0x2a1611781911507 0xf061e083c50675 0x2a1e0068013041d 0xf4200dc35b0035) (w 0x5fa1adc3cf066a 0xcea1e7c23b047e 0x36c23a43d1878e 0x6f41b484fc9513)))) (q (q (q (w 0xd843be457d8afa 0x13cc2694a8b86d2 0x2a3e3e88202951b 0x1482329c42d0ca5) (w 0xd9c27e4a918b1e 0x109c21686c49527 0x1b2c2148742952b 0x10dc3604a95952a)) (q (w 0xd0426547298e52 0x1cba54cc763152f 0x1d4a394ca950e52 0x6cc107437586ea) (w 0x49c4ba472f8372 0x12f40c9817e92eb 0x2a6e006811c952b 0x1ec434f814b0dc9))) (q (q (w 0x2a761dc87008f63 0x30a54fc3970209 0x12408a4aa180f6 0xbf40a187ce9547) (w 0x1f3e21f886685fb 0x6a3d8c7b11445 0x25c525401b834e 0x219e0548a6c834f)) (q (w 0x24424b5c42912d5 0x112c43c4a23801a 0x21e60a4892e8897 0xd041dd80450759) (w 0x292e09686da925f 0x15942a74a6d8e8a 0x5426b4aa587f2 0x2aa623d8474954f))))) (q (q (q (q (w 0x5fa555c3bb0d69 0x1d32556c2bf0572 0x2a643434aaf8682 0x1b4a54cc4dd0ae6) (w 0xd2427e4ab1827a 0x13743ae4ab389a6 0x26408e4ab58e9a 0x2ae60e8850a956f)) (q (w 0x2832334c66909cd 0x13c3da4abb8336 0x142c1ca8520957b 0x1d1c26e8750957f) (w 0x2b061dd8a728e8f 0xf23c2c7850ae5 0x74c4134ac38746 0x28414c482782fa))) (q (q (w 0x2b1e12a8a40958b 0x5fa564c49510e9 0x173c2ff4acb849e 0x2b360e789e08bff) (w 0x169a567c32b13c1 0x22b2568c0c9018e 0x36c23b4ad38f96 0xbcc1868aca95ab)) (q (w 0x1341084ad785ea 0x654565829895b3 0xd844364adb8026 0x2862436c41b083e) (w 0xbdc1774add89b6 0xd2c26b4adf8492 0x2b8e3e58a5e95c3 0xa72572c3410829)))) (q (q (q (w 0x142a573c00f001a 0x1a7a574cabf03e2 0x67414b4aeb843a 0x2aa61e98aa895db) (w 0xa6414e81971595 0x2bc626e84c895df 0x1c2579c22d13bd 0x2342cf40718682)) (q (w 0x5fa2cfc2b3085a 0x5fa57aca471492 0xc6a57bc2bd058e 0x1dac1014af98fb2) (w 0x1dae3b584c895f7 0x1b02274c90309d1 0x2202360c0950112 0x4f434d4881830e))) (q (q (w 0x22c37c49038282 0x1aaa360c6c10d76 0x209237cc12f0266 0x1f441d54afd830e) (w 0x61c3a547d18402 0x21b423a4aff8e06 0x1d7a436c3e110e2 0x1e3a1b1c36306d2)) (q (w 0xeba580c8ad0092 0x2c161a08b038092 0x210a583c0950511 0x2c2610181ff005a) (w 0x1de229ac5350991 0x15bc3dc84c90aaa 0x1de63bb87d310ca 0x19e233ac6751431)))))) (q (q (q (q (q (w 0x1e9a33ccac70aee 0x19742644b0b839a 0x2c3602486e48cbb 0xf84511886b0f41) (w 0x2c4610d831e961f 0x80a589c08d0fc1 0xdec2864b158092 0xaac098831c962f)) (q (w 0x142c2968ae89633 0x48c1948ae69637 0xa7a58ec0a312b2 0x1efe05182990f7e) (w 0x148258fcadb0539 0x1244124b218746 0x86402088209647 0x1bc43508722964b))) (q (q (w 0x2c9e0da82428de3 0x18c02f81b70485 0x1b1c09886e6836f 0xbbc146820a9653) (w 0x2cb612a85509657 0x2156155885511f9 0x18a43dc17d10f5 0x83a597c1f703e2)) (q (w 0x1040894b318322 0x245e15b89169667 0x2cd614e800f0241 0x1a645184b378132) (w 0x2cde0ab8b369673 0x7fc101802d038d 0x22f621988bc9677 0x2cf6269872f1565)))) (q (q (q (w 0xa9e15882a70b51 0x136455980110e5d 0x2562158c7c3033a 0x18723e1c0d702a6) (w 0x13c08f43438686 0x2d061b886ee967f 0x2d0e573819b041d 0x2d1606b815112b1)) (q (w 0x2a325a3c0d10b39 0x145c58b4a8d8326 0x2d261128a18962f 0xfe62a983f907c5) (w 0x1822104c1810411 0x228a569c31d15a6 0x33c5a348a38772 0x2d2e047859c968f))) (q (q (w 0x128a5a6c5eb0409 0x1b0437144338866 0x2d3e3d582008dc7 0x2d460f281f10a19) (w 0x27ca1e8c3c307a1 0xfc42ae4b53950e 0xa5a1f8c56f0ae6 0x932137c26f04ea)) (q (w 0x864429455d8be6 0x1e3e3c784a88be7 0xbc417a81e7062d 0x2d56456875690a7) (w 0xe00185bd01a9 0x35608a87ab0409 0x7f42dec20f0de5 0x7f6109803f0302))))) (q (q (q (q (w 0xc822aec0730ab9 0x2322110c2a90442 0xc0a3d5c0951166 0x117c44a43038bfe) (w 0x17fe02087c488bf 0x213a44ac51b0a19 0x73c56c4b578682 0x10941db889e95b3)) (q (w 0x73444a433f867e 0x17fe10c85fe912b 0x26525acc81109ad 0x1ac25adc75d1556) (w 0x1d6a5aec3bb0772 0x135a5afc73d0b06 0x17d41434b6189e6 0xbcc0fa89e696c7))) (q (q (w 0xaac046885696cb 0x724114820c96cf 0x21244d586ba96d3 0x212443086be9357) (w 0x1b0404686b89093 0x22c55148618816 0x8bc0c7820e96d7 0x2dbe0cc834896db)) (q (w 0x8125b8c2630ab9 0xab43514b738b66 0x14143194b758d66 0x2dde2c087548c67) (w 0x2025bcc3b90e45 0x192c4564407880e 0x22b43e687a88c97 0x239e31588e696f7)))) (q (q (q (w 0x2df624284830c31 0x2dfe10287690f71 0x132a473c8e7094d 0x2a3c50b4afb95f6) (w 0x1a644974a8f830e 0x2e0e150829c9703 0x80c1908b858302 0x117e231845e970f)) (q (w 0x19142e486351315 0x117c252498b8c9e 0xdc082445f9316 0x2e263d487589317) (w 0x4025c5c2f703f1 0x1f40804b8d8072 0x1ec05d448f891e 0x2e462c5873c971f))) (q (q (w 0x2b1615d82511589 0x3024e7c7cb139d 0x20fc1454b938026 0x73428c81f8907f) (w 0xe8402f4b95806e 0x50c0a5869c972f 0x2e6e0d084bc9733 0x1c2219c3b70865)) (q (w 0x2a5a5cec6990c6a 0x161c3a94a97830e 0x109c2b945878e7a 0x94c1784b9f855a) (w 0x174e2e989b89743 0x46e04b804b0235 0x2e8e16682d302fd 0x18d45ce83eb081d))))))) (q (q (q (q (q (q (w 0x1374017852b0ce2 0xbe1a084270772 0x5fa5d2c12d0da5 0x16043a94ba783ca) (w 0x12043ea89e49753 0x1c542c487508903 0x4b409b869c8ea3 0x2eae00980bc93cb)) (q (w 0x80c0898aeb0dd1 0x1c5a575c5b10b92 0x29b43764bad8b12 0x1bd42c486fe975f) (w 0x5ec0be82448dff 0x27941da869e9763 0x27965c88716876b 0x2d362e281871699))) (q (q (w 0x2e4638b85850eb5 0x1741c880290795 0x4a436a406380c6 0x1a94065869c8797) (w 0x1c8a514ca29043a 0x1afa5d9c6c90292 0x1ae25dac1390266 0x117a5dbc1390292)) (q (w 0x5fa22fc08b0852 0xee43c64bb98472 0xd043a44bbb96d6 0x2efe21b8714977b) (w 0x240c35b81470d39 0x26c40f5891a9207 0x1b3421b875c9783 0x2efe5df86bc9787)))) (q (q (q (w 0x1cc25e2caab0951 0x2f125e3c6cd0852 0x51c35c4bc59786 0x4cc34d4bc9826e) (w 0x2aca5e4cbc90d3e 0x8e41964bcb851a 0x1d625e7c167179b 0x2d743c74bd18b2e)) (q (w 0x16243894bd3942a 0xc1c5854bd58e9e 0x4cc5dd875897af 0x21025ddc5970852) (w 0x2ea43ad4bd9801a 0x2f765d6875297b7 0x2a4434c8690539 0x2f861ff88e097bf))) (q (q (w 0x26b23ddc8f10f75 0x42401b8a1516ba 0xd1c22d89550802 0x2224436841f01be) (w 0x1eec2a8817f051e 0x2f7a200c3e10942 0x1eee5dd873107c2 0xae419483230801)) (q (w 0x1eec2cb87310586 0x10065dd81330156 0x2f7a3ddcbbb0e61 0x10043dd83e1057e) (w 0xc445e7440193ca 0x1eee1dc87588623 0x260a478c33908b5 0x21024d6cbd7155a))))) (q (q (q (q (w 0x12f45e7c0a90342 0x209c3988593154a 0x7ec2008255135a 0x12450e44019776) (w 0x26b62008b90904f 0x1e3e02483b90f1d 0x15f426a4bd78e5a 0xbc4146834b1272)) (q (w 0x44c062894f0982 0xee4254864f0b92 0xc8c0bf80490eb2 0x1cc405486910572) (w 0x2eec20089ad0b2e 0x2a45eb44d58266 0x165c5dd81330106 0x253c238894a97af))) (q (q (w 0xf9c19a8bdb17bf 0x5c20e83f508b6 0xa74434824f02fe 0x12fc05584a1118e) (w 0x2f6c44a894a97c7 0x5fc3ac882706e2 0x1cc42c98be30572 0x26b45dd813317ae)) (q (w 0x165c26a8401097e 0xc240b3832c8803 0x2eee3c7875889ab 0x5e45dd8083163d) (w 0x26b42008597057e 0x164c5e144018266 0x116a200c4010156 0x26b620d841f06c2)))) (q (q (q (w 0x1bb25ddcbcb1481 0x12f456344018802 0x10043664bcb9616 0xc5618a832c97af) (w 0x2c525f1c97917ad 0xa7408981811452 0x193c04185b10b92 0x21a2514c4a917a6)) (q (w 0xbc3a64b158142 0x2f4e2c587590eba 0x1c4c38a802f0e1d 0x1cc44f28bd308ba) (w 0x79458d854b162a 0xc3c1968213048a 0x14cc0fd84ff118e 0x2f5c2cb88bf02c6))) (q (q (w 0x28a2017cbe30b26 0x165c1da8a1516ba 0x5c14e402f805e 0x109c39880a1083a) (w 0x2f5c01784210eba 0x802017cb910b26 0x9440bf40a1942a 0x22fc122c8c703cb)) (q (w 0x8f418a43118622 0x18a18ac17b02f2 0xcb40f9882d15ce 0xc4418a82450472) (w 0x2f5c0b684a10b2e 0x1bb45ee8b91005e 0xbc16086cc805f 0x87424d402f8802)))))) (q (q (q (q (q (w 0x9162c9875c80c7 0xc460cb81b909a5 0xc565eb82c112f1 0x1912200c7bd0401) (w 0x1d3435a8b5b1702 0xb044c1449b8ace 0xc240b1832c8f7b 0x126c58a8730905b)) (q (w 0x5fc0e6839517be 0x165c16088c7049e 0x1ef45ed8b5f097e 0xbc1228bd7062a) (w 0x126e1838bcc862b 0xc54127816d02fe 0xb0401788bf118e 0x4dc35a431597ae))) (q (q (w 0x2b2c46347bd862a 0x22fc01781250936 0x2f5c16083150f7a 0x162c361402f8dda) (w 0x1ad40318758862b 0x1b0e0518b3480c7 0x1a423dec02f02a2 0x251c1d64691814e)) (q (w 0x1ad403184db008a 0x2d745ad86450d32 0x1a4439887290976 0x164c01785970942) (w 0x18a348c7bd1206 0x164c031c759156a 0x165c34887bd1206 0x29c44483148d23)))) (q (q (q (w 0x1a442108bbf0e52 0x2f742c9802f0942 0x56c36143159722 0x1b0e0d08a0c8d23) (w 0x147c28e839b165d 0x147e05189068a3b 0x2cdc01786910629 0x12ec5dd4315805e)) (q (w 0x1ef606c89e48d23 0xbc0a880a3023a 0x1284394806282a3 0xca418a40639206) (w 0xb0c3488bdc918f 0x1a462cb8315057e 0x38c4a3c3e11445 0x18c053811d0242))) (q (q (w 0x54446386910b2e 0xc5416182c1005e 0x18c0ad851e80c7 0x1aca031cb91005e) (w 0x7dc56140e3808a 0x7de0fb8b2082a3 0x1bc213fc27f080d 0xa04430431583f6)) (q (w 0x1a4611d8b94880f 0x2c922ffc1350bfd 0x12ec2a646f1826a 0x231e0ab87c890c3) (w 0x1202348c30d0d21 0xeec1d54481825a 0x28a658e802e941b 0xf941fb833912a1))))) (q (q (q (q (w 0x3745af43e5949e 0x3744ac49519452 0xbc4a880629453 0x254412a87be92a3) (w 0x27aa017c063005e 0x5fa031ca230022 0xbc3a247bf83d6 0x36c39b402f8b32)) (q (w 0x27ae024840492a3 0x1aa2561c5850d49 0x285a354c6a50b16 0x49c36d4b158c4e) (w 0xc244e04b1d8dda 0x2c8602286b49383 0x38c592c3bd142d 0x2cbe1838aac81c7))) (q (q (w 0x2aca071c0e30d65 0x109c3864b35833a 0x73c55f47098e12 0x10c2024abf860e) (w 0x1bb435a86cd155e 0x109c4ec4b378e62 0x1aac1e586e493b3 0x109c39843b5876a)) (q (w 0xcf444543cb8e8a 0x1bb402186b49117 0x236443a84169703 0xf842394b9587c2) (w 0xf361b283cc9777 0x1d5c39684270e81 0x2f361dc889e977f 0x1962384c7090e29)))) (q (q (q (w 0xbc37946598a26 0x2f4e5668bda805f 0x2ba4196432b8656 0xcac5ed8abf039e) (w 0xcae2cb802f097e 0x2f4a55fc1c902fd 0xcae017832b064e 0x260c1918bcb1559)) (q (w 0x93c3fc432b8656 0x2f2e0ce829716a6 0xc8c55681c91655 0xbc1958bcb064e) (w 0x792195cb910647 0xa5a0f2c22d044e 0xbc19581e50336 0x285a0f2c02f1686))) (q (q (w 0x1ca459b432b8772 0xf844f24b2b9792 0x25742cc8b2b1446 0x83c0268051150e) (w 0xc8c01783270336 0x1e1a191c1e50582 0x152c26d892b0e52 0xa7c5e48b5d0f5e)) (q (w 0x2a1c02680510022 0x83c16082a10b32 0x82c55681cb0982 0xc8c59a8327033a) (w 0x165c0f282bf005e 0xbe2cc87450eba 0x1b820f2c2b70d25 0x1a9a15fcbb5176e))))))))) (q (q (q (q (q (q (q (q (w 0x2b8c30442c1828e 0x70c17b86968647 0x2ab617a82f10f0f 0x2342571c5810e9d) (w 0x11e423b83d308f6 0x1c1c2c5871a91a3 0x26464c8852a9657 0x1c82160c2c10d7d)) (q (w 0x106c3984b378b12 0x1b825a1c421084e 0x4e43674ba5974a 0x1b9a5d2cba50286) (w 0x1ce25dbc71f0272 0x82a39cc7130b16 0x11ca5e5c231031e 0x1bb25e9c3d308f6))) (q (q (w 0xff420b4bd78092 0x52c0a4869a97bf 0x2f96337849697c7 0x2e6436981410d4d) (w 0x2f9e210841a9733 0x2afa5f4c2750529 0x2fae1078211036a 0x258a5f6c0170839)) (q (w 0x2bbc12d4bef86f6 0x15f40bd81790536 0x13745a4425b89fa 0x15f61fd80bc8537) (w 0x2bbe3d4821b0fb1 0x1fba203c4070dc5 0x1b8e33788e110fa 0x241a43ec13f0d35)))) (q (q (q (w 0x29408e4907814a 0x4ec0a2869c97e3 0x21f643e86b697e7 0x2fd635881450d91) (w 0x1d7a5fbc8291691 0x2944ee49fb93f6 0x30413b808093bb 0x2fcc43e4bf9817a)) (q (w 0x2fce42486f690fb 0x28d438f8afd0ded 0x3420e4afd8dc2 0x4ac34e4bfb8022) (w 0xaac4b7469d826a 0x1af435282250112 0x5ac0b281690e0e 0x1be4372416b824a))) (q (q (w 0x1b8237ccbc90d8a 0x25be36986bf024e 0x134235bc1310d6d 0x19bc24e4bc98566) (w 0x19be49a84bb073e 0x2ff658c80890ecd 0x2ffe19a8337092d 0x2f8c36281450d55)) (q (w 0x12ec1cf8be497c7 0x2245804935926a 0x2fec46b4be58266 0x1ade09586b691af) (w 0x1b92600c3470f59 0x2e9438e86d50256 0x300e3f28110974b 0xc6a49ec0a91279))))) (q (q (q (q (w 0xb0438e4c058436 0x14941a442c197c6 0x301e25d834517c7 0x2a8612b87751541) (w 0x2eca604c9ab0641 0x2ece25284a30772 0x302e35c813b0d9d 0x294090804b10f9)) (q (w 0x25bc35b8c0a981b 0x12be25784988d6f 0x2102475c3f711d5 0x794366496f97da) (w 0x10020f2c4210886 0x3340248bed8386 0x7944ee86ed0a1a 0x1d74393874d0436))) (q (q (w 0x1bcc2ca87590db6 0xe7c1c989e5100e 0x161c33788eb093a 0x1c9a066c4af0932) (w 0x7964ee8443181a 0x127636d812b0e4d 0x3340f2866f8dda 0x166439e8499095e)) (q (w 0xaac38040cd8932 0x61c35141e58d92 0x164406644af8d5a 0x94c55f40cd8932) (w 0x270a24cc2f305e2 0x35c41a48eb833e 0x270e1a587b2906b 0x13624eec19316c1)))) (q (q (q (w 0x2d861a58abf833e 0x107c1fe809f08b5 0x35c4d24c0b882e 0x304606b8a68981f) (w 0x2f7a609c2cf1059 0x84c4f04bdf87ee 0x105c2a589d4982b 0x105a60bc1cf05de)) (q (w 0x3d450182f50a96 0x12542ca8875182e 0x3d62c381cf019a 0x305e1cf8393100d) (w 0x3d460b8bdf092d 0x301a07ac9e50b0e 0x301e25d86e31592 0x1bb23bcc2ad0ef1))) (q (q (w 0x17a410180490f86 0x2ad410d81870ef2 0x1c9c3a687050eba 0x301c4f286f30eb2) (w 0x3342c380f50b2a 0x24f44dd47c38b32 0x1f0e06687c31592 0x1bb4024813916e5)) (q (w 0x105c2a58bfb181e 0x2dfc12485b296e7 0x1bb40248139040a 0xab45b9845b106a) (w 0x1d14382875d030e 0x14240e187270e9a 0x125c1cf83930a1a 0x2ffc4f280cd17be)))))) (q (q (q (q (q (w 0x1f0c49a80f50de6 0x301e2cb8b738b0e 0x304c02f82130141 0x302c22d800b02c6) (w 0x152c0bf84171446 0x1b8c44a850d0386 0xe7c1cc8bdf168a 0x28612983930742)) (q (w 0x128c047842f06e5 0x1f2c08b83ab0866 0x8142f685af0c52 0xbc417780c50386) (w 0x12dc3b5408f8092 0x61c04786e30142 0x1d743768ab50772 0x1d643a687450e0a))) (q (q (w 0x2ffc23d8bdf092e 0x161c3e18935180e 0x2dcc5a286f30612 0x23e07a80cd13ca) (w 0x116c0ca8ac502fd 0x2254054896f1082 0x2ffc5ef84970726 0x27943e1808f0b0e)) (q (w 0x28609a88f8811f 0x1c0207ac591011d 0x1bb21b9c749030e 0x2dea1d0c8ad0272) (w 0xe82219c1490556 0x1b342f688350f96 0x86c0c3843303fe 0x1c9c3a687450e0a)))) (q (q (q (w 0x163c28681c30eb2 0x11ec4f28c170de6 0xe4c1cf808f019a 0x161c49a8bdf092e) (w 0x336047859301ea 0x1e921d0c5d51159 0x279444a8af70152 0x23c5ef84970726)) (q (w 0x1cf4066858701ea 0x3363f28aa2811f 0x3d602182251041 0xe4e04d89110241) (w 0x116e367813f0d3d 0x1baa24bcc150641 0x2c422eac7430272 0x1a7422d46cf8eca))) (q (q (w 0xa4c006821088b7 0x1b8e0068a5a8d3b 0x1b723b5c20d0de5 0x103a203c6c1080e) (w 0xf4c20a46018c02 0x1e9609786a68d83 0x2c8a3e1c7e70829 0x10c08a47e5830e)) (q (w 0x18e0068062926b 0xeb24b7c5c91269 0x8943e2488b9116 0x53c4554a5b8086) (w 0x2dce3e684a8958b 0x129a5ffc7650225 0x28c2603c3b308fe 0x32c0894c0b902a))))) (q (q (q (q (w 0x305e06d8ad6981f 0x1045a7cb4f0229 0x306e02480d49833 0x1b401881a51085) (w 0x45408982030402 0x210e13285c90b62 0x65c27782c51261 0x24c65b9882e832f)) (q (w 0xc7a334c1ad0cd1 0x210e30583211086 0x2e1a5b9cb850405 0xcb25c2c60b0b62) (w 0x1640844b8793c6 0x2f6c4a28b5e80b3 0x3076221844d128b 0x2ce08080b300cd))) (q (q (w 0x216a080c12512b1 0x307e379885b839e 0x203a610c3230f51 0xd5c134480f8772) (w 0x11b43f74c238c32 0x309e0ab811c984b 0x30a62e187d3160d 0x2faa513c153144d)) (q (w 0x2cb64c18b2d04f2 0xf92615c6350821 0xf963d086e305da 0x1362371c19b0539) (w 0x2d942864c2d833a 0x30be15d829896cb 0x104a618c7c3022d 0x80c3794c338fc6)))) (q (q (q (w 0x30de5438122986b 0x2fca61cc11d080d 0x25bc3154bf39356 0xdc4062867692df) (w 0x14241c888ec9877 0x30fe23d84a6987b 0x310604481310fc1 0x125a5fec13117f9)) (q (w 0x6e427b4c43839e 0x3116098889689ef 0x44a24ac4951719 0xf0c03347738ee6) (w 0x12442143c38072 0x5ec0be8242971b 0x72411389e0988f 0x1ea402489b4844f))) (q (q (w 0x86c62049b58436 0x272629989c89883 0x168a624c3bf094d 0x6ac482426184c2) (w 0x16d62da8b7c8357 0x1862482c8cd0e3d 0x104a625c423084a 0x24844934c4d8682)) (q (w 0x2e74207833107ae 0x162c2c486990c6a 0xcc61a084a90c8a 0x29241ebc1ed02fd) (w 0xba490c2750416 0x164c01742c38586 0x66c469802e989f 0x23e406282f2805f))))))) (q (q (q (q (q (q (w 0x84c19086030b82 0x4d4150820b1242 0x13435880510dd2 0x1b8c127819b17d6) (w 0x2b8a017c02f0e46 0x21043aa802f039e 0xb140bf402f8336 0xbc14f48d38576)) (q (w 0x6d4543402f8336 0xba47cc17f005e 0xf4c3eb4ae3801a 0x20f43aa80c5165a) (w 0x1ba421681310b02 0x1d3c43380a30e5a 0xae43918ae30f42 0xa3c148875711f2))) (q (q (w 0x2bdc46986c9005e 0x1cb63b3831c8573 0xae40e4892105dd 0xae60178291051e) (w 0xbc34e819b052e 0x2ddc00989528eab 0x73c3a7802f0572 0x113425a402f8eaa)) (q (w 0x1c5415687068573 0x1d565da871c8e9f 0x7fa3b3c1fd0515 0xb7c34b47d78436) (w 0x2ffc18f48678802 0x12443382dd05ca 0x24a2433c21b05cb 0x11ec5f248f98722)))) (q (q (q (w 0x24a601280be9243 0x1f42406c80d0951 0x210c32747d18386 0x254e024821b115a) (w 0x1ee2515c2ab1455 0x259a448c2ad1122 0x2152571c2ab0262 0x3145f64af7811a)) (q (w 0x44a596caad05de 0x2cb406282f70d9e 0x6a367c21b155a 0x129c25483550b6a) (w 0x1f2c10183ad00aa 0x18243c086990b6e 0x6e1dd86030c0e 0x15629c853f0ca5))) (q (q (w 0x1621aac4dd1101 0xaac144405980b6 0x2a8c379405b8112 0x1043ec882e8b6b) (w 0x12437945b78432 0x2cb60e786f28ca7 0x2dde15d824f0531 0x2ed604a87c31311)) (q (w 0x1e4623b879108f1 0x84c10c80670d69 0x296e09a8a5a97cb 0x82c5f6c22b02fd) (w 0x1b1a127c24f1796 0x2ffe373873f0266 0x1b1437281310ea9 0x2abc4f54755857e))))) (q (q (q (q (w 0x1bb45e387310d9a 0x117c36349eb8e8a 0x1cd4373872b0e7e 0x1b34214878e8e57) (w 0x1cc415f86ed0eb2 0x27404185930b1e 0xafe3a280a30152 0x95415f83e50de5)) (q (w 0x2a41478ae70526 0xa3e2c8825516be 0x171441485270eb1 0x1d6410d87268527) (w 0x2a8c40a8b02857f 0x2d7450d874087cb 0x20560e7850a8e6b 0x1c5c36d8c0f0dd9))) (q (q (w 0x1cce2c5873296bb 0x19a2607c3bd0759 0x1a8a1abc52706ae 0x20f40bf45278086) (w 0x23420946a38362 0xa72629c42918a3 0x54420428f851e 0x3c5ec4c55802e)) (q (w 0x22140f386a297b3 0x95414c829f12fa 0xb24227892898af 0xbae17589e098b3) (w 0x1ea262dc0490d9d 0x109c25249ff93fe 0xa3e147829698bb 0x129a4a4c3411291)))) (q (q (q (w 0x20c5514c5f8766 0x3740288a0a98c3 0x65416282949417 0x258449e4c63813a) (w 0xb1c1474c658676 0x137429a4c67832a 0x260c5ed45358f16 0x31a606d85868f17)) (q (w 0x1c9a635c0dd0b0d 0x1704301831d165e 0x1cc43668127112e 0x1e2c15086ed0db6) (w 0x2740518c6905ee 0x1e9c44280c50152 0x2cc40bf412797b6 0x5c2597cbd903a6))) (q (q (w 0x1ad402e80610792 0x72437986f11712 0xc841098b2f03d2 0x2f6c5ec82a10e4e) (w 0xf263668b1d0dda 0x5f4109820f03a5 0xb0c39383c90642 0x2c7444b85c10c06)) (q (w 0x1bb439886cd01b6 0xa4404182a10b0e 0x2f6c5ec81270f16 0x28c003809d0152) (w 0x2fac3264127818a 0x2f6c5ec8127107a 0x180a093c78b0522 0x12f433c42919856)))))) (q (q (q (q (q (w 0x49c420878b0342 0x2cdc383412797b6 0x1a942c486ae8587 0x49e0938bdc8793) (w 0x1b4636885890dad 0x1b5e11e82cf0659 0x1b4c37081290d4d 0x36c5d7445b88b6)) (q (w 0x161c09282f11452 0x2eba369c59917ba 0x166436983091452 0x1b4e2c38bdd024a) (w 0x1bb436681a70d69 0x1e2e095813b027e 0x23aa44bca9b1155 0x2a9432684bd045e))) (q (q (w 0x4d43a286b50b22 0x5fc44b86ed0272 0x1b6c06d830b061a 0x4945ed87270f16) (w 0x1e2e369858717ba 0x1c9c44bc1390e89 0x28b60e68a2c9537 0x65a36bc16d0dad)) (q (w 0x5a424a4197847e 0x2cbe19a8c00892b 0x16da515c1311455 0x49460645b7826a) (w 0x1a76176869c966f 0x254a22fc13308bd 0x2ffc39549538272 0x6e022801a8e57)))) (q (q (q (w 0x3d25f5c1cf0419 0x27462c40f5826a 0x96e1b4825a97ff 0xbc200dc1410035) (w 0x1272600cbdd0f16 0x226c3768c0101b6 0x2f74369878b0b0e 0x1e2e221892c8da7)) (q (w 0x27c420f834b0979 0x444398808307c2 0x30063698bdb1192 0x1052606c4491259) (w 0x154c1e98c2b955e 0x170c31b8bdb097a 0x2542c380c51802 0x2d6262cc1270e0a))) (q (q (w 0x1ad410782250022 0x130c109819f11d6 0x1bcc2c782be96b3 0x2d663938c5916b2) (w 0xa4c28080490801 0xd4c1ac89228a03 0x1d12197c4e7065e 0x1d450f8c4b0b22)) (q (w 0xe340c5828b049a 0xcbc29582930a02 0x14cc261858f0eb2 0x31422e82d917b6) (w 0x20a42e186370fa6 0x16a404a85670b8a 0x17642e7862f0be2 0xc0417f85cb0cca))))) (q (q (q (q (w 0x2f7406d86db063e 0x180c19082a90b0e 0x2d6462c87270b82 0x30043698c0d0e62) (w 0x31409387530e0a 0x2b2149cbdb0b0e 0x24b4126842100d6 0x2d642e787310be2)) (q (w 0xc840ef82ff0346 0x2c6402d8089050e 0x14cc14986cd0556 0x1c9c16c86d317b6) (w 0x1f4c2dc80db0db6 0x30042e086030b86 0x3145ee81270e0a 0x108442e405b8b0e))) (q (q (w 0x1ae1f0892d0aa2 0x13140d5821b0315 0x1d450f84150856 0x1a042ec824d07e2) (w 0x68c2e785cb0be2 0x1cc404a8b070f56 0xc740ef82ff00d6 0x16c3ae82ad0642)) (q (w 0x1ddc3e986370c06 0x1c1460085c30b82 0x14cc09387270db6 0x31416c86d317b6) (w 0x16e2c38bdd01b6 0x1d7420585990795 0x62c3c784e480d7 0xf6403a828b098a)))) (q (q (q (w 0xccc2ee86670c5e 0x12141f58b7d0c2a 0x1d1203ac353094a 0x6b403a818b8b32) (w 0x15442aa856d0ae2 0x1ac20887e907a6 0x1b4c5ed85330eba 0x1f4c3bb805b08ba)) (q (w 0x170c31b85c10c8a 0x1b6c04a80c51802 0x164c2c38bdd01b6 0x23fc23a406b80b6) (w 0x2f745ed855105e2 0x97442940758b0e 0xac001855d01ce 0x1704464898900e6))) (q (q (w 0xbdc18e88570c06 0xb6439382ad05e2 0xf2c22e8599012a 0x211a001c40b143e) (w 0x1ce2cc8727055a 0x1ca0d1c40b0796 0xf4c001863d0c16 0x2f74035875d00ea)) (q (w 0x49c3828bdb0a66 0x15c2039c5870da6 0x77e01588e916e2 0x16942d386831845) (w 0x1cdc36d80c70906 0xe2c0ef82ad0e4e 0x1cc3a284a50952 0x23244c4802b0346)))))))) (q (q (q (q (q (q (q (w 0x17242fe86450d0e 0xc31e86350c16 0x14cc3ae807507a6 0xb642c386d317b6) (w 0x49c382806b17ba 0xa8c2ae87668007 0x1c9a039c727063e 0x164c03940758b26)) (q (w 0xac04a82d90a66 0xbc417b88c91312 0x2f6c00186d30bfa 0x2f74093870500d6) (w 0x68e59886f280e7 0x79c0bf858f057e 0x77e10982f505e2 0x163c10782bf0de5))) (q (q (w 0x276c2bf84bd099e 0xc7c10981df0ac2 0x287c21085930e4e 0xc15080730c7a) (w 0xf4c3698989007e 0x1ac17882f717b6 0x1ce5ee81270e0a 0xc039831d00e9)) (q (w 0x1ac17882f70da6 0x1ce5ee81270e0a 0x1ac5ee88eb0c99 0x83a0efc1270e0a) (w 0x2a3454a89dd0022 0x1c9c10e8bd0849b 0x93437985ff1832 0x1d62126c1c302fe)))) (q (q (q (w 0x163c393829394b6 0x77c35a824d060a 0xbdc00180950da6 0x1ac17a82f103ce) (w 0x77e5ee81270e0a 0x2b442128b7d1159 0x18d43e588c9143e 0x18242c887450b82)) (q (w 0x1b6c3ac831f0c06 0xc2c2c7872707a6 0x2f745ed830512fe 0x1ad2126c21305ee) (w 0x8bc11887270526 0x1245a7422d845a 0x70c04a86d30de6 0x49c382806b05ea))) (q (q (w 0xa4e0ef821317ba 0x254126822d02fd 0x77c14981e705ee 0xbd417880030da6) (w 0x2f74093870500d6 0x182c2e480728007 0x1ac31e8c2a80d7 0xc25e855307a6)) (q (w 0x49c3828bdb012a 0x1ae10c8c188007 0x2ed2039c64d17b9 0x83a0efc3410086) (w 0x288c49689c3133e 0xf842cb8593033e 0x2f6c2c389f1097a 0x24543a2407380e6))))) (q (q (q (q (w 0x258443a875d1092 0x100c4fd84210efe 0x16c438847508f6 0x27c425e87050da6) (w 0x161c1f085510aaa 0x2f6c09380030e62 0x1b34426824480b7 0x107c2e1809f0eee)) (q (w 0x24b41a58c010842 0x155402d8073018a 0xf844f88551097a 0x161c5ed80030e62) (w 0x1932001c1270e0a 0xc37680dd14d6 0xc7202dcbdd0b0e 0x23439382ab0522))) (q (q (w 0x25c52a40738d9a 0x161c122c0dd045b 0x374326824d97ba 0x2f742c380030dda) (w 0x1bb406e8a4e8523 0xa4e5ee85870006 0x16443a28bc700e5 0xa4c1e982f70b26)) (q (w 0x226c38286d30522 0x2f742c380030dda 0xa46093805b0e62 0x1b34039842d0eb9) (w 0x1bb406e864c80e7 0xcbe5ee85870006 0x14418287f9186d 0xf4c197824d00e6)))) (q (q (q (w 0x16c39882910526 0x1bb406e889b05ee 0x2f742c387050006 0x20ca001c6d3024e) (w 0x3ac040405b81b2 0x936605811480e7 0xad4148c2150355 0xcbe3e68c5c8527)) (q (w 0x2c1a199c09515c9 0xf843f5435383fa 0x3ae07580be87e3 0x49e09382550e21) (w 0x114376815b0d69 0x16ac50b44038092 0x2abc26344c58682 0x10a445744e78ec6))) (q (q (w 0x836574820c8a03 0x1d7436688450e09 0xadc38a45ab8e8a 0x72c4f045b98d7a) (w 0x17660d788ce8b9f 0x1c921bac3750e79 0x1d3c37a45d58baa 0x285418a84008bbb)) (q (w 0xeac5188a1a8be3 0x18be04480cc8bff 0x228a333c0490dd1 0x206c38b46818566) (w 0x1d340c387048d07 0x1c4607281028da7 0x103a3a7c23117d9 0xab442b47678682)))))) (q (q (q (q (q (w 0x1fae0a7851e8f9b 0x20ce23b8a0f08f1 0x1efe28487bf0a21 0x207e1d6865b103d) (w 0x211614587e30829 0x211e37e80950dcd 0x1c12424c08d14f5 0x2abc300485d96ae)) (q (w 0x23436346018e9a 0x1d9c20886fd119f 0x1c7409f86aa91d3 0x153247fcb990daa) (w 0x30461c497f984a 0x53c20349c38106 0x3dc25380bf0e6a 0x20c14c89c3024a))) (q (q (w 0xf4c237854b082a 0x58436640f788f6 0x494253888f0e6a 0x52437b49c38e62) (w 0x1b32447cc53111e 0x2eca447c88f1542 0x223c4a686cd0852 0x18ec07b85511386)) (q (w 0x131c273865f0c8a 0x1d1424f897f096e 0x163c23d85930b22 0xda426d8337066a) (w 0x2f74557874d06da 0x27945c883630e62 0x1d3207bc57509e2 0x2f7425b84bb098e)))) (q (q (q (w 0x1b340a4872689cf 0x1cc4222875e911f 0x2e4419e877d155e 0x16a4a6cbdd13ca) (w 0x223c09c86ed012e 0xeb434c8645094e 0x27943ac87270772 0x22ac376497f8e8a)) (q (w 0x270e4f281250272 0xc8437682830221 0x11e40fe80c501b2 0x1fbc25b8545099a) (w 0x1a643b186ef06e2 0x193c322860b0b92 0x1d6439389c3115a 0xfc5ee89e508f6))) (q (q (w 0xa0c492874c8507 0x16443a2849f12fe 0x11ec5c8857f0b26 0xcdc19a8bdd0b1e) (w 0x2122141c0f7129a 0x1b343a287310f76 0xa0c22b8451088a 0x3dc4a6858f08f6)) (q (w 0xdc401f83ae8507 0x1bb406c84790246 0x103c041808b07a6 0x191434c86350826) (w 0x11145d986cd0e62 0x313c4f2842108ae 0x151c47784cc888b 0x1bbc1b887ef096e))))) (q (q (q (q (w 0x129c32286990ec6 0x1d6439383b91386 0x2f742c7847b1722 0x24ca228c03f189e) (w 0x25fc228874d0976 0x1d1424f84450afe 0x2f742c7847b1722 0x3dc4a68337066a)) (q (w 0x16441418705189e 0x128c3fb840e81ef 0x1c9c15f82fc8507 0x167413385a0888b) (w 0x44402380e900d2 0x1b6c3768b5d0196 0xaac55d870480d3 0xc7403481a70d9a))) (q (q (w 0x1ad430585c90b7e 0x894111821f0c9e 0x1a0c17e86f3115a 0x164c39384450286) (w 0x279423d89550db6 0x163c3ac83b901ee 0x2b4a034c7170e8a 0x164c39381430d06)) (q (w 0x1b6c2c7875908f6 0x1a4150874512aa 0x16a034c9e510fe 0xfc4b640b18162) (w 0x3fc17b81ed15f2 0x1bcc10d81870162 0x3640148037167e 0x1bb435a817f0e0a)))) (q (q (q (w 0x52c16982c9059a 0x164c393888f0272 0xa843ac89e5024a 0x44c37640b18e8a) (w 0x1b32074c03f009e 0x169438280850592 0x44c49f80471696 0x21456286ec810b)) (q (w 0x5dc2d086b501d2 0xbe417d82250446 0xc7419086f305be 0xee415089e516f6) (w 0x22b432785c90c16 0x1d143ac80b100ea 0x1d342788924810b 0x11ec5c8849f010a))) (q (q (w 0xcdc19a858f17ba 0x1cc2034c06901ee 0x279419e8aaf0ebe 0x1c5c2c88068810b) (w 0x2c61dc871280d3 0xee4074c58f0eb1 0x1c9c4e186da81ef 0x180426f861d0906)) (q (w 0xfc30f860d0972 0x297c1418a17124e 0x164c2c787590772 0x18e431a86270c8a) (w 0x14cc3a68aaf0ece 0x2e441c1845d175a 0x2f741bd847307a6 0x25c207fc9e500d2))))))) (q (q (q (q (q (q (w 0x11543a280ff0af2 0x108422487311722 0x1d9a07fcbdd089e 0x1d3210fc8f51216) (w 0x1a6431a821f12e2 0x1a45c88a5f0c8a 0x15e42108bdd13ca 0x1d14447858f0eb2)) (q (w 0x3fe07f85910b26 0x1cc45dd837b12c1 0x27940348b9101fe 0x217437940ff97ba) (w 0x21942bb8211052e 0xdbc1d883a90c4a 0x12dc1b8892d0e62 0x3407f80850a0e))) (q (q (w 0xcec0098007002a 0x1d342a8855f06f6 0x27945ee8b910976 0x87e5c885510aea) (w 0x1ce01280730181 0x18dc62986cd1252 0x1d1438288f50c4a 0x1cc42c885770532)) (q (w 0x1a423a8371125a 0x3fc25d80850e9a 0x15442af833b0ac2 0x27945ee837b1722) (w 0x1402074c0e9043e 0xee410fc6cd111e 0x1dd43ac87450592 0x15fc2c785930b22)))) (q (q (q (w 0x2e4407f892d0e62 0x1d12133c9e506e2 0x163c2c887590dde 0x197c31482f986e2) (w 0x151c13384db09ce 0x2e4425d808501d2 0x87a074cbdd01fe 0x1ca10fc74506e2)) (q (w 0x1ce5ff809d0592 0x1cc455784f11299 0x2e444f280ff125a 0x1d141dc821e85f7) (w 0x163c10fc5910eb2 0x1584627807305f6 0x263c2a689ed0676 0x3fc496873101d2))) (q (q (w 0x11d45ee837b1722 0x87a039c9e500d2 0x24b4398858f0b26 0xf7c19d82fb01fe) (w 0x2f741bd8b9100e6 0x2b741b740e993ca 0xd6c35a86a10022 0x1d640d38123045a)) (q (w 0x136c1334025804a 0x1d340c085490996 0xb244bc829d0532 0x9437680950e0a) (w 0x219433884150106 0xbe431286990c6e 0x1cc42c785930b22 0x11c41e980ff125a))))) (q (q (q (q (w 0x1cc1ef833b05f6 0x27945ee837b1722 0x4f444e402581d2 0x3641e986db081e) (w 0x25ac376847708e6 0x1d1407b842913ca 0x279407f892d0e62 0x1b340128b9100d2)) (q (w 0x2afc4b140738b22 0x12ec3be84eb1032 0x94042c08501d3 0x2f7407f8073067a) (w 0xcf404240739722 0x945c88bdd01fe 0x1584138854e810b 0x2c00a80bf02fe))) (q (q (w 0x3a44c28ba3151a 0x2f745c884bb1782 0x3a6012807301fe 0x142407bc1eb1521) (w 0x3fc496834d066a 0x27945c8802517ba 0x254618421f81d2 0x15fa133c6ed17ae)) (q (w 0x2e440bf84f90ac2 0x14400c42f981fe 0x214435a4019812e 0x30217dc03f0086) (w 0xbec618808301d6 0x8c00c86ed01be 0x18441d182f90322 0x3dc5d183350736)))) (q (q (q (w 0x87c284898503d6 0x2f7407f892d0e62 0x31404280731722 0x9423983d308ee) (w 0x6607489e500d2 0x139c01f865b0759 0x1d1426d872f0772 0x7443ac85910afe)) (q (w 0x2e440bc858f05a6 0x3ae042807301fe 0xe2421186290c39 0x139c300834f0cbe) (w 0x136c27c87590772 0x16442bf858f0e8a 0x24b4398845d175a 0x3a41e9808501fe))) (q (q (w 0x942398545096e 0x3de5c889e500d2 0x1ad400e815500b9 0x16c4102803f008a) (w 0x2d5c0c382670cc2 0x1c140e581e90de6 0xb341648ba3174e 0x12dc2a280eb01ee)) (q (w 0x24b439881c30032 0x1cc5c88bdd01fe 0xf4c23b80c5010a 0x2794034802508e6) (w 0x2f200cc0e90e9a 0x1872075c01d02aa 0x129c0e8c3a9070e 0x23fc21284230776)))))) (q (q (q (q (q (w 0x3ac35a85910e8a 0x25437680d90102 0x1f2c20784150106 0x11745d686290c76) (w 0x21407f892d0e62 0x11cc1ef83d308ee 0x27945c88069004a 0xb2438282d1059a)) (q (w 0x2d444f040eb80e6 0x3ac32f8b570de6 0xb34164817f0e0a 0x3fc496873101ee) (w 0x3a43a6807317ba 0x2e444f28025096e 0x14341dc865881d7 0x16442bf874509b6))) (q (q (w 0x3ac2c782d30eb2 0x2f745c884b70a8a 0x11cc042807301fe 0x1d344f28069004a) (w 0x2f7400c851101d2 0x18ec6264019804a 0x103c1a08846804b 0x162c39d40698822)) (q (w 0x1cc2039c0190e2a 0x2162108427125a 0x1442074c19f0421 0x1e7450b40eb8386) (w 0x25444040f789ba 0x87454740ff8682 0x18ac1d641eb808a 0x30413b80bc843f)))) (q (q (q (w 0xb36124800284cf 0xb4619e89a10e31 0x18dc20a8467022d 0xb4e31586250b92) (w 0x1e9a17cc2c912f1 0x1aca17dc1f303d2 0xa17ec7430296 0x13221a6cbdb04a6)) (q (w 0x106a1adc1ad034a 0x2f8a1c3c3dd087a 0xd1625d83451516 0x17121c4c13b0da9) (w 0x24d41dd8043162a 0xe8e2348c308737 0x274221ec3051741 0x745d54445860a))) (q (q (w 0x114606b87bc889f 0x2fac5b4834d1501 0x115e13d810488ab 0x10610c80411085) (w 0xa3a233c3f50179 0x49c5af449f8af6 0xa7c0de8aca824f 0x4c437544df853a)) (q (w 0xaec14a44e78d96 0xec0fb850889d7 0xc741098b8a8077 0xaec5c741f78642) (w 0x119e1fd846689f3 0xfe2280c7330e19 0xe7c298454584aa 0x8ac10545478732))))) (q (q (q (q (w 0x12722b0c19b0392 0x279c4e34575989e 0x2a1c3794577935e 0x16760bd88728af7) (w 0x1a0a2dfc5190a19 0x134a306c2f705e6 0x67c502820f0a5e 0x19665f084168c3f)) (q (w 0x282232dc7a10b0d 0x89448646b38026 0x28140cf8b3c8d97 0x134c0de8ab28dab) (w 0xdb40df84fc8e67 0xc841a98988837f 0xd4e30585c90bfa 0x48a1b6c63d143d))) (q (q (w 0x1cee028819b14ce 0x1c823afc09b184d 0x105a357c6af044a 0x2e9a21dc43b07ba) (w 0x2aec14f85d904da 0x111425f4207840e 0x2fac11a87f9041a 0x188c50c420d839e)) (q (w 0x1b142cf87428c47 0xacc31747218df6 0xacc12489668c5f 0x73c5748acc8eeb) (w 0x1cee051873a8f3b 0x2244ba82b31165 0x4a60948b328f77 0x1ef610e88011891)))) (q (q (q (w 0x3323fbc0891545 0x10dc49847f9830e 0x472400c149056e 0x5840594843812e) (w 0xd0421384128167 0xdc423d88e4908f 0x11ca424c47908ea 0x17041b88645187e)) (q (w 0x212406281130cee 0xd642b584e890a3 0x343d041ad835a 0xacc14443598026) (w 0x15ae2168c5089d3 0x1fca1d6c40d0759 0xab42fb440d84da 0x6bc26b45f78f72))) (q (q (w 0x67c56c41b98372 0x1fce0f68af48f73 0xbba42ec79d1721 0x6741058aed0fe6) (w 0x21ce62787268fe7 0x48a311c623181d 0x2e14315488f97f6 0x29c08e88fb024a)) (q (w 0x22ce1f38416913b 0x1ffa472ca430eb5 0x241a477c47d08fe 0x27c43ad48fb824a) (w 0x24964e5892c9217 0x1c82498c9071205 0x284439f874109ba 0x23438047218e86)))))))))) (q (q (q (q (q (q (w 0x217c37d494d8d92 0x9601285fa90bf 0x60c58381a90405 0x17142f585c30fa6) (w 0x259e04486cc8353 0x28ba4bcc9110245 0x154c3ad497f8092 0x15061e984b70a82)) (q (w 0xd8e047836310fd 0x142428583710fa1 0x10e0218b248a17 0x30a0f5c3bd03d5) (w 0x6f60df84fd037a 0x154e35681350e3d 0x243a4c7c08b01e9 0x1a6a0f7c1ef03da))) (q (q (w 0x1ae234fc69f0262 0x1a7e34f8145026a 0x1cc43ae8aaf1199 0x241439148cd8e9a) (w 0x19542b18860920b 0xeec3ea893490c3 0x2026404875a8fab 0x1d6a1f0c3e10eb5)) (q (w 0x94c3ad425184a2 0x158e2b1875a84a7 0x1d6a2a7c54f0eb5 0x15443ad454d8a9a) (w 0x12ee25d875a8aa3 0x1d6a260c5330981 0x14cc12c454b8a96 0xf9e29983e684b3)))) (q (q (q (w 0x1d6a1eec3dd0eb5 0x15243ad43df87be 0x95612a875a8a93 0x12fa2afc55f0eb5) (w 0x22343ad44bf8a66 0x2386470875a911b 0x1d6a420c8410eb5 0x1df43ad46558caa)) (q (w 0x246e48d875a8efb 0x1d6a4afc53312bd 0x26843ad49839306 0xffe1ff875a9343) (w 0x1d6a225c5330895 0x14cc4ae427384e6 0x206640c875a92bb 0x27da4e1c9db0eb5))) (q (q (w 0x272c3ad49d18a66 0x276e520875a9397 0x1d6a4f8cac70eb5 0x25c43ad49f7954a) (w 0x24b6496875a92e3 0x1d6a3d3c7a70eb5 0x2c3c3ad49ed93da 0x2826585875a93f7)) (q (w 0x1d6a444c8890eb5 0x19e43ad486d90da 0xfe61fc875a8cf3 0x2e424d8c9b10eb5) (w 0x2e543ad4a0f8a66 0x18e29980629437 0x1d6a12dc53304b5 0x2f3c3ad408f811e))))) (q (q (q (q (w 0x29065dd875a9463 0x1d6a24cc4990eb5 0x14cc4a247798ef2 0x2216442875a928b) (w 0x1d6a4b4c53312d1 0x25f43ad4a43948a 0x291662b875a92fb 0x265a49dc5331275)) (q (w 0x14cc5af49978a66 0x296e606875a94ab 0x1d6a533cbd90eb5 0x14cc4194a6b98aa) (w 0x216042875a9067 0x1d6a17dc2fb0eb5 0xd143ad42d185a2 0x10f621e875a868b))) (q (q (w 0x1d6a222c4450eb5 0x1e2c3ad43f187e2 0x29ee2998c1c8f17 0x1d6a1c3c3870eb5) (w 0x10ec3ad46598cb2 0x15162a2875a8877 0x21724a3c9470eb5 0x14cc459485d8a66)) (q (w 0x22ce492875a8a67 0x1d6a1b1c3630eb5 0x1a8461a475b90c2 0x24965ba86a690c3) (w 0x2754540c54b05dd 0x1c9c0e7880305ee 0x1d142c38beb0426 0x4842598421024a)))) (q (q (q (w 0x21ac4cb8051014a 0x5c2928a6901ba 0x5c29284b314fa 0x48453480dd1822) (w 0x267a292c051014a 0x149432d4a878a5e 0x14960288a6901ba 0x2b3a32dcc6b14d1)) (q (w 0x484292865b039e 0x1d12292c051014a 0xf84527465b9786 0x1fc63f8811694d3) (w 0x22ba1abc3570a51 0xcd44784a8b8772 0x57c0ac8bf291e3 0x2dac214878c82bf))) (q (q (w 0x2a561e084b49523 0xb52550c07d01f6 0x15c15c427584ea 0x15e01489bb0072) (w 0xe42268aa10179 0x2a861bd8ad48573 0x2a3a552c4bb0f39 0xbf43924abf8432)) (q (w 0x14040a586a885fb 0xdc03345019656 0x7406146a98476 0xd844fc4ac593c6) (w 0xe260a4838886c3 0x1b341c48ab10e39 0x7ec0d386a08713 0xbb4281854e8d43)))))) (q (q (q (q (w 0x2e741f687668a07 0x23824fcc6350772 0xffe1ff83e10882 0x9621f5c3eb0ecd) (w 0x40e178810304e2 0x129a220c5f518b9 0x1d1435a8aab0282 0x8e01180ba8283)) (q (w 0xc72074c05101d1 0x73c07445f5855a 0x1c9a558c6f31752 0x149437946838d06) (w 0xcbe19785f48a4b 0x2a22563c1dd038d 0x61c54c4acf891a 0xefc11285289533))) (q (q (w 0x1a7c3d286cc95a3 0x2b4e1e5875c8f4b 0x1af256ec4dd0bdd 0x293235ec6df0266) (w 0xf9c047446d88da 0x1b7e569857287cf 0x59e0b382410785 0x90619c849107cd)) (q (w 0xf0e5d4861114a9 0x13a21a6c34d17b9 0x15542a644e9811a 0xaf456d828e95cb) (w 0x18444594ae982fa 0xf8432c48b38976 0x220e26d88828cb3 0x2be625f879d1751)))) (q (q (w 0xa583cbef0675 0x57428f4b0b84aa 0x2c561f0892a961f 0x83a592c0dd1489) (w 0xfc45542318462 0x2cae633817e9157 0x113c5534ae995d2 0xfec02b82b9037a)) (q (w 0x12d41e083c5091e 0x164435a86cd14f6 0x2b3c06d848d0b2a 0x4d409286db14aa) (w 0xdec1310256 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1917106),(12,2039994),(13,97019875908622913506574353),(17,6789163015433339715732),(18,1400676114867347478),(23,1080966727188471920),(29,8855495625549374685325),(32,15975173127648921772049),(33,12322934004626560901137),(42,4464630027627306311705),(43,68007981018575742002372745),(44,66498631664601462463430801),(45,986375740105891990),(49,119861197004915),(52,103371643899066700337438802),(53,19646778751849431402987537),(56,6937411062853300212682059015684176),(57,14631256184),(58,2039872),(66,986354846498824281),(71,121510666362994),(80,1288065229636452369),(88,1080966171660525626),(89,4462667441651053929332178511077516),(91,64987511270063823201181838),(102,16926990828142991851642902),(106,14206428078128464511811598),(113,827018904956652917954401984559),(116,127005338452127),(117,129207784521771),(122,4169256925422543880209),(123,36574175471421786637598734),(126,14832607381),(127,31435871731103500308176927),(128,10671570977),(129,544750443698991235197847158899),(134,1967611635298214628990811881299983),(135,299598114081900267279946555406),(141,720663361889706129),(147,15705260215),(148,10551749296388726538257),(160,1585390223801155613),(168,15906078861),(175,9150598470542459920441),(179,8892253987565024190600),(181,557129238669591922963502260255),(187,222104838832168),(194,13208413748962376736809),(196,886453927976544622506295017512),(197,1581152),(203,8892371075658583056529),(209,96768365805614),(211,10671562897),(212,86743637538542289527496718),(213,33853797224871843798065196),(214,4132543599405718667321),(219,4868293345967603203088656224075916),(220,127006882013353),(222,69823767959814360736735263),(223,136355549880457),(232,826975986208353579167042306118),(234,1053944579131490446),(239,31133049957870934872547345),(242,8855256894083166642233),(245,4169428079252425007121),(247,544757696995631995089851752600),(251,792352958149339777467081490464),(254,3288653839),(259,6752305564330484818070),(260,792729753094307879),(262,8671005648673207345294),(271,237499880882190),(272,11806208971389213605905),(275,106115422871725),(278,96217939001497),(280,1085463728806477966),(288,995413729310515357),(290,986391134476689561),(294,34155733405747540530479118),(295,72844680538322124993282214),(296,100617462112370),(297,102816485367922),(298,102816619585650),(300,100067639189619),(301,5030631863352923613366808732680307),(304,34456636623030742931537938),(307,7969808679346279465096),(308,113652751966364216383438932),(311,103916131229862),(313,8338914727845095194738),(314,9150449855604658192552),(318,136355885252797),(319,16442949781),(321,29319845722928921512116294),(327,1121499123901980838),(328,277330306866150151540777033775),(329,2454448892348718271449158518186031),(333,13577348635934461534225),(339,1842038771873669164),(344,9150666051479267631279),(348,557121380504172481232485064840),(351,131954280636463),(352,1008911879848984609),(353,128655746875456),(358,1916979),(360,5030631863956759257319367841996864),(361,101250895091998261088796686),(370,2398342468351690014751),(373,851283145722814619),(380,136904701304985),(381,842273747243212914),(382,9150593972439249518625),(385,2250764014361208225820),(391,106115557032093),(392,1040455771018895529),(394,1080969473349263407),(401,1445717609303179296),(405,12322934004627232448526),(407,299610809352780439751368302624),(408,282281462375986494279235624992),(409,12618036865013211652127),(415,436896997509955606),(417,55501881152025147395994231913723822152),(418,1058472920455127154),(420,127008761258150),(422,1917109),(425,130869429999517199419834399),(426,299615645461810701747874029590),(427,7464223873909382567510261274902572),(428,129205167054999),(429,1612345298024603689),(432,127008157278374),(433,1049462423068270706),(434,118211527385238),(438,15938383244286520385567),(441,8855473083357954695207),(442,15705260107),(443,127007620407462),(444,3911115109379363454986),(451,968391028141899890),(452,1008911880117485601),(457,968389379344294041),(458,129207784546474),(461,31133418915257762749530129),(462,53199082463666751791022216),(464,1364652816010543136),(465,225331384312119664761597247502),(470,12322825909438941159438),(474,1008893188419747873),(480,123709286916241),(481,132506319429747),(484,128655343878160),(485,123159664599129),(486,8265109733854420320400),(487,132503232192657),(488,132505379938449),(491,103915929870504),(494,118211795902578),(495,120410819158130),(496,120410953375858),(498,2730433400723600564246),(499,995415378846449875),(501,12618036868312149450837),(504,1040451924875460722),(508,1017933376915914866),(511,8338941751643963318386),(512,14508844018487257410519054),(513,106113676992527),(514,26599578080260235488075790),(515,963870386419859479),(516,73752592536779443454320793),(518,8523229028602338467990),(523,14497276114),(524,972895731106103367),(537,34155733486830477375823897),(541,136903627808882),(542,869297544567668850),(544,11474419802734741610528),(546,869297544567799922),(549,9187491979034602586227),(550,123709622419609),(551,7969745628951496261777),(552,10671595675),(554,842269899086766222),(555,66497598520821549844570252),(556,1117015867454570701),(557,864778000343892001),(559,436899197472727065),(563,7859263322892843270280),(566,121510397894859),(576,3579078221848289452046),(579,3431499767861029175324),(586,8301958157414907936913),(587,11806704430571753766944),(588,6936818041063652671602),(589,7121285486748886106257),(590,105563585519647),(591,1121524412870746278),(599,8486322008206566809616),(605,129208120270962),(607,15436898419),(608,15705333875),(610,3837386685927330725902),(616,571996609764109550677930729494),(618,7121285486749087408273),(623,8597025012095827361942),(627,9150296712871999447073),(628,11437526309087280939033),(629,6752323580377926148246),(635,1117024664621465777),(636,55315034689386229911437448),(640,8265123235306245586977),(641,73753219811632046230691954),(645,71335294344835264269377550),(647,8670987648569556943002),(654,8855504637145870639246),(655,100616052662417),(658,118210050646062),(659,819734300642762767),(665,981903480452710515),(666,931039112868091517959456620582),(669,93696068076206599713513494),(672,97863179329587),(674,8338910223695779127410),(675,1085495068377850032),(676,134704335839346),(677,124808731189362),(678,134155586912370),(679,134155586650226),(680,134154512908402),(681,8486367044206531452959),(686,4206118886174890352650),(687,136905641074802),(688,1085470326815842477),(689,134704470073458),(693,12618117929805699014681),(698,100615783194655),(699,71031476294353117611524250),(701,11812397102),(702,65289853522512868277403784),(707,1917146),(710,1751962934324183098),(718,1080969475833340048),(719,4464580488031405129753),(720,213308745809960),(721,34456525915544702910005266),(722,27179237386),(723,27447672842),(724,224853617901608),(725,13873068559294688067700),(726,3023169),(727,3514655),(728,3547439),(729,750248187656341085507639566350),(730,1288125153087315990),(731,2398328957002448101393),(732,9150422813657874776121),(733,3514649),(734,96768164479022),(735,1085496716369961130),(736,3383583),(739,9150593972441799458873),(740,3547423),(741,216057524879400),(742,218256548134952),(743,129204428857517),(744,216059672625224),(745,1598813605334491183),(746,9150593972440189042721),(747,3186983),(748,100617193595030),(750,9150449853955188408377),(751,164380478373928),(754,10551974489564368805902),(757,3481903),(759,34155991687194967395319822),(760,4868253721609369236536256702439450),(761,96718529974000387191210001),(762,11806461178467179749408),(763,36572404390318332344320032),(766,3547447),(767,12323433926726932578318),(768,8485970702149616328786),(773,3547457),(774,765697708895248445),(775,16926990841650492131688462),(776,1085496717980950733),(777,2908499),(778,222656742391880),(779,1040451374918820039),(780,224306009833544),(782,826975986097646090927729082438),(783,132506655146159),(785,4169432573505733533710),(787,3481935),(788,3514703),(790,3187027),(791,36572035396880715940618265),(792,11806208973589243494429),(793,15906463915),(794,3383639),(795,3449175),(797,3514711),(799,3383643),(800,127008023134361),(801,36573880323514957748928556),(805,34155991763780352531103776),(806,1053945129088696474),(808,34156139261156903793066016),(809,11677196303),(810,9150643533480191475826),(812,1117016967100424306),(813,136354475475033),(814,1400676665629884454),(819,1080950779504091151),(820,36271648864101102483046444),(823,105563720744993),(826,34155991619645371098333201),(827,2951812335760220307470),(828,1017916332539568242),(830,3416435),(832,36574175471427282517884953),(833,105565599793213),(834,2730433392477196206094),(836,1896081971361808440),(837,123623216985036756825120782),(840,8892389092256384262289),(841,299615645461891771489036132384),(842,4169297444625050714129),(843,19647258394225192691040270),(844,3383631),(846,6899906540717217112215),(847,711652313672458273),(848,7084265880765442957359),(849,842274846687944858),(852,72845455256526777952116872),(855,8633940996796946661425),(857,15503999127),(859,864778000343957537),(862,6862900447730471485473),(864,1540347076876484630),(865,127005942538399),(869,34155991687204313848086545),(871,463043376060961994285355622414),(872,128655343976476),(873,126456051392551),(874,1117024664487215279),(875,869298093518168209),(879,113648177637759674756169784),(881,101167352111254),(887,1504264404458881094),(888,2398328957001978265617),(892,1008893188151312417),(895,128655344189494),(900,9150593984536695742522),(904,544759510679549847462653173908),(908,1035945574924869696),(912,5030631862445970836595770831593519),(916,1117015867252736089),(917,69521499751088576540115046),(918,19647258430245742634549270),(919,128104850071694),(921,9150666051479267647654),(922,131956428898385),(923,869297544366366874),(924,131956026589296),(925,102816619552927),(931,9150639029324163661929),(935,132503232192687),(936,136355146842232),(938,1008911880251703329),(941,9150643533480057020530),(943,968380033428308121),(944,14832836817),(945,3383655),(946,2629919),(947,1540287703315832914),(948,2548015),(949,96768432914478),(950,2629935),(951,1589806406348177440),(952,2941215),(953,19647110820264355939172366),(954,54103894787536067051593742),(955,3449209),(956,1042382087290659613793833115686),(957,9150593986187708997784),(958,1058473471284658290),(959,119311441690777),(960,3383599),(961,3088671),(962,36573843403009611417452576),(963,57128054056024804384047118),(964,12986944725439260139551),(965,1013430327111262322),(966,1292586425275514912),(967,34155733468806181718056982),(968,8265127745504016564378),(969,109412078534798),(970,36573843430029008950460454),(971,11437445227251558137903),(972,3481959),(973,9150666051479267770566),(974,1080993118353318063),(975,4021867631414115401768),(976,1058448728514674830),(977,11142297321521979711530),(978,7084261376618140016671),(979,846779546565165170),(980,11806425149669892284448),(981,26296202859679909463449626),(982,118211191816345),(983,1044962120432017583),(984,1008911880251637793),(985,127558852591791),(986,1013397337400287374),(987,968374535870169230),(988,1058472918575866001),(989,36572035410387666330664985),(990,279803768724034196522601160718),(991,1058470170803470504),(992,1013416029701980302),(993,1292580927314640918),(994,19647258394216945615552526),(995,103914385440826),(996,968361891486441614),(997,3514721),(998,36572404390318332344270870),(999,1013431426891849943),(1000,6309146801864008130574),(1001,3449143),(1002,3579082699059637698577),(1003,11142342363015744405542),(1004,1445681871819423758),(1005,3383607),(1006,1445722008624758840),(1007,2629943),(1008,19647073926779507122053142),(1009,2810167),(1010,31131869213123432084135958),(1011,2810143),(1012,26599578080260235488083990),(1013,100615985537169),(1014,2547999),(1015,1080993118353596618),(1016,16624574865262352122691598),(1017,8523238035801391882410),(1018,9150593984536427307062),(1019,10551785333982039891993),(1020,31131906138136776894832662),(1021,106114953125934),(1022,106114751733806),(1023,213310893555784),(1024,36573585072016539659739153),(1025,29319845722916825407553568),(1026,986391133402873998),(1027,1062978718233223343),(1028,1062978720179241074),(1029,19647258394225192422604814),(1030,1508759207389298720),(1031,4169401058205423108110),(1032,136904834941030),(1033,1085494517078286505),(1034,1062978719843836079),(1035,2951794321361710825489),(1036,8855495628300301713522),(1037,85766269542459),(1038,123702105399360),(1039,36574175471417937675730958),(1040,19647110820264355939139598),(1041,116560246309013),(1042,14508844000472858901004302),(1043,34155733468821026131673119),(1044,3481969),(1045,1914091971019407408),(1046,7121285486749087408281),(1047,11806208971939372072977),(1048,120406858686539),(1049,986405979695562867),(1050,968376734893449369),(1051,1116998273120780461),(1052,65289669010057027776749704),(1053,1544801199621603384),(1054,102816753819802),(1055,16624574905800796888285198),(1056,842273746773524594),(1057,87971601793177),(1058,26297162157928486757777430),(1059,12618117938603604238358),(1060,66196436950019579624816654),(1061,990912328639144095),(1062,13872496542762075086873),(1063,13208332681418425950255),(1064,66196436693305051794628622),(1065,7084391996402779259034),(1066,279794095952431733781381193750),(1067,19647258430258388293386262),(1068,103915594293390),(1069,1058448728514699406),(1070,1080993118353219699),(1071,8264961083723387428887),(1072,91280983714334314741415950),(1073,91819892490382),(1074,3449191),(1075,4169256927072885145631),(1076,968389380955103382),(1077,14430126247),(1078,986406526230118514),(1079,118211594494102),(1080,120410617782426),(1081,1499200),(1082,123709622509772),(1083,8080646800015419990166),(1084,4464548965583463874585),(1085,1116998273120706712),(1086,702645114417717281),(1087,123709890977992),(1088,31435871654542306642878486),(1089,1693488165703065656),(1090,842273747041992818),(1091,869297544030929050),(1092,986407080079573106),(1093,12323397936960361390094),(1094,1017933926604423282),(1095,972895727683584150),(1096,36572404367797585294180384),(1097,19647110851799450076315670),(1098,1058458625931436205),(1099,123149664657439),(1100,36574286084320138514333728),(1101,986391685037965471),(1102,35893517057391628539280299819450884110),(1103,29319698144468883111936022),(1104,29319698112917294823981070),(1105,36574175471427282584993817),(1106,968389932053258440),(1107,936845490254913676),(1108,1013413832088191132),(1109,986376289995956239),(1110,1585329197751697440),(1111,3579064711052293357600),(1112,102815746965565),(1113,8892389116448727556210),(1114,26599578134303431016497166),(1115,29319698112917294823981078),(1116,1657386792527921249),(1117,26599578080272879938953242),(1118,1585333595798052896),(1119,12282306713),(1120,6789122479188201341073),(1121,15571149026),(1122,13356171447),(1123,968380033428299918),(1124,10551929453568162258970),(1125,4317051569790144544820),(1126,13208985775941826256994),(1127,8486186877130685997079),(1128,542278793642921171429886263318),(1129,101717107900569),(1130,869282149525799054),(1131,65289927295978364233457804),(1132,1058469622188753101),(1133,136901480038553),(1134,29319845722928921377816598),(1135,1058466873409683661),(1136,1117016966630621298),(1137,36574286156395326617550880),(1138,1058472919313989746),(1139,130576975463107039395577870),(1140,103371643899063401802555474),(1141,127005405601937),(1142,1062978719844090060),(1143,1747449987975569480),(1144,1117015867454496920),(1145,36573843362462369485094944),(1146,12322934004627232448586),(1147,103915862737067),(1148,7564079388915934544008),(1149,118208171483169),(1150,96718234826095207838384153),(1151,1008911880117420065),(1152,12618009843415447429145),(1153,702645114417979425),(1154,886437612163876186140134916160),(1155,118208238706833),(1156,990912328102273183),(1157,1017933926738837618),(1158,34155991687204313848217632),(1159,544757697290793403921059741836),(1160,118211594076303),(1161,931039717331005828323848421448),(1162,36574286124867380446691360),(1163,11806461196059701379097),(1164,968386083359547545),(1165,1062978720179503218),(1166,1044962121573015718),(1167,183624683593798),(1168,66797320934748323840253977),(1169,846853145309220565352855535686),(1170,9150449851753615007760),(1171,100957481266341228285886534),(1172,7969898764532966408340),(1173,127008023134391),(1174,120411020517490),(1175,12322888965331752443921),(1176,64985666478548018057191457),(1177,127008761258167),(1178,1288047087694561297),(1179,118211593429015),(1180,127008090284182),(1181,842273197286178931),(1182,118761685852343),(1183,29319845686869884500394006),(1184,11437508310082001494038),(1185,299615645461932312131952443417),(1186,123709421101171),(1187,120410952818802),(1188,1540347077950373975),(1189,8855495625551522644155),(1190,8855256894083166822423),(1191,1058452027854921882),(1192,986394433817034909),(1193,4169401060404110942239),(1194,121510733349021),(1195,127008090284191),(1196,10738720922),(1197,87971601793039),(1198,837770147146154099),(1199,1040433780786192499),(1200,136903762043084),(1201,8670987640872774353070),(1202,127008090284215),(1203,83566574952471),(1204,6936818044912748806259),(1205,3579060207452397232153),(1206,53199119357155448965939336),(1207,1508723469435715601),(1208,129208187412594),(1209,1058449279075893421),(1210,10551785325185745502233),(1211,130306826453197),(1212,968389379277144214),(1213,986403230916870298),(1214,846779546565034098),(1215,26296202859679910470090783),(1216,120407261962397),(1217,102816686727282),(1218,1058470170803519662),(1219,986399382491603098),(1220,10551929453568162258958),(1221,66497856833787026402918545),(1222,127006881923177),(1223,34155364430346863832670225),(1224,34155991763778153507848224),(1225,4169450606599229603872),(1226,12987052816778589241376),(1227,119861331779699),(1228,11437373169657520111641),(1229,824246703410585742),(1230,544759208448090440205664985228),(1231,1117024664621359281),(1232,74962256311735308865028210),(1233,8375664079363223412878),(1234,118208171557006),(1235,29319698112935438443741216),(1236,1013428126947156118),(1237,1116992773347090489),(1238,74961665925842512922214550),(1239,1058448728716075162),(1240,1058472919582457970),(1241,869290946491195534),(1242,34154552733070276901994527),(1243,224854087557147),(1244,1747432393037717551),(1245,123709890822301),(1246,1819489987075645487),(1247,102816485294234),(1248,986394433816969373),(1249,1121520564580032626),(1250,1085463728873414798),(1251,1058449279075868826),(1252,1058472369826644083),(1253,1058472920589369458),(1254,1085463728604979342),(1255,1932165742687092768),(1256,7121285485649173102707),(1257,1058470171877400746),(1258,1058470171877269679),(1259,3579064711052293046286),(1260,127243907148985244444270679),(1261,1117016964818419826),(1262,1121523314097250473),(1263,1040428282691272873),(1264,11812593834),(1265,106115288629401),(1266,1786042),(1267,864795044317855900),(1268,864795044317896860),(1269,69521499733043391301541920),(1270,1017928976990388338),(1271,1896081971361939512),(1272,9150602976892477169778),(1273,1040432681274695830),(1274,11806208973588706598929),(1275,1117016964482875506),(1276,8376924878735887951176224987611223),(1277,8670956121171934175346),(1278,128107534688406),(1279,279794095989347741577211330592),(1280,8855495625552529277082),(1281,8855495625550381531290),(1282,15503999119),(1283,118210788769881),(1284,8670816494190054449266),(1285,986391135013691551),(1286,1504255606821888014),(1287,1523827),(1288,8486511180284925698087),(1289,460561452497207478587918385178),(1290,86871082655759),(1291,1504258906229702670),(1292,1657386792259026961),(1293,1058469622188793970),(1294,4169401058205691543566),(1295,12617969311018801094687),(1296,62871706577752443885592712),(1297,14430126223),(1298,1058469622188712090),(1299,1013412731167154326),(1300,120409073909919),(1301,2398324453952106733582),(1302,1085496717980688557),(1303,26296202859679909463449614),(1304,1040449723973427314),(1305,34155991790804699544371238),(1306,864777994169081871),(1307,986391134678106271),(1308,96218006151318),(1309,96218006151321),(1310,102816149790893),(1311,1035914781552861214),(1312,990912328974811250),(1313,1058473471284396146),(1314,842273745968218226),(1315,102816753819818),(1316,101716571013289),(1317,85768416796703),(1318,121510666354899),(1319,128657559011482),(1320,7969898751338826875028),(1321,837765749569536142),(1322,1785971),(1323,842269349196808334),(1324,119857237205085),(1325,1121516718168154226),(1326,1013397337601654926),(1327,1585329197751664672),(1328,869296989174112314),(1329,9150634525731381903510),(1330,833266548525547670),(1331,102816619290738),(1332,1053962723757604978),(1333,109413957820530),(1334,123155771564063),(1335,986391685037899935),(1336,118210855952538),(1337,31133418919791602235080726),(1338,1035927975692394550),(1339,91819959640206),(1340,1058470170803527855),(1341,123709622001779),(1342,123159933321309),(1343,96768768680081),(1344,8375772172352155369586),(1345,792729753094504593),(1346,96218677321873),(1347,136355079987377),(1348,990912328639144093),(1349,4169401058205691854880),(1350,1121523315976298665),(1351,31133049948863736691679246),(1352,29319661219437393809235993),(1353,1117024664621293736),(1354,8302025743848803926161),(1355,13208337187767973240879),(1356,299615645461891783583664103471),(1357,123158187483167),(1358,1080963972637270070),(1359,66498484158208914712928410),(1360,8670960626971792859293),(1361,1288055334098952214),(1362,8855495628299160641650),(1364,120406858768467),(1365,9664471121),(1366,463043377573595008880301309966),(1367,15435751495),(1368,1040434328931033134),(1369,9150666051479267508390),(1370,136354877808745),(1371,824246703410593945),(1372,8707921672960638042284),(1373,101167352111263),(1374,1013406134097330321),(1375,255041945181136770822800809998),(1376,31133418919791599013773329),(1377,102264246001680),(1378,65289115477109534427873425),(1379,10994750418568285085706),(1380,1013431426757615773),(1381,842273747646120104),(1382,129205167063215),(1383,1013430326775996573),(1384,13577312604388260847633),(1385,136354475982937),(1386,990912328102273181),(1387,6899906535768945041562),(1388,1058448728514674833),(1389,842274297670369447),(1390,299615645461855733345564278798),(1391,102815746203699),(1392,127558852731046),(1393,2398324455051618361358),(1394,124258907758706),(1395,12349530255),(1396,136901748514988),(1397,8782877617357913024862267493269518),(1398,1040432681274720431),(1399,34154552733070276633559054),(1400,13208413754460270772262),(1401,1040437628540108969),(1402,842274846889312426),(1403,279800745413397015364444094489),(1404,1080990366956904563),(1405,31435871654537908059422734),(1406,4665429632826924035383116312084502),(1407,9150620988537844391975),(1408,34155733486820580227538966),(1409,1504242962169978911),(1410,12322888959833321889823),(1411,71032730817085660781297838),(1412,747734221765796391423100370962),(1413,128655411306610),(1414,1008893184392421391),(1415,123707340349585),(1416,11806425149670160719904),(1417,26296534901072137126412313),(1418,1040451924875731058),(1419,1085496717511073962),(1420,11806208974138932191257),(1421,129207784317098),(1422,86871887847449),(1423,842274297670369430),(1424,9664061455),(1425,1771099121151472033814),(1426,8080516178031087370354),(1427,8855301948225745174700),(1428,8486213926217247629345),(1429,1121499123834847404),(1430,129205167022126),(1431,14430052505),(1434,74962256293718160435437736),(1435,7932816109807967150113),(1436,1860048775021150222),(1437,747805852612901954708832616486),(1440,1504313883556061254),(1441,945838393240854617),(1442,106115422740637),(1443,213858971279387),(1444,1657386792259166225),(1445,1751930493697449994),(1446,10588894999310626013198),(1447,14508844018487257410486286),(1448,129206173704365),(1449,1040432681274704047),(1450,106394622792077815088644128),(1451,13208332681419566800943),(1453,12987624799770459693088),(1456,127008761372847),(1457,1589801458478759958),(1458,581892876302411263828397621402),(1459,26296534923593984359268377),(1462,824254950418817166),(1463,127008761258153),(1465,91280651564806763794784270),(1467,842273747780182166),(1468,1080969470195408960),(1470,1837521980522823709),(1471,299601136580997818180438376462),(1472,10604380175),(1473,100616455241785),(1474,1072111387911702669827462397966),(1475,7121289985950399856793),(1476,11806997106822568337440),(1478,15975173128199684227103),(1479,55617266144289887205113992),(1481,7969822193993922060424),(1483,66800826302568819349110920),(1485,128658095661223),(1487,113643491624268673533354039),(1489,136901614207129),(1490,1008911880251736097),(1491,98967926169768),(1492,1917043),(1495,123155906789409),(1496,1080963428250927248),(1498,26297162157928485549760526),(1499,8486367051903113371681),(1500,869293696008650897),(1502,1080990361923018823),(1503,9150666047630171045977),(1505,136349643186265),(1506,12987624804171660402720),(1507,117657945514073),(1508,571996609764109550677863374870),(1509,1085468127255675049),(1510,34155733468828174500757526),(1513,120410079993939),(1514,131957100331120),(1515,10603585551),(1518,1917114),(1519,14832820437),(1522,62870046208643023126274095),(1523,118211594076249),(1524,6973693518111768363158),(1525,1058448728581857422),(1527,8670987648569557074094),(1528,118208238706842),(1529,1116998272919207993),(1530,8855121781696299016225),(1531,1914091971019284497),(1532,65289816399338940839149704),(1533,14497276047),(1534,2398346975798534291481),(1537,16926990787607296603275286),(1538,11806425149670160793647),(1539,1585320401255899168),(1540,96723215973969593341706272),(1545,7121285482350571135129),(1546,11745443889),(1547,8080516178031825715357),(1549,1734183115005916078102),(1551,1058448728111824942),(1552,34155733468816078933450784),(1556,10588822942266880737311),(1558,1040455772025577647),(1559,824258249557745814),(1560,26297162157915291007500302),(1561,1400667868462891030),(1565,7490076195850933231630),(1566,1062978719844090065),(1568,34154552728566677006180377),(1569,96722736381154319414001696),(1570,10551929459065653248025),(1571,1080969475833340078),(1572,12987016787981905428497),(1575,1581239),(1577,12618009843414642122777),(1581,56523849616816649693036575),(1582,12987052816778924843040),(1583,1585320401323008032),(1584,1288112509710237727),(1585,100617260703897),(1586,1121514518943989943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573631,get4 s2573631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13f419a837d1031 0x1df40d985950b22 0x274c4d841b391ca 0x25c21fdc4bb078b) (w 0x123e290817909fa 0x6cc2c886170ca9 0x6cc19c88ec8367 0x165440c46178976)) (q (w 0xfec30b85050672 0x34c08941b38366 0x64c1184047808e 0x229c0f6824281a7) (w 0x1c9c51586ec8327 0x299c03387050426 0x36c01f8063000a 0x5e418981b701ae))) (q (q (w 0xe40fd819302f6 0x64e2ca81690d9a 0x64c4878c47114d 0xce40fd81690b2a) (w 0x2a420e41938072 0x7345358ae90e52 0x1fa437641b78842 0x18ec4a485508463)) (q (w 0x13340bf865f04f2 0x20c14f8181032a 0x1cac39883410462 0x9542a284b70976) (w 0x1d5409381cd1306 0x1002118ca55189e 0x14c4189c0490426 0x140c2cd86ed07f7)))) (q (q (q (w 0x5fc531877b04f2 0x107420f819507ea 0x8c40548a31053e 0x9540628755036e) (w 0x2ba453589830386 0x73c37981cd14aa 0x17c20dbcc4f024e 0x12c437680650f4a)) (q (w 0x107459380090966 0x9540548595053e 0x29ac4c18a670386 0x73c37981cd14aa) (w 0x45a118cc4f024e 0x124466808b0ee2 0x1cc437687590d9a 0x12dc09381b30b2a))) (q (q (w 0x6dc1188a550a8a 0x1bcc0e68ae9018a 0x260c4698127039e 0x6de52a8127039a) (w 0x1ad404186f10e4d 0x17415088410de6 0x65442d81b50376 0x1bb40bf8a671306)) (q (w 0x3b4079830b061a 0x295409381b70f4e 0x3b662780d701b6 0x1c4a079c2291505) (w 0x1a7445841b7805e 0x180c14b829d063e 0x44c3b985c10542 0x1e84105803f0426))))) (q (q (q (q (w 0x6ee0ce8873039e 0x135c2e284db17ed 0x284c561833d0142 0x42c439819d0376) (w 0x283a050cba90b0a 0x16140db80a115f2 0x5fc5f482ee8143 0x93c5e58359036f)) (q (w 0x82c40a81f10142 0x2865d4819b039e 0x82c050823710b9 0x283c5d4819b039e) (w 0x6ec50740a1897e 0x6aa050cba90142 0x7c62b985710ab2 0x1eb458f837b1129))) (q (q (w 0x1c1436680a9118a 0x8c615082ad056e 0x4c45284ed09ad 0xfd620b834b1272) (w 0x43c2e1853913dd 0x2a840628b1d0226 0x196c159848b144a 0x283c5d48a550eba)) (q (w 0xd0a245c6cd0dda 0x17442e2861b0c4e 0xee421a84310bca 0x122c40885910e8a) (w 0x102c2c085830706 0x136c36686ed0986 0x1f4c4a0856e8687 0x123425a44318eee)))) (q (q (q (w 0x4540928b1d086b 0x196c15984310b86 0xcec27883770eba 0x1b3426d80490686) (w 0xd6404f84d70de6 0x4c37687050106 0x255c4b2893907b6 0x283c52a84170696)) (q (w 0x1b321a1c4211752 0x11dc3a286ed1242 0xdec51280a5013e 0x2ea452a83db0676) (w 0x1664099874486ef 0x27440e180d50917 0x1b340248c410e4e 0x283c052809f0dda))) (q (q (w 0x61c04187590e0a 0x2ea425f879d0de6 0x1c141a1874d141e 0x13c6210888e8967) (w 0x11ec5d783a10409 0x11dc4c381c30e8a 0xcec1bd850f144a 0x1bb4024841d068e)) (q (w 0xf6c3ac842109e2 0x1e74379818717ce 0x1d345078ba9097e 0x12cc52a87050686) (w 0x1ad400e8bf88743 0x44c09486cd024a 0xe52094c6db12ea 0x17142f582050386)))))) (q (q (q (q (q (w 0x10845d483390252 0xd0c3a68187097e 0x1e7437980491296 0x283c5d48343097e) (w 0x36c062842110ee 0x295450780dd0dda 0x1c9c2c98ab48967 0x14f462088650992)) (q (w 0x45c3f886cd0b86 0x1242598083013e 0xe8406280dd0dda 0x1d643ce86f3030e) (w 0x12fc5078ba914aa 0x45e38283430e9a 0x2c74317858f0eb9 0x27c37986cd030e))) (q (q (w 0xd0c3a68ba906b2 0x283c06e86ed01b6 0x106434243a194aa 0x70c288837108e2) (w 0x44c2e285eb040a 0x106606281870092 0x29b2259c87714f1 0x12cc37984190b2a)) (q (w 0x36c06e86ed0742 0x1c143a68421141e 0xd0c25f8a551752 0xcec1ed841a8743) (w 0x12fc3088a07068e 0x29545d484210686 0x2ea40e7893a8833 0x4c415580cc8967)))) (q (q (q (w 0x140e2cb872689e3 0x29436686ed09e2 0x61c20c8083013e 0x283c1d084b30de6) (w 0xd0c08b87050e9a 0x2cac162865a822f 0xdec512889502fe 0xf6c462833b107a)) (q (w 0x2a449e8417083a 0x108408b8a0f1752 0xafc3b943a194aa 0xcec02482a10786) (w 0x10741ed86f3118a 0x2a449e84170142 0x37436d86ed0256 0x1c9c1d080c501da))) (q (q (w 0xd0c25f8117189e 0x45e5078a550842 0x1c9c15f8b731711 0x85c2d44343989e) (w 0x15c43b98559042a 0x8c408985c30eee 0x1d7445e84a516fa 0xd0c2ca858f0e8a)) (q (w 0x17042f586030c8a 0x1bcc02481130b8a 0x1bb409580a90142 0x31407680dd0db6) (w 0x283c08b8ba914aa 0x2b6a050cc4f0e4e 0x8c43ae4343839a 0x183440582bf0b1e))))) (q (q (q (q (w 0x604627872714aa 0xa84054829d0686 0x8c650780a11752 0x8c40cac195182d) (w 0xa84054829d0686 0x8c65078ba914aa 0xf6c4c3837b0675 0x259449581a106c2)) (q (w 0x121c1d983aa8743 0x21e430185570d32 0xbcc17b831d1132 0x1d142ec85310c66) (w 0x10fc36682d70eb2 0x2cbc1b289fd0d26 0xcec3ae834f127a 0x160c1b8837b18ca))) (q (q (w 0x2a40738c4f0e4e 0x45c11883a10e9a 0x283c41e8a551752 0x9ac48a43658142) (w 0xc7410b83030eba 0x182c5c2821518ca 0x12343a284a50c9e 0x1c9c2c2847b0482)) (q (w 0x8c405480e7189e 0xe8652a83db022e 0x65614e83430329 0x10661ed8bdf08e9) (w 0xd9423c83a108ed 0x295405481950832 0x6560508a0f1752 0xd965078b651751)))) (q (q (q (w 0x1d642a385950f21 0x5fc4da84df0bb2 0xa341b281c3039a 0x283c5d4883d10a6) (w 0x295423b8c4f0e4e 0xa741a18364851b 0x313c5d4828d0532 0xf441e6428d941e)) (q (w 0x137c2ec85310832 0x165441e86a302fe 0x18cc4da8759163e 0x1c9c50781c3039a) (w 0x2a4146837b189e 0x2840248231032a 0x1a5a1a1cba914aa 0x5c40e3836b17ca))) (q (q (w 0x1eb42f18875114a 0xec42d2841d083e 0xeac03680c9067a 0x1a640898aa31606) (w 0x75c0f986030b82 0xbcc30689e7063a 0xdc41bd834305ea 0x2ea452a80a9051a)) (q (w 0x1c9c50785850b02 0x8c408580a1189e 0x1b602481950db6 0x2b3c24683db1529) (w 0x1b3435a87450886 0x15d409881350272 0x283c52a806d024a 0x2272036cc4f0e4e))))))) (q (q (q (q (q (q (w 0xafc43a86b5077a 0x1654512815d0eb2 0x313c3938ba914aa 0x1edc01f80a7023a) (w 0x326050806d0dda 0x86441780ab0035 0x313c39386b502e6 0x5c63a286db024a)) (q (w 0x8c40ca80c90096 0x1edc08e803f024a 0x28403686ed014e 0x29240f6824680db) (w 0x2b64371824f0416 0x26bc4e380a90336 0x28403686f3039e 0x1b65078ba9189e))) (q (q (w 0x1b4050c93b141d 0x1fdc3b28b188193 0x6f43a241958262 0x1c9a0deca0f0272) (w 0x140c3ac41d78b32 0x1b340248a1d17fa 0x1dfc3798745175e 0x288c20b87a110ea)) (q (w 0x1c1408b8a0f10d6 0x29541bd837100da 0x37423886ed1752 0xbdc06480c501b6) (w 0x2132064ca55141e 0x7ce2e185390eee 0x1d7402487f7021e 0x25843798baf0d9a)))) (q (q (q (w 0x105c3d088750efe 0x36c238886b1446 0x1b43828117018a 0x29bc3768ba906f6) (w 0x43e52a8a0f0192 0x8c620b8b2f1149 0x283c064810f05e5 0x65456f8ae28193)) (q (w 0xc1c4b4410f8092 0x1c9c2cb852102fa 0x29437986ed021e 0x2cbc20e86cd06b2) (w 0x105c1ed833b068e 0x2ea4286806d0e0a 0x43e52a8a0f0192 0x1bb44ba81f30f75))) (q (q (w 0x31406d80dd0db6 0x24ec0caca0f14aa 0x1dfc4b086cd0eba 0x1b43828117021e) (w 0x3054379410f941e 0x228441480490a52 0x2ebc52f83b90c92 0xa3637680c50e8a)) (q (w 0x110c04f89391391 0x16443ae81950d9a 0x2a8423b8909051a 0x45c58b839f0eb2) (w 0x1434289806d0e0a 0x295450780c91752 0x200439340c9821e 0x1d7435a8aab168a))))) (q (q (q (q (w 0x258402587450f22 0x107409184ab0d9a 0x242453880a51232 0x29540e786f301ba) (w 0x43e0648ba9141e 0x2454252853916c5 0xa3615980890266 0x1243fb81f30c1d)) (q (w 0xa343a2848d163a 0x73c37981170566 0x1b34044847708f6 0x11e41ed833b165e) (w 0x3245d48a0f14aa 0x43c376806d0e0a 0x1d644a9874483e7 0x164c2c785910e4e))) (q (q (w 0x11dc23d81f30eba 0x283c52a81cf0de6 0x43c37680c91752 0x127462d875883e7) (w 0x1bcc2c9858f0e4e 0x43c3768ba9039e 0x7cc1768a5501b6 0xcea087c0c9141e)) (q (w 0x1dfc597841707b6 0x43c3ae81950d9a 0x1b4382811703e6 0x62c393410f94aa) (w 0x2c7462d878f032b 0x45c041809f0d9a 0x2ea450781cf0de6 0x7ce3ac86ed0192)))) (q (q (q (w 0x24e40948b4d0e99 0x1b4382804903e6 0x283c0e786f30386 0x43c19c80c91752) (w 0x36c176858f0dda 0x3245078a55018a 0x283c52a84771212 0x24e425f85088253)) (q (w 0x1b4382875906ee 0x11bc19a81cf0de6 0x2ea45078a55082e 0x43c094839f0192) (w 0xc8c47e41298b1e 0x45c2c987270292 0x73c379806d0e0a 0x112c3a28ba9141e))) (q (q (w 0x4a422486cd14aa 0x4a6064858f0eb2 0x12fc1e185350eb1 0x7ce43287770986) (w 0x78428a82a70cd9 0xa361dc88b90a56 0x160429c82850ad2 0x1f4c1c1806d0e0a)) (q (w 0x1d742f487810ce2 0xc8e3a2810f0252 0x92452f895114d9 0xf4c46385430dda) (w 0x27c26b841f001e 0xc8c2b685ab09b6 0x1d643cd8745096e 0x1d341a585970b32)))))) (q (q (q (q (q (w 0x2954036811703e6 0x4a43ae810f066a 0x1ddc2f3867d141e 0x7ce2f687cb0bd2) (w 0x1d643a2828d0ae5 0x135c2cb859909b6 0x6040c3874d0696 0x1e043bb867103e6)) (q (w 0x1c1408b85810bd2 0x2ea40e786f300da 0x1d7408783830192 0x1e7a0f9ca0f0252) (w 0x264c4c8855903c2 0xa361dc858111c6 0x4945d780dd17e1 0x5ec12c8951051a))) (q (q (w 0x136c27e87590e8a 0xd2c26b85970b32 0x6040c181870e9a 0x1bcc0368705022e) (w 0x3245d48a55039e 0x1d740878383066a 0x1bb2146ca0f0252 0x12420186b5120e)) (q (w 0x7cc1468205008a 0x283c0e786f30386 0x2dfa0f9c0c91752 0x49401f89150a72) (w 0x474091847b0e8a 0x37448480a5144a 0x73c37981c3022e 0x3245d48a0f14aa)))) (q (q (q (w 0x7cc39382ad021e 0x4a43ae806d0e0a 0x17a429c8688821f 0xa36156820516fe) (w 0xa34024810f0dd9 0x70c0368705022e 0x283c06481cf0de6 0x1c9c094875d1752)) (q (w 0x3744d2410f83e6 0xa3601f80490dda 0x294191c04b0245 0xc0a1a1c0dd0673) (w 0x129445e85f516fa 0x1d141a186ed037a 0x5fc12e85a90b2a 0x86410a84ef0d6a))) (q (q (w 0x1f2c1468201057e 0x1a3c346860b0b62 0xd2c26b84db0ae6 0x6040c181870e9a) (w 0x70c08b8585021e 0x29540e786f3039a 0xab40648ba9141e 0x1b438281f30e4e)) (q (w 0x26a2087c1290eba 0x2aac1d78745067a 0x224285862b0d9a 0x1ac10c80410106) (w 0x1b43828727026a 0x18cc28383710386 0x3240e786f30092 0x1ad45d4810f141e))))) (q (q (q (q (w 0x4dc406406b8b32 0x1ac3a28a0d1556 0x1241b881170d6a 0x283c06481cf0de6) (w 0xfd2035cba9021e 0x61c366874d0efe 0x16c42e482050fee 0x13643a641298092)) (q (w 0x1b320c1c181030e 0x60c06a80890f5a 0x4a431583af067a 0x1c1408b88270eb2) (w 0xdec1b881c300da 0x73c37980490a0e 0x29540878a0f0192 0x99c12c41299752))) (q (q (w 0x1cdc3bf809f003a 0x29b4366872701b6 0x4a409281330272 0xdec0368a0f0942) (w 0x1ac5d48a55021e 0x4a643a823080d7 0x60a0dec13103ad 0x6f406a83e5067a)) (q (w 0x1d1409486cd12ce 0x70c036870500d6 0x124283837b06e2 0x283c06481cf0de6) (w 0x1ae5d48a55021e 0x1b609981bd0e89 0x45c4eb804b1555 0x494091810f06e2)))) (q (q (q (w 0x295450780dd023a 0x2fea064c06b0dda 0x48c064874510ea 0x1ac37680dd06f6) (w 0x29545d48a0f021e 0x3740528123007e 0x2954507806b0dda 0x32606f847680d7)) (q (w 0x216c52b89bf02fd 0xff44d6410f839e 0x4bc37041178836 0x4a634f86bf0d4e) (w 0x4be366845f0e89 0x1b3436989990e09 0x52c3b78c488307 0x11fc23e88ca83e7))) (q (q (w 0xebc23283a28463 0x50212ec04905a6 0x50636d84a114b2 0x1b6c09e813b0329) (w 0x49406b8bf0832b 0x1b4376428d93ca 0x6560ca828d00db 0x165c109831b0e4d)) (q (w 0xbbc3ac820b05ee 0x9243798ab5039e 0xa1c0c185730302 0x182c2fe868709d2) (w 0x15ac046863d0c6a 0x6543988aaf085a 0x2ac14089e50b0e 0x1bb20c1c75d0566)))))))) (q (q (q (q (q (q (q (w 0x4ec09886db1302 0x122c376428d824a 0xa3439381251302 0x1b6c09e818a85a7) (w 0xa36146872705a6 0x60e0d985910305 0xb4e146858714aa 0x52436d8b450e4d)) (q (w 0x27941698745027a 0x60c09742d3851a 0x65439882d30dda 0xa3439e8a550b0e) (w 0x514417412f8156 0xa360d985868307 0x12ec52188830a9d 0xa2412481810006))) (q (q (w 0xb4e3e98777050e 0x1d7218dc3f10b0d 0xd0e2f487770ada 0x84c03082190d69) (w 0xe5c393834303fe 0x165c2aa891b187a 0x94c4d0854f0a2e 0x27940e6817f1386)) (q (w 0x10841a28b610de6 0x6043be84db140a 0x70c47281990012 0x12ec49c89cb072a) (w 0x6661a5841f07c2 0x151442084bb1735 0xdc44eb4343813a 0xd9626e8622868b)))) (q (q (q (w 0x153a1b5c0830d81 0xcea1bbc2490aaa 0x10a425443838706 0x11c5a588ee872f) (w 0xfc062810e873f 0x4421d0c9891192 0x24721d1c2870fda 0xd2c47243bd93fa)) (q (w 0x6aa1a5c1990026 0x9ae10a81ab84d6 0xf3618681cd12d1 0xae21f2c4bb0005) (w 0xaac0c1405780ae 0xae60c384e88307 0xfd62fa87651311 0x22121cfc8bd073d))) (q (q (w 0xe645cb43fd81da 0x286c25e83fe8733 0x11d43e7892c87ff 0x106609b87d48807) (w 0x7ba1f3c3e71499 0x4cc54841ef82fa 0x5f60be83cc887f 0x23221e6c5950f61)) (q (w 0x11d2225c0950f86 0x7447c445f87c2 0x255435a8a4108df 0x110c3a28baf026e) (w 0x251c444886f0efe 0x1b34376812507c2 0x278c5c7447980da 0x17411e823902fe))))) (q (q (q (q (w 0x1ad4393801d0072 0x1d145d781370272 0x1ad223ec6ed024a 0x1c9c25a81350782) (w 0x110c20b859907ce 0x494597833b08fa 0x1b436683870dda 0x267426a447d88f2)) (q (w 0x84c2c589e50f8e 0x1d3455a81870bde 0x1d641dc85870696 0x59c379808f0e0a) (w 0x1c9c0268039189e 0x2ebc09b81390d6a 0x1dfc22184490e8a 0x11f401f8bfb000a))) (q (q (w 0x1b436684790e7a 0x1b603586ed024a 0x2f20b3c13503ad 0x49424e807d003a) (w 0x11e622685990dda 0x11e40b3c1670d69 0x59c37644798dda 0xb5456b89e482cf)) (q (w 0x3c403381b5174e 0x2f413380c100ae 0x127421a8591096a 0x59c2cc83c10052) (w 0x113437681250676 0x6f4366405788f2 0x275a02bc6ed00ae 0x75437940f1808a)))) (q (q (q (w 0x864022820082cf 0x2ab40628772837b 0xbfc2c689b883ab 0x1b6c070831d08ba) (w 0x44c2e080ed0c06 0x1c9c0858717018a 0x27aa23cc049189e 0x11e452280a9013a)) (q (w 0x42c26184bd09fe 0x1d3223cc4a10e2e 0x19e40ea847907ca 0x313c39382550542) (w 0x1c5c4c187170092 0x1654367875883ab 0x1c9c12a81d50e8a 0x75638b8049189e))) (q (q (w 0x25f406d8a310685 0x5fc0e681e7097a 0xb2415d82c513ee 0x19bc36683fd1306) (w 0x1c9c12a810b0262 0x75437941e7989e 0xd0e38b8a47039e 0x44c01f8beb0ca5)) (q (w 0xc7430185c107cb 0x5fc50482f703da 0xa8462787270686 0x291406288410362) (w 0x5c409043438e2e 0xa84627887b034e 0x66c3798a6701ae 0x13320b8c841148a)))))) (q (q (q (q (q (w 0x1d8c102846b074e 0x193c32285b10c7e 0x2f0c2a884a507a6 0x291c15d82790386) (w 0x66c379817102fe 0x2c9406b873d14fa 0x12ec3a683430dda 0x6044f884b704aa)) (q (w 0x291406288410362 0x1c5a0b8c4a10e2e 0x7b417543439616 0x73c17789af15ea) (w 0x1c5c12a81d50de6 0x2c8457741d58686 0x1bcc090875902ba 0x1d140cd8a670b2a))) (q (q (w 0x28c42081710302 0x1c5c1a181d50dda 0x5c61508c4f0e4e 0x5743a28a7d094d) (w 0x756030805d0762 0x1ad410c80451015 0x1bcc004818103aa 0x299c0518beb1082)) (q (w 0x313c3938255146e 0xf9437641d587fa 0x18242e087cb03aa 0x7b4062831d0c06) (w 0x734504888505ee 0x75617d8c4f0e4e 0xa1a1c1c31835 0xaf4163817f03aa)))) (q (q (q (w 0xb644c182a102e2 0x28c522417184aa 0x7560b881e70dda 0x28c3668a5d0e89) (w 0x1b6c09d814314ce 0x79c37681d501ae 0x4ee627872702e2 0x9fc30a89290705)) (q (w 0xa8c2bf81770abe 0xc7c0f184db0542 0xefc568852b0642 0x2b4c2c78759044a) (w 0x1d1421084250846 0x2b020b8c2210816 0x2340eac731178e 0x2b4a0f3c7310d9a))) (q (q (w 0x1a6432284a90b26 0x8862508731142e 0x88401f809711a9 0x1d34627870503ce) (w 0xe0e51d86f28443 0x2afc37943a7808a 0x88439383a71476 0x8863a681e70e62)) (q (w 0x2b4a1d3c045157d 0x191425483e58032 0x882205c4a10d32 0x5c2110c4c30776) (w 0x182c414810f0232 0x19242c189e50506 0x50453e84650c9e 0x14c250873d06ea))))) (q (q (q (q (w 0xe9c379814d0682 0x4661dd81570e4e 0x161419884a107c9 0xea408c82450e2e) (w 0x1c9c1d386f30682 0xeec0f3822102ae 0xdac42541198e62 0x129c0a0847b100a)) (q (w 0x1a6420586370c8a 0xeec02981190c4a 0x8840a687310682 0xe9c379805103ce) (w 0xeec11081570e4e 0xe6a08cc1e70e62 0x1cc408c86ed012a 0x1e742c78ad28233))) (q (q (w 0x12fc5d486f30f12 0x102c52280410c8a 0x20c062862b0d32 0x2e041cd8817142e) (w 0xeec02984a10dda 0x1c9c39883410986 0x10608c8705189e 0x2b4c40282c915cd)) (q (w 0xe5c2548a550d9a 0x128439886990c8a 0x29e41ba41418276 0x1bcc01f8371100a) (w 0x5044978a170752 0x130c1dd813b097e 0x46438287310682 0x81c10741418082)))) (q (q (q (w 0x1bcc01f819b0422 0x504205892f142e 0x1c1439883bb0106 0x620b8c0410232) (w 0x2b0404c8ad30282 0x1c14020817103aa 0x10625087310232 0x466156853b0ae1)) (q (w 0x14c555814b134d 0x1b8402186a680a7 0x80a0a0c71f0e46 0x1344e641718426) (w 0x13f419a837c83ab 0x176426f859116a2 0x82c25f84d70b2a 0x66c4ea81cf14ce))) (q (q (w 0x79e4f2800d0022 0x1ad43ac898f0d99 0xeba103c2a10e62 0xdc455786030d32) (w 0x82c1098b510642 0x81c37642218396 0x66c110817f117e 0x15a103c2a10e62)) (q (w 0x72c1058b5106f6 0x81c09488bf02fe 0x1654573829f04a2 0x313c4a3872711ca) (w 0x34008803f0336 0x25740f38051009a 0x6da0e5c00d0336 0x66c2b08bcb049e))))))) (q (q (q (q (q (q (w 0x3140dd86ec836f 0x116c3ce82f3097e 0x29240bf8c1703da 0x6dc2ce8a6700a2) (w 0x134627800d03ce 0x66c0e581cf0416 0x6d40bf41b795ce 0x294c532820f053a)) (q (w 0x6dc3d0829d0336 0x1e8450741bb8336 0x10a0e5c19b036e 0x1bb43a686b512de) (w 0x5fc5b681290eb2 0x1cc40cd8a53189e 0x276c14b41cf8b2a 0x16440cd81cf04a2))) (q (q (w 0x1804622881c839f 0x1724376874d0d9a 0x12d421084110c7a 0xf4c23b8059018a) (w 0x9dc4f28551091a 0x9440b4829704f2 0x11ca02ccc4f0b3a 0xa5c2a589e5091a)) (q (w 0x5a60cd820f036a 0x5a40bf826f00b1 0x8440e784b70a0e 0x28c0418a53041e) (w 0x6dc3d08731013a 0x540e588e50b2a 0x1660dd80a90336 0x12b4255836f10fd)))) (q (q (q (w 0x73c28389e50192 0x1c04182110f42 0x165427b80a9013a 0x23942c881b7041e) (w 0x28c02c819b002a 0x1292003c1cb0376 0x18d43e584111552 0x27b202cc6030c12)) (q (w 0x4e439340c98976 0xee442841398dda 0x10120dbc04902d3 0x1e320ddc3410852) (w 0x2ef42b541cb884e 0x15e44cf41cf8d92 0x81e3ee832083cf 0xe7a110c40d13e5))) (q (q (w 0x1bca122c5af0f96 0x84c4de826f96a6 0xa0e3d786f284ef 0x99a14bc42f0ffd) (w 0x1bb2164c09f003a 0x260449843358266 0x1b3419a8195024a 0x9e41368550832b)) (q (w 0x6560ca818a84db 0x279213cc7690511 0x111c3bf839112f6 0x30407e80f90166) (w 0x304c04f80bb01de 0x8f436b8027059e 0x2fea013c125032a 0x2ce01b8109016a))))) (q (q (q (q (w 0x5fa07cc027061d 0x3e419682cb004e 0x2ca07ec195024a 0x74597896d12aa) (w 0xcb40ca80fd066b 0xf9a07cc12501f2 0x3f6388841b07ee 0x1dfc05c87611441)) (q (w 0x5fa05cc71101fa 0x106c1f380e51316 0xb2c05c807d016a 0x4940ca809f065a) (w 0x9c18780f9004e 0x313c0be8ba8816b 0x25b404780b28173 0xc2441680b9003a))) (q (q (w 0xc24165817f066a 0x4940ca80b5105a 0x27c46040b3804e 0x2ee4165807b016b) (w 0x6540598027024a 0x2fe42be841a804f 0x16640138bae8167 0x2e6525818a804f)) (q (w 0x27c4f1802302fd 0x111c04f8a508047 0x1ad409b86ec81f3 0x166401380fd8e8a) (w 0x62e3bf8888804f 0x22241f089770efd 0x20441a89e4861f 0x26c1c389470046)))) (q (q (q (w 0xc1c4b940238f92 0x2064fb84bd13ca 0x152c17683950b0d 0x13f426b808104ae) (w 0x1eb4511802302f2 0x3c0088947165e 0x1f2462785970b26 0x65401381250ebe)) (q (w 0x2ec13d832c8047 0x241c02880051762 0x1f2401182cb0b2e 0x654013809b024a) (w 0x52c3a2402380d6 0x1402013c7270d6a 0x26a447f805b106a 0x4402580a50046))) (q (q (w 0x10744cb841e8103 0x1ab40a5873e832b 0x66418d42578e3e 0x49404081208597) (w 0x2cdc3934081814a 0x8c092811d01ae 0xb2a06bc081014a 0x279218dc0a500d6)) (q (w 0x12f447040d781ae 0xffc44443358872 0x1ac47d82c101ae 0x8c05280810636) (w 0x4a40c981668103 0x24b422188751436 0x2a2422f886b128e 0xf8404080230cde)))))) (q (q (q (q (q (w 0x1ec4237877e81af 0x49452080d70eaa 0x251c49680810046 0x2554223875481af) (w 0x19bc49680d71592 0x125206bc0810046 0x35a0b3c03908ae 0x6d41eb40d780d6)) (q (w 0x20e21b5c067020a 0xdc19d817f068e 0x2fec02f40378072 0xdf609288d686eb) (w 0x1ec425a8b2f1375 0x204011812506fa 0x26ec010837486fb 0xdf43aa8129096a))) (q (q (w 0xdd60408023024a 0x841b7853306c5 0x12d424989bb068e 0x8c09287550252) (w 0x3e21a3c0d70102 0x3e625a89bb01f6 0x30405e807d006d 0x3e43d8801d0592)) (q (w 0x4941ba8347013e 0x2ca01bc0810046 0x1adc22d809f003a 0x2040118125006e) (w 0x2ce5db873e806f 0xf3c3bc84dd0eb1 0x61c39382030bd2 0x1bcc109803f0166)))) (q (q (q (w 0x20401187b1009a 0x9d408440b380c6 0x5fc03d84f9016a 0x112404f86a9047e) (w 0xe4092801d00ce 0x110c3d88ba50efe 0x2d60118081006e 0x299c14e80e506d5)) (q (w 0x2a1c26b80b30e0a 0x3c22485d5013e 0x311c06b80630022 0x19c5118241016a) (w 0x49400e805f009a 0x1ec45d2877f0072 0x8c04080370886 0x64c03f849480c7))) (q (q (w 0x19c02686f3188e 0xe4564843900be 0xdc43a85950252 0x18c35b81250eaa) (w 0xe92033c0810046 0x3943d083810a3a 0x7bc121817f02ce 0x7c0048005114e)) (q (w 0x2b2401c859500ce 0x1adc094843910ea 0x35c01b80630eaa 0x7e0408023024a) (w 0x105c1ed8a5507b9 0x8c09483c10872 0x2e9a00fc01f0102 0xde1078211036a))))) (q (q (q (q (w 0x7c031c09f00d9 0x18c3aa401f8102 0x7e0118081003e 0x1c92011c1390e89) (w 0x8dc379406389ce 0x1b60a7890680cf 0x7c092846707c5 0x2ce16c8bdc8103)) (q (w 0xa1a05ac09f0595 0xe2c46540d78bfa 0x15cc03c807706ba 0x2bc25484a5109a) (w 0x16ec3e58687015a 0x92414385fb0fb6 0x10dc15980031752 0x1e611586f280ef))) (q (q (w 0x1bca056c2270de5 0x295c37940af8392 0x3e64ee86f281cb 0x2d5c14582490a81) (w 0x1b5437940fb830e 0x59e16986468273 0x1bca06bc0d70c79 0x125c37941938742)) (q (w 0x43e08786f2836b 0x10420e4c3a10b69 0x1ddc3e986370232 0x7be55286f28233) (w 0x22d2107cc430de5 0x18b43ff422787a6 0x1d9462142379246 0x8ac51e42418742)))) (q (q (q (w 0x90e01b89f28457 0x1c1213ac2290b9d 0x72c49a42c9812a 0x30a44c441cb8776) (w 0x12e42d38656868f 0x1ad409a872686bb 0x674110824286c7 0x90e25d861e8443)) (q (w 0xac2110c2210de5 0x15ac35f42b18976 0x244c1f98c5c86d7 0xecc3bb86450c2a) (w 0x22842e185c1076e 0x172c3328b470226 0xa8415a82771372 0x85c21380490986))) (q (q (w 0x13941344277842a 0x18142ad834f0eee 0x198c33f85a10676 0x2d1c446831d1132) (w 0x12ec26180c505be 0x15cc0d5831c84d3 0xedc3bb86030ae2 0x44c45085c30b82)) (q (w 0x85c10a827704d2 0x1bcc024842705ca 0x1c5c261875d0486 0x1cc425d86110a46) (w 0x85e50789e51166 0x170c2fa82df1191 0x1c1415682d30c0a 0x85c16482698eba))))))))) (q (q (q (q (q (q (q (q (w 0x283c4f288b30e62 0x85e3a2859b0e2e 0x462121c2430de5 0x85c3934119812a) (w 0x195213bc595042f 0x12ec24487ef08da 0x123c0bc8ab885cb 0xdec0d083491566)) (q (w 0x5e615884bb130a 0x9de50789e504ee 0x1812158c3df0191 0xdb21a7c5f505a6) (w 0x5ac25a83530842 0x1a941e0834f0d06 0x1c4c37a85dd01ea 0xf4c17282690e2a))) (q (q (w 0xb2415885950caa 0x9dc25d82730e62 0x1c9c10b89e5141e 0x1ad20b5ca9b01eb) (w 0x2fba10bc0f5026a 0xf0425a89cb0daa 0x4940bc82b1042e 0x5ac36d848d0b2a)) (q (w 0x12ec4f280f50256 0x1bca07ac727141e 0x31745aa416b985a 0x9a64368730842f) (w 0x317a13bc0f517b9 0x5dc2d4861516fa 0x824379417785fe 0x7ce11281f28413)))) (q (q (q (w 0x1d12164c0410d69 0x43440742e58b2a 0x21b2086c4270772 0x7040bf42ff8152) (w 0x13e415084db0302 0xc7426384cd0d52 0x182c3b1809d02c2 0x193c32282130d9a)) (q (w 0x200c43c83c70042 0x8623d895518ba 0x189c3cc8b050311 0x1d9c300863909c6) (w 0x11d423b83d306e2 0x195c2ed84b90042 0x26dc2d28aaf0d6a 0xbfc04287310082))) (q (q (w 0x33c0688589018a 0x1b6c3a6828105be 0x863ae82e50196 0x219c37980070b35) (w 0x843ac8bdd0197 0x1c5c4f28a0f04ee 0x20c04a82688043 0x1d7438282ad10ae)) (q (w 0x1c5c17182df0042 0x8650780c513ca 0xda067c3bf0d95 0xa7a068c6e30336) (w 0x3460cd80d104a2 0xe8a0b0c251185d 0x1a120c4c72d05b6 0x255419e8a4106e2))))) (q (q (q (q (w 0x2a406f886f083e 0x37e1f0810b05fe 0x21462e8bd30ecd 0xd04342837105ca) (w 0x18dc32280df0e62 0x1d3408985c30b82 0x1bcc0cd89cc810b 0x21401f8b8117ae)) (q (w 0x32c3ac40858216 0x1c5c3ae8bdd010a 0x27940108a0f04ee 0x297c210892c810b) (w 0x211c52f87488197 0x1eac39840df884e 0x1bfc1398249055a 0x94625e87510006))) (q (q (w 0x1b6c327860b0c61 0x290423d8491094a 0x110c3bf874506f6 0x1cc436688890842) (w 0x62404180950112 0x1c5c3ae8705055a 0x844f2808504a2 0x1bca010ca0f04ee)) (q (w 0xcc1bc4085809a 0xce50b83af070a 0x1c9a068c0d10de5 0x62644b80218042) (w 0x180402684b712c5 0xdec01c83d300be 0x10d4210844d11b2 0x1bca026c01d17ba)))) (q (q (q (w 0xa8401b870501fe 0x30c2b1809d001a 0x1f4204844f017a 0x13425883c107be) (w 0x1d6400e875d09ba 0x1cc409286b50d9a 0x19bc2468595003e 0x27940c4874d141e)) (q (w 0x8409a81310216 0x27e44ec402184ee 0x13621386710ce6 0xc82010c0210e4d) (w 0x45202fc2a90446 0x1a6432785c91116 0x6401040c38c8a 0x6260d08ae0826b))) (q (q (w 0x2543988a0f0595 0x12ec36a42238106 0xa2a128c59717ba 0x2c1a134c20505c2) (w 0xac413481810692 0x313c2c487530976 0x12ec5ee42698de6 0x265213bcc4f04e6)) (q (w 0x1c3413b873114c2 0x17ac32282690e2a 0x170c2e285c10fa6 0x9443798aa30092) (w 0x88c4f28a0f0b32 0x88e62787050b26 0x2e4a128c4591395 0x60414482778542)))))) (q (q (q (q (q (w 0x272c19d83490052 0x9a2014c4bb06f6 0x287c31e85b10bfa 0x2f5c56988e107a6) (w 0x313c38280950216 0x283c111801f0e62 0x12ec15880190de6 0x27946278a0f0166)) (q (w 0x12ec2c986d484d3 0x9a650782690166 0x12ec15886110675 0x9a62cb8268853f) (w 0xf4c01487e3143d 0x12ec04a86551402 0x261423880c88053 0xac400c87090052))) (q (q (w 0x1c1400f8731024a 0x1af409b86a5189e 0x12ec111810b0e1a 0xa61348a0f17ba) (w 0x1df426881bf04ed 0x1c24128833d11ca 0x1c2c00c807304ba 0x1c1404a81250052)) (q (w 0x1af400f8731189e 0x88c134870d0216 0x283c5ee84bb0de6 0x8cc47540298b2e) (w 0x1c3409b86a50052 0xa62cc822304d2 0x1b32039c8470ead 0x1d643ae8681013e)))) (q (q (q (w 0x64014886d0e9a 0xdc45578a8a8193 0x1cc400c8ad311a2 0x2543ac80c50052) (w 0x279406280c90e62 0x313c3a287050b0a 0x237c4e7865e8193 0x1b3419e877f098e)) (q (w 0x224444841f1686 0x643ae83e10106 0x170432280ca8217 0x2ad408582238222) (w 0x9cc25b874d0eb2 0x97600c8029189e 0x297c48f83ef0c39 0x85c1dc8341067e))) (q (q (w 0x1cc427f80290e96 0xa4398801901be 0x37c039874881bf 0x170431b86270c8a) (w 0x25446485c30b8a 0x64014825d0e62 0x324382874513ca 0x2cc62785850b16)) (q (w 0x32600c875c80e7 0x249c2b982a70c41 0xe3c313868703c2 0x18e431a852b11ba) (w 0x104c02683b91172 0x2ad43a68427155e 0x25427f80c90eb2 0x313c382801f0e62))))) (q (q (q (q (w 0x1363a280290032 0x1cc05985850b16 0x97c2ae40738b2e 0xac0c3828b0512) (w 0x9cc25b810a8057 0x2543988a0f13ca 0x13743868c4f0dea 0x1c54014870f0e26)) (q (w 0x14aa059c0730032 0x1d8c41484c903fa 0x191432484b702d2 0x2794065827307c2) (w 0x1c3c26e870d189e 0x1cc00c87150052 0x1cc43848a728193 0x2c40598a0f0192))) (q (q (w 0xa438787130e1a 0x2ce5ee80730032 0x17f4088802b0229 0x118402640c98b92) (w 0x18e446e862711ea 0x1c4c05888470682 0x1c2438a80290e1e 0x7c39880950032)) (q (w 0x2cc5078c4f0dea 0xa65ee80730e1a 0xa2026cb170315 0x742014c5990b2e) (w 0x108c1dc88ad0682 0x13c4d94073884a 0x2ce01486ec8163 0x32e31e85fd0571)))) (q (q (q (w 0x191206fc3e10725 0x109c4ca88e313f2 0x1a0436680df0e62 0x1d3422e83b909ba) (w 0x283c4f2875d0eb2 0x37e2c987450166 0x12ec3598a050241 0x2cc50780df0217)) (q (w 0xae43f1856a81bf 0x2f742cb80de82d3 0x1c1206fcc4f0e0a 0x250c366418b989e) (w 0x1ad20e8c74d0eba 0x56c3ac81d1077e 0x74606f80b302ae 0x1cc4254808d02cd))) (q (q (w 0x9cc21b82b30776 0x27943ae86cd0d6a 0x1bb425d815702b6 0x283c06f8c4f03a2) (w 0x2f743a285930052 0x37e04680768053 0x167a014c5970051 0x1374364416789ba)) (q (w 0x8cc37941d18572 0x63e0c786f283c3 0x1bca0cdc19b0de5 0x644379419f833e) (w 0x7f63d986f28323 0x1bca028c0510de5 0x8d4379420b8416 0x74e0fd81d2842f))))))) (q (q (q (q (q (q (w 0x1bca108c2110de5 0x13c379419d833a 0x8be11786f2809f 0x1bca114c2290de5) (w 0x7ec47b423390b2 0x97640986f2846b 0x1bca12fc8070de5 0x7ec4c242699346)) (q (w 0xa9e4ef86f284ef 0x1bca165ca850de5 0x275437942df93c2 0xb963d086f285c7) (w 0x1bca17fcabb0de5 0x1cbc379431d938a 0xdb655e86f2869f 0x1bca1b7c9fb0de5))) (q (q (w 0x2b64379437595ea 0xdf659a86f286f3 0x1bca1c0cbcb0de5 0x2a3437943858932) (w 0xe3e0fd864c8717 0x1bca1c9c9c70de5 0xbc3794395935e 0xe5e40a86f2805f)) (q (w 0x1bca1cdcacd0de5 0x282c379439f8d3a 0xbae17586f28743 0x1bca1d1caed0de5) (w 0x8b4379424f849e 0xe963a786f2845b 0x1bca1d3ca7f0de5 0x1e7437943a9939a)))) (q (q (q (w 0x83610686f2878f 0x1bca1e7c5770de5 0x115437943db8e76 0xd661ac86f287bb) (w 0x1bca1f1c7b90de5 0x7ec43043e58fe6 0x8ae11586f283f7 0x1bca074c0e90de5)) (q (w 0x3cc37940d381a6 0xde01b86f281e7 0x1bca1f3caf30de5 0x28e437941d583aa) (w 0x1e00386f287df 0x1bca120c2410de5 0x9d437940b18162 0xfde00f873084eb))) (q (q (w 0x2c6058804f14ed 0x1d743ac81670d99 0x1b340a386b482cf 0x51e09283830e8a) (w 0xffe3ac81eb0d69 0x69c058818702cd 0x2cc01483f7024a 0x2c41ff81468163)) (q (w 0x1d34059802907ee 0x240a058c5930b2e 0x42a0a3c1250706 0x2c40928bdd141e) (w 0x16640c580290166 0xfdc1f580708053 0x18d43e58a5f0946 0x15cc343868d0d32))))) (q (q (q (q (w 0x84376407189ba 0x1de430240b18052 0x177438387a90167 0x1c5426e80290502) (w 0xe0c3664167830e 0x27fa1f5c1250292 0x61c0b387a305c2 0x1ea430187810436)) (q (w 0x7443f181ce82cf 0xab454c41cf8e92 0xa439341d1884e 0x1ad40aa838287ff) (w 0x137445180cf0d9a 0x1d143ac874d02ce 0x2c41ff82ad141e 0x1d340e883ea819f))) (q (q (w 0xfdc1ff87450eb2 0x33e3ae80b1019e 0x1d8c1448937109d 0x1ad20b3c1870fb6) (w 0x16f40ea821300a6 0x107c5a18911002e 0x279450780a507c2 0x53c0a8853080a7)) (q (w 0x1e54032806109b6 0x13c1d481810012 0xcc435a83b100ce 0x1cc45698041155e) (w 0x14e3a68a0f00a6 0x20bc341806d0d69 0x12dc0b386030bea 0xa04014827307c2)))) (q (q (q (w 0x5464f28a0f055a 0xfcc0b3c635046d 0x17d419788990c06 0x22ac5bf41d1855a) (w 0x1a0c16d82dd029e 0x1ad41d983b703a2 0x2b4c0208aaf0662 0x14c0c381510e62)) (q (w 0x1d344f2845d0e2e 0x33c0588029141e 0x1063a283ff055a 0x24c1f6861307b1) (w 0x104c20785710972 0x1e6431d868716ae 0x14e2fc85fb0fb6 0x1b6c35a80d90235))) (q (q (w 0x52c0a486cd13ca 0x49405883ff0286 0x1063ae87450082 0xdaa049c1590705) (w 0x10b441d40cf8e32 0x89433a411b8ad6 0x1c3c38986a509ba 0x1c4c1ae8af08287)) (q (w 0xa24170802d00de 0x61c3d188910406 0x180c3b187db0f02 0x46a037c2ad0642) (w 0x286c398411b8682 0x24c26e86cd0236 0xab44f28a0f0eb2 0x1ba049c59507fe)))))) (q (q (q (q (q (w 0xffc50787590436 0x13fc3a680930b2a 0x1b32037c0b10082 0xe0c15684dd0236) (w 0x4943a683ff0eb2 0x1654058806f07ee 0xfc3da40938082 0xd5457d86b50106)) (q (w 0x86c26e8aaf03d6 0xffc3ac8187055a 0xfdc05880410e9a 0x1042ca809300de) (w 0x6b2020c0190eba 0x5341c1406f8846 0x1b6c09f86b48127 0x12ec12181388237))) (q (q (w 0x109c61087588297 0xffc15687450e62 0x104507814b0696 0x13b446141518eba) (w 0x6b64f284bb053e 0xa040208a0f02a2 0xcec431834882a3 0x9dc238837b140a)) (q (w 0x5440d982b10caa 0xa407a86ed0296 0x283c14080410976 0xa141bb857082a3) (w 0x193c32385fd0eee 0x60426d8a4283a3 0x12ec0df88c283ab 0x6c60d8817e837f)))) (q (q (q (w 0x25c0608267106e 0x25c06042038502 0x52436682030e66 0x1d140df81250976) (w 0xffc0a8801f04a2 0x283c01480f50dda 0x10450781ad0082 0x11c44ac41ad8502)) (q (w 0x6cc158865504ee 0x544092814b035a 0x3d450786ed0976 0x6402082810052) (w 0x3d628983568083 0x54601180930db5 0x51635a81450d99 0x2f72049c0930235))) (q (q (w 0x2645c240418082 0xa400c859a835b 0x4d609a86ec8407 0x87a112c0410e09) (w 0x144110421f970a 0x8de1508c208443 0x346051805101a1 0x1c54387829b0d49)) (q (w 0x4d601481348487 0x9ce01480070585 0x27d214dc0a306d9 0x1d1c3578b490b5a) (w 0xa42c483c90da2 0xac60a98980853f 0xa6c139829f0e2d 0x4d411280070562))))) (q (q (q (q (w 0x1c5ea42738406 0x80c02082730e02 0xfba139c2030b22 0x27920a9c1530146) (w 0x1140d6427384e6 0x50c352867b0b72 0x4d438987150486 0xa41398315044a)) (q (w 0x222450d83348287 0x1ad20d6c3e1014e 0x20a407184dd1692 0x38e30186070d32) (w 0x9cc071881b1621 0x1cc41ff81430e9a 0x283c58782b1035a 0x1d641018135044a))) (q (q (w 0x38e4f282030b22 0x38c10181790365 0x50e31583aa81c7 0x89450780e317b9) (w 0x147a071c2030b22 0x1c140588179824a 0x3da0d6c04101c6 0x266c01f80510d42)) (q (w 0xb0417e82570e6a 0x1c141fb81250052 0x2c40d6804101c6 0xffc049887c81ef) (w 0x2c4020870502a6 0x24e0d680f701c6 0x1ad455783650eb9 0xfdc4cd803f0e9a)))) (q (q (q (w 0x54e0208705024a 0x54c43e82b113c9 0xa40d6831501c6 0x2c407b809307fe) (w 0x444728bdc8127 0x4944cd895f0342 0x10438280b10126 0x5141ff409381c6)) (q (w 0x24e07181ad0126 0xa401081790dd1 0x2c602080e30e0a 0x4fc36c805b0e71) (w 0x2c45fa86b10132 0xa401086e90e46 0x24c02080e30e0a 0xeec10f40198032))) (q (q (w 0x2602010c0450432 0x21b2020c135024a 0x1fac1644093814e 0x283c04987450e9a) (w 0x24e09a822501b2 0x1841d888af0e89 0x1764520803d06e2 0x5cc08b88f110f6)) (q (w 0x2c09080b705ae 0x107c488826d067a 0x22241f0842110d2 0x4d41128029014e) (w 0x59a005c093141e 0x180c242848309c2 0xadc48b887911e6 0x8435a81a70d9a)))))))) (q (q (q (q (q (q (w 0x1d3421380a301a2 0x2abc3ae86db0e8a 0x2c398868307fe 0x4d450782250052) (w 0x16544f2809308ba 0x24cc19d400b8032 0x2f7425d8611111a 0x2c112801901b2)) (q (w 0x882010c135141e 0x2b92049c1350146 0xa84091889908e2 0x1b0c13b80a3140a) (w 0x2f743ae84bb084e 0x1a0c04983ff0e8a 0xa458a87310042 0x4d4112800b141e))) (q (q (w 0x2e00c859513ca 0x69c1c440218082 0x4d4014802111fe 0x279400c85950016) (w 0x86164874c8017 0x2e00c858f0015 0x12fc1e3401985b2 0x64410540298016)) (q (w 0x11140bf87fd0083 0x24e0058b2d015a 0x166a04cc0290e4e 0x1d1204cc0990632) (w 0x2142a587351092 0x2c0878395007e 0x14a40f18176814f 0x19c4107831f06b6)))) (q (q (q (w 0x109430588650c8a 0x18ac31286990846 0xd041dc86ef1516 0xbdc54040b18016) (w 0x144c290865112ee 0xf1c596825f16a2 0x1d3205bc00b0426 0xee405b83710162)) (q (w 0x2c10983c7096e 0xdbc39887450eb2 0x29c16f80db0db6 0x164c39383c7165a) (w 0xa600580290132 0x1ec406d8085021d 0x2642c980290cde 0x270400540298016))) (q (q (w 0x29e129800a8133 0x2a058c3050015 0x73400540b78616 0x366596800a81a3) (w 0x2a06dc0db0015 0xbb400540dd81ba 0x3de174800a81c7 0x2a08bc3090015)) (q (w 0xbcc005413585de 0x516178800a827f 0x71a0a9c2f50015 0x95400541678032) (w 0x2be057800a82ef 0x2a0bcc3070015 0xc34005419185ce 0x71e2d9800a835b))))) (q (q (q (q (w 0x2a0e6c0190f8d 0x260c00541e39082 0x87e4a7800a8407 0x2a110c25f0015) (w 0x252c005422584d2 0x94e501800a8487 0x2a12ac9c30015 0x221c005425f94de)) (q (w 0x9b6171800a84d3 0x2a139c2e50015 0x291c00540e581ca 0xa6e565800a84ef) (w 0x2cea14fc7a70015 0xdbc00542b18032 0xb0e504800a8583 0xc0a164c3750015))) (q (q (w 0xde400542d78032 0xb6e348800a85b3 0x2a16ec4d50015 0xe1400542e18936) (w 0xb9641a800a85c7 0x2a173cb450015 0x2b5400542e9871e 0xbbe442800a85db)) (q (w 0x2a178c9690015 0xe5400542f38726 0xbf660b800a85eb 0x2a181c9090015) (w 0x1cdc00543059452 0xbe017800a860f 0x2a184c3970015 0x307c005430b8736)))) (q (q (q (w 0x2b6056800a861b 0x2a190c39f0015 0xbac005432f8742 0xa3e147800a85d7) (w 0x2a127c24f0015 0x642d14331948a 0xd6e516800a866b 0x2a1b2cb770015)) (q (w 0x29ac005436b9136 0x83e107800a86df 0x2a17dc2fb0015 0x11140054375887a) (w 0xde626f800a86ef 0x2a1c1c3c70015 0x2544005420d841a 0xe3e1e7800a870b))) (q (q (w 0x2a1c9c49f0015 0xf74005439587b6 0xd661ac800a872f 0x2a1cdc3e30015) (w 0x26fc005439f87ca 0xea651b800a8743 0x2b1a081c1030015 0x8ac00543ab8032)) (q (w 0xeee567800a8457 0x2a1e3c5250015 0x2a8400543c99562 0xf66513800a879f) (w 0x2a0f7c1ef0015 0x3b400543db95d2 0xf761fe800a81db 0x2a1f1c8050015)))))) (q (q (w 0x64c005410f821e 0x5f60be800a8327 0x2a09dc13b0015 0x90400541c98392) (w 0xae00c802a8017 0x322120c01904c1 0xa45d440198032 0x98615687268193)) (q (w 0xf9648580e314d1 0x22ea1d3c22f074d 0x1d745578427021a 0x1c143ac87450dda) (w 0x3241f2810d8e62 0x1f5c029097a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1917106),(3,129207717257262),(5,581858114999034308788169736223),(12,1072090532207275337998464704534),(13,97019875908622913506574353),(15,1761313),(16,1035945571703857184),(17,123158188507169),(18,1400676114867347478),(19,123158188392481),(20,72544220182543468267290670),(21,767557282543071790372944527375),(23,131953677172782),(25,6774587282041147083078281812131854),(27,833264898251276334),(29,8855495625549374685325),(32,96768433135662),(33,12322934004626560901137),(35,1288079523354763275),(38,596758131408097923638817374322),(39,87420906364974),(40,10671480878),(41,3467930593980750763121010901399480620403843119),(42,4464630027627306311705),(43,1013422076948824097),(44,794823699591872109683300106262),(45,986375740105891990),(47,11806425149669825126432),(49,9150449838560012861473),(51,132503030603822),(52,103371643899066700337438802),(53,1761395),(54,118208171581585),(55,33853797202363193859080249),(56,2454453846526764058291400543436856),(57,58492806419150407278871016666615701536),(58,2039872),(59,579392511970517377058615795734),(60,132503030833198),(64,8043730759781446647841),(66,9731956782),(71,121510666362994),(73,129205569208366),(76,120409476645021),(80,100066967896179),(83,12148170866),(86,12953428014),(87,11611234350),(88,12953559221),(89,794794079433583558814008270886),(90,127008022667378),(91,12685058205),(92,106113341333535),(97,106695673542748769691623438),(100,72544035688078380534489134),(101,103669853607938883508887577),(102,16926990828142991851642902),(103,6937153601551558143637048504352823),(104,15772000427),(105,1085494515131858990),(106,14206428078128464511811598),(107,1544765462205054998),(108,15771983918),(109,14698127515),(110,14698143899),(111,579392511970661504891276730393),(113,12013887643),(114,95118091730990),(116,127005002817582),(117,129207784521771),(118,12282208411),(120,29319698112940385641955345),(121,779216205164716078),(122,7464513553994379998260925821222956),(123,12685041819),(124,1121523314097201198),(125,886458763679773548573985464342),(126,123155906691105),(127,31435871731103500308176927),(128,10671570977),(129,66497856874319423049252979),(133,1058472916763795570),(134,614090803521236691983331999776),(135,129202952192046),(139,12953559197),(140,1042382087327481035551121268767),(141,85771571175457),(147,15705260215),(148,864778000075456545),(151,3691257881),(154,12617924778),(156,1117024664487215150),(157,1499250),(159,12617859226),(160,827016490278177953289029214272),(161,237499880914958),(162,12617924762),(163,5866767256152854347809),(165,1117021915707228206),(168,8265006120266061062172),(169,11946770586),(175,9150598470542459920441),(176,824258247879999602),(179,1342130966025822218),(180,36573806464473370882072601),(181,1040455772025577518),(184,1360184397399375886),(187,12282388594),(188,12953559213),(190,1058445979601313907),(193,11806208971389616201745),(194,13208413748962376736809),(196,127558852731063),(197,1581110),(199,100616656707630),(200,12685041835),(201,86446866464004036719018015),(202,981902929555538035),(203,8892371075658583056529),(204,1058472920454709362),(205,12282290222),(206,127005875298350),(207,15503515694),(209,96768365805614),(211,10671562897),(212,86743637538542289527496718),(213,289711822990003856170797113388),(214,12684992669),(216,101716906573991),(217,1058472921126355058),(218,11806681854848652394528),(219,66196436765371992688033823),(220,127006882013353),(221,31133418915257762749554702),(222,1360122824748253201),(223,9150666053678626054258),(227,91582698169463164836765710),(228,86446866464004035779485718),(229,36573585103523594035707921),(230,12684861504),(231,4868347803238117938556428720988207),(232,874053976508912225204654497830),(233,128654404575279),(234,1058472913676345383),(235,1843264),(239,31133049957870934872547345),(240,106114751537198),(241,100616455241842),(242,8855256894083166642233),(243,131957033476273),(245,4169428079252425007121),(247,1080993118688264238),(248,62476170258213150600719049684406378540),(249,4169401060404111015953),(251,792352958149339777467081490464),(253,91280983579209279060885518),(254,127558852591662),(257,12349530226),(259,36574286084320138245832736),(260,792727002435403815),(261,96768433111086),(262,1058472369222434862),(263,11806974588824431476768),(264,93469629595694),(267,132504104607790),(271,129205569691802),(272,129758144315438),(273,4442380051875163796407002614415382),(274,1022413883913125934),(275,63774084003459423694667790),(276,97318390079534),(277,16174653486),(278,87421510426670),(279,97318121644078),(280,35365286518277006391050292),(281,103915459821614),(282,103915862712367),(283,55916988558234804417847328),(288,4206132396423546994706),(289,1080993118353457354),(290,8701453330775956303810168661205015),(294,34155733405747540530479118),(295,8892154900677513232430),(296,74962071826276326110314610),(297,1080993118353178778),(298,136904365744242),(299,8486511185785705512993),(300,100067639189619),(301,5030631863352923613366808732680307),(302,1085494517078237230),(303,120409141100703),(304,105561236906039),(307,7969808679346279465096),(308,106114483306650),(309,2373319253934111589753369781477423),(310,129207784652846),(311,1040432681274703918),(313,129203757498414),(314,129204227285038),(315,12416622762),(316,1364621477110136854),(318,136355885252797),(319,16442949781),(321,1044962120432017454),(326,127008694288498),(327,136901547188390),(328,277330306866150151540777033775),(329,2454448892348718271449158518186031),(331,14315218390085811142728),(333,100617327837352),(335,103366375325810),(339,1040428282355720238),(344,91284894117780385517895718),(348,93696215596118192817561625),(351,131954280636463),(352,1058466323384647726),(353,1058449278807416946),(356,101716369686574),(357,93469830946862),(358,1916979),(360,5030631863956759257319367841996864),(361,127247965455200005283831830),(363,274748167525040156),(364,129203757522990),(365,1085496714423672977),(366,869295894964707473),(367,11812552750),(368,869295894763405457),(369,846769099258085422),(370,118208171581593),(371,12953313437),(372,128654807089199),(373,103915661254702),(374,120960977551517),(375,100616723710066),(376,846776797584769139),(377,129205233991726),(378,129204562903086),(380,136904701304985),(381,100616924930162),(382,986388935117963421),(383,101167351980078),(385,120960977551519),(386,14698152095),(387,106114818744474),(388,129758144512046),(389,15772024878),(390,129203958825006),(391,8744743097464490475634),(392,1040455771018895529),(393,6530359094367559606298),(394,1080969473349263407),(397,15503909023),(398,1085460978416599086),(400,824257148502597678),(401,87421510402193),(405,12322934004627232448526),(407,120408805466158),(408,100615649935474),(409,12618036865013211652127),(410,4206091864026900660242),(412,118208171557009),(415,436896997509955606),(417,6308998163284021731350),(418,7489814991473813487630),(419,26296202859673312393682958),(420,127008761258150),(421,129208120172658),(422,1917109),(423,128104447197230),(425,130869429999517199419834399),(426,299615645461810701747874029590),(427,7464223873909382567510261274902572),(428,15771820078),(429,132506923581613),(430,513468638280433674),(432,127008157278374),(433,105562780213279),(434,100617461899414),(437,120409141166239),(438,1013397337400287278),(439,13356163186),(441,8855473083357954695207),(442,106115020046450),(443,106115020177522),(444,1049439330035351702),(446,74962256293718160435380270),(448,1085468126920122414),(449,131957167767598),(450,120409476710557),(451,968391028141899890),(452,1008911880117485601),(453,1121523315976249390),(455,8670834500340414627886),(457,136904835522726),(458,12282224686),(459,96766755192878),(460,8154384206473894936712),(461,129208119599150),(462,53199082463666751791022216),(463,1040432131183296558),(464,12148097178),(465,1040432681274720302),(466,132503232192558),(467,11342585902),(468,120408470012063),(469,1342132619454013450),(470,12322825909438941159438),(474,1008893188419747873),(477,123709756686493),(478,1040449724912812182),(480,123709286916241),(481,132506319429747),(482,8671010170416856907890),(483,14429708334),(484,127004264259630),(485,123159664599129),(486,1085473073916936225),(487,1058466873409642653),(488,132505379938449),(491,103915929870504),(492,123705729720470),(493,16711606444),(494,100616723734642),(495,120410819158130),(496,120410953375858),(497,120407194779790),(498,8634094160422808936562),(499,1040437628204556334),(501,41210936217157394458586765332192804896),(503,87971601760302),(504,1040451924875460722),(506,299607786041985620508739362830),(507,704545),(508,1017933376915914866),(509,4888645092303966866536469631328282),(512,14508844018487257410519054),(513,8302021239699286474866),(514,26599578080260235488075790),(515,963870386419859479),(523,14497276114),(524,436899743470370833),(536,127243907144476693860114454),(537,34155733486830477375823897),(538,8302021240248908120221),(541,136903627808882),(543,3579060207450853728281),(544,11474419802734741610528),(549,26297162157928485549760538),(550,123709622419609),(552,10671595675),(576,3579078221848289452046),(599,8486322008206566809616),(605,129208120270962),(607,15436898419),(608,15705333875),(610,3837386685927330725902),(616,571996609764109550677930729494),(629,6752323580377926148246),(641,1974336),(659,819734300642762767),(676,134704335839346),(677,124808731189362),(678,134155586912370),(679,134155586650226),(680,134154512908402),(681,8486367044206531452959),(693,12618117929805699014681),(701,11812397102),(707,1917146),(718,1080969475833340048),(720,213308745809960),(722,27179237386),(727,3514655),(728,3547439),(731,2398328957002448101393),(735,1085496716369961130),(736,3383583),(739,9150593972441799458873),(740,3547423),(742,218256548134952),(745,1598813605334491183),(747,3186983),(751,164380478373928),(757,3481903),(761,96718529974000387191210001),(762,11806461178467179749408),(763,36572404390318332344320032),(766,3547447),(767,12323433926726932578318),(773,3547457),(775,16926990841650492131688462),(776,1085496717980950733),(780,224306009833544),(785,4169432573505733533710),(787,3481935),(788,3514703),(794,3383639),(795,3449175),(800,127008023134361),(801,36573880323514957748928556),(805,34155991763780352531103776),(810,9150643533480191475826),(812,1117016967100424306),(813,136354475475033),(814,1400676665629884454),(819,1080950779504091151),(820,36271648864101102483046444),(823,105563720744993),(827,2951812335760220307470),(832,36574175471427282517884953),(837,123623216985036756825120782),(842,4169297444625050714129),(857,15503999127),(865,127005942538399),(873,126456051392551),(875,869298093518168209),(879,113648177637759674756169784),(887,1504264404458881094),(892,1008893188151312417),(908,1035945574924869696),(912,5030631862445970836595770831593519),(916,1117015867252736089),(918,19647258430245742634549270),(921,9150666051479267647654),(922,131956428898385),(938,1008911880251703329),(941,9150643533480057020530),(944,14832836817),(945,3383655),(947,1540287703315832914),(949,96768432914478),(950,2629935),(952,2941215),(953,19647110820264355939172366),(954,54103894787536067051593742),(955,3449209),(956,1042382087290659613793833115686),(958,1058473471284658290),(959,119311441690777),(960,3383599),(961,3088671),(962,36573843403009611417452576),(963,57128054056024804384047118),(965,1013430327111262322),(967,34155733468806181718056982),(969,109412078534798),(971,11437445227251558137903),(977,11142297321521979711530),(980,11806425149669892284448),(981,26296202859679909463449626),(984,1008911880251637793),(990,279803768724034196522601160718),(991,1058470170803470504),(992,1013416029701980302),(994,19647258394216945615552526),(997,3514721),(998,36572404390318332344270870),(1000,6309146801864008130574),(1001,3449143),(1003,11142342363015744405542),(1004,1445681871819423758),(1005,3383607),(1007,2629943),(1008,19647073926779507122053142),(1009,2810167),(1010,31131869213123432084135958),(1011,2810143),(1016,16624574865262352122691598),(1018,9150593984536427307062),(1019,10551785333982039891993),(1020,31131906138136776894832662),(1021,106114953125934),(1028,1062978720179241074),(1039,36574175471417937675730958),(1040,19647110820264355939139598),(1041,116560246309013),(1042,14508844000472858901004302),(1043,34155733468821026131673119),(1044,3481969),(1045,1914091971019407408),(1047,11806208971939372072977),(1048,120406858686539),(1049,986405979695562867),(1055,16624574905800796888285198),(1057,87971601793177),(1058,26297162157928486757777430),(1059,12618117938603604238358),(1063,13208332681418425950255),(1064,66196436693305051794628622),(1066,279794095952431733781381193750),(1067,19647258430258388293386262),(1071,8264961083723387428887),(1074,3449191),(1078,986406526230118514),(1080,120410617782426),(1081,1499200),(1082,123709622509772),(1084,4464548965583463874585),(1088,31435871654542306642878486),(1094,1017933926604423282),(1096,36572404367797585294180384),(1097,19647110851799450076315670),(1100,36574286084320138514333728),(1103,29319698144468883111936022),(1104,29319698112917294823981070),(1108,1013413832088191132),(1110,1585329197751697440),(1111,3579064711052293357600),(1114,26599578134303431016497166),(1115,29319698112917294823981078),(1118,1585333595798052896),(1123,968380033428299918),(1124,10551929453568162258970),(1127,8486186877130685997079),(1128,542278793642921171429886263318),(1132,1058469622188753101),(1133,136901480038553),(1135,1058466873409683661),(1136,1117016966630621298),(1139,130576975463107039395577870),(1140,103371643899063401802555474),(1145,36573843362462369485094944),(1146,12322934004627232448586),(1151,1008911880117420065),(1152,12618009843415447429145),(1154,886437612163876186140134916160),(1158,34155991687204313848217632),(1170,9150449851753615007760),(1174,120411020517490),(1183,29319845686869884500394006),(1186,123709421101171),(1187,120410952818802),(1190,8855256894083166822423),(1194,121510733349021),(1196,10738720922),(1197,87971601793039),(1202,127008090284215),(1203,83566574952471),(1205,3579060207452397232153),(1208,129208187412594),(1212,968389379277144214),(1215,26296202859679910470090783),(1220,10551929453568162258958),(1222,127006881923177),(1226,12987052816778589241376),(1237,1116992773347090489),(1242,34154552733070276901994527),(1253,1058472920589369458),(1259,3579064711052293046286),(1265,106115288629401),(1268,864795044317896860),(1275,1117016964482875506),(1279,279794095989347741577211330592),(1280,8855495625552529277082),(1282,15503999119),(1288,8486511180284925698087),(1290,86871082655759),(1292,1657386792259026961),(1294,4169401058205691543566),(1297,14430126223),(1298,1058469622188712090),(1303,26296202859679909463449614),(1305,34155991790804699544371238),(1306,864777994169081871),(1311,1035914781552861214),(1313,1058473471284396146),(1319,128657559011482),(1322,1785971),(1324,119857237205085),(1325,1121516718168154226),(1326,1013397337601654926),(1327,1585329197751664672),(1329,9150634525731381903510),(1332,1053962723757604978),(1338,1035927975692394550),(1341,123709622001779),(1342,123159933321309),(1351,31133049948863736691679246),(1353,1117024664621293736),(1354,8302025743848803926161),(1355,13208337187767973240879),(1357,123158187483167),(1358,1080963972637270070),(1359,66498484158208914712928410),(1361,1288055334098952214),(1365,9664471121),(1367,15435751495),(1370,136354877808745),(1371,824246703410593945),(1378,65289115477109534427873425),(1385,136354475982937),(1390,299615645461855733345564278798),(1393,2398324455051618361358),(1395,12349530255),(1397,8782877617357913024862267493269518),(1399,34154552733070276633559054),(1403,279800745413397015364444094489),(1406,4665429632826924035383116312084502),(1407,9150620988537844391975),(1408,34155733486820580227538966),(1409,1504242962169978911),(1410,12322888959833321889823),(1412,747734221765796391423100370962),(1414,1008893184392421391),(1416,11806425149670160719904),(1417,26296534901072137126412313),(1419,1085496717511073962),(1421,129207784317098),(1425,1771099121151472033814),(1428,8486213926217247629345),(1431,14430052505),(1436,1860048775021150222),(1440,1504313883556061254),(1445,1751930493697449994),(1447,14508844018487257410486286),(1448,129206173704365),(1453,12987624799770459693088),(1459,26296534923593984359268377),(1463,127008761258153),(1468,1080969470195408960),(1472,10604380175),(1473,100616455241785),(1474,1072111387911702669827462397966),(1475,7121289985950399856793),(1476,11806997106822568337440),(1478,15975173128199684227103),(1487,113643491624268673533354039),(1489,136901614207129),(1492,1917043),(1495,123155906789409),(1498,26297162157928485549760526),(1502,1080990361923018823),(1503,9150666047630171045977),(1506,12987624804171660402720),(1507,117657945514073),(1508,571996609764109550677863374870),(1510,34155733468828174500757526),(1529,1116998272919207993),(1533,14497276047),(1537,16926990787607296603275286),(1538,11806425149670160793647),(1539,1585320401255899168),(1540,96723215973969593341706272),(1552,34155733468816078933450784),(1560,26297162157915291007500302),(1561,1400667868462891030),(1565,7490076195850933231630),(1572,12987016787981905428497),(1575,1581239),(1577,12618009843414642122777),(1582,12987052816778924843040),(1584,1288112509710237727),(1585,100617260703897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573631 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ed42bf803f069d 0x10841e985491746 0x25ac44f8a4f0d9a 0x2abc1dc809501c6) (w 0x1d643a286ed0006 0xfac12a817f0e0a 0x12f405783e50e62 0x8221a7c0c90052)) (q (w 0x2241114209807e 0x296c36687450dda 0x1c1432c8a69018a 0x32401484bd0eb2) (w 0x2624104828a8193 0x8262fe85c9012a 0x84c4f4831f0399 0x924305820905ee))) (q (q (w 0x1bbc4188414839b 0x4fc0e6862b0c7a 0x2d0423941cd812a 0x17141e9847b0c4e) (w 0x314464844b127e 0xee404a8593039a 0x1d143768003155e 0x1cc408687050eb2)) (q (w 0x326014834f0192 0x1b32086c0db0db5 0x4bc3fd8191170e 0x1c14092834d0006) (w 0x8c06480af0052 0x2645d741cd8192 0x1d5407381508413 0x3240e682090cde)))) (q (q (q (w 0x2ea40bb80028193 0xa601480c901cf 0x326163818f051d 0x109c37583330e95) (w 0x54639880690fea 0x2ea20c7c0d90005 0x262437641cd81b2 0x82631e85c90e0a)) (q (w 0x1b9439f81df0d55 0x1cc410481510df6 0x293c1f2803f07a6 0xb8c1d283a70346) (w 0x38c0c881cd014e 0xa406c84bd031e 0xc2429682de831f 0x68e0c78029097e))) (q (q (w 0xc7c37b88c90dc1 0x1c720efc60b0b92 0x1bec37285c70016 0x1cc40ef864f16b6) (w 0x84c10b80670582 0x54c17b80c505d6 0xe9416f400b826a 0xa40d1800b014e)) (q (w 0x68e5d4800b831e 0x29c1d2804102fd 0x63c00581a30006 0xc72005c0290456) (w 0x63e3d88041810a 0x1ec40338085072d 0x2e014800b0b2e 0xa2010c0210e89))))) (q (q (q (q (w 0xa52005c00b0b1e 0xc5c13b83590336 0xb7c03c829b026a 0x313c06c838105fa) (w 0x2e005802901ce 0x24c2cd402994aa 0xa600585870052 0x3641ac82770175)) (q (w 0x5e00b827280cf 0x129c01f8b390c89 0x3142348463021e 0x5c20e419b8772) (w 0x259c45b401797f6 0x5a0d1c4210892 0xee40cd81a306b2 0x2c38287590e7a))) (q (q (w 0x1cc52f419b8052 0x22b423088f480e7 0x19143ac874d00e6 0x64c2e285c10c4e) (w 0x13fc382819b0e62 0x31401f810e8337 0x161a088c111022a 0x66e00586ed0336)) (q (w 0x66c01485930045 0x12fc13640298e8a 0x2d2c14b84a48337 0x11c45e8c07048a) (w 0x18242e087cb0222 0x1c9c156820f0c06 0x1bb4382873d0eba 0x1d1400580290b2e)))) (q (q (q (w 0x165c0c780290b1e 0x161a014c02901b2 0x66a014c0290016 0xf7407040478016) (w 0x36402380e185de 0x2c09380290016 0x2bc1ed400b8052 0x37406c80a08053)) (q (w 0x11e52a800b1752 0x1ca2093c051021d 0x63e06e83c7045a 0x2fcc474808301ad) (w 0xf4c028822d07c6 0x49c1e38731149e 0x1d642cb824901ba 0x103c31a864514be))) (q (q (w 0x23843828aaf07a6 0x1cc44468003031e 0x37409384bd078e 0x11e3a2800b008e) (w 0x4940c7c051023d 0x2c06e80470347 0xab430581b4808f 0x1d7462e87270c9e)) (q (w 0x29f4106874501b2 0x1c14093845100a2 0x11c00583c70e62 0x161a0dac0470b0e) (w 0x49e0058047024e 0x13c09083590b0d 0x11c0938451028e 0x1d1400581b5024a)))))) (q (q (q (q (q (w 0x11c1ca800a808f 0x1d642148bcc808f 0x163c0418aaf0d9a 0x11c028822d07c6) (w 0x2c06e83c70e62 0x2c4c36641278e8a 0x9cc0c08021034e 0xb7c39380510426)) (q (w 0x161c38280d90b26 0x2c1e38731008e 0x3740c74127824e 0x49c092800b036b) (w 0x2c0d181268413 0x4c079817e8347 0x9541fc80e30596 0x13c0908359097a))) (q (q (w 0x295409283c7028e 0x114402381270412 0x13e3a2800b0346 0x5fc079c1ed05bd) (w 0xa415e8a55053e 0x13c19780c905fe 0x282005c00b008e 0xf7c23a4029839a)) (q (w 0xf8420140478912 0x152c1dd404f8016 0x7b41d2838f0706 0xe84007820b0ff6) (w 0x36408782f505e6 0x6bc0bf40c98016 0xe84072876b0422 0x486313814081cb)))) (q (q (q (w 0x514093c27d0a9d 0x2c06484bd008e 0x2e045da41418052 0xe9c3768aaf0e0a) (w 0xf4c0a080a702fe 0x1cc406480af149e 0x1c9a0a0c029009e 0x1bb438280950f9a)) (q (w 0x4fc12482f70b32 0x1cc40a0875d02a6 0x13e0058029009e 0x29520a0c5990015) (w 0x6440934147809e 0x2fc0b28822824f 0x364027858682cb 0x43c007820a8347))) (q (q (w 0x4842e241af8346 0x1cc4376819307ea 0x5fc382822f1446 0x152c2cc81af03da) (w 0x2c087803f0706 0xbdc0a983a10eba 0x161c0a381a3027e 0x13e0058595009e)) (q (w 0x48625f8b1b05bd 0xc5a0a3c1cd1752 0x3dc00141a38b3a 0x1cb460186f681ef) (w 0x19a0d7c40717e6 0x60400481af02de 0xc5c2ce827b05b2 0x5fa0d7c2f703da))))) (q (q (q (q (w 0x2492104c275045e 0xdc43b9820d8d2a 0xc34110803f0e4e 0x85e053817f0a42) (w 0x88608988c90a4d 0xc7c39287191209 0x77e39881df0cc2 0xdc4382820d0f55)) (q (w 0x2364104821716a2 0x4d412480a70a96 0xe0c10980d9035e 0x1bb416087310eb2) (w 0x2c06d82df0126 0x3640a3804f018a 0x180c60487268127 0x1bb44b381110b82))) (q (q (w 0xd6400b87050886 0x2c2cc830b0426 0x82402186b4802f 0x77c17b8135014e) (w 0x170431386030e9a 0x1cc406c81930b8a 0x1c1437682130eb2 0x12dc00b81410616)) (q (w 0x13c062809304da 0x241394017828e 0x165400b4009800a 0x38c00140178016) (w 0x24e02780170087 0x1d7438282610f55 0x31407b81350492 0x196404981410e62)))) (q (q (q (w 0x13c0a38017097a 0x5e00b85870dda 0x1fea027c0d90241 0x36c16f866f06ee) (w 0x36400b804f0192 0xa2a049c19b009f 0xd0431140f78cba 0x82c10982090d6a)) (q (w 0x1d6426e80f70302 0x36438283f70e9a 0x25437640f78492 0x9b425b859501ee) (w 0x43c17a83a1007e 0x1c141fb800b0eba 0x13e02780d9002e 0x5fc05d822f0251))) (q (q (w 0x2dc07781ad0592 0xd8c37640b7824a 0x2dc09a80a70412 0x19bc1ac800905be) (w 0x364049804f0b32 0x2ea4027c0170016 0x49c54f837e8127 0x189c55783ae8177)) (q (w 0x12d421080690c72 0x3941bf803f0722 0xbb41e983710176 0x2c023848d0776) (w 0x19bc25e83f7024a 0x5c049804f0282 0x161a034c04f0b0e 0x1a40a0866f01b6))))))) (q (q (q (q (q (q (w 0x4fa00bc017009e 0x5a027c2f70386 0xf8a00bc00b0b22 0x15aa034c08300a2) (w 0x2abc366824901ae 0x57c03480030eba 0x32438281b502b2 0xf1c398800b01ba)) (q (w 0x1c9a034c147002e 0xa143ed8603041e 0x91c11981350492 0x9cc0c0830d01b2) (w 0x1f0452e8bf30b2a 0xb7c028835906da 0x5c00580d90e0a 0x24c03485868127))) (q (q (w 0x24e067872480d3 0x5a05dc2f50005 0x3260348125031e 0x3742c3835907dd) (w 0x5c03481250192 0x2a00bc00b0b22 0xa6a005c017000e 0x39a034c22f0452)) (q (w 0x2952005c0170016 0x293c2c3401781ba 0x2c0e681390a96 0x284064c0bb01b2) (w 0x324079813e819f 0xa9c00881b881af 0x2ec05380d702fe 0x2c06480cf01ca)))) (q (q (q (w 0x32615683468177 0x33e069801104b9 0xc005819105c6 0xa605d802901b2) (w 0xe841d2819f0415 0xa600580bb0052 0x13f205dc0d90086 0x67c1de81fd0372)) (q (w 0x2c43fd40d386b2 0x1d1206bc1ed0346 0x8842e0864516b6 0xbc42ce85990dda) (w 0x44069873101ae 0xb7c1cd819f0422 0xa4062800b01b6 0x2c40bf40d38176))) (q (q (w 0x34c52a40d7815a 0x14bc0fe40d39752 0x67c108801101df 0x2ec06980f385be) (w 0x2403340d38016 0x78413885990df2 0xb2406b832d026a 0x2c1f380ad02fe)) (q (w 0x2dc1784067824a 0xe6c1ac80090b3a 0x19bc033800b05be 0x34c05d802900ce) (w 0x1041e640099752 0x2ec06980090b2e 0xddc056817e8013 0x1c12014c00b07ce))))) (q (q (q (q (w 0x2fcc20386ed0c1e 0x5940604041807e 0x4d4124859b0082 0x13f40f68bfb066e) (w 0x135c0bf82d503ce 0x44002859d0372 0xb7c1088085001a 0x2405d8029033e)) (q (w 0x79c06040418016 0x16740dc84d705aa 0x3400880050252 0xb7c0cf8211010a) (w 0xa40058041024a 0x2a002c0bb0012 0x1605d800501e6 0xdf4399831104dd))) (q (q (w 0xb245734009833a 0x364105813f03da 0x67400484c104e6 0x2432014c00b000a) (w 0x1ec439a84d709b6 0xa7400380110542 0x84c03480290642 0x364139820b073e)) (q (w 0x6744398c4f0982 0x2c0028009005e 0x1c25d80e6800f 0x1e00580050012) (w 0x134c0b5801506f1 0x67406c80af0982 0xe8a004c00b000a 0x82c12780790592)))) (q (q (q (w 0x14003819d0012 0x3bc2bd40098016 0x1c00481e306de 0x160058005033a) (w 0x91c2ce81ed05e1 0x21400880f90b26 0x7340cf82110416 0xa003c00b000a)) (q (w 0xe2c2c38a4f0a96 0x7bc00280af02fe 0xf5a004c00b000e 0x67c008820b01f2) (w 0x14004813f01ca 0x7bc02140098016 0xa6004800b000e 0x1714414852b0eb1))) (q (q (w 0xbc11086ec805f 0x136c2bc8bfb0e62 0x4404281fd0e6a 0x67c16f82110426) (w 0x164400480c50052 0x1644011800b000a 0x7bc1a680050b26 0x142c7800b000e)) (q (w 0x441c98282800f 0x1414782bd006e 0x160058007033a 0x48c11280150371) (w 0x2bc0bf80510272 0x2c07480050016 0x7bc1a64007800a 0x1400580070792)))))) (q (q (q (q (q (w 0x7bc02180e8800f 0x2c00380098792 0xf240054007800a 0x1443c94015800a) (w 0x2c003817f01f2 0x7bc1a680af000a 0x2c074800b002a 0x2c0028009000a)) (q (w 0x2bc067817e800f 0x1407480070016 0x163c0a5834d0016 0x160058007002a) (w 0x1d643a28427104d 0xdc4035875d0e62 0x1c5008a54800f 0x22a425f86ed175e))) (q (q (w 0x51418380d1000a 0x1e2c98ba904b2 0x2ea400384bf04a5 0x1c143cb874c800f) (w 0x2ad415680fe8013 0x1c14376874d0e4e 0x1ac3ae87310eb2 0x561dc881e8017)) (q (w 0xa601a80310ced 0xd6003800b0009 0xde0ed85df0561 0x1060ee85df0755) (w 0x1bb43a680950fc9 0x1ac3988705057e 0x8a021c007000a 0xd402180518b22)))) (q (q (q (w 0x3243ae4007800e 0x12403587310e4e 0x61c2cb858f000a 0x1c14376874d000a) (w 0x16540114035800e 0xd4033c5970087 0x2541a14007800e 0x61c03587310742)) (q (w 0x1bb400280070e9a 0xd603380078e0a 0x2ad41b881871465 0x1d643a28a010e9a) (w 0x12fc2c9859914aa 0x19c028800a80cf 0xd4003870507ee 0x1fc2003cba9000a))) (q (q (w 0x1245da800b8a7e 0x1c145578187012a 0x14607d8414806b 0x1cc43a680350dd9) (w 0x1c062800500d6 0x1f5c01b8b10806b 0x1ca01bc21b00be 0xa4202fc6290f96)) (q (w 0x1d5c2b8856f0856 0x20843d485390496 0x170c3bb8095145e 0x19e4c485c10c06) (w 0x76c2d085d70319 0x1f145a781a5056a 0x59a034cb231042 0x176c2f1818d02ea))))) (q (q (q (q (w 0x2bbc3b980310b4a 0xa2018c21b136a 0x19ac0208515071a 0xa8c0ed85cd06ae) (w 0xafc3d48b110402 0x1d6441485eb0c06 0x26242e285c10352 0x1ac39840298632)) (q (w 0x130c2b380750052 0x297a014c00509fe 0x1c9c2cc874515a6 0x26242e087590c8a) (w 0xd4014806b0e62 0x1cc415680668083 0xa4020806b0eba 0x1bb401a84c3000a))) (q (q (w 0xa42020c5030053 0x2084218842b0496 0x1d741568119145e 0x1cc404a89890b86) (w 0x148c261800500d6 0xa401a80410b1e 0x1bb400280490dda 0x622014c7051752)) (q (w 0x684054896504b6 0xa741508030806b 0x1a40d080830122 0x6841c981888063) (w 0x10fc17c86cc8083 0xa43a280050772 0x166c02087310eb2 0xd2020c029189e)))) (q (q (q (w 0x21cc01440358b22 0x1d74024803080cf 0x1410d84c30502 0x1cc4033875909fe) (w 0xa40208591006a 0xd60248aee8063 0xcaa018c0310dd9 0x1cc40248b8d0c56)) (q (w 0x1d6439382bf0e8a 0xa462780050e9a 0x90a020c06b0062 0x2e343158b0506e2) (w 0x25143a68727057e 0x10425f80050e62 0xc40148c4f00d6 0x31845c240318dda))) (q (q (w 0xc45d440418b92 0x15c2039c58f0063 0x14dc3bb856d0526 0xcfc08a88b50b86) (w 0x1e0c34540758092 0xfa415086190dbe 0x13b4267833b053a 0xedc1d9853109b6)) (q (w 0x1b6c1b889d70762 0x146416d85bf162e 0xd940bf80d106b6 0x20c04586cd032e) (w 0x84c10c86b500ea 0x148c43980490986 0xf2c3a28a550e62 0x1d63ae800500d6)))))))) (q (q (q (q (q (q (q (w 0x136c2678b830dbd 0xd6c28c823b0a62 0x2aac0cb836502fe 0x22c4ca86cd0762) (w 0x1a4327868f0106 0x1d743a280750082 0x21cc02484c30502 0x2ea4002806b0e62)) (q (w 0x1654014803100e6 0x1f9c42340418062 0xf5432140699546 0x15c42b68767056a) (w 0x18941d987770c6e 0x1d61a08b05115e 0x1840bf800f09d5 0x228401e8c630762))) (q (q (w 0x144406280ed01c6 0x7404e8a551066 0x14dc31b8766807b 0xdc458280750c4a) (w 0x1241098215007a 0xdc40758400807b 0x2e343158b030066 0x1b340348091007a)) (q (w 0xf2c01083410376 0xf0c3a6806b0e62 0x12fc1ad84ff0b06 0x1d143ae80050092) (w 0x1cc01880290b2a 0x1bb45d480670082 0x6041b08ac48053 0x5fc41f895500f6)))) (q (q (q (w 0x5f412481c30206 0x45c06d80490dae 0x1ad436683850132 0x4b409b87270db6) (w 0x25409287450266 0x1401483f70e0a 0x282018ca5503ae 0xdc421a83b10fa2)) (q (w 0x12341768a7b0092 0x1401186cd057e 0x1b6c06d8029024a 0xc4098812b0632) (w 0xc65d48a550052 0xc42cb80430051 0x61c0058c308063 0x25451a871f0e32))) (q (q (w 0x1c06d80b88017 0xce52a80290062 0x2c095810d14a9 0xa41fb8705003e) (w 0xc400380c5000a 0x2e43980078066 0x15a018cc4f0045 0x7c3668945013a)) (q (w 0xa400581310062 0x512003c6ed000e 0x2952005c3a90f0e 0x2814014c5071066) (w 0x48c01486b28063 0x1c03580a10062 0x2345e640299752 0x1d145578705178e))))) (q (q (q (q (w 0xce43ac87310d9a 0xc60148007034e 0xc4014806b0041 0x8da014c007002e) (w 0x1d1417c86c3178e 0x143ac806b0e4e 0x2ada018c029000e 0xdc44578bc702aa)) (q (w 0x20cc01083b90682 0x1ac3a2874d0e62 0x1c0188a550eb2 0xc600380170052) (w 0xce5c482ab0d99 0xc401ec101000d 0x97a018c007002e 0x2c4410082f70386))) (q (q (w 0x50c020c60b0b62 0x2954035883306e2 0xc540518123007e 0x28c39383230e6a) (w 0x2efc1a288328087 0x1cd401f8a5500d6 0x48c19180430e82 0xc400380050146)) (q (w 0xa600380170052 0x1c01480170079 0x7c2018c58f0053 0x30243ed82150d0e) (w 0x15419f8059050e 0x1b343938705011a 0x5a2021cbf30eba 0x1d743668043155e)))) (q (q (q (w 0x1562918a550e0a 0x1cc40d387290085 0x1ad455580f08087 0xdc4021805795a6) (w 0x1ca402a40439066 0x69c02b40558e62 0xdc402184c300aa 0x1c002806b1066)) (q (w 0x295401880290a46 0xdc402b40318e8a 0x1ac05183231066 0xa4003858f000a) (w 0xa63a28a550062 0xa2018c34100a1 0x1c0808007002e 0x1d12014c007002e))) (q (q (w 0x1561b8804380ae 0x56c025c04b023d 0x295402a883280af 0x1402b806b0b26) (w 0x1c00b80070052 0xa60038017007a 0x6f201ec15d0095 0x1c1435a81830eda)) (q (w 0xf400287270d9a 0x1c05081c30052 0x65451288748097 0x1c091802917f6) (w 0x15cc4c68aae80ab 0x14dc31a8777081e 0x20bc10386030c0a 0x1ad415b842d0432)))))) (q (q (q (q (q (w 0x1d7439886cd0e4e 0x3c008803d00aa 0x12c2c880a30246 0x2ea400280070052) (w 0xa40ac88428023 0xa2008c011000e 0x40400840298b32 0x1c00b80070052)) (q (w 0x1c7c04487f8800f 0x4635f86e10dee 0x86c00bc0491041 0x20c06283308053) (w 0x1c0028aa30226 0x10fa025c0050092 0x15638e86bf16f2 0x15e3ac84070051))) (q (q (w 0x99441480f51011 0x1f142e281c303b6 0x1c0248aa3169e 0x186002821b0986) (w 0x1402a805703ca 0xd2c20387310dda 0x159c2c78755000e 0x1cc402b805480cf)) (q (w 0xb4c2e140558eaa 0x1bdc39281c900af 0x25c2035c0070dda 0x1d6c039c17f09de) (w 0x22d203ac4bb06b6 0x15403a83d30092 0x1d540338bf30e52 0x101c39886ed000a)))) (q (q (q (w 0x1c0202ac0070696 0x170c10d875705a6 0x140248aa31042 0x19e376806b000e) (w 0xf3c44689cb1529 0x19bc09480db091a 0x1c0d984bb024a 0x1ac2ca806680d7)) (q (w 0x101c02a859117e6 0x156003834b0e62 0x1bb402486d315dd 0x1d5400280550022) (w 0xaac382406b8eb2 0x1ac39386cd00f3 0x3340c3874c80d7 0x259c38240858e0a))) (q (q (w 0x1bb400280850117 0x2142c789aa810b 0x154393875500d6 0xaac01886c680d7) (w 0x219431b87d3000a 0xcd400081668063 0x1f4c2e6828b0bc2 0x2bf42e180d503b2)) (q (w 0x259c15287f7030e 0x28d438f8011055e 0x1c37086f70d7e 0x16541b94001800a) (w 0x22c0148705019a 0x1540358001000a 0x26aa008c6ed09fe 0x15400080110b22))))) (q (q (q (q (w 0x24a000c06b09fe 0x4635f871f0196 0x22041aa8595039d 0x18c0088b290682) (w 0x1c14203859117e6 0x1ac000801f07ee 0x80a000c00500aa 0x4ec0004011800e)) (q (w 0xb3442a4001800e 0x1b341248ae28053 0x1402487050006 0x39c37687270002) (w 0x1c1a540018002 0x374052886c80ab 0x1ae228810080c7 0x7542b940858712))) (q (q (w 0x18d42fe86870512 0x2f2419e8c530c7a 0xc0a045c4290976 0x1f84382409188f6) (w 0x20c049c6d30d9a 0x1e1a050c21b003e 0x48c0a28153007e 0x10cc38240a3800a)) (q (w 0x114453e86cd0e8a 0x5cc01d8106814b 0x94c19180d1046a 0x28c2a580a700fe) (w 0x10ec00f811d12f2 0x1439387590436 0x1c0008063011e 0x1c9c00280a1014a)))) (q (q (q (w 0x403180550eb2 0x2dbc0bf403b800e 0x22341bd80d10676 0x12ec500825304aa) (w 0x2f1c02c407f800e 0x16639880051622 0x164050c1490d99 0xdac17b80dd0e4e)) (q (w 0x9e43eb40598002 0x1b1437d8a110556 0x141d481c300b2 0x227a02cc7270002) (w 0xee4214885514ea 0xc430280328153 0x1aec363818713fe 0xc639880050152))) (q (q (w 0xc436288550df5 0x1c9c02c82490202 0x20c00080dd000a 0xeb452f40338eb2) (w 0x18ac39883b90062 0x49410d80410c9e 0x2bdc37d4031800a 0x28c12480310d8a)) (q (w 0xfc39880050436 0x37408e812507c6 0x439380330eb2 0x401d80dd00fe) (w 0x5fc27989708063 0xf1425d825501a2 0x86c04940338976 0x1d1439380a1000a))))))) (q (q (q (q (q (q (w 0x1c1454788ce80b3 0x48c01f885f0772 0x1410d80590106 0x1663ac87270002) (w 0xcc02c80a50eb1 0x1c01d87310062 0x166c00287270002 0x161c06e8a688063)) (q (w 0x1c01880010077 0x10a403c8c208063 0x2143ac87450d9a 0x1cc400287270002) (w 0x1662c780318062 0x1294036c06d14f9 0x17ec10c87cb0d6a 0x1e600f82890fc2))) (q (q (w 0x23cc13184e10461 0x24e44c85f710f2 0x2864bc854b0289 0x1d8c00481850481) (w 0xc0432786450bfa 0x114452c86db094a 0x1c00284b70142 0x2617b8705003e)) (q (w 0x744252806d1789 0x20c04380930012 0x1d7439e865b00f2 0x1d343828007003e) (w 0x15436680050da6 0xec3a2800700c6 0x2fcc3938001000e 0x13b44b8400980b2)))) (q (q (q (w 0x37444686110676 0xa1a036c0070976 0x29c03940799866 0x12ec1ad806d07f2) (w 0xd04029406d800e 0x1b143a1873f0572 0xa22029c007000a 0x1d34366808d004a)) (q (w 0x1cc45f980050da6 0x164004806d0e52 0x9638280010062 0xc1436d814f0085) (w 0x234468807706e2 0x1ca43a2875d0d9a 0x16439880dd000a 0x40048025010a))) (q (q (w 0x2601285870e0a 0x92425780450015 0x37400282870512 0x1b1c0f5869a8017) (w 0x22012c94d011a 0x3c1f140318b22 0xcec25d83490026 0x1c06e8047144a)) (q (w 0x30243ef800a8027 0x2fcc3938315004a 0x37401e80050002 0x4c00380630e62) (w 0x165400080090062 0x2ad4264400b8012 0x2bbc043802d06ba 0x1b4c3a687e103fe))))) (q (q (q (q (w 0x1ea430187810ec6 0x6cc27f87590436 0x1b342ca8007000a 0xc45f980090e4e) (w 0x494182400b8016 0x2c09786cc8027 0x17ac0de400b8e0a 0x97c2fc81c30d6a)) (q (w 0x2d9c04682f7050e 0x40439382cd0d9a 0xf4398803117e6 0x14000800b01ba) (w 0xa2012c7050012 0x1c143ac886d0106 0x1c9c00380250d9a 0x374002800b0202))) (q (q (w 0x600485950002 0x6000800b0b0d 0x600080070275 0x1437381b70e7d) (w 0x1d5c3c787428013 0x1b143c786c88017 0x22c5868404804b 0x145e482b3067a)) (q (w 0xa600384bb0dda 0xa4380878f0df5 0x101c394800b004a 0x165c1a585990e62) (w 0x1c00285930dda 0x2005c001189e 0xacc06640258b26 0x1404486d30eba)))) (q (q (q (w 0x313c00580250d9a 0x1a0437240298002 0xa435c86e70dd6 0x42cb87590016) (w 0x46278705004a 0x2005c0010b32 0x1dd436640298b32 0x14024875d0006)) (q (w 0x313c012800b0e0a 0x22a005c6ed0002 0x1b343a282b3011a 0x1c1a587310eba) (w 0xacc21b8784805b 0x1b3453e874509ba 0x165c3ac874d0eba 0x400382e700c6))) (q (q (w 0xc60058025005a 0x11408f815b0d59 0xf63a48a1d007e 0xf4c14587e31201) (w 0x22344fb88e10492 0xc944ac4043811a 0xdd4021850704be 0xf40c3800701ba)) (q (w 0x23441b88001000a 0x165c00580dd011a 0x1ca40008731005a 0xf636680250062) (w 0x1b143a182b300a5 0x1cc401684ff007a 0x117401280310e52 0x1d1422082b8807b)))))) (q (q (q (q (q (w 0x1d343ae86cd14fa 0xb40188731007a 0x400582e7000a 0x37c36d402d804a) (w 0x1cc436687450eba 0xb9c012802d0076 0x166400080070016 0x314027400b8002)) (q (w 0x2c0c58000804b 0x1d1409986cc8017 0x42cc800b0dda 0xc6003810a805b) (w 0xee016800b024a 0x1b6c390813d0d99 0xfdc00285930b2e 0x313c005802d05ce))) (q (q (w 0x6014803b0002 0x161c01680130015 0x86c41240018002 0x1c745088b0d0e82) (w 0x1dc4427400b8dca 0x199c5de87491312 0xa8c2e940138dd2 0xa61a388250972)) (q (w 0x7241dc882b0b89 0xee02f865e805b 0xdcc00980950051 0x1c37487230cce) (w 0x12441e74013800a 0x1c52d80008053 0x19843e98050807b 0x262400c85c30c7a)))) (q (q (q (w 0x1451a871f0e32 0x24b200cc095000e 0x2bfc5914043800e 0x13e10d8017055a) (w 0x14639280690e3d 0x2e7c00b826b0ae1 0x1d2c156842707ea 0x170c3bb8049067e)) (q (w 0x104a029c0951546 0xd0454b80cd00de 0x21441d98053030e 0x18dc432815107a6) (w 0x140248aa30b86 0x1460288731012a 0x1c9c5c480610eb1 0x23242e08603000a))) (q (q (w 0x1fc0628705012a 0xf439885670dda 0x1660ed866880a7 0xb43e28b4f151e) (w 0x25402483b9067e 0x2322016c2a30436 0x17043ed802b8056 0x17e04a8007000a)) (q (w 0x2c10d802d002d 0x13fc04a80130032 0x1c143988567000a 0x1bb4029803d0017) (w 0xf4c03a40178b36 0x1c942138019916a 0x1bb4002871d146a 0x104a016c731000e))))) (q (q (q (q (w 0x13441a9833d0c7a 0x1d7404a82ad084e 0x14e00384bb0b1e 0x1d0c58680571311) (w 0x25401680530b8e 0x1cc400386ed000a 0xb600b858f00aa 0x1cc400380190dd9)) (q (w 0xb601687048033 0x15940bd84fb07f5 0x38c46f85510ec2 0x1343bf80c50386) (w 0x2cbc4368387061e 0x1c1f0809f082e 0x136002858f0002 0x1404a80510e89))) (q (q (w 0x148c02687050e62 0x1bb400b858f005a 0x5dc46d8000802f 0x5a016c59b000e) (w 0x239a00bc0070276 0x1241dc8b8d0186 0x1124002821b0e7a 0x1d143ac87270002)) (q (w 0x1c019404d8dda 0x5c0264033802e 0x134019800a809b 0x1f4c2d7802a8017) (w 0x1c00285e90bda 0x2c376402b812a 0x2c04230824c8017 0x1c00281990106)))) (q (q (q (w 0x254213878e8067 0x1451a80330e62 0x1c9438d86f70dda 0x2c00b871d0e46) (w 0x19c156875c8067 0x154398804d812a 0x1c1400586ed0066 0x1d3426e80b28067)) (q (w 0x1d7415687a90da6 0x1c143938007000a 0xb400580330eb2 0x62016c58f0017) (w 0x1d143ae84270092 0x1cc4016800b000a 0x1c1402a8731012a 0x146411d85308033))) (q (q (w 0xcea019ca6302fe 0x1c0008387165e 0x814012811280a3 0x18142f485c30bea) (w 0x145c29884db0ef2 0x1243a6823f00a2 0x334041838707a2 0x16dc35a80070002)) (q (w 0x9600286d3055a 0x145c29881c702e1 0xcc0538051000a 0xe1c1e8802514c6) (w 0x12406686b50106 0x400386d30b6e 0x96002875d055a 0x1d143ae80690e99))))))))) (q (q (q (q (q (q (q (w 0x1463988033812a 0x143938705004a 0x1bb401680190016 0x5fc06880e08017) (w 0x400882c50576 0x2e0058007002e 0x13c00940178b22 0x2862009c095000a)) (q (w 0x1a9c18a81fb03aa 0x663918007000a 0x108422982d10825 0x640b786b30182) (w 0x1c25d8001037e 0x20a42f580550e62 0x2a8c2e185c50c6e 0x2540338a350542))) (q (q (w 0x15439880050dee 0x660058595002e 0x6438280170099 0x2c02a87310b2a) (w 0x4003878a8033 0x26243b88a96804b 0x1c8c26e80250e62 0x165400286f70e3e)) (q (w 0x5c392800b146a 0x4a016c0050032 0x9439887050b2a 0x2c27f8019005a) (w 0xab401a4013802e 0x16543ac86d30eba 0x1c00981b3000a 0x1c1439380170016)))) (q (q (q (w 0x7dc393400b8dda 0xbec06882c303ea 0xa8416282bb02fe 0x12c2e086030022) (w 0x2c37680070002 0x2008c0230017 0x5840d84013813a 0x34400981e30532)) (q (w 0x4003817707ba 0x5e2c880108027 0x285418a8a8f0aa5 0xd7c1d883c10efa) (w 0x113419d843506ce 0x1406d8029008e 0x165438283f7024a 0x19bc00080130022))) (q (q (w 0x1d3200cc0070016 0x1c00880190366 0x1d6415683548033 0xfdc04a83410eba) (w 0x5c00287270032 0x4c38280110b2a 0x2e376800b0cde 0x1d64008c1b70009)) (q (w 0x162009c00707c2 0x1f145a7802f0546 0x1241dc8aa3145e 0x92404a878f084a) (w 0x159c3ac821b0006 0x4c39880050986 0xb5a009c58f0e8a 0x2c240e288c9018e))))) (q (q (q (q (w 0x1e8c01b85af1622 0x17c01585fb0c06 0x1cc404a88250516 0x27fc15482a3007a) (w 0x1d6412481870436 0x4c00280030e9a 0x1c1400587270b1e 0x4c00585868027)) (q (w 0x86c44940138dda 0xc3ac82ad0492 0x2d400040178eba 0x9843ae4019800e) (w 0x64398897f0047 0x4c00280030492 0x1200cc7050016 0x196439887050066))) (q (q (w 0x6400584bd000e 0x4e00585870026 0x2e7c2b883510355 0x8543238687132a) (w 0xb4c03c87db0436 0x14143889310ae 0x6621384c3000e 0x39a009c0130dd9)) (q (w 0x2a6c00980298016 0x942c340138dda 0x2542ca8016804b 0x142c880250e62) (w 0x2c39387050026 0xae2c88012804b 0x74a012c0250dd9 0xbdc082813f03d2)))) (q (q (q (w 0x1d741698605180a 0x1401187590e4e 0x1c1424680db000e 0x943378595024a) (w 0xac146800b0026 0x9438283f7012a 0x2112015c013000e 0xeec0c383d3155e)) (q (w 0xc2c3874d0492 0x4c337800b000a 0x941fb8705012a 0x2e01486ed0056) (w 0x4e2c780dd00fd 0x16c45218181006d 0x193c15184db0c16 0x29f462481f30c96))) (q (q (w 0x1410d84ff000e 0x55435a814d077e 0x1d1439387590062 0x42c787050026) (w 0xdc404840138016 0x18ac32785ff094e 0xefc022821b0082 0x962c387450d6a)) (q (w 0x143938759034e 0x4c2c7800b0002 0x1b404d81988027 0x2c00080070b36) (w 0x1c04d83f08053 0x6c2f9402b8002 0x1b6c0aa86b50432 0x64041805b023a)))))) (q (q (q (q (q (w 0x8c06e802b0e62 0x1c142c387270eba 0xa400182490e8a 0x405580050026) (w 0x69c01340138016 0x4e00980010016 0x2c00cc1a70001 0x1c140c380368037)) (q (w 0x2e2418f874d04ca 0x129c327860b0b62 0x18c53e8745000a 0x13fc005800105ca) (w 0x4c00d8315000e 0x1cd40108727000a 0x8e3ac80130036 0x6c39380250eb1))) (q (q (w 0x8e00580050046 0x1cd4547845112b5 0x6c12b831511fe 0x8c09283f70e0a) (w 0x8e009800b000a 0x1b4c2f980450fb1 0x9635a82190eba 0x163c00287050e4e)) (q (w 0x4e00980230036 0x6c009806b11fd 0x56401840138016 0x164400940238002) (w 0x6c0128704804f 0x8c01380050e4e 0x1c1200dc00b0026 0x37408e8083002e)))) (q (q (q (w 0x9c00d8159000a 0x400580130e4e 0x16540038013051a 0x86c44840178026) (w 0x1c143ae81870492 0x16443a680030eb2 0x6c00980050e4e 0xe0098595002e)) (q (w 0x1c9c08d809707b1 0x4c00180190002 0xe003813b0016 0xc9c4b88a9300c9) (w 0x40b680c1059e 0xc0038597037e 0x1efc61d821e8017 0x30413382cf13c6))) (q (q (w 0x165c0df86ed0002 0x1acc502800b142a 0x1400180070976 0x15341ef88228027) (w 0xca405f827f0a9e 0xc000800702c6 0xed40688098802f 0x5c060801313c6)) (q (w 0x1acc502800b0e6a 0x1542c98251037e 0xc2cb80010976 0x164c0014017800e) (w 0x1c1f086408037 0x109c11340238002 0x1d7400880950092 0x1bb43a287590e0a))))) (q (q (q (q (w 0x142cb87310036 0x460118003189e 0x152c0f48a0500b9 0x1c1748a4f04d2) (w 0x400e816d000a 0xe72012c0030472 0x74c502823d0132 0x293c012854b02fe)) (q (w 0x1c002837505d2 0x400e800302da 0x36c5d78010804b 0x72a008c017004a) (w 0x1c143ae86b5012a 0x313c39886ed0e8a 0x6c01180fd0006 0xe6446f40118022))) (q (q (w 0x10c4a3801d0efe 0xc0b6800707c2 0xda427a40178002 0x3c00681c10182) (w 0xb741ce400d8002 0x278c0bf823d001a 0x4001816d003a 0x1c10f8375001b)) (q (w 0x2a74038400f8006 0x1c0438186fd0fea 0x1d1415082490f56 0x5e417080d1026a) (w 0x1cc4000816d000e 0xc4a00ec003189e 0x2c41bb832d0386 0x1400389e3001a)))) (q (q (q (w 0x74001800102da 0x5c00780c508ba 0x132a00ec0110036 0x28fc0c384dd0076) (w 0x1b9437386eb0dd2 0x44002845d0dba 0x13fc00e8003189e 0x165c00b87310036)) (q (w 0x36c5d740178006 0x5c008801b001e 0x52007c0030b2e 0x1d7455781870092) (w 0x1bb43a687450eb2 0x196439880050e0a 0x1c00884bd0036 0x165c0018c4f001e))) (q (q (w 0x1984427400f8006 0x107c062833d15d6 0x1dfc25b809f10e2 0x240218659030e) (w 0x7c38283e10eb2 0x3c50a8001000e 0x313c008801b000a 0x4400780210006)) (q (w 0xc2cb800f01fa 0x1acc502800a8013 0x12ec2c9805504a2 0x1cf2005c003000e) (w 0x1243a283b90902 0x3e00480050db6 0x8e4068851b03f1 0xe4084807b001a))))))) (q (q (q (q (w 0x27c59783870676 0x1d64047800f022e 0x1bb4000816d000e 0xc004800b0036) (w 0x14376870500a2 0xc627800b0036 0x1d7426e84c4801b 0x313c002874d0da6)) (q (w 0x1d141dc800f8006 0xfdc00280490eb2 0x2c00d800d0dda 0x1ad2005c0030b2e) (w 0x58c53e87450832 0x43828013012a 0x1bb400587350012 0x1c02a82510e62))) (q (q (w 0x360018593189e 0x20405e807d0ca9 0x1acc0068125076a 0x164c0df805504a2) (w 0xc00080070976 0x1d62003c00b0012 0x1d1435a86d30f7a 0x140018c4f14fa)) (q (w 0x1b4c10e8adc801b 0x313c00286b50e9a 0x28543ac875d0006 0x1c005801b0e6a) (w 0x165c0014007800a 0x1e0048587000e 0xc0ab80dd1085 0x1a004c0070002)))) (q (q (w 0xc6c003400b8032 0x4463803f001a 0x24001800705ce 0x242c3400d8016) (w 0x4401880208023 0x1c0ab800b001a 0x161a005c0030002 0xc00081570062)) (q (w 0x3a000c0070012 0x1435a8759008a 0x6439a80010036 0x165c003800b07ee) (w 0x185990006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h55 h59 h61 h62 h67 h69 h95 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2573631 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1153 u31 31) u55 55),(R u98 Z2158 98),Z3613⟩,⟨(R (R Z510 u66 66) u73 73),Z1341,Z2333,Z3847⟩,⟨Z719,Z1514,(R u61 Z2709 61),Z4046⟩,⟨Z917,(R (R (R Z1904 u69 69) u97 97) u103 103),(R u63 (R u61 Z3135 61) 63),Z917⟩⟩,⟨⟨(R u67 Z174 67),Z1199,Z2223,Z3670⟩,⟨Z548,Z1394,Z2435,Z3900⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1631 u31 31) u64 64),(R (R Z2805 u114 114) u126 126),Z4074⟩,⟨(R u67 Z963 67),(R u98 Z1949 98),Z3321,(R u67 Z963 67)⟩⟩,⟨⟨Z308,Z1228,Z2255,Z3745⟩,⟨Z616,Z1426,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3929⟩,⟨Z792,(R u39 Z1763 39),Z2932,Z4137⟩,⟨Z1021,Z2052,Z3460,Z1021⟩⟩,⟨⟨Z402,(R u18 Z1293 18),(R u61 Z2284 61),Z3792⟩,⟨(R (R Z666 u69 69) u73 73),(R u61 Z1465 61),Z2655,Z3966⟩,⟨Z814,(R u98 Z1827 98),Z2995,Z814⟩,⟨(R u18 Z1089 18),Z2102,Z3521,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R Z1176 u95 95),Z2166,Z3618⟩,⟨Z518,(R (R Z1366 u31 31) u59 59),Z2356,Z3860⟩,⟨Z723,Z1529,(R (R Z2747 u119 119) u125 125),Z4054⟩,⟨(R (R Z938 u3 3) u17 17),(R u34 Z1911 34),(R u63 (R u61 Z3139 61) 63),(R (R Z938 u3 3) u17 17)⟩⟩,⟨⟨Z185,Z1211,Z2230,Z3686⟩,⟨(R u67 Z558 67),Z1399,(R (R Z2460 u47 47) u64 64),Z3908⟩,⟨Z779,(R u128 Z1651 128),(R (R Z2883 u55 55) u64 64),Z4115⟩,⟨(R u18 Z981 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3328,(R u18 Z981 18)⟩⟩,⟨⟨(R u39 Z320 39),Z1235,Z2259,Z3761⟩,⟨Z620,Z1430,(R (R Z2616 u55 55) u59 59),Z3936⟩,⟨Z796,(R u67 Z1782 67),Z2948,Z4154⟩,⟨Z1051,Z2057,Z3467,Z1051⟩⟩,⟨⟨(R u1 Z408 1),(R u18 Z1303 18),(R u61 Z2296 61),Z3800⟩,⟨Z694,Z1479,(R Z2673 u50 50),Z3977⟩,⟨Z818,(R u98 Z1839 98),Z3086,Z818⟩,⟨(R u82 Z1108 82),Z2117,Z3539,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z1181 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3633⟩,⟨Z525,Z1375,Z2364,Z3865⟩,⟨(R (R Z747 u31 31) u47 47),Z1540,(R (R Z2752 u119 119) u125 125),Z4060⟩,⟨(R u67 Z949 67),(R u98 Z1932 98),(R u128 (R u127 Z3296 127) 128),(R u67 Z949 67)⟩⟩,⟨⟨(R u1 Z211 1),Z1215,Z2236,Z3704⟩,⟨Z594,Z1403,(R u128 Z2478 128),Z3914⟩,⟨Z783,(R u34 Z1723 34),(R Z2908 u119 119),(R (R Z4123 u62 62) u126 126)⟩,⟨(R u82 Z998 82),Z2011,Z3339,(R u82 Z998 82)⟩⟩,⟨⟨(R u67 Z343 67),Z1265,Z2266,Z3765⟩,⟨Z632,Z1439,(R (R Z2641 u119 119) u123 123),Z3945⟩,⟨Z806,(R u34 Z1800 34),(R (R Z2961 u123 123) u125 125),Z4160⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2062 u103 103),Z3493,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1322 82),Z2320,Z3826⟩,⟨Z704,(R (R Z1496 u95 95) u125 125),Z2681,Z4030⟩,⟨Z826,Z1852,(R (R Z3094 u59 59) u64 64),Z826⟩,⟨(R u82 Z1115 82),(R u34 Z2131 34),Z3559,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1190,(R Z2218 u111 111),Z3641⟩,⟨Z544,(R (R Z1390 u95 95) u123 123),(R Z2378 u126 126),Z3881⟩,⟨Z751,Z1606,Z2783,Z4068⟩,⟨(R u67 Z953 67),(R u98 Z1942 98),(R u128 (R u127 Z3300 127) 128),(R u67 Z953 67)⟩⟩,⟨⟨Z288,Z1222,Z2250,Z3721⟩,⟨Z611,Z1421,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3919⟩,⟨Z787,(R u98 Z1739 98),(R u61 Z2919 61),Z4129⟩,⟨(R u82 Z1009 82),(R u39 Z2019 39),Z3434,(R u82 Z1009 82)⟩⟩,⟨⟨Z395,(R (R Z1285 u73 73) u81 81),Z2270,Z3784⟩,⟨Z648,Z1447,(R (R Z2646 u119 119) u123 123),Z3957⟩,⟨Z810,(R u34 Z1813 34),Z2969,(R (R Z4164 u62 62) u126 126)⟩,⟨(R u18 Z1077 18),(R Z2089 u33 33),Z3500,(R u18 Z1077 18)⟩⟩,⟨⟨Z472,(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3831⟩,⟨Z714,Z1501,(R Z2696 u114 114),Z4039⟩,⟨(R u82 Z906 82),(R Z1877 u33 33),(R u128 Z3114 128),(R u82 Z906 82)⟩,⟨Z1126,(R u98 Z2151 98),Z3577,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),Z3614⟩,⟨Z512,Z1349,Z2342,Z3848⟩,⟨Z720,(R Z1525 u62 62),Z2733,Z4048⟩,⟨Z922,Z1905,(R u63 (R u61 Z3136 61) 63),Z922⟩⟩,⟨⟨(R u67 Z175 67),Z1200,Z2224,Z3680⟩,⟨(R u67 Z555 67),Z1395,(R (R Z2456 u47 47) u64 64),Z3901⟩,⟨(R (R Z776 u95 95) u111 111),(R u128 Z1645 128),Z2859,Z4075⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),Z3324,(R u18 Z971 18)⟩⟩,⟨⟨(R u39 Z309 39),Z1230,Z2256,Z3756⟩,⟨Z617,Z1427,Z2594,Z3930⟩,⟨Z793,(R (R Z1770 u3 3) u33 33),(R Z2936 u59 59),Z4139⟩,⟨Z1023,Z2053,Z3463,Z1023⟩⟩,⟨⟨Z403,(R u18 Z1297 18),(R u61 Z2286 61),Z3793⟩,⟨(R (R Z669 u69 69) u73 73),(R u61 Z1466 61),Z2656,Z3970⟩,⟨Z815,(R u98 Z1828 98),Z3001,Z815⟩,⟨(R u18 Z1094 18),(R (R Z2112 u73 73) u97 97),Z3524,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z1177 u95 95) u119 119),Z2170,Z3619⟩,⟨Z519,(R (R Z1367 u31 31) u59 59),Z2357,Z3861⟩,⟨Z724,Z1532,(R (R Z2748 u119 119) u125 125),Z4055⟩,⟨(R (R Z940 u3 3) u17 17),(R u34 Z1916 34),(R u63 (R u61 Z3140 61) 63),(R (R Z940 u3 3) u17 17)⟩⟩,⟨⟨(R u1 Z205 1),Z1212,Z2231,Z3688⟩,⟨Z565,Z1400,(R u128 Z2473 128),Z3909⟩,⟨Z780,(R u128 Z1652 128),(R (R Z2884 u55 55) u64 64),Z4118⟩,⟨(R u18 Z983 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3333,(R u18 Z983 18)⟩⟩,⟨⟨(R u67 Z331 67),Z1239,Z2261,Z3762⟩,⟨Z621,Z1432,(R (R Z2619 u55 55) u59 59),Z3938⟩,⟨Z797,(R u67 Z1792 67),Z2958,Z4156⟩,⟨Z1053,(R Z2058 u103 103),Z3488,Z1053⟩⟩,⟨⟨(R u1 Z414 1),(R u18 Z1306 18),(R Z2298 u47 47),Z3813⟩,⟨Z698,Z1481,Z2678,Z3979⟩,⟨Z819,(R u98 Z1840 98),Z3091,Z819⟩,⟨(R u82 Z1109 82),(R u34 Z2122 34),Z3540,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1182,(R (R Z2195 u47 47) u59 59),Z3635⟩,⟨Z528,Z1381,Z2368,Z3866⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1548 u126 126),Z2753,Z4061⟩,⟨Z950,(R u98 Z1936 98),(R u128 (R u127 Z3297 127) 128),Z950⟩⟩,⟨⟨(R u1 Z212 1),Z1216,Z2240,Z3706⟩,⟨Z606,Z1404,(R u128 Z2480 128),Z3916⟩,⟨Z784,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2912,Z4124⟩,⟨(R u82 Z1000 82),(R u39 Z2013 39),Z3341,(R u82 Z1000 82)⟩⟩,⟨⟨Z353,Z1268,Z2267,Z3769⟩,⟨Z633,Z1440,(R (R Z2642 u119 119) u123 123),Z3946⟩,⟨Z807,(R u34 Z1802 34),(R (R Z2964 u123 123) u125 125),(R (R Z4161 u62 62) u126 126)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2064,Z3495,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3828⟩,⟨Z705,(R (R Z1497 u95 95) u125 125),Z2682,(R (R Z4033 u62 62) u126 126)⟩,⟨Z829,(R u39 Z1854 39),(R (R Z3096 u59 59) u64 64),Z829⟩,⟨(R u82 Z1119 82),(R u34 Z2134 34),Z3560,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z1191,(R (R Z2219 u111 111) u123 123),Z3644⟩,⟨Z545,(R Z1391 u123 123),(R Z2379 u126 126),Z3895⟩,⟨(R Z771 u95 95),(R (R Z1628 u31 31) u64 64),Z2789,Z4069⟩,⟨(R u67 Z960 67),(R u98 Z1943 98),(R u128 (R Z3316 u126 126) 128),(R u67 Z960 67)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1224,Z2252,Z3722⟩,⟨Z612,Z1423,Z2525,Z3923⟩,⟨Z789,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2922,Z4131⟩,⟨(R u82 Z1010 82),(R u39 Z2020 39),Z3437,(R u82 Z1010 82)⟩⟩,⟨⟨Z399,(R (R Z1286 u73 73) u81 81),Z2275,Z3787⟩,⟨Z654,(R u61 Z1454 61),Z2647,(R (R Z3960 u62 62) u126 126)⟩,⟨Z811,(R u34 Z1814 34),Z2981,(R (R Z4166 u62 62) u126 126)⟩,⟨(R u18 Z1081 18),Z2091,Z3505,(R u18 Z1081 18)⟩⟩,⟨⟨Z497,(R u82 Z1331 82),Z2329,Z3832⟩,⟨Z715,Z1502,(R Z2697 u114 114),Z4041⟩,⟨(R u82 Z907 82),Z1886,(R u128 Z3115 128),(R u82 Z907 82)⟩,⟨Z1129,(R u98 Z2152 98),Z3578,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R Z1155 u31 31) u55 55),(R u98 Z2161 98),Z3616⟩,⟨Z513,(R (R Z1363 u31 31) u59 59),Z2344,Z3854⟩,⟨Z721,Z1527,Z2736,(R (R Z4049 u62 62) u126 126)⟩,⟨Z926,(R u34 Z1906 34),(R u63 (R u61 Z3137 61) 63),Z926⟩⟩,⟨⟨(R u67 Z176 67),Z1202,Z2228,Z3683⟩,⟨(R u67 Z556 67),Z1397,(R (R Z2458 u47 47) u64 64),Z3902⟩,⟨Z777,(R u128 Z1648 128),(R (R Z2880 u55 55) u64 64),Z4077⟩,⟨(R u18 Z972 18),Z1955,Z3325,(R u18 Z972 18)⟩⟩,⟨⟨(R u39 Z310 39),Z1231,Z2257,Z3758⟩,⟨Z618,Z1428,Z2604,Z3931⟩,⟨Z794,Z1780,Z2946,(R (R Z4140 u62 62) u126 126)⟩,⟨Z1027,Z2055,Z3464,Z1027⟩⟩,⟨⟨Z404,(R u18 Z1299 18),(R u61 Z2293 61),Z3794⟩,⟨(R (R Z670 u69 69) u73 73),(R u61 Z1467 61),(R Z2670 u50 50),Z3972⟩,⟨Z816,(R u98 Z1836 98),(R (R Z3017 u114 114) u126 126),Z816⟩,⟨(R u82 Z1103 82),(R (R Z2114 u73 73) u97 97),Z3536,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R Z1179 u95 95) u119 119),Z2179,Z3620⟩,⟨Z522,Z1369,Z2359,Z3863⟩,⟨Z735,Z1534,(R (R Z2750 u119 119) u125 125),Z4056⟩,⟨(R (R Z941 u3 3) u17 17),(R u34 Z1917 34),(R (R u61 Z3149 61) u62 62),(R (R Z941 u3 3) u17 17)⟩⟩,⟨⟨(R u1 Z206 1),Z1213,Z2233,Z3697⟩,⟨Z588,Z1401,(R u128 Z2475 128),Z3912⟩,⟨Z781,(R Z1653 u95 95),(R u128 Z2900 128),Z4120⟩,⟨(R u18 Z985 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3335,(R u18 Z985 18)⟩⟩,⟨⟨(R u67 Z332 67),(R Z1260 u17 17),Z2262,Z3763⟩,⟨Z622,Z1436,(R (R Z2620 u55 55) u59 59),(R (R Z3939 u62 62) u126 126)⟩,⟨Z804,(R (R Z1793 u97 97) u103 103),(R (R Z2959 u123 123) u125 125),(R (R Z4157 u62 62) u126 126)⟩,⟨Z1058,(R Z2059 u103 103),Z3489,Z1058⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1316 82),Z2307,Z3817⟩,⟨Z700,Z1490,Z2679,(R (R Z3980 u62 62) u126 126)⟩,⟨Z820,(R u98 Z1841 98),(R (R Z3092 u59 59) u64 64),Z820⟩,⟨(R u82 Z1113 82),(R u34 Z2125 34),Z3542,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1184,(R (R Z2196 u47 47) u59 59),Z3637⟩,⟨Z531,(R Z1388 u95 95),Z2370,Z3868⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1551 u126 126),(R (R Z2778 u50 50) u62 62),Z4063⟩,⟨(R u67 Z951 67),(R u98 Z1937 98),(R u128 (R u127 Z3298 127) 128),(R u67 Z951 67)⟩⟩,⟨⟨(R u1 Z213 1),Z1217,Z2241,Z3716⟩,⟨Z607,Z1407,(R Z2483 u111 111),(R (R Z3917 u62 62) u126 126)⟩,⟨Z785,(R u98 Z1735 98),(R u61 Z2917 61),Z4127⟩,⟨(R u82 Z1007 82),(R u39 Z2014 39),Z3359,(R u82 Z1007 82)⟩⟩,⟨⟨Z378,Z1274,Z2268,Z3773⟩,⟨Z643,Z1442,(R Z2644 u123 123),Z3952⟩,⟨Z808,(R u34 Z1803 34),Z2965,Z4162⟩,⟨(R (R Z1074 u69 69) u81 81),Z2067,Z3496,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R u1 Z426 1),(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3829⟩,⟨Z707,(R (R Z1499 u95 95) u125 125),(R Z2694 u114 114),Z4034⟩,⟨(R u18 Z890 18),(R u39 Z1866 39),(R u128 Z3108 128),(R u18 Z890 18)⟩,⟨(R u82 Z1120 82),(R u98 Z2145 98),Z3572,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1192,(R (R Z2221 u111 111) u123 123),Z3661⟩,⟨(R u67 Z546 67),(R (R Z1392 u95 95) u123 123),(R Z2380 u126 126),Z3896⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1629 u31 31) u64 64),(R (R Z2800 u114 114) u126 126),Z4070⟩,⟨Z961,(R u98 Z1944 98),Z3317,Z961⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1225,Z2253,Z3724⟩,⟨Z613,Z1424,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3924⟩,⟨Z790,Z1746,(R u61 Z2930 61),(R (R Z4132 u62 62) u126 126)⟩,⟨(R u82 Z1011 82),(R u39 Z2021 39),Z3445,(R u82 Z1011 82)⟩⟩,⟨⟨Z400,Z1288,Z2276,Z3789⟩,⟨Z660,(R u61 Z1456 61),Z2652,Z3964⟩,⟨Z812,(R u34 Z1815 34),(R (R Z2990 u50 50) u62 62),(R (R Z4167 u62 62) u126 126)⟩,⟨(R u18 Z1083 18),Z2093,Z3506,(R u18 Z1083 18)⟩⟩,⟨⟨Z498,(R u82 Z1332 82),Z2330,Z3835⟩,⟨Z716,Z1503,(R Z2699 u114 114),Z4044⟩,⟨(R u82 Z910 82),(R (R (R Z1900 u69 69) u97 97) u103 103),Z3117,(R u82 Z910 82)⟩,⟨Z1135,(R u98 Z2154 98),Z3579,Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1156,(R u98 Z2163 98),Z3617⟩,⟨Z515,(R (R Z1364 u31 31) u59 59),(R Z2354 u62 62),Z3858⟩,⟨Z722,Z1528,Z2745,Z4050⟩,⟨Z935,(R u34 Z1910 34),(R u63 (R u61 Z3138 61) 63),Z935⟩⟩,⟨⟨Z184,Z1210,Z2229,Z3684⟩,⟨Z557,Z1398,(R (R Z2459 u47 47) u64 64),Z3903⟩,⟨Z778,(R u128 Z1650 128),(R (R Z2881 u55 55) u64 64),(R (R Z4078 u62 62) u126 126)⟩,⟨(R u18 Z973 18),(R u39 Z1971 39),Z3327,(R u18 Z973 18)⟩⟩,⟨⟨(R u39 Z315 39),Z1234,Z2258,Z3760⟩,⟨Z619,Z1429,(R (R Z2615 u55 55) u59 59),Z3934⟩,⟨Z795,(R u67 Z1781 67),Z2947,Z4153⟩,⟨(R Z1048 u17 17),Z2056,Z3465,(R Z1048 u17 17)⟩⟩,⟨⟨Z405,(R u18 Z1302 18),(R u61 Z2295 61),Z3799⟩,⟨Z671,Z1478,(R Z2671 u50 50),Z3975⟩,⟨Z817,(R u98 Z1837 98),Z3071,Z817⟩,⟨(R u82 Z1107 82),(R (R Z2115 u73 73) u97 97),Z3538,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z1180 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3632⟩,⟨Z524,Z1370,Z2362,Z3864⟩,⟨(R Z745 u31 31),Z1538,(R Z2751 u125 125),Z4059⟩,⟨Z948,(R u34 Z1922 34),(R u128 (R u127 Z3295 127) 128),Z948⟩⟩,⟨⟨(R u1 Z207 1),Z1214,Z2235,Z3703⟩,⟨Z590,Z1402,(R u128 Z2477 128),Z3913⟩,⟨Z782,(R u34 Z1720 34),(R u128 Z2903 128),Z4122⟩,⟨(R u82 Z997 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3337,(R u82 Z997 82)⟩⟩,⟨⟨Z334,Z1262,Z2265,Z3764⟩,⟨Z630,Z1437,Z2624,Z3940⟩,⟨Z805,Z1799,(R (R Z2960 u123 123) u125 125),Z4158⟩,⟨Z1064,(R Z2061 u103 103),Z3491,Z1064⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1319 82),Z2309,Z3823⟩,⟨Z703,(R (R Z1495 u95 95) u125 125),Z2680,Z4019⟩,⟨Z821,Z1850,(R (R Z3093 u59 59) u64 64),Z821⟩,⟨(R u82 Z1114 82),(R u34 Z2128 34),Z3543,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1187,(R (R Z2217 u111 111) u123 123),Z3639⟩,⟨(R u67 Z543 67),(R (R Z1389 u95 95) u123 123),(R Z2376 u126 126),Z3875⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1552 u126 126),Z2782,(R (R Z4064 u62 62) u126 126)⟩,⟨Z952,(R u98 Z1938 98),(R u128 (R u127 Z3299 127) 128),Z952⟩⟩,⟨⟨Z287,Z1218,Z2242,Z3719⟩,⟨Z610,Z1413,Z2488,Z3918⟩,⟨Z786,(R u98 Z1736 98),(R u61 Z2918 61),Z4128⟩,⟨(R u82 Z1008 82),(R u39 Z2016 39),Z3395,(R u82 Z1008 82)⟩⟩,⟨⟨Z392,(R (R Z1282 u73 73) u81 81),Z2269,Z3774⟩,⟨Z647,Z1446,(R (R Z2645 u119 119) u123 123),Z3956⟩,⟨Z809,(R u34 Z1811 34),Z2968,Z4163⟩,⟨Z1076,Z2068,Z3498,Z1076⟩⟩,⟨⟨Z471,(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),Z3830⟩,⟨Z710,Z1500,(R Z2695 u114 114),Z4035⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u39 Z1867 39),(R u128 Z3110 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1121 82),(R u98 Z2148 98),Z3575,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z1197,(R (R Z2222 u111 111) u123 123),Z3665⟩,⟨(R u67 Z547 67),(R (R Z1393 u95 95) u123 123),(R Z2381 u126 126),Z3897⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1630 u31 31) u64 64),(R (R Z2801 u114 114) u126 126),Z4073⟩,⟨(R u67 Z962 67),(R u98 Z1948 98),Z3318,(R u67 Z962 67)⟩⟩,⟨⟨Z300,Z1227,Z2254,Z3733⟩,⟨Z615,Z1425,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3925⟩,⟨Z791,(R u39 Z1751 39),(R u61 Z2931 61),Z4135⟩,⟨(R u82 Z1012 82),Z2031,Z3458,(R u82 Z1012 82)⟩⟩,⟨⟨Z401,(R u18 Z1290 18),(R u61 Z2282 61),Z3791⟩,⟨(R (R Z665 u69 69) u73 73),(R u61 Z1457 61),Z2653,Z3965⟩,⟨Z813,(R u98 Z1826 98),Z2994,Z813⟩,⟨(R u18 Z1087 18),Z2096,Z3517,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u82 Z1334 82),Z2331,Z3842⟩,⟨Z718,Z1512,Z2700,Z4045⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z1901 u69 69) u97 97) u103 103),(R Z3121 u123 123),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),Z3602,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
