import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1872195 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15638012103) (lf 10469687324) (lf 9518817198302440800262)) (node (lf 1253401) (lf 1585320401323098144) (lf 126456722931776) (lf 1253401)) (node (lf 129204361715851) (lf 16980549845) (lf 129204361715851) (lf 129204361715851)) (node (lf 12416639129) (lf 3506535) (lf 12416639129) (lf 12416639129))) (node (node (lf 13355901063) (lf 1504245711217672206) (lf 13087653934) (lf 13355901063)) (node (lf 837755303000948874) (lf 127558852821158) (lf 15705071722) (lf 837755303000948874)) (node (lf 1450033) (lf 3227907) (lf 1450033) (lf 1450033)) (node (lf 35738222026781) (lf 3506553) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 43431850270727) (lf 14832804051) (lf 12214452278) (lf 43431850270727)) (node (lf 53328528777241) (lf 129758144315562) (lf 15704342614) (lf 53328528777241)) (node (lf 133603213631667) (lf 3309875) (lf 133603213631667) (lf 133603213631667)) (node (lf 483383) (lf 9664413712) (lf 483383) (lf 483383))) (node (node (lf 12013756563) (lf 136354006204616) (lf 12482986042) (lf 12013756563)) (node (lf 417827) (lf 1666395641519816786) (lf 133056611369066) (lf 417827)) (node (lf 3825655831) (lf 3391835) (lf 3825655831) (lf 3825655831)) (node (lf 1663171) (lf 10201251864) (lf 1663171) (lf 1663171)))) (node (node (node (lf 1204363) (lf 15638012041) (lf 128653330300956) (lf 1204363)) (node (lf 7969822190145161576596) (lf 133606435250403) (lf 136352327729216) (lf 7969822190145161576596)) (node (lf 128654538793098) (lf 136905574121688) (lf 128654538793098) (lf 128654538793098)) (node (lf 12953526425) (lf 3506539) (lf 12953526425) (lf 12953526425))) (node (node (lf 1138699) (lf 7583948873) (lf 11677728814) (lf 1138699)) (node (lf 8117414157133615939732) (lf 136905372803303) (lf 16644595832) (lf 8117414157133615939732)) (node (lf 132503030849681) (lf 3482023) (lf 132503030849681) (lf 132503030849681)) (node (lf 12953559227) (lf 3416479) (lf 12953559227) (lf 12953559227))) (node (node (lf 11745222791) (lf 14832803989) (lf 12214640694) (lf 11745222791)) (node (lf 53328528744465) (lf 139104396091627) (lf 786522) (lf 53328528744465)) (node (lf 1548467) (lf 3178821) (lf 1548467) (lf 1548467)) (node (lf 11806208974138999439392) (lf 131951059927056) (lf 11806208974138999439392) (lf 11806208974138999439392))) (node (node (lf 15944596496403) (lf 1558296054712647754) (lf 128655343566906) (lf 15944596496403)) (node (lf 100617059360903) (lf 134156727894194) (lf 100617059360903) (lf 100617059360903)) (node (lf 101717107859607) (lf 3539291) (lf 101717107859607) (lf 101717107859607)) (node (lf 1646787) (lf 128653061865496) (lf 1646787) (lf 1646787)))) (node (node (node (lf 1105927) (lf 50033081278475) (lf 12214255651) (lf 1105927)) (node (lf 50029725442067) (lf 827491) (lf 704579) (lf 50029725442067)) (node (lf 97318524510375) (lf 2072701) (lf 97318524510375) (lf 97318524510375)) (node (lf 1531963) (lf 3359091) (lf 1531963) (lf 1531963))) (node (node (lf 11476770955) (lf 7584096273) (lf 131953073193006) (lf 11476770955)) (node (lf 1319063) (lf 136355549880520) (lf 786510) (lf 1319063)) (node (lf 1466419) (lf 3522841) (lf 1466419) (lf 1466419)) (node (lf 16980091067) (lf 95667175669776) (lf 16980091067) (lf 16980091067))) (node (node (lf 1204243) (lf 1540278906820018198) (lf 133053121708086) (lf 1204243)) (node (lf 10805813393) (lf 138554573168844) (lf 16912449626) (lf 10805813393)) (node (lf 2007225) (lf 3457359) (lf 2007225) (lf 2007225)) (node (lf 106115489988768) (lf 85772107743256) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 47830433718279) (lf 1810525) (lf 138550948364346) (lf 47830433718279)) (node (lf 126455515504774) (lf 2007157) (lf 126455515504774) (lf 126455515504774)) (node (lf 101167352135830) (lf 3440993) (lf 101167352135830) (lf 101167352135830)) (node (lf 116561924391106) (lf 10469269532) (lf 116561924391106) (lf 116561924391106)))) (node (node (node (lf 10134610055) (lf 14832738507) (lf 100067235512366) (lf 10134610055)) (node (lf 10537361547) (lf 1612345848116068390) (lf 1597536) (lf 10537361547)) (node (lf 96768768688294) (lf 139104597409980) (lf 96768768688294) (lf 96768768688294)) (node (lf 103366643826842) (lf 3252619) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 13624369291) (lf 50033618214931) (lf 102266795671606) (lf 13624369291)) (node (lf 1269903) (lf 1630361895557480490) (lf 16912449614) (lf 1269903)) (node (lf 16308953267) (lf 3178789) (lf 16308953267) (lf 16308953267)) (node (lf 139101174472861) (lf 9664225296) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 12013707411) (lf 66526426882073) (lf 12482797626) (lf 12013707411)) (node (lf 12953329809) (lf 16175136944) (lf 16241279072) (lf 12953329809)) (node (lf 1098981675520901268) (lf 3424599) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 614467) (lf 105563317338136) (lf 614467) (lf 614467))) (node (node (lf 12282175639) (lf 68725718605853) (lf 12885606464) (lf 12282175639)) (node (lf 1400875) (lf 68727597867093) (lf 1400875) (lf 1400875)) (node (lf 66524816023607) (lf 3162467) (lf 66524816023607) (lf 66524816023607)) (node (lf 47834057990151) (lf 105563585773596) (lf 47834057990151) (lf 47834057990151))))) (node (node (node (node (lf 1138823) (lf 13490512009) (lf 10469720092) (lf 1138823)) (node (lf 48929945346069) (lf 1859683) (lf 128655746220096) (lf 48929945346069)) (node (lf 129205167022219) (lf 2039929) (lf 129205167022219) (lf 129205167022219)) (node (lf 16711622839) (lf 3359083) (lf 16711622839) (lf 16711622839))) (node (node (lf 13356032135) (lf 6510207053) (lf 11677581358) (lf 13356032135)) (node (lf 1286173) (lf 127008761233574) (lf 16107044931) (lf 1286173)) (node (lf 35737416572945) (lf 3260675) (lf 35737416572945) (lf 35737416572945)) (node (lf 68723839311931) (lf 3187075) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 96216999387271) (lf 16443416787) (lf 12214517814) (lf 96216999387271)) (node (lf 53328528777233) (lf 129207784521898) (lf 16107044950) (lf 53328528777233)) (node (lf 133602945163411) (lf 3350935) (lf 133602945163411) (lf 133602945163411)) (node (lf 483375) (lf 9664462864) (lf 483375) (lf 483375))) (node (node (lf 14161240211) (lf 119311240331416) (lf 12483035194) (lf 14161240211)) (node (lf 811043) (lf 1666395641519685682) (lf 138554706460786) (lf 811043)) (node (lf 3691405335) (lf 3440987) (lf 3691405335) (lf 3691405335)) (node (lf 1728707) (lf 10201284632) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1597579) (lf 1663051) (lf 133051376877596) (lf 1597579)) (node (lf 7969822186296669536392) (lf 128658297348290) (lf 138551351017536) (lf 7969822186296669536392)) (node (lf 128655344099466) (lf 136905574121656) (lf 128655344099466) (lf 128655344099466)) (node (lf 16711688377) (lf 3539307) (lf 16711688377) (lf 16711688377))) (node (node (lf 2885804043) (lf 7584096335) (lf 11677769774) (lf 2885804043)) (node (lf 10805797015) (lf 132506789404873) (lf 16912449603) (lf 10805797015)) (node (lf 132504104607889) (lf 3514795) (lf 132504104607889) (lf 132504104607889)) (node (lf 106115557187741) (lf 3383707) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 792713258540826760) (lf 1540279456911474758) (lf 126456051843126) (lf 792713258540826760)) (node (lf 53330676293657) (lf 132507057873101) (lf 15435874394) (lf 53330676293657)) (node (lf 1466517) (lf 3342661) (lf 1466517) (lf 1466517)) (node (lf 106115557105825) (lf 133050571571216) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 954848893111279762) (lf 1558296054712647706) (lf 131953878499386) (lf 954848893111279762)) (node (lf 127005875364007) (lf 134156727763122) (lf 127005875364007) (lf 127005875364007)) (node (lf 100617327796375) (lf 3318163) (lf 100617327796375) (lf 100617327796375)) (node (lf 1679561) (lf 131951596797976) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1543626759) (lf 99740291179273090748661770) (lf 12482723875) (lf 1543626759)) (node (lf 50029725442059) (lf 1892455) (lf 1597526) (lf 50029725442059)) (node (lf 97318524510351) (lf 1711436585663037532) (lf 97318524510351) (lf 97318524510351)) (node (lf 103916399583387) (lf 3391859) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 10403045515) (lf 1728595) (lf 133052584837166) (lf 10403045515)) (node (lf 1319055) (lf 1925227) (lf 16107044942) (lf 1319055)) (node (lf 11289668611578869858322) (lf 3244315) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 139100906021021) (lf 100065222246416) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 1812127763) (lf 1777753) (lf 136351656640566) (lf 1812127763)) (node (lf 12953329821) (lf 132507057856689) (lf 15435874400) (lf 12953329821)) (node (lf 1548437) (lf 3490127) (lf 1548437) (lf 1548437)) (node (lf 106115221553312) (lf 95667712540696) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 47832447000599) (lf 53332555817045) (lf 12885450816) (lf 47832447000599)) (node (lf 126456052375686) (lf 68727597867123) (lf 126456052375686) (lf 126456052375686)) (node (lf 101167352037526) (lf 3490145) (lf 101167352037526) (lf 101167352037526)) (node (lf 1630279) (lf 95667980976156) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11208351879) (lf 15906480331) (lf 102266258800686) (lf 11208351879)) (node (lf 12550643867) (lf 1612345298024710182) (lf 1597541) (lf 12550643867)) (node (lf 96768768688270) (lf 139104597278908) (lf 96768768688270) (lf 96768768688270)) (node (lf 103366643761306) (lf 3375481) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 13624500363) (lf 133055135768770) (lf 105565330604086) (lf 13624500363)) (node (lf 87971266216078) (lf 130307900334251) (lf 737366) (lf 87971266216078)) (node (lf 12550824083) (lf 3162411) (lf 12550824083) (lf 12550824083)) (node (lf 532539) (lf 13087408144) (lf 532539) (lf 532539))) (node (node (lf 10403111059) (lf 66526963769369) (lf 13087752250) (lf 10403111059)) (node (lf 864779649611399312) (lf 132506990739632) (lf 16643981408) (lf 864779649611399312)) (node (lf 1499191) (lf 3473751) (lf 1499191) (lf 1499191)) (node (lf 680003) (lf 10201096216) (lf 680003) (lf 680003))) (node (node (lf 12282159251) (lf 68725987057693) (lf 12885639232) (lf 12282159251)) (node (lf 90067113590792198824411146) (lf 16712114419) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66524279136281) (lf 3359079) (lf 66524279136281) (lf 66524279136281)) (node (lf 109964519030918) (lf 10469531676) (lf 109964519030918) (lf 109964519030918))))) (node (node (node (node (lf 1204359) (lf 15638143177) (lf 10469769244) (lf 1204359)) (node (lf 84628054252200188107210760) (lf 63229100089443) (lf 131954281152576) (lf 84628054252200188107210760)) (node (lf 102266259726474) (lf 1693419988130136120) (lf 102266259726474) (lf 102266259726474)) (node (lf 106115288719513) (lf 3391851) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 109960827576454) (lf 7583948877) (lf 11677646894) (lf 109960827576454)) (node (lf 33537319477275) (lf 1908841) (lf 16107724912) (lf 33537319477275)) (node (lf 106114751783057) (lf 3293443) (lf 106114751783057) (lf 106114751783057)) (node (lf 68723570860061) (lf 3375485) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 11745239183) (lf 14832836821) (lf 12214550582) (lf 11745239183)) (node (lf 53330676293661) (lf 1941613) (lf 16643981398) (lf 53330676293661)) (node (lf 133603213598867) (lf 3522881) (lf 133603213598867) (lf 133603213598867)) (node (lf 450607) (lf 126453501706256) (lf 450607) (lf 450607))) (node (node (lf 14161436819) (lf 136354006204568) (lf 12483076154) (lf 14161436819)) (node (lf 1315106069726691362) (lf 1666395090623021106) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 3691307031) (lf 3473755) (lf 3691307031) (lf 3691307031)) (node (lf 1859779) (lf 10201333784) (lf 1859779) (lf 1859779)))) (node (node (node (lf 1597587) (lf 50033081294923) (lf 138548935098396) (lf 1597587)) (node (lf 7969822190145161576584) (lf 133056343859394) (lf 639043) (lf 7969822190145161576584)) (node (lf 7315234859) (lf 136905573990584) (lf 7315234859) (lf 7315234859)) (node (lf 16711622809) (lf 3285391) (lf 16711622809) (lf 16711622809))) (node (node (lf 2885902347) (lf 6510206993) (lf 126455514972206) (lf 2885902347)) (node (lf 10805797007) (lf 131957033582792) (lf 704590) (lf 10805797007)) (node (lf 131953275027600) (lf 3547567) (lf 131953275027600) (lf 131953275027600)) (node (lf 139101174472891) (lf 83572547584016) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 792721505079378060) (lf 1540279456911474710) (lf 128655075131446) (lf 792721505079378060)) (node (lf 53330676293649) (lf 131957302051020) (lf 16107044954) (lf 53330676293649)) (node (lf 2007219) (lf 3342667) (lf 2007219) (lf 2007219)) (node (lf 106115490054320) (lf 136349106503696) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 1237015) (lf 1558296054712582170) (lf 133053390143546) (lf 1237015)) (node (lf 127005338427527) (lf 1099011914909499570) (lf 127005338427527) (lf 127005338427527)) (node (lf 828762948696850582) (lf 3375457) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1745097) (lf 136349643374616) (lf 1745097) (lf 1745097)))) (node (node (node (lf 4764917767) (lf 112163810721930) (lf 12885426211) (lf 4764917767)) (node (lf 10404224881745549475850) (lf 1612345848116297798) (lf 1597530) (lf 10404224881745549475850)) (node (lf 97318524477583) (lf 1711436585662906428) (lf 97318524477583) (lf 97318524477583)) (node (lf 102816351084699) (lf 3424627) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 11476787339) (lf 50033618231379) (lf 136351119769646) (lf 11476787339)) (node (lf 10403111055) (lf 1630362445917470794) (lf 16241279054) (lf 10403111055)) (node (lf 12550856883) (lf 3326235) (lf 12550856883) (lf 12550856883)) (node (lf 12953559197) (lf 102264245534736) (lf 12953559197) (lf 12953559197))) (node (node (lf 3422740499) (lf 66526963769431) (lf 138550679928886) (lf 3422740499)) (node (lf 10805780625) (lf 16175169768) (lf 15704342624) (lf 10805780625)) (node (lf 2007229) (lf 3359063) (lf 2007229) (lf 2007229)) (node (lf 1597507) (lf 100065759117336) (lf 1597507) (lf 1597507))) (node (node (lf 10268893331) (lf 68725987057755) (lf 13087801408) (lf 10268893331)) (node (lf 3825541159) (lf 66528306159701) (lf 3825541159) (lf 3825541159)) (node (lf 100617260679318) (lf 3514795) (lf 100617260679318) (lf 100617260679318)) (node (lf 47834058006599) (lf 100066027552796) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 13355835527) (lf 15906611405) (lf 105564793733166) (lf 13355835527)) (node (lf 12550627475) (lf 128108608643239) (lf 15436636262) (lf 12550627475)) (node (lf 96768768655502) (lf 139104060407996) (lf 96768768655502) (lf 96768768655502)) (node (lf 102816283967642) (lf 3424633) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 112160656171146) (lf 116562394103954) (lf 12214362166) (lf 112160656171146)) (node (lf 1318945) (lf 129758144512202) (lf 786518) (lf 1318945)) (node (lf 16308986035) (lf 3162419) (lf 16308986035) (lf 16308986035)) (node (lf 532535) (lf 9664315408) (lf 532535) (lf 532535))) (node (node (lf 12013723795) (lf 136903762026649) (lf 12482887738) (lf 12013723795)) (node (lf 319523) (lf 1990771) (lf 16912449632) (lf 319523)) (node (lf 3825655859) (lf 3490135) (lf 3825655859) (lf 3825655859)) (node (lf 811075) (lf 13087473688) (lf 811075) (lf 811075))) (node (node (lf 12282159239) (lf 121510263619740) (lf 12885688384) (lf 12282159239)) (node (lf 102816082649227) (lf 16980549875) (lf 102816082649227) (lf 102816082649227)) (node (lf 66524816023577) (lf 3408231) (lf 66524816023577) (lf 66524816023577)) (node (lf 4899528713) (lf 13087506460) (lf 4899528713) (lf 4899528713))))) (node (node (node (node (lf 1597575) (lf 14564270217) (lf 126454307012636) (lf 1597575)) (node (lf 6789122479188201341064) (lf 106994141352965631956762658) (lf 133053792796736) (lf 6789122479188201341064)) (node (lf 128655344124075) (lf 1693419987324829752) (lf 128655344124075) (lf 128655344124075)) (node (lf 136902151184567) (lf 3457387) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 109961364447366) (lf 6510207049) (lf 11677679662) (lf 109961364447366)) (node (lf 85837127663781805736280084) (lf 66528037642343) (lf 16241942642) (lf 85837127663781805736280084)) (node (lf 132504104607919) (lf 3326211) (lf 132504104607919) (lf 132504104607919)) (node (lf 68723839311901) (lf 3391869) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 11745222795) (lf 16443482325) (lf 12214599734) (lf 11745222795)) (node (lf 35736342700049) (lf 68727060930667) (lf 16912449622) (lf 35736342700049)) (node (lf 1515699) (lf 3547567) (lf 1515699) (lf 1515699)) (node (lf 1581121) (lf 128652524994576) (lf 1581121) (lf 1581121))) (node (node (lf 7748434236364146507923) (lf 136354006106264) (lf 126456320278586) (lf 7748434236364146507923)) (node (lf 1368103) (lf 134156727894226) (lf 1368103) (lf 1368103)) (node (lf 101717107957927) (lf 3490139) (lf 101717107957927) (lf 101717107957927)) (node (lf 11953940565911115726914) (lf 126454038577176) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 106662426919046) (lf 58829979639883) (lf 11677319203) (lf 106662426919046)) (node (lf 1269787) (lf 133056612294850) (lf 1597518) (lf 1269787)) (node (lf 1433647) (lf 136904768684216) (lf 1433647) (lf 1433647)) (node (lf 136902151184537) (lf 3482023) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 5033385995) (lf 7583948817) (lf 128654538260526) (lf 5033385995)) (node (lf 1319067) (lf 136355080093896) (lf 737358) (lf 1319067)) (node (lf 131954281685136) (lf 3383707) (lf 131954281685136) (lf 131954281685136)) (node (lf 12685107357) (lf 85771570872336) (lf 12685107357) (lf 12685107357))) (node (node (lf 792721505079378056) (lf 1540279456911376406) (lf 131953610063926) (lf 792721505079378056)) (node (lf 10805813401) (lf 138554371817676) (lf 16241279066) (lf 10805813401)) (node (lf 1548473) (lf 3408207) (lf 1548473) (lf 1548473)) (node (lf 106115490054304) (lf 138548129792016) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 47830433718291) (lf 1558295504352788506) (lf 136351925076026) (lf 47830433718291)) (node (lf 127005875298439) (lf 133605831098546) (lf 127005875298439) (lf 127005875298439)) (node (lf 101167352135846) (lf 3408225) (lf 101167352135846) (lf 101167352135846)) (node (lf 1745101) (lf 138548666662936) (lf 1745101) (lf 1745101)))) (node (node (node (lf 11208302727) (lf 630859) (lf 1597475) (lf 11208302727)) (node (lf 10537361555) (lf 1612345848116297766) (lf 786499) (lf 10537361555)) (node (lf 96218744414351) (lf 1711436585126035516) (lf 96218744414351) (lf 96218744414351)) (node (lf 103366643826858) (lf 3506547) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 11476885643) (lf 63228026216531) (lf 138550143057966) (lf 11476885643)) (node (lf 1269911) (lf 1630362445917274154) (lf 16643981390) (lf 1269911)) (node (lf 12282388627) (lf 3522845) (lf 12282388627) (lf 12282388627)) (node (lf 16980123837) (lf 105562780467216) (lf 16980123837) (lf 16980123837))) (node (node (lf 10403094675) (lf 53332287348761) (lf 105565599039546) (lf 10403094675)) (node (lf 12953329817) (lf 16175169712) (lf 16107044960) (lf 12953329817)) (node (lf 2007189) (lf 3408215) (lf 2007189) (lf 2007189)) (node (lf 581699) (lf 102264782405656) (lf 581699) (lf 581699))) (node (node (lf 10268893319) (lf 53332555816989) (lf 12885540928) (lf 10268893319)) (node (lf 7046897705) (lf 68727329415253) (lf 7046897705) (lf 7046897705)) (node (lf 1515577) (lf 3539297) (lf 1515577) (lf 1515577)) (node (lf 56630687948871) (lf 102265050841116) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 11208417415) (lf 5302214727) (lf 11677491246) (lf 11208417415)) (node (lf 12550627467) (lf 127558852821190) (lf 15704342595) (lf 12550627467)) (node (lf 96218677297294) (lf 3162371) (lf 96218677297294) (lf 96218677297294)) (node (lf 1548349) (lf 3449251) (lf 1548349) (lf 1548349))) (node (node (lf 1171471) (lf 14564368595) (lf 13087719478) (lf 1171471)) (node (lf 35736342732825) (lf 129758144512170) (lf 15435874390) (lf 35736342732825)) (node (lf 102816619585683) (lf 3277107) (lf 102816619585683) (lf 102816619585683)) (node (lf 532527) (lf 9664380944) (lf 532527) (lf 532527))) (node (node (lf 14161207443) (lf 136903761928345) (lf 12482953274) (lf 14161207443)) (node (lf 352291) (lf 64329148555347) (lf 128658296356966) (lf 352291)) (node (lf 31339772796951) (lf 3359067) (lf 31339772796951) (lf 31339772796951)) (node (lf 1630403) (lf 10201186328) (lf 1630403) (lf 1630403))) (node (node (lf 819738705199775878) (lf 6510321753) (lf 12885729344) (lf 819738705199775878)) (node (lf 129205167055019) (lf 16980582645) (lf 129205167055019) (lf 129205167055019)) (node (lf 12953526455) (lf 3457383) (lf 12953526455) (lf 12953526455)) (node (lf 14564270279) (lf 10469621788) (lf 14564270279) (lf 14564270279))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd121bdc3ab06f5 0xe7c1ce432d865a 0x6fc0de8418868b 0x139e1cf837089cb) (w 0xdec1cd439d873a 0xca6194837e89d3 0xcac1d0437f8536 0x13ae07f811e8657)) (q (w 0x10e2276c1c30839 0x106a277c1bb037a 0x3a278c1bf0376 0xe8c19e44f3828a) (w 0x13d600b8026867b 0x13de24581ab08e1 0x13dc0dc81b308ad 0xe9c1d4836e89ef))) (q (q (w 0x124e249800e89f3 0x106421f8047001d 0x13f61ba837289f7 0xd4a1a8c38f06a1) (w 0xeac1af435386ea 0x3a280c36d09ff 0x11d40074503892a 0x141e24c800e8a0b)) (q (w 0x264284c45b001d 0xcac182450b812e 0x14361cf83588657 0xe6c287c3ab06a9) (w 0x144e21f800e8a23 0x5d2195c32b06b9 0x954229451581d6 0xdb228bc4470886)))) (q (q (q (w 0xea41d345198a1e 0x146e0d48438874f 0x65a28ec34903cd 0x108a28fc199006e) (w 0x2742814521808e 0x71420e4503813e 0x11dc0de84408a47 0xb0607f82c08a4b)) (q (w 0x149e23e81bd088d 0xd82294c1270399 0x14ae1ab83618752 0xca41ad452d84d6) (w 0x14c60aa830c8a5f 0x1032299c0eb023d 0x10da0d0c1a30342 0xa8a0d1c3f3034e))) (q (q (w 0x3a29ac1df03ca 0x123c00745378842 0x14ee09f81708a73 0x101426e82790991) (w 0xe0e1d5838289bb 0xe421cac39f0729 0x53c0cc43918756 0xe8c18f439f828e)) (q (w 0x14f617a8304863f 0xdf229fc2c505a9 0xb9414d83930752 0x22410380248727) (w 0x1ec0074541810e 0x49c16c454380fa 0x151e17982e28a8b 0xc522a4c0d3039d))))) (q (q (q (q (w 0xe4161454b85e6 0x8c41de4039806e 0xe761ce83068a9b 0xafa2a7c2310965) (w 0x5e425445518592 0x1534259417988ea 0x154e06c854d8962 0xe122aac38f070d)) (q (w 0xb1c18b43858752 0x155e0cc84568753 0xc122acc2c70909 0x47a2adc2f304b2) (w 0x3c40ba455d8202 0x15861ee800e8abf 0x158e0e9814f03a1 0xcbe19783a5062d))) (q (q (w 0x79c000831f0691 0xd260a08174863f 0x73a2b2c1410339 0x48416d45318a62) (w 0x91e12382e685b7 0x5c22b3c14105dd 0x84418f4569826e 0xcbc1af420d841a)) (q (w 0x8dc221431f84d2 0xe3c1b2432f888a 0xd7e15c8269070e 0x5540cb4387841e) (w 0x9d4136438f829a 0x15b628082808ad7 0xdd41cb456f84d6 0xd32170c36705c2)))) (q (q (q (w 0x410983270686 0xc9e0a682ee8427 0x35405d434d85ce 0x15ce11683b08ae3) (w 0xd661ac84e70501 0x79a273c25b0501 0x4e417541e78696 0xa6c0b2824e8697)) (q (w 0xdd41d5838106aa 0xd720b2c37306da 0x8ac211435586ea 0x7c078435d8862) (w 0x10a21b9c16f02e2 0x1434126435d86ba 0x62c18643ab86e2 0x15de02f81708aeb))) (q (q (w 0xa7c150802303f5 0xd2e17d834a8af3 0x13921b3c37506cd 0xd321bac4f10282) (w 0x61c186457b8512 0xa360f2828c8afb 0x7ea11ec1e30479 0x78410a41fb83be)) (q (w 0x8ee0f1823a842b 0x3ea070c0e10265 0x38c14340df81be 0x3ee023855c81c7) (w 0x832099c1d90425 0xc94000420d83b2 0xa1e19080008427 0x392000c3230001)))))) (q (q (q (q (q (w 0xd1c19840e58672 0xc8e1a383368643 0xcea192c3a306f1 0xe6414343318746) (w 0x61c68000850f 0xcd2109c36b0425 0x77407143358686 0x79414540e38522)) (q (w 0xcde0f2800e8523 0x3a19cc417001d 0x1274007433b8936 0xd1e253800e8687) (w 0x3a1b5c4a5001d 0x12a4007437987fa 0xe66250800e871b 0x8f21d1c3bb001d))) (q (q (w 0xd841a743bb80ca 0x126e01b8108882f 0xd02254c1090339 0x1444126455d8426) (w 0x9041234511860a 0xba412182ee848f 0x15fe295826e8487 0x6622c0c2cf05a9)) (q (w 0x1ec19b45838136 0x17c11e458580fa 0x162611982ea8b0f 0x5c22c5c0050141) (w 0x163e0a1858d80f6 0x93220bc41704d1 0x14422c8c26b0a56 0x83c18f451180e6)))) (q (q (q (w 0xd9c1c04593858e 0x83c0fb829504d2 0x1f403d85368b2b 0x1666039824c8b2f) (w 0x14422cdc01b001d 0x7d4106451182f6 0xad42aa835a8b3b 0x83c0fb82850496)) (q (w 0xb84134459f846e 0x14fe152853e85c3 0x38217ec2fd05d1 0x6e42a4415f82be) (w 0xc5427c82808373 0xa8c10082a08a93 0xeae1d582808403 0x16860ce81490335))) (q (q (w 0x16022d1c1f70495 0x5ba155c1eb0556 0x13e418b45a58282 0x5d40a3817289f3) (w 0x16a603e80ef0b4f 0x7c612f825d03e1 0xc2a0c7c18f03a5 0xc6a12ec2ff0306)) (q (w 0x83212fc2ff0362 0x4fc0ba45ab844e 0x6bc09a81988b5b 0x16c609f85368b5f) (w 0x16ce140850104d9 0x168a2dac08f0175 0x13f41c445b7846e 0x16ee0a081988b73))))) (q (q (q (q (w 0x16f617d813d05d5 0xc6a2dfc14f0631 0xeec17445c1829e 0x95c2cc43bb85ce) (w 0x16060f785808b33 0x6722e1c07902e1 0xcfc07045c5828a 0x171e1aa8396867f)) (q (w 0x92a2e4c2370499 0x8dc28845cb846e 0xbfc186451185e6 0x9ec27c82808b9b) (w 0x152613d854889f3 0x3a2e7c2570849 0xa2a2e8c01f00be 0xa2e07f811d01da))) (q (q (w 0x9dc22a81b307e9 0x3f40cd45d384ea 0x175e11783b28bab 0x11422ecc22d088d) (w 0x8b41d945db85d6 0x177e07f819c8bbb 0x113a2f0c1030339 0x8b411583b30252)) (q (w 0x5240ce45e38882 0x179e11e82ea8bcb 0x4722f4c2770add 0x3fc0cd40438086) (w 0x17b611f823c8bd7 0x14b22f7c1490635 0x47a296c5cb046e 0x17641d945f18216)))) (q (q (q (w 0x161e11f85868bb3 0x1406140850104d1 0x15fe11b857f0b6d 0x17ce137852b0495) (w 0x144a2fac13d032d 0x8522fbc09f013a 0x85616182bf0436 0x7b613281ed04cd)) (q (w 0x73a132c1450331 0x13a414c4267836a 0x5f415384e9860e 0x17ee06c81d28bf3) (w 0x17f60cd8061032d 0x113a2ffc52b04d1 0x8bc25845d78bae 0x5ac0ce46018786))) (q (q (w 0x181602e800e8c07 0x1682303c22f0785 0xaa42a2460981fa 0x183607581728c17) (w 0x9f2307c12701b5 0x184618d8319043a 0xdf2184c2530611 0xe1614d82b9070a)) (q (w 0x184e00d801d0545 0x185603e807b0925 0x185e001800900fd 0x5cc0b7807d0c09) (w 0x24403480a68c33 0xafc10d82c280d3 0x117411783b48437 0x187611584768c37))))))) (q (q (q (q (q (q (w 0x8b41e4461f88fa 0x8ac1de462189ae 0x148c21d46238462 0x8ac242452389ca) (w 0x189e31186068c4b 0x12f230fc61f0909 0x9ec14046298456 0x11840e084448c57)) (q (w 0x3f4023811a8c5b 0x464019859a8c5f 0x8b41da40338236 0x66a318c45d0b37) (w 0x17f40194633813e 0xba231ac19b0067 0x124282463782a2 0xedc116847c8c73))) (q (q (w 0x121c12a857e8c77 0x18dc23c847d041e 0xacc148848108ee 0x6240c68489028e) (w 0x11f411684768c7b 0x23c31e847a8c7f 0x53c0a381990312 0x62421d81c108ae)) (q (w 0x1906024800e8c7b 0xeda31cc0470c71 0x2ec06a863f8c7e 0x11e412a847c8c87) (w 0x18f60c0863c8c8b 0x141231bc1470c6d 0xeda323c09d013e 0x192e0228649845a)))) (q (q (q (w 0x7040a3814f0aad 0x6240c085578876 0xb1407182b48c9b 0x121428e82d5064a) (w 0xbcc11582270446 0xc1c18282a505f2 0xd941b18555068a 0x1914326808f0ad6)) (q (w 0x11ec107818d0912 0x11cc0bb847d08ee 0x18f4149818908fe 0x191c0e1845681c7) (w 0xb5607580ef083a 0x3b40e0864708ad 0xb5616a85230876 0x115a17cc22d0a49))) (q (q (w 0x8040fd432589da 0x76151801d09db 0x6242b5c1810a45 0x1936022863e8c7b) (w 0x11e2327c1890c7a 0x190a328c48103ee 0x10ea321c1890c9e 0x3fc22b81c10302)) (q (w 0x194e0c4811f0c9f 0x7040a7819708ad 0x18f408881810876 0x193a32ac189028e) (w 0x7dc23b464f8312 0x195408d465788f2 0x38c24186530c9e 0x1202071c63d0312))))) (q (q (q (q (w 0x2e407142d585aa 0x191c2ab40e38c86 0x1dc21d81c108ae 0x38e0c480e300f2) (w 0x18f60a3814f032d 0x62421d81c108ae 0x6242b581810c9e 0x12040f982a28ad7)) (q (w 0x8dc2cf820f0be6 0x190e322847908ee 0xd92327c2ef090d 0x2bc0cc437f86fe) (w 0x1492329c147029e 0xb5432146558c92 0x11e410782c50afe 0x23c32284770632))) (q (q (w 0x6340a784890aae 0x122c0c0848302a2 0x15ac147848701c6 0x8f216ac18908ea) (w 0x27418d82eb0482 0x51c0a8814f0aae 0x70422b847b05aa 0x38c24581810876)) (q (w 0x8b422e40e38312 0x118a120c3b508c6 0x155e06a82d58b36 0x15ae0dd822d08c5) (w 0x10a4321c5730845 0x6f41cf84388cb3 0x196e0c080e30376 0x6f40dd863d0871)))) (q (q (q (w 0x145c2b6465d81c6 0x1134107818d04da 0x9dc062865d01fe 0x23c0c485270882) (w 0x26c1fa844509ca 0x6f432d81bb0872 0x8b42a7418d81c6 0x9d413b840c89cb)) (q (w 0x153e30d846a881b 0x18c22b6c09f0c61 0x8b429c465d813a 0x15b62b6865d0746) (w 0x118c04f809d0a0d 0x8be117836a8cbb 0xf4a32fc1810319 0x1332330c3f30182))) (q (q (w 0xc92257c4af0456 0x51c0ba432589e2 0x115c0e0843a899b 0x9dc1fb466389de) (w 0x11c1d1466588c6 0xf221d1c049008a 0x16e415c46678456 0x16e613b820f0502)) (q (w 0x19a624181bd0899 0x12431c81bd09f5 0x49c117466b821e 0x19b61168526845f) (w 0x111220bc4170441 0x111a337c427038a 0xf7a338c429038a 0x9ec26846738456)))))) (q (q (q (q (q (w 0x1442201c40d0806 0x594140440d84b2 0x110c0e2842482cb 0xd661ac85c889a3) (w 0x9b2288c2850895 0x8d41b684ff0b56 0x16ae2f482810472 0x441fa80c104ee)) (q (w 0xe7c04785f70136 0x19c4222844104ae 0x197c1ea84110892 0x834211467589a2) (w 0x214127826d03fa 0xdb4190850f09fe 0xa0411c823506ee 0x5dc12b86610b22))) (q (q (w 0xf4c039840f0856 0x26c04784d10cbe 0x27c29b80110cde 0x19c404e8675038a) (w 0x21413b8670810b 0x71404d866f07e6 0x148a042c39f0cea 0x21429181cf0352)) (q (w 0xec40e283b2810b 0xc860d481ce83fb 0x49c1f581898312 0x11dc09486488763) (w 0xec604283b1090a 0xec430e81890ce5 0x17b42bf864e8763 0x1204071808d041e)))) (q (q (q (w 0x11dc1ec84790906 0x6540c981d108f6 0x7c07680bb011e 0x47407f828b002e) (w 0x12400380050236 0xc82145c0850762 0x6f414543b18316 0xfb412a83e08517)) (q (w 0xc321d8c3b10312 0x224322848902ae 0xec41ec807701c6 0x38e0de828b04a6) (w 0x38c23e818907c9 0x87416640e3837a 0xf9411683de8313 0x51c0cc428b875a))) (q (q (w 0x146c0e743b1839e 0x5c0a980868a37 0x2ec0c68193023e 0x1876042804900ee) (w 0x178e04285e3088d 0x17b40ab857f0bb5 0x21c225820f04a6 0x5c076844d011a)) (q (w 0xcc08e80ff032a 0x1114221861d0bc6 0x63405d808f0882 0x12407183d500ee) (w 0x1e0038005010a 0x1141d982f9088d 0x2142fb865b0a36 0x3f428940338322))))) (q (q (q (q (w 0x21405d80750236 0x17f2019c0330bee 0x43c08984fb0bca 0x144a046c5f7010a) (w 0x23405d80750c12 0x2142fb83d50066 0x27c3044033800e 0x1412071c085011b)) (q (w 0x2ea17cc0e30642 0x63417c809d00ea 0x14e411783a285f3 0x63433581d3008e) (w 0x1642a0422f810a 0x18fa02cc113033a 0x27403a805903a6 0x63417c8045045e))) (q (q (w 0x1141454059810a 0xcc0de8059010a 0x6a40cc418d800e 0x8be04e80bb00ba) (w 0x6f402c80e30ac1 0x63411780070066 0xcc0de805907b2 0x6ac1d84007800e)) (q (w 0x19540de85dc8067 0x17fa02cc5270a4a 0x9c42e480e3846e 0x52c09e80a9090e) (w 0x95c10781af0332 0x26c23c847b08ee 0x6ae19783aa831b 0x4f4054845104e2)))) (q (q (q (w 0x26c0d781990296 0x32c221800704ae 0x3fc334818d037a 0x1b403f801f023e) (w 0x21433580bb0a4e 0x2a604d80070102 0x44e0e881130335 0xce04d80330151)) (q (w 0xec2054c0ff0429 0x6f4225418d8352 0xa0c327428b8902 0xeac2dc8233046e) (w 0x11e423d847704ae 0xa0c177845085f3 0xeac2dc8233065e 0x110c222844104ae))) (q (q (w 0xbe629382f9037a 0x110c22882570355 0x121c12b83588357 0x6ac0de847908f6) (w 0x6f41fc41ab8a4e 0x4f417c43b187ea 0x11ec0d5c2770356 0x6ac22244fb8a4e)) (q (w 0xec406084fb037a 0x47c07c80ff0cd2 0x1b403f8527003e 0x2140c6866b0176) (w 0x63601980070102 0xa24073829b0515 0x3fc161811f0506 0x83c106866903ea)))))))) (q (q (q (q (q (q (q (w 0x13fc1bd826d0416 0x8e411a836d08a2 0x9dc2b78281065e 0x1044293844104ae) (w 0x4421d80bf0892 0x1c2fb8443088a 0x16ca0d5c085011e 0x30412b8277041e)) (q (w 0x23c003852708ee 0x6ac0de847b08f2 0x95c13b81648877 0x195c29382830182) (w 0x13ac076828b042a 0x141421d866901fe 0x6ac0de847908f6 0x1c042866b0762))) (q (q (w 0xce0c6809f0066 0x135a0b2c2f10b11 0x6ae258818d8c0e 0xef210ac22d09ad) (w 0x6ac145c4e50cce 0x10ee09381250357 0x742224c0850066 0xce01984490352)) (q (w 0x112622281bd08f5 0x19a406082f904ee 0x8bc01942f98a4e 0x8bc17c83b0845f) (w 0x3fc07c806d000e 0x27405d805d033a 0x1152003c0850066 0xeda117c48b037a)))) (q (q (q (w 0x1a17cc3b3037a 0x2ec02e8199035e 0xbe2003c033013a 0x11402c43b38cda) (w 0x44a02cc085000e 0x100c26e4113813a 0x2140d481128807 0x1e02c80070066)) (q (w 0xce18c81890635 0x16630980ed0239 0x181400c801f0239 0xe3c01b8198810b) (w 0x42a089c14d02aa 0x57a0c4c11d006a 0x6b40e6415f80aa 0x9b6107826c871f))) (q (q (w 0xc72072c33d01c9 0x197c044431d84e2 0x111c12b8442867b 0x13760e083d50382) (w 0x14c208ac11503a5 0x9641f244e5830e 0x95c26d44fb84aa 0xf821f6c4fb07da)) (q (w 0xfb426284bd04b6 0x137412984e507db 0x11e412b847c89cb 0x6ec272851b87b2) (w 0x146e0dd851a89cb 0xfa22a0c18707d9 0x5c22bfc4d504ae 0x15f40588589829a))))) (q (q (q (q (w 0x1374129854107da 0x46226ec51b09ca 0x54c0e74035806a 0x106406b8079067a) (w 0x139632f8253064a 0x82418786450911 0x94c0b980e9004a 0x52c045402580f2)) (q (w 0x5c412980d5004a 0x52c19e402580f2 0x198c03c8171004a 0x5c2012c65f04a6) (w 0x1e419ec33d0296 0x146e32f80d704a6 0x146c0aa830d0a2d 0x197c06b81cf04a6))) (q (q (w 0x6ec0c884e5004a 0x9626e81c10386 0x14ea01ac0350239 0x4ec0cc44dd80f6) (w 0x27c2ea44e5813a 0x734088819a8a37 0xc8406c856c8a77 0x139428d85070a76)) (q (w 0x18ba272c1910352 0x27c28d80bb0396 0x14ee32984e48a37 0xbbc13b852d094d) (w 0xde429c81f703c6 0xd0c00783370926 0x26c281809d0cba 0x3ac0b38541011e)))) (q (q (q (w 0x197c29d80070176 0x13960c8851b09ca 0xf7419ec65f0679 0x129c296825304ae) (w 0x7dc0f182770ace 0xcdc24983790a72 0x2741a1800f0a0e 0x23c04d809f0a06)) (q (w 0xf7600380bb01d6 0x144c28dc13502e1 0x360068475037a 0x122229dc13b001d) (w 0x13fc18683a50a96 0x8cc11d8269047e 0xba40338403090e 0x5540a981af0916))) (q (q (w 0x112423b820f0362 0x3fc3348199033e 0xa022a0c4dd033a 0x13fc186836d0a2e) (w 0x8cc11d8269047e 0x5540a982e900ce 0x6f42e98441041e 0x66422485270a82)) (q (w 0x13740ce80ff0cd2 0x8cc1c3852480cf 0x5540d782eb0806 0x19c141828f0362) (w 0x67407c80ff0cd2 0x1374224853b0332 0x2f4272800d001e 0x2bc30483dd015e)))))) (q (q (q (q (q (w 0xdfc137400d87ba 0x1282033c20f050a 0x8dc0fb80670152 0x159c07584a70686) (w 0x6f40f1848f0bee 0x191c00783370926 0x23c04f8503013a 0xe7c006415381ce)) (q (w 0x1812006c4e502a6 0x8ee0cc819b01fa 0x110c11fc1bd08f1 0xa3e0f2828e86ff) (w 0x148a1eec1e30ba1 0xbcc19544e58cd6 0x8dc2f4432b8b96 0x14ee001858a8a4b))) (q (q (w 0x150609281270bad 0x15042b180d90bb1 0x6440e184190cc6 0x7060e084410382) (w 0x70c2b180d90cb1 0x5fc0db81cc8833 0x12e411683ce8a83 0xebc11683fe879f)) (q (w 0x15b40d284f88adb 0x15f2012c025079e 0x7ac0f782af04c6 0x163428341a5859e) (w 0x5540a481a50202 0x3ac074817f039a 0x2cc0e0811d0236 0xb1420c8541004a)))) (q (q (q (w 0x36406982d905ae 0x158c05e81c101ae 0x6260c48118804b 0xb3a0d2c17f0399) (w 0x35427a441983d6 0xc4025804d0412 0xedc022811b0216 0x62423b847d045a)) (q (w 0x9419281bb05b2 0x34401e410b8322 0xabc104804f0096 0x47408d80eb0202) (w 0xb2c11683b7008a 0x6ec16b847d08ee 0x64401283250382 0x1ec2b4404b8216))) (q (q (w 0x3a408085048313 0xb2e31c811d0236 0xb6402581830311 0x94192810b0596) (w 0x960e081bb0322 0x5c2025c22d0789 0x1064157410b8292 0x6ec012861e855f)) (q (w 0xf1603182ee8597 0x106603d814302e9 0x141e15082010561 0x8561e482150965) (w 0x12da1e4c0450355 0x5fc0e94541845a 0x18020e0c1c10596 0x188c0e082cb01b2))))) (q (q (q (q (w 0x8540e082cb01b2 0x70416580d9004a 0x70612383ba804b 0xafc15e803b0209) (w 0x4160bf81ce8077 0xd7210ac0d304cd 0x4ac32c42478386 0x940dd841d048e)) (q (w 0x3a4007412b8386 0x9dc2d941c38c32 0x99e0dd8476848f 0x8ac13381250779) (w 0x8c609580250462 0x49423e42678c02 0x4ac01281bb04ce 0x8dc2f942318462))) (q (q (w 0xaf62c4830a84cf 0x86e15f821b05a1 0x5b6074807d02d9 0x9ba15fc4ed0545) (w 0x83c15c42cb841e 0x94094863a85a3 0x8c4242812b08ee 0xbc417641bb8376)) (q (w 0x12cc092862086bb 0x9409581bb024e 0x82401340258462 0x16e02d8198804f) (w 0x5c2095c49b0331 0xbcc22941bb8b62 0x3fc31a420988a2 0xeee094811a8463)))) (q (q (q (w 0x5ca1dec141032d 0x7c0b844b38042 0x146a276c1410b4a 0x8940f34569803e) (w 0x89611b859483cf 0x5ba157c2af05b1 0x59418a458981d6 0x6c40cc416584d6)) (q (w 0x1ec03e85608b17 0x16560a781708b1b 0x169618c82d30615 0x8922d8c0250835) (w 0x16940e64225850a 0x10e22d2c1b705fe 0x16922d9c025038a 0x6dc0e745a58316))) (q (q (w 0x174606c81d08b73 0x3a2e9c13d05f9 0x7c0aa811300b6 0x5340a8816f02e2) (w 0x44e09281d0803f 0x175e0f281e30699 0x1766012800708b9 0x70a2edc14105d5)) (q (w 0xeea2eec62f09ba 0x39407043bb808a 0x178e31484ac81cb 0x13e22e1c65f0b85) (w 0xaa418545f78182 0x46c00d80f28bff 0x90c11e401b8232 0x8b425e40f385de))))))) (q (q (q (q (q (q (w 0x12f6012845e8233 0x5961d3836102c9 0x3ea2bac2fb0ae9 0x4641df460181ce) (w 0x5240a385288233 0x4662e881188c0b 0xc22303c2c905ad 0xd40424309854a)) (q (w 0x216075860d02de 0xb922dfc1510b7d 0x840fd4609850a 0xbf20fdc2010546) (w 0xbfc01942018272 0x5240a7816e8067 0xa0412a854085fb 0x184e11985da8a83))) (q (q (w 0x5c4036801f049a 0x5c22ebc1410bae 0x3fc2d0461d873e 0x188617885fe8c3f) (w 0x150414082550799 0x15b413d83ce8a83 0xaa422743cf8a82 0x8b41e545418896)) (q (w 0x81413144b5896a 0x188e186830b048a 0xf4a314c27506b1 0x167231ac3d9037e) (w 0x9a417bc2f700e2 0x1a418a83590b96 0x10ac2078433046e 0x10741f981a30846)))) (q (q (q (w 0x143c1bb8323084e 0xdbc1d3836d09fe 0x24417b442b8502 0xd642e582e304d2) (w 0x11ec24382370a4a 0x11fc20a83f908ee 0x13fc287842b037e 0xbde140836d0722)) (q (w 0x10ae23d8629090d 0x146a095c12b032d 0x60428d41978162 0x11f40df84288303) (w 0x14dc0df85048b3b 0x10940df84788c53 0xc3e154830e8c73 0x13b4079851f066d))) (q (q (w 0x77c14f451f8282 0x4d42c541df83ca 0x193e11683ae8c7f 0xa1e14383330129) (w 0xcce06280cd075d 0x7021d7c13d0331 0x70618c831b0576 0xa6a0c0c0790301)) (q (w 0xa141c942bb83ee 0x13dc1fc439383ee 0x1896154862489ef 0x195629181810649) (w 0xba60a4815505d1 0x42e0e780790215 0x16ce00385b30b61 0x35c085465781ae))))) (q (q (q (q (w 0x195e32b86548217 0x195432b81850215 0xbfc311831a8217 0x188e04d839e830b) (w 0x19561ef825b096d 0x8b41e6825b0759 0x173212dc2810caa 0x4d431843cd8306)) (q (w 0x73c05880d902e2 0x1966012817f036e 0x23c0e08525090d 0xe7c31e812b07f2) (w 0x11ec09a81510c46 0xc9423c83d904ae 0x188c1fc412b8216 0x42c1ec812b0182))) (q (q (w 0x16ba095c14f064a 0x16be19281c18136 0x146a28fc58f0a3d 0xfe413b835900da) (w 0xf6412b847b0b5e 0x147c24384790216 0xfe2095c3250256 0xf6409580c10382)) (q (w 0xc940d883250216 0x852095c10f0cb2 0x5241b9451f830e 0x61c18a82f10bfe) (w 0x95c1f345af833e 0xa742c0823c8bff 0x5541b9828905d6 0x163c0a482fd05d2)))) (q (q (q (w 0xc860c383208b03 0x18c22c7c09b0335 0x61c311c1cf01b2 0xab414e82fc8c63) (w 0xc2c23482050076 0xbc416282c70afa 0x16bc2a485f708d6 0xdbc1d38631033e)) (q (w 0x117c1fb82570502 0x43c085847107ae 0x147c2018187004a 0x61c0cb83208077) (w 0xfdc060803a830f 0x42c28f818707ae 0x11a201dc025021e 0xdcc23582890752))) (q (q (w 0x11c40a4858105d2 0x67c2a5846d033e 0x139c1b783a70c46 0xf5c230847104ea) (w 0x94237810f0216 0x73a01dc17f0076 0xec0c3c17f032e 0x41201dc03b0352)) (q (w 0xf5c06083f7036a 0x6a40c34197817a 0x42c01d8197030f 0xc9401dc025021e) (w 0x175a0cbc10f0256 0x8cc2f4808f073e 0x24c2ae41b58bb6 0x1494029807101c2)))))) (q (q (q (q (q (w 0x6d4243842b05ee 0x304140836d0a1e 0x56c00f81c107f2 0x64423a8473082a) (w 0x95c245847b04ea 0x65c08583d908f2 0x7e087812b0076 0x130201dc66508c1)) (q (w 0x95c22f40538afe 0x95c200409387ae 0x3bc30c40e187a2 0x71c00f412b801e) (w 0x65e03c858c8323 0x16a0dac1830579 0xa24173405b80ba 0xed406483d680bb))) (q (q (w 0x118413c83f68193 0xa7609f800e840b 0x118a156c0250a9d 0xcfa15ec45f04aa) (w 0x6a42d840018002 0x3ac29a8084858f 0xabe15782d6810b 0x158a082c2c70209)) (q (w 0x41608282c7824e 0xab215ec2bd08dd 0xc402642ad824a 0x115c06583d68063) (w 0x12140df843085cf 0x3c607885ac85ef 0x662185c27706b1 0x26c1bc4321853a)))) (q (q (q (w 0xdaa19fc09f013a 0x6721b9c09f013a 0x11da215c0ff027e 0xb2e241847b0596) (w 0xc8222fc2370c11 0x1942bb43218baa 0x147e0a685ee80cb 0x22e0ff82030115)) (q (w 0xf120ffc65108ed 0x32c1d6406180c2 0xa1416840cd819a 0x121c23d848308ee) (w 0xf1607e819c8407 0xfda1d4c1a70751 0x8522a7c3d7017e 0x8ac231455d8316))) (q (q (w 0xf9406383c28aef 0x4a408e40c7819a 0x15f60948606819b 0x12a2021c0ed0085) (w 0x15dc23544a989e6 0xb022c0c45d0aff 0x63210cc21d0432 0x153406c828b01b2)) (q (w 0xdc1de418d81b2 0x18f40b840378b76 0x6408f421d826a 0x6609f816b001e) (w 0x1132011c0230965 0x1c23642c1841e 0x27c2f044b3804a 0xb408680de8a9b))))) (q (q (q (q (w 0x120c16582030b3e 0xd6c2aa8237004a 0x121c2db835706c2 0x50400f847708f6) (w 0x6cc0688199000e 0x122c1fc808f0662 0x9d413b85f30a3a 0x11cc23f827f04e6)) (q (w 0xacc0fb802508ae 0x11f41138223041e 0x4a42ee8006805b 0xf64085865f01aa) (w 0xd8c286824b04ae 0x8ac242802d04d2 0x9422b847508fa 0xb631d820f03ee))) (q (q (w 0x7c20e80ff0439 0x107407484ea81bf 0x80e323801f0172 0x11ec23e82570b55) (w 0x23c05e841508fe 0x3541ec42238022 0x8dc01642238446 0x5c4074829c844f)) (q (w 0x2a4241417382e6 0x9422b8237005a 0x4a42ac402d88ee 0x11f406d82570bee) (w 0x11f206dc3f907b2 0x2c4003427384ea 0x9422b807b04ff 0x9413f8456853b)))) (q (q (q (w 0x3f409a819c84ff 0x11f400f841d0597 0x9422b807d0c8e 0x9fc14e807d0a0a) (w 0xa7628c824e84ff 0x39601280e505c9 0xbd41a0815f05c5 0x9410682130a7a)) (q (w 0x37c22b415f8422 0xa8a06fc47d004a 0x7cc0ff820d81d6 0x99c02285b483ff) (w 0x7c107841d03fe 0x37c23e8483051e 0xb7423d827f0c8a 0x172c0fa815e81bf))) (q (q (w 0xdc42878391068a 0x1c4280828106da 0xc2c29282770122 0x11f41ec84fb07f2) (w 0x11fc05e80d501a2 0x11ec11b8473082a 0x24406f80068123 0x3ea048c02508ae)) (q (w 0xb40018483001a 0x115c240828d044e 0xb7423d827f004a 0x57e076800c81bf) (w 0x24623b80910c75 0x11f420e801f0a45 0x5d40ca811e803f 0x37c023802c83eb))))))))) (q (q (q (q (q (q (q (q (w 0xb7423d8481051a 0x193400f402d88ee 0xa3c31282a081bf 0xb406f815f09d6) (w 0x115c23e801f08ee 0x122416e827f004a 0x3a4006402d8122 0x192206fc3490123)) (q (w 0x26c1fc82770446 0x11ec012845703ff 0xba42ef82908427 0x84c111c3af027a) (w 0x37c003815f001a 0x84e012845704fe 0xbec1cf85ed0619 0x115c01684870b7a))) (q (q (w 0x140ff8227804a 0x9fc06f800708f6 0x115c0168487003e 0x9dc27b41ff804a) (w 0x122a133c02504e6 0x35406880db0b16 0x4740cf822d076e 0x191c113814504ca)) (q (w 0x84c275848303fe 0x9422b80df000e 0xb4243801f04fe 0x7c23e864b08fa) (w 0x191c0748108803f 0x5c41cf863d013e 0x9422b81410692 0x115c10984ea81b7)))) (q (q (q (w 0x2b42e240df804a 0x148c07f80df09ca 0xe7a06fc02508ae 0x115c0a081710406) (w 0x37c0034145804a 0x9fc0128457028a 0x45c2e240df88fa 0x9422b821309ca)) (q (w 0x192c29141458a46 0xb44141834c83ff 0x14041b682330706 0x11ec10784870502) (w 0x80c13383ae8407 0x5140ff811f01f2 0x954012845708f6 0x37c241848908fa))) (q (q (w 0x2f40168487003e 0x91c1fc41458a46 0x9422b808f0136 0x36c0038145017a) (w 0x95406f8483041e 0x115c00f848908fa 0x121c23d827f004a 0x1a00fc477005a)) (q (w 0x2bc003402d8166 0x7e00f847881b7 0x9b206fc23704dd 0x15e20a2c38906ce) (w 0x27c31f41ff83be 0x84e11b82508407 0xbaa0b2c27902c9 0x8f2113c1550292))))) (q (q (q (q (w 0x664177824300c6 0x47a09ec13d05d2 0x6f4221423d82be 0x6b408c84ac8487) (w 0x130c1218479024e 0x8fa08cc4bd0bc6 0x178c2618443024e 0x90e0af811c847f)) (q (w 0x18140cc80ad0156 0x8fc1bf85630352 0x8fe2f184c3097a 0x49c18180ff055d) (w 0x99c093801a84cf 0xdfc2f184c3097a 0x73200dc23f0232 0x49c08cc18b0352))) (q (q (w 0x12f400d84c506fe 0x6e26885e30986 0x18f41cf82c90935 0xe74315423f8b7e) (w 0x94003843884cf 0x79e11481e684e7 0xc82114c1350b29 0xdcc11484a501d2)) (q (w 0x4d40ba427f81d2 0xf1213fc27f05c7 0x1ec03e836b06e6 0x11c00c42e984fe) (w 0x1294174816b023e 0x3f42a1401984fe 0x6613f84a50032 0x6e2071c0e30b95)))) (q (q (q (w 0x163a0dcc09b073e 0x6cc2c1427f8366 0xbae081863285d3 0x7a109c1f70425) (w 0x16742e782f5837e 0x32c33942fb8c6a 0xc360c382ac8607 0x118a14ec29d0501)) (q (w 0xab40d24331804a 0x61c0b886050292 0x74a0a4c0b102fe 0x5fc0a48105061a) (w 0x6441984105821e 0x4160c381050b62 0x74a0a4c1b70309 0x57c275417f824a))) (q (q (w 0x2ae05680ab030f 0x7c0ad85530bb1 0xa9413341a5837a 0x6b40e9c4b905b2) (w 0x139a156c02508ba 0x54427e831b04e2 0xb6415283070742 0x5ec156852903a6)) (q (w 0xffc05e84b70caa 0x35c1ef84b101a6 0x7c093815b0bb2 0x49c08c81a5037a) (w 0x9422e81bd003e 0x4660e28423034a 0x23c04d852507e5 0x12c20adc0250836)))))) (q (q (q (q (q (w 0x108c22082f50322 0x464220417b8232 0x24604884ea8233 0x7d20c8c2c908d5) (w 0x123c04e800f01d2 0x5ec08c802508ba 0x6941cf8172834b 0x1174247811902f6)) (q (w 0x45c0ce41a5804a 0x5d4012845d02f6 0x12429c809d027e 0x5ec012845d034a) (w 0x3f410e419d8232 0x117408c817b033a 0x3f408f419d804a 0x14e4290802508ba))) (q (q (w 0x4640ce807d00f6 0x3f4301817b021e 0x1f403d8539013e 0x5ec08c845d033a) (w 0x78c2b3410f804a 0x46602d800f066e 0x5040b8814f0b75 0x67612a828082f7)) (q (w 0x4620d2c13502dd 0x8b40874119806e 0x7d620b810e83a7 0x43a002c00501e1) (w 0x19c08740f18ad6 0x87607f811a80cf 0x118a156c2cf05ad 0x5f423742c985ce)))) (q (q (q (w 0x69c238417d87ae 0x4ca0d0c1a107ee 0x5410b802f043e 0x9a4135854700aa) (w 0x143c27f8391049a 0x5612a8275046e 0xa3417281310a29 0xf9a017c2dd0506)) (q (w 0x168c126844b00e6 0x85e06883b48267 0x42601b81090779 0xf3a10fc1510b81) (w 0x3642b642cf8622 0x78416142e781a6 0xefa0f0c0ff03ca 0x9941d1430d84ae))) (q (q (w 0xb7c0cf811b0796 0xc4c18b808f01f2 0x9a413682b5056e 0xdbc27f8383074e) (w 0xa0208dc20f06da 0xb5c162811b061a 0xed409380d7075a 0x9ec082802503fa)) (q (w 0x46e05e81ab0786 0xa0412b81810759 0x60601283b5077e 0x8dc17885db0795) (w 0xe9c13483150466 0x9961b6836f09fe 0x99405183330301 0xbe401283b5077e))))) (q (q (q (q (w 0x83c13c83b7034e 0x46c00341818786 0x941da411b820a 0x3d414b411b8236) (w 0xa2403040f581ee 0x11a4142846680c3 0x996288844c81ef 0x17d214bc4f30bbd)) (q (w 0x15400042b58352 0x18c02f817a80ab 0x17e0a0856701e6 0x18e0cf80370341) (w 0xde20cfc0ed0a0d 0x179216bc07b00fa 0xb3a11dc23b01fa 0x6aa145c28b0552))) (q (q (w 0xf9420684db0552 0x17fc26942cf8516 0x4ce087813305bf 0x4cc14582cf088d) (w 0xd8c27f850d06da 0x36406b840304d2 0x2f411b831101a6 0xe942a584348267)) (q (w 0x9a421884ff0552 0x68c10782790b26 0xa2e188842f07e6 0x89c141823306bd) (w 0x3e410783af027a 0x57c30f811f089a 0x9e405780b30162 0x114400385230762)))) (q (q (q (w 0x7c0de810f0cc6 0x5f4310846a827b 0x7241d4831502ee 0xe2c1c1832d074a) (w 0xfdc102854f05a2 0x14cc07c80fd08d2 0xd402380630242 0x9403e8079066e)) (q (w 0xa3c20c8283021e 0x1452031c31101d6 0xa3c03181218272 0x3fc31e4063803e) (w 0xa2407d846d0c32 0x4f401280eb00c6 0xbf408c406383ca 0x89e192834900fa))) (q (q (w 0x3e40aa861306bd 0x83c01b809f0aca 0x2742544037821e 0x89c07780370a6e) (w 0x10cc13c8289085e 0xa0c03183f3064a 0xde09e82f503ca 0xbd4192805f0865)) (q (w 0xafc010812080c7 0x1452090c20d01d6 0x8c0108227828e 0x836075820d057e) (w 0xde09e803700c6 0xa8c15f802105c5 0x10c2010c20d064a 0xa2c2c981ff0556))))))) (q (q (q (q (q (q (w 0x9e42128237085e 0x4f618881a307e6 0x153429b809d073d 0x3bc0b3813d0517) (w 0x83400f83250042 0x8608782f5006e 0x15320ddc5970375 0x3bc0dd82a9826a)) (q (w 0xa8c01182be8377 0x8c0dd813c8047 0xc9400f810f0042 0x8617a8037041a) (w 0xbd407781670515 0x60c21a4023864a 0xb941c8839b0ab6 0xf4c01181750262))) (q (q (w 0xa0c28d81770cbe 0xc942128237051e 0xdc17a82dd0042 0x8c15485968047) (w 0x8414782f5064a 0x11ba011c03705ba 0xe441cd855b0306 0x12f41eb8237005e)) (q (w 0x161432f8177004a 0x4f616e828f01f6 0x13ac2d68049066d 0x3ec30c8585027a) (w 0x794147802301d6 0x8601b82dd0042 0x3fc05980b10479 0x8401686628047)))) (q (q (q (w 0x150428b80e2805b 0x7cc19785930036 0xb40af82a30542 0xec40d382790526) (w 0x83c01b82dd051e 0x1c2918023089a 0x8400f81bd0cc6 0x198c00380b1021e)) (q (w 0x3441d940218042 0x43c331802d800e 0xa3c10640378042 0x3ec32084ea827b) (w 0x8ec2a141678856 0x59c09e834900fa 0x59e07585350136 0x6ee19b80490be1))) (q (q (w 0x10423580cd0769 0xcd40fc822103ce 0xd9c1368095050e 0x8d411c838906a6) (w 0x14cc07c838705a2 0xa0c0dd8029008e 0x4f410784190242 0x104c075810f08d2)) (q (w 0x12f4012845908ca 0x10614481208053 0xa1c0fc807104a1 0xd9c134826b0422) (w 0xbc028839706aa 0x16a411b8585066e 0xf5c020846d041a 0xa407d86190cbe))))) (q (q (q (q (w 0x59c2098459097a 0x43c01280eb0a6a 0x84414340298146 0x14042b7806f00e2) (w 0x18a017c23706b2 0x32c01784330512 0x9431c859d05f6 0x103c20f801f021e)) (q (w 0xa02028c2f507a6 0x167417d84fd0196 0x3e414182d10712 0x43c16e856500c6) (w 0x26c08583d3003e 0x1c617a842f064a 0x32c2ce82fb0a01 0x7c21282370b3a))) (q (q (w 0x43c10782f507a6 0x14421780710866 0xa408580a305ea 0x167417d802e8053) (w 0x103c20f810f004a 0x14617a842507a6 0xa601b80290041 0x9d42ce816708c5)) (q (w 0x9401080370052 0xa626681c28043 0xde28480e900fa 0x9422d8099012e) (w 0xde22d803680e3 0x1ec05d80d105a9 0x1c4012810f006e 0x2560228240806f)))) (q (q (q (w 0x7c2778025006e 0x486068859a806f 0x1e416480930539 0x9d409080bb00da) (w 0x11c25e81f708c6 0x119c2778071006e 0x8400f810f004a 0xbe12b802e806f)) (q (w 0x43a038c1c1006d 0xb60388037005a 0x39407a81230391 0xca41ca818100d2) (w 0xd8c1dd832d0646 0x3e4086836906ca 0xd7c134831f0032 0x69c13c81bd0b26))) (q (q (w 0x83c142801f017e 0x3a40a94037821e 0x8dc01b406982ea 0x2a402f8399068e) (w 0x18540cb83390676 0x1ec01083430b0a 0x1794190403780fa 0x1f400580fd013e)) (q (w 0x2c01b82d68017 0xd9c134400b805a 0x117c11b820f072e 0xd0c24983470732) (w 0x187401bc131027e 0x43c0bd828d0152 0x2a401b806880e3 0x2740a983370692)))))) (q (q (q (q (q (w 0x2c010810f00e2 0x3a4171403784f2 0xb2a01bc00b006e 0x3840714071813e) (w 0x5cc20184050cbe 0x102c0548409041e 0xff4038817b051a 0x101c188840103ee)) (q (w 0xac02a40e1821e 0xb4412882e500ab 0x155428683950442 0x9bc1b2836306a2) (w 0x102411b820f050a 0x1241a480910816 0x23c19f801101d2 0xfec20081f701c2))) (q (q (w 0x1c401b840707e2 0x6f408780250016 0x2e0168021003e 0xc24104403781b6) (w 0xb84280822505e2 0x112c197801b0a4e 0x7c0de84510042 0x1134132810f041e)) (q (w 0x88c228828d0152 0x7c0de8021006e 0xec413c8007017a 0x47a01bc02d0016) (w 0xc02380fd001a 0x2c00380b1006e 0x3609c80f28017 0x38c15281b50579)))) (q (q (q (w 0x7dc006846d044a 0x43c004820f097a 0xc5a004c02509de 0xca41d282990a7e) (w 0x43c0fb836509fe 0x11b40a182ee801b 0x341348233046e 0x39c0748509097a)) (q (w 0x83c01284670be2 0x361598291021e 0x11b418a814306b9 0xd3c1198237074e) (w 0x12f40fb822103ea 0x3401f80490a12 0x13bc23380b10012 0x2c0d08025040a))) (q (q (w 0x83c00f802d0622 0x841598291021e 0x2c012810f0afe 0x362bb810e8013) (w 0xbb201bc0250016 0xa6c23682330506 0x143c1bd85cb0496 0x4dc0fb828106da)) (q (w 0x3a428484bd0126 0x354231810101ce 0x43c02283bb019a 0xb5405e802508ce) (w 0x13bc010810f05e2 0x11a40168205003e 0x2c01b846b0012 0x95c2a44009804a))))) (q (q (q (q (w 0x155c1eb84bd08c6 0xfdc08780bd0012 0xc4400581a1004a 0x13ba004c01f005a) (w 0x168c119801f0696 0xdb428785b708da 0xb4102854f0502 0x43c0108467097a)) (q (w 0x7c00580250126 0xa9416d846a806f 0x5f4133822b0392 0xb14196803708de) (w 0x24c14084f906ee 0xc440d0820507ee 0xb400f854f021e 0x94201bc0250016))) (q (q (w 0xc8c28680a70106 0x14b4135836906c6 0xdc231403f846e 0x170a01bc0250016) (w 0xcf2041c4ef0272 0x1e425e852d04a6 0x2ea049c02508da 0x20c049808f012a)) (q (w 0x12f40fb803700f2 0x119c27782050012 0x43c012802d0016 0x42c004c021003e) (w 0xb62b9859c8017 0x5ec14881030a85 0x148c21980630aca 0xde19282f50842)))) (q (q (q (w 0xbec14085190b6d 0x43c01b86390b3a 0x2fc13c8021085a 0xfcc00f800b07a6) (w 0xaea041c00905ea 0x594073842506fa 0x18c1ba83490506 0x84216810f0866)) (q (w 0x23c00f81a307e6 0xc94041809f0b2e 0xbd400485230622 0x43c0fb803e80c7) (w 0x20c0478063084a 0x9e400583d3017e 0x7c18883f30346 0x2401082f5085a))) (q (q (w 0x2413a859c8017 0x16740658050807f 0x42c01b83d3007e 0xc9400580a30136) (w 0x7c17a80210012 0x19c411681fc8013 0x2e08785b301b2 0x172010c009020a)) (q (w 0x1cc1d58233064e 0xfe14480c104ae 0x40408b83dd0175 0x9ac105808f0586) (w 0xa242bd823304d2 0x1dc29d80ba80a3 0x45405d405d8092 0x18401c80a080c7)))))))) (q (q (q (q (q (q (q (w 0x15d415e40398512 0x18c0368587049a 0xd8c119850d0072 0x17415f80510af6) (w 0x941eb865f01ae 0x8c00340398512 0x10e401f80388047 0x2408280250046)) (q (w 0x8e05182750042 0x30412b80730755 0x4940c7846e8073 0x2941d383b50a96) (w 0xc2c2c883570186 0xf5c06b80210b92 0x41421c82370072 0xfe004802504ea))) (q (q (w 0x72028c0d702fd 0x18c05d82e50506 0x14941b6808f0722 0x1441da80c30502) (w 0x8401f806d02c6 0xe41eb80d70cbe 0x9d40828439046e 0xaf200ec009004a)) (q (w 0x35c00e82530a62 0x8dc01c83d70cbe 0x414012843908da 0x66a00ec2750012) (w 0x1c07f81a90156 0x240828023003a 0x364025401d8042 0x9400e8467000e)))) (q (q (q (w 0x6c0048105021e 0x1a00ec009020a 0x151a011c10505ce 0x5840ae85c90b8e) (w 0x541cd403f846e 0xbcc01f83050656 0x104c00d846f057a 0x9400481050872)) (q (w 0x24012846d0aba 0xa2431b8214802b 0x8c1fb8467002a 0x741598009004a) (w 0x7606c8562802b 0x940e983b5024a 0xa32011c0210012 0x874093821b056a))) (q (q (w 0x79414b403f81fe 0x124054828d015a 0x8c003803f008e 0x41418880150526) (w 0x17aa00ac0210012 0x3a011c0ad0352 0x72c07682eb0bfa 0x8c10e84eb007e)) (q (w 0x41400380ff0932 0xc44012801508c6 0x3200ac0210012 0x49430d400d804a) (w 0x49c2fd82408047 0x24010800d08d6 0x36416a403f804a 0x186a025c1270ac6))))) (q (q (q (q (w 0x12c235814f0ba2 0x240108025021e 0x12c2358023007e 0x84004810f004a) (w 0x364313810e8047 0x240828023000e 0x43c08d83c6807f 0x8c00380d9002a)) (q (w 0x43c1168009020a 0x34c06c810f0c9e 0x240828023000e 0x100c11281328097) (w 0x414011800701a6 0x43c10780090622 0x54404e85e680a3 0x6a429483af0c0a))) (q (q (w 0x1740f782ac80bb 0x14416c405d824e 0x5426a805d09b2 0x8c02584d7024e) (w 0x24010803f0622 0x5600481050036 0xa94025854509ad 0x24010803f002a)) (q (w 0x562a181748013 0x860248047068d 0x121c0de813508a1 0x36425a84d8807f) (w 0x133a023c1050966 0x11b42c584e30012 0x9c40a2404b804a 0xc6c16282b700a3)))) (q (q (q (w 0x64c0a885bf041e 0x24408f84e101f2 0x150c074816d09c6 0x133c01083470012) (w 0x12c047809f013a 0xbd40de843308a2 0x43c2538047090e 0xfa010c02508da)) (q (w 0x84012846d008e 0x474066860e8043 0xa3c08882a0807f 0x1832023c5eb0336) (w 0x4a400e404b80f2 0x6bc04d85ea803b 0x186082801e80bb 0x18e1f7800907c5))) (q (q (w 0xb640278017004d 0x11405e8129019a 0x6bc02d4017818e 0x5c18183ea804f) (w 0x5e0e3863507ca 0x10ec0e6865303a1 0x74c0fe405b835a 0x92402b806a80e7)) (q (w 0x15c0c5815880af 0x15e0d681b90332 0xe3c0e780d90259 0x16940d68057028e) (w 0x15e12f805b05fe 0x1ca035c105000d 0x1ac082867101b2 0x77c24e405b80b6)))))) (q (q (q (q (q (w 0x5e00b83d880d7 0x18b4011c02308e1 0x4e40104073804a 0x20e16e828e80ef) (w 0xa32049c1410041 0x159c010409585ba 0x2961a480208143 0x82053c34b0041)) (q (w 0x176c01040ab89da 0x3062e98020815b 0x82061c2010041 0x46401040c7875e) (w 0x366084802081ab 0x4f2020c0410041 0x17c01040db85ba 0x11e16e80468043))) (q (q (w 0x17e2248009045d 0x1152070c1bd003d 0x10e2071c4450012 0x992072c0ff004a) (w 0x9c4169835f008e 0x4740a6851f0632 0x6c405780b30332 0x43c1398439041e)) (q (w 0x3e4072844d004a 0xe12023c01b046e 0x57c132844b03ee 0x1134107804701ce) (w 0x3fc00d80b10166 0x9408782730872 0xb4c150404781f2 0x10dc004842681cb)))) (q (q (q (w 0x94011846081e7 0x67428c85ca8047 0x160207ac27704aa 0xb0413440fd804a) (w 0x111413e82370432 0x9c40128439021e 0x13fc00d805b0a46 0x914223828106da)) (q (w 0x9cc05e825304e2 0x10e412f80250872 0x19a2080c0e3004a 0x7dc107844b030e) (w 0x111c07a82770a02 0x111411b80b10166 0x10e412980e300b6 0x9cc05e810f004a))) (q (q (w 0x7b207ac01b08a6 0xfd408080f50cae 0x40605e827281eb 0x115c1fb80c508c5) (w 0x44c0648462818b 0x41405e80250b66 0x9cc06781ec8193 0xb3418e410981ea)) (q (w 0x9fc01785eb008e 0x6c1ea85230136 0x6cc08481f100ae 0x9408780e30872) (w 0x10fc080843d0822 0x111422380f50146 0x9cc0678262805f 0xbc0f781eb01ea))))) (q (q (q (q (w 0x3cc0e280f4805f 0x4140c6860b061e 0x62c0a4818b01a6 0x8dc01c405781ae) (w 0x118c01d843907ae 0x16c012862d07ee 0x35c06981050036 0x1ce08280728147)) (q (w 0x57c041803f0a0d 0xfe05880b3030e 0x28c06b80d300e6 0x714071405780ae) (w 0x414051805701e6 0x414003802280af 0x9c412d407380ae 0x6dc10f81250192))) (q (q (w 0x118c08285b30ac6 0x143c1b68081004a 0x8dc02b82730b32 0x118c082801b0c5a) (w 0x62c039805b004a 0x942dc865f07ae 0x15e02b807300b6 0x1ce012865f07ad)) (q (w 0x1ae0f482b100d5 0x28e138821f0805 0x32628a81950a65 0x15bc1f68183000d) (w 0x23c057809b0146 0xf8c1f08237073e 0x1cc32f801707ca 0x17a41e8407380ae)))) (q (q (q (w 0x28e0cc82e9011e 0x1b428d80e107a9 0x9c428f40cf86b2 0x6141f680a3019e) (w 0xf841f1823707ca 0x1cc02b801700c6 0x173200bc0630362 0x15c02f80e1005e)) (q (w 0x982017c10b0096 0x2dc0438089040e 0x55c180858b015e 0x9243084063829a) (w 0x6c418d82e902b2 0x18bc02c838c810f 0x22615282d3060e 0x7cc045806d049d))) (q (q (w 0xd14044829f03fe 0xa041b683710a1e 0x6e085804b0036 0x15c00d80e10a2d) (w 0x20c085804b005e 0x21c09d814b0a4e 0x18c18d831904e2 0x12c01780570362)) (q (w 0x15c02f401b8216 0x144a044c10b0096 0x162045c00f02f2 0x4ec04580ed01ca) (w 0x18c00d8319010e 0x23402b80890362 0x20c085802f0096 0x3c07684ea8037))))))) (q (q (q (q (q (w 0x3fc2d080b9013a 0x42c046801b03c2 0x3b427580828037 0x42a02cc049033e) (w 0x15c40d540638792 0x3c04e807500c6 0xbc00d805900d6 0x3e085808d0526)) (q (w 0x12c00780bd000d 0x3e03980170216 0x12c00780570cc5 0x3e04080730216) (w 0x21401a81470029 0x3ac29a801581d6 0x5421440178c86 0x15c17a80170932))) (q (q (w 0x2cc0588242802b 0x15c00bc663000e 0x15c00a8523002a 0x1f42c282be802b) (w 0x3ec29a8619044e 0xb400dc0db01d6 0xb602b82f5021e 0x57c08f8047025d)) (q (w 0x112413980b30162 0xb4291866300be 0x5602b801501c2 0x4a40d88033007d) (w 0x9cc00b818701a2 0x15c070866300be 0x5e00a8045001e 0x13c01e81eb09e9)))) (q (q (q (w 0x7ea016c11d009a 0x44407f802f8106 0x15c01686630b42 0x2dc0588015008a) (w 0xb600780170c2e 0x15c331805d005d 0x198a017c02d002e 0x15c01781110b42)) (q (w 0x198a017c017016e 0x10c03f802d004e 0x3c00b8015005e 0x5602b852300ae) (w 0x80c2cb40178036 0xe7c28d401b81e6 0x32c213815b0036 0x13c431a859d05ea))) (q (q (w 0x18400b82fb0c72 0x3e02b800f002a 0x37c1cc820f0a71 0x56047809d0a06) (w 0x90200bc1e10461 0x9422c401b804a 0xfec13d8038804f 0x125c24884ab07b6)) (q (w 0x76c02d80d701a6 0x9e0708027058e 0x9e01381c5083d 0x128c246822b092d) (w 0x8a406c4027804e 0xb603b8515020e 0x197c03c807102e5 0x11640ea825707b6))))) (q (q (w 0x11cc0df841f004a 0xbe013843d020a 0x3e407f82b9093d 0x128c1dc85550776) (w 0x92c115822d06b6 0x116420f8491005e 0x75c012810f037e 0x11cc0ed81dd03b2)) (q (w 0x125c013843d020a 0xbdc00c846a804f 0x6a00cc025020a 0x2bc063401b803a) (w 0x62c00b82af001e 0x1c02d81a90a52 0x2c08281270036 0x5e07e800b820a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425616602532670644250820614),(2,8486344547653704138899),(3,12550848672),(4,1024091),(5,1974465),(6,1523825),(7,1892467),(10,856725236245711023421824852055),(11,1581242),(12,16107626608),(15,1572928),(16,124257364795506),(17,2064570),(18,59),(19,67),(20,58639654547861696991608970),(22,8634116658626783527026),(24,6494024117452704694411),(27,1035933479089684594),(29,102265051127866),(32,1058472918307430514),(35,626470504374437267287761969206),(40,13393331551860762992666),(41,128653061865561),(42,1338782651207947678458896334315526),(50,116010826260627),(51,284758551601751306392154980378),(52,58035339248042367847194774),(59,12282388594),(72,8670811988390866763918),(73,102816619585650),(74,15436898419),(80,1017928977057505394),(82,842273746773524594),(83,136903292018802),(84,1058470169796796554),(85,842274297670066290),(86,1098993770350174322),(96,139103389048946),(97,139103389016178),(98,864793393505976353),(99,103366643630194),(100,69822365989283351690920078),(102,1085463728604979342),(106,6936818045460558168178),(111,12765664862997775466522),(112,1572919),(113,16912924726),(120,12482781201),(121,16912859182),(123,8634112156672665083962),(130,1581239),(135,78),(149,8523269561548874596490),(196,12349530259),(198,16107708577),(200,9335119983613819355194),(210,102816686727334),(225,7158165463547801387146),(257,139100771770507),(265,103367400792108542871592982),(267,837758051913515024),(287,1139543209426755758),(291,29319808829433623911571482),(302,139104932921527),(313,12215124022),(328,15705358563),(350,136351924822074),(360,13355924648408021327914),(367,1035911484024758359),(378,1572911),(380,105565331259408),(381,105564794454105),(404,3481959),(411,124804368777350),(412,80273610948643),(417,1035908187906162790),(424,3481935),(426,3514711),(432,3416411),(457,284758551601733291994249576486),(458,3449203),(460,1053922586415644778),(463,12550873242),(477,132502896590993),(482,842270998598467723),(486,139104932790455),(494,116009685147786),(559,111829881547431942942285874),(585,80273610948694),(599,16106922074),(606,1523798),(622,102816686727315),(628,36573843430029008950460454),(629,1058448728514674830),(632,12483674177),(641,102814740168794),(645,837755852756664378),(646,3449175),(647,3383639),(653,102816686727318),(657,12886393006),(658,284755528844466903997535723546),(659,12886392928),(661,2842967),(663,2941271),(665,1040432130981970062),(667,783706608773414958),(673,106664910053514),(678,129205167079563),(680,1139543212648317098),(682,3481963),(687,8486326530506415587462),(688,684627416971264024),(692,842274297670328455),(702,1139543212647899281),(706,124806851911818),(708,1040432681274720431),(715,824254399454986286),(718,12886327392),(721,12618036865563303231567),(723,12282282134),(731,103367400792108542938767439),(735,16980476089),(751,1058448728716075162),(758,14564352146),(764,299615645461891774238419107865),(768,129204361453607),(778,100615448510550),(783,129205167055002),(788,864786795765776518),(794,105564794454040),(815,1515673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1872195,get4 s1872195 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1872195 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x41400b818d000d 0x180407b40078016 0xd6c19482950532 0x8dc23385a303ee) (w 0x11842f680a7001e 0x62415282530386 0x43c12e83cd0306 0x12f422d801f09e2)) (q (w 0x1c07080250872 0x11ac2be84688017 0x314123822b041e 0x94231810f07ee) (w 0x5e003801f09e2 0x26404b80e90051 0x23c05b80170a16 0x118422d801f09e2))) (q (q (w 0x10e4011800b057a 0x2e012800701c2 0x11ac1dd81290061 0x2c05d8543001a) (w 0x13c407883b5008a 0x9421c845b003e 0xea005c00701c2 0x118c140822d042e)) (q (w 0x43c2db850f06da 0x94233800b017a 0x340128460801b 0x5e01282bc801b) (w 0x94c00b83cd0045 0x38421c84bd001a 0x5c2006c025000e 0x10e4006801780ee)))) (q (q (q (w 0x2c400380e1004a 0x38421c81830016 0xa4200dc025000e 0x30c2df82a70322) (w 0x38421c817709d2 0x11bc0068467000e 0x8c0fb8017004a 0x39c05884bd057a)) (q (w 0x34233800b021e 0x6c00380e10872 0x2c42d3400d804a 0x9421c800b001a) (w 0x14ca006c00701c2 0x10405980b1005a 0x2c07080250872 0x1c00f84f1001a))) (q (q (w 0x3ca005c00d001e 0xbd404985890406 0x2c0f180650256 0x352006c00f000e) (w 0x24c055817102aa 0x2c006800f015a 0x64115859c801b 0xe4c21781030aa2)) (q (w 0x10b42128427046e 0x2c04a810f05ea 0x342af8131000e 0x1c17a80f30006) (w 0xd5417d824e8007 0x10bc142829b0702 0x1b403c816b0a9a 0x10940fb800b0006))))) (q (q (q (q (w 0x3400382f5085a 0x18a2001c0e7021e 0x1c00580030ad2 0xda001c00b034a) (w 0xbd40558537013e 0xc006800b000e 0xc03d80048007 0x2a001c00d0016)) (q (w 0x14bc10940058a36 0x7dc14284950536 0xd0c0e183990142 0x137408783dd0c2a) (w 0xa44073807d00da 0x5ac00580030bbe 0x2c1e2800d000a 0x5e002816b0006))) (q (q (w 0x7dc11b80670941 0xd0c0e180a90142 0x140c2c283dd0c2a 0x39c00b808f013e) (w 0xc26e800d021e 0xe002807d0016 0xc0b781350015 0x84c29580148007)) (q (w 0x161428184eb0042 0x1b403e8169016a 0x2c04f8003021e 0xac0378000800b) (w 0xb44128845f0026 0x155428683950442 0xa141b2836306a2 0xe6400a8237041e)))) (q (q (q (w 0x9428183390ac2 0x2c04e809f01c2 0x9c08781f7000e 0x117c02a82208003) (w 0x94107828505a2 0x43c0fb800701c2 0x197c029400d804e 0xe5400640138006)) (q (w 0xd941b183510aaa 0x83c03380df01ba 0x3611b810f03ee 0x4c05f852509a9) (w 0x7c00683e90812 0x4008809b011e 0x27c14980950152 0xc32f800b000e))) (q (q (w 0x102413b84d4801b 0xd84137826b041e 0x8dc006821306ae 0x254054809b011e) (w 0x43c005809f0526 0x12bc06683c0801b 0x124264810f045a 0x2a4000800d01d2)) (q (w 0x27c001865f012a 0x1a2000c2930016 0x1c00280010126 0x9642fc40018016) (w 0x60c11f84350032 0x7dc00f80a501ce 0xc32f8635021e 0x2c00382f501e6)))))) (q (q (q (q (w 0xbd42928428800b 0xc32f8635017e 0xbea006c007003e 0x3400380030cbe) (w 0x165c21383f3000a 0x27c04782f50002 0x6003800b0136 0x1c17a800f0859)) (q (w 0x91c26940058002 0x132c203820f017e 0x24406484df07ce 0x7c087807d0092) (w 0x26c04780030cbe 0xd0a006c0070016 0x2c04e809f001e 0x3406482de8023))) (q (q (w 0x14008807d0092 0x4001865f0016 0x1a4077842c800b 0x8419b8585014a) (w 0xbd400080050126 0x1c005809d013e 0xc6c02882d08003 0x47c0d8815101f2)) (q (w 0x12fc142800b021e 0x32405284c70982 0x12407480090122 0x109424986150976) (w 0x23c04f809d0002 0xc003800b05ea 0xc1cf800a8003 0x6c406340018002)))) (q (w 0x9cc00580e3015e 0xe00380e10002 0xbe41dd80470181 0xa44115844f045a) (w 0x9cc057861f0a4e 0x43c00580e30a46 0x400380e1088a 0x400780028003))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h40 h55 h59 h61 h79 h90 h95 h111 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s1872195 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1828 98),(R Z3950 u107 107),(R (R u1 Z18 1) u2 2)⟩,⟨Z565,(R (R Z2458 u47 47) u64 64),Z4073,Z565⟩,⟨Z1065,(R u90 Z3010 90),Z1065,Z1065⟩,⟨(R u90 Z1423 90),Z3791,(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1984 u47 47) u55 55),Z4021,(R u65 Z129 65)⟩,⟨(R Z669 u109 109),(R (R Z2642 u119 119) u123 123),Z4094,(R Z669 u109 109)⟩,⟨Z1182,Z3321,Z1182,Z1182⟩,⟨Z1503,Z3863,Z1503,Z1503⟩⟩,⟨⟨Z307,(R u98 Z2148 98),(R Z4038 u103 103),Z307⟩,⟨Z790,(R (R Z2750 u119 119) u125 125),(R Z4119 u107 107),Z790⟩,⟨Z1274,Z3560,Z1274,Z1274⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z3908 u109 109),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2270 u107 107) u112 112),(R Z4055 u109 109),(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2933 u59 59) u61 61),Z4159,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u31 Z1347 31),Z3735,(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z3929 u107 107),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1841 98),Z3956,(R u65 Z28 65)⟩,⟨Z614,Z2525,Z4077,Z614⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z3118 u123 123) u128 128),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u90 Z1432 90),Z3808,(R u90 Z1432 90),(R u90 Z1432 90)⟩⟩,⟨⟨Z194,(R u40 Z2017 40),(R Z4025 u112 112),Z194⟩,⟨Z720,Z2678,Z4100,Z720⟩,⟨Z1218,Z3335,Z1218,Z1218⟩,⟨(R u90 Z1527 90),Z3875,(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z2161 98),Z4042,(R u79 Z343 79)⟩,⟨Z795,Z2781,(R (R Z4124 u109 109) u112 112),Z795⟩,⟨(R u90 (R u82 Z1319 82) 90),Z3632,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R Z1632 u64 64),Z3914,(R Z1632 u64 64),(R Z1632 u64 64)⟩⟩,⟨⟨Z460,(R (R Z2297 u47 47) u61 61),Z4060,Z460⟩,⟨Z960,(R (R Z2960 u123 123) u125 125),Z960,Z960⟩,⟨Z1375,Z3741,Z1375,Z1375⟩,⟨(R u98 Z1730 98),Z3935,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩⟩,⟨⟨⟨Z88,Z1867,Z3983,Z88⟩,⟨Z625,(R u34 (R u18 Z2551 18) 34),(R Z4081 u107 107),Z625⟩,⟨Z1156,Z3177,Z1156,Z1156⟩,⟨Z1447,Z3833,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z226 65),(R u40 Z2031 40),Z4030,(R u65 Z226 65)⟩,⟨(R u111 (R u79 Z757 79) 111),(R (R Z2699 u84 84) u114 114),(R (R Z4105 u103 103) u112 112),(R u111 (R u79 Z757 79) 111)⟩,⟨Z1235,Z3439,Z1235,Z1235⟩,⟨(R u90 Z1533 90),Z3900,(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩,⟨⟨Z406,(R (R Z2196 u47 47) u59 59),Z4047,Z406⟩,⟨(R u79 Z805 79),(R (R Z2805 u86 86) u114 114),(R Z4132 u109 109),(R u79 Z805 79)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z3684,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3918,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨Z521,Z2329,Z4064,Z521⟩,⟨(R (R Z966 u81 81) u84 84),Z2965,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3760,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3941,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1936 98),Z4017,(R u65 Z125 65)⟩,⟨(R u79 Z646 79),(R (R Z2619 u55 55) u59 59),(R Z4086 u112 112),(R u79 Z646 79)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z3225 u125 125) u128 128),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3854,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z238 65),Z2077,Z4034,(R u65 Z238 65)⟩,⟨(R u111 (R u79 Z765 79) 111),(R (R Z2726 u55 55) u61 61),(R Z4113 u103 103),(R u111 (R u79 Z765 79) 111)⟩,⟨(R u90 Z1265 90),Z3488,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z1542,Z3904,Z1542,Z1542⟩⟩,⟨⟨(R u65 Z440 65),Z2233,Z4051,(R u65 Z440 65)⟩,⟨(R u79 Z811 79),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4138 u112 112),(R u79 Z811 79)⟩,⟨(R u90 Z1337 90),Z3719,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3925,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u79 Z544 79),Z2339,(R Z4068 u107 107),(R u79 Z544 79)⟩,⟨Z1023,Z2977,Z1023,Z1023⟩,⟨Z1401,Z3765,Z1401,Z1401⟩,⟨Z1764,Z3946,Z1764,Z1764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1829 98),(R Z3951 u109 109),(R u65 Z24 65)⟩,⟨Z569,Z2488,Z4074,Z569⟩,⟨Z1069,Z3071,Z1069,Z1069⟩,⟨(R u90 Z1424 90),Z3801,(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩,⟨⟨(R u65 Z130 65),(R u40 Z2013 40),(R Z4022 u103 103),(R u65 Z130 65)⟩,⟨Z671,(R (R Z2646 u119 119) u123 123),Z4095,Z671⟩,⟨Z1199,Z3323,Z1199,Z1199⟩,⟨Z1504,Z3866,Z1504,Z1504⟩⟩,⟨⟨Z332,(R u98 Z2151 98),(R Z4039 u107 107),Z332⟩,⟨Z792,(R (R Z2752 u119 119) u125 125),(R Z4120 u107 107),Z792⟩,⟨Z1277,Z3613,Z1277,Z1277⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z3909 u112 112),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2271 u107 107) u112 112),(R Z4056 u112 112),(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2935 u59 59) u61 61),Z4166,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u31 Z1353 31),Z3737,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z3930 u109 109),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1852,Z3958,(R u65 Z30 65)⟩,⟨Z615,(R (R Z2537 u81 81) u114 114),Z4078,Z615⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z3119 u123 123) u128 128),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u90 Z1433 90),Z3809,(R u90 Z1433 90),(R u90 Z1433 90)⟩⟩,⟨⟨(R u1 Z206 1),(R u40 Z2019 40),Z4026,(R u1 Z206 1)⟩,⟨(R u79 Z751 79),Z2679,Z4101,(R u79 Z751 79)⟩,⟨Z1228,Z3337,Z1228,Z1228⟩,⟨Z1529,Z3881,Z1529,Z1529⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z2191 u47 47) u59 59),Z4044,(R Z402 u104 104)⟩,⟨Z796,Z2782,(R Z4127 u109 109),Z796⟩,⟨(R u90 (R u82 Z1322 82) 90),Z3641,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z1646,Z3915,Z1646,Z1646⟩⟩,⟨⟨(R Z507 u66 66),(R (R Z2299 u47 47) u61 61),Z4061,(R Z507 u66 66)⟩,⟨Z961,(R (R Z2961 u123 123) u125 125),Z961,Z961⟩,⟨Z1381,Z3756,Z1381,Z1381⟩,⟨(R u98 Z1735 98),Z3936,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1875,Z3985,(R u1 Z99 1)⟩,⟨Z627,Z2594,(R Z4082 u107 107),Z627⟩,⟨Z1158,(R (R Z3198 u61 61) u64 64),Z1158,Z1158⟩,⟨Z1481,Z3835,Z1481,Z1481⟩⟩,⟨⟨(R u65 Z231 65),Z2064,Z4031,(R u65 Z231 65)⟩,⟨(R u111 (R u79 Z759 79) 111),Z2700,(R Z4110 u103 103),(R u111 (R u79 Z759 79) 111)⟩,⟨(R Z1256 u26 26),Z3445,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z1536,Z3901,Z1536,Z1536⟩⟩,⟨⟨(R u1 Z417 1),Z2223,Z4048,(R u1 Z417 1)⟩,⟨(R u79 Z806 79),Z2898,(R Z4135 u112 112),(R u79 Z806 79)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z3686,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3922,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨Z522,Z2330,Z4065,Z522⟩,⟨(R (R Z967 u81 81) u84 84),Z2966,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3762,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1746,Z3943,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1937 98),Z4018,(R u65 Z126 65)⟩,⟨(R u79 Z647 79),(R (R Z2620 u55 55) u59 59),Z4089,(R u79 Z647 79)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z3226 u125 125) u128 128),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3858,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z2111 u107 107) u109 109),Z4035,(R u65 Z239 65)⟩,⟨(R (R u79 Z771 79) u95 95),Z2733,(R (R Z4114 u107 107) u109 109),(R (R u79 Z771 79) u95 95)⟩,⟨(R u90 Z1267 90),Z3517,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z3905,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩⟩,⟨⟨(R u65 Z443 65),Z2242,Z4052,(R u65 Z443 65)⟩,⟨(R Z829 u112 112),(R (R Z2911 u104 104) u128 128),(R Z4139 u112 112),(R Z829 u112 112)⟩,⟨Z1341,Z3721,Z1341,Z1341⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3926,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u79 Z550 79),Z2345,(R Z4069 u109 109),(R u79 Z550 79)⟩,⟨Z1044,(R u90 Z2995 90),Z1044,Z1044⟩,⟨Z1404,Z3784,Z1404,Z1404⟩,⟨(R (R Z1794 u103 103) u107 107),Z3947,(R (R Z1794 u103 103) u107 107),(R (R Z1794 u103 103) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1839 98),(R Z3952 u112 112),(R u65 Z25 65)⟩,⟨Z590,Z2499,Z4075,Z590⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z3094 u59 59) u64 64),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1426,Z3803,Z1426,Z1426⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u40 Z2014 40),(R Z4023 u107 107),(R (R Z190 u66 66) u84 84)⟩,⟨Z674,Z2647,Z4096,Z674⟩,⟨Z1216,Z3325,Z1216,Z1216⟩,⟨Z1510,Z3873,Z1510,Z1510⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z2154 98),(R Z4040 u109 109),(R u79 Z334 79)⟩,⟨Z793,Z2753,(R Z4122 u107 107),Z793⟩,⟨Z1280,Z3619,Z1280,Z1280⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3912,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2272 u107 107) u112 112),Z4057,(R u65 Z452 65)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R (R Z2938 u59 59) u61 61),(R (R u18 (R Z900 u2 2) 18) u26 26),(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R u31 Z1358 31),Z3738,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z3931 u112 112),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1854,Z3960,(R u65 Z32 65)⟩,⟨Z616,(R (R Z2538 u81 81) u114 114),(R Z4079 u103 103),Z616⟩,⟨(R u18 Z1083 18),(R (R Z3120 u123 123) u128 128),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u90 Z1436 90),Z3823,(R u90 Z1436 90),(R u90 Z1436 90)⟩⟩,⟨⟨(R u1 Z211 1),(R u40 Z2020 40),Z4028,(R u1 Z211 1)⟩,⟨(R u79 Z752 79),(R (R Z2696 u84 84) u114 114),(R (R Z4103 u103 103) u107 107),(R u79 Z752 79)⟩,⟨(R (R Z1231 u84 84) u86 86),Z3339,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z1530,Z3895,Z1530,Z1530⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z2193 u47 47) u59 59),Z4045,(R Z403 u104 104)⟩,⟨Z797,(R (R Z2802 u86 86) u114 114),(R Z4129 u109 109),Z797⟩,⟨(R u90 (R u82 Z1323 82) 90),Z3670,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3916,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z512,(R (R Z2300 u47 47) u61 61),Z4062,Z512⟩,⟨Z962,(R Z2962 u123 123),Z962,Z962⟩,⟨(R Z1388 u95 95),Z3758,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u98 Z1736 98),Z3938,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1900 u103 103) u109 109),Z3987,(R u1 Z103 1)⟩,⟨(R Z639 u15 15),(R (R Z2615 u55 55) u59 59),(R Z4084 u109 109),(R Z639 u15 15)⟩,⟨Z1161,(R (R Z3200 u61 61) u64 64),Z1161,Z1161⟩,⟨Z1490,Z3837,Z1490,Z1490⟩⟩,⟨⟨(R u65 Z232 65),Z2065,Z4032,(R u65 Z232 65)⟩,⟨(R u79 Z761 79),(R (R Z2721 u55 55) u61 61),(R Z4111 u103 103),(R u79 Z761 79)⟩,⟨(R u90 Z1262 90),Z3449,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u90 Z1538 90),Z3902,(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩,⟨⟨(R u1 Z420 1),Z2229,Z4049,(R u1 Z420 1)⟩,⟨(R u79 Z808 79),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4136 u112 112),(R u79 Z808 79)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z3716,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z1659,Z3923,Z1659,Z1659⟩⟩,⟨⟨(R u79 Z539 79),Z2332,Z4066,(R u79 Z539 79)⟩,⟨(R u18 Z972 18),Z2968,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3763,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1751,Z3944,Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1948 98),Z4019,(R u65 Z127 65)⟩,⟨(R u79 Z656 79),Z2624,Z4092,(R u79 Z656 79)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z3227 u125 125) u128 128),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3860,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z2112 u107 107) u109 109),Z4036,(R (R Z298 u66 66) u86 86)⟩,⟨Z777,(R (R Z2747 u119 119) u125 125),(R (R Z4115 u107 107) u112 112),Z777⟩,⟨(R u90 Z1268 90),Z3553,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z3906 u103 103),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩⟩,⟨⟨(R u65 Z446 65),Z2265,(R Z4053 u103 103),(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2912,(R Z4140 u112 112),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u31 Z1342 31),Z3722,(R u31 Z1342 31),(R u31 Z1342 31)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3927,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z2377 u109 109) u112 112),(R Z4070 u112 112),(R u79 Z555 79)⟩,⟨Z1063,(R u90 Z2998 90),Z1063,Z1063⟩,⟨Z1413,Z3786,Z1413,Z1413⟩,⟨(R u34 Z1803 34),Z3948,(R u34 Z1803 34),(R u34 Z1803 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u98 Z1840 98),Z3955,(R u65 Z27 65)⟩,⟨Z612,Z2512,Z4076,Z612⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z3096 u59 59) u64 64),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1427,Z3806,Z1427,Z1427⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u40 Z2016 40),(R Z4024 u109 109),(R (R Z191 u66 66) u84 84)⟩,⟨Z694,Z2652,Z4098,Z694⟩,⟨Z1217,Z3327,Z1217,Z1217⟩,⟨Z1516,Z3874,Z1516,Z1516⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z2160 98),(R Z4041 u112 112),(R u79 Z340 79)⟩,⟨Z794,Z2755,(R Z4123 u107 107),Z794⟩,⟨(R u90 (R u82 Z1316 82) 90),Z3620,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z1606,Z3913,Z1606,Z1606⟩⟩,⟨⟨Z455,(R (R Z2274 u107 107) u112 112),Z4059,Z455⟩,⟨Z917,(R (R Z2959 u123 123) u125 125),Z917,Z917⟩,⟨Z1369,Z3739,Z1369,Z1369⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3934,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1866,Z3981,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z618,(R (R Z2539 u81 81) u114 114),(R Z4080 u103 103),Z618⟩,⟨Z1129,(R (R Z3122 u123 123) u128 128),Z1129,Z1129⟩,⟨Z1439,Z3830,Z1439,Z1439⟩⟩,⟨⟨(R u1 Z212 1),(R u40 Z2021 40),Z4029,(R u1 Z212 1)⟩,⟨(R u111 (R u79 Z754 79) 111),(R (R Z2697 u84 84) u114 114),(R (R Z4104 u103 103) u109 109),(R u111 (R u79 Z754 79) 111)⟩,⟨(R (R Z1234 u84 84) u86 86),Z3341,(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨(R u90 Z1532 90),Z3896,(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z2195 u47 47) u59 59),Z4046,(R Z404 u104 104)⟩,⟨(R u79 Z804 79),(R (R Z2804 u86 86) u114 114),(R Z4130 u109 109),(R u79 Z804 79)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z3682,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3917,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z516,(R (R Z2302 u47 47) u61 61),Z4063,Z516⟩,⟨Z963,(R (R Z2964 u123 123) u125 125),Z963,Z963⟩,⟨(R (R Z1389 u95 95) u123 123),Z3759,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1739 98),Z3939,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u40 (R u34 Z1906 34) 40),Z3990,(R u65 Z117 65)⟩,⟨(R u79 Z645 79),(R (R Z2616 u55 55) u59 59),(R Z4085 u112 112),(R u79 Z645 79)⟩,⟨Z1167,(R (R Z3201 u61 61) u64 64),Z1167,Z1167⟩,⟨(R (R Z1495 u95 95) u125 125),Z3840,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z237 65),Z2076,Z4033,(R u65 Z237 65)⟩,⟨(R u111 (R u79 Z763 79) 111),(R (R Z2724 u55 55) u61 61),(R Z4112 u103 103),(R u111 (R u79 Z763 79) 111)⟩,⟨(R u90 Z1264 90),Z3458,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u90 Z1539 90),Z3903,(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩,⟨⟨(R u65 Z437 65),Z2230,Z4050,(R u65 Z437 65)⟩,⟨(R u79 Z809 79),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4137 u112 112),(R u79 Z809 79)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z3718,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3924,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u79 Z543 79),Z2333,(R Z4067 u103 103),(R u79 Z543 79)⟩,⟨(R u18 Z985 18),Z2971,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1394,Z3764,Z1394,Z1394⟩,⟨Z1763,Z3945,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u40 Z1959 40),Z4020,(R u65 Z128 65)⟩,⟨(R u79 Z658 79),(R (R Z2641 u119 119) u123 123),Z4093,(R u79 Z658 79)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3317,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1500,Z3861,Z1500,Z1500⟩⟩,⟨⟨Z300,(R u98 Z2145 98),Z4037,Z300⟩,⟨Z789,(R (R Z2748 u119 119) u125 125),(R Z4118 u107 107),Z789⟩,⟨Z1273,Z3559,Z1273,Z1273⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z3907 u107 107),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩⟩,⟨⟨(R u65 Z447 65),Z2269,(R Z4054 u107 107),(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2920,Z4153,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1344,Z3733,Z1344,Z1344⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z3928 u103 103),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R Z562 u107 107),(R u40 Z2446 40),Z4071,(R Z562 u107 107)⟩,⟨Z1064,(R u90 Z3004 90),Z1064,Z1064⟩,⟨(R u90 Z1421 90),Z3789,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u98 Z1827 98),(R Z3949 u103 103),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
