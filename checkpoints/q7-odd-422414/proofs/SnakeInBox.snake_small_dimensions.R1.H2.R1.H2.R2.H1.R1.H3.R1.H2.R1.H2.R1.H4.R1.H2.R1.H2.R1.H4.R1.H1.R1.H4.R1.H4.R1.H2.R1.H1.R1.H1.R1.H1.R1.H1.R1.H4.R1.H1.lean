import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2398193 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10469425180) (lf 155655) (lf 155655)) (lf 90067113590792198824411146) (lf 63228026200147) (lf 112434676557187076642734132)) (node (node (lf 9961593089371192508422) (lf 16107044918) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 4094074931) (lf 66526963769429) (lf 3424537)) (node (node (lf 48929945346057) (lf 16643981413) (lf 48929945346057) (lf 48929945346057)) (lf 12685050028) (lf 12987084341976450662432) (lf 3162443)) (node (lf 10805813393) (lf 58829174300683) (lf 1630362445917470762) (lf 3506547))) (node (node (node (lf 4764917767) (lf 442403) (lf 4764917767) (lf 4764917767)) (lf 12684992683) (lf 133605092909203) (lf 13872528070709319761976)) (node (node (lf 6493974569610265067656) (lf 13825065027) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 9002857885867424759956) (lf 12765570287955624935450) (lf 3260711)) (node (node (lf 50029725442067) (lf 16644014200) (lf 50029725442067) (lf 50029725442067)) (lf 811075) (lf 958565) (lf 3424599)) (node (lf 1466531) (lf 1053962173263995018) (lf 68726792478765) (lf 3473789))) (node (node (node (lf 92919001391241) (lf 15704809578) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 16443482325) (lf 8658067577)) (node (node (lf 14161436819) (lf 131955220676686) (lf 14161436819) (lf 14161436819)) (lf 66524279136281) (lf 68725718605901) (lf 3391797)) (node (lf 51129505521691) (lf 98531217785703672605851654) (lf 127008761233574) (lf 3514795)) (node (lf 56628540203047) (lf 1504253957890457670) (lf 1657395039200706608) (lf 9664151568))) (node (node (node (lf 13624369291) (lf 827438) (lf 13624369291) (lf 13624369291)) (lf 131953275011240) (lf 12617996332616565440534) (lf 3293443)) (node (node (lf 30238247673863) (lf 128657491050586) (lf 30238247673863) (lf 30238247673863)) (lf 1414163272303001642) (lf 1008927827197329612) (lf 3408193)) (node (lf 1269911) (lf 7047028807) (lf 132506789404841) (lf 3391851)) (node (lf 89464347826477860678582280) (lf 15101190289) (lf 134706483585203) (lf 10201022488)))) (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (lf 94569476931722) (lf 63228026183699) (lf 136905641074869)) (node (node (lf 113809185431687) (lf 548922) (lf 113809185431687) (lf 113809185431687)) (lf 7852236853) (lf 53332287234073) (lf 3293467)) (node (node (lf 84628054252200188107210760) (lf 133056342933606) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 4094107681) (lf 1859683) (lf 3342667)) (node (lf 15100813457) (lf 120410416455883) (lf 130307900137643) (lf 3309941))) (node (node (node (lf 10134610055) (lf 13825064995) (lf 10134610055) (lf 10134610055)) (lf 11879686285) (lf 1089990970819895442) (lf 136905574121656)) (node (node (lf 5570224147) (lf 15435874371) (lf 5570224147) (lf 5570224147)) (lf 30239992635415) (lf 120410684874907) (lf 3244331)) (node (lf 50031738707979) (lf 1679561) (lf 57731273252903) (lf 3178841)) (node (lf 1384611) (lf 7315628109) (lf 110016382146554406048989228) (lf 3383707))) (node (node (node (lf 1138699) (lf 16241680498) (lf 1138699) (lf 1138699)) (lf 62125695688745) (lf 1761367) (lf 8658034801)) (node (node (lf 46731190542357) (lf 119861129461846) (lf 46731190542357) (lf 46731190542357)) (lf 8120639529) (lf 53332555702301) (lf 3473719)) (node (lf 121506572230805) (lf 127008023060679) (lf 62129454243881) (lf 3342691)) (node (lf 88859811084653856798556166) (lf 13893198023) (lf 132506990739632) (lf 123154966773776))) (node (node (node (lf 86321394720907) (lf 16241279022) (lf 86321394720907) (lf 86321394720907)) (lf 32439284441139) (lf 118211594469526) (lf 3449251)) (node (node (lf 47832446984199) (lf 14630748250) (lf 47832446984199) (lf 47832446984199)) (lf 1548349) (lf 1008927826794610844) (lf 3522881)) (node (lf 1318945) (lf 1646791) (lf 136905372803241) (lf 3244397)) (node (lf 15637749927) (lf 16174915729) (lf 134156727763122) (lf 119856968712216)))) (node (node (node (node (lf 89070240874630) (lf 126454307012636) (lf 89070240874630) (lf 89070240874630)) (lf 4094009387) (lf 120410953392339) (lf 2039929)) (node (node (lf 927820697673220230) (lf 15033172026) (lf 927820697673220230) (lf 927820697673220230)) (lf 12148170901) (lf 103972048137830297449857048) (lf 3178789)) (node (node (lf 101715094462601) (lf 133056611369066) (lf 101715094462601) (lf 101715094462601)) (lf 1441222253529727024) (lf 106994141370980030466244642) (lf 3457359)) (node (lf 123705863905425) (lf 129206375243915) (lf 1062978719843958954) (lf 3408249))) (node (node (node (lf 13355901063) (lf 14630469667) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488486540) (lf 6241820755) (lf 68727329366077)) (node (node (lf 10403094675) (lf 16643981379) (lf 10403094675) (lf 10403094675)) (lf 1396146124410372118) (lf 120960977551514) (lf 3408175)) (node (lf 10537361547) (lf 1630279) (lf 1612345848116068390) (lf 3490139)) (node (lf 1482921) (lf 1810637) (lf 130307900154029) (lf 3506559))) (node (node (node (lf 2885902347) (lf 1335420) (lf 2885902347) (lf 2885902347)) (lf 3288702993) (lf 52232775720983) (lf 1056881)) (node (node (lf 117108525703317) (lf 128657222615126) (lf 117108525703317) (lf 117108525703317)) (lf 101716906541208) (lf 105181121517887267174711324) (lf 3391803)) (node (lf 8117414157133615939724) (lf 118211393151111) (lf 66528037642313) (lf 3457383)) (node (lf 1384489) (lf 113813011087502) (lf 64329148424243) (lf 133050571571216))) (node (node (node (lf 1171471) (lf 548918) (lf 1171471) (lf 1171471)) (lf 63225610002451) (lf 66526426882133) (lf 3383707)) (node (node (lf 10268893319) (lf 131956428636256) (lf 10268893319) (lf 10268893319)) (lf 8389107771) (lf 6376087639) (lf 3227973)) (node (lf 2214830097) (lf 1646729) (lf 1117020816129196200) (lf 3408241)) (node (lf 15637749897) (lf 16175079569) (lf 66528306159701) (lf 128653061865496)))) (node (node (node (node (lf 1543626759) (lf 136349911810076) (lf 1543626759) (lf 1543626759)) (lf 7315267629) (lf 120410819158163) (lf 66527500640313)) (node (node (lf 79724190736521) (lf 16107044922) (lf 79724190736521) (lf 79724190736521)) (lf 16443187381) (lf 51133398278171) (lf 3309861)) (node (node (lf 828746454143238280) (lf 136355548954736) (lf 828746454143238280) (lf 828746454143238280)) (lf 11806492700915523780640) (lf 133056612294818) (lf 3293523)) (node (lf 417827) (lf 129207314768011) (lf 68727060930667) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 1335397) (lf 22541666230281) (lf 22541666230281)) (lf 1360113478899417126) (lf 7852499029) (lf 14020102025498824769596)) (node (node (lf 12013723795) (lf 123159127523406) (lf 12013723795) (lf 12013723795)) (lf 3825655849) (lf 53332555817037) (lf 3522863)) (node (lf 14698111123) (lf 47834057990151) (lf 127558852821158) (lf 3375457)) (node (lf 30239724216359) (lf 15906480269) (lf 1974385) (lf 9663963152))) (node (node (node (lf 13624254603) (lf 13825065006) (lf 13624254603) (lf 13624254603)) (lf 7583703057) (lf 12617996333166656897094) (lf 3195139)) (node (node (lf 954862087519248530) (lf 14362312790) (lf 954862087519248530) (lf 954862087519248530)) (lf 33539064487979) (lf 121510733455517) (lf 3522875)) (node (lf 1319067) (lf 1035941177416278150) (lf 108807751456828358694338600) (lf 3228009)) (node (lf 3825606697) (lf 15101190345) (lf 1666395641519685682) (lf 10200834072))) (node (node (node (lf 43431850270727) (lf 15033172022) (lf 43431850270727) (lf 43431850270727)) (lf 98968060313746) (lf 53332287348761) (lf 3375377)) (node (node (lf 14429642887) (lf 15435874405) (lf 14429642887) (lf 14429642887)) (lf 8389107765) (lf 53332555800609) (lf 3162439)) (node (lf 6509830169) (lf 58829174317131) (lf 59930565173291) (lf 3539313)) (node (lf 58827026571307) (lf 1080987069563076752) (lf 68727597867093) (lf 10201563160))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10469457948) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90068884478223274941366282) (lf 63228026216531) (lf 136905641320661)) (node (node (lf 9731956875) (lf 16241279030) (lf 9731956875) (lf 9731956875)) (lf 7852171315) (lf 53332287332377) (lf 3162395)) (node (node (lf 48929945329673) (lf 1015909) (lf 48929945329673) (lf 48929945329673)) (lf 12685050012) (lf 12987084341976316444704) (lf 3244363)) (node (lf 15100813469) (lf 99739700883462732043010058) (lf 1630362445917274154) (lf 3539315))) (node (node (node (lf 4765048839) (lf 1335350) (lf 4765048839) (lf 4765048839)) (lf 11611234445) (lf 133605361344659) (lf 16712106216)) (node (node (lf 1204243) (lf 14362001475) (lf 1204243) (lf 1204243)) (lf 31339772796967) (lf 12765570287405265141786) (lf 3309863)) (node (lf 32437539397643) (lf 630857) (lf 1892455) (lf 3473751)) (node (lf 1859747) (lf 1679437) (lf 68727060930637) (lf 3506557))) (node (node (node (lf 110511187435657) (lf 16107044899) (lf 110511187435657) (lf 110511187435657)) (lf 3288719405) (lf 14832803989) (lf 8658067569)) (node (node (lf 7748434236364146507923) (lf 133054732320846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825639449) (lf 68725718605853) (lf 3359031)) (node (lf 51129237020685) (lf 98531217821732469624815622) (lf 1908841) (lf 3539297)) (node (lf 56628003266567) (lf 1504253957890457614) (lf 1657395039200673840) (lf 113259361976336))) (node (node (node (lf 13624500363) (lf 15435874350) (lf 13624500363) (lf 13624500363)) (lf 131953275011216) (lf 118211661586583) (lf 3326211)) (node (node (lf 47830433718279) (lf 131956025983066) (lf 47830433718279) (lf 47830433718279)) (lf 1414163272303001626) (lf 1008927827197329564) (lf 3440961)) (node (lf 1269903) (lf 7047159881) (lf 136904835915977) (lf 3457387)) (node (lf 11879653543) (lf 16174932113) (lf 133605898215603) (lf 10201096216)))) (node (node (node (node (lf 1204363) (lf 119857237147676) (lf 1204363) (lf 1204363)) (lf 128654404575394) (lf 102157552558725185994768402) (lf 136355885498580)) (node (node (lf 13892722831) (lf 13825065018) (lf 13892722831) (lf 13892722831)) (lf 93091568025198314593337364) (lf 66526963769369) (lf 3326235)) (node (node (lf 84628054252200188107194376) (lf 136354877866086) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 4094042145) (lf 63229100089443) (lf 3359055)) (node (lf 88521223381137) (lf 129206509478091) (lf 129207851638955) (lf 3342709))) (node (node (node (lf 11208351879) (lf 13825761358) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 1089990970954113170) (lf 16712007864)) (node (node (lf 3422773267) (lf 15704342595) (lf 3422773267) (lf 3422773267)) (lf 1396146674501828646) (lf 120960977617098) (lf 3309867)) (node (lf 10404224881745549475850) (lf 1745097) (lf 56631493189671) (lf 3359067)) (node (lf 1417379) (lf 1679563) (lf 110016824868412175078228012) (lf 3408255))) (node (node (node (lf 1812062219) (lf 16643981347) (lf 1812062219) (lf 1812062219)) (lf 3288719377) (lf 52232775721043) (lf 8658034785)) (node (node (lf 86321931657363) (lf 123159664394326) (lf 86321931657363) (lf 86321931657363)) (lf 8120639513) (lf 68725987057693) (lf 3506487)) (node (lf 6936696433977169445004) (lf 118210990497927) (lf 66527500755017) (lf 3359079)) (node (lf 127004935774343) (lf 13893197967) (lf 1990771) (lf 126453501706256))) (node (node (node (lf 95117487743115) (lf 16643981358) (lf 95117487743115) (lf 95117487743115)) (lf 63225610018867) (lf 14430027926) (lf 3482023)) (node (node (lf 10256777027746147745798) (lf 15033213024) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 4094124085) (lf 6510338139) (lf 3547567)) (node (lf 18143888220177) (lf 15638012103) (lf 132506789159081) (lf 3309933)) (node (lf 12416589993) (lf 16175079625) (lf 133605831098546) (lf 123155503644696)))) (node (node (node (node (lf 1105927) (lf 128653330300956) (lf 1105927) (lf 1105927)) (lf 3020251149) (lf 133605092925651) (lf 66528306077785)) (node (node (lf 10035244966473436872716) (lf 827450) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 16443154611) (lf 1794139) (lf 3195173)) (node (node (lf 6789122479188201341064) (lf 136355146301546) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1441222253529727008) (lf 133606435250403) (lf 3490127)) (node (lf 1335331) (lf 129207314800843) (lf 129758144315562) (lf 3424633))) (node (node (node (lf 13356032135) (lf 14631067738) (lf 13356032135) (lf 13356032135)) (lf 26941189349415) (lf 7852433491) (lf 68727329235005)) (node (node (lf 12013707411) (lf 1015875) (lf 12013707411) (lf 12013707411)) (lf 1515577) (lf 120410617757850) (lf 3440943)) (node (lf 14698127515) (lf 47834058006599) (lf 1612345298024710182) (lf 3244381)) (node (lf 1482925) (lf 1941709) (lf 131957302051020) (lf 3539327))) (node (node (node (lf 5033385995) (lf 442414) (lf 5033385995) (lf 5033385995)) (lf 7583703085) (lf 48934106488855) (lf 1056865)) (node (node (lf 117110136348821) (lf 131955757547606) (lf 117110136348821) (lf 117110136348821)) (lf 136351858458792) (lf 123709890978005) (lf 3440955)) (node (lf 8117414155484147122316) (lf 127007486173319) (lf 66528037642281) (lf 3506535)) (node (lf 3288670247) (lf 15101190349) (lf 63228563054643) (lf 136349106503696))) (node (node (node (lf 25839664226315) (lf 13825065014) (lf 25839664226315) (lf 25839664226315)) (lf 92487031301390908245950482) (lf 48934106603545) (lf 3293449)) (node (node (lf 14429659287) (lf 133055940280416) (lf 14429659287) (lf 14429659287)) (lf 68723570860085) (lf 6376087631) (lf 3260741)) (node (lf 6509830173) (lf 15638012041) (lf 1117024664621220008) (lf 3441009)) (node (lf 8560118009301034123400) (lf 1080987069697327304) (lf 66528306159669) (lf 131951596797976)))) (node (node (node (node (lf 2617368583) (lf 10469998620) (lf 2617368583) (lf 2617368583)) (lf 7315365933) (lf 133604958691475) (lf 13872528070710125199448)) (node (node (lf 88520417992841) (lf 16241279034) (lf 88520417992841) (lf 88520417992841)) (lf 12685058197) (lf 50033349713947) (lf 3326245)) (node (node (lf 828750302635278472) (lf 16107143280) (lf 828750302635278472) (lf 828750302635278472)) (lf 581699) (lf 827491) (lf 3342675)) (node (lf 811043) (lf 1053962173398221003) (lf 62129722712141) (lf 3375485))) (node (node (node (lf 40133852274697) (lf 15435874339) (lf 40133852274697) (lf 40133852274697)) (lf 1360113478899417102) (lf 14832804051) (lf 14020102025498287898684)) (node (node (lf 14161207443) (lf 13825253454) (lf 14161207443) (lf 14161207443)) (lf 3825655833) (lf 68725987057755) (lf 3162419)) (node (lf 14698111115) (lf 56630151012359) (lf 1044962122311188646) (lf 3408225)) (node (lf 56628003282983) (lf 1695823) (lf 62129722695729) (lf 10939924496))) (node (node (node (lf 11476787339) (lf 14362001454) (lf 11476787339) (lf 11476787339)) (lf 132503030833297) (lf 12617996333166656897046) (lf 3227907)) (node (node (lf 1237015) (lf 123159932829786) (lf 1237015) (lf 1237015)) (lf 33539064487963) (lf 121510733389981) (lf 3277117)) (node (lf 1319063) (lf 1035945575462789254) (lf 108807751488355205353373736) (lf 3309929)) (node (lf 7046832169) (lf 16174932169) (lf 1666395090623021106) (lf 10939990040))) (node (node (node (lf 43433863553039) (lf 827446) (lf 43433863553039) (lf 43433863553039)) (lf 133052920774802) (lf 66526426882121) (lf 3457297)) (node (node (lf 963853893275631750) (lf 15704342629) (lf 963853893275631750) (lf 963853893275631750)) (lf 8389107757) (lf 12987084341976450695256) (lf 3211591)) (node (lf 6509830161) (lf 58829979623499) (lf 59930564976683) (lf 3359091)) (node (lf 32438747488267) (lf 1728595) (lf 68727597867061) (lf 10469269532))))) (node (node (node (node (node (lf 1138823) (lf 10469531676) (lf 1138823) (lf 1138823)) (lf 90068884532266470469812234) (lf 50033618214931) (lf 136905641320629)) (node (node (lf 113809185431691) (lf 16643981366) (lf 113809185431691) (lf 113809185431691)) (lf 4094107701) (lf 66526426865689) (lf 3244315)) (node (node (lf 84626873552489231146975240) (lf 128658296356966) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12684984476) (lf 15101304993) (lf 3260747)) (node (lf 10805780625) (lf 99740291179273090748661770) (lf 1630361895557480490) (lf 3178869))) (node (node (node (lf 9597689991) (lf 475171) (lf 9597689991) (lf 9597689991)) (lf 15906218155) (lf 981902380739747986) (lf 136905574121656)) (node (node (lf 1812127763) (lf 14630469699) (lf 1812127763) (lf 1812127763)) (lf 31339772796951) (lf 121510733439179) (lf 3457321)) (node (lf 50031738724379) (lf 696393) (lf 57731273482311) (lf 3490135)) (node (lf 434217) (lf 6241755211) (lf 68727060930605) (lf 3539325))) (node (node (node (lf 900812294115631238) (lf 16107462768) (lf 900812294115631238) (lf 900812294115631238)) (lf 62125695688749) (lf 16443416725) (lf 8658067553)) (node (node (lf 15944596496403) (lf 136353267253326) (lf 15944596496403) (lf 15944596496403)) (lf 8120639541) (lf 68725987057749) (lf 3408183)) (node (lf 85837127663781805736230924) (lf 118211393167559) (lf 66528037642343) (lf 3162467)) (node (lf 56628540137479) (lf 1504253957890424846) (lf 16175177961) (lf 117657408552976))) (node (node (node (lf 7453250302387237781643) (lf 15704342574) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 131953274978448) (lf 14430126278) (lf 3350935)) (node (node (lf 47832447000599) (lf 133055537627226) (lf 47832447000599) (lf 47832447000599)) (lf 1414163272302936090) (lf 1008927827197264028) (lf 3473729)) (node (lf 1237135) (lf 5973286921) (lf 136904835915945) (lf 3506539)) (node (lf 12416524455) (lf 16175079629) (lf 134156727894226) (lf 113259898847256)))) (node (node (node (node (lf 1335435) (lf 123155772080156) (lf 1335435) (lf 1335435)) (lf 1417261) (lf 102158438002440724053245970) (lf 134706416484532)) (node (node (lf 13892706443) (lf 14362001466) (lf 13892706443) (lf 13892706443)) (lf 12416622771) (lf 66526426767385) (lf 3391773)) (node (node (lf 84122774184073) (lf 15436054630) (lf 84122774184073) (lf 84122774184073)) (lf 3825606689) (lf 106993846205060452603936802) (lf 3408207)) (node (lf 123705863938201) (lf 129207314784459) (lf 129758144512202) (lf 3252619))) (node (node (node (lf 13355835527) (lf 14362001443) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 1744981) (lf 136905574121656)) (node (node (lf 5570256915) (lf 16107044931) (lf 5570256915) (lf 5570256915)) (lf 1396146674501828630) (lf 990912328639266970) (lf 3326251)) (node (lf 10404368996933625331722) (lf 1745101) (lf 1612345848116297798) (lf 3391835)) (node (lf 1482915) (lf 14832738507) (lf 132507057873101) (lf 3441023))) (node (node (node (lf 2885804043) (lf 16644333688) (lf 2885804043) (lf 2885804043)) (lf 7583703087) (lf 48934106587207) (lf 1056889)) (node (node (lf 117108257235091) (lf 14362124374) (lf 117108257235091) (lf 117108257235091)) (lf 136901614280857) (lf 68725718556701) (lf 3522871)) (node (lf 8117288054694580748428) (lf 127007083520135) (lf 66527500754985) (lf 3408231)) (node (lf 92370185240710) (lf 13893165199) (lf 64329148555347) (lf 128652524994576))) (node (node (node (lf 95118293082253) (lf 1015854) (lf 95118293082253) (lf 95118293082253)) (lf 32439284424723) (lf 118211594469526) (lf 3514795)) (node (node (lf 10268893331) (lf 126458870415456) (lf 10268893331) (lf 10268893331)) (lf 4094124077) (lf 6510338135) (lf 3178821)) (node (lf 2214830105) (lf 13490512009) (lf 1117024664621465800) (lf 3285391)) (node (lf 12416524425) (lf 15101141137) (lf 2007157) (lf 10201374744)))) (node (node (node (node (lf 1006706695) (lf 131951865233436) (lf 1006706695) (lf 1006706695)) (lf 7315234859) (lf 118211795902611) (lf 66528306077753)) (node (node (lf 10035244966473436872712) (lf 15435874362) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 12685090997) (lf 52233044189267) (lf 3227941)) (node (node (lf 720660063086346376) (lf 15704490090) (lf 720660063086346376) (lf 720660063086346376)) (lf 1441222253529661472) (lf 128658297348258) (lf 3162451)) (node (lf 319523) (lf 120410416439435) (lf 129207784521898) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 15033172003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189349391) (lf 6241853525) (lf 14020102025498824900700)) (node (node (lf 14161191059) (lf 117661569302606) (lf 14161191059) (lf 14161191059)) (lf 3825655861) (lf 1810525) (lf 3457327)) (node (lf 120407060603027) (lf 56630151028807) (lf 128108608643271) (lf 3342685)) (node (lf 98967590600866) (lf 1679501) (lf 130307833036972) (lf 83572547584016))) (node (node (node (lf 5033517067) (lf 475182) (lf 5033517067) (lf 5033517067)) (lf 3288670225) (lf 52232641470487) (lf 3162371)) (node (node (lf 954848893111279762) (lf 133055269191766) (lf 954848893111279762) (lf 954848893111279762)) (lf 136351858458776) (lf 123709890977997) (lf 3473723)) (node (lf 8117414157133615890572) (lf 127008023044231) (lf 62129453998121) (lf 3539303)) (node (lf 2751782921) (lf 16174932173) (lf 1666395641519816786) (lf 9664692240))) (node (node (node (lf 43431850270731) (lf 14362001462) (lf 43431850270731) (lf 43431850270731)) (lf 92487031319405306755432466) (lf 53332287348809) (lf 3211535)) (node (node (lf 118207768879239) (lf 136354475212896) (lf 118207768879239) (lf 118207768879239)) (lf 68723570860061) (lf 6376054863) (lf 3293509)) (node (lf 2214797329) (lf 1663051) (lf 1925227) (lf 3457393)) (node (lf 1400875) (lf 1008919579920498832) (lf 68727329415253) (lf 133051108442136)))) (node (node (node (node (lf 4764852231) (lf 376867) (lf 4764852231) (lf 4764852231)) (lf 7315234829) (lf 133605361377491) (lf 13872528070710125199416)) (node (node (lf 9731956873) (lf 16643981370) (lf 9731956873) (lf 9731956873)) (lf 16443220149) (lf 12765570287955625001034) (lf 3162407)) (node (node (lf 828750302635262088) (lf 136355683172466) (lf 828750302635262088) (lf 828750302635262088)) (lf 614467) (lf 860261) (lf 3359063)) (node (lf 1368227) (lf 981897982156300426) (lf 62129722712109) (lf 3391869))) (node (node (node (lf 9740205152083657170950) (lf 15436374118) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1360113478899384334) (lf 16443416787) (lf 1056863)) (node (node (lf 12013756563) (lf 126457662455886) (lf 12013756563) (lf 12013756563)) (lf 8120639543) (lf 53332555816989) (lf 3277107)) (node (lf 981870491076804746) (lf 56630687883271) (lf 1044962122311188646) (lf 3440993)) (node (lf 56628540153895) (lf 43435743043599) (lf 1657395039200706664) (lf 9664053264))) (node (node (node (lf 13624270987) (lf 14630469678) (lf 13624270987) (lf 13624270987)) (lf 132503030800529) (lf 12617969311018801217558) (lf 3260675)) (node (node (lf 30238247673875) (lf 14630559834) (lf 30238247673875) (lf 30238247673875)) (lf 33539064422427) (lf 123709890928797) (lf 3350935)) (node (lf 1319055) (lf 1646665) (lf 136905372803303) (lf 3342697)) (node (lf 7046897705) (lf 13893181585) (lf 134706483716307) (lf 10200924184))) (node (node (node (lf 43433863536651) (lf 15435874358) (lf 43433863536651) (lf 43433863536651)) (lf 1482805) (lf 48934106505241) (lf 3162391)) (node (node (lf 1253401) (lf 16107044965) (lf 1253401) (lf 1253401)) (lf 8389107741) (lf 106390194929471084095537184) (lf 3342663)) (node (lf 10625756950164750401552) (lf 58829979639883) (lf 58830516477995) (lf 3391859)) (node (lf 58827831894059) (lf 50033618231379) (lf 112434528969722038816768052) (lf 10940022812))))) (node (node (node (node (node (lf 1204359) (lf 113260167282716) (lf 1204359) (lf 1204359)) (lf 129204227498123) (lf 63227757748243) (lf 134706483601589)) (node (node (lf 9731956871) (lf 1015862) (lf 9731956871) (lf 9731956871)) (lf 7852204085) (lf 66526963769417) (lf 3277083)) (node (node (lf 84628054252200188107210772) (lf 131956831289446) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 4094107697) (lf 15101296800) (lf 3293515)) (node (lf 15100813465) (lf 99740291233316286277107722) (lf 130307900334283) (lf 3277173))) (node (node (node (lf 13355786375) (lf 1335354) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 1089988771796639890) (lf 16712106168)) (node (node (lf 3422740499) (lf 15033172035) (lf 3422740499) (lf 3422740499)) (lf 31339772698647) (lf 121510733373595) (lf 3162411)) (node (lf 50031738707987) (lf 11953940565911115726914) (lf 57731273482279) (lf 3539287)) (node (lf 10773348927599370633250) (lf 7315497035) (lf 62129722466349) (lf 3359103))) (node (node (node (lf 900812294652502150) (lf 16241279011) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288719401) (lf 1098999269653364884) (lf 1056893)) (node (node (lf 29139004497941) (lf 13825441870) (lf 29139004497941) (lf 29139004497941)) (lf 3825541145) (lf 68725987057741) (lf 3424567)) (node (lf 86322065875085) (lf 127007486189767) (lf 62129454243913) (lf 3309923)) (node (lf 88858040197222780681601030) (lf 12322848423038629232654) (lf 16175145137) (lf 119856431841296))) (node (node (node (lf 42333143965709) (lf 16107044910) (lf 42333143965709) (lf 42333143965709)) (lf 1466419) (lf 14430126230) (lf 3416479)) (node (node (lf 47832446984211) (lf 136354072559706) (lf 47832446984211) (lf 47832446984211)) (lf 1414162721943142426) (lf 995415378645057692) (lf 3506497)) (node (lf 87971266216078) (lf 12101532535098123534344) (lf 136905372803273) (lf 3539307)) (node (lf 11342766217) (lf 15101173905) (lf 134156727894194) (lf 117657945423896)))) (node (node (node (node (lf 1335443) (lf 10469810204) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 102158438020455122562727954) (lf 136355885252788)) (node (node (lf 13892706439) (lf 14630469690) (lf 13892706439) (lf 13892706439)) (lf 12685058227) (lf 103972048106303450790821912) (lf 3244321)) (node (node (lf 101715094462613) (lf 131957099724906) (lf 101715094462613) (lf 101715094462613)) (lf 1441184869865881632) (lf 106994141352965631956762658) (lf 3440975)) (node (lf 123705863938193) (lf 120410282221707) (lf 129758144512170) (lf 3375481))) (node (node (node (lf 11208417415) (lf 14362632278) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 5973385299) (lf 68727329366109)) (node (node (lf 5570453523) (lf 16241279043) (lf 5570453523) (lf 5570453523)) (lf 1396146674501730326) (lf 120960977617050) (lf 3359023)) (node (lf 10537361555) (lf 14228750536) (lf 1612345848116297766) (lf 3473755)) (node (lf 1417385) (lf 15906480331) (lf 132507057873069) (lf 3473791))) (node (node (node (lf 5033287691) (lf 1015843) (lf 5033287691) (lf 5033287691)) (lf 62125695688721) (lf 48934106587159) (lf 8657969249)) (node (node (lf 99516339658901) (lf 126458199326806) (lf 99516339658901) (lf 99516339658901)) (lf 136901614182553) (lf 68725718491165) (lf 3359035)) (node (lf 8117414157133615939732) (lf 127008023109831) (lf 57731273269289) (lf 3424615)) (node (lf 126455112851618) (lf 113813078204559) (lf 64329148555315) (lf 131951059927056))) (node (node (node (lf 112710479126669) (lf 475190) (lf 112710479126669) (lf 112710479126669)) (lf 63225878470707) (lf 53332287348821) (lf 3547567)) (node (node (lf 118207768879251) (lf 128657893703776) (lf 118207768879251) (lf 118207768879251)) (lf 4094124061) (lf 6510338127) (lf 3195205)) (node (lf 53328528777241) (lf 1908937) (lf 1080992019110232232) (lf 3375473)) (node (lf 15637881001) (lf 16174882961) (lf 68727597867123) (lf 126454038577176)))) (node (node (node (node (lf 2617319431) (lf 133051376877596) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 133605361361107) (lf 66528305946681)) (node (node (lf 10035244966473436856328) (lf 15704342586) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 12416622741) (lf 51133398278219) (lf 3260709)) (node (node (lf 828750302635278484) (lf 133057014022256) (lf 828750302635278484) (lf 828750302635278484)) (lf 1441222253261226016) (lf 133056343859362) (lf 3277139)) (node (lf 352291) (lf 129206509461643) (lf 1941613) (lf 3187075))) (node (node (node (lf 13745036271623) (lf 15033720928) (lf 13745036271623) (lf 13745036271623)) (lf 25841409253391) (lf 7852466261) (lf 14020102025498824900668)) (node (node (lf 10403111059) (lf 119860592590926) (lf 10403111059) (lf 10403111059)) (lf 66524279136309) (lf 53332555817045) (lf 3506479)) (node (lf 120407060603019) (lf 56630687948871) (lf 127558852821190) (lf 3318163)) (node (lf 1368103) (lf 15906611405) (lf 131957301805228) (lf 85771570872336))) (node (node (node (lf 11476770955) (lf 548910) (lf 11476770955) (lf 11476770955)) (lf 7583703081) (lf 47834326425623) (lf 3187075)) (node (node (lf 954862087250813074) (lf 136353804124246) (lf 954862087250813074) (lf 954862087250813074)) (lf 136351858360472) (lf 123709890977949) (lf 3506491)) (node (lf 10805797015) (lf 963883583378350214) (lf 108807456308923179341512744) (lf 3211625)) (node (lf 7046766631) (lf 13893214353) (lf 1666395641519816754) (lf 85772107743256))) (node (node (node (lf 25839664226311) (lf 14630469686) (lf 25839664226311) (lf 25839664226311)) (lf 133602810945683) (lf 66526963769431) (lf 3293455)) (node (node (lf 14429642899) (lf 15033401440) (lf 14429642899) (lf 14429642899)) (lf 4094074909) (lf 1843297) (lf 3342661)) (node (lf 53328528744465) (lf 50033081294923) (lf 59930565173323) (lf 3482023)) (node (lf 32438747504683) (lf 1080977173958426768) (lf 68727329415221) (lf 136349643374616)))) (node (node (node (node (lf 2617434119) (lf 1335342) (lf 2617434119) (lf 2617434119)) (lf 11879686315) (lf 120410953375891) (lf 13872528070710125068344)) (node (node (lf 11879587985) (lf 1015866) (lf 11879587985) (lf 11879587985)) (lf 16443154581) (lf 12765570287955625000986) (lf 3211559)) (node (node (lf 1269787) (lf 16241361010) (lf 1269787) (lf 1269787)) (lf 680003) (lf 893029) (lf 3408215)) (node (lf 1400995) (lf 1053955576194228362) (lf 68726792478797) (lf 3416479))) (node (node (node (lf 84122371432583) (lf 15704342563) (lf 84122371432583) (lf 84122371432583)) (lf 1360112928808026126) (lf 14295916693) (lf 25636634718)) (node (node (lf 14161240211) (lf 128656685744206) (lf 14161240211) (lf 14161240211)) (lf 66524279136297) (lf 68725718605909) (lf 3326259)) (node (lf 33537319477275) (lf 98530627489893313900199942) (lf 127558852591782) (lf 3490145)) (node (lf 30239724199943) (lf 52232104501263) (lf 13577380161132188991536) (lf 9664118800))) (node (node (node (lf 11476885643) (lf 15033172014) (lf 11476885643) (lf 11476885643)) (lf 97318323159184) (lf 12617996333166656798742) (lf 3285391)) (node (node (lf 47830433718291) (lf 126458467762266) (lf 47830433718291) (lf 47830433718291)) (lf 32439015923739) (lf 123709890863261) (lf 3375425)) (node (lf 10403111055) (lf 5973286983) (lf 132506789404873) (lf 3359083)) (node (lf 7046766601) (lf 16175079631) (lf 134706483716275) (lf 10200989720))) (node (node (node (lf 43433863536647) (lf 15704342582) (lf 43433863536647) (lf 43433863536647)) (lf 3825639475) (lf 66526426882073) (lf 3211543)) (node (node (lf 31338296188951) (lf 16241279077) (lf 31338296188951) (lf 31338296188951)) (lf 95509714816837451367415836) (lf 12987084341976450695200) (lf 3424585)) (node (lf 10805813401) (lf 50033081278475) (lf 1630362445917470794) (lf 3424627)) (node (lf 58827026554891) (lf 63227757764691) (lf 112434676543674628493180980) (lf 10469359644))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef2491c41d08c9 0xf02492c259049a 0xc84296492789de 0x66c29749298636) (w 0xda41e8492b832a 0x24be49285c2925b 0x1aca498c7a90e95 0x151447a49338f2a)) (q (w 0x1ea436f493591da 0x1ba633786e8926f 0x1b8c49cc7950f25 0x1e4c3ca87729277) (w 0x24fe12c8316927b 0x1aba4a0c5130a6d 0x1e5439e49438f52 0x186a4a3c793128b))) (q (q (w 0x1e9c31f49498a8a 0x1ea43c7494b8ce2 0x253e3d487a6929b 0x14044a8c63f0e72) (w 0x25563d486ce92a7 0x14cc4abc66b0ea1 0x253e4a7878e92b3 0x24dc357495b8c7e)) (q (w 0x25364a686c28d5f 0x15ca4aec3930955 0x1ea43b7495f83d2 0xf5c1ee832e92c3) (w 0x25960fa858e92c7 0x1a544b3c78d0ed1 0x259c37849698b56 0x8e22d5c3270b56)))) (q (q (q (w 0x250c3b749678382 0x25b6126831692d7 0x25be47184bd1029 0x11aa4b8c7b10c7d) (w 0x13b4464497381ea 0x13c446d497589d6 0x24ba4bac9751196 0x7f411d492f8a8a)) (q (w 0x1a443cb86ba92ef 0xaaa139c1a704e6 0xbc418846bb857a 0x93411c86af12f3) (w 0x17ec179863692f7 0xda4235497d8c82 0x26064b0874a92ff 0xf5419749838b7a))) (q (q (w 0x261e1b48359130b 0x1b7a4c4c28d04f1 0x1e7c39d498b92aa 0x20bc008498d8f3a) (w 0x2646338879a931f 0x1b9c4c9c7410e7d 0x265e3bb8710932b 0x1d0438949998f5e)) (q (w 0x1b1a35bc6b70e27 0x1e7c370499b8cd2 0x1ea4395499d8f3a 0x268633686d6933f) (w 0x1cc24d1c79f0da1 0x191c47b49a19342 0x20ce4198010934b 0x269e47484f111b1))))) (q (q (q (q (w 0x42428c8510021 0x209c0084837906e 0x26a60978131104f 0x1a6c19386650ded) (w 0x13541ec832e9357 0x26be3d6863e935b 0x23224d8c3d3065d 0x22da4d9c4f309ea)) (q (w 0x1ad24dac833011a 0x1b9411e89b78cd6 0x20dc04688b89373 0x22d404680109377) (w 0x26f64dd84ed105e 0x26fe27784f51195 0x13b442d49bd937a 0x13c443b49c190be))) (q (q (w 0x4ec00849c390ea 0x13ac47449c58272 0x1ea436149c791ee 0x272e49d861e9393) (w 0xabc4e6c9c90dbd 0x274613382e2939f 0x1c82365c66d0d95 0x1ea438e49d38f2a)) (q (w 0x424ebc78f13ab 0x1ddc3d748239046 0x1ad631f86b513b3 0x19bc35c49db847a) (w 0x21d415e88d68d73 0x21d423b888493bb 0x275439c49df90f2 0x278e3cf879c93c3)))) (q (q (q (w 0x279643c82bd11e9 0x19b6336873f09fd 0x1a5c13a865f0d79 0x1af641781b48cbf) (w 0x1a6a417c6ed064d 0x12c2332c1a70cca 0x2ec257469b872a 0x2244276888c93cf)) (q (w 0x27ae05e801093d3 0x163a4b4c969034d 0x1cb424f49ed8a26 0x26e418a49ef8cce) (w 0x27ce27684fe93e3 0x1ce44fac7a90e15 0x27e63cf872c93ef 0x27ee334874f0a61))) (q (q (w 0x27f6469855d119d 0x27fe324864f11e9 0x12aa499c9330d8d 0xbbc40d4a01872a) (w 0x24dc3d34a0385e2 0xbf449bc63f062a 0x1ffc17e886c940b 0x28262a28530940f)) (q (w 0x42505c9810b85 0x20ac0084a0d903e 0x283e20a84669057 0x15c62e4836f0ae1) (w 0x24623d8c7410f61 0x27fe4ff88f10c96 0x21aa508c66b0ee9 0x236a509c85b08ee)))))) (q (q (q (q (q (w 0x285640688f70986 0x285e110822d0b25 0xfe250cc3b30b6d 0x1d7a1fcc32b065a) (w 0x7f41724a1b8f52 0x6c416a4a1d85ea 0x92c18b42d585ae 0x92c4dc831685af)) (q (w 0xfec2594a1f8c7a 0x1dfe3ca877e9443 0x16c0504a238da6 0x25843af405780ae) (w 0x25863d4877a8ebf 0x28962e483b30b69 0x289e0d781b305a5 0xc4a0e7c1e5039d))) (q (q (w 0x28ae31c8a29933a 0x28b643b81c111bd 0x18e2517c1c1143d 0x286c3cd4a31933a) (w 0x28d6208832e9467 0x28de3be879f0d89 0x264631c89910ef5 0x1882281c9470a05)) (q (w 0x3dc00849478f1e 0x278c3c84a3981f2 0xb8a51dc61d0c6a 0x287a51ec3131316) (w 0x13cc46d4a3f82f6 0x1e5c32a4a419172 0x69c00186911487 0x7fe0fc81ff148b)))) (q (q (q (w 0x1f022f8c5f10c3d 0x187a523c88b0116 0x1e7c3be4a498916 0x187c22882ac9497) (w 0x19c4333878f0d8a 0x199e31e877b0efa 0x112c156894d0c3d 0x18f433385d908aa)) (q (w 0x11560fe823e8897 0xc52333c2bd1225 0xbc43bdc23b0d5e 0xa3bec63d0496) (w 0xd6a32ac6570caa 0x278c3b8465786d2 0x29362f68636929b 0x20da527c5ef0bb1))) (q (q (w 0x195c1e84a518272 0x1b443cf86b08caf 0xaec15e87f68da3 0x262e4c582e494a7) (w 0x230a52ac2bd10a5 0x21ca52bc8f309de 0x231252cc87909de 0x23da52dc8f509de)) (q (w 0x22da52ec8c709de 0x290652084eb09de 0x1b6252fc3db065d 0xaec3f3466f8cde) (w 0x29261608a4894c3 0x14ca281c48b0a06 0x68c28b4a638382 0x299633586c88a2f))))) (q (q (q (q (w 0x299e02f80610b29 0x1652534c39307a1 0x112a535c05b00ba 0x13b445a444b8bde) (w 0x25d41c98a6d9172 0xaf418b4a6f937e 0x251e2a2894694e3 0x1b92539c5450c41)) (q (w 0xbbc51e4a758cd6 0x29d43ba4a3d8c7a 0x29de1378a3c94eb 0x29b253cc26f0bb5) (w 0x273415649bf937e 0x1d8a53dc31314db 0x29943a847638eee 0x29f629982ab14cb))) (q (q (w 0x160a53fc26f05c5 0x1e7c3b04a8183fa 0x2a0e2c286c50ec3 0x2a1641b84ef1055) (w 0x1f12543c43d084d 0x19bc1704a89830a 0x25ae4b5823a9517 0x26d229dc1b70a75)) (q (w 0xeec04789bb09d6 0x13ac44849b59482 0x13ac46f49bb911e 0x13bc45e4a8d91da) (w 0xaf452d4a8f91da 0x1c563cb871494b7 0xc9c2058a918dda 0x1c063cb87009527)))) (q (q (q (w 0x2a5619383830dda 0x26b254bc5ef118d 0x23c50649ad89a6 0x24fe31e893e9533) (w 0x2a6e433824b0f9d 0x2a6a54ec47f0c41 0x249454d4a9f849a 0x2a8631e8a729537)) (q (w 0x188a551c5990c75 0xd142354aa58a86 0x2aa620e84b2954f 0x1d3a555c5990b81) (w 0xd3c1e84aad8f2a 0x2ac626a84b0955f 0x11b2559c4d5065d 0x12ca55ac02f0066))) (q (q (w 0xeb42574ab7938a 0x14bc2bc85be9573 0x56428345798472 0x2af61a8846c9577) (w 0xcba55fc3ab0741 0x24cc11c4ac186d2 0x5642584933855e 0x2b1621d832e9587)) (q (w 0xa643064ac792fe 0x2aca564c6230c56 0x11fc30f4ab389a6 0x9940d782629597) (w 0xec4562846684c7 0x1762132c3450962 0x18f413782f51322 0x2b361b484649323))))))) (q (q (q (q (q (q (w 0x141a567c3c908c9 0x29941574ad182b6 0x17b43114a658a62 0x2b562a1862a95a7) (w 0x1dbc35987510af1 0x1b2433886690cd6 0x151415786c30d8e 0x15e60e0863d0582)) (q (w 0x15ba334c28d05a1 0x19ae311862703de 0x14c2361c43b15a1 0x1b1e31e85c31302) (w 0x14e22bcc24f0af1 0xf644d84981839a 0x57e0af83d09363 0x2b5e41984f1131d))) (q (q (w 0x18ea3edc7db0021 0x1bb2338c6710f36 0x1bb619380031486 0x324062803b006e) (w 0x290e0b581070212 0x2b66134826d1489 0x15140e08a0b0a5d 0x2b6e14e860e9417)) (q (w 0x2b7646284f311cd 0x141a505c63d1415 0x4256fc4670876 0xfac19741a98352) (w 0x21dc279887295c3 0x1f9427987e895c7 0x2b9e1d8850695cb 0x26cc45b84f11169)))) (q (q (q (w 0x26ae4d581a695d3 0x2bae45f84f511a1 0x2bb63e284f50f85 0x2bbe42c84f510b5) (w 0x2bc646984f51181 0x223a579c66f05c5 0x237a57ac88d09e2 0x217257bc8cf09e2)) (q (w 0x1fa257cc85b09e2 0x1f7257dc7e709e2 0x238a57ec8530576 0x23ba57fc8d309e2) (w 0x217a580c8bf09de 0x1392581c85909de 0xf42271c4e3065a 0x1396046816700c2))) (q (q (w 0x1792582c41d08cd 0x105c2578b078882 0x2c2e26b84ae9613 0x2c3631181ef0c4d) (w 0x2c3e15689cd062d 0x12ca32fc65f034d 0x253c30f4ab99572 0x2c462f7894f8c7e)) (q (w 0x1eaa589c95109f9 0x18fc24e8b1593f2 0x13ac32284bb162f 0xddc1bf86ec9633) (w 0xdbc1b4853e9637 0x2c7e28985e4963b 0x12bc2558061073d 0x191c17e83129643))))) (q (q (q (q (w 0x19344e583129647 0x141c0c783f69397 0x176a0c7c32d0656 0x1caa592c58505be) (w 0x186a593c49d0ce2 0x14dc2f285430bda 0x2cae2cc857e9653 0x2cb620283fd0dd9)) (q (w 0x25c2570c3e515c1 0xe72597c7310e82 0x11b2598c32f0822 0x12ec2504b33869e) (w 0x17543a08780966b 0x7b402247818e62 0x2ce64928316966f 0xe1433186dd0e11))) (q (q (w 0x95c2df47098006 0x2cf62a385bc9677 0x15ca59dc5531675 0x181c30181b50b5e) (w 0x2d0613385e8967f 0x27de28089f70781 0x1ffa365c6cb0e49 0x16bc0da4b4381a2)) (q (w 0x189c586866b051a 0x2d1e320886c968b 0x2516390894509f9 0x14025a4c5610a71) (w 0x54c3ff4b4b8e72 0x18d431b84c305d2 0x18fc3d88724969b 0x2d3e3d5863e8f63)))) (q (q (q (w 0x1eaa5a8c4bb1625 0x18fc5a9c79d0f3e 0xc9a5abc63516ab 0x45c3ee46f78dee) (w 0xacc07f816916b3 0x1c7c30f84fd08be 0x1e743cf87910e76 0x111443684bb0c6a)) (q (w 0x72c5a44b5b8bda 0x14e25a4c1b50b6e 0x6bc59f85370066 0x144c2f286071692) (w 0x27643a84b5d865a 0x15143a8c52d0c7e 0x262431349d990ce 0x2d8623380b916bf))) (q (q (w 0x1f725b1c6030bd2 0x1e7c3c88a4901e6 0x165c25d86350f3a 0x292643685ed10a6) (w 0x1e3c5b2ca550c39 0x1424296874b0f52 0x16dc2a282250b2a 0x292442f83df10ce)) (q (w 0x17b423284670662 0x18ea3a5c863065a 0xbc40bc8313133a 0xb0443684bb10aa) (w 0x214c2cb80f30fba 0x207c5b1886b08ce 0x260c2964a4990ba 0xcc41ef88670a8a)))))) (q (q (q (q (q (w 0x1424524885f08ca 0x2d8c435874b0bca 0x21744318597103e 0x260e2e286228e97) (w 0x2152524c6030cd6 0x1e8c31d8b6385e2 0x2d9e27d873f0e82 0x284c2cb886d0976)) (q (w 0x33408b4b699492 0x2dae3d7863e819b 0x16f43bac7750eee 0x2dbe433854516db) (w 0x21ac5b4885f07be 0x165c3a58af91492 0x14b23a5c85d10c6 0x1eb43ca874f154a))) (q (q (w 0xcdc2798a498c7e 0x1794284860310c6 0x1d043924aa58c06 0x1e9c178867096d3) (w 0x13cc338c63f10aa 0x2dc62cb886d0976 0x2d4e31f8b530c75 0x19c40c184c30ffd)) (q (w 0x165c220886d0a0e 0x1eca5b9c85909e6 0x19c424c82f115e6 0x1c9422c88550c7e) (w 0x99c4b8874110da 0x13cc2cb8b730bd2 0x12664318859066e 0x119442d8b7110be)))) (q (q (q (w 0x21743a5885906b2 0x2bce0c385068e4b 0x1dbc2de4b758882 0x2d0e5a1844696ef) (w 0x18d45bcc4b50986 0x1e6c3a7852d0c26 0x1e9c3d687a90f2a 0x1794284886d0c7e)) (q (w 0x1c9423f87dd16ea 0x21ac19b84f30b2e 0x216c5528b7110be 0x1d2c42c835908ca) (w 0x1eca392c86310ba 0x18fc173874b8cde 0x18d4309852c954b 0x1ea43ca879b0e9e))) (q (q (w 0x27125bdc7a70f5a 0x2adc3924b7d903e 0xe5c0084725903e 0x119423383590172) (w 0x14a422b82b0956f 0x186c24e885316b6 0x1e44362872b0172 0xe5c3cf87a90022)) (q (w 0x18d442c879d0f36 0x165c40f84bb16e2 0x17ac13385ed06ea 0x1794436860310d6) (w 0x256c4a4472b8b0e 0x1e4643183df10ce 0x2c3cec81f04f1 0x1cac42f8791073a))))) (q (q (q (q (w 0x181c2f685eb065a 0x2174431860310d6 0x18d2395c5870bca 0x1e9c26187a90f36) (w 0x8bc0a9863f0ffe 0x442db80bd045a 0x165c40f839707be 0x2d545a6479190da)) (q (w 0x1e441ce805900c2 0x2be43958a1310be 0x17ac196859710ba 0x21b422084450bda) (w 0x216c2c385e50c06 0xe644f584ae8e57 0x17ac2208ab70e56 0x1c942c3881f0bca))) (q (q (w 0x252449e85bc8e4b 0x1cae43188670a8a 0x1ecc366c6eb0d99 0xb043c8c63f055a) (w 0xc4233493d81ca 0x165c3384b4d88ca 0x1caa5bfc4bb16e3 0x21ac2f6859707be)) (q (w 0x254427d472b8c06 0x1cae3958b729703 0x16dc5b9c1b304f1 0x2e0e003881f07be) (w 0x217c39585e90932 0x216c57c832d16fe 0x1266392885d169a 0x17a4301881f16bd)))) (q (q (q (w 0x2d340038a130c06 0x2dd43ee472b8e4a 0x2dd6301886b08fe 0x2bcc25a8b7b0c7d) (w 0x2d7c435847f0fba 0x14245c18859066e 0x207c5ba85e50bd2 0x216c003832d0b2e)) (q (w 0x217c4318725169a 0x2d3457c84990e56 0xa41e844998e4a 0x21b2395cabd06a2) (w 0x181c3ce44998932 0x1e762c385e50bd6 0x217c2768b7110d9 0x2dd617a82e296e3))) (q (q (w 0x134c5a68b7110b5 0x126439284ab096a 0x126639280070f3a 0x2602392c1870fb9) (w 0x2e413c479d967e 0x17ac303881f08ce 0x2cfe24c85130bca 0x1e7628981af0f39)) (q (w 0x1e945b8c6cd0561 0x12ec5ad863501b6 0xf7c429885f1426 0x14e41988357036e) (w 0x16dc0da85610a6e 0x2cfc42d8af90f3a 0x2d74196859710ba 0x99c30385ed103e)))))))) (q (q (q (q (q (q (q (w 0x21b4301886b0bd6 0x181e24c85130bca 0x2c24255806113d5 0x17942f584410c0e) (w 0x207c24c851316ba 0x17a42898b448933 0x2d1c43586030bca 0x119224cc81f0932)) (q (w 0xcba303cb4d06b2 0x126624c879d8766 0x8224f5c1830ffd 0x10f43354b3f80be) (w 0x12641d98b45865e 0x13ac2cb8b6c96b7 0x218c43585450c9e 0x2d76433885f16b6))) (q (q (w 0x2d9a5acc0ff16b1 0x12ec32284eb0b2e 0x10f44c18b679426 0x16b4436832f0826) (w 0x2d7642f849916ba 0x2d7442e84170f39 0x104c3ce4b5d8932 0xcbc21e898296f7)) (q (w 0x2d6e24c8b5b0b5a 0x104c57c859716dd 0x12641d9832f082e 0x218c5ad886b168e) (w 0x116423f872496df 0x18fc3d687950e42 0xf7c2838859066e 0x104c21d8af910b6)))) (q (q (q (w 0x2dbc2d6832f082e 0x2d745ad886b168e 0x1c96431849907f6 0x14b25adc64f16ed) (w 0x7943154b5d8a8a 0x6d25b7c5650a72 0x10f4302832f0b62 0x144c5b7862716ef)) (q (w 0x2e0e104859496ff 0x10941d785b10016 0x2cfc2584b85865e 0xebc1db85b10b2a) (w 0x21742898417065e 0x1bc63788326967f 0x2ddc2f380c11311 0x1c942898b6f16fe))) (q (q (w 0x18d25bbc81f0932 0xd5a5bfc5bd129a 0x14e40198011072e 0x8942b985950a6e) (w 0xcc1ab4b87835e 0x2e2e29b8b898a72 0x257e29b895f0a81 0x2e125bdcb7b0931)) (q (w 0x2dec2498499103e 0x16da5c2c7250a26 0x2e14196841b170e 0x144c5bd8499103e) (w 0x207c59f8b770e4a 0x188a59fc7250932 0xe745c14b778aba 0xd5c0e6854096f7))))) (q (q (q (q (w 0x2e2c2b08b7b000a 0x2d9c42f45618a26 0x2ddc2b0886d07be 0x105c209843d10ba) (w 0x2cfc2d785ad065e 0x12663928499103e 0xcbc2b0c43d0c45 0x2d8c17047258aba)) (q (w 0x2d9e57e8312967f 0x28e25bdc4bb1701 0x5ec3de4a39903e 0x1ce427f83d71707) (w 0x12ec31f87a70f52 0xcbc303886d09d6 0x207c39589c4970b 0x217455c838d0c0e))) (q (q (w 0x181a395c32f170a 0x1cae395885f1362 0x11824e2c64310d9 0x7145968b1b01ce) (w 0x1cdc3a385110a66 0x11bc1bf83270dea 0x1c4427d892708ea 0x1ddc39c87210e9e)) (q (w 0x1eb43d787a90f2a 0x2e1619b84ed0f4e 0x1ce41eb8b8313e5 0x1e9c5c287a910b2) (w 0x207442b84bb0c7e 0xcbc1d1857510c2 0x216c276885310c6 0xe341d884aa970b)))) (q (q (q (w 0xcbc5c28b8790ba 0x2cfe59f8854970b 0x71459684610552 0x7d429685330a8e) (w 0xdfc2c685930a12 0x1d3c38883c106ea 0x1e543bb86d90e42 0x1ecc3d687af0dd6)) (q (w 0x218440e88570c7e 0x2bbc429832f0746 0x217c4d88859066e 0x1cac42d85cb170a) (w 0x218c24c8867138a 0xe3426a84aa8e43 0x2e1442f872110ba 0x2714395832f0b96))) (q (q (w 0x18e2390c86d10ce 0x1424296472b8bda 0x117c4f084fa970b 0x2e3637a832693c3) (w 0x17942f582930c1d 0x256e4ad8620971f 0x1d425c8ca1316f5 0xc4a3a8c859066e)) (q (w 0x13cc27d4b9394aa 0x1ea439c84bb0c8a 0x75c2ad4b958f4e 0x1d6c288852d0a66) (w 0xc9c37a87370e8e 0x1d3c5ca847508de 0xcdc31f87ad0f2a 0x215c322860710b6)))))) (q (q (q (q (q (w 0x15d42e58861103a 0x218c30885b90746 0x1c841ea885909e6 0xf9442f46f5865e) (w 0x1bd6390832f0dea 0x2e024c2c9850e41 0x26143038b959426 0x190442f84eb0976)) (q (w 0xcbc1f286f510d6 0x2c6a37ac86d0e42 0x152c00f840507fa 0x14b429983c108b2) (w 0x1ea43a9870b0e3a 0x278439f87390e82 0x1c7619b864b09f6 0x2e1a390ca91064d))) (q (q (w 0x2d8237ac32f0dea 0x180c3354985903e 0x99c0fa8b3e93c3 0x2cfe15986269523) (w 0x2e5e5b18b878626 0xab44294b998c06 0x1d043738b989737 0x1ef40bd84ff0e7e)) (q (w 0x124c57c89e107c6 0xdd41e046e78976 0x1b643888a910b26 0x1ecc3d786eb0eee) (w 0x1b9c42c83370c7e 0x124c57c886310b6 0x1d0439846e78932 0x21b432286e68e63)))) (q (q (q (w 0xf7c3a846e790be 0x19ac2a1886d0c8e 0x216c57c86e70c46 0x14244318493130a) (w 0x1bd430185e90bca 0x12cc05e8b5e8dcf 0x2bbc3238a488ea3 0x1d441c98859066e)) (q (w 0x218c40f8b6110b6 0x1d2e3a5863e8ea3 0x7d408f8aa510a9 0x261613385930966) (w 0x1b9c42e875110d9 0x180c2f285090bd2 0x2adc2c646e78dea 0x207c2ef8b95169a))) (q (q (w 0x21b425d86e70932 0x1d464ec88628bbf 0x214c3ee817b0a05 0x1d441f187bd01e6) (w 0x21ac23384650662 0x2d8c31c45038976 0x1cfc3a087a313b3 0x1b9c2818a1309f6)) (q (w 0x142443684bb0bda 0x1c72281c5df0bd6 0x2164303885b1426 0x177c2f585090a06) (w 0x218440e88570976 0x21b4373886b10c6 0xacc06d8b588a07 0x1e3c391861f08be))))) (q (q (q (q (w 0x1c440b487a90eee 0xcdc1e089f70e16 0x2164303885b1426 0x217425583750726) (w 0x218c373886b0a06 0x1bd422084450bda 0x1ea43b7892e8a07 0x219c431863f0f4e)) (q (w 0xb2c50389ca8bbf 0xfdc0c887dd08fe 0x141c0b4832d031e 0x295459187fe8e3b) (w 0x1e9c3d486df0306 0x217c283863f02d2 0x1104373886b0a06 0x12ba281c6f510da))) (q (q (w 0x1c8e275885d02c2 0x119c3918ad110bd 0x2be44ae8aee8e47 0x110428187238e46) (w 0x2d8c5c945038dea 0x1d0649e88528e7f 0x1ebc3bb87110781 0x49442a47118c7e)) (q (w 0x111e06884468f5f 0x12843d787ff09ba 0x2a442c9837516f2 0x1bac3cf86d90e5a) (w 0x18fc3ee87b30f56 0x1bd42f482670e82 0x1264373850310d6 0x1cb45c8885e8e5b)))) (q (q (q (w 0xb8a396c85b0dce 0x1cb443647418e96 0x15c41f1825e8e5b 0x81c13c81b10ea2) (w 0xcc455b80110b26 0x11945a686070172 0x126440f872d08ce 0x14242f486e710d6)) (q (w 0x12ba12fc5030bca 0x1cb6283857182b2 0x132c5a1474b89a6 0x1ea439c84fb096a) (w 0xf040bc870b0fba 0xcdc4c2837513ee 0x217c509885b10c6 0x2dcc104470b8e96))) (q (q (w 0x164c259805f017a 0x1c2c436474b8726 0x21743a588590c0e 0x1bd424c881f04be) (w 0x97e28185e90dce 0x28f2385c60715dd 0x1f743ff87af02da 0x3cc42a8a5509ba)) (q (w 0x13ac42f84670e46 0x1c2c3a5885d15f2 0x140c2f4826704be 0x21ac37a8499103e) (w 0x18c1ce425f8dce 0x21b2281c58f0b1a 0x2d1c12f46f58976 0x127a12fc6e710d6))))))) (q (q (q (q (q (q (w 0x2572373c63f162a 0xcdc1e0472389a6 0x1eae19b89268e97 0x2d340d785731715) (w 0x12bc05e80110412 0x26024c2c063073a 0xd4c10481af0ae6 0x1104301895f130a)) (q (w 0x18c2f585e5065a 0x18c396839c9303 0xcb4220898107be 0xcba396c5e5103e) (w 0x1cb639689818756 0x97c4f685130b1a 0xb9c42a49858932 0x99c0fa8b09023e))) (q (q (w 0x284c2a1861a93ef 0x27da524c86b1716 0x29243c987950da6 0x2c2405e8011169a) (w 0x180c2f585ed103e 0xcb4031839d0bca 0x1e6c4ec479390be 0x12ec54886cf0f52)) (q (w 0x207e1a784648d9f 0x1e4c1c986cf10b9 0x17ac2f689ed10da 0x1264289858d0bca) (w 0x1e4e4c2885f04be 0xe3442e86cf10d9 0x261442f8793065e 0x17ac2c685e50bda)))) (q (q (q (w 0x126412f89ed0a26 0x217c322886c8d9f 0x27b42c686cf0e5a 0x97e24c825f0a26) (w 0xc5a367c9990c7d 0x1b64548472d8576 0x21b431f87b30dd6 0x97c24c85e30b1e)) (q (w 0x5a45c9886a8db3 0x1bae283862316c6 0x1b7c3a7852d0a86 0x1e9c3d687a90f2a) (w 0x1d3e43183370c7e 0xf7c2efc3e10bbd 0x1e9e1f0892e8f27 0xf7c5a2879310d5))) (q (q (w 0x2be442d874f10b2 0x1424197843b087a 0x10f436c85e710da 0x1b6657c825f065e) (w 0x73228ac1a30a29 0x68c28c41cd833a 0x8260cf82088a33 0x9ea105c19f0415)) (q (w 0x68413c427b8342 0x1d3e0d0898884f3 0x73a3c9c08d1531 0x110456d41cf833a) (w 0x80e0cb82028f53 0x155a3d6c6491291 0x14842ff45578a3a 0xd0e18d83428bff))))) (q (q (q (q (w 0xe121c3c31d070d 0xc741c14385863a 0x8160cb82048707 0x156a2acc51d0ab1) (w 0x1484300455b8a3a 0x17f629085fc8c03 0x71a13ac19904e9 0x147c2d441c7832a)) (q (w 0x103e18f840e8b53 0x1032205c31f0815 0x65c100440d863e 0x7260ca81c88403) (w 0xcfa1a0c31b0681 0x66c287433f8636 0x14360cd850c8a1f 0x283a288c19b0a21))) (q (q (w 0x13ac59a494981de 0x26263278500930b 0x63a139c19904e5 0xc74384418f89ba) (w 0x25ee328897a8e13 0x2c6a0ffc19703fd 0x13ac5a84999863a 0x292618f8b2c93ef)) (q (w 0x2d22502c6471409 0x19840014a918012 0x198e33180028cc3 0xa32cc6590005) (w 0x1974001465b8cb6 0x197634881a68007 0x69a348c693034d 0x1a5c0d346938d2a)))) (q (q (q (w 0x69e34c81a68d2b 0xa2a0f0c6a503c1 0x1bbc193428b8d82 0xc9e37983268d2f) (w 0x18fa1b3c6ff06cd 0x1e7c346463f8f66 0xa2e3cf828a8d1b 0xd9a340c7950d01)) (q (w 0x1ddc33d43678f2a 0x7863bb81e08cf7 0x1be234cc7970e89 0x1e5c33e46a58f2e) (w 0x1a0e3cb86828cfb 0x1a9a34ec7970d39 0x1e6432c46a78f2e 0x1a463cc86908cb3))) (q (q (w 0x1d6234bc7990d2d 0x1e3432d46c18f1a 0x1a4e3c686928cb7 0x1a82377c78d0de1) (w 0x1db438246a18eda 0xe3b680028de3 0xc9a34ac76d0d29 0x1cdc33943278eda)) (q (w 0x19de39b86768ce7 0x1c1a344c7370d11 0x1cdc38c46f38e6e 0x198639b86608df3) (w 0x1a2a37fc7371719 0x1b74356468b8dba 0x1afe36e86be8d5b 0x42331c6dd0cc5)))))) (q (q (q (q (q (w 0x6b4008419d833a 0x68e0d18010835b 0x420c9c1930021 0x684008419f833e) (w 0x6ae0d580108343 0x4236ec8390021 0x21240084705907a 0x1c6642280108e0f)) (q (w 0x4239bc7fd0021 0x21040084745909a 0x463dd80108eb3 0x6d2004c0090369) (w 0x3c0da400d801a 0x6d6190850e801f 0x1442286c3210a19 0x146c0da450f8642))) (q (q (w 0x143628d850c836b 0x25e2287c51b0a1d 0x192449745118c8e 0x1dde32289f68edb) (w 0x104c20b86470db1 0x1b6612f832f10da 0x17743c6c3ab0b19 0x11ec23886fe8f2b)) (q (w 0x1e66323886c8f2f 0x1e7e4e283e510cd 0x1ffc3d9c7af0dcd 0x1baa3ddc4b509be) (w 0x19ac2b6863f0dd2 0xfec43687bb07ca 0x1e522b6c25f0db2 0x15b412f86d90932)))) (q (q (q (w 0x13cc1e988588adb 0x1e7c36c856d0dd7 0xb922b6c85d0db2 0x21545a789a316c6) (w 0x135425881f5023e 0x21b4323838d0b26 0x15b420e89b115de 0x1b64196825f0932)) (q (w 0x1b663a786268adb 0x179c1ef835312be 0x106c21e839d033e 0xeac031832f082e) (w 0x144c2c689ed04be 0x1d2a2b6c56d0932 0x1664436474b86fa 0x15b443285450b7a))) (q (q (w 0x219c5a2886b0f2b 0x1ff64fc870c8f77 0x20e61ef874b10b1 0x179241ec12516e9) (w 0x1c72420c56d0a2a 0x2dac4cb88390bbe 0x218c42e885b15f2 0x2d922efc86d0c82)) (q (w 0x16642de87731272 0x181c1ef88670a8a 0x21b443586410bbe 0x21042f686030882) (w 0x15b4432832f10c6 0x284441c87ba8bbf 0x15b44328b6b132e 0x218c197841310b6))))) (q (q (q (q (w 0x104c57c885d0f32 0x2aea2efc32f0bbe 0xcbc2ef8b0909a6 0x6822efc56d0a2a) (w 0x219a38ec00d0012 0x2dac50883e50f2a 0x1bae375885c8ee7 0xbbc18947738ee6)) (q (w 0x218c3b985de8f2b 0x1eee09287fe8ee7 0x19aa3b9c77310d5 0x179a420c5df07ca) (w 0x1dca422c4250182 0x21523b9c7991082 0x1b3c3a54841907a 0x181c279885b0d9f))) (q (q (w 0x217443183d310b2 0x21262b685df10ca 0x1702426c94b0dbd 0xb742c1492f8eea) (w 0x27e43b086370946 0x21544a58b4f0f36 0x21642cc84f306fa 0x21b41f283d310ce)) (q (w 0x15b4432885d0bbe 0x1dcc42483fb0bda 0x1e3c52a861e8ee7 0x1e643b948499296) (w 0x2b9c1d58ac28ee7 0x177c3b984d512f3 0x1dce36682ac8bbf 0x17aa4e2c43b160d)))) (q (q (q (w 0x21024fbc5e7087a 0x21744368b4f1346 0x2162420c5e904ce 0x2a662798af9103e) (w 0x110442e87ff1082 0x210626984dd0876 0x128c55bc1270401 0x20bc52486ab0caa)) (q (w 0x16842cf804d0dfe 0x15fc2c283390666 0x1d8c39883c10786 0x21845b58971132e) (w 0xdf4284881d10ae 0x2b6e56884669587 0x2b6c42d8ac310d9 0x1b7c39f4ac3885a))) (q (q (w 0x141c0b4886d1296 0x2c1e301886b0e7f 0xeec5908ac310b9 0x177c197884110ca) (w 0x9642e04ac38ada 0x1dbc4368599162b 0x219c58dc7bd1296 0x2cb643283df07c2)) (q (w 0x2b0e56188590ada 0x219c595876316d5 0xa3c13c4b3590ca 0x17944208b069687) (w 0x2b0e19785df1586 0x20bc3558ab70ca9 0xccc10a83a90dfe 0x1274251804d0672))))))))) (q (q (q (q (q (q (q (q (w 0xf0c1e0857f0b0a 0x25c44cb87630e62 0x207442b886116d6 0x4844f54ab786fa) (w 0x1d1c19c804b0cc2 0x6d41e183c10946 0x25c455b89970e62 0xdf440e885716d6)) (q (w 0x148c43285cb10b2 0x2104283885b085a 0x105c209885d165a 0x177c1978ac307f6) (w 0x2c8442e41218ada 0x216457784f30826 0x207c2b88af893d7 0x105c2098af8956f))) (q (q (w 0x2b0c55b85069587 0x15b4420812113d6 0x1992090c32f0bbe 0x180c5bb484185f6) (w 0xce419986ec93d7 0xbc453a8314956f 0x2c1e50885c09587 0xc5a596c6630e91)) (q (w 0x245064b45909a 0x17a25a3c00d001e 0x2d461338b4987f6 0xcc42a181b70a7d) (w 0x2d7e06d816696b3 0x2194433859916a5 0x15b458d886496a7 0x24be2cc892e8adb)))) (q (q (q (w 0xf9c1f2856d10cd 0x4cc3ff456d8242 0x2d861fd84ae9637 0x10745774b65823e) (w 0x13541d583d30956 0x486090856d0dd6 0x190443389eb10d5 0x484197886d0c86)) (q (w 0x486090879f0bbe 0x28443d3870b1295 0x281c31c879b0f42 0x17bc21d84dd096a) (w 0xcbc436812110d2 0xf122b6c86310ce 0x127203cc0790676 0x13cc20188390ffa))) (q (q (w 0x177e1ef885906fa 0x281c375cb550c71 0xf7c42c84f30e17 0x217426e84b50ada) (w 0x21a443585ef09a6 0x15b6197886d0242 0x1c2a3cfc6e90625 0x1374385c86d096a)) (q (w 0x484434886b0bde 0x21723d0c32f10da 0x56c23347a79532 0x15b43d387a08ffb) (w 0x15b619784d30876 0x1e862cc837d164d 0x1ffc25a84030f65 0x2d3c2e889ee8f67))))) (q (q (q (q (w 0x1ebc42987910e16 0x1ecc42d846701b6 0x189c15987ff096a 0x217426e84410876) (w 0x484434832f09a6 0x1e9c335470b8ada 0x110421d84d30e16 0x2192385c56d065e)) (q (w 0x181c281885b0bbe 0x12d443483df1306 0x218c269885d0876 0x11040908b770a2e) (w 0x15b62b6870b065e 0xc622efc26f10a5 0x2dfa18cc7a50dd2 0x60c283470b8b2e))) (q (q (w 0x1ebe2cb858c8f4f 0x16543d9c2250b6d 0x218a4f7c58d1073 0x15b42834a9992be) (w 0x2dce072845a964f 0x26625bac175062d 0x1d6a5bcc3390666 0x1bfc3b54b8d8dfe)) (q (w 0x1d5c2ab476b8b52 0x2cb42864b918d22 0x2d3405b8a0c9727 0x12bc0308b9988ce) (w 0x2e7e2088b9d8956 0x21525d0c07107a1 0xcdc54c4ba38bbe 0x17bc4364a998662)))) (q (q (q (w 0x16942d189aa974b 0xb2c17889ca974f 0x2eae2cc85bc9753 0x9bc36f89551079) (w 0x21544298afd0626 0x60c0c38b630ffe 0x2d9a5d6c86d02d2 0x252c36f8b63030e)) (q (w 0x2c9e593886d02d2 0xfec5b3c3750955 0x274c38984610782 0x27ba5d7c9af12e2) (w 0x17b45bf49ef8726 0x2ece53a85c29763 0x2e7c42e4bb5862e 0xcbc42c8aef09e6))) (q (q (w 0x141c5d6885c976f 0x2ece5d98314975b 0x3941378a6d127d 0x1f7442a885315fa) (w 0x21a45cf885b030e 0x219c28381690242 0x2edc1f087bd07be 0x15b45938bad065e)) (q (w 0x12722b6c12110d2 0x2c406b47818f02 0x1192536c15502a2 0x2bf624e833107f6) (w 0xf023c6c78d0a05 0x1c842064b2795fa 0x218c2898a98881b 0x97c1fd8459066e)))))) (q (q (q (q (q (w 0x2c5e1be8b169533 0x14e21a1c01d0685 0x188435d8543036e 0x214c52a885504de) (w 0x186c0ee855694ab 0x2e8c2ed4bad929e 0x2ee60798466976f 0x2ef62ea8bbb87f6)) (q (w 0x176a5dfcbbb162d 0xfec24e4bc18a12 0x16341ba849c9787 0x97c28983fb178b) (w 0x2f265c0885e978f 0xd0a5e5c25b168d 0x1a5c1e183c10df6 0x5e43ee4343890e))) (q (q (w 0x2f3e0bc8312979b 0x2d5a5e8c9e30c69 0x165c24c88690bde 0x170c0ec861c97a7) (w 0x15142864bd58aa6 0xa0414285d70c3a 0x1bfc3a38bd5034e 0x18d431c85a50b46)) (q (w 0x278c50884870902 0x2dac5c0877f1272 0x2f5e2f789af169e 0x29405582b70559) (w 0x74c0e38999034e 0x1d4429785a50676 0x151428785bd0b86 0x1bfc431869f0e8e)))) (q (q (q (w 0xddc5e3849f0d2e 0x27e450884870902 0x2e0458c86cd155a 0x18fc4d78b4f16d6) (w 0x21a412f83fb17a6 0x207425d886717ae 0x21ac432886110ae 0x2f5e2cc863497a7)) (q (w 0x10a257ecafd124d 0x2f6623584650176 0x17bc4ec4bdb8692 0x21ac5a789e310da) (w 0x16a63b485a897bb 0xd243b4c55f0a6d 0x2f6e1958bda97bf 0x281a5f0c9e313b1))) (q (q (w 0xbc0e64a0782fe 0x2f7637a8bdc97c7 0x144c5f2c3490a6d 0x16f42a1854510c6) (w 0x2dac5df8a1110ca 0x2fa6079846a97cf 0x69c2fd82b70c39 0x14bc2e181d3038e)) (q (w 0x218c3a885450676 0x24e4556881d10c2 0x219c5b58a11135e 0x2fac289850297d7) (w 0x1bfc34f87470a1e 0x165c2d285a30d2e 0x21945e9832917ce 0xeec42b8861177e))))) (q (q (q (q (w 0x284c24084870926 0x122c3ee8bdd10d2 0x1a7e436886710d6 0x2f7a5e9c3290a05) (w 0xda45f44be78a26 0xcbc1f48b8297d7 0x17225f6c25f0826 0x2fac5f64bef86de)) (q (w 0x21a44b8899309fe 0x122c3ee8bbf10ca 0x21ac5ee8a130d3e 0x2efe10f82088d3f) (w 0x2f1a5eec35512e5 0x2f1e249851317a6 0x2e3a34fc69f1701 0x144c2c64bd38a26))) (q (q (w 0x1a7e37a869e97db 0x186c31082870bfd 0x5415381c68deb 0xf14298862103aa) (w 0x1a84193854b06ce 0x24e4556885710c2 0x7561d283c0802b 0xf0402780190cc5)) (q (w 0x116405482a7878a 0x216c19b8a1308be 0x152c37b8857103a 0x103c43685ef0c36) (w 0x2a40ea80150e2e 0x1c4c22c845f0862 0x26bc4b889d31272 0x21ac42b8861066e)))) (q (q (q (w 0x56509885b0d3e 0x6940ee85ff129d 0x1d5c3c486f50aae 0x26bc49c86970dfe) (w 0x117c054840e834b 0x39c429436788b2 0x117c20382a68d43 0x1cd4377833308b2)) (q (w 0x1bd239ac4d10e66 0x1a6429b87850a86 0x1bd62848863036a 0x1c6a3c2c13302cd) (w 0x117c054840f054e 0x2d9c2bf4bf188b2 0xfec594851310ca 0x2d3c3b089af1272))) (q (q (w 0x2d9e198886910ba 0x2fce24c855f1281 0x2fcc43283810afd 0x2d9c22d86a10cc6) (w 0x1bfc37b8747036a 0x2fc419883330672 0x207442b886110d2 0x1d844d789d310c6)) (q (w 0x165c4b88713169e 0x2c44184863697e7 0x131c2628bf30bde 0x1a7c435850110da) (w 0x54509885b096a 0x25c44c98b4f13c6 0xccc5f84bf38b2e 0x26bc49c8bac97eb))))))) (q (q (q (q (q (q (w 0x5a40388784975b 0x4cc258478581b6 0xe04350866297ef 0xf0c1ba8bed10ca) (w 0x18bc5b3845b0f0a 0x1ffc19c8501175a 0x1c5426581b506ce 0x20bc0d287570e8e)) (q (w 0x218434b86ff0dee 0x264c43185b9096a 0x1c4c5fa885d10d2 0x20744d789d312e2) (w 0x2d9c22d41a590ae 0xf0c19887850dea 0xe940ea87ff0a02 0x69426384c90752))) (q (q (w 0x274c43184b510ba 0x264c38989af1272 0x1d5c5d641a592e2 0x1e141e24b678d2e) (w 0x2d9c199850108be 0x132c26385ef0ffe 0x215c43081a510da 0x216c34f885d10d6)) (q (w 0x274c00a85b91426 0x25c44c98713135e 0x1314436401597e6 0xe642584015802a) (w 0xc9a5d6c137034b 0xfec38b825f06ba 0x215c430845906ce 0x105c12f432790d2)))) (q (q (q (w 0x4cc2574bf3865e 0x28325fdc3fb17f3 0x2efc2c74bfd8176 0xfec1cc85d50a12) (w 0x172409984af0962 0x170410b8636977f 0x175c13f81a70b4a 0x154437f87470a1a)) (q (w 0x17bc5888bd50c36 0x278c4d789390efe 0x2f565b58a11169e 0x2ffe2de862f0c35) (w 0x21a419383311281 0x215c430857517aa 0x218c4d789d3103a 0x300e1868b109803))) (q (q (w 0x83c0d3897d0401 0x6d459a85810702 0x21942cc85c11806 0x1d8440e88611802) (w 0x2dac5088b4f13c6 0x1aa42a2874710ce 0x154c2a886ef0dfe 0x131c2628bff0a86)) (q (w 0x26bc49c885710c2 0x264c2808b6b1422 0x17021c0c86712e2 0x5cc39a83a9061a) (w 0x25f640e885710c2 0x215c43081730e69 0x17445cd4735903a 0x1ffc1e1878508b6))))) (q (q (q (q (w 0x253c39a84c9074a 0x18fc366885d12fa 0x284438989af13a6 0x25c44c9850116d6) (w 0xacc08d87dc9737 0x116c31080db01fe 0x14dc1fd854306e6 0x144c1988a991652)) (q (w 0x215c5cd886917e2 0x26bc49c89d3103a 0x264c28081690e26 0x541c0886712e2) (w 0x1a7c435885b1426 0x1e142e6845a81ff 0xe943ff83c30afe 0x253c39a84c90752))) (q (q (w 0x26bc4e9885d12fa 0x28443898b4f0ec2 0x25c44c9850116d6 0x1bbc39984d08e6b) (w 0xe9437a857e89a3 0x21840b984d10752 0xfec2f246f590ae 0x2fc419886f48e67)) (q (w 0x3fc432873517ea 0x274c40e885710c6 0x2d3c3b089af1272 0x25c44c985010e26) (w 0x284c00a838110ce 0x3fe34f886b10b6 0x1d4422c85cd17e1 0x3fc29183370f5a)))) (q (q (q (w 0x1a7c435881d10ae 0x24e44e98a1310b6 0x219c4b88713135e 0x10e44244015802a) (w 0x564358a13002a 0x175c2ea80af0815 0x10745f3825e81ff 0x12bc1cc8b988703)) (q (w 0xe342c646f58956 0x2ad429f47358b5a 0xe6409a8a0d06aa 0x28d23a8c4ab095e) (w 0x1d465df87510b5a 0x12c420f81371419 0x14dc1aa87858956 0xf041ba87510a32))) (q (q (w 0x186c1ae854306c2 0x21842e585ef16ce 0x26bc49c877f10ae 0x148c2dc89710e26) (w 0x12bc1c78b988ea3 0x10741c08b210956 0x21ac1dd875110d2 0x1a7c42e8015096a)) (q (w 0x132c3ff84c5098e 0xf0402783868703 0x14942858387878a 0x20bc381871501fe) (w 0x17bc30d854b0dde 0x24e43bf885710c2 0x131c4b88713135e 0x10745fc4525898a)))))) (q (q (q (q (q (w 0x152e26587ff096a 0x21ac1c0852510c5 0x542a588690892 0x17021c0c69f10ba) (w 0x1eb45ea85991806 0x17bc280838110ce 0x131c262854b10d2 0x21ac40e885710c2)) (q (w 0x24e400a869f10ba 0x28444b88993135e 0x1e121c0c86d16d6 0x218c1a1837517ba) (w 0x1204224885710c2 0xd0e25a848b0fba 0x1bd44b9841f1419 0x3d43c245258732))) (q (q (w 0xe1c198846b0a4a 0x1c0c1a1850b10ca 0x120442b88610dde 0x12d424587dd090e) (w 0x132c3ff84c710ba 0x25c43bf871301fe 0x17bc4178715135e 0x112442b8861098e)) (q (w 0x11aa1a1c481090e 0xd0c43645258662 0x21ac1c0869f002a 0xe0620e8b9c8687) (w 0x541c0834310d1 0x5634f885d096a 0x1d433143439702 0x152e332875c80eb)))) (q (q (q (w 0x13a23a8c38d17e5 0x1192274caa9026e 0x263427e47ad8692 0x2ee43ee48498c72) (w 0x2f845a7497d8916 0x2a6643485ef146b 0x13a2390c72101fd 0x97c1cc83290656)) (q (w 0x10744be44e9883a 0x217450980151532 0x21b443583430d3e 0xd0e09b8aa8802b) (w 0x126411283290b6d 0x1a7e2898bed0b2a 0x59a4bec29304f1 0x1ef40788133010e))) (q (q (w 0x5cc0bd87dd0ffe 0x14e254cc16902f2 0x140a55ac54106d6 0x2ca62898bed075a) (w 0xc5a5b3c35508d5 0x3bc5064b998dbe 0x32c06140f581ea 0x12c405f84268187)) (q (w 0x2e761958ae09737 0x12bc2f4811f13a1 0x95c164851093a3 0x2f561788936977f) (w 0x141a5e1c3751785 0xcdc22c4bdd896a 0x2fd62cc886497c3 0x2fd25ffc94110c5))))) (q (q (q (q (w 0x249443185c11282 0xfb41b783690eda 0x95c188476d8242 0x17ec2fc8ba70592) (w 0x16f25fac63b0c72 0xf942b64c018b46 0x1cfc42f4c0387d6 0x2f6239fc86b002a)) (q (w 0x28d2602c32b06d2 0x21a42f7873f096a 0x1db239fc86d10d6 0x21ac60188670eea) (w 0x5442f873f10da 0x1cfe1fd85d8802b 0x1c923b6c2590b85 0x1c9625784b1071a))) (q (q (w 0x132c4f9c99313e5 0x4cc17187ff0dae 0x214c1378725023e 0x132c58d81668daf) (w 0x36c1e284ff00e2 0x25c45d789971326 0x1b5a392c33716d6 0x54392886316c6)) (q (w 0x11645fd87fe8daf 0x26bc58989d30996 0x159c5644b1b866e 0x21b436b8baf8656) (w 0x1b5e42a801510d2 0x161c1fa809f0b91 0x2e2c0ac84b1071a 0x132c3ff409f8aba)))) (q (q (q (w 0x264c3ee84ff02fe 0x218c58d897108f2 0x217c00a83bb013e 0x1b5c5d7844910da) (w 0x156204fc85f002a 0x18bc2de85c103b6 0x12bc28683fb0baa 0x4cc34c875b0e4a)) (q (w 0x1ffc41786ff02fe 0x11d426584c70fba 0x140427f847908de 0x25c43bf8a111326) (w 0x27c43389af16d6 0x54308885710c2 0x21a4436857510be 0x59c0788bfc813f))) (q (q (w 0xdd41cc83c300e2 0x1f7409984af0962 0x5a40b981790ffe 0x217c04f8b6b132e) (w 0x19b63368970813f 0x2b2236bc9f312e1 0x15740b987ff09b2 0x163c0fa82e093e7)) (q (w 0x2154429859704de 0x2d3c4d18b630ce2 0x136c26c832e8ce3 0x2c6e28b867089b7) (w 0x12d436b801513e6 0x2b224f9c86910da 0x136426d8bfb8ac6 0x1eca5fec1730ffe)))))))) (q (q (q (q (q (q (q (w 0x1ece2c68595076e 0x218c28b87ab06ea 0x27cc5b5899717fa 0x5404f84b50dae) (w 0x17b4312409f90be 0xc4c31c82b30daf 0x1d0c39d86e913c6 0x1aa410149f389fe)) (q (w 0xad410782038d26 0xc4c18a805103b2 0x268c37482e105c6 0x214c1378b4f0c7e) (w 0x20744308b6310aa 0x1aa6436857510d2 0x11aa603c0f916cd 0xdac5644c0981f2))) (q (q (w 0x11ac1c683991662 0x3cc37a84b1173e 0x5e454c87dd16fa 0x1aa600a83bb0d52) (w 0x19b237ac55d13e5 0x27c42d86a9096a 0x2ff458d49f390be 0x216c35484b513e6)) (q (w 0x21a400a886d013e 0x1c04417409f90be 0xcdc1d286a9870e 0x10d621a87ab08ea) (w 0x172204fc09f10b9 0x6bc0f183ab0b6a 0xcc5be81cd0962 0x16d62ae85370a72)))) (q (q (q (w 0x131c4f9cb8d0ab1 0x14040ed8363098a 0x264c2de85c109fe 0x2a665b589711422) (w 0x2df62da88670b32 0x184442b88610a46 0x302e4368865002a 0x9bc1718b650bb5)) (q (w 0x2d965b1885510a6 0xdd42ea862f0afd 0x4cc25784b107f6 0x2d92606c4cb0ffe) (w 0x26bc5a7877f1346 0x302c607c8630a16 0x21a4436886510ba 0x302e04f851910be))) (q (q (w 0x173c0db830d0555 0x2d9429c863710a6 0x16f42e0854316c6 0x1dfc4d189e31422) (w 0x26bc5a78b6b1336 0x219443385cf8b32 0x303c43680150b6a 0x21a4605886d10ca)) (q (w 0x2d9604f851910ba 0x14e429b80330399 0x18fc3748b969817 0x278c5b186390bda) (w 0xfbc26d4c0f969e 0x5ec3ff87bd1823 0x2d8c5a98c0f02e6 0x2d8e43684b5002a))))) (q (q (q (q (w 0x11aa609cb6f1815 0x2d8c5b24c158692 0x27e42e885f013e 0x2b225b1c0f71419) (w 0x2d962ae8b77087a 0x17240f58bcb07e9 0x305e2d6858c9797 0x82260cc567065d)) (q (w 0x16342ca85b100be 0x306e2b185368b63 0x13ea5f2c56317c9 0x2b2260ec4c508de) (w 0x15745bb8c1f8882 0x308e56286069843 0xc4a5cdcb9b0955 0x4d42574c2585e2))) (q (q (w 0xe3c506841f026b 0xbc418a4c278f0a 0xbc0f281cc9853 0x1a8a615c46b0a7a) (w 0x18aa0e3c1c70cc2 0x16f443346a39856 0x2812615c5430ace 0x60c0c487ff124a)) (q (w 0xdbc5644a0582d2 0x28144364c2d8656 0x27c60188670a0e 0x1354616856c940b) (w 0x5404f885d140a 0x28160f282d0813f 0x30be4d7877f0ba9 0x15d4291850d176d)))) (q (q (q (w 0xddc37f87471636 0x21844d78b190efe 0x11bc23a840310ae 0x21a404f84bb1702) (w 0x1f7258dc85f10da 0x14240bc85db1776 0x1dfc3388ba3181e 0x12ec338c869135e)) (q (w 0x21b442f8015013e 0x14c258dcb1b10b6 0xa743064c0f8a86 0x1bdc35082a6853b) (w 0x2d1c1678bcc8d43 0x30ce6018b1a9863 0x30d6195832d0ad9 0xccc23080a7054d))) (q (q (w 0xa9e3a387490dfe 0x7c154837f038d 0x14c41e080a703a6 0xa9c286833708c2) (w 0x16f431785d50bb2 0x215c43084bf0b86 0x71e6008403103a 0xccc23080190789)) (q (w 0x94c32e8ba70caa 0x2ac2e185bd04ae 0x17542ed85f50bee 0x215c430858d0a12) (w 0xdd424f8053103a 0x15b41d98403093a 0x1dfc0e3873117f6 0x1c4c5b489af155a)))))) (q (q (q (q (q (w 0x150c4a5876f12e2 0x30cc4338c351592 0x15d458d801510da 0x16f2153c869013e) (w 0xdd415385170f5e 0x2ab43bf81c7093a 0x1dbc3898b690e62 0x150c4a58971135e)) (q (w 0x15d46198ac910ce 0x21b458d8c35002a 0x71e04f88690806 0x2492153cac30b85) (w 0x21b442a82a70312 0x219c57381690a86 0x2f641b5856d1806 0x30d4564809f0926))) (q (q (w 0x2c6c00a81c710b6 0x15bc0d8860c838f 0x16642e68b7e8553 0x2c5c1be8867166a) (w 0x2194434809f0976 0x1442cf86ec897f 0x16142bf833b066a 0x1574431850b0a5a)) (q (w 0x2ab43b08985097e 0x2d3c20084090e62 0x218458b8971135e 0x21a400a881d10ae) (w 0x27c25d886506fa 0x2f2c43344018a86 0x182431a85970b32 0x18ac195832d0bda)))) (q (q (q (w 0x252c3cd8ac90c46 0x12ec43280150776 0x217c4368401013e 0x177c2eb4401838e) (w 0x12fe42a86230bda 0x216a2e6c59916d9 0x177e198833717b2 0x15b42e183e71249)) (q (w 0x219c4a5876f0802 0x542a1855d0ac6 0x540e385191826 0x218c2ef87108adb) (w 0xdf42008c350ada 0x27c24981c710ca 0x1ec42018be0813f 0x97c1b58468838f))) (q (q (w 0x97c1b584648803 0x15b62898c1288d3 0x1a7a234c41d08d1 0x1bd22efc5630ea2) (w 0x267c57e46f585e2 0xc942ac471193ea 0x2f413c47518bfa 0x16645d8428d851a)) (q (w 0x157429a88670bca 0xeec2a1836b0c0e 0x119425a886d10ca 0x1ec61d8832e8f5f) (w 0x2dec42f49f58692 0x2da42628bf09587 0xcdc4b88b810e26 0x2c6e60e8bf095fb))))) (q (q (q (q (w 0x16f44328597178d 0x219c3b787311756 0x150c2ae894b12e2 0x12ec04f80150776) (w 0xd7c1e04b6d90be 0x261421780ad081a 0x21941be8b170b3e 0x17b431a8597178e)) (q (w 0x1e6c38987310c46 0x215c430894b12e2 0x5404f85cb0776 0x2db4561885f0976) (w 0x14543998b16815b 0x1e44429440d90ca 0x100413380db0e67 0x100604f82b30bd2))) (q (q (w 0x2b0e5a382cd1799 0x88c42a81510f75 0x1eee08f8593142e 0x127c24e83751586) (w 0x165c0b4840107f6 0x30ac27f886509c2 0x15bc5d583290656 0x217c25d849310ce)) (q (w 0x252c3b7873910b6 0x21b405689710e62 0x5458686270a86 0x2b0c1d887ba8803) (w 0xcbc1ba84ff02d2 0xfec209849f093a 0x159c206825f0932 0x27c3138b0d0802)))) (q (q (q (w 0x216c42f84bb002a 0x25c4398894b0e72 0x13fa200c86d015a 0x2f12206c5c30616) (w 0x126612f83fb0bba 0x219458b83fb0c0d 0x103443385670932 0x17b431a86390b2e)) (q (w 0x5404f83bb0802 0x1ce442d885f0976 0x1cc44a5879b0ede 0x21b42a180ad12e2) (w 0x10062f689d8815b 0x1e6c056856f8c46 0x21b425d80151296 0xddc37f40ad90be))) (q (q (w 0x116424e847508de 0x143c2f2874707f6 0x1eee28485cb0aea 0x219a24cc5670931) (w 0x18e42cb8499081a 0x21943dd85ed0c6a 0x2ab419b852d0d9e 0x1dbc3cd8b690e62)) (q (w 0x25c44d788630e72 0x21842a18b6d1296 0x12ec00a809f10ae 0x188c00a440d90be) (w 0x252c3cd840d0802 0x21b4056885f0976 0xe0423487ae815b 0x13a45b1440d883a))))))) (q (q (q (q (q (w 0x10742338b4d0702 0x11a604f80ad10ba 0x14542f582670e65 0x180c159846913ea) (w 0x36c20686230c56 0xe0420e846508ce 0x27c056885d002a 0xcdc5c28734881b)) (q (w 0x15742b3886317e6 0x177c43144698a86 0x1bbc3818387066e 0x2e046008c1d08ea) (w 0x21842ba846910ce 0x21b442f801510ae 0x1ce404f80ad10ba 0x25c4389894b0ede))) (q (q (w 0x103442d89af155a 0xe8c35044998a86 0x1184197847508de 0x17941fd841708b2) (w 0x217c40e885710c2 0xcdc04f80ad10ba 0x18d42bb83c089d3 0xcdc29684e90bda)) (q (w 0x15742b388630a2a 0x12644328bab10ce 0x1dbc43680150a86 0x2da4389894b0f36) (w 0x216c4d78aad12e2 0xcdc5ff440d881a 0x10342b744998662 0x21b400a894b0f36)))) (q (q (q (w 0x218c21a8afc881b 0x16e45d588650bbe 0x172c40e885710c2 0x252c3b7886d10be) (w 0xe0442d89710e26 0x217400a840d096a 0x10d62a1809f015a 0x1f7431b8a070e49)) (q (w 0xf0423c84f90aee 0x172c40e885717e2 0x14b443284c50f36 0x13a442f886d0bda) (w 0x11a428a8543066e 0x157443189af155a 0x103425a838110b6 0x252c4b8871316d2))) (q (q (w 0x159c04f80ad10ba 0x10d600a843510ce 0xc9c38184750ddd 0x21842ba8499070e) (w 0x2c82193c5cb10ae 0x1774234c4ab0756 0x30c443181af1816 0x215c58d8501066e)) (q (w 0x21742e583bb103a 0x39c13a44998c0a 0x19940e982ab055e 0xc5c18982f105f2) (w 0x1afc1678b47041a 0x11e427c86f70fba 0x2184429849908ea 0x1b7c2e5881d10ae))))) (q (w 0x26bc4cd894b0e72 0x18ac15986230c0a 0xe0442d8435064e 0x21b426284c7096a) (w 0x10344b8871316d2 0x217c056801510ba 0xad813e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,1116963082640941102),(43,6494024117452704669832),(58,1012658830855501803807421095942),(60,12322888963681947885575),(79,1089941484876718126),(86,1008876691584049198),(97,63475173277808086433841299),(102,7859141725702904266899),(122,968358042658750510),(127,916177787583101432530488442964),(144,133605763907630),(154,990912328638898323),(175,932356186828923031),(199,1080987619922919581),(201,80273610948643),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(210,1058466873409224843),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,99515601338502),(218,194621209362531),(227,316947410474823938545774420047),(228,10847144907794660253702),(230,11275657350),(231,15436554407),(234,12322848430735546228806),(240,128452205509049651562856456),(255,2170465435547780508135207559380998),(256,10994520702001000833034),(257,2150183021712667094620374800023562),(258,10994736881380184383498),(260,11544125578),(261,15704883371),(303,1094503916161794094),(305,16107577488),(306,66196621656208829318381718),(313,282280554095039643588122443794),(316,12081062034),(317,16241811602),(325,126034796609696959604080660),(326,12416606363),(334,134706416484541),(339,38690238422650497435828256),(340,74055635756519731484065992),(362,16644513944),(363,11806492698715896414225),(396,14056995477908089077792),(415,12027664488512367419398),(416,12027736546106405347334),(417,8966104026352293486731),(435,6937420966373282454330931436748870),(449,12175256455500821782538),(450,12175328513094859710474),(451,827043686533885362014251483206),(508,131956429463696),(512,14020628948305098539054),(517,12470404365078758055954),(519,12470512453668838203410),(547,9003002017000365203609),(549,309521584070567438007627341874),(554,11142315338119445266446),(564,1053963273782313166),(607,13651712138403350593582),(616,2515266406971510306941989988876316),(621,121510733349021),(625,123160135155868),(626,932353985255489675),(641,8707921672962785788108),(646,194620672491619),(647,194621209395299),(648,1441220604195176496),(650,15705358563),(651,16242229475),(652,16242262243),(658,14429634631),(669,1044962122311188519),(677,13318999609771288756258),(683,13282160193960348811304),(684,13282196222757367775272),(685,13282196226605859799080),(688,136904768659667),(694,1121529913650512103),(695,114857140386843969637285934),(696,120960977617057),(700,20106865613482366968483541180318138385),(724,14610325769466728251436),(725,2515288693821595292415957181939756),(728,1058470171004977307),(730,616566985978867840577112334382),(742,4722929494952654995550),(743,2576043722248195549957165803993952755300810785),(760,113643749955256794804297784),(766,13724918087124272185396),(767,13724936101522781667380),(768,13724936103172250435636),(771,1035946125889749192),(799,28992077918),(810,14351864145614343323654),(811,8486466158039661658246),(812,14499438098204019736582),(813,14647012050793696149510),(814,14315123789751604543522),(815,2312442300355490579888528234397714),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,1117021357562339383),(820,101716839432344),(821,1121530463741853896),(822,576514084926357536),(823,3547451),(824,41377130293826393198236091662455242798),(825,3318025),(827,3318031),(829,3481873),(830,3186967),(832,3449113),(833,3186971),(836,3318043),(837,3350811),(838,3416349),(840,14499591230488700059682),(841,14647165183078376472610),(842,14794739135668052885538),(843,14499591248083033849922),(844,3187043),(845,990912328437547147),(846,3186983),(847,8966198612941531070510),(849,9187523510829668032710),(850,3187015),(851,3186987),(852,454634856505791657618867495018493681123394),(854,3350827),(855,2629935),(858,20335034462),(859,2744623),(860,3547439),(861,1396182408629731366),(862,963869287847886934),(864,3252585),(865,123709354041495),(867,34155991790803598891679782),(869,2810167),(870,3547447),(872,2580783),(875,136904768422005),(876,136905573687442),(878,80273610948709),(883,4722789871818260496410),(884,3547457),(885,4722929496601049923644),(886,2028448957264014187361744988487686),(888,3285323),(889,3318091),(890,41377110001486974984899440450235490336),(891,15052993570294320398402),(892,3318099),(895,14942313105852063088706),(896,3187019),(898,1035908187906162790),(899,1089951383434608754),(900,262466865186225991416331452422),(901,71633577741663380926431324),(904,1022603455791620132633085337674),(905,3514703),(906,3187027),(908,1080944184179867760),(910,810746350761476242),(912,503637179181652529255754080857739783372866),(913,8670983144970466771151),(917,14020628948305098539068),(918,11806492698166207709209),(920,3514715),(922,1085496717980950733),(923,702641815480746012),(927,1666447868389384242),(928,4722789854223926706202),(930,1116972981198831736),(933,100949254004975754705297487),(935,12416606354),(936,7545947725658798511526516850327592),(940,1053922586415644778),(943,3023211),(944,3416427),(945,3481963),(948,1085494518957547718),(949,2271899778577775247328590166507564),(950,1657395039200673809),(953,1950089428668399638),(954,24764219486),(955,563003285842886688),(957,38687840053155602192662542),(958,309513723986488409139785637902),(959,3449203),(960,287236849347507371761057022026),(962,66499000721093870488698926),(966,1062978719844090062),(968,4722789852024635015190),(969,113809252540462),(970,11806492700365767835677),(971,122408203798455938494070850),(972,1056814),(974,15906537672),(975,1950129011422593056),(976,21270183513565901537836806884918157372),(979,15101296797),(980,136355885326525),(981,12322888965331752706122),(982,127008023134409),(984,14832795848),(985,1080993118353596618),(1005,684627416971264024),(1022,14430126241),(1039,127008023134415),(1041,80273610948662),(1043,80273610948666),(1045,927821796849270862),(1047,14315123807345938333762),(1049,981864992377716826),(1051,1008886590141939808),(1052,8855504637700056121546),(1054,11585118278274758623261),(1056,123617277192007761833295906),(1058,73753441132045579415355603),(1060,2596457949339663019897467078934560),(1062,21542994014),(1064,80273610948732),(1169,133605361377478),(1170,9664602161),(1171,1504255607157899334),(1172,196819561537603),(1173,196819561537571),(1174,113813011112078),(1175,4722929494952654913584),(1176,3383655),(1177,16926990832651539952484374),(1178,9150621011627119288416),(1179,576512433376854048),(1180,3449209),(1181,3088705),(1182,38690090763120168722120729),(1183,11806425166162566578193),(1184,1094503917638443206),(1185,3383599),(1186,103670111835338168452448288),(1187,124524082331787358871683128),(1188,118211795427475),(1189,27717009502),(1190,3121521),(1191,4722911482202540408888),(1192,23690477662),(1193,576514084926324768),(1194,3383611),(1195,3481959),(1196,1914086473058533414),(1197,4722911475605470642232),(1198,1058466873409683663),(1199,9150666051479267770566),(1200,3383667),(1201,14228775057),(1202,129758144512043),(1203,11142297321521979711530),(1204,2515288693821595256373964144181282),(1205,1661854653933240334),(1206,11806492730052581908512),(1207,8855419025868775497821),(1208,28723642462),(1209,118210788794503),(1210,123159933796447),(1211,11142315338119512449038),(1212,123709823869133),(1213,37783101092860987563130918),(1214,16443138194),(1215,14430052502),(1216,14228742344),(1217,136905574195437),(1218,12765709902292852490266),(1219,1085493968262193286),(1220,12987016787982040104992),(1221,1445688469694529562),(1222,3121505),(1223,963850593868234838),(1224,2535588437305695620888026249879581),(1225,3514721),(1226,2892097),(1227,3481935),(1228,2028466290842674116885172300431366),(1229,3449143),(1230,3121473),(1231,3383643),(1232,2842939),(1233,3416379),(1234,15033442400),(1235,119861129740383),(1236,86322065752122),(1237,2028448957264014187371642338213922),(1238,123709890977999),(1239,28186771550),(1240,15101231311),(1241,119861129502799),(1242,1008926173097484383),(1243,3481903),(1244,1445681871819423758),(1245,123159932821562),(1246,8265105195616082903135),(1247,123159665295455),(1248,123159664386094),(1249,119861129502774),(1250,133605831188693),(1251,123159933059167),(1252,3383607),(1253,4464634531777025081376),(1254,2629943),(1255,1445686270402805782),(1256,777500098112323837167787278395),(1257,3449175),(1258,3383639),(1259,3088727),(1261,4722789847626051534862),(1262,136353803845689),(1263,1117015867252219958),(1264,9187573055373639852232),(1265,3416445),(1266,136354475016249),(1267,990912324880752787),(1268,123159664386106),(1269,1121529914053157077),(1270,1094504467595583658),(1271,8855495625552529318092),(1272,38687840053155601924227086),(1273,2434149150677748508063339809095720),(1275,133605831123122),(1276,3416411),(1277,1896072624640409638),(1278,9187528005075795230806),(1279,136355549806721),(1280,990912328639307915),(1281,10469482555),(1282,101716906533016),(1284,13208413754460270542886),(1285,299615645461936823977917153327),(1286,80273610948654),(1287,118211795402899),(1288,3481969),(1289,1117010361842343982),(1290,1008926173768187997),(1292,16108069036),(1293,3383659),(1294,94905289007684416478355482),(1295,28714054462873773724016654),(1296,120410080493651),(1297,3039547),(1298,1085496168627437740),(1299,16644513965),(1300,1715941830799327264),(1301,38690238436154699315347488),(1302,1035947767102824487),(1303,255044362147287244147764895758),(1304,11843386224801097678908),(1305,3121515),(1306,4722929496601049923630),(1307,3039543),(1308,118207634554926),(1309,316950433453554850310979813432),(1310,28714165183877209697525786),(1311,29319956259256182507708430),(1312,123159933730911),(1313,3122240455364105195389349438561857214248787978),(1314,2028404384168011861222355525255174),(1315,78620316352528),(1316,2028466291749516060052333485178886),(1317,3416435),(1318,14020628948305098670140),(1319,13651153631026661179442),(1320,8265127718561686536288),(1321,136349642858551),(1322,7626953603621189602768035972317230),(1323,1089994268951330911),(1324,123159127515190),(1325,9150593980132542062647),(1326,123159127752799),(1327,132505379922124),(1328,963853888912826423),(1329,13208332681418425950255),(1330,31435871654542306642804758),(1331,129207784136843),(1332,1058466322848465038),(1333,129207784038539),(1334,544757697290793403921059741836),(1335,1058469072097337439),(1336,11806492734450561318944),(1337,113643749955255696299327544),(1338,3023169),(1339,284754923200821343185275166746),(1340,13651108582383788974135),(1341,38687840089188797795008534),(1342,31133455732197912253710374),(1343,11585073225236054728730),(1344,13355929156954310008879),(1345,1400678314561585194),(1346,8265069166818728394847),(1347,1103514963975757970),(1348,963858841211682832),(1349,1950091627960090666),(1350,1035951074228093023),(1351,1035951073422786655),(1352,71637378225854510466957447),(1353,2028463815567242959403672777801746),(1354,2028463814962558657141726528421898),(1355,927808051544481870),(1356,174245343485123592135601583605499386413088),(1357,16107307057),(1358,113643749955250747422998553),(1359,131951059410991),(1360,113643491664804369251631160),(1361,114852675792884724251983932),(1362,4722789853673566847002),(1363,118211393167510),(1364,1094495120404332698),(1365,13577380167729594327088),(1366,3449191),(1367,1040449725315760270),(1368,1013430326440575130),(1369,123709890977992),(1370,127008761258150),(1371,16617114724944771795730637837180223498),(1372,120410617782426),(1373,15101296795),(1374,968389382498336903),(1375,128657491845258),(1376,14228750535),(1377,75262458341029440053952545),(1378,121510196510920),(1379,995413729310507158),(1380,136905439903956),(1381,113643749955257344492765209),(1382,14430126281),(1383,118211594543307),(1384,15101296791),(1385,16712007797),(1386,16711614569),(1387,8043744266731232739423),(1388,16616688732438838669006218255830958086),(1389,123709823836370),(1390,1117012568180719711),(1391,1013428127953846422),(1392,16175079636),(1393,119860592631862),(1394,981897978665754648),(1395,15101173920),(1396,119861130412127),(1397,1053959974374162527),(1398,963883579619401744),(1399,117661569376302),(1400,1080981572138434655),(1401,15101296793),(1402,119861129502778),(1403,1035947775424774239),(1404,119861129502766),(1405,981902376712265752),(1407,1080983771698561119),(1408,1053965471932301407),(1409,123159127515182),(1410,133605361377430),(1411,1914100217960824880),(1412,1094498968963555482),(1413,1013430326775750810),(1414,16712106153),(1415,38687692510729859577937942),(1416,38690238458685344117882936),(1417,4722803383716721393696),(1418,1657395039200706577),(1419,38689574254288856049926223),(1420,563003285842837578),(1422,15503794342),(1423,1099011915513651410),(1424,8634067138824709456076),(1425,1441220603993653277),(1426,7505387856700126030729720984199195),(1427,856755460423944312410004381770),(1428,73450951463264434129682638),(1429,13356005721448725102666),(1430,13097485548602093813766),(1431,23287824478),(1432,64987548258139110620332170),(1433,1040449725517127830),(1434,594281945740359474463745065006),(1435,900821639964467334),(1436,11806564795896782323744),(1437,13577380165530571079721),(1438,13577380161132188983369),(1439,16712106041),(1440,134156727762995),(1441,12685041810),(1442,576512433108418592),(1444,134156727500883),(1445,15200693630821596856352),(1446,14430126215),(1447,27918336094),(1448,134156726722611),(1449,594281945740359472264587477038),(1450,25569525854),(1451,4722929496601989464156),(1452,127000640020519),(1453,1855545176132223073),(1454,13208413754460270772294),(1455,87971266150423),(1456,120960977158227),(1458,1121529364297343187),(1459,127008022642823),(1460,3514711),(1461,28455207006),(1463,136904701657257),(1464,1950088878576943126),(1465,103366625961301253300871193),(1466,11806492698715963465745),(1467,136905574195431),(1468,2028466291749552967052931537059858),(1470,102444410843888733126166489918076865196354856116943406696065515552),(1472,576514084926357592),(1473,79171347136545),(1475,11807037737630337302560),(1476,70126220951341723301773511),(1477,8560329705974331457736),(1478,13318999627365622546498),(1479,1117026313418997970),(1480,2271889873848535090615370251567138),(1481,262474119589653374185372729350),(1482,74961296599084641446232110),(1483,96723253146667727544762400),(1484,1855553418979311648),(1485,8929215044004330766538),(1486,16175079625),(1487,990912328974901294),(1488,113813011087375),(1489,7717937198),(1490,66528306159662),(1491,20771479616325677961960456857401491490),(1492,37783396497488938667343897),(1493,13577380167729594327144),(1494,1058466873409249419),(1495,136905439977673),(1497,4722875446806169649184),(1498,4722875446805901213728),(1499,1666395090623021102),(1500,14430126233),(1501,14429659219),(1502,13651558972585377947746),(1503,11806479223655571611689),(1504,1666456664415027250),(1505,12766097270135124099163),(1508,8264717857457403789358),(1511,11806492721256757395481),(1512,15385161086953331720284),(1513,9150679564477508780242),(1514,4722929484504072847392),(1515,114852675792886373922201692),(1516,1089990971021230278),(1517,1089998118048161993),(1518,15100805213),(1519,1085494518957662409),(1521,11275657367),(1522,1121523315976626377),(1523,8966203116541158547657),(1524,14430027929),(1525,14430052505),(1526,1094504467595583690),(1527,132506990485680),(1529,8966176086145489240110),(1530,4237577170420660731499775367793933014593404962),(1531,120960977551517),(1532,120960977617053),(1534,616567288099597239939328491553),(1536,13577380167729594302541),(1537,132506251690030),(1538,133055538454729),(1539,15503908999),(1540,14430027911),(1541,127558852821160),(1542,503678055072470561692792902130453353046062),(1543,1612416766616059942),(1544,1085489020929286289),(1545,136904768807138),(1546,127008023060630),(1547,1085496717980836042),(1548,1121528814004502732),(1549,1121523315976511686),(1550,106390195055573523063562325),(1551,1121531013631901917),(1552,1121529364297343197),(1553,8486497687635368706248),(1554,11806492736649853075488),(1555,66499000721095519756140590),(1556,11806492736649853009952),(1558,16712089801),(1559,4722888963654916227154),(1562,123709353361454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2398193,get4 s2398193 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2398193 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48213ac8450bc9 0xc9e04f80ad06de 0x21b21c0c51317c9 0xc9c31185ed146a) (w 0x5a459c440d802a 0x252c36f850707da 0x219c193862b0566 0x48420684b51806)) (q (w 0x5600a80ad013e 0x27e28786990cb9 0x2e6a056c36f0c45 0x4864f787b3065a) (w 0x2a52193c34f0a6d 0xc8c1a0405580aa 0x29433187090dfa 0x127424f802100a6))) (q (q (w 0x27544cf845b08b2 0x822206c4fb0e72 0x2141e84435844a 0xfe458c80f506ea) (w 0x15741fd8bd908d6 0x124c42f881f069e 0x13a621e832e8933 0x15de436867110bd)) (q (w 0x10b43528729091d 0xcc41af8bd9067e 0x142c297852d0046 0x21642a1849910c6) (w 0x1124249861110d2 0x2ab42bb88650fba 0x21b42b784fb135e 0x1e6c39c84ff02f2)))) (q (q (q (w 0x123e42f80151296 0x15942358be30a81 0x12fa24cc34f064e 0x21450644bf8a86) (w 0x1e4c1e840858112 0xfec20a849d06ea 0xf242c6456f88ca 0x13fc39c899f0ade)) (q (w 0x2f422bbc01510b2 0x13fc2bb873b0b2e 0x20bc38083848aef 0x5ec03687bc8bbf) (w 0x1ffc56180d10296 0xba409f8627161a 0x18d431d832f0bda 0x5a408f886d185a))) (q (q (w 0x177c1d183a709fe 0x14c42b88610aea 0x15745d588668bbf 0x14b2338cc130a86) (w 0x188c32a8543067a 0x17542ed85ed0156 0x19c443646a18a16 0xdec41786a110c6)) (q (w 0x21842ef88650a32 0x11d400a881d10ae 0x1e6c3b7873908de 0x26bc3bf8aad1296) (w 0x14c5c084790fba 0x25c4398849d093e 0x123c42d88690806 0x5941e8437b90be))))) (q (q (q (q (w 0x5442c8393091f 0x177c28c84988bbf 0x216442d834f08d6 0x10f44ae4499802a) (w 0x11e45b946a18882 0x1ba42008b968d4b 0x100639d89e30e86 0x188c042853507a1)) (q (w 0x10f420c83f913de 0x25745cd8b65065a 0x21b420086bf97fa 0x216424c83930892) (w 0xdec42e885f002a 0x100435f84fe8803 0x112400a88590726 0x217c1bd885d0932))) (q (q (w 0x252c3b786708803 0x100428c886d10ca 0xcbc2208b9e8803 0xecc50c8c2d1306) (w 0xe4c2c68595044a 0x12413886628933 0x28e437e85db10a6 0x1194235833f07f6)) (q (w 0x14bc198835f0046 0x216c40e88570a5a 0x188c2f68bbc8047 0x5e43ee80230a86) (w 0x1dfc42d84ff09f6 0x252c4d78739155a 0x216c24c88650a16 0x21a442e801510b2)))) (q (q (q (w 0xcbc350898286bf 0x8941d98c2d1432 0x145c1c9858d0b2a 0x113425f852c8933) (w 0x2ab43bf84fb176e 0x142c4a589af0e72 0x145c1af849910ca 0xdec42e840110c6)) (q (w 0x21a442f801510b2 0x4861c9812086bf 0xd021bdc4db0961 0x100622d84590042) (w 0xf441ba8ba50f01 0xfe420a8509010a 0x2f6c1fd8bd912be 0x21a4435881f069e))) (q (q (w 0x100c206449990ba 0x148c24c885b1426 0x5442c881d10ae 0x21742ba835f10be) (w 0x28e4235440d90d2 0x165c2c683c9072e 0x284400a88590b7a 0x145c2a28b9516d6)) (q (w 0x217c433840d10c6 0x15ba206c35f10d6 0x5442c89710e62 0x5442c834f17b2) (w 0xd145ec449990ba 0x17bc2bb44bf8656 0x1ef4197817b10da 0x145c25f83e307aa)))))) (q (q (q (q (q (w 0x5442c886b0932 0x10345ca886910ba 0x11aa206c35f10be 0x5442c834f0bbe) (w 0x1514385858c8933 0x17bc24c88630a2e 0x21641c9886b10d2 0x12fe4368867002a)) (q (w 0x12fc42f835f1729 0x13fa25fc40d06be 0x1e8c4c983e31706 0x165c43685ef0c6a) (w 0x217c24c85170b1a 0xe4c434835f10d6 0x12fc00a8859081a 0x10361af885f172a))) (q (q (w 0x122c23580f50fb9 0x12661c58c1681eb 0x1cf4366893914a9 0x21ac42f84fb0e86) (w 0x103428c835f10d2 0x3d400281cc897f 0xc9c2a081e9097e 0xd7c435885f069e)) (q (w 0x5442c840d0a32 0x12fe2f7863881eb 0xd7c42f80f51729 0x8c3098bbc81eb) (w 0x112427d848b0fba 0x252c39c850b002a 0x218c4d7877f155a 0x13ea011c86910d6)))) (q (q (q (w 0x252c39c80231426 0x217c20680f510ca 0x95c332402386be 0x6f429740f584a6) (w 0x9fc13941bd8a9a 0x9fe1a2825e84a7 0x283412f841b065d 0x1d421afc353068e)) (q (w 0x85c332875d0f16 0xa242de85c103b6 0x1bfc3c485fc881b 0x15de1c9869e8adf) (w 0x177e4b887310941 0x2c62206c40d0c69 0x25042b1825f07f6 0xe2c1cb885d06be))) (q (q (w 0x21b434f857706ea 0x1dbc3cd840c86bf 0x21942cc8b531296 0x172c40e886106be) (w 0x21ac436852310ce 0xaaa1afc01510b2 0x180c2f2440d8566 0x9fe13f84648aef)) (q (w 0x104c27f89631705 0x5442c885b04fe 0x109213fc02310be 0x21641ee825f13c2) (w 0x452338c493002a 0x5cc3ff80cb01da 0x5ec3de81690086 0x106c1eb832e8d3f))))) (q (q (q (q (w 0x1ef4338869f04be 0x97e00a885902f6 0x21741ee83d717e5 0x13fc0bd87bd04be) (w 0x112400a885910d6 0x254413f84790fba 0x217c0118bc906be 0x152410b869484bf)) (q (w 0x17f42de85c10f0e 0x1e6c31a84370512 0x16644a58b530ede 0xd7c431825f10ca) (w 0x217c40e886110da 0x2f2443380230b96 0x1f741a78be88047 0x21643088a130916))) (q (q (w 0x254413f4217802a 0x217c5e4802308ee 0x97c2e6886484bf 0x85c431854510da) (w 0x8c433885f1792 0x5ec1f187bc8047 0x97e1ea8a5e842f 0x15b213fc42108cd)) (q (w 0x85c336435f8aba 0xf4210bc01510b2 0x85c42f45cd86ea 0xeb456240238046) (w 0x19c613385e6842f 0x28442c08b3d00a9 0x2d3c5b58b350ec2 0x5442b88610a16)))) (q (q (q (w 0x15643288670b32 0x2d9c28b85b113dd 0x1e141a883d10052 0xcba34fc3930962) (w 0x15041b7802f184e 0xd3c1938b9f08d6 0x1a7c28c805510c6 0x1ffc26384c5096a)) (q (w 0x21b425d885d0996 0x5442c885f0046 0xd4c1e846bf90d2 0xfe450680850d9f) (w 0x2e6c28b80bf026e 0x25741c981210962 0x4862ae8c0a810b 0x2a621fcc26f14f5))) (q (q (w 0x252c39c898908ee 0x218443380550b32 0x297a377c86510ae 0xe2425786bf0822) (w 0x132c3ff81330962 0x217400a8859096a 0x217c011886d0976 0x25845d185d88d7f)) (q (w 0x16d443585ef1696 0x1afc42d86ef0a32 0x12c41c984af07f6 0x216442e84b50266) (w 0x132c3ff8869002a 0x8c25d84c5098e 0x30322dac85f10da 0x142c5a787611496))))))) (q (q (q (q (q (q (w 0x4cc258839310ca 0x217425a84cb0ffe 0x216442f80230976 0x2df450946ef802a) (w 0x1bbc43185b508ee 0x219428c86bf10b6 0x21a409984b10726 0x1ffc25a885710c2)) (q (w 0x21b425d885d0996 0x5442c885f0046 0x4d621181348b6b 0x1dbc2e083dd1249) (w 0xcbc433894b0b32 0xe2420b886514be 0x21b425884af0726 0x16d4099801510b2))) (q (q (w 0x12ec265885d0ffe 0x8c25a885f10da 0x11ac05d881e8b6b 0xb3c31546bf869e) (w 0xd1c60d46ef8aca 0x21634f80848e03 0x21443285190b9d 0x132c3ff85b5096a)) (q (w 0x217c01184bb10ba 0x21b4434801510b2 0x21402a45cf90ce 0x1ef41f185cf10c6) (w 0x12d400a885902f6 0x217426384c50b6a 0x21b426587ff0976 0x156434885f0046)))) (q (q (q (w 0xf74197841717f1 0x1ffc02a87bd07ae 0x217400a88590996 0x12d442f886d0976) (w 0x217c2da817b0046 0x156201845a8047 0x59a042c6cd0819 0xe54506440d825e)) (q (w 0x173e2f789ca8b6b 0xb9234fc94b128d 0x172c5d747099342 0x216461a89b08e17) (w 0xcba00ac023002a 0x1e6400a40238882 0x1c9633782e4802b 0x2e9a399c6cd055d))) (q (q (w 0x127a39dc5fb0bf2 0x150c2e1473d824a 0x144c4af47519422 0x1e164f2861c8f03) (w 0x1e6601780bb0339 0x1ebe32e86a70409 0x21fa3ddc12f1045 0xf3c25947bd8b32)) (q (w 0x22123ffc41f08da 0x3cc3ef481d8596 0x13dc44289df0916 0x21562898594908b) (w 0xe82430c84d0a21 0x18ea431c3d107ae 0x12a41e8486585ea 0x11aa433cabd06a2))))) (q (q (q (q (w 0x154c5d3486d86a2 0x4c43dd49258aa2 0x251e2fd89248f77 0x2aaa4a8c5a30b81) (w 0xbe4189495f94ea 0x91c32e49d9858a 0x137419749f58486 0xb0c1894a0789be)) (q (w 0x91c0d34a1385d6 0x344114a178486 0x173251ac009001e 0x2fc25545cd80e2) (w 0xdd41e34a398962 0x2fb4289883894ab 0x2a5630986349073 0x1dca50ec1251439))) (q (q (w 0x307c3114a9981b6 0x2b0e13785d6957b 0xaa656482a90cd5 0x1702381c6930e05) (w 0x28dc1574afd8b2e 0x18ac2f682b30baa 0x1d7c2e14a378c46 0x1e64235475f8b0a)) (q (w 0x7f44b54b1b88ca 0xeac1fa496b9556 0x203417a8a5c966b 0x29ea59cca4109b6) (w 0x264253dc63d0576 0xbbc53d49918bde 0x2c3e15d8b0e967b 0x20da5a3c9cf062d)))) (q (q (q (w 0x2e40d04b4b81f2 0x12c421d87b096a7 0x25f42f24b638966 0x273c1894b6d8bd6) (w 0x18f417782bb139f 0x2dee20e85ea96e7 0x10742f282930bd5 0x2df61088a448527)) (q (w 0x107414982790bd5 0x2dfe2cc8a5c8527 0x2a12587c63d161d 0x2e0e520813b0272) (w 0x257e12c895f1851 0x273e31e8a53139d 0x20ca5c2c2bb168d 0x7325cac0f901ee))) (q (q (w 0x2e5e29b854103d2 0x29045cdc34f08d5 0x6fc3304b9f92ea 0xab41578a1704da) (w 0x1ba436683171426 0x23840fe85850ece 0x5e415d8375072e 0x1fa402483d10a12)) (q (w 0x3cc5ca8165172e 0x223c5cf80db01f2 0x290431e834f10ee 0x237442e88db12ea) (w 0x1f1a5cfc8a51062 0x93412588e307c6 0xabc06d846a9747 0xaec18b86df1392)))))) (q (q (q (q (q (w 0x2e8c5f487e902f2 0x2e9643b81c10c7a 0x29c1378b2d0a1d 0x14cc0fe81fb0032) (w 0x8e411e82af0556 0x1b7c4a189c91262 0x2cb60e0863d062e 0xcc445288311746)) (q (w 0x36409881669763 0x2d414f89b51066 0x3cc5dc8117087a 0xacc15d86270fd2) (w 0x2a345d2835110ee 0x25d446d885d173e 0x4c44194bb79482 0x3cc5dc8167017e))) (q (q (w 0x1f1c3f4880b0116 0x2ef60bd817902e6 0x2ec415e8bb711cd 0x223c5d28351177a) (w 0x236c4ba8a4110ee 0x2e7e5cf8a8d10ba 0xb925d8c1790fd1 0x2dca368c2390da2)) (q (w 0x5c418a4bb782da 0x32c08b4bbd85de 0xacc15d87eb178b 0x10840614bc790f2) (w 0x9bc0ba88f30fd6 0x2f1c1558a1f04ce 0x266c36f8bbd101a 0x18f411e86b31286)))) (q (q (q (w 0x25d407b889110f2 0x1f24125816300e2 0x13ac42f8a410116 0x1afc47640c3973e) (w 0x217c52080c30382 0x25d45cf84eb10f2 0x1ace1f187c88187 0x287e126824b11e2)) (q (w 0x30c0b380bf08cd 0x45a061c97501ee 0xaec3f58bb9087e 0x20340b88b2d0566) (w 0x20dc27281310662 0x1f241ea832f10da 0x21e441a88a707c6 0x25fc42f8a1f1122))) (q (q (w 0x13ac06189b502ce 0x2f1e4ba8a41173e 0xcbc0b883d70f91 0x19ac159843d165a) (w 0x150c41a88a70c56 0x70419886c7126a 0x119c29188f110be 0x22442728131101a)) (q (w 0x26d40b3897f143e 0x217c4ba8a410186 0x2e7c2758bc710f2 0x2f1c1a788ec978f) (w 0x2904436883709ca 0x30c5cf84eb12ea 0x2f1e0ba893e89cb 0x9345e4c51111ed))))) (q (q (q (q (w 0x5d45964bcb91e2 0x2f2c35982bb0496 0x70415789c90dbe 0x2904198834f151a) (w 0x224442f8835114e 0x3cc3f582bb01b6 0x13ac43c897509ca 0x5d43594bcb973e)) (q (w 0x1ba42e1831711e2 0x16143b387610ee2 0x2e5c29f85090a86 0x24cc0db81c111da) (w 0xe5c47781fd143e 0xaec5e583d106ea 0x3e407988370fd6 0x30c4da84e501b6))) (q (q (w 0x13ac42f88791122 0x18f45208975173e 0x23c41ba875e8187 0x18f404583e307a2) (w 0x8ec2e6858489cb 0xc5c36f89431436 0x150c27287c902ea 0x18f42a0853f0a12)) (q (w 0x2d8a2e6c85f143e 0xd3c1e480fb016e 0x57c5b146b386a6 0x1acc2e688ef0726) (w 0x57e07e8b1d0186 0x4e441b808f0d9d 0x1ace1c98b630276 0x59c367c13b14a1)))) (q (q (q (w 0x57c2e68353079a 0x30c58e86b311de 0xf243678b6282bf 0x20da2e6c0c306a6) (w 0xf2c0b380f101da 0xf2e0618b63072a 0x2034177898b1779 0x18f408f81331122)) (q (w 0x1fac15d815e8ebf 0x13943e4875f0796 0x150429f85090a86 0x2c7435988ef0b9a) (w 0x6dc06181c111da 0x22420afc85f143e 0x2c7435988ef03fa 0x23b40db80c302be))) (q (q (w 0x57e42f88790382 0x29ea272c5090b09 0x2cb447645cd84de 0xf4428982b90662) (w 0x23cc1c98595034e 0x9a413788ef0cc2 0x7f40fb81fb04da 0x255411c82e303ea)) (q (w 0x18f418a86df1286 0x217c41a88eb114e 0x19ac50588f48ebf 0x1acc350850911da) (w 0x7f447783930b2a 0x1b44478885f03ea 0xf8c1eb83dd065e 0x287c3af81710f92)))))))) (q (q (q (q (q (q (q (w 0x2034009808f05de 0x47c09986cf1122 0x57c43c885f0186 0x1ace1b7862a8d43) (w 0x279415d87eb0796 0xf2e35088790566 0x8f4157807116bd 0x2f22368c9431392)) (q (w 0x287c1e586d10dbe 0x1a840af887910be 0x107c233415f9122 0x21c04188370797) (w 0x29e2350c165137e 0x165452b83fb0a12 0x1b464df8aa90966 0x1b4402e8b670121))) (q (q (w 0x8ec0fa81fd11de 0x1b7c476894312c2 0xaec0ba8317145e 0x224452c89bf0c7a) (w 0x1f24125816500e2 0x25ca4c5c85f0d42 0x1fac4df89b5805a 0x282e061815f1316)) (q (w 0x14441b58ac913c9 0x203426d8a5d17d2 0x22444df863d177a 0x2c02528c85f0496) (w 0x258411d86d103fa 0x10ec52886df1286 0x16c55484b10966 0x1fac505809100ba)))) (q (q (q (w 0x1a843e4824b1316 0x26fc42f80c300e2 0x1a86448815f14b2 0x7d417082f114b9) (w 0x142c47783990da2 0x176c2848b97151e 0xab436289a31496 0x10742318a5704de)) (q (w 0x2a1406d889107f6 0x1fac15d80f901ee 0x1b4652c89bf01e6 0x2ce44768349172d) (w 0x268c2c282e10a16 0xab436486c50ec6 0x26fc52b851904de 0x217c58081fd14b2))) (q (q (w 0xbb418846c59122 0x9a43308a17034e 0xab40dc81bf04da 0x1d9c37486cd055e) (w 0x1b1414985090b0a 0xdd41cc8b0103fa 0x12436884b3095e 0x3dc3f58a850576)) (q (w 0x59c06d80f901e6 0x229c061863d0d42 0x26fc42f883511d6 0x1a86448815f14b2) (w 0xb9450b81fb0cc1 0x9a4374866f0622 0x14cc53e875504da 0x26fa362c1c10c7a))))) (q (q (q (q (w 0xd542a046c988ce 0x1b460db81c111da 0xaac159862713c9 0x176428485ed0da2) (w 0x1b4c4cd877f0bb6 0x107452b826f05c6 0x203417786c907f6 0x47c0998b8302c2)) (q (w 0x30c52c88910d42 0x57e0af89bf10be 0x10d62ca84350b19 0x13b445a802d08d5) (w 0x231a350c15f09de 0x305419746c98efa 0x16541db85170da7 0x1b240fe8b010b26))) (q (q (w 0x16c3e184b102f6 0x107c415808300ba 0x22d403880c30822 0x58c445885909da) (w 0x1074350815f09de 0x13bc45a80c308ce 0x2c3a350c15f09da 0x59435046c98496)) (q (w 0x1f9c07b87da8d43 0x262e1a785408eab 0x440ce8a2f0e0a 0x1c43c989bd0346) (w 0x1e4e047808b011a 0x11ac08d83450089 0x57c0bd87930566 0x26f40d4808b0022)))) (q (q (q (w 0x234411808d011e 0x1f6c0b286a1011e 0x26f6350808f011a 0x2d419783710229) (w 0xe245b144198832 0x1df446c4a0b8652 0x12cc1c988d103fa 0x1f9c505841894a3)) (q (w 0x1f144f4817b14a2 0x26f409c87ff1382 0x1c40af84ed0186 0x10660b286a10116) (w 0x176c0fe81fb1725 0x250c4b0826f0476 0x108c0df86df11aa 0x28fc517831707f6))) (q (q (w 0x5dc1258a6114a2 0x228c3e2887513d2 0x4e43ff89c1105a 0x13b4061863d0146) (w 0x1a84045807102be 0x1ffe20c80fd02ca 0x23441182bb0f25 0x1ffc0088177011e)) (q (w 0x234045808f0832 0x3620bbc15f0d42 0x1f6c5dc81170822 0x29da20cc2b30576) (w 0xa4c383841902e6 0x209c39b81a3035a 0x1b1454744199046 0x11b4284833106aa)))))) (q (q (q (q (q (w 0x29dc52b841d0526 0x1a861778a590026 0x1f9423580270235 0x5cc35082b30576) (w 0x216452c888b100e 0x219c45d88a11052 0x47c0af84ef0832 0x30c0b3813b0266)) (q (w 0xa7c06c441982ee 0x298408b8627088a 0x59c09982b313ba 0x57c27688750186) (w 0x6e41988532853f 0x69c1e88509119e 0x19841c985950a26 0x7f40fb81fb11a2))) (q (q (w 0x255449882e503ea 0x2354134826d0dbe 0xa7c53b8a3d0626 0x2024009817305de) (w 0x263c42d887513d2 0x26fc41688a3119a 0x47c099813b0832 0x13b4061863d02ce)) (q (w 0x139214fc17702be 0x233c36f85411436 0x2dcc17781c10626 0x216c31e89e903fa) (w 0xe4c468837502de 0x13b44df80c307a2 0x29820b7c17702be 0x24ca20cc15f09da)))) (q (q (q (w 0xf6c4678a9b0382 0x1a8642d83dd163a 0x53c46a82e90b99 0xcbc257843f082e) (w 0x23440fe86a109b6 0x282c4f4839302f2 0x5bc404813307a2 0xbc01887e70832)) (q (w 0x36c0bb80c301e2 0x57c276885b137e 0xf441b48b6282df 0x1a861ca813b0833) (w 0x1a844c7816f10e9 0x57c27680c3137e 0x2a0a0b7c29f02ee 0x7f438382af0a16))) (q (q (w 0x68c41382930576 0x1c143ac88230382 0xf442a083750726 0x1b16350819d0346) (w 0x5e45b984db0e6d 0x7040b08827095e 0xd3c1a284630e0a 0x3cc3aa80db0d8a)) (q (w 0x3e4350882309da 0x1e4e4cd82b08d8b 0x3e435086c51419 0x1b16232816e8d43) (w 0x1ffe53d82f1118d 0x1104433c349065d 0x2ae436283990a2a 0x2aa414985e9095e))))) (q (q (q (q (w 0x99c1378a57083a 0x1f9444581790ffe 0x1a844158b8314b2 0x36c0b780f301f2) (w 0x57c27780c3053e 0x6dc58e416f82ee 0x1d9c36682af053f 0x14542208585065e)) (q (w 0x1a862f585e90a12 0x29ec362c2f111b1 0x7f435088d504de 0xaec1ba839311a2) (w 0x12cc2578ab902f2 0x26fc42d88750fce 0x3b405c80bb13d2 0x4e40b380db01ee))) (q (q (w 0x13b4061817702de 0xd3c5cb40c382be 0x5be126885e82bf 0x5de0e181bb1489) (w 0x1f020ddca230bb1 0x56406141c3849e 0x1ffe2cb85928d43 0x56c061498f86ea)) (q (w 0x282e1988b2c937b 0xe54132c26507a1 0x107c43687db141b 0x2fa2511c7e908ce) (w 0xe24517c32f068a 0x28fe233841104ca 0x208a528c24d1709 0x21b4132841f072a)))) (q (q (q (w 0x13ac43b815b08ce 0x29f635080c310f2 0x8e2541ca4b0bb1 0x13ac3e34b2d8d72) (w 0x13ac3f44b398f92 0x13ac42e4b5f8fd6 0x107c4134b7390be 0x1c1a5c1c86d08ce)) (q (w 0xf2c4368467083a 0x1b7c4e482ab04de 0x2e0c0b482bb062e 0x2e7e13782aa9707) (w 0x28fc5118a0d1705 0x282c5d24a0d8926 0x65c46d88a5111e 0xc5c36f89430472))) (q (q (w 0x70406181690c7a 0x152401c81e09417 0x9a433a865d0102 0x224432c865503ee) (w 0x282c27588a711d6 0x8f41558197009a 0x1b944a189c90472 0xc5c06e80e10dbe)) (q (w 0x5a431e82bb14a2 0x9340e083bb0186 0xae407582ae83c3 0x196433081a70cfe) (w 0x7ec03b826d04d2 0x8e411e82e303ee 0x1b7c4a189c912aa 0x20341778bbd024a))))))) (q (q (q (q (q (q (w 0x229c47588351122 0x1b1a33fc63d09d6 0xaf419888e715aa 0x236c5058ba50566) (w 0x5fc0c28b390cfe 0x93450681e116be 0x1124061863d0382 0x78635089bd14fa)) (q (w 0x119c132841f0b69 0x217c275886d10ba 0x78635089bd03c2 0xcbc382819d1569) (w 0xe4c1c483950a32 0x99420e8411083e 0x30c0ad886d08ce 0x1cb22dac1e10d42))) (q (q (w 0x13ac43b467f849a 0x26f423546c790f2 0x7842da8a8d069e 0x23c427588e283c3) (w 0x1cb635782388b6b 0x217e47984eb11c9 0x271e4dd82f1138d 0xaec59c818516bd)) (q (w 0x18f418a83130496 0x282e5b980c302d2 0xaf44f284eb11cd 0xaac137885e941b) (w 0x14c42a18623141a 0x282c36f89c91262 0x26ec209843d138e 0xcc44c38b730382)))) (q (q (q (w 0x2e6c546846708d6 0x7842da86c710da 0xc8428d8a4483c3 0x30c0ad81e08b6b) (w 0x1044553832e83c3 0xe2413246c788ce 0x1a840f089bd0d8e 0x9964bf8b6283c3)) (q (w 0xaaa350c36b08d5 0x296a363c6df1392 0x217e52c82b30c56 0x7042848539151d) (w 0x29024c3c5db036e 0x784061815904ca 0x25844c382aa9377 0x217c18b86df1392))) (q (q (w 0x2c0c06181690c7a 0x217e52c889104de 0x250c36f8c2914b9 0x2c0436881fd0472) (w 0xe3c1c68a850a32 0x18f442f86a1065e 0x10441fd8b0302d2 0x119c20e8a571122)) (q (w 0x1a8652c8a410186 0xaac368c23305c1 0xc4c36f89c912aa 0x20344c3c2bb05de) (w 0x1f240c281810fd6 0x224413786a10496 0x296458181690c7a 0x30c233841d14ae))))) (q (q (q (q (w 0x261c40346a19482 0x1f0c0c281810fca 0x20aa4c3c1690496 0x2f7c1aa832f071e) (w 0x6dc0e08a8f0a82 0x296a4e3cb031482 0x271c15582b30c4e 0x176c2ec85090bda)) (q (w 0x201a4e3c9c912c2 0x282e17787e502fe 0x1b7c18b83150576 0x23041378987138e) (w 0x26ec35084ef1116 0x296458181690c7a 0x107452b841107f6 0x78452080c308ce))) (q (q (w 0x19fc50583148d43 0x2c024c3c24d02d2 0x7d40fe85970b1e 0x201c17782e10b82) (w 0x934061863d02fe 0x2c024ddc4ef1606 0xe3c2cb858d16fe 0xd5419785bf1056)) (q (w 0x14e42a08ab50a86 0xaac0db81c1151e 0x14244dd87e50576 0x25544b08a110bb6) (w 0x261c36f86e51392 0x18f4277888b04de 0x295c20883fb14b2 0x29040618467083a)))) (q (q (q (w 0x78458186a1049a 0x150c1538a5c930f 0x9344c3889110be 0xfec20e8a570d42) (w 0x30c0b4863d08ce 0xf2c0f08b031482 0x7864de81e11482 0x10d2350c5ed167d)) (q (w 0x92c61443cf879e 0x30c0ae81e090bf 0x17024c3c9c103c3 0x28444ddca6f0ffe) (w 0x1b940fa89bd91a2 0x18f442f877d12be 0x93c0f080c302d2 0x27a446c84ed130e))) (q (q (w 0x23423bec4ed03c2 0x7f44de49bb9376 0xc543bd86e503ea 0x30c0b4863d05de) (w 0x22344c3824d03c2 0x1df43e281811012 0x1df627681e10186 0x26f6002800b01f5)) (q (w 0xb940fa81fd1375 0x1b7c37289551422 0x4cc40482ef062a 0x25d40b4863d023e) (w 0x261c276824d13d2 0x10624ddc1e10186 0x7844ba89bf14de 0x150c29e88ce9383)))))) (q (q (q (q (q (w 0x170c0db85090a4e 0x286c50882390b0a 0x14f636f86e51286 0x20240bf8a6110e9) (w 0x14f418a831705de 0x7f40b4863d0792 0x1c44dd89c111a2 0x13b412689e90efa)) (q (w 0x26fc1ba80c3130e 0x16742da453d83c2 0x271e02580ab04d2 0x25d44df853d0831) (w 0x7843be80711376 0x1df617888f68a7b 0x9bc22549bb8a7a 0x1b3c009875e8897))) (q (q (w 0x1c447789c1023e 0x26fc11c823d03fa 0x250c4c381e112ea 0x14f40b783150dbe) (w 0x18f44dd80c302d2 0x16144e385828ebf 0x286c11d82e105ca 0x6e40fe894312aa)) (q (w 0xdd447786df037e 0x10644e083150ebe 0x18f443c815d02b2 0x25d44df80c302d2) (w 0x5bc41a898703c2 0x109a0b7c9bb0a7a 0x5bc4f4453d8876 0x13b4478416f83c2)))) (q (q (q (w 0x1d7e0b781e111a6 0x17224ddc1c111d9 0x165c12089dd13fa 0x160c18a83130a16) (w 0x25543b186df0b0a 0x9bc0b482e10daa 0x298236ac8d50d8a 0xc54189824b1512)) (q (w 0x261c06181690c7a 0x297a4e3c1e110ea 0x286c2c285091612 0x7f436a89c70dbe) (w 0xe244e088d1130e 0x21d40ae841906ea 0x1d7c4df815913d2 0x30c0f0897502de))) (q (q (w 0x7844f486c50c7a 0x13b43be89e882df 0xc4a362c1e102de 0x1d9c5bb86e913ca) (w 0x145425785850882 0xcbc58484170a12 0x5a431e86c507b6 0x1d7c20c838906ea)) (q (w 0x270447781fd137e 0x25d4061815902ba 0x27a44c3816f09da 0x287c18a46c583c2) (w 0x18f417089550dbe 0x23bc0fe89bf02d2 0x30c0ac815d1382 0x1b14479826f130e))))) (q (q (q (q (w 0x13b443c81e113d2 0x394364415d82de 0x5fc0c087eb0f92 0x9bc0ae82ef101a) (w 0x13b443c86c511e6 0x30c0b489e902de 0x14e2061c98703c2 0xbcc170415d8aba)) (q (w 0x3945c2416f84d2 0x2bec12581e18c7a 0x5a40c481870f8e 0x782179c4f10186) (w 0x13744d841e182ea 0x30c364c5070d8b 0x3b407888328dab 0x1d9e06889b08ebf))) (q (q (w 0x1df63af80c3022e 0x4f4058c0b1022d 0x250c11e807102ce 0x5c417e83150dbe) (w 0x23a43af877d1016 0x2ba431e81e10fd2 0x30a0f0c2f309e2 0xf843e342f387c2)) (q (w 0x13c457480c303c2 0x7862788ae91746 0x1df457d81750cfd 0x2ba431e8bbd1016) (w 0x2aac4d3477d849e 0x9bc472851311c2 0x2c43f449758c7a 0x13c406d80e502ce)))) (q (q (q (w 0x1fa43af80cc8163 0x25d405882ad0576 0x14e41e6835315ae 0x28442e185430a7e) (w 0x1df436f86e51392 0x2bfc3e3824f15ea 0x18f41ef83e11362 0x2bdc0db84f10186)) (q (w 0x2c657481e10382 0x187c17c84711249 0x154431e873b0c72 0x167c3788382819b) (w 0x16042c2871700e6 0x11740ff840f0ef6 0x144c198850911c2 0x150c472853f0a72))) (q (q (w 0x18842e785fb0bf2 0x229446e847f0c3e 0x1b7c50d89d509e2 0x18f418b86e31272) (w 0x17b431343cd8496 0x50c039809288bb 0x50e26781071486 0x11f41ef8ba715fd)) (q (w 0x237457480c30286 0x133427888a51062 0x167e1348af48287 0x18f422e81430c71) (w 0x15742df8afe8287 0x18dc2f686250a86 0xf34473859f0286 0x2c3c27889b305fa))))))))) (q (q (q (q (q (q (q (q (w 0x1a0437089e301ca 0x1b9433d8a110dc6 0x92c31e82bb062e 0x50c1368af48287) (w 0x92c0728b0f11d2 0x61c40587c715f6 0x2c40b481830312 0x7040df81b915ee)) (q (w 0x13c406181e1036e 0x23a2058c4f110ee 0x3320a1c8e50bde 0x2bfc31d85c30aa6) (w 0x284428383df096a 0x1b8c37289e31272 0xbc412583110dc2 0x239c17988e90f8e))) (q (q (w 0x237457480c30c7a 0xacc27888a51062 0x30a066caf50162 0x1d4437241e18a0e) (w 0x2bfc22085110c46 0x7841ef89b11746 0x18f457a80cd11d2 0xacc2788ae90186)) (q (w 0x9bc59e40cd8162 0x180c07288e5079b 0x5a431189c315ea 0x2bec27881831016) (w 0x170c2a180c3030e 0x1b9450883df15fe 0x2c41598169062e 0x18f40c487c70496)))) (q (q (q (w 0x2ba406184f11362 0x39443b459f819a 0x61c2cf82d48de3 0x2c606180b1019a) (w 0x170432a85a70cb9 0x41c01b80c7018a 0xde31e8a430212 0x336061818705a9)) (q (w 0x237401bc6f1006d 0x12427888a51062 0x19c04b459f8566 0x38c378c6630dee) (w 0x42c08480c9018a 0x23742cf81df0aaa 0x12427888a51062 0x1dc37840c98566))) (q (q (w 0x75c082823d018a 0xbdc0a240c583be 0xea42d381030d22 0x1a5c03385c1012e) (w 0x114406285590eae 0x1844064847308fa 0x20c446e8523019a 0x202c0588049114a)) (q (w 0x250c0c38afb0306 0x1a04370868d0dbe 0x1b9433d8a110dc6 0x5a431e82b3062e) (w 0x13c40c487c70496 0xf641ad40678186 0x141cb80c307a2 0xc5c58386e4818b))))) (q (q (q (q (w 0x1f1c12581690c7a 0x32627880c30312 0x324066c599134d 0x23403380c511c2) (w 0x2bfc27882b30162 0x170c0618ae907be 0x284457483df15fe 0x18f415983170dca)) (q (w 0x6243e3824b02d2 0x16fa033c0c309e2 0xf7c57f40c9819a 0x38e31e8a9c819b) (w 0x18f42ae85c315fd 0x18f406441038a86 0x40c06288e1019a 0x24e450880e311ce))) (q (q (w 0x18f418b86e30dca 0x5a457480b1011a 0x1f1c125818715f6 0x150c06184f10312) (w 0x31415d8876818b 0x30c278818715f6 0x314033862a818b 0x2bfc2a9803680cf)) (q (w 0x1a0450880e307be 0xc5c37186e51272 0x19c473847f0596 0x202c3e38afb0496) (w 0x5a40c18189030e 0x20c446e80c30c7a 0x2c402484f1114a 0xf7c061403795d2)))) (q (q (q (w 0x3161798ae880cf 0x18ec31c894711cd 0x1b842a189e30c46 0xbd40b88bbd054e) (w 0x20c446e863d15ea 0x141c25a8441114a 0x3143e3824f11d2 0x26c4216806715fe)) (q (w 0xdc2788ae90186 0x59c3628ad080cf 0xdc033880b0262 0x2ba406180b1011a) (w 0x24ec550403789e2 0x18f4165847f062e 0xde01b8af880cf 0x179c2f280c10db1))) (q (q (w 0x163c1d785948163 0x3164dd88788183 0x246a064c38d1561 0xcdc1e340cd8ca2) (w 0x16f2071c8c1120e 0xdbc31441038c9e 0x42e545863e820b 0x1984355414585e2)) (q (w 0x2441342018402 0x2a8a153c00f001a 0xbf40b884c30632 0xc6634c850e85e7) (w 0xd5a1adc0450229 0x144c2a043af956a 0x11ce289853888a3 0x206a23ec43b0849)))))) (q (q (q (q (q (w 0x1f5a2aac4bb097a 0x1fa22cfc8190916 0x6d22d3c8e70916 0xf02346c6650e92) (w 0xdf41e1469786fa 0x12cc55c839e8db3 0x1bc620a832e873f 0x155440584cb11d1)) (q (w 0x1c5e54b88c28aab 0x1f423a8c5ef1221 0x139a3bec7d50bde 0x15249dc50715ce) (w 0xddc5244945928a 0x17b45a4494786fe 0xca419584e692eb 0x15562aa8a14930f))) (q (q (w 0xc424d3c9870a0d 0xfb419746c78d8e 0x5c01e43e787ce 0x19cc0d3401786ca) (w 0x24c04a8213002e 0xf619683f4802f 0x14da049c5450b7d 0x452109c56b06d2)) (q (w 0x15742e443658086 0x19ce3bf85da8ad7 0xcba4d9c37d0941 0x278c38f49bb87de) (w 0x2f6400383588e3f 0x12c17249bf8852 0x7f44a189550476 0x270e0fe85809383)))) (q (q (q (w 0x17fa4e3c6b70479 0x158c19749e98f16 0xec01c89aa9417 0xc0c0d983048073) (w 0xc0e32989a48077 0x5e432982bb1689 0x142c4ac8b6a860b 0x177e09285de92b3)) (q (w 0x269644e847f0fc1 0x2836442847f0fbd 0x1faa50ac36f0ae5 0x23d2511c47708fe) (w 0x288e51187f708f2 0x28fe465848b0fcd 0x2b9c283836f0045 0xcac19683f68047))) (q (q (w 0x28fc46b4a419592 0xdac3034a239446 0x1c0c1c24a3f88ca 0x179405c897c870b) (w 0x25f64fb841308ce 0x290e19483a11259 0x18aa2b4c5691449 0x27ca52bc46506d6)) (q (w 0x27ce28e831b0666 0x47252cc4d70a0d 0x11042834a5b819e 0x5840a54a5d8c4e) (w 0x33c52d8115052a 0x3b4078882294bf 0xde224803694c3 0x30a214ec4410539))))) (q (q (q (q (w 0x190c5554a6f8c8e 0x1c76007871c94fb 0x2a8a25fc641097d 0x13c402a4a858c86) (w 0x13c6279874a80ab 0x27623a5c4ed1839 0x66c2da49d98c82 0x2a2632784fe8b6b)) (q (w 0x15ba545c653179d 0x193c5d5456f8a42 0x71e27981c6951b 0x8024afc65112bd) (w 0x5b41e64201832e 0x2a3e0b68b3c879b 0x27ca2b4c1af0ad1 0x5fc52f49f3866e))) (q (q (w 0x2a5e3208b1094bf 0x28aa54ec64f1701 0x147c5d34a2b8c8e 0x249628e89249543) (w 0x254239dc51f0e75 0x6540bb49518c86 0xbce32882f282ef 0x30023a5c6450e95)) (q (w 0x13b43524aa38c86 0x2aae27783c28d4b 0x217a544c4ef1511 0x194433f485f8c8e) (w 0x2a762778a9c8cff 0x2f52558c4f3162d 0x191c0a24ad78c8e 0xbce12c82f2828b)))) (q (q (q (w 0x25aa528c65114a1 0x194c37a496b8c86 0x2bd617789368deb 0x13b419b807b0789) (w 0x27dc30785e689db 0x2be617e8a2a95ef 0x144c5c44aff913e 0xe4c20c4b019282)) (q (w 0x16742cd89aa9607 0x2c5e19b85309623 0x11aa59cc3ab0739 0x2ad42b94b3d86b2) (w 0x15144904b498a72 0x18c1044b5f921a 0x15625b9c58f0b1a 0xbd425f454b8a96))) (q (q (w 0x163c06085b696ff 0x24242a2891c9703 0x3400787449707 0xebc2a04b898012) (w 0x141cb8656875f 0x23542f788d88caf 0x2e961be85849747 0x17525d3c373008d)) (q (w 0x3c0d14bab8806 0x6725e4c009001a 0x17bc48b4bcb801e 0x1a5436d4bcd9236) (w 0x18b62a1862c8db7 0xaa2506ca0d10e9 0x151430e4bcf8882 0x2f5620e8b4c97a3))))))) (q (q (q (q (q (q (w 0x29f2395c72b0c4d 0x29f24a6ca85129a 0x2d5425f4bd99422 0x25d431c4bdb8c82) (w 0x252c398879b093e 0x9bc156497592e2 0xebc10981cc97c3 0xf1a5f1cb9706ae)) (q (w 0x1f825f2c9710e26 0x207c57d4bf185ea 0x30c4d889ad0876 0x2d1e31e8b4695f7) (w 0x5c417e82591765 0x1fdc2a28bb38c7a 0x1ed43fc866b0fae 0xf843f9844109ba))) (q (q (w 0x1fbc1ec83df1362 0x1fda57dc0c315f6 0x1f7c3f083fb1322 0x248c3fa84651482) (w 0xda41b783eb07ce 0xcbc26b87d7096a 0x13d43f384d509a6 0x2bec57287f90fca)) (q (w 0x3e43aa44d58186 0x26e418847558892 0x3400787da9323 0x6ec17349b98012) (w 0x12c4255811f07f6 0x3400487588377 0x1abc18842e7801e 0x240cf46af8476)))) (q (q (q (w 0x7044394afb801e 0x2e342ad4bf3917a 0x2b165628b4c971b 0x29925fcc26f112d) (w 0x7f443f4a658382 0x122c5894bfb90de 0x30c44887e10c96 0x2ffe325895297fb)) (q (w 0x1b6643f86d910e5 0xf0a600c00d0021 0x18fa35bc23b0d6e 0x7044854b2d965a) (w 0xda44914c03910a 0x304e3218b6a981b 0x8f411c804d16f9 0x30565a9846696fb))) (q (q (w 0xac260bc24d0629 0x30760528c1b84da 0x69a1dcc3b90b6d 0x1bc2704287850e) (w 0x18aa60fc14f0296 0x61c011c6270046 0xdc404e8044984f 0x21fc0e08904808b)) (q (w 0x2452614c23d12ee 0x3341884c2b8a22 0x191c4304c318a22 0x30ce0f5826090c3) (w 0x9e261ac5991385 0xaf45a24c378016 0x30e619b83c4968b 0x27a384c7090941))))) (q (q (q (q (w 0x18ec10c85ef0bf6 0x86431b409f8c72 0x276418981a70c2e 0x27c26384f90dfe) (w 0x18fc5a786e913c6 0x1bfa04fc4870902 0xb2c5454617898a 0x210617c88409877)) (q (w 0x1bda61ec04d0409 0x8f2262c4c7098a 0x140261ec239187a 0x131c30b4c3f890e) (w 0x17bc2fd868c8c2f 0x7e00f81c88d1b 0x19920e4ca9509f5 0x18da15bc2bf056e))) (q (q (w 0x52a30ac5bf0c2a 0x2e8c5614a9580d2 0x10c45494ac391aa 0xea42d54431892a) (w 0x16063b18580892b 0x1c822d5c3931471 0x1574312472192c2 0x16a634985a88c4b)) (q (w 0x16062cc85811825 0x1af2392c7250c7d 0x102c2ed4a938b5e 0x16b41c685928817) (w 0x310626e83e69747 0x27dc2124c438a0e 0x15ec2504c458bd6 0x27ac570457b8c76)))) (q (q (q (w 0x312625e873c988f 0x1972300c4330c01 0x1d24286469d8d3a 0x1cfe2f6873e9897) (w 0x313636f895514fd 0x19b2627c37d1169 0x27f43154c51897a 0x314e0fd865493fb)) (q (w 0x27b405885971499 0x4ec5358418949b 0x143a535c393086a 0x8411f853303fa) (w 0x1a6433e80eb0032 0x2e7c134826d13ea 0x3ae0e082ab055e 0x2354561809f152d))) (q (q (w 0x4cc58c88c8813f 0x2db40b3837507f6 0x1c04380f1086a 0x144c1f18be3000a) (w 0x1dfc4518575013e 0x1f1412688d3048e 0x20243f381690496 0x3ac467831302e6)) (q (w 0xbc446586e91516 0x1ae436689af155a 0x236443086470c7e 0x2774466882d0186) (w 0x223443a885b11ae 0x4b41f18c4e813f 0x1a0c0da858500a6 0x9bc13689f50d32)))))) (q (q (q (q (q (w 0x7f40a2816f05ca 0x5cc075809f11a2 0xc4c54588d30f8a 0x2ab43b0824d0496) (w 0x1ba435c86cd0cde 0x18fc4d78b4f10c2 0x21d441688cd13ba 0x2234178864710b6)) (q (w 0x27e46580c311b2 0x2324404839317ed 0x19f625a84bb0996 0x2e1a075c30d01d5) (w 0x303a464c63f0dd2 0x2cfc4304b878662 0x1f141f188d3049a 0x18e42f688c902f6))) (q (q (w 0x252c3cd82f10cfa 0xd842ad467d8c8e 0x29522adc52f0a66 0x8d432a85950676) (w 0x51460e81f503f6 0x1424287826f14fe 0x199434c875d0ab6 0x91c12182b513ea)) (q (w 0xbc456b8313049a 0x1ba44b887130382 0x2ab431f866f0d9a 0x23262ba8647135e) (w 0x1b341368c1d0e81 0x1fc5224a558c7e 0xae415a81fb03ee 0x1ae44308239047a)))) (q (q (q (w 0xbc40e08a550c7e 0x5e40758b3f8c8e 0x228c33e88b51192 0x1ae4308882d119a) (w 0x26bc556863f0d9a 0x22d2075c647119e 0x1f1432a807f07c6 0x92c4fa804b11a6)) (q (w 0x5bc172823f049a 0x3ac46881fd0472 0x18fc35c866f14aa 0x233445188cf0382) (w 0x3ae1788647105a 0xc4c12682b313f9 0x18fc37482f115ae 0x144233ec8d90c8e))) (q (q (w 0x148c4fe48c9849a 0x2fdc56a85c297ef 0x252c3b788610566 0xb345494bf78c8e) (w 0x234c4fe856b059e 0x1f9c5fb8241049a 0x3ac291867d02f2 0xa8c11c42cf91b2)) (q (w 0x191c31f86b910c2 0x165c4e1467d828a 0x234c34c856b036a 0x19f4120824d13ea) (w 0x7f40a2816f04de 0x19bc3b082cf11a2 0x20b4466863f169e 0x236407585230c8e))))) (q (q (q (q (w 0x223406188cb013e 0x6f204fc85b10ea 0x198432e87470a1e 0x7ec0fb80190caa) (w 0x27244988239055e 0x9bc134826d1286 0x144436389910dbe 0x3ae0e082f10c8e)) (q (w 0x234c0dec3f10f89 0x2b82167c24d0496 0x2f8c0038b6d082e 0x7ec33148cb8a26) (w 0xb840df80a50e92 0x2e7c5f08a7f0a1a 0x228c46a8ac304de 0x232c57449fd905a))) (q (q (w 0x27f4467886107be 0x1b7c4e4895512c2 0x27c16780eb0a22 0x15d445188cd105a) (w 0x236417888d713ba 0x232e446887510b6 0x99c5a481b115ed 0x2a4e11c82e1036e)) (q (w 0x6bc2df85431815 0x7d44f68b810b2e 0x144c46588d31526 0x25544b08a1113fa) (w 0x1b9446789431392 0xb3c28880eb0dbe 0x20b446688a30aea 0x27c323885b10ea)))) (q (q (q (w 0x235c44688d905e2 0x1cb428840eb93ba 0x232c12581bc9197 0x23640e0897b11a6) (w 0x270a0dec8d103fa 0x19743a385a1036a 0x9bc13686550cc2 0x286c4e082e102de)) (q (w 0x1b7c0df81b912aa 0x7f417885111196 0x23440de82cf0b43 0x233445189dd01d6) (w 0x27c42d8875105a 0xcfa075c88d11b2 0x14bc299854f077e 0x19743a386fd0a1e))) (q (q (w 0x6432a86610cc6 0x9b44e48931055e 0x7ec0fb826f04d2 0x232c36389910dbe) (w 0xbc432388610a22 0x1dc3e241bd8382 0x8f40d383e10cc2 0x1ae40fd81f7116a)) (q (w 0x18fc52a867d167e 0x191c41688cd1146 0x1caa19fc1c105e2 0xefe11c86b113c6) (w 0xf7c57084d315d1 0x2eca2a7c1870a0e 0x1f1440484410c5a 0x18b61f086d51362)))))))) (q (q (q (q (q (q (w 0x2ba426986b3065d 0xcfc2a788d30c5a 0x1f9c0c38ae70a0e 0xacc15c82b50576) (w 0x20b446688a3037a 0x6f6167857511b2 0x83430285650d79 0x144c0d380b10a72)) (q (w 0x9bc13688d50cc2 0x12c0db81bf0372 0x232c170816f05ca 0x20b446688a30d5e) (w 0x2554178864710ea 0x293219fc5110dbe 0x17dc2eb454f8a26 0x19843a481a70a1a))) (q (q (w 0x6fc0dc80a50cc6 0x29fc1378b9f17c2 0x7ec0fb854f11aa 0x25844f1833f03ea) (w 0x1b7c37089c912aa 0x20b446688a30a22 0x15d4178864710ea 0x309c3f3433f919e)) (q (w 0xcfc2a7c2b30576 0x236443a82cf037a 0x141c25a83be837b 0xacc15d87e7030e) (w 0xcfe17886471196 0xcfc0e0854f0b41 0x6f446881fd059e 0x2334451809f01d6)))) (q (q (q (w 0x236442d8875105a 0x6e456c409f911a 0x3ae0fb81fb037e 0x42a0dec48709f5) (w 0x6e4522410b83fa 0x18042ed42cf837e 0x1a643c5850d0bae 0x8e219fc65d0cca)) (q (w 0x2aec25843bf83ee 0xebe28983ae8a9f 0x8ae10f822b0b25 0xb822b2c3e91375) (w 0x2ac12945a183fa 0xf0a129c2e505c2 0x10dc2ff460180f6 0x156a21bc61d0c42))) (q (q (w 0x2b5a316c6650eba 0xdf4540467d849a 0x6460c885068d5f 0x206a358cbd90dc9) (w 0x8ea35ec8170bde 0xaf440046c780f6 0x248425d88e68f8b 0x216e1258a70905b)) (q (w 0x218618d831f08c1 0xae445ac255062d 0xbfe36d82fe9197 0x2c236dc33714c5) (w 0x15aa2f0c5e10bc6 0x2202116c22d044e 0x1baa2f1c87d0aba 0x20743ef48cf8976))))) (q (q (q (q (w 0x93449b481d94a6 0x25ee0068afa9263 0x276a3bac7750b85 0x13244d549918382) (w 0x1dea264c47508de 0x1efa3bdc24b00f6 0xc4c12587d3057a 0x9342e049bb862a)) (q (w 0x26161be89849383 0x276e3ea84bb0f8d 0x246a4eec3b107e9 0x22aa4fec81505fa) (w 0x291618f88a51562 0x271e0e089c71871 0x201a526c2670e81 0x186a52ac8b7024a))) (q (q (w 0x18aa30dc5210a3a 0x21042624a718aba 0x240078c00898b 0x8c617482309503) (w 0x2a4e26c80d10299 0x1eda55dc0cf0225 0x9345a24ac385de 0x19444984afb8c9a)) (q (w 0x2cfe13787409263 0x2f6604086590ce9 0x196e32d86850255 0x1a160b9817b0f6d) (w 0x188258bc1c1162d 0x2f8e32982bd08ee 0x14ca5fbc4430229 0x16644604c01866e)))) (q (q (q (w 0x1f1440c4c0f917e 0x21cc15e88c48f8b 0x28d415e8b88983b 0x309e4a6887e9713) (w 0x201a0aac0d102a9 0x100c2ed4c4f82e6 0x5cc57a4c5584de 0x22944d54af58ca6)) (q (w 0x23824d5c8dd1062 0x18e262bc9150976 0x4a43304c598f4a 0xffc3764c5b824e) (w 0x22645e8889c87ff 0x7f44894bd1912a 0x7345a44c5d913a 0x318638e8c4498bf))) (q (q (w 0x248440c8a1d11cd 0x243a631c89d1226 0x2262632c89903fa 0x5e43f941c38386) (w 0x3c5e48c6098cf 0x1fe423c88d8801f 0x22dc03d87c698c3 0x231c607863a98d3)) (q (w 0x54422180d698d7 0xec42704c6d8296 0x246c54b891698df 0x227c0fe891498e3) (w 0x31d650a832698e7 0x2f2a638cc711231 0x1dd2004c00d0012 0x16643a8400d8a8a)))))) (q (q (q (q (q (w 0x1dd60cf85948ea3 0xbd45e5ca8511c5 0x11e44464c77943a 0x2ff444e4c798fc2) (w 0x2841b8804697fb 0x2e9e0f88ba6808f 0xee2022c0250089 0x3cc3aa422f845e)) (q (w 0x1d5627a8c388773 0x1db234bc4f30d2d 0x13ac624476d8ca2 0x25b6328896c9873) (w 0x24a61fc4ef187d 0x192c0de40938c92 0x152e28e854a837b 0x1a323b5c51f0ed5))) (q (q (w 0x147c2d4468d8336 0x10c618f84308b53 0x3aa24ac51f0929 0x62c62140eb8332) (w 0x2b660cc8ad89893 0x2512467c645119d 0x13cc5f2494589d6 0x72632581c897cb)) (q (w 0x2fd200bc197002d 0x192c61f4bf58ca2 0x6f627781bc987f 0x1a32277c4f31365) (w 0x19444e0468d8a42 0x216e326885a9367 0x24ba5a2c64d1689 0x13ac467492f8c86)))) (q (q (q (w 0xf6195803c89d7 0x23ba112c22512f5 0x269444648cf8b32 0x31f6092881a98f7) (w 0x31fe44784c31005 0x32064ad8a9716bd 0x1fc2430c8611145 0x237a468c8d108fe)) (q (w 0x2242641c811024a 0x2e0a446c88d08ee 0x2e0e638895b1902 0x31c647b847711b1) (w 0x267c1718b510e79 0x7a463a4b5192aa 0x25aa63ac3271316 0x1074255496b849e))) (q (q (w 0x2b7e56f83e69903 0x2dfa3d6c7ad065d 0x27145c74b7f8986 0x234c23b88f0990b) (w 0x223444e4c879232 0x322e063828a9913 0x2e0235bc37d0d6d 0x5e43f04b81833e)) (q (w 0x1fcc1788c3a991b 0xdea61dc91b1132 0x62c54a4137826e 0x1cb63968314991f) (w 0x19b2648c18b0295 0x213416b4c938976 0x10a41958b3c909b 0xb2445a4b3d88ce))))) (q (q (q (q (w 0x32561be88bc916b 0x325e05e80bf0bd5 0x32660bd81790f69 0x138264dc1730e6d) (w 0x101c1ff4c9d938a 0x30c57082a887ff 0x10d41a985168553 0x327e002839314d2)) (q (w 0x328646f84f31179 0x328e47184f31181 0x50a652c4f30f8d 0x16820a1c71709e6) (w 0x2bfc40145a19406 0x1c5c5018a2a8e2f 0x30c20989b095ff 0x15141658bb4994f))) (q (q (w 0x104c2334ca98c7a 0x1f02656c9b11957 0x2b0e189893f1586 0x1bc655386f108cd) (w 0x12aa553cacf0955 0x10443034acf871e 0x2bfe1658afe995f 0x32a430e81750ef9)) (q (w 0x32c62a2863d0596 0x1df2659c43f0229 0xb2c658861d04b2 0x1a6a658c5450c7a) (w 0x19c3f2469b8276 0x235c27a88c480cf 0x22f403388c491af 0x30b41fb406789ea)))) (w 0x2b0e31e8ac2996b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600871),(6,4722911480553876996144),(7,8966099522201434030248),(8,657604719695413264),(10,770094),(11,3033037474735649379896063207712596204756017166),(15,10847144907794660253719),(17,136904298660000),(27,14630510679),(28,16617053857904990317674203731435069449),(29,1548444),(30,123159598186640),(34,11275460745),(35,435805674616520401644369838214),(42,12618090910408166268950),(43,6494024117452704669832),(51,5030607096388973569376172651184160),(58,1012658830855501803807421095942),(60,12322888963681947885575),(66,1950160347168391206),(73,13577348635934797389872),(79,1753174),(86,16712106185),(88,136905574211810),(96,129207784546474),(97,1835103),(98,1035951066040360999),(100,1058469622188712090),(102,16107184252),(113,6774919088359350094984720541106190),(117,247607957310063223079140941863),(122,15089945614031377539106),(127,916177787583101432530488442964),(129,1657386792527921249),(130,136905573867704),(133,38689574254271261716135983),(144,1121528813870399656),(154,1094495670428213395),(155,986399382491603083),(161,8929206029652008542303),(162,563001634427650090),(170,66498779238544706291048588),(174,1121528813870399654),(175,1040455773166624902),(183,11585118260682304167978),(187,2089335797133173826439968242941962),(199,1080987619922919581),(200,123709823328401),(201,80273610948643),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(210,1058466873409224843),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,99515601338502),(218,194621209362531),(221,544759813427198308464242081834),(222,12987052816778924777545),(225,1080943079298834479),(227,38689869442725882091987023),(228,7708187196958688130282974520000604),(230,11275657350),(231,15436554407),(234,12322848430735546228806),(240,14765260895),(255,2170465435547780508135207559380998),(256,163425616307353245215308726278),(257,2150183021712667094620374800023562),(258,10994736881380184383498),(260,11544125578),(261,15704883371),(265,1085494518957547689),(267,121510196502728),(274,130304208887976),(277,129206173704365),(278,1121528813870096557),(279,16108069005),(280,8707655931444491026493),(297,52174511276858908223245567086349860904),(303,16174973135),(305,16107577488),(306,986406529451376790),(313,282280554095039643588122443794),(314,9003105606939157643476),(316,12081062034),(317,16241811602),(319,133605092409491),(323,122105824769582096451960866),(325,126034796609696959604080660),(326,12416606363),(329,1094498968963571858),(334,134706416558269),(335,15503794215),(339,98967590600762),(340,9187568546275246276703),(347,123617129618052973334986786),(359,16616688722534411512784511945324773386),(362,16644513944),(363,11806492698715896414225),(371,1053941280395296874),(377,37783101309053011734274065),(383,2515266397298923014271456770277404),(385,1835137),(386,436900844592824345),(396,213862662881379),(403,1044962122311327951),(415,4125806661722910743014263376384913609589063714),(416,12027736546106405347334),(417,8966104026352293486731),(429,495226796502223161188336926854),(431,1121529914053189863),(434,7416311777694326096017),(435,6937420966373282454330931436748870),(445,986399382491603098),(448,9187573052624927908041),(449,12175256455500821782538),(450,17614299378252118969355661541422415882),(451,827043686533885362014251483206),(463,8634062630277010899082),(471,73450914551752541345202310),(476,118207634554904),(479,11142099159290017587238),(485,120410952876179),(486,34760122461037210118594582),(487,8670987641972084301962),(499,15101231249),(508,316947408888246302976126484502),(511,19109680895795185690677187267669344262),(512,6937391252185562137352696987500616),(517,7505328435577908255056601729613842),(518,720662262109593742),(519,12470512453668838203410),(524,986402131404865678),(536,247616723276773655335487995922),(538,129207784521866),(539,7627107077052457967525339045756980),(547,9003002017000365203609),(549,309521584070567438007828676663),(552,1094503917571063974),(554,11142315338119445266446),(558,16711614581),(564,1053963273782313166),(569,1094503917638443174),(574,995415378779332754),(583,113813011087511),(586,307042076882487431396084695084),(588,1085496717980852429),(607,14020088512500852293692),(610,2535548817784198423396314847182882),(612,136129065544308750253478729796626371854365),(616,2515266406971510306941989988876316),(618,121506236194840),(621,121510733349021),(625,123160135155868),(626,1630427866859126826),(628,134704336044232),(629,563013731606028348),(630,100949106403997718168330257),(631,12765628834750780792858),(632,12322906983029065572431),(641,8707921672962785788108),(646,194620672491619),(647,194621209395299),(648,1441220604195176496),(650,15705358563),(651,16242229475),(652,16242262243),(658,14429634631),(669,1044962122311188519),(670,1089992620221554834),(677,297137347494716228791800496162),(679,123709823869130),(682,123159933321309),(683,13282160193960348811304),(684,13282196222757367775272),(685,891425031574052344718489354278),(688,136904768659667),(690,16174973073),(692,1121528814071316649),(693,1121528814205984944),(694,1121529913650512103),(695,297140974714950986839901093940),(696,120960977617057),(699,1121529913046376658),(700,20106865613482366968483541180318138385),(701,517286689427102108695301729244003095109658),(704,4612194984015730294826),(719,9150287705671201398812),(720,11585257898659300130863),(723,9150566928848098377817),(724,277331515939561726010775109666),(725,1058466873409659027),(728,1058470171004977307),(730,29922832695026112912244742),(742,284754923237728342131576348694),(743,37783396492985339107278880),(751,38689094629935189449990173),(752,136905506840755),(753,1121524407836917814),(760,113643749955256794804297784),(766,13724918087124272185396),(767,13724936101522781667380),(768,12322848423038629044241),(771,1035946125889749192),(778,63145794043468081231188187460934246448),(779,122408351372412926619615298),(781,1693423836756484184),(786,1121530463808970936),(790,487304290122605574901487157182466651111458),(799,28992077918),(810,14351864145614343323654),(811,8671005660219421343883),(812,14499438098204019736582),(813,163425615864559321056148537350),(814,14315123789751604543522),(815,2312442300355490579888528234397714),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,1117021357562339383),(820,101716839432344),(821,1121530463741853896),(822,576514084926357536),(823,3547451),(824,134156727894067),(825,1896078671618916402),(827,3318031),(829,3481873),(830,4612194976866287083552),(831,11806425144171730042905),(832,3449113),(833,3186971),(834,85771571437601),(836,3318043),(837,3350811),(838,37783396502000237560561704),(840,14499591230488700059682),(841,14647165183078376472610),(842,14794739135668052885538),(843,1504261105521385542),(844,3187043),(845,120960977592459),(846,10884029392041627942946),(847,38690090848697360352739384),(848,16711065657),(849,9187523510829668032710),(850,12618009843415447429145),(851,3186987),(852,454634856505791657618867495018493681123394),(854,3350827),(855,109411771653779054783848495),(856,1445724207446843440),(857,16711753912),(858,20335034462),(859,264947581521495554791152369678),(860,3547439),(861,1396182408629731366),(862,1089956879851757596),(863,127008023109779),(864,3252585),(865,123709354041495),(866,123709890879645),(867,11142189231282564972561),(868,123708950970525),(869,2810167),(870,3547447),(871,1008926723457204320),(872,94902890714777104454901799),(873,1040449725651320982),(874,113810192179295),(875,136904768422005),(876,100953939941841238550298638),(877,108202661326189092844003375),(878,80273610948709),(883,4722789871818260496410),(884,3547457),(885,4722929496601049923644),(886,2028448957264014187361744988487686),(887,136904701190297),(888,968387733029568659),(889,3318091),(890,5050916748228279694519476251222048),(891,15052993570294320398402),(892,3318099),(895,14942313105852063088706),(896,1121523315976560841),(897,12212194965348715659298),(898,1035908187906162790),(899,1089951383434608754),(900,232760536037143348928926007322),(901,136905372541043),(904,1022603455791620132633085337674),(905,3514703),(906,3187027),(907,5755906619135582732320),(908,1080944184179867760),(910,98968060395688),(911,3121495),(912,562165746292053944971454513336003915743298),(913,8670983144970466771151),(914,4722789854223926640666),(917,114857140170671187523502140),(918,38687840053155602192711712),(920,3514715),(921,1950089428668301334),(922,1085496717980950733),(923,702641815480746012),(925,2535600817311215543840439949131810),(926,104575551798932480008347677),(927,1666466566462398514),(928,4722789854223926706202),(930,1116972981198831736),(933,1585335794821423189),(935,12416606354),(936,73148645725928042867335277),(938,1504258906229694478),(940,1053922586415644778),(943,981868841540862042),(944,3416427),(945,3481963),(947,1013423726149181589),(948,1085494518957547718),(949,277331515939597768003812868140),(950,202317723664401),(953,1950089428668399638),(954,8670987639219748421766),(955,563003285842886688),(957,38688541083473598684069905),(958,1089950282781990928),(959,3449203),(960,74962367014719950362837190),(962,931005871208139946035394707552),(966,1062978719844090062),(968,4722789852024635015190),(969,1896045683048497174),(970,11806492700365767835677),(971,122408203798455938494070850),(972,116009685147786),(974,15906537672),(975,1950129011422593056),(976,21270183513565901537836806884918157372),(979,15101296797),(980,136355885326525),(981,12322888965331752706122),(982,1040449725651370188),(983,2150183023526277184971203076702218),(984,14832795848),(985,1080993118353596618),(989,86322065752118),(990,1053911039865626678),(994,136349911293980),(1005,684627416971264024),(1022,14430126241),(1023,129206173646957),(1038,16644243513),(1039,127008023134415),(1041,80273610948662),(1043,80273610948666),(1045,927821796849270862),(1046,1117012562409168989),(1047,14315123807345938333762),(1049,981864992377716826),(1051,1008886590141939808),(1052,8966198612941531087050),(1054,11585118278274758623261),(1056,15089999657227509891106),(1058,1116975727226069046),(1060,2596457949339663019897467078934560),(1062,4722789852024097996817),(1064,80273610948732),(1066,1094503917571096746),(1069,11806461172968749006865),(1071,11806479189566281744401),(1072,1540348726613663766),(1073,70730204160225928333607050),(1074,114852675792881974466011165),(1075,1040449725651321031),(1078,118211392749703),(1094,1008923972396064826),(1114,11806492734449621663761),(1124,11806479219253901197359),(1125,11806492698165737947153),(1127,8634085101539662078048),(1128,8634040080387332194393),(1131,1117010369157464159),(1169,133605361377478),(1170,2535600816102142132265419658395682),(1171,1504255607157899334),(1172,196819561537603),(1173,196819561537571),(1174,113813011112078),(1175,563012083009699888),(1176,508958438966288416),(1177,16926990832651539952484374),(1178,9150621011627119288416),(1179,576512433376854048),(1180,3449209),(1181,1013429777154179228),(1182,38690090763120168722120729),(1183,11806425166162566578193),(1184,1094503917638443206),(1185,3383599),(1186,2596433184796295188168745448374294),(1187,2028466291749516073564784185065478),(1188,118211795427475),(1189,27717009502),(1190,4612194984015327363120),(1191,4722911482202540408888),(1192,1657393389933010992),(1193,576514084926324768),(1194,3383611),(1195,3481959),(1196,38689869460746878073749542),(1197,4722911475605470642232),(1198,1058466873409683663),(1199,4612194984013112541201),(1200,3383667),(1201,14228775057),(1202,129758144512043),(1203,11142297321521979711530),(1204,2515288693821595256373964144181282),(1205,37783101309035418944151566),(1206,1441214006924009504),(1207,8855419025868775497821),(1208,28723642462),(1209,118210788794503),(1210,4929066279031579845472555744329754),(1211,11142315338119512449038),(1212,123709823869133),(1213,98967590625448),(1214,133605831139541),(1215,14430052502),(1216,14228742344),(1217,136905574195437),(1218,104576695564622343550132250),(1219,121510666248348),(1220,12987016787982040104992),(1221,1040455773166624934),(1222,3121505),(1223,129204025663563),(1224,38689426680315922522431502),(1225,3514721),(1226,2892097),(1227,3481935),(1228,2028466290842674116885172300431366),(1229,3449143),(1230,3121473),(1231,3383643),(1232,2842939),(1233,3416379),(1234,1116976276444995642),(1235,1013429776415981724),(1236,86322065752122),(1237,539769061058762446553242501160),(1238,123709890977999),(1239,28186771550),(1240,15101231311),(1241,202317723697199),(1242,118207768813703),(1243,3481903),(1244,810742502202212376),(1245,96723215802819613026541600),(1246,117657945956491),(1247,599232500292500700848365093064),(1248,1657395039200706607),(1249,13355929156955920621615),(1250,133605831188693),(1251,255044061059638563850640809998),(1252,3383607),(1253,4464634531777025081376),(1254,2629943),(1255,614064202171845592480181649430),(1256,777500098112323837167787278395),(1257,3449175),(1258,3383639),(1259,3088727),(1260,1441220608355901472),(1261,981863890114289680),(1262,1008927826391924880),(1263,1117015867252219958),(1264,9187573055373639852232),(1265,3416445),(1266,136354475016249),(1267,990912324880752787),(1268,15053101674829869383732),(1269,1121529914053157077),(1270,1094504467595583658),(1271,8855495625552529318092),(1272,38687840053155601924227086),(1273,297137346941367964621597106216),(1274,14315123789751940145186),(1275,133605831123122),(1276,3416411),(1277,1896072624640409638),(1278,131951865233469),(1279,136355549806721),(1280,990912328639307915),(1281,10469482555),(1282,101716906533016),(1283,123709890822301),(1284,13208413754460270542886),(1285,1121524415823773900),(1286,1117010365533331510),(1287,118211795402899),(1288,3481969),(1289,11806492700365566509081),(1290,136355549880488),(1291,14905419600110645796898),(1292,16108069036),(1293,3383659),(1294,94905289007702009469853725),(1295,1008920122427318319),(1296,120410080493651),(1297,1117015867252736089),(1298,1085496168627437740),(1299,16644513965),(1300,1715941830799327264),(1301,4612208486565724749856),(1302,1035947767102824487),(1303,968390482010407065),(1304,11843386224801097678908),(1305,3121515),(1306,98967590600758),(1307,616564261504849560192244039702),(1308,120960977551507),(1309,316950433453554850310979813432),(1310,28714165183877209697525786),(1311,1049465171444646094),(1312,9187568551774146642064),(1313,8634058125027780444298),(1314,8634058081589755764803),(1315,78620316352528),(1316,2028466291749516060052333485178886),(1317,3416435),(1318,6604510890821396422682),(1319,13651153631026661179442),(1320,34154183757651457591156758),(1321,136349642858551),(1322,8043708243427744768027),(1323,1121514518809747640),(1324,123709756276893),(1325,6789217058629136621704),(1326,1121520016569073824),(1327,815237854485643400),(1328,84122774093878),(1329,13208332681418425950255),(1330,31435871654542306642878486),(1331,129207784136843),(1332,1058466322848465038),(1333,129207784661199),(1334,544757697290793403921059741836),(1335,1441220604195110944),(1336,136905372786872),(1337,113643749955255696299327544),(1338,3023169),(1339,284754923200821343185275166746),(1340,13651108582383788974135),(1341,28714202072861757489225750),(1342,1657393389933256752),(1343,11585073225236054728730),(1344,810742502202146832),(1345,1878064824006098994),(1346,14020088508102268911676),(1347,1103514963975757970),(1348,12987016787981905813536),(1349,1441205211099496473),(1350,13577366650333239771233),(1351,28714165179373609868795926),(1352,71637378225854510466957447),(1353,66196547657538609962229900),(1354,56825417187140972093513867),(1355,4612231017210527285304),(1356,1950141655537868850),(1357,16107307057),(1358,508960090381549647),(1359,131951059410991),(1360,2535581007851665260734022372622370),(1361,1657393389933232205),(1362,4722789853673566847002),(1363,990912328974876879),(1364,1094495120404332698),(1365,1504255607157899278),(1366,3449191),(1367,1040449725315760270),(1368,4722848418613416312911),(1369,123709890977992),(1370,127008761258150),(1371,16617114724944771795730637837180223498),(1372,120410617782426),(1373,55617266144289887205113992),(1374,136905439903965),(1375,128657491845258),(1376,14228750535),(1377,96719821601901806480719904),(1378,995413728840712327),(1379,995413729310507158),(1380,136905439903956),(1381,113643749955257344492765209),(1382,14430126281),(1383,990912328639291531),(1384,15101296791),(1385,16712007797),(1386,16711614569),(1387,563001634427633696),(1388,2028404386284037923462673126735878),(1389,123709823836370),(1390,1117012568180719711),(1391,1013428124396994705),(1392,16175079636),(1393,119860592631862),(1394,981897978665754648),(1395,15101173920),(1396,119861130412127),(1397,1053959974374162527),(1398,963883579619401744),(1399,117661569376302),(1400,1080981572138434655),(1401,15101296793),(1402,436900844861259805),(1403,1117026313418735794),(1404,4612208486565456117789),(1405,4464621024276342235168),(1406,1657454963591094320),(1407,47152719195988297961963545),(1408,73450914556265487358607560),(1409,1058466322848104590),(1410,133605361377430),(1411,1914100217960824880),(1412,1094498968963555482),(1413,1013430326775750810),(1414,16712106153),(1415,28714017582901922745229334),(1416,18777556488058129388781529378379333666),(1417,4722803383716721393696),(1418,1657395039200706577),(1419,108202698242195238399959087),(1420,563003285842837578),(1421,118210788909194),(1422,15503794342),(1423,1099011915513651410),(1424,8634067138824709456076),(1425,1441220603993653277),(1426,7505387856700126030729720984199195),(1427,856755460423944312410004381770),(1428,73450951463264434129682638),(1429,13356005721448725102666),(1430,4722789847626051567654),(1431,23287824478),(1432,64987548258139110620332170),(1433,1040449725517127830),(1434,1008919579853389968),(1435,900821639964467334),(1436,119860593516682),(1437,13577380165530571079721),(1438,599232500292500697545736077446),(1439,38689869402176441069002778),(1440,134156727762995),(1441,12685041810),(1442,544987235649716256),(1443,28714054498908068703895574),(1444,9150666051479267508390),(1445,8265109701964690702432),(1446,14430126215),(1447,27918336094),(1448,68626344792006845190309010120823250970),(1449,98416425255046),(1450,25569525854),(1451,4722929496601989464156),(1452,127000640020519),(1453,1855545176132223073),(1454,13208413754460270772294),(1455,1117019159747502185),(1456,120960977158227),(1457,120410080870554),(1458,1121529364297343187),(1459,127008022642823),(1460,3514711),(1461,28455207006),(1462,133605831098514),(1463,136904701657257),(1464,1950088878576943126),(1465,129758144512172),(1466,11806492698715963465745),(1467,136905574195431),(1468,2028466291749552967052931537059858),(1469,1094498968963571890),(1470,3367548648892260790728930442054176270729756678),(1471,114852565094406981922807837),(1472,72544220164500477556375686),(1473,5030636817228663644870905437028408),(1474,38687655585709916623675414),(1475,1612416773058781222),(1476,1116991675178483769),(1477,8560329705974331457736),(1478,2434166482744992868098160277864488),(1479,1117026313418997970),(1480,2271889873848535090615370251567138),(1481,262474119589653374185372729350),(1482,981902926401323098),(1483,127008761233542),(1484,1855553418979311648),(1485,127008023109782),(1486,16175079625),(1487,11437499272096421175334),(1488,113813011087375),(1489,1085496717511073962),(1490,13355924648408021327914),(1491,128103306305670),(1492,37783396497488938667343897),(1493,13651113095330339184727),(1494,1058466873409249419),(1495,136905439977673),(1496,981868288160776225),(1497,4612194982366260994065),(1498,4722875446805901213728),(1499,28714165179367012799029270),(1500,14430126233),(1501,14429659219),(1502,11806492700365230940177),(1503,11806479223655571611689),(1504,1666456664415027250),(1505,12766097270135124099163),(1506,6789122481387425939603),(1507,11806425166162566520849),(1508,124806650757288),(1509,940906973449409311594649436220),(1510,1090003059340124272),(1511,75264672265609850461593800),(1512,931005871798895127404382470200),(1513,9150679564477508780242),(1514,133605361377415),(1515,114852675792886373922201692),(1516,193138594659002634868287946758),(1517,4612231017210527318076),(1518,15100805213),(1519,1085494518957662409),(1520,11437499272096421175318),(1521,13872496536165609562167),(1522,4722776353871411855374),(1523,8966203116541158547657),(1524,14430027929),(1525,14430052505),(1526,1094504467595583690),(1527,132506990485680),(1528,684615866930929688),(1529,1035941169227751463),(1530,517282369375258677201055587897399556145186),(1531,8154420235271450837128),(1532,1053905541837283379),(1533,128646484713515),(1534,9150593950445526794272),(1535,544988887534731296),(1536,13208332681419566997542),(1537,1117019159478525991),(1538,133055538454729),(1539,15503908999),(1540,14430027911),(1541,127558852821160),(1542,133605361377481),(1543,8855491110951476633678),(1544,1085489020929286289),(1545,233104854622302),(1546,968389380619190406),(1547,11806492730052850343968),(1548,1121528814004502732),(1549,11437247068317056942099),(1550,136353266909241),(1551,4543799557155107736773363735101585),(1552,1121529364297343197),(1553,8486497687635368706248),(1554,11806492736649853075488),(1555,70726772642431573562933296),(1556,91282533492991351870316558),(1557,11806970107764993884208),(1558,16712089801),(1559,4722888963654916227154),(1560,11806997104073990668336),(1561,131953811923116),(1562,109412398870107956040917039),(1563,12081062027),(1564,12765583798204147130397),(1565,11806997154655686754401),(1566,747805852612901954708832616486),(1567,12987052816778052313120),(1568,123709890470033),(1569,123705796829329),(1570,8966135553199758000274),(1571,1121529914053157089),(1572,123705595469969),(1573,224307486441571),(1574,11843327642267988451354),(1575,927827291655487521),(1576,4722803383716653826077),(1577,963137300016976988774896648198),(1578,111829881506892948957519927),(1579,1053962166686457949),(1580,15938563409164618137660),(1581,122407096840672632358789126),(1582,1117021358501781547),(1583,9150666051479267508358),(1584,963853891463290969),(1585,94909827478771120194125871),(1586,1080992560945946667),(1587,1080947480969617441),(1588,8043708236831480209423),(1589,940906974040069925068044091452),(1590,465519862336850895076083253388),(1591,123160135155924),(1592,1008923972597653593),(1593,128651182333995),(1594,9150666051479267893455),(1595,63144699070676160513763438210832523293),(1596,963853889651286074),(1597,1117010365533331514),(1598,702629717698109467),(1599,981870489063104570),(1600,1094495670428688586),(1601,8486484144393913065499),(1602,1117026313419071698),(1603,9150666047630171045977),(1604,1117015867252219962),(1605,1032477053826637493076628840473),(1606,83569393745953),(1607,56825306493165181198278795),(1608,56825306493165181198278796),(1609,4722929486155689451552),(1610,8486430074260350001227),(1611,133605830647955),(1612,83572548182049),(1613,5756041752418271895585),(1614,8966135556498762973388),(1615,8929282597998270988423),(1616,1035947774887903327),(1617,1080983771161690207),(1618,981863889979957264),(1619,1094492921112682591),(1620,36574175471426182536495129),(1621,133605092925590),(1622,1094498418939256982),(1623,8486488680436583743688),(1624,931004054867899942701793796121),(1625,7859263322892843270280),(1626,9187568551772401795216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2398193 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6265bc2fd1395 0x13cc447436b86d6 0x13cc4634cb99116 0x68c4c54cbb91d2) (w 0x1afe1a786bf1636 0x16fa567cacf1641 0x13cc42e45bf849a 0x32943e1485990b2)) (q (w 0x201c279880a90bb 0x2c841cc84aa994b 0xfe631e83f8997b 0x28a631e8a290c6d) (w 0x6ec65fc1f50b25 0x25fa0ddc3ab0766 0x293c19787831532 0x6ee2f7826f0376))) (q (q (w 0x22043ef8ca910f9 0x107455384689533 0x28ee31e8a3a9983 0x21ba5e7cbcf0cd5) (w 0x330e43f87bf12be 0x272a662c881110e 0x60c0b48bcd13fa 0x1ec4b54cc78186)) (q (w 0x32a612c8ca892d7 0x221443e87bf0fbe 0x30c0c481691102 0x32ec0a18cb69993) (w 0x332e0e086ba996f 0x227a666c63d0b81 0x33465018ccf85fa 0x1df43728259160d)))) (q (q (q (w 0x2c1e31e89cb0626 0x32da669c1710f69 0x13cc4704cb782da 0x328c607859919ab) (w 0x335666a88be981f 0xbf44e58751160d 0x335e061818902d2 0x17c42e085f31621)) (q (w 0x28442a985510c3e 0x1b8c3728bb51272 0x240c3ea8259178e 0x247c48a884f1166) (w 0x5a431e8cc719ae 0x24422f8c0c30312 0x1c542cc850d01fe 0x15144178a290d32))) (q (q (w 0x16f22f9c51d0c26 0x1d4631e861d0ea2 0x2f1a2f9c8ab0be5 0x204c358c2590d62) (w 0x205440d87b70fae 0x331e0ab84ae9623 0x28a4309876d0ef9 0x30c0c48169160e)) (q (w 0x331e6638466960f 0xa2c338c5130ce1 0x9f40638ca10c1e 0x20c430e89250a8a) (w 0x130c266862f114a 0x9f665d8add0c7a 0x228441489251765 0x2b742fd85f91946))))) (q (q (q (q (w 0x229441889248c1f 0x17ec30784f30eda 0x183e6518add0bf2 0x249619684171641) (w 0x19c266cc25900cd 0x272c53d80670bda 0xbf4072847f04b2 0x62440387e515da)) (q (w 0x30c0b48183030e 0x231a033c2bd09ea 0x5d43db467189ea 0x6b457b49cb82da) (w 0x2340b34a7b8342 0x61c40e8b2299b7 0x241a66ec0c302d2 0x2392665c8811996))) (q (q (w 0x1df45e6891105e6 0x28ea35ec6bd0bde 0x204c40885990a8a 0x1af451582fd13fa) (w 0x28ee07b827e8d7b 0x246c47184c30d79 0x68c53d4cdf902a 0x1f3c0b88cde94f7)) (q (w 0x334c3eb4cdf902a 0x1f3c0ba87f299a7 0x1f5457c87b699c3 0x28ec53d477d8efa) (w 0x1bc607b86f094f7 0x11aa5c0c1ab1701 0x2392671c34902b6 0xb92279c8c309e6)))) (q (q (q (w 0xbbc0fe877b14aa 0x21ac6018b468ef7 0x9644a6486b910a 0x27f45e6863891cb) (w 0x1df43e94b479236 0x33966548bcc8efb 0x6925c0c1a31701 0x19c446c41a58276)) (q (w 0x202427a88068ce3 0x235427a88c29013 0x33a617e8a8499cf 0x2c3a675c2fd1451) (w 0x219c4914ced81ca 0x33c62f68a2a99df 0x5a431586230566 0x424063803899e7))) (q (q (w 0x13d44394039820e 0x13d43f3410790ea 0xd4460441098fca 0x3941e6888a90eb) (w 0x33d6083809f09ea 0x33a444f4cf799ce 0x33e640188971132 0x15a2676c16919d9)) (q (w 0x4842ae853903c6 0x2a3c5a0814299f7 0x36c65c816d15fe 0x11045dc846715ca) (w 0xcbc65d8ca50876 0x12d45718ae9140e 0x2d0656e83b10186 0x7f4650829f1265)))))) (q (q (q (q (q (w 0xfac6518579049e 0x36c06183ed10ba 0x2b8c1608ae912fe 0x2fa465c8ae510b2) (w 0x33545748b4106d2 0x31dc65c429f95ba 0x1de43b8866f13c6 0x150c6518c0f0b7a)) (q (w 0x181c311885916ee 0x32ec652843b0882 0x335431e8a07065e 0xa7c1d880c3096a) (w 0x26745e3457995d2 0x2b9465d8c0f0c6a 0x188c5f482b30bda 0xda43598ca310ba))) (q (q (w 0x15e41f583ed06de 0x30c31e84b5053e 0x1dec65c429f95d2 0x1b7c4aa88590af3) (w 0x1dee2098ada8b7b 0x216c36f89550af1 0x5a40c18ca510b2 0x18f41f8850710ba)) (q (w 0x15e656e8ae30186 0x2f1a499c16d19d5 0x624652885d0b7a 0x328c31e81690306) (w 0x141c57182c10186 0xa7c56e80c30af2 0x2bcc572457999aa 0x15e614f80c30af2)))) (q (q (q (w 0x102a2decaf30185 0x198c36f871b12c2 0x48c18988a51062 0xbbc06e80e1024a) (w 0x18f413783cd14ee 0x104c303440b806e 0x18aa4cec9eb0e37 0x2dbc2ae860905a2)) (q (w 0x102c65c4b4196ee 0x13cc5a08ca10a16 0x2b84216899d0a32 0x5a466a86b11946) (w 0x62442e8183194a 0x16f457285070576 0x2ba414f80c30af2 0x32ea205ccbb15c6))) (q (q (w 0x16f41598ae50d62 0x328c42e85790d66 0xa7c20583eb07da 0x207a14fc0c319aa) (w 0x27144d8440b994e 0x15e620585150186 0xa7a607cca91209 0x337c48c45798af2)) (q (w 0x30c14f83e107be 0x1ac435e891298ef 0x1df412c8bb516be 0x18f440e89cb18ee) (w 0x30c14f83e107be 0x31d450386bd81fa 0xf641ef85790a32 0x15e614f80c3096a))))) (q (q (q (q (w 0x2ee466ac43b1361 0xa7c061857909aa 0x1ac460789128af3 0x18f412c8bb516be) (w 0x32b2607c0fd103a 0x15e466fc0c315a2 0x130c3db4ceb853e 0x1af460787c70faa)) (q (w 0xf840b4818318ee 0x3f440e80c3053e 0x303e0ba8c0e8d7b 0x31d42bc86bd0a0d) (w 0xa7c1ef8ceb0a32 0x294c17946bd8186 0x1fc43ef87b50fe6 0x61c3eb87f90fd2))) (q (q (w 0xa7c1f083df0306 0x30c35e85070186 0xbce01b809f0af2 0x19aa2bcca070a0d) (w 0x1af621d8441103e 0x21d4205851902bd 0xbf43eb4c75853e 0x1ba449f83150576)) (q (w 0x96431e8a7d0ef2 0x10f435e8ada8ef3 0xf7c1ec8c750cd6 0xa7c17980c31362) (w 0x11a214fc037013e 0x1414179cae10822 0x29ea35ec0c3053e 0x30c282841d159e)))) (q (q (q (w 0x38403a493f853e 0x77c4e7809501ba 0x1d6c2ab81d704aa 0x187426786ff0dee) (w 0x2f345a3848d090a 0x278c49c867b0be2 0x337437086e30dca 0x23f440a89fd0fe6)) (q (w 0x220448c8843115a 0x5a431e86bd1182 0x148c0c3881d0306 0x1d60618c07127e) (w 0x62403a82f30f9d 0x1d6061829f0a0a 0x25614f8bd5127d 0x30c1f58caf15c1))) (q (q (w 0x1b7c267872083bf 0x142c246848515f2 0x241c2f88bcd19ba 0x23f440a87f3122e) (w 0x1d40ef8919115a 0x5a4224829f0926 0x30c0c3881d0306 0xbcc4874075812a)) (q (w 0x30c14f850500ea 0x1074559846880eb 0x25614f80c3181a 0xfac0efcab30a0d) (w 0x2be2234c0c305e7 0xf9c40a87cf02e2 0x30c25a84d309ae 0xaf45e681e10d7b))))))) (q (q (q (q (q (q (w 0x25423488811232 0x331a03ac075053e 0x2b842348ab30822 0x30c03a891b07d6) (w 0x257c44d4075853e 0x17ca234c7d11222 0x15442d18599099a 0x1d4466b8b07097e)) (q (w 0xbf40b4829f0926 0x6240c381831622 0x1f4a2f9c5b90186 0x11a42f989130ef2) (w 0x1b7c4b08169198a 0x1b8c49c86e113c6 0x2c4466e86e51422 0x6240c38183103a))) (q (q (w 0x1d422485b90186 0x244435887f48be7 0x17bc48947218fa2 0x1c843be8af90d62) (w 0x135440e89cb1622 0x2acc1f3836917d2 0x30c25a84d309ae 0x25403a85b9053e)) (q (w 0x17ce04a85f303c2 0x13544e7853b181d 0x5c46688be901b6 0xdbc1b4897f0faa) (w 0x135c55983e71036 0x221c14f80c309a6 0x9ac17b8c8a8a77 0x16742cd86f70cca)))) (q (q (q (w 0x28442a986130b82 0x121437086e5176a 0x17c45e3848d04b2 0x62440d87f90faa) (w 0x18f40b48183030e 0x213c48a85b90186 0xaf448f89031166 0x14ec0f0426b910e)) (q (w 0x17cc490826b0a32 0x30a03ac075012a 0x10445534095935a 0x30c1ec83d3065e) (w 0x1d414f8095812a 0x2acc6068c2c80eb 0x2d04197426b8186 0x55c25683ab07ee))) (q (q (w 0x16f404a860708ce 0x30c13585070312 0xaec17883f8812b 0xcba0abc7b50f82) (w 0x30b404a841112f2 0xa7c1358cc10a32 0x239203ac0c300ea 0x2bc4576809585fa)) (q (w 0x2bac3388ae107ce 0x134c25a80751012 0x112c44542f789ae 0x1f5c0b88778895b) (w 0x29d4188453b8f6a 0x245c07285cc8be3 0x22043f9889913fa 0x1736061818302d2))))) (q (q (q (q (w 0x33b229dc53b0fe1 0x55c12c877917f2 0x1d404f853b01ca 0x330c061818302d2) (w 0xf320abc16908d2 0x227c48f881b01ca 0x17340ab88870ff2 0x55e03a809f0306)) (q (w 0x2b84234cab31249 0x14ee14f80c307d6 0x2bb41f384d31249 0x30c29d8af10d62) (w 0x41c15d8aeb053e 0x135c0f0453b80ea 0x33d41fc880702d2 0xaec178853b19ce))) (q (q (w 0x424338888b01ca 0x13d414f80c3020e 0x15c203ac075013e 0x14144d8853b882e) (w 0x7822e6c0c3053e 0xa7c2e681e1935a 0xf7c0ab45cd8186 0x1d42e680c307c2)) (q (w 0x30c0f0829e82af 0x1d603a815703c3 0x1d40c382f70a0d 0x61c0f0829f0186) (w 0x181a03ac0c300ea 0x2bfc0a18157963e 0x281c4e5843b0882 0x1d41f583f115c2)))) (q (q (q (w 0x2ba465d80c3096a 0x10ec220815683c3 0x141403a89a709ce 0x55e57483b10186) (w 0x25040ba8ca91941 0xfb41b7836910ba 0x1d40618157140e 0x3294620885c853f)) (q (w 0x50c515816d02ea 0xbc40f08ca3053e 0x32e465d84b50186 0x78656e8ae30582) (w 0x272c04f894119b1 0xdbc1b48af115da 0x2acc57083e7181a 0x135c26984d500ea))) (q (q (w 0x2f3435e429f8186 0x134c57089191236 0x8e442942f78186 0x98c0f981b7170a) (w 0x67c150820712f6 0x164c13d80d503ea 0x129420f80db01f2 0x1d431e846512fe)) (q (w 0xdc41b4836f15c2 0x134c1f389cb1566 0x35626a80c309ae 0x3520f9ccf71011) (w 0x9644a18a1115fa 0x2b0c3be86df0dca 0x18f41f382f71396 0xb5440e84d5096a)))))) (q (q (q (q (q (w 0x134c30584d70076 0x135c14f81f30186 0xee06184d503c2 0x339c27a82c10959) (w 0x41c338809f11ae 0x188c0ba8cf081ab 0xdbc15d82f110ba 0x12d40ab8a0707da)) (q (w 0x55e5718cbb0186 0x10ec23380db0799 0x3014503832f194a 0x2b8c65c815709e6) (w 0x55e1d880c315d2 0x188c15985ed15f1 0x2bb40b5836f0d66 0x19c44048ab307ce))) (q (q (w 0x55c26984d704d6 0x30c25a84d50076 0x9f43078afe8077 0x2b846518259199a) (w 0x1b8465c82f100ea 0x1b9450886e31272 0x2b8c56e82c11646 0x217465d8ca502da)) (q (w 0x30c3bd80c30312 0x1e9c061850715d2 0x10c452741578186 0x123428f84cf12c2) (w 0x24cc57f86df01ba 0x5b459183cd196e 0xb0465d8037194a 0x2b8c279826f0286)))) (q (q (q (w 0x2b7406187a71972 0x50e01d8ae502ae 0x31e06382690515 0x151c650851316dd) (w 0xb440e880c71356 0x130c31784cd0c0a 0x1694679862b0c46 0x964666854312a2)) (q (w 0x60c65280751766 0x1b84061818910ba 0x5a418986e51422 0x2b9415d82f10c7a) (w 0x267457040c795c6 0x31c65183eb02af 0x2162063cae90186 0x1d242ed850d0382))) (q (q (w 0x2294233866307f6 0x3740708123032a 0x29dc5cf883d01b6 0x31c279826f07f2) (w 0x1b7c4e4895512c2 0xaec1788313194a 0x50c28381690306 0x2b945748ae31972)) (q (w 0x15d4061863d1976 0x29ea063c03b00ea 0x1d4640839917aa 0x105c5708af08287) (w 0x1d406189d100ce 0x141c17888d7020e 0x1b7c2f689550186 0xb040b68b231752))))) (q (q (q (q (w 0x19e46b847f020e 0x2b620e8c7a70185 0x20220f0c1fb03ee 0x222c33881d100ce) (w 0x31c0a1809f09ea 0xec0a181090076 0x6ec48b4067818e 0x1d40618ae11102)) (q (w 0x564064832e8287 0x104403a80c319c6 0x32c40dd890882b3 0x1b8c49c81890286) (w 0x5a431e82f10626 0x331c0ac841107f6 0x176a0a1c0750186 0x2ecc1378b9f0a4e))) (q (q (w 0x1f4c48e88191232 0x56466481431216 0x331c1fd841115c2 0x19c06a803b018e) (w 0x272406181890306 0xbc418986df12c2 0x50e40e81690c7a 0x94410e8101012d)) (q (w 0x32c4293876b055e 0x1a6438a80ff0a1a 0x19ec1d4882f0c3a 0x12344e489611272) (w 0x1b9438b8a29090a 0x17bc2e786df0dc6 0x200c44d82fd1646 0x21bc44988890f82)))) (q (q (q (w 0x15d431e8143113a 0x1124063849300ea 0x5a440e806701aa 0x25e06181890306) (w 0x176c5708ce50a19 0xfec20887490bb2 0x1b7c257866312c2 0x374070811f0246)) (q (w 0x9bc1fc8a770626 0x206c44f891f05de 0x221c42788b30faa 0x60c0c480971242) (w 0x15d4061863d02d2 0x35401d80c700ea 0x30c283881d00ce 0x2d8452740978076))) (q (q (w 0x1b7c51e8961023e 0x5a40c183130fae 0x18f440e82f10a0e 0x1f7c13787f70186) (w 0x25c3fc87e10fea 0x19e01d80c700ce 0x30c20e8cc70a0d 0x1bdc1b18038812f)) (q (w 0x16946798665099a 0x17044a8854303ae 0x1a0431e82591766 0x2c8c3728a110dc6) (w 0x14ec570403982da 0x624576803915e2 0xaec0e888090186 0x9a42838097020e)))))))) (q (q (q (q (q (q (q (w 0x30c0728a8f176e 0x20a445088bb020e 0x74440482f509ea 0x13d44458109012e) (w 0xec04b8671013e 0xaa201cc067018e 0x30b466381590822 0x7ca04bc0c30a0e)) (q (w 0x30c04b85070306 0x19c01c80970212 0x2a6201cc03b018e 0x17a44358267161e) (w 0x329c22080db1396 0x2a6c4d88cad0daa 0xf841ef850509aa 0x207401c840b0186))) (q (q (w 0x26c201dc03919be 0xf7c205803b13c2 0xee061803907b2 0xdc4d884170e45) (w 0xe403a803b013e 0x81c50c403b8186 0x145c21a85950b1a 0x56c235834f0792)) (q (w 0xe406183df00ea 0x19e01b809f0076 0x207c1cb85170f65 0x141c43a843b1702) (w 0xf4c03a89b10de2 0x19c04bc0c307be 0xdc04f803b0072 0x194117859280cf)))) (q (q (q (w 0x23c1a98a68818f 0x2acc34d8a391702 0x19c1c989ef0a2e 0xf7c1e980750076) (w 0xe6061803907b2 0xee283843b1771 0x19e061818715c2 0x25fc2098ae7065d)) (q (w 0x3cc06181871772 0x2b7c1fb40d595d2 0x19c06a8c0515ce 0xe40c38ae901e6) (w 0x16f401c40678186 0x3544bf8ab281ab 0x35601c80c301e6 0xbca06ec17113e1))) (q (q (w 0x3fe06180e1830e 0x2bb40b881f50e59 0xf9c4048bf3018e 0xe6426984d71072) (w 0x59441580c90a0e 0x18f407880ed02c2 0xbc403a80c3030e 0x27c27a888b0ce2)) (q (w 0x3fc5788aef049a 0x31e03380d50072 0x59c26983e70121 0x30c41581390a0e) (w 0xd40e7811a8203 0x129c1b483711072 0x61c03a83b11566 0xe403380ff0186))))) (q (q (q (q (w 0x30c0c3850702c6 0x36201ac0c70072 0x36608a811b052e 0x59c26984d7004a) (w 0x61c00380350a0e 0x31c03380c30072 0x202406e8aec804b 0x135c038808317e6)) (q (w 0x32428381671072 0x94080813b0732 0x30c0c3863d018e 0x222c33882f100ea) (w 0x2bbc126809f09ea 0x35401c80ff15e2 0x3074225402580ce 0x141c5598c2d11ae))) (q (q (w 0x13d4445802519ce 0x30c01c8187013e 0x19c06a8671020e 0x3cc6568096804b) (w 0x9401c8187013e 0x26b428340358186 0x9401a803700cf 0x960618039030e)) (q (w 0x2e4a01ac3b30b19 0x272c66940378642 0x1d65a2887e8073 0x25e3f0816d1005) (w 0x23a4639807b0d6d 0x9448a87d5118e 0x31e0fe87f08187 0x32632486411235)))) (q (q (q (w 0xe6a06acc7d11d1 0x1d463140dd875a 0x1b7c4a1895512ee 0x1d60128a03061e) (w 0x1d44378b451139 0x2f2c4704075804a 0x272c0b887d681ff 0x1d640e824b00ea)) (q (w 0x406016802908d5 0x41e32086431231 0xd62084c2f117e9 0xf463741238202) (w 0xc0c0bd84fe8287 0x1f0a0acc02511ee 0x23920b1c8b902f6 0x23c447787c905e2))) (q (q (w 0x5ec54287ce8377 0x5ec3e341cf85e2 0x75e0bd87cc83a3 0x9409282f50e11) (w 0x13bc16e8a8483e7 0x1d8c398879b0b06 0x190c60989711296 0x1fc2103c0250b32)) (q (w 0xbc407f421d82f2 0xfec597873c81ff 0xfac50342638c0e 0x94526897484d7) (w 0xedc4e284e684f7 0x9ea13ecb290a26 0x201c52a82f50c8e 0x12d446388b704d6)))))) (q (q (q (q (q (w 0x1d842728b6c8517 0x7f45588b4f07f6 0x9ea14fc02506fa 0xa7c40982a1824a) (w 0xbc425a8025002a 0x5c41f887c6853f 0x18fc15e86e91646 0xa7c40588e710ee)) (q (w 0xa2c51d8157004a 0x1c2214fc647130e 0x354639837d1406 0x12d414f891511d2) (w 0x9ac01280150516 0x10ec282893a8517 0xa7e4c3827d0c0e 0x2b5a145c28b04d6))) (q (q (w 0xcac27042a9804a 0x10ec63742d58652 0x138c0c0814285bb 0xa3c54a42f78516) (w 0x17a40d1816104f2 0x110c22089c508ce 0xec42708ac50876 0x50c51d82d509c6)) (q (w 0x23ba0a1c2f70516 0x5d43e441d783ae 0x30a145cc990fd6 0x1f52061c7d50496) (w 0x18043ea415982b2 0x8fa147c025118e 0xbde01281c10d6a 0x2ca428983b71939)))) (q (q (q (w 0xeb6012866c861f 0x32121dbc2b30e55 0x27ac63743cd8a12 0xfe61788c6a87a7) (w 0x81a205c2f104f5 0x137c369420786fa 0x20743e280f309ba 0x49431f86e9184a)) (q (w 0x12d40a181070816 0x81c4094431804a 0x9643e6444b902a 0x20746708511040e) (w 0x94083863f0dd2 0x11ac1a483f6840f 0x10c41f3820701e6 0x49422584df09ba))) (q (q (w 0x2d3c4f183f90816 0x9425a8143020e 0x10c601287a0840f 0x1216503835d17e9) (w 0x23ec487891305e2 0x112c18e837d107e 0x278c092849d07f2 0x2d3c20586e913f2)) (q (w 0x9408384b50c7e 0x14544e28b8f07f6 0x3fa103c143040e 0x12d4103848d96aa) (w 0x81e0128143020e 0x6ec33681cf03ad 0x6ee0128b4f13c6 0xfec4788bb918cd))))) (q (q (q (q (w 0x2fd20e7cab10b32 0x20fc4878913037a 0x41c31d851f11de 0x24645dc8c3a894f) (w 0x2ac42cc83fb11e2 0x2914178863b094e 0x1ba44f1899307f2 0x41c31f8b4f12e2)) (q (w 0x81c24684b5004a 0x940a18107096a 0xa8617a82a0840f 0x1ba44f18485100d) (w 0x12d431f8b4f0542 0xbc441488a11176 0x41c46088c5004a 0x1dac1d38b26890b))) (q (q (w 0x220415e85110432 0x18ec31c835d0bf2 0x22b440a82f1140e 0xa8410384850aea) (w 0x27e431f86e9096a 0x25c43898b4f13c6 0x8660128143020e 0x14c440081c50b69)) (q (w 0x16942fd83350a5a 0x2fd42a28129024e 0x204413d863b0c72 0x1fec40282f1177e) (w 0x81c242827d101e 0x18fc37484b50542 0x26bc5568b4f13c6 0x9410c8143020e)))) (q (q (q (w 0x281c1ae8aa0891b 0x2d72253c8a91076 0x199419a87490a1e 0x1514495892917ea) (w 0x147c25a8bbf094e 0x17ec2fc8b290b4a 0x12d431d86390b2e 0x18fc37485750b96)) (q (w 0x26bc5568b4f13c6 0x2f0c41c44a7804a 0x129a256c02517a6 0x41c103848505e2) (w 0x86624682190286 0x30c40ee8c5b050d 0x1f4c12c876d00f2 0x12b42d2890b07da))) (q (q (w 0x137c13d863b0c72 0x206450382f109ba 0x212c45889011232 0x278c389876f0432) (w 0x252c15086e913f2 0x12d431f8b4f12e2 0x50c1038485020e 0x48c0b34079804a)) (q (w 0x3cc0bf812388d6 0xe1210cc8f11876 0x6f439d42879052 0x28221c2c8ed1076) (w 0xcd462d8879038a 0x24ac39d81a7037a 0xc7414383850a8a 0x4a430383fb093a))))))) (q (q (q (q (q (q (w 0x168c2d285fb0a3e 0x92400a41bd804a 0x8640de85530b86 0x9ec31d8639023e) (w 0x278c4fc863f0dd2 0x1dbc4b88993169e 0x944d78aad1296 0x48a0dec10705e2)) (q (w 0x47c3fb812381e6 0x324c13d816902f2 0x6f447a802505e2 0x1e427182d5061e) (w 0x15d40a18107096a 0xcd41c34079840e 0x2ca40d388df0de6 0xc8c2cb85a50bf6))) (q (q (w 0x2efc5fa863b0c72 0x25c437489e30e26 0x15d425a863f169e 0x22dc41888dd114a) (w 0x238c083802505e2 0x50c103807911ce 0x137c505862280f3 0x73c1d6410789ba)) (q (w 0x278c31d88f1121e 0x1d620dec025169e 0x3cc5b381670106 0x23bc64981790fe2) (w 0x28ec0c081bd0b32 0x2d3c4f182f10c76 0x17b408381bb004a 0xfe422582f10c72)))) (q (q (q (w 0x2d3c150811f13c6 0x1e40a184b50816 0x281c18741bb804a 0x1e40dd838104fa) (w 0x17b4056866a8377 0x12d403c82f10c72 0x50c0dd8b4f13c6 0x177435141bb804a)) (q (w 0x1eb42b18349037b 0x71626f8107140e 0x17ac0e7c0b90e9d 0x6ea103c46714ae) (w 0x14d42f241bb8c8e 0x93400a42198c46 0x940b48a6f0493 0x110410c846484f7))) (q (q (w 0x1ba413d42198876 0x9f449d80ff0f4a 0x8640e288e3096a 0x3fe0dd80790286) (w 0xc3c47082491299 0x50c47184b501fe 0x3fe01281bb05e2 0x261c33585ed0dd5)) (q (w 0x50c4718643096a 0x1e40dd80ff05e2 0x28c46184249804a 0x188c15982590bda) (w 0xf9c1b786b30f8e 0x12d412484dd140e 0x50c471864300f2 0x181a03cc1bb05e2))))) (q (q (q (q (w 0xb5407f81bb85ba 0x31cc00a407980f2 0x280c48a837d0e12 0x23a425a827d01aa) (w 0x3560128079118e 0x2ac44fc84ad1229 0x6f207fc025169e 0xfec07f81070ac6)) (q (w 0x137c50387ad0692 0x231c25a80d509ba 0x1e448d865111d2 0x30c00a40d58286) (w 0x1c42061c0250302 0x3cc3fc40ff804a 0x2a24041817902ce 0x30c07f873902b2))) (q (q (w 0x28ec60388510262 0x23dc187891506fa 0x231c25a80d509c6 0x50c03c891b11d2) (w 0x261c131881a8187 0x246c32888e9096a 0x9403c80c30286 0x1db41f687d481ab)) (q (w 0x19445af894b0ede 0x2dd2083c0251236 0x18fc12c87f90dd2 0x1acc3ea8be90566) (w 0x246c32883e706d2 0x354503810709ba 0x940a180790186 0x1fe408f812281ab)))) (q (q (q (w 0x27e40b48179093e 0x9425a8b4f0cda 0xb5447b860707f6 0x246c32888e901aa) (w 0x1e6061814300f2 0x164a061c8cf11e1 0xdf459540d58412 0x48e51d8b6c820f)) (q (w 0xd2c4b9414387f6 0x6f6012894a82b3 0x45210ec21d11dd 0x202a077c0cb01de) (w 0x934188424982e6 0x9ee3a785e684c7 0x2d42143c81d062d 0x248216ec025024a))) (q (q (w 0x139a191c6470c9a 0x1ec03a43358762 0x9400a888b0f82 0xcd421d83f11772) (w 0x41a03ac4e300f2 0xfec50d8b8f0a12 0xbf467c84310f36 0x225c44f88031132)) (q (w 0x1e425a83231116 0x28cc674433580ea 0x227c4018899020e 0x2714284888b112e) (w 0x1e425a8075066a 0x9f41d88c2280eb 0x1e4447898700ea 0x17b413d862680eb)))))) (q (q (q (q (q (w 0x9f632388e884f7 0x1d4271898702ad 0x226404a87c082af 0x62444b889f1006) (w 0x138c0ab8079096a 0x86610c89e0812b 0x55c10c80951275 0xa7c2718075130e)) (q (w 0x2eec558407589c6 0x222c44b8bfd012b 0x9ac44f8647096a 0x9ac1e9807900ea) (w 0x55e03c888f00ea 0x225c44880951919 0x55c18184b51116 0x223c03c807504d6))) (q (q (w 0x2ac444b409580f2 0xc8c5c783fb1116 0x14544e28079096a 0x14540a18b1882af) (w 0x2244445889706fa 0x1d403c826b113e 0x25603c888f012a 0x41c31a8b3b0d19)) (q (w 0x267c50887630f36 0x10c424e82fb0e5e 0x50e012859906fa 0x86626e84df0f59) (w 0x1dbc3cd81c91519 0x16643b28a1b1326 0xf3408341c9804a 0xfec10c88910392)))) (q (q (q (w 0x227c44c889d0286 0x148c25a888b112e 0x25403a80790646 0x50e26e81c4820f) (w 0x23da0e2c0250789 0x3fc3b740c38186 0x541be824d14fa 0x225c44f88991122)) (q (w 0x50c07fc0251116 0x1d403c84b5020e 0x41e03c888f012a 0x55e03c888f02ae) (w 0x267c3cd827b0c69 0x81c1fd8421093a 0x72601284b5140e 0x190c0e484b501fd))) (q (q (w 0x227c44c837d0b32 0x3fe28a888b112e 0x3fa066c6470199 0x41c04a807500f2) (w 0x25603c888f02ae 0x24c07a8aa30ded 0xa242fc86310a8a 0x12b45fa8bd1112a)) (q (w 0x278c36f876f0f1e 0xaf45a7894b13f2 0x2224449882510de 0x226444f889d0c82) (w 0x137425a826b004a 0x1d4503835d09be 0x10d207fc079012a 0x14cc00281078a12))))) (q (q (q (q (w 0x11ac10b833106b2 0x36c55682d50c0e 0xaf444a81c1055e 0x3fc18789af1336) (w 0x22743208015012a 0x21bc0128079113e 0x10ec30340ff80f2 0x1ec1f687c082af)) (q (w 0xfac44c824d1322 0x21bc4458647002a 0x1e444f8895004a 0x3fc03a8a070286) (w 0x25418781ba80eb 0x220203ac07505aa 0x19aa04ac9070382 0x1d444740ff8882))) (q (q (w 0x313c45c407580f2 0x20540b988f080f3 0x6ee01286e68287 0x1d43038157137d) (w 0x81e01284588393 0x13f210cc0250a01 0x94250427b804a 0xb56012849e853f)) (q (w 0x13fa187c0250939 0x9427d4335804a 0xe06012845e86b3 0x116a1c2c02508c1) (w 0x942514387804a 0xf0e01283c2878b 0xf1a1e0c0250781 0x9458943c7804a)))) (q (q (q (w 0xf4e0128988879b 0x1e421fcc025152d 0x9449e440b804a 0x112e012894e8863) (w 0x26ba22cc0250c7d 0x945a7445b804a 0x1186012897088bf 0x2a92242c02516d5)) (q (w 0x941b3448d804a 0x75601281d486cf 0x1aa224ec0250de9 0x9400a449f804a) (w 0x10060128400802b 0x254a071c02501c5 0x940a244a1804a 0x128e01285de828b))) (q (q (w 0x2562253c0250e79 0x9461744ad804a 0xc160128304899b 0x2d5a267c0250db1) (w 0x945ed44d5804a 0x138e012874089bf 0x2ffa272c0251689 0x9460944e7804a)) (q (w 0x13ce012858089df 0x42a27ac0250af5 0x94497410b804a 0x13f6012867c89f7) (w 0x314227fc025126d 0x945964501804a 0x15ee01289908a77 0x1c922c0c025138d))))))))) (q (q (q (q (q (q (q (q (w 0x9457a45bd804a 0x173e0128afa8b9b 0x2cfa2ecc0251261 0x945c145df804a) (w 0x17ce012869e8bcb 0x2182300c02512b5 0x94426460b804a 0x184e01288488c1f)) (q (w 0x247a006c0250019 0x2acc0e440258c8e 0x18be5b483808393 0x221a31ec64711b1) (w 0x191c3fc463f8c8e 0x19b6323890c8c87 0x1f520f9c4c303e5 0x19c632388c700f6))) (q (q (w 0x5233dc647118d 0x190c31f80e514ca 0x189c1598543030e 0x27ac33683370c46) (w 0x2674301863d0cf6 0x2b84283832b07be 0x19a42f4467d804a 0x19a6301843b0c4e)) (q (w 0xd6a340c6471229 0x19a43a7800701da 0x2c34221843b0bd2 0x141457086030c4e) (w 0x19f401283eb07e2 0xd6e19b8384804b 0x110e40882f51129 0x14161f285c50a05)))) (q (q (q (w 0x52253c9a1094d 0x1a40a64669849a 0x120c24486f68cfb 0xa6614c82d08907) (w 0x712244c3310389 0x86234dc23d16b2 0xfc448b469f932a 0xcd41d485c08d47)) (q (w 0x13a21d4c7390ede 0x13a631586270ace 0xb5a2b3c4b90669 0x16bc2b5469f8d3e) (w 0x152e0ee854a8d53 0x69c15a82eb0621 0x6fc0fb81fb0cc2 0x1ae411e823b0372))) (q (q (w 0x27408a423b8dd2 0x1ac6065812f02ce 0x5cc40b817b0fa2 0x1ad60b481790fea) (w 0x1ade04380830e0d 0x1af61ac81bd0e71 0x45436ac0d10ac9 0x138c15c81e08db3)) (q (w 0x247c17885110b7a 0x245c12684590dd2 0x1c1c009803f0db2 0x1adc0b3811f0262) (w 0x23fc44d88690d6a 0x1f444418653115e 0x1fd40b9881702f6 0x24720f0c16902f2))))) (q (q (q (q (w 0x1ad615982bd0c56 0xbac176826d059d 0x1ad418882ad055e 0x1b343b785c30a86) (w 0x23fc22c81bd0dd2 0x36c3298847115e 0x3b407887070092 0x245c12681790fea)) (q (w 0x150c58b42cf90d2 0x2ddc55e89571212 0x230c23b891d090a 0x12d414e83e30d7a) (w 0xb3c36a814d0296 0x1a4098889b10d2 0x3c4079870711aa 0x1f4444181e101da))) (q (q (w 0x5cc0bd87f5102e 0x52e0b4865302f2 0x78632584770d79 0x422167c947053d) (w 0x226c48e86e90f36 0x23fc5208459037a 0x247c3238847115e 0x12d41ec836f122e)) (q (w 0x205c50383eb06ba 0x1f440a588f302e2 0x17b4313891c8213 0x144431c82b3057a) (w 0x11640de86e90f36 0x220c44d8869049a 0x23cc624881705fa 0x247c32384b50296)))) (q (q (q (w 0x52c47986a30212 0x278c22f41098212 0x1ad637484588d47 0x4240a5850711e5) (w 0x3104479410982d2 0x205c0ba87d10296 0x141c08487f502da 0x4260a588f302d2)) (q (w 0x52e03481310299 0x123235bc1b10ae5 0x194c25046bd83fa 0x1b864ea83868db3) (w 0x332371c4030375 0x190a372c30307be 0x190e18180e5030e 0x18fa373c647113d))) (q (q (w 0x260c28146438c86 0x308455984410a2e 0x1b9419180250b96 0x33457083eb07ca) (w 0x15c413e46eb8606 0x941c283fb0806 0xc0c2838323019a 0x18f4321870f13a6)) (q (w 0x19ec0e283030a0e 0x28122b8c6eb0dca 0x2ddc538853f0c12 0xcc419b866d0aba) (w 0x1b9433d863d0646 0x1bc618180cd15c2 0x15c4338c6710029 0xfc437281870de2)))))) (q (q (q (q (q (w 0xc0c3758507019a 0x176c137863e8ae3 0x2acc59083fb0dce 0x1c4c525869704fa) (w 0x142c29687530e9a 0x150c2ae866d066e 0x19ec31e8323004a 0x3341f583e50dca)) (q (w 0x18fe2b886810606 0xc8c55985611641 0x2b841f583e50dca 0x18fc2b88303019a) (w 0x12d432185068ac3 0x27e44e9830f070a 0xdf434b870d0e1e 0x942b0827d0806))) (q (q (w 0x18f41818323019a 0x15c434086e50cf6 0xcdc5c5866c8ac3 0x15c428c863f0ac2) (w 0x33401285cb07d6 0x19ec31e83030646 0xfc433845618dca 0x15c6066830307be)) (q (w 0xa0c19d81770401 0x14428f82150156 0x14b4494852f164a 0x2e942bf85d50bb6) (w 0x1d845258aad078a 0x142c386870f13f2 0x15c41e1417786fa 0x19b433d837d02ee)))) (q (q (q (w 0x150c208827d07f6 0x2ebc303843d0c46 0x2b841ef80250b96 0xc8c2b08303019a) (w 0x5dc281868082ef 0x181c208843d1306 0x942e58baf0a2e 0xf7c1f283230ac2)) (q (w 0x5de18180cd15c2 0x172c0bb8b650ff9 0x3341918561004a 0x30840ab41778606) (w 0xf7c57081770a0e 0x942e58561175e 0x9606683230606 0x59a066c0e51101))) (q (q (w 0x1d460241578122 0x2ddc51f862282ef 0x9f602586548403 0x2e62181c55d1715) (w 0x15ec4374323837a 0xb52296cc29112a 0x100c1c245618806 0x15fe0ba860e8ae3)) (q (w 0xa822eaca110909 0x2da41c242a18986 0x18fe541845e8c7b 0x12ca321c79f08b1) (w 0xfac2bc466d8726 0x19ee25d827a8ce3 0x188a340c0cb0299 0x6cc13046e58a6a))))) (q (q (q (q (w 0xa6431542618362 0x1d8c24242998c46 0x1bae053865e8dcf 0x19c2378c1db1721) (w 0x1c4c230418d831a 0x1bd6351863a8de7 0x1c1e23784750ded 0x22143248a7310f9)) (q (w 0x13c637984f08e13 0x1c3632284cb0759 0xbbc387c02509fd 0xdd465f471182e2) (w 0xcdc31784608e2b 0x1bd617886f48c5f 0x161238bca49040d 0xaf444e46e78dce))) (q (q (w 0x1c8e137848c8e43 0x3092392c24d0471 0x14ea395cbe1139a 0x10bc207472d804a) (w 0x3092207c381070a 0x226c084891f0d6a 0x10be44182bd004a 0x1bd431b84390bf9)) (q (w 0x17f60de879b05e2 0x13a458b8a3f11a9 0x24241f488c30a86 0x165c2b583e30b92) (w 0xad434a87870bfa 0x2ab43e88c250566 0x90c123824b0dbe 0xaa40de845b0482)))) (q (q (q (w 0x54084884711fe 0x2474012889b1106 0x247a217c91f085e 0x226c217891709fa) (w 0x279a084c109002a 0x62c1b2442f816e 0x63e0c783f286cb 0x24b22e4c24d0b85)) (q (w 0x26c08b46b58726 0xaec157409b8232 0x1cbe23c87b48233 0x15c239dc24d14f9) (w 0x942304571866e 0x23c406185be8e7b 0x93448d40c3804a 0x2abc1cb85188b7f))) (q (q (w 0x1ac02347419316 0x27ac2b2406b800a 0x1d464d888728e9b 0xf423a9c0e50701) (w 0x11dc13d47658756 0x1db63238c2484f7 0x52a328c651182d 0x191433d414b8302)) (q (w 0x1de65008cbc8cf7 0x22d21d4c64f0751 0x6bc035464d8c9a 0x184e322861280d7) (w 0x80a322c32b13c1 0x14743784203832e 0x1cae323872a8de3 0x310a006c6490019))))))) (q (q (q (q (q (q (w 0xc7c1ff477b8302 0x63e195818e87ff 0x1402064c0c90bc9 0x9418a45e582e6) (w 0x17ce32485f2862b 0x1282323c6470de9 0xf7c28246498c9e 0x63e196818e8a0b)) (q (w 0x1792064c6110191 0x90c37845e58ca6 0xd0629483408c9f 0x203237ac5dd08c9) (w 0xfc43ea477d824a 0x1e7e1d5839a8f23 0x1fa20e7c1cf0bd1 0xcd423c8c610976))) (q (q (w 0x2242224c4490432 0x16dc2814479991a 0x1e9e2d6878c8f43 0x8223d6c2c10895) (w 0x24d43c247c5986e 0x1e164ff88f111ea 0x2462390c72110dd 0x1db23e8c881057a)) (q (w 0x333c40147f5857a 0xcdc10347fd9406 0x12c429e84b29013 0x163411285948a7b) (w 0x2da45118386844b 0x20340b887c88b2b 0xe641a146858d0a 0x144c5b782248687)))) (q (q (q (w 0x181630280b09017 0x2d4c05b81a30bd5 0x2d341cc8467095e 0x45240bcc81083a) (w 0x127a418c03f030a 0xe961e083a5063a 0x13fa24fc6050449 0x83c10144ff9536)) (q (w 0x80e17182e100a2 0x63e1f383f1031d 0x29fa423ccd5103d 0x93c2c048499342) (w 0x94558458180f6 0x117e012845e909b 0x128a371c0250dc5 0xa5c08a44a3804a))) (q (q (w 0x7f42de42978236 0x217615d87e890b3 0x16f22f8c5f10b81 0x1f4a430c12505de) (w 0x1972434c8f502f6 0xad415c89f5077e 0x7ec03e82f6877f 0x21d60738c1a90d7)) (q (w 0x189a441c3b30ad5 0x180c20b85e9051a 0xe4c1ed825f16c6 0x226e2898c96851b) (w 0x144c1a48b1b1569 0x104c60a89f6915f 0x1fdc5298a8a9163 0x1e9e39a87a6916b))))) (q (q (q (q (w 0x9418b851108f1 0x1b7c15185109187 0x7f40de810b0a76 0xa8c29d48cf85e2) (w 0x6f436f8511028a 0x1f5c0b987ea91ab 0x5e40b6880c91af 0x142c44a48d991ae)) (q (w 0x11dc25048e5912e 0x24260fe896691e7 0x1bca488c713078d 0xcdc48bc1c5004a) (w 0x15f455686da923b 0x1bcc1e382f708b6 0xfb4559457d866e 0x15ac0f18120923f))) (q (q (w 0x114c15741e382ba 0x143c3a482b70c02 0x1b3424289570a5e 0x3ac2de42b788b2) (w 0x3fc1f340eb89c6 0x16e40b887cb07da 0x243417e85d888a7 0x114e26b881108a6)) (q (w 0x2acc22983eb120d 0x249625d81e088a7 0x24a604380f102cd 0x1a406b829b02a1) (w 0x17542e140d78016 0x86c38183828537 0x23321c1c51f074e 0x146c46e88ff1756)))) (q (q (q (w 0xe2c21a45d58a42 0x189c222832e8e07 0x13f447b44458d66 0x246a466c89111e2) (w 0x2da41c348dd828a 0x24ae30787c891ff 0xc5c18982410461 0x2ec05b866c8463)) (q (w 0x119421e825e925b 0x77e1f681de925f 0x2d22498c24d0645 0x15ca0f7c53903de) (w 0x17a20f8c37303e2 0x59a1b9cb430f52 0x2db23d4c1310106 0x33ba499cb9708c6))) (q (q (w 0x58455c82010c06 0x2f7a100c41d160a 0x2ddc19783690dea 0x57237ac88313d6) (w 0xcba441c0091792 0x73c31349378eca 0x24e6209860308ce 0x181a38dc32b0e35)) (q (w 0x6043d4493d959a 0x214427e8718927f 0x104c1a789369287 0x1b942324937903e) (w 0x73e0e786288dcb 0x48e23285350245 0x1d1c2fa850d0999 0xdfc1be86611332)))))) (q (q (q (q (q (w 0x3d43c585fc8c53 0x244c33484fa8bfb 0x159c24184a09297 0xc8a250c4611326) (w 0x1a7a163c247058e 0xb2e0bc82cb0916 0x7741b186191719 0x122e16082ae83bb)) (q (w 0xf0230cc47f0ea5 0xaf4321469f892e 0x4fc25f47539082 0x2fc426f413f8282) (w 0x18e40b48bdc8283 0x190440e82f10eda 0x1a8c37487e10fee 0x190422c87f70c82))) (q (q (w 0x2b82351c7f70ff2 0x253608483df0e36 0x1fdc3fc86a30bde 0x253e0c187d68d47) (w 0x1164374876d0fc1 0x5a401284e90566 0x1fe428383e5127a 0x1ba459146a38d46)) (q (w 0xfac0e4495182d2 0x10ec2f446a38d46 0x15ec3ef49538882 0x1a8e1ef86a292b3) (w 0x1fdc3fc84c30281 0x1a5a4adc94f0212 0x5043eb46978de6 0x256c28384b509ba)))) (q (q (q (w 0x1fe40848ae10fee 0x25445f88c588283 0x141c3fc894f0986 0x308415985ed004a) (w 0x1a8c0a08a7116ee 0x1de421787da8283 0x2acc2088467169a 0xfac57081410fd2)) (q (w 0x1a5c3f4414187ca 0x19043f287f108d2 0x1904289897c8c83 0x104c3fb84650662) (w 0x2b841f5814113d6 0x5063fc86a307be 0x5043f984fd0ff1 0x33ba1f5c7dd0fc2))) (q (q (w 0x1906423807509a6 0x1fda351cc0d1565 0x1d44d8800d0c8a 0x1fcc32087ef0d46) (w 0x18ac40e400d8282 0x102c2a186418566 0x34084826f0536 0x36c5688ae7049a)) (q (w 0xfac0b481670fba 0x1f8401281410fe6 0xa843fc400d8fbe 0xbbc2ef8109004a) (w 0x4ec09887e90fae 0x943ef800d023e 0x265c34d400d8fc2 0x1fbc242829b136e))))) (q (q (q (q (w 0x1f7454d87df0af6 0x1c4041808d0fca 0x940a087f3001a 0x8ec05187da801b) (w 0x15ec3f78459180e 0x943f687e30fb2 0x1c400687e10fbe 0x1c443eb43eb802a)) (q (w 0x9641f581670306 0xee43f081410fe6 0x9341f54645801a 0x1ed40c487dd02ce) (w 0xee40a087f30c8a 0x62456f43eb801a 0x2562322c00d0772 0xd443f787e500f6))) (q (q (w 0x119c05f87db180e 0x3401283b908d6 0x19143da825907d6 0x3600a81410fe6) (w 0x506012881d0c85 0xd4617883b70ed9 0x32d21dbc6a300e9 0x114408443eb8762)) (q (w 0x11d44a383c088a3 0xcdc31783850c8b 0x1a6e2308b690e26 0x1fdc2ae85c90fe5) (w 0x194c29f854317c6 0x13e422782d48b93 0x16f4185853a85ab 0x1fc19c81c48de7)))) (q (q (q (w 0x11bc27c830f1332 0xefc5cf471188ea 0x12dc25c882e8faf 0xe1405282d4896f) (w 0xb5619b88090e22 0x113c3aa807f0d35 0x1c4c5b4873105aa 0x1a7c1ac42d588c2)) (q (w 0xcdc39e89930973 0x1fac329873d0e26 0xefc05786548d3f 0x70443582af0562) (w 0x119c23c87df01b6 0xfec3f687e30fb2 0x194c22c86cd0d72 0x1a7e34f87e70fd6))) (q (q (w 0x1a7c03f833b0389 0xcee3ee873d0e26 0x1f7416a893d0fcd 0x1fb43ec85230676) (w 0xeec1fd87eb0ca6 0x6e41768ad885ab 0x7d437985bd091a 0xdd424d807f00ca)) (q (w 0x1cf438983c1038a 0x35c0a5433b8092 0x1f8c198833a81af 0x1f7423c86530fda) (w 0x1fac04181310fbe 0x119446b828b00d2 0x126c271433b87f6 0x1c4c11d83c70616)))))))) (q (q (q (q (q (q (q (w 0x126e137873d08b2 0xdf43f885130869 0x1cf438983c706ea 0x1c424d810906fb) (w 0x1f6c051812f02ce 0xee4236833106aa 0x11e43ee87df0676 0x194c3f687e30fb2)) (q (w 0xfec0b487eb11ae 0x24fa19dc2d50fde 0x191425c449b937a 0x1fb43ec837d00fe) (w 0x6f439c84030212 0x1f7432984610e26 0xefc629853a86fb 0x17240db82af061a))) (q (q (w 0xdf4198833908ae 0x1f8c3ec84790fba 0xb543f784050fda 0x1dbc22c86cd0d72) (w 0x1f9c3ef81bd0f1e 0x235c19d849b0ca6 0x16f216ac28b0fd6 0x7ec094823b0616)) (q (w 0x12dc1ac433b80fa 0x81c01083330caa 0x2da43988711070e 0x118419d87390e26) (w 0xcee3298459037a 0x194c19d81270375 0x90c12385a886fb 0x23540b7824d08af)))) (q (q (q (w 0x1fc42cb859303ea 0x191c337837506ee 0x1f6422c8b191562 0x11e43ee84bb0ca6) (w 0x1fac3ef82d50ff2 0xd3c53187ee85ab 0x142423284b98662 0x1f743ef841312fa)) (q (w 0x142c2c687f088cb 0x12e41e487ef0a2e 0x1fc21a7c109069e 0x1fbc484896712ca) (w 0xee45cd4327864e 0xc9c28c8517072e 0x150c2cb834f07a2 0x1fcc126829b1382))) (q (q (w 0x1f7c4b1846507c6 0x6f43b784590d72 0x22c3ee848512ae 0x1fcc61a87f8864f) (w 0x142428987f107c6 0x15ec0fd8bd8869f 0xf8c3f9824d0e4a 0x70443a8533067a)) (q (w 0x3154084834f0fde 0x1f943f187d90a12 0x255c22c86cd0d72 0x116c3bf84850ec6) (w 0x165c4e0434f8fba 0x24240fa87f10b1e 0x704329824d0e4a 0x163406344658fbe))))) (q (q (q (q (w 0x14dc0db83c90e4a 0x27042a185970a72 0x93423287ef0536 0x1f9c1a783e30fe6) (w 0x5ec23c87dd064e 0x1dbc22c86b90fbe 0xa2c16a87e5037a 0x1fe2063c7eb0ca6)) (q (w 0xb5658187f10b32 0x160c16a83e30fe5 0x7f41ba84850ec6 0x2c0c3f8841908f2) (w 0x4cc3ee86530116 0x1fac46b80c70fd2 0x17243f742d58516 0x1e641c28331066e))) (q (q (w 0xc9e06d87e507f6 0x2da41938c11095d 0x6f4230876f0f1e 0x1f7c09987dd0ca6) (w 0x9bc3688b9e864f 0x1fe42cb8646869f 0x4d425a84db17de 0xc2c186834f0212)) (q (w 0x1f6c051823b0482 0x19bc0b38071010e 0x1f6422c83270d9a 0x1f7432987ed0fc6) (w 0x4d60b487df0266 0x150c32088c30ff1 0x194c22c829b0dd2 0x4d43f9824d0fd6)))) (q (q (q (w 0x31c3f487dd08f2 0x1fac46b87e70936 0x1f6a09ac2d50516 0x119c0b3841f010e) (w 0x9bc0a242d58772 0x19408481f50ff2 0x2892193c3430732 0x1ac05087f3174e)) (q (w 0x1fe44678241049a 0x1a419387f1000a 0x4d423c82d50106 0x31c3f481330fba) (w 0xa2c32988d70fbe 0x42209ac7eb02d2 0x3343f942d596f6 0xc9e3258218819b))) (q (q (w 0x4221a1c5eb0211 0x2b64170446188d2 0x14242e9834288cb 0x1dfc19f446987f6) (w 0x9fe13f81088937 0x15442e1830d0c01 0x12e601281bd0ede 0xb141648aa10c29)) (q (w 0x1bdc07a80250622 0xb260bd801081eb 0x227c44b84fb1131 0x98e01282628a73) (w 0x29b214dc0250535 0x2c0229dc229044e 0x13322c6c5130a0a 0x133601284030bde)))))) (q (q (q (q (q (w 0x9426085a309a9 0x13565bc83c28983 0x76413782b50405 0x163e4f681088407) (w 0x42220ec41d0211 0x179c084427784ee 0x174e2f481088b93 0x1832289c5130211)) (q (w 0x172c28c45e78b96 0x17762ee81088a33 0xc4218bc025062d 0x172c2144311804a) (w 0x86601282188853 0x18822f4c0250c3d 0x9430e45eb804a 0x104e20981088c1b))) (q (q (w 0x42220bc4170211 0x172c213441b8836 0x10ae2e5842a884f 0x422211c4230211) (w 0x942e044218842 0x185601286348b83 0x18da30ec0250c75 0x9419a461f804a)) (q (w 0xd660128358866b 0x422310c0250c71 0x9418946038c06 0x170e01285c28627) (w 0x2a1a31acaa90211 0x172c28b46378b96 0x18e62e58ac88a2f 0x4221e6c0250799)))) (q (q (q (w 0x2e3c084463b9612 0x102e012840a8c83 0x422218c0250861 0x2f9c084464597a6) (w 0x194e4a081088c97 0x112a0dec0250379 0x9422c444b804a 0x116e012845a88b3)) (q (w 0x1232242c0250909 0x2714084448d804a 0x1b464fb81088d3f 0x422388c5cb1841) (w 0x2fb4084435f86be 0x1f6e49181088eab 0x30b22b6c56d0211 0x172c60247dd8b96))) (q (q (w 0x9d613a81088fcb 0x4220e3c025038d 0x9450947818f02 0xa4e14981088fcf) (w 0x2e12058c0b10211 0x20e40844809804a 0x211e0128bbc9073 0xa72461c5cb1579)) (q (w 0x94256429d8b96 0x235657b8108895b 0x42246bcb010211 0x941d6492397aa) (w 0x24f64be8108875b 0x4224a0c0251595 0x94271494f96da 0x2546606810889c7))))) (q (q (q (q (w 0x2f924accb050211 0x9427a495b804a 0x42e012810a89eb 0x10da4afcc450211) (w 0x942804437804a 0x215642a81088a03 0xb5a30dc0250c35 0x942bd42d7804a)) (q (w 0x16f601285bc8af7 0x2512465c0251195 0x945e84945804a 0x177e01285de92cb) (w 0x1802064c5cb0191 0x944324601804a 0x183e012860e90cb 0x2cf24b8ccad0211))) (q (q (w 0x172c64f49738b96 0x1d603a810892eb 0xa1a17bc02505ed 0x32040844287804a) (w 0xb7616e810892f3 0x4220ddc0250375 0x94150497b9476 0x172c5e742a18212)) (q (w 0x17862f0810892fb 0x159a4c1c5cb16c9 0x3c0844567804a 0xc8e0128322801f) (w 0x14b211dc0250475 0x942bf452d804a 0x1c8e01287228aff 0x26ea3cac0250f29)))) (q (q (q (w 0x11cc0844987804a 0x18be012862e88e7 0x13c2373c0250dcd 0x9413d44f1804a) (w 0x1126012844884f7 0x4223a6c74d0211 0x9431f4989988e 0x1d062e587408c7f)) (q (w 0x14f22bbc5770211 0x205c084453d8b96 0x202e4058108902f 0x13fa302c6050211) (w 0x9443044ff804a 0x190e012864290c3 0x1af24c5c0251629 0x945eb46bd804a))) (q (q (w 0x1eb601287ac9323 0x17c2146c28d0211 0x127c08445f1804a 0x21ae012886a893f) (w 0x422163c025058d 0x9442c48af915e 0x3ae01280ea90b3 0x42244dc89b0211)) (q (w 0x9416542018402 0xdce1b981088597 0x24c2495c0251255 0x942be4931804a) (w 0x17562e585d48afb 0x422250c0250941 0x73c08449339266 0x24de49b8108839f))))))) (q (q (w 0x42249cc9390211 0x32ac08448b19162 0x8c60128230932b 0x422314c0250c51) (w 0x9446746f58dea 0x17f601285fc919f 0x42238dc71b0211 0x9415b41238246)) (w 0x1d4e0128752856f 0x422479c02511e5 0x254c08443af875e 0x1a5e012869692a7)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600871),(6,123709487775768),(7,8043744285425212391538),(8,657604719695413264),(10,46),(11,3033037474735649379896063207712596204756017166),(15,10847144907794660253719),(17,136904298660000),(18,129),(26,129207784546506),(27,32040297801453765893636102),(28,85772108693537),(29,1013428127953846425),(30,123159598186640),(34,11275460745),(35,435805674616520401644369838214),(42,12618090910408166268950),(43,6494024117452704669832),(51,123709756661920),(53,53199119357152700186869899),(58,995415378846400626),(60,1008919576698273825),(66,1950160347168391206),(73,13577348635934797389872),(74,1080990361922691111),(75,85772107989025),(77,6789090952341408063631),(79,1753174),(86,16712106185),(88,136905574072434),(96,129207784546474),(97,111230030895666729744859183),(98,1035951066040360999),(99,1008889885521879064),(100,8855473049823051710520),(102,1080947480969535511),(106,1062978718233100426),(107,544757696257672149703024844939),(108,64078972100324597892792456),(110,1053963823470985419),(112,132506252435609),(113,827016490278240978391219650574),(117,247607957346974727824092749850),(119,7932820613957418115208),(122,284383376665048475588053373827342429686508730634895394),(127,9187559539076595622088),(128,14429577351),(129,1657386792527921249),(130,136905573867704),(131,129206173384803),(132,1982578),(133,481918149437308975),(140,1396146123604959254),(144,1121528813870399656),(145,1049465721200459890),(154,123155503128600),(155,986399382491603083),(159,114852565094406978030247963),(160,136349642883104),(161,1080987066341130273),(162,68723436568618),(165,990878239617589387),(170,66498779238544706291048588),(171,62265583361893805205831814),(172,118210990121095),(174,1121528813870399654),(175,1040455773166624902),(177,1008919575892967457),(183,11585118260682304167978),(187,995415378846400713),(198,132506251927705),(199,123708883837073),(200,123709823328401),(201,80273610948643),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(210,129207382007947),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,99515601338502),(218,194621209362531),(221,50583642456090),(222,413),(225,1080943079298834479),(226,183623744012302),(227,4243215057748501389391),(228,8486515705333017067720),(230,11275657350),(231,9187577554573878026354),(232,981863890114265121),(234,1504253408134668358),(235,1053965467771551777),(238,277330306792439746886575341625),(239,123709756276881),(240,66526963794007),(241,1121528814205984994),(247,9150666051479267647654),(248,136355549880457),(249,4612095886679368613917),(255,2170465435547780508135207559380998),(256,75264524642106119005257842),(257,52174531574135881641439197620817240110),(258,10994736881380184383498),(259,1540279456911474758),(260,11544125578),(261,15704883371),(265,1085494518957547689),(267,121510196502728),(268,193520556769312),(270,1053965468308422689),(274,1058470170803470504),(277,129206173704365),(278,1121528813870096557),(279,16108069005),(280,96722773211589328304013344),(285,71946493676244855658828510660783128590),(292,981870487184031777),(297,52174511276858908223245567086349860904),(303,16174973135),(304,16107610289),(305,1441214007192518703),(306,986406529451376790),(309,132506252451997),(313,282280554095039643588122443794),(314,9003029041347177382002),(315,99517816004722),(316,12081062034),(317,12987052816778924843040),(318,117570471080877648846643206),(319,118207567519858),(323,1441288230401343520),(325,123155504037921),(326,9187564045424867795058),(327,12323352861934378106927),(329,1017933926738575474),(331,815239503753166984),(332,136904768290968),(333,7584153648),(334,134705007009907),(335,1558296054712582170),(336,563012631691485213),(339,98967590600762),(340,68723436552224),(347,1349350270884799217797039792347705817379946530),(355,25841274978329),(356,5387097863744826122273),(357,544988884380098577),(359,470967413034733159802024464445375066095622),(362,1017933926738837618),(363,1441182670238515217),(366,1022612221130992629449635618845),(371,1053941280395296874),(377,132506252435616),(379,463901001343385614),(383,2515266397298923014271456770277404),(385,75264524642109967228846280),(386,53330005327897),(391,1558296054712647754),(392,175925887434800),(393,175925887434784),(394,175925887369248),(395,175925618933792),(396,213862662881379),(401,3758489632),(403,1585333595798175776),(410,193520556802080),(413,9135466943337510551024358322696230338334883586066),(415,4125806661722910743014263376384913609589063714),(416,98531328466168114862940166),(417,124258908258418),(423,6369444173129812637842476311650351),(424,940931153109513257442622267424),(428,193520556802136),(429,12618036865013211848726),(431,1121528814138876018),(434,7416298266895443984529),(435,846853145309220565352855535686),(437,1049465170840576134),(441,9150580471538992169074),(445,986399382491603098),(446,9135466944699304734125484222247431256351927713825),(448,1540279456911376406),(449,2211005499581924213504224828604426),(450,1540278906820018198),(451,1540279456911474710),(463,8634062630277010899082),(466,6774587281134563412350251142021190),(468,15200626076826045120544),(470,6510313504),(471,71032915262005098922950770),(475,1094498419341975758),(476,118207634554904),(479,7870322672225898957079418149060642),(480,183623744045126),(481,183623744045070),(482,1558295504352788506),(483,1504245711217672206),(485,120410952876179),(486,53332488683552),(487,8670987641972084301962),(489,1585329197751664672),(499,15101231249),(501,9187568551773408444560),(508,563016481593032760),(511,2332724718724998253256490438705158),(512,846849518089030855946956030024),(517,30790016974870),(518,720662262109593742),(519,846853145309220564801958363154),(521,118211795902578),(523,120410819158130),(524,986402131404865678),(525,117112149532786),(526,120410953375858),(528,118211661160562),(529,120410684416114),(531,963886882650996851),(532,981901281160478835),(533,981902380672106611),(535,120960977133715),(536,544983387359035417),(538,129207784521866),(539,931043344219167655751412285492),(545,1035913684591624253),(546,136902889373845),(547,9003002017000365203609),(548,12987489696179685089312),(549,66528238829624),(552,1058472919313989746),(553,75264118786715999410110511),(554,11142315338119445266446),(555,277331515939561726011110711330),(556,432),(557,420),(558,16711614581),(559,416),(560,70730462468694406227099762),(562,427411269541433626037819477481425268195334),(564,97863179329587),(569,1058473471284396146),(572,123155503333409),(574,995415378779332754),(577,123314123386405014953541657),(578,424),(580,183631797149710),(581,11437526291493953937430),(582,32438948806682),(583,113813011087511),(586,307042076882487431396084695084),(588,1085496717980852429),(589,4694475664285441633123424192337446827991564322),(590,616566985867709923647262515232),(591,9187537018878160076914),(592,123314123386406113793802265),(593,414381198463688733),(595,11621863147636018077725),(598,517972787932479526),(603,117269494288334069109948482),(604,544997683224977441),(607,14020088512500852293692),(608,563013732679770189),(610,2535548817784198423396314847182882),(612,136129065544308750253478729796626371854365),(614,4612231017210795745367),(615,12323478996806590185486),(616,2515266406971510306941989988876316),(618,55497297290311987246700995496735031310),(621,121510733349021),(623,563016481593065532),(625,32989308665882),(626,66524144861216),(627,66526963761184),(628,1121528812528042168),(629,563013731606028348),(630,100949106403997718168330257),(631,28455182449),(632,481941791085092943),(633,563012083009732650),(634,7708172341677700124820318760296474),(637,68727060914224),(638,563012079788089376),(639,131951059501088),(640,53332421115933),(641,8707921672962785788108),(642,8892389117548709028058),(646,194620672491619),(647,194621209395299),(648,1441220604195176496),(649,129208120270962),(650,15705358563),(651,15436898419),(652,15705333875),(658,14429634631),(662,11142887389280432676878),(668,131957099282480),(669,544757696995631995089851752600),(670,8080637785666051260531),(677,297137347494716231541116469282),(679,123709823869130),(682,123159933321309),(683,13282160193960348811304),(684,13282196222757367775272),(685,891425031574052344718489354278),(688,12765664863547799822362),(690,16174973073),(691,1585320401255899168),(692,1121528814071316649),(693,1121528814205984944),(694,1121525515402666098),(695,297140974714950986839901093940),(696,103367400792108542871592982),(699,1121520566325100658),(700,123708481208477),(701,463901001410535438),(702,32342566095827116572925966),(703,30789479899153),(704,34155954825249060334985233),(710,4929222291819206777862978555986120),(711,1062978720179241074),(714,1062227515372777581783139631126),(719,9150287705671201398812),(720,11585257898659300130863),(723,9150566928848098377817),(724,277331515939561726010775109666),(725,1058466873409659027),(728,1058470171004977307),(730,29922832695026112912244742),(734,32989308600346),(735,131949717233711),(736,202317723697200),(737,202317723664432),(740,134155586650226),(742,53330273763357),(743,544997681010171936),(745,134154512908402),(746,1666451723256750181),(748,62126433886240),(750,134705409843314),(751,517946946456313882),(752,136903359094898),(753,1121524407836917814),(754,6510305309),(755,134704402956403),(756,1693419988130136120),(757,1693419987324829752),(760,508966135547756592),(761,544997684231733304),(766,20771621605576233810990787261303758882),(767,13724936101522781667380),(768,66527433523256),(769,136905641074802),(770,136904365744242),(771,1035946125889749192),(773,188030850195478),(774,1693419988130267192),(775,30789479956497),(777,37783211944482009621430304),(778,1711436585663037532),(779,122408351372412926619615298),(780,12618117929805699014681),(781,206716307021912),(782,1711436585126035516),(783,1711436585663037500),(784,1711436585662906428),(786,1121530463808970936),(788,11419263973348417458889450578661860031988794277894),(790,487304290122605574901487157182466651111458),(791,463919145969901590),(794,986406529451376754),(795,1103499570611110003),(796,136904768651379),(797,1017933926604423282),(798,1932092074401251350),(799,63779392602162),(800,1117016966630621298),(801,4026990624),(802,9150643533480191475826),(803,68726725247035),(804,62128917250080),(805,8892389116448459006066),(806,1441218403963764753),(807,277330306866150144393750110242),(808,1441214007192444960),(809,1058473471284658290),(810,14351864145614343323654),(811,8671005660219421343883),(812,14499438098204019736582),(813,163425615864559321056148537350),(814,14315123789751604543522),(815,2312442300355490579888528234397714),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,1117021357562339383),(820,925745),(821,1121530463741853896),(822,1058466323049865370),(823,3547451),(824,132506251952285),(825,1896078671618916402),(827,3318031),(829,12987070831177367224352),(830,66496823744058005491163275),(831,11806425144171730042905),(832,66496823744058005826723980),(833,3186971),(834,123155772473377),(836,3318043),(837,3350811),(838,37783396502000237560561704),(840,14499591230488700059682),(841,14647165183078376472610),(842,14794739135668052885538),(843,58829979639878),(844,3187043),(845,21269737268365157754415567284390248454),(846,10884029392041627942946),(847,124259646742642),(848,16711065657),(849,1094498419342008535),(850,12618009843415447429145),(851,3186987),(852,9187564045425672847533),(854,3350827),(855,109411771653779054783848495),(856,5903665252851260743825),(857,16711753912),(858,1058466322848489614),(859,1117024664621220021),(860,3547439),(861,1396182408629731366),(862,481917599077490714),(863,1040449725315235974),(864,3252585),(865,123709354041495),(866,123709890879645),(867,11142189231282564972561),(868,123708950970525),(869,2810167),(870,3547447),(871,1008926723457204320),(872,124259109585010),(873,1040449725651320982),(874,1085453832127946897),(875,136904768422005),(876,6510280736),(877,108202661326189092844003375),(878,80273610948709),(880,1860035030454779926),(881,517964540790104090),(882,9187577554025263587538),(883,58830449360938),(884,3547457),(885,2312442300355490579888528234397719),(886,2028448957264014187361744988487686),(887,136904701190297),(888,277330306866150144393750085666),(889,38687803155161106098692122),(890,9187564043225575850098),(891,15052993570294320398402),(892,3318099),(895,14942313105852063088706),(896,1121523315976560841),(897,1058470171139219594),(898,1035908187906162790),(899,123314123386405015691821122),(900,113648177664725744968204342),(901,136905372541043),(902,68725986557981),(903,4026925088),(904,1121528813870358643),(905,3514703),(906,129758143275051),(907,465522895143708307142464802077541291606022),(908,1080944184179867760),(909,1035946126091075698),(910,98968060395688),(911,3121495),(912,16643473465),(913,517946396431958042),(914,1360149213027319846),(917,37783174879837282938126358),(918,26391433527334),(919,5608458770086332391440),(920,3514715),(921,1950089428668301334),(922,1085496717980950733),(923,702641815480746012),(925,1657393389933256751),(926,428),(927,1666466566462398514),(928,69823399115032921807872115),(930,1116972981198831736),(933,1585335794821423189),(934,1121528813869736050),(935,12416606354),(936,123709285842998),(937,1012672735531866478068896120864),(938,1062978720179503218),(940,1053922586415644778),(943,981868841540862042),(944,3416427),(945,3481963),(946,113813212414094),(947,1013423726149181589),(948,1085494518957547718),(949,277331515939597768003812868140),(950,1441220604195176480),(953,1950089428668399638),(954,8670987639219748421766),(955,563003285842886688),(956,990912328639283339),(957,15100780689),(958,8264843959346414444571),(959,3449203),(960,74962256311735308865028210),(962,113648177709826071799431264),(966,1062978719844090062),(968,132506251657232),(969,1896045683048497174),(970,1441184320109936669),(971,122408203798455938494070850),(972,116009685147786),(974,15906537672),(975,128657491869899),(976,72544220164525770350887084),(979,1085496717980844237),(980,720662262109577355),(981,12322888965331752706122),(982,544999332492271641),(983,2150183023526277184971203076702218),(984,14832795848),(985,1080993118353596618),(989,86322065752118),(990,1053911039865626678),(994,98968060395691),(1000,136355548889145),(1003,64473846090296095888964230058988584994),(1005,120410953269362),(1006,16711753843),(1010,119861197480051),(1011,1441184319908610073),(1018,11806479223651947700256),(1022,1278013),(1023,129206173646957),(1028,2029358041783033077782),(1029,9187537021626939244658),(1035,1058466873409724530),(1038,16644243513),(1039,127008023134415),(1041,80273610948662),(1043,80273610948666),(1045,927821796849270862),(1046,1117012562409168989),(1047,14315123807345938333762),(1048,689133216293068935),(1049,981864992377716826),(1051,1008886590141939808),(1052,8855495628300301713522),(1054,11585118278274758623261),(1056,15089999657227509891106),(1058,1116975727226069046),(1059,1441184319573041169),(1060,12802558334100885135386),(1062,481935743771099215),(1064,80273610948732),(1066,1058472919582457970),(1068,481918149437284378),(1069,11806461172968749006865),(1070,981868287690743863),(1071,11806479189566281744401),(1072,50031738830877),(1073,70730204160225928333607050),(1074,14020088505352482938909),(1075,1040449725651321031),(1076,1117015862554853409),(1077,3800385095994014294027),(1078,118211392749703),(1082,11437373171306787553299),(1089,9187564043223227007144),(1094,1008923972396064826),(1101,1058472916428152946),(1111,8671010164368401842290),(1112,8338896712343852466290),(1114,96723215838844014482128951),(1121,136904768725107),(1124,11806479219253901197359),(1125,1441182120080048145),(1126,1080987062314065952),(1127,4612167936026800947247),(1128,8634040080387332194393),(1130,1117016964482875506),(1131,71032952232058840738758770),(1132,123155772538913),(1134,1080925487179907114),(1138,1053968764360220730),(1145,66526963752992),(1151,1932092624492707862),(1156,91277847448039477437923375),(1160,1932087675817869326),(1163,5302173710),(1166,56630687948814),(1167,123709890977937),(1169,120410952753266),(1170,563016480385097815),(1171,1504255607157899334),(1172,720660613043462279),(1173,8264789916148537090080),(1174,1058466322848080019),(1175,1103514414287020230),(1176,62126165450784),(1177,69823804979423094368157810),(1178,9150621011627119288416),(1179,8523364149786573914226),(1180,136903627808882),(1181,1013429777154179228),(1182,124259244089458),(1183,86321730297995),(1184,13872496542762007986201),(1185,72540936247717693487439904),(1186,284755528881373903497283764246),(1187,2028466291749516073564784185065478),(1188,118211795427475),(1189,1117021358837923953),(1190,1085493969134739570),(1191,124258907996274),(1192,120410953293938),(1193,121510330515570),(1194,3383611),(1195,3481959),(1196,120410952876146),(1197,409871001766641678),(1198,1058466873409683663),(1199,8338910223695174844530),(1200,3383667),(1201,14228775057),(1202,113648177709826064551198776),(1203,11142297321521979711530),(1204,2515288693821595256373964144181282),(1205,37783101309046414865981457),(1206,1441214006924009504),(1207,8855419025868775497821),(1208,1013428127551111282),(1209,569518312461471699435135221875),(1210,8670956116770867437683),(1211,11142315338119512449038),(1212,990912328974811250),(1213,14429610098),(1214,9187559539076595515507),(1215,14430052502),(1216,14228742344),(1217,1121528813870276723),(1218,104576695564622343550132250),(1219,11807033179050565034016),(1220,1121528813870391410),(1221,202317723697169),(1222,3121505),(1223,129204025663563),(1224,14020088509751939129436),(1225,3514721),(1226,118211795402866),(1227,3481935),(1228,2028466290842674116885172300431366),(1229,3449143),(1233,3416379),(1234,1116976276444995642),(1235,1013429776415981724),(1236,86322065752122),(1238,123709890977999),(1240,15101231311),(1241,202317723697199),(1242,118207768813703),(1243,3481903),(1244,810742502202212376),(1246,117657945956491),(1249,13355929156955920621615),(1252,3383607),(1257,3449175),(1259,3088727),(1260,1441220608355901472),(1261,981863890114289680),(1262,1008927826391924880),(1263,1117015867252219958),(1265,3416445),(1266,136354475016249),(1268,15053101674829869383732),(1271,8855495625552529318092),(1273,297137346941367964621597106216),(1274,14315123789751940145186),(1277,1896072624640409638),(1278,131951865233469),(1283,123709890822301),(1285,1121524415823773900),(1286,1117010365533331510),(1287,118211795402899),(1290,136355549880488),(1291,14905419600110645796898),(1292,16108069036),(1294,94905289007702009469853725),(1295,1008920122427318319),(1296,120410080493651),(1297,1117015867252736089),(1299,16644513965),(1302,1035947767102824487),(1303,968390482010407065),(1306,98967590600758),(1307,616564261504849560192244039702),(1308,120960977551507),(1311,1049465171444646094),(1313,8634058125027780444298),(1315,78620316352528),(1317,3416435),(1319,13651153631026661179442),(1320,34154183757651457591156758),(1321,136349642858551),(1322,8043708243427744768027),(1324,123709756276893),(1325,6789217058629136621704),(1326,1121520016569073824),(1327,815237854485643400),(1328,84122774093878),(1329,13208332681418425950255),(1331,129207784136843),(1332,1058466322848465038),(1333,129207784661199),(1334,544757697290793403921059741836),(1335,1441220604195110944),(1336,136905372786872),(1340,13651108582383788974135),(1342,1657393389933256752),(1343,11585073225236054728730),(1344,810742502202146832),(1346,14020088508102268911676),(1348,12987016787981905813536),(1352,71637378225854510466957447),(1353,66196547657538609962229900),(1357,16107307057),(1358,508960090381549647),(1359,131951059410991),(1360,2535581007851665260734022372622370),(1361,1657393389933232205),(1365,1504255607157899278),(1366,3449191),(1367,1040449725315760270),(1369,123709890977992),(1370,127008761258150),(1371,16617114724944771795730637837180223498),(1373,55617266144289887205113992),(1375,128657491845258),(1376,14228750535),(1379,995413729310507158),(1385,16712007797),(1386,16711614569),(1388,2028404386284037923462673126735878),(1391,1013428124396994705),(1392,16175079636),(1395,15101173920),(1401,15101296793),(1409,1058466322848104590),(1413,1013430326775750810),(1414,16712106153),(1419,108202698242195238399959087),(1420,563003285842837578),(1422,15503794342),(1432,64987548258139110620332170),(1433,1040449725517127830),(1434,1008919579853389968),(1435,900821639964467334),(1436,119860593516682),(1441,12685041810),(1444,9150666051479267508390),(1445,8265109701964690702432),(1446,14430126215),(1449,98416425255046),(1452,127000640020519),(1453,1855545176132223073),(1459,127008022642823),(1460,3514711),(1463,136904701657257),(1464,1950088878576943126),(1465,129758144512172),(1467,136905574195431),(1470,3367548648892260790728930442054176270729756678),(1471,114852565094406981922807837),(1472,1080993112984207494),(1475,1612416773058781222),(1476,1116991675178483769),(1482,981902926401323098),(1483,127008761233542),(1485,127008023109782),(1486,16175079625),(1487,11437499272096421175334),(1488,113813011087375),(1489,1085496717511073962),(1490,13355924648408021327914),(1491,128103306305670),(1494,1058466873409249419),(1496,981868288160776225),(1500,14430126233),(1504,1666456664415027250),(1506,6789122481387425939603),(1508,124806650757288),(1520,11437499272096421175318),(1521,13872496536165609562167),(1524,14430027929),(1525,14430052505),(1529,1035941169227751463),(1531,8154420235271450837128),(1533,128646484713515),(1534,9150593950445526794272),(1536,13208332681419566997542),(1537,1117019159478525991),(1539,15503908999),(1540,14430027911),(1541,127558852821160),(1548,1121528814004502732),(1551,4543799557155107736773363735101585),(1555,70726772642431573562933296),(1557,11806970107764993884208),(1561,131953811923116),(1564,12765583798204147130397),(1566,747805852612901954708832616486),(1567,12987052816778052313120),(1572,123705595469969),(1573,224307486441571),(1574,11843327642267988451354),(1578,111829881506892948957519927),(1579,1053962166686457949),(1581,122407096840672632358789126),(1582,1117021358501781547),(1583,9150666051479267508358),(1586,1080992560945946667),(1587,1080947480969617441),(1588,8043708236831480209423),(1590,465519862336850895076083253388),(1591,123160135155924),(1592,1008923972597653593),(1593,128651182333995),(1596,963853889651286074),(1597,1117010365533331514),(1599,981870489063104570),(1601,8486484144393913065499),(1603,9150666047630171045977),(1604,1117015867252219962),(1607,56825306493165181198278795),(1608,56825306493165181198278796),(1610,8486430074260350001227),(1613,5756041752418271895585),(1623,8486488680436583743688),(1625,7859263322892843270280),(1637,93700606493183583889801263),(1645,932333094131908747),(1661,1121528814071767266)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2398193 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd42351c6a30211 0xedc0844351804a 0xfae2e583ea876f 0x1bca2e5c0250d35) (w 0x16340844025804a 0x163648f81908213 0xb9234dc2bb0c85 0x49426182f509ea)) (q (w 0x129e253883c89eb 0x12b644b84ad1129 0x1bce47a8c391031 0x102a48fc179018d) (w 0x267e15d899d84de 0x1af24d0c7f31102 0x61c40e46bd84de 0x26be0c18a589357))) (q (q (w 0x21e24ddc9d308b5 0x6f436f49bf82f6 0xacc12089c18622 0x2716400888705fa) (w 0x214c1268593184d 0x15c050822f00b2 0x12d45fb8a610106 0xfc4440893b0322)) (q (w 0xbf40b687df0b1a 0x5c43df8169110e 0x2714400817310f2 0x1b8c16e86de80af) (w 0x214c08f826310de 0x4445dc8167013e 0x220402b8041008a 0x24ec1f8843b0882)))) (q (q (q (w 0x64425a82fd0566 0x1f7c2c6888710ee 0x5c43df816902da 0x116400817310f2) (w 0x297444284df0541 0x221c17e886f1276 0x163443b8191096a 0x1efc0b4816d0fbe)) (q (w 0x20040b9887902e2 0x29840894045808a 0x32c494882280af 0x1a40b48113828e) (w 0x1a40b48057008a 0x5a408e4057808a 0x89e11383008323 0x111404f81e11109))) (q (q (w 0x59c25a83b101e6 0x8be022816902a2 0x8bc0988a610235 0x21e40c880cf044e) (w 0x5a402b80a11892 0x21c4114057808a 0x64406580cf8106 0x30ca02bc04500ae)) (q (w 0x4520c8c0a10aca 0x1a40b48a610226 0x89c6484113808a 0x20c09880a114be) (w 0x44c022816914c2 0x1ef2117c057021e 0xbc459c85f10456 0x1ea40b3886f0266))))) (q (q (q (q (w 0x258c2b28a351102 0x221c050824103d6 0xa5c08980570566 0x5a4117811501a2) (w 0x45406580cf008a 0x15e0228169045e 0x3124022409d813a 0xdcc30187b0819f)) (q (w 0x152089cb430ba6 0x221442284bf0e3e 0x11f4089829d0c4e 0x52c25a84db10ee) (w 0x3cc53080ed013e 0x59c06d8111021a 0x221c0b482e90f76 0x15c01f8043008a))) (q (q (w 0x33e0678879013a 0x59c0868c8f14c1 0xfc02281690f76 0x15e067809d00ae) (w 0x2760bd8af310f1 0x21ba067c0570f7e 0xacc0de86df0a22 0x22041b88259023a)) (q (w 0x5ec43c818d140e 0x1efc022888702d2 0xa6a067c0cf00ae 0x247443e853f0a86) (w 0x6342358881013e 0xac0bd824b10f2 0x1efc03d8a61005a 0x32c411885300ae)))) (q (q (q (w 0xae4398045019e 0xac0b381490139 0x15c3df816914c2 0x262a015c045019e) (w 0x164c0de85970ede 0x1912016c05b00ba 0x111425a888509be 0x59c087850715ce)) (q (w 0x109448e887d005a 0x33c06580d1013e 0x4c452c82f100f6 0x634440896b10fe) (w 0x114429817b10f2 0x1efc443886f02d2 0x25fc503402d80ae 0x21e401680f30a0e))) (q (q (w 0x1efc022816902f6 0xae439802b00ae 0xac0228767019d 0xae02b87bf137e) (w 0x15e2016c1750f7d 0xdbc56940578fba 0x12d450389e31322 0x16e53e85070ee2)) (q (w 0x1f7c022877b0059 0x5e443c402d8056 0xb601587df005a 0x6f43c7881d0e11) (w 0x2761788642808b 0x33e437802d110e 0x1efc086c07b10a5 0x281c1ec88730ef6)))))) (q (q (q (q (q (w 0x18a2088c1830a0e 0x251c329838701be 0x283419c891d008a 0x21c4410887b013e) (w 0x7141e18b690fbe 0x133c0bb873d0e26 0xd741b4873d0e26 0x221c26b887706de)) (q (w 0x21cc26e8ae11102 0x60c2838a0707b2 0x194c43e40458222 0x37e43984cf123a) (w 0x1b8c52780ab0c51 0x247406f83390806 0x27c08683c3038a 0x114389877f17d6))) (q (q (w 0x21dc439873d08b6 0xda41ae83d906de 0x221c25a8a0709ae 0x21c4410887b0a0e) (w 0x22143bd87bf0306 0x16c1278852808b 0x1dec3df875510fe 0x141c1358881110e)) (q (w 0x247202dc0450306 0x16cc02d40df821a 0x37c43e8ae71072 0x1d443628075013e) (w 0x26bc283826b09ba 0x16e0c1877b0f7e 0x21f402d865301b9 0x1d4403a809f01be)))) (q (q (q (w 0x1374362836f06d2 0x1efc4d78507140e 0x11402b81830ef6 0x12ec1d640458306) (w 0x16e159832280af 0x15ea06ec2a30bad 0x5cc44840df80e2 0x6bc090410d9006)) (q (w 0x44e1b487688223 0x14bc08ec9570909 0x5de36f87948293 0x18b2117c6f311cd) (w 0xbbc2ef424f848e 0x9ae3be88da84b3 0xa7640c812511cd 0xaaa16ec4b50759))) (q (q (w 0x17ca00fc2ad003e 0x1b3422c42fd88ee 0xda607b8b4a8673 0x20421b7c30b069d) (w 0x20621b8c8ed02e6 0x25621b9c7d302e2 0xa4e14982d50172 0x18449181391045)) (q (w 0xb5620e8979095e 0x208a1ecc0f70345 0x19b449684458276 0xa4c20e881f0a2a) (w 0x1112267c9591246 0x2de4ac8923016e 0x2dc31a839907b1 0x2de4ac89230526))))) (q (q (q (q (w 0x2a2444082011089 0x188430987a31326 0x21cc4ac84b5005a 0xbd45598879099e) (w 0xd2444384db1002 0xb543ed82930a2a 0x73c42283cc8403 0xb443782010bda)) (q (w 0x14d44ac84b5083a 0x14541a48ab310f2 0x2dc16a87db0526 0x4a60948722816f) (w 0x116a0e7c2cd054d 0x5ec41b42018efe 0xbb419f42a78022 0xf6601f811a85ab))) (q (q (w 0x22044fe88491871 0x1f22222c899102a 0x100c35244cf8e5e 0x14be41688f489bb) (w 0x18fa29ac2bd0625 0x217415745b38806 0x4643fc45f190ee 0x1c2c18145f3910e)) (q (w 0x4e409d88268607 0x18a626185608c27 0x2a1431ac9e308bd 0x1d0458e89368d8b) (w 0x1c2649888988de7 0x146458e8417065d 0xa42a08a690eca 0x164030814c8053)))) (q (q (q (w 0x18f631e873c8e3f 0xc520c5c18b0cf9 0x13141d6467d9536 0x1f3c478870f1196) (w 0x1ba427d888111fa 0x31c4490472f88b2 0x1d4612685c28e83 0x19ca3b3c513172d)) (q (w 0x209c285845b04de 0x2e5c285c7590e0a 0x1b0e36189b08ed3 0xa6c5b485290709) (w 0x9340fe873d0e5a 0x23c4477889111da 0x8643708738870b 0xf8c14584cf0a53))) (q (q (w 0x24ac00a44cf87f6 0x1296252847c8dc3 0x1b823b8c9310029 0x183c00a46e187c6) (w 0x1dc437088f08efb 0x1b0c43c87eb0576 0x27c51185288dc3 0x14a636183fb01b6)) (q (w 0x169c25e81530b3d 0xc4c10c833505d2 0x1640de86df0e72 0x10ec20883a100c2) (w 0x14a412f83d5087e 0x54c2aa83ac897b 0xb440308059052a 0x10442748b0d0742))))))) (q (q (q (q (q (q (w 0xf5421f843d0876 0x1b8425e86c304be 0x27c3be84ce80b3 0x1b8436180db00b2) (w 0xc43b284e880b3 0xa5605d80fb011e 0xa54231892f0c4d 0x16602c82b3103a)) (q (w 0xa5615984e91039 0x1ba414a82d70029 0x27c26784490e86 0xe2c37086c301b6) (w 0x214214ac0590726 0xa5407c8b951632 0xfec02c8393072e 0x16637083750176))) (q (q (w 0x1c1400a81c114a1 0x1c6435f83b91046 0xa5607c80bb01b6 0x36c2f88b190be5) (w 0x19fc3f742d187f6 0xb4616881c1012a 0xb4443b8b19110d 0x1b7c22d899b07f6)) (q (w 0xa1a168c015037a 0x6f40f286df020a 0x258c00a81cd153e 0x14642ee8413126e) (w 0x3e416886f302be 0xe541cb8295011a 0x1643708375052a 0xbc0148abe820b)))) (q (q (q (w 0x2ec07d89bd0062 0x7044044287820a 0xa56443890d0ff2 0x1fc4168c2bb0645) (w 0x243a224c4fb10fe 0x112445688430e5e 0x258c1ae8a9f052a 0x19aa14ac417065e)) (q (w 0xa5421386370656 0x1b0c06d8529002a 0x16414380bb0dc2 0xa1e08289bd0742) (w 0xa5619683890849 0xcac21e866b0a51 0xe4c215842508a2 0xbc0188295050e))) (q (q (w 0x1b8402c810501f6 0x8bc44e40598176 0x224409283c481f7 0x3a082c8db101a) (w 0x10ac0d581a9035a 0x3c405d8393072e 0x3ea007c05901e6 0x1cc41c3810508ee)) (q (w 0x233207dc73d16d2 0x155428a8b77075a 0x1c7c00a80fb0162 0xe8421f843d02b6) (w 0xfec06d842b084a 0x129404f83750d86 0x2ec02c80f3052a 0x1da42e440fb801e))))) (q (q (q (q (w 0x250a0adc1a31046 0x56c413843d04be 0x2d4c00a863d0662 0x27c00780fb072a) (w 0x36c02c80f301e2 0x1062007c0bb07f6 0x18f202cc16102ca 0x27c19883fb01b6)) (q (w 0x3e007848f08c6 0x209c22d826f0f25 0x3c01681c101b6 0xb2207dc0bb002a) (w 0x2d4c00786d112c6 0x1b0c05d88370346 0xcc431e40fb81f6 0x57c04f8b9702b7))) (q (q (w 0xfec06d80fb0e0a 0xe8207dc0bb0346 0xa42a0842b0a26 0xf4407c87990176) (w 0x3ec04780310eca 0x19ac2ca873c8053 0x1094195828b07c6 0x145c28a85dd14d2)) (q (w 0x2c4511416187f6 0x10f407880f90d86 0x8bc4dd8386845f 0x10ac04f83fb01b6) (w 0x8be05d80f9084a 0xf8c5b486a50709 0x5414581350e7a 0x58411784a91606)))) (q (q (q (w 0x3c41e8809f0052 0x3ec047803101f2 0x1b0c05d83fb01b6 0x1c7a014c00f005a) (w 0xf744b18217087e 0x118c1e8828b11b2 0x3c0b486c3137a 0x412018c029011a)) (q (w 0x1554398830f0492 0xf441ba871f0e7a 0x10fc0ad808d02d2 0xfec06d842508fa) (w 0x27c01486c30176 0x3e007803101e6 0xa4007839500b1 0xa62148074801f))) (q (q (w 0x1e9a018c6b908b1 0x39424540598932 0x416074838081f7 0x1b9a0b0c4d50389) (w 0xc8418e801503fa 0x3c5cd42179112 0xc8453c422f903e 0x1641974287863e)) (q (w 0x22ac289864b127a 0x7cc4024295842e 0x1a7c31d8153114a 0xcbc13c80b3017a) (w 0x88c02c88d51166 0x2dcc0fa81b30442 0xc742c7811303c6 0x85c45588890a26)))))) (q (q (q (q (q (w 0x84c1e48356817b 0x1f1438e8b9710aa 0x16b428988d51522 0x171460541138b5e) (w 0x2f41af81130362 0xa5410b88ab0a26 0x44e1008286817b 0x14ca05ec889017a)) (q (w 0x215c0e081e3823a 0x2f445483210636 0x7ce301832e817b 0x806190831b14c5) (w 0xf02109c2110f5d 0xc7418d8485132e 0x44e08988888443 0x8bc454811d0401))) (q (q (w 0x47611088a110ae 0x229418784b515e5 0x804454851314d6 0x13bc39e89570e62) (w 0x182c07287e31166 0x26ec455811d1146 0xc7c18e82170226 0x228405e88ad10ae)) (q (w 0x2c6445240bd8442 0x22a42898a6b1166 0xc7422d8aad0402 0x8844508857063e) (w 0x229c10b88ab0226 0x2cc425740bd817a 0x2f44384113871a 0x144c003894e817b)))) (q (q (q (w 0x17842828780823b 0x194c289832b0da2 0xcbc1f287808403 0x4741008425115e) (w 0x260208ec005000e 0x2c42b1849f0c06 0x194c0f48513023a 0x253a08ec76708a2)) (q (w 0xd241ce800b084a 0x30442a832f068e 0x15da0f4c11d0a26 0x144c0f486d10bc2) (w 0x6741cb88d68403 0x6bc5a485730066 0xd5a10bc5130b6e 0x85c1ef839d000a))) (q (q (w 0x21542c7841b0826 0x7a4195811d0182 0x253a0f4c2010a26 0x7a60f482018a26) (w 0x7a400583c90739 0x144c08e80c110aa 0x144c4d8878c83d3 0xcb41e48502842f)) (q (w 0x4742898755042e 0xf7c49e8108823b 0x144c195832d1072 0x4260f4811d0b12) (w 0x9e428981b11815 0x4243ce811c842f 0xca457088388443 0x4240f4811d0b12))))) (q (q (q (q (w 0x2dbc0e641098442 0x18fc350840a823b 0x27bc1c9803483d3 0x90c1408664806b) (w 0x12842058643058e 0x2f40bc82bb060a 0x88e28988d48443 0xb5a143c16d0f29)) (q (w 0x22c4322429582ea 0xc6e289800b0842 0x220448c87f51131 0x1adc10b431d9236) (w 0x6c462f421784f2 0x1b4c194821711aa 0xc6c289894f0826 0x2654369421796ce))) (q (q (w 0xc7c2d68216863f 0xc6c0cf80630eaa 0x144c18f80c116ce 0xe44302880a80c7) (w 0x18e0318513063e 0x9dc0e681af0f89 0x1084091834308e6 0x3045b38063033e)) (q (w 0x190a031c513063e 0x6f436f86510fa2 0x1fc03e86548183 0x6042064123817a) (w 0x12841638664842f 0x17b42e44277817a 0x754376431b84ce 0x256c18783c50096)))) (q (q (q (w 0x100c23d84711332 0x9f439441d5817a 0x266424883c7078a 0x300441d427d817a) (w 0xc9a18fc1950336 0x2f455b432188ee 0xbc1aa8450864f 0x764129402f96ce)) (q (w 0x1ba433783150626 0xd1e07b895884a7 0x6140bf89fd0cf9 0xd0c13388dc86ab) (w 0x5463286e70a12 0xd7644c866d121e 0x4e447882dd095d 0x1ba433e42dd8846))) (q (q (w 0x2b42f686210f4a 0x205448d82f507da 0x12d416e84d71566 0x22642118139095e) (w 0x17b431a862085bb 0x205448d80ad05ea 0x12bc25a84d71566 0x2b644c84230272)) (q (w 0x17b448d82f10c41 0x108c09c84af096a 0x136c1b28090870b 0x59c633814306ba) (w 0xe142e980b316a6 0x2c003845f13c6 0x108c2598375095e 0x23c40b488990272)))))))) (q (q (q (q (q (q (q (w 0x1f3a056c2dd015a 0x5b40b887f30b1a 0x38a059c8150286 0xe7c2898485132e) (w 0x59c038808b0c82 0x319c0bd80ed0f9e 0x2cc26c84d711e2 0xdd4257800b02d2)) (q (w 0x190c09c84230966 0x22643e8891b05e2 0x2b6056834711a6 0x243c018c03112ed) (w 0x22c58140b3802a 0xd1e186836e85bb 0x59c03880150476 0x246a1aec0bd02d2))) (q (q (w 0x6f436f836f8eda 0x3a415843859132 0xb840fd82330cc2 0x5411d8a17060e) (w 0x268c22c816700e2 0xad422d899b08be 0x132419a4389817a 0x23c42e682510db2)) (q (w 0x2f43e788fd1086 0x5fc0c28815030e 0xae447e88430712 0xf2c4694251856a) (w 0xd741c282510723 0x23f442180a304de 0x22640de873908b2 0x116c4cd845f1346)))) (q (q (q (w 0x220409c80ed015a 0xb4654f82d084a3 0x268406d80cd0721 0x2b6056889904a2) (w 0x1112128c99d1101 0x20544788385824a 0x20521c8c17f030e 0x8c4788bc5070a)) (q (w 0x94415987d10722 0x238c469840301da 0x246a128c899015a 0x2b447188150542) (w 0x1b2404843859132 0xe4600580071892 0x241c28983cf172d 0x22c54d80b30af6))) (q (q (w 0x2264440800b000e 0xaba059c01500e2 0xebc0db811d0fa2 0x77208ec8810a26) (w 0x18bc157837708de 0x241c04a80e3162e 0x1cf438988c111fa 0x116c4cd848512ae)) (q (w 0x2e5a071c0bd1102 0x7145d283310a12 0x38c08e890f18ca 0x116c38987631336) (w 0x2cc460873d090a 0x1c400a839111e2 0x1c1c2817f02ce 0x234c07680ad11c6))))) (q (q (q (q (w 0x5a41aa40e384a2 0x6140458166823b 0xb5c1598bc4830b 0x20541c888f102f6) (w 0x22640de86df108e 0x2a6c3e7801502ce 0xcd2128c0ed030a 0x25bc1d643558e72)) (q (w 0x5a40bf818711e2 0x29fa128c0ad04a2 0x20544fe8385024a 0x226444080ad11c6) (w 0xe261528388870b 0x1c4c19d83fd02c1 0xf321c8c0bd0e7a 0x53c33284b50e0e))) (q (q (w 0xc4c2b382e905d6 0x312447883890722 0x90c12383850196 0x117c22c89a30476) (w 0x59c44c80710122 0x6f436f8739023a 0x1c00a82511182 0x23f442180a30016)) (q (w 0x234c07680ad11c6 0x38e05e80e31102 0x94647185e51029 0x32c04d82b306dd) (w 0x26e056889904a2 0x1c048818f1275 0x25ea0c7c9490016 0x63c478809b06ba)))) (q (q (q (w 0x116c22c89a31336 0x59c44c809108be 0x1c0de86df023a 0x23f442180a30016) (w 0x38c44080ed015a 0x19543eb88988137 0x26dc4cd807300ee 0x254242845b0af6)) (q (w 0x28c4bd8b9b120e 0x5407688fd1086 0x1f3c54d80bd1102 0x3b4071809b030a) (w 0x25bc57988f080e7 0x1cc09780ad096a 0xdd43ff88648137 0x128c0fa8c650f36))) (q (q (w 0x47c47185bd037a 0x5444c82f5015a 0x1cc09788151236 0x3dc03140738136) (w 0x38e15d82948137 0x2ccc0af83fb1781 0x25415d8b9e823b 0x1fcc0038015023a)) (q (w 0x1164366826f00e6 0x476440845f1496 0xa1c3e782171029 0x5415d80b301c6) (w 0x47444081bd0dbe 0xaba08ec0730fe6 0x63e00a82bb012a 0x1fcc40a82bb050d)))))) (q (q (q (q (q (w 0x22040de86df00e6 0x2cc10b87ce84a3 0x3343f989a101c6 0x22040de86df00e6) (w 0x94400a811d11a6 0xf5c0f989188167 0x144c3e789411486 0x174c1a180e30bda)) (q (w 0x5944d080150576 0x1b7c3c786cd031e 0x220446981bd08b2 0x36c05d80b901ee) (w 0x1cc3f9800b0166 0x1dec3e740b3815a 0x334110857f11e2 0x238c47e884311a6))) (q (q (w 0x220415d8015015a 0xb4205cc0730fe6 0x3dc0b3821702d2 0x1cc3f9812f0172) (w 0x9da05cc0151102 0x23c463380bb8fce 0x1b7c11d82430ef6 0x1c404881bd08b2)) (q (w 0x220400a82510172 0x210c051800b000e 0x238c03987f311fa 0x1ce05e80b3015a) (w 0x2262048c1c101f5 0xbc448d407380e6 0x2e605e81fe8167 0xa066c0bd0f2d)))) (q (q (q (w 0x2f43304003817a 0x47605e866281c7 0x1bfa0b2c0bd09a1 0x2f4417418f817a) (w 0x7fe05e86f683e7 0x1962128c0bd0ca9 0x2f42b74277817a 0xa5605e8aa0850f)) (q (w 0x185a168c0bd0ed5 0x2f45be4343817a 0xe1605e8ad886df 0x316a1c4c0bd0929) (w 0x2f432d4391817a 0xe8605e8482873f 0x1c1a11dc0bd0475 0x2f407543ad817a))) (q (q (w 0x77605e81dc81d7 0xcea1bec0bd06f9 0x2f4262433b817a 0xf2605e8464875f) (w 0x3d21e7c0bd096d 0x1ccc22c40bd817a 0x3d64408015012a 0x7721ebc4f7123d)) (q (w 0xa423e41dd8a3a 0xfb60d9853a8053 0x45a1fec2b3062d 0x103621f8cb3166e) (w 0x21fc44b87f51225 0xe5420c4427922a 0x1dd21cac13b011a 0xe540d183950b56))))) (q (q (q (q (w 0x107425744199472 0xcbc1a588508853 0x1b1a215c0d1016a 0x174447f44458496) (w 0x3943d6840b0e7a 0x1db43ea44498582 0xb8402882e288a3 0x1196626831488c7)) (q (w 0x85a23ec2510cb9 0xc24170448381da 0x11644cd866f17c2 0x2512245c26f08b6) (w 0x244439e448f8976 0xd8c2a54491866e 0xc5418b83d3050a 0x175a24ac6df0e72))) (q (q (w 0x263419a44998a4e 0x1bc430644a18c2a 0x170410d84948947 0x12ec25044a98b86) (w 0x7ac2b588870b2e 0x2ddc53882990bda 0x1972250c8810bc6 0x7ec2eb82510a42)) (q (w 0x12ce0cb826f03ee 0x12de3e0816b1005 0x16f40fb81fb0709 0x12f622c866f05c6) (w 0x13163ea816b1035 0x132640c816b0fa5 0x5ae3e6816b1025 0x133e0628b7108b1)))) (q (q (q (w 0x119a268c5131815 0x1cb206cc0d91966 0xc444844d5818a 0x68446a403191de) (w 0x5ec47b41a18346 0x2aec13c44ef8faa 0x276c3e445058e9e 0x714634807b0376)) (q (w 0x1cf43898b4d07f6 0x6ee0b1811f0662 0x14a63e5817b11d9 0x1a1409981bb08d5) (w 0x26d44368167002a 0x7220ddc16901f2 0x14ee0ac8af3180e 0x152414080a706dd))) (q (q (w 0xabc0cd851b18ca 0x14cc4b385310556 0x1a5c48242818382 0x270414088bd11be) (w 0x116c35c86cd155a 0x1594120822b08b2 0xcbc0c880a10756 0xcc40a382b30266)) (q (w 0x20c408d80d91966 0x4c0038bb908d6 0x6ec01f815902ce 0xb443680150a76) (w 0x3660b480f9136a 0xc2415c89010979 0xed40504147857a 0x36660380d882b3))))))) (q (q (q (q (q (q (w 0x6460b485790515 0x6ee23c86bd0439 0x5ae0b586bd096d 0x5ac0c8834b08d5) (w 0x3640dd800d15be 0x540b3811f005a 0x5ae0b480f90202 0x140c8c1331671)) (q (w 0x59c06c80390377 0x140b5843510da 0x3e40808c070a2e 0x64446c428182d2) (w 0x5ac21a828115be 0x145c080816710da 0x36407c800502d2 0x6ec46c4101980e))) (q (q (w 0x21b40b38adf01b2 0x5ae0b480f9010e 0x164c17488590439 0xfb4130820914da) (w 0xcb403783b302b2 0x236400a816907e6 0x104c5a6419188f2 0x6ec2b281908377)) (q (w 0x5ac60480270696 0x47c46c813300ea 0x21c0b3886d15be 0x36407c800502d2) (w 0xedc283416b8202 0xa2c08080f912e2 0x3660b5816901b2 0x1322080c0f70795)))) (q (q (q (w 0xf9c1f584c509be 0x134c17989ad0d46 0x340b48507096a 0x6461f3803882d7) (w 0x119c0798b0b02d5 0x320b5cb0b0ffa 0x4cc39b816d1772 0x40406c816b0276)) (q (w 0x1cdc12c802c82d7 0x47c09d81330c26 0x5ac20e810101b2 0x26e42c68a808377) (w 0x6ac0d4817102da 0x40406c8737035a 0x59c02e826484b3 0x5a412c819101e6))) (q (q (w 0x5ac20881bb14b2 0x2ad4285405d82d2 0x2aac1ba837b086a 0xfec0ce873d0e26) (w 0x59c233882b00e2 0x4409a83b9030a 0x5ec0bc8293005a 0x40406c88370346)) (q (w 0x1222008c05d02d2 0x58c39e8be90e26 0x3cc0b3893f00e2 0x267a0b5c169072a) (w 0x4d4145893f01b6 0x10a44a884da8323 0x5ac23c802d0322 0x20da008c05d0022))))) (q (q (q (q (w 0x3cc0b380831936 0x36400888d90d0a 0x4602e81690202 0x4ec0998c9b0d9d) (w 0x364080805d0022 0x2fc5dc88d88023 0x23ba02ec011027a 0x177c13f40bf90b2)) (q (w 0x20dc406826b05de 0x4f646c80f301b2 0x5ae210848908d9 0x5cc3fd880f06b9) (w 0x1c4c0b5866f0d9a 0x326c051873d08b2 0xb403c8071027a 0x5a402e818502ce))) (q (q (w 0x1a14086801101b2 0x176a02ec8d901e6 0x6fc28484b30812 0x204c5cf8a670372) (w 0x1dfc0b982eb0612 0x1c8c22c845b0d9a 0x47c35e826f0bbe 0x21642f2881280f3)) (q (w 0xcbc1d985930ffa 0x92403c899512fe 0xb400a810d0022 0x59c02f8061023e) (w 0x3cc342805d0106 0x2fa03cc16911b2 0x25fc19783b30b26 0x17c030811f002a)))) (q (q (q (w 0x1a1402e808302ce 0xbbc0b488d901e6 0x17e0868079101a 0xbbc02f85df1329) (w 0xb408f8079101a 0x3cc02e808302ce 0x5a446c810d0d0a 0xda410b883680bb)) (q (w 0x7d4062802480bf 0x1a41cb8065155e 0x364045805f0262 0x18602e80151122) (w 0x24f420985130c0d 0x3cc06382bb133a 0xcac016893f01b6 0x20da03cc8db1122))) (q (q (w 0x1e405fc369141e 0x7d426a407981b2 0xe5c0328aaf143e 0x18402f811f00d2) (w 0x4406c80790116 0x1452030c05d002a 0xaec4ce893d045e 0x24fc06d80f3018e)) (q (w 0xb406c808b00be 0x18400888db1122 0x87c035405f80ba 0x1a407980650416) (w 0x196098893f0106 0x18402f839b017e 0x17400880d902d2 0xf5c5d8405f865a)))))) (q (q (q (q (q (w 0x1af4093835c80c3 0x1b740c988270eb2 0x119c20a84131066 0x36422c86cd0cde) (w 0x24f203cc0150022 0x26a40d187590d7a 0x5403c811f025e 0x1e602e802d01b2)) (q (w 0x2fe07983d71729 0x6f42a18b5b0e31 0x165c4b986230242 0x67c0d6859105a6) (w 0x10420a843d0346 0x34408a81171772 0xe7406c8169132a 0x1e403080bf065a))) (q (q (w 0x17c02e8011017e 0x1e607980608083 0x1740088041127e 0x4403c404180be) (w 0x9bc042407980be 0x24f422c80d1022e 0x68c00a81c107ae 0x85c38289a91066)) (q (w 0x1e449f8b9b02ce 0x5a402f80410116 0x174016801101b2 0x17e09880d68083) (w 0x5a407980bf18de 0x216097868080f3 0x1164366866f06b9 0x42c41f88fb017f)))) (q (q (q (w 0x21423c40c784de 0x214206bc169104e 0xb9c00a824d119e 0x6ac0d487190b22) (w 0x3640d1819f035a 0x18208bc93f005a 0xecc06b8117010a 0x1bc1d883ab0aca)) (q (w 0x1e449f80d902d2 0x18602e80110082 0x10d422d85090ce5 0x9bc0a782e9018e) (w 0x541fd8421016a 0x5a4051812f08ce 0x24fc008839d005a 0x98c1d3845680df))) (q (q (w 0x191c58c8511109a 0x9a421584bb05e2 0x116436f86cd0556 0x1c1415981c1037a) (w 0xdb41fd811b06ca 0x2fa4233832f0692 0x64c41583d7002a 0x3640b4806f1066)) (q (w 0x24fc4b1802d0022 0x85c04c80ee80df 0x1bc413847901ae 0x1e449f80d902d2) (w 0x18402e80110082 0x104008806109c2 0x4bc05f897a80c3 0x36449f88370146))))) (q (q (q (q (w 0x22444758835005a 0x1d2037c05d00c2 0x17c15d8963133a 0x36c0798369026a) (w 0x104030889100de 0x1740088169005a 0x1860988cda8083 0x542bd822f0a51)) (q (w 0x59c038802b00df 0x1f241258837025e 0x3cc030801501b2 0x2a7a015c1690516) (w 0x2524038806f04be 0xb4164812f02ce 0x5a400a80610056 0xae14580f301b2))) (q (q (w 0x3640b4812f02ad 0xa2c07980d9054e 0x11ac1a489dc80df 0x1d4037800b12e6) (w 0xa2c07980d90056 0x11ac19889168057 0x3cc0b3807102c6 0x10403781310516)) (q (w 0xcba037c05d02d2 0x2fa42338345081a 0x1e607980d902d2 0x1e415383b50109) (w 0x3cc015806f00c2 0x5a402e80410516 0x2b9a015c01101b2 0x281a020c02b02d2)))) (q (q (q (w 0x1b2428380750fca 0x3cc5638bb880bb 0x5a4283805d0072 0x4601580110082) (w 0x2702020c24d119d 0x5b415d8815049a 0x1ff400683f1005a 0xac00880150ef6)) (q (w 0xac0b483e70076 0x252c49040118022 0x177c184899c8057 0x17633281fe8077) (w 0x682030c07515e5 0x2674149406f835a 0xee411082bb172a 0x1b7c05d407981b6))) (q (q (w 0xdac23540bb837a 0xacc5c4862b0242 0x2fc3b68850817f 0x54008824d0e32) (w 0x6b40de86df0346 0x214205fc1ab0352 0x1e400880bf0552 0x68c4138823002a)) (q (w 0xee203cc1930dba 0x11aa05fc0db0232 0xacc5c4862b170e 0x2e7c4588962818f) (w 0x1b3455680bf018e 0x6ac0e0845908b6 0x57c38281ad0352 0x20dc41381a300f2))))))))) (q (q (q (q (q (q (q (q (w 0x197203cc0151046 0x231c48182f70246 0xbc417682d9048e 0x9a40cc86430646) (w 0x70400882ab04da 0x149429840bf8672 0xbc43158920818f 0x31c28e8543097a)) (q (w 0xaf415c845b155a 0x4c0e080bf0566 0x3e40b3811f10da 0x5403c80870302) (w 0x21e402b8886817f 0x4cc00880bf10ee 0x21c0c080f902ce 0xdd408340bf80f2))) (q (q (w 0xfec19883c50a66 0x1cc407c8b4d08d6 0x31e22d8aad0e7a 0x23b446f80571219) (w 0x59c0998011180e 0x2fc07c80870302 0x31c29c40bf80f2 0xcbc0ac824107d2)) (q (w 0x47c099888f0826 0x3e4043818102ce 0x5443788950382 0x78a013c34b004e) (w 0xcc4013894f0a12 0x301c44a81c108d6 0x9e00a886f01f2 0xcc42568b390869)))) (q (q (q (w 0x704013846b0a2e 0x2fc4378c07112a 0x3e443681670266 0x540c08079010e) (w 0x17641748c1e804f 0x40400a801100e6 0x2d420a812f0302 0x119c01384150aca)) (q (w 0xa62013c02701ee 0x1e65d3862b03da 0x28412e85c70531 0x207406740b580f2) (w 0x2fe013893f01e6 0x4425a899d17f9 0x24fc079881d01b6 0x17a05fc0bf004e))) (q (q (w 0x17e0c0814b087e 0x10ec05f841d0051 0x3cc005800f00be 0x10a2014c027127e) (w 0x804032879f09b6 0x17e0c081310016 0x604113806b0601 0x52c0a880d30106)) (q (w 0xf8c303805f017e 0x60401483ef0aca 0x24fc07980690262 0x140c080b5004e) (w 0x24fc07980690106 0xba40604029804e 0x1a400a801118da 0x3cc0c0800b0262))))) (q (q (q (q (w 0x984023405f927e 0x89c05040478362 0x11c636805f00f2 0x4c403480f30052) (w 0x140058083127e 0x116a013c181004e 0x1092014c2b713f6 0x11e00881691966)) (q (w 0x1cf44c98c5706b1 0x13e4167837c80bf 0x1cf4398805f08ea 0x21fc47d883f117e) (w 0x4404f8897002a 0xd4c431405f91c2 0x257c28a805f00cb 0x14140438013000a))) (q (q (w 0x444948133023e 0xfc0b9881302d2 0x13dc10e80f103ae 0x16002806480d7) (w 0x177c3668309173d 0x19648281c108b2 0x22fc01d80e70675 0x1ac2018065000a)) (q (w 0x24a408f813311c2 0x21fc47d883f010e 0x5cc4098897002a 0x4404f821d03ae) (w 0xb8201dc4f702d2 0x19741df81f70546 0xad4184823b0246 0x19635c830d0572)))) (q (q (q (w 0x6fc18882430709 0x102c15782db0372 0x117c4d1812700ca 0x116436681bd0dbe) (w 0xabc0df805e80d7 0x1b3422f89a300ca 0x5444b88bf08b2 0x17e41f88fb10fe)) (q (w 0x9b407583090559 0x1ac02f807990ea 0x20fc45f84590d9a 0x225c00a887f11f6) (w 0x204c49f80db0092 0x4404f81d702e6 0x27a02fc8e109ee 0x1164366801100f2))) (q (q (w 0x9e41488c9080d7 0x3444b140799686 0x17b43108914810f 0x199a05ac2e9096a) (w 0x100c137899d03d2 0x62c64880b50ba6 0x3c22f89e3010e 0x225c43f88e100be)) (q (w 0x1a403c893f01b6 0x27c01d87590262 0x75c0b988130022 0x89a007c4f7043a) (w 0x10c050856504c2 0x1acc489404389b6 0x43c1c3832f08ee 0x12c40c583fb071e)))))) (q (q (q (q (q (w 0x2a4c49f80db095e 0x1cf45b4813100d2 0x204c01d8759001e 0x27c10e81d702e6) (w 0x17e00884f702d2 0x43c35981e11225 0x12d426d80431922 0x24fc0078a9300be)) (q (w 0x1d6409880690106 0x75c0b988130076 0x5a4008809f043a 0x3b4358400f89ee) (w 0x75c0b98813001e 0x3e0b484f7043a 0x131c01dc3ad0431 0x17fc141840a8087))) (q (q (w 0x1b9a02fc18f0f12 0x27d2028c05100a6 0x63c3a340538246 0x20e178869a80f3) (w 0x1b6c158826708d1 0xbb418a40878382 0x2d620b85768143 0x2244447848f113d)) (q (w 0x31e1838202817f 0x6f436f82a90eda 0x13f4069c45f1346 0x3ae09f862881b3) (w 0x7a077c32906ad 0x90c129401f8d3a 0x143c08e874881ef 0x40630d890081f3)))) (q (q (q (w 0x225a083c2fb0945 0x29fa087c891130a 0x45e442892105e2 0x231443987f5118d) (w 0xfe444f41199116 0x19ea090c89d0e42 0xaa2097c8911912 0x170a07bc45901ee)) (q (w 0x131c19a4131892a 0x19941d08218827b 0x137a09fc13d0586 0x227c40187fd0996) (w 0x53e07186aa8297 0x1e3c24382f9020d 0x20940de81210c86 0x227444f85ef0e42))) (q (q (w 0x2eb4089837a820f 0x2843b781308227 0x129432240a18dbe 0x54628984d30f66) (w 0x18ec20b889b0401 0x136c20c41578a26 0x21bc08384e482b3 0x147c08141079122)) (q (w 0x120410c41038a3a 0x57e09e8c3f03fe 0x58e0ca87251085 0xaa0b5c4fd118d) (w 0x54a0c0c7d1057a 0x12d440b40d181a2 0x147c30f41539512 0x263c30e418b8a42))))) (q (q (q (q (w 0x11ec25c4191853e 0xc5a0c9c011013e 0x15c44f419f84ae 0xae40cf41a1911e) (w 0x92c2b287c6833f 0x1c444c184ae8353 0x6ee1598a70835b 0x1ecc25841d78eda)) (q (w 0xeb41a8890283c7 0x6f43cd86df079a 0x7b647c803a83d3 0x7fe31584e9147d) (w 0x1c3a101c1451219 0x82e0de876f0952 0x110421787790345 0x10443728467169a))) (q (q (w 0x68c50586388347 0x20fc279884e8347 0x219a10ec1970336 0x886233846b0822) (w 0x239a113c6030c4d 0x9262eb88e90bde 0x94e43c810910fd 0x95e388898312b9)) (q (w 0xc64bb800f0061 0x246c20184c3094d 0x1f8212cc8e3102a 0x3c47742618892) (w 0x55c39a832e801f 0x66c07c42658a26 0x9ae16085ea81f3 0x225444785711115)))) (q (q (q (w 0x1f8407d889c84ff 0x16043e042818382 0x19d2148c8951116 0x315213bc08104ee) (w 0x29a201bc0e9006e 0x100c58c429f8116 0x259c10a8028854f 0x4bc44f40938126)) (q (w 0x7d40c8412f911e 0x22542218c8305ca 0x40c1d2419191be 0x11d42378a89066e) (w 0x4ec1cc853c842b 0x315412442ad8016 0x10bc233424984de 0x21c31e42b7883e))) (q (q (w 0x21ac43a80f901d2 0x15d40e083370db6 0x116c55684590d9a 0xb062658864810f) (w 0x1882161c50d0bb5 0x1e6c26582f508ba 0x9ac44e42c9837a 0x1374474426b8fc2)) (q (w 0x13d43e342cf8ff2 0x1832169c7d50f6e 0x9bc2f78b9f0932 0x1f84072827e85b7) (w 0x222c2a28b1685cb 0xb9e44c8895113a 0x24a174c0e901f1 0x226444e81c30a8a))))))) (q (q (q (q (q (q (w 0x116435c8893104a 0x24e0e081bd0ede 0xcdc07380e903a9 0x223c445827f038e) (w 0x1cf43988b690e26 0x31ec130889c8387 0xa9402a4261813e 0x14343a380cd07f2)) (q (w 0x17bc26684c10b66 0x226444f889d111e 0x27a02ac73d16d2 0x23432b42f58022) (w 0x1b6c43582e8811b 0xc06150881085d3 0xc462848c550a25 0x10d45cb80ef0739))) (q (q (w 0x18645ac80fa81df 0x22743f089a504d6 0x9ae25982e081f7 0x174a18ac0e708f9) (w 0x99c2f6838707f6 0x2344218894101ca 0x2da40de878f013e 0x141a18bc7f10e7a)) (q (w 0xe440d3407580ea 0x225417e88988657 0x173c00a43399122 0x226419c82f50677) (w 0x8e219cc721113a 0xa435c81f7048a 0xa60e0854508b2 0x1bec2ff84330801)))) (q (q (q (w 0x91634a86910f0e 0x98c41d82ed05d6 0x11dc17e85510aa6 0x4cc02343458a3a) (w 0x99c01f89290ba6 0x1f3c665871901b6 0xd14039814301ea 0x2da436f86cd0bda)) (q (w 0x6f422c86010896 0x5ec0b483bb0e7a 0x5e409a82f508ee 0x54c10a809e807f) (w 0x2a7421c8388808f 0x98c1a282ed1366 0xba20a9c4770aa2 0x25446080f510ea))) (q (q (w 0x1b345568153120e 0x112c5b486df0ede 0x6f422c845b0c02 0x11dc15e83390e7a) (w 0x21d407c86da82a7 0x116422d86cd155a 0x173c05980c081f3 0x12f2059c0150672)) (q (w 0x2e040748929023e 0x2a7c123807301ea 0xfc178851104c6 0x11dc09a80c90c36) (w 0xaf417a816902f2 0x1e3c36f8011011a 0xa201fc015037a 0x23b447880c5173e))))) (q (q (q (q (w 0x5401f883511d6 0xbd42ba84590d9a 0xa60598339057a 0x38a01fc13305b9) (w 0x21d4435821581d2 0x25446080f5034e 0x90c1238843120e 0xbc428885fb04c6)) (q (w 0x112c30d801502a6 0xbd42ba84770192 0x1b7c19c80b3057a 0x116436681bd0f1e) (w 0x17ec05e40298052 0x64c55182f10bf2 0x23c449a88f70f0a 0x1e6c014883511d6))) (q (q (w 0x6f436f876f0f1e 0x52014c0b30672 0x2ce490891909fa 0x1d140fd801304a1) (w 0x120c43a8725077e 0x5404581c104c6 0x242c480884b011a 0x3d643a8064817b)) (q (w 0x231400a81c104c6 0x21a40b98819017a 0x22d4059801105ea 0x1b7c35c86cd0cde) (w 0x242c0de845905e2 0x212c48089191242 0xa6014889d11ea 0x2ce1c58995145d)))) (q (q (q (w 0x298a05ec321013d 0xf8c3ea41538a1e 0xb7615e860f0327 0x183c174c3e30f81) (w 0xa400a82dd013a 0x9c64442dd857a 0x15343e086010643 0x1ff40af875304aa)) (q (w 0x13940de86430e72 0x224c44a889f1116 0xe120afc2bd104a 0xabc35d809f01d2) (w 0x1f5443581c1004e 0xbc408c8903121a 0x91c36f86cd0ffa 0x6f422c86430486))) (q (q (w 0x57c00a860f09ca 0x23da0afc2dd057a 0xaf40af8891013a 0x59c03882f6813b) (w 0x12f20afc11f05be 0x3a40af802505b2 0x153435d82af01b6 0x70422c86010d9a)) (q (w 0x5a444f8903121a 0x270212ac2bd05ea 0x29c32f82fb0486 0x15342fd86bb055e) (w 0x18041fc844b0d9a 0x224c44a81c108b2 0x12f216ec2bd104a 0x36c07482df82be)))))) (q (q (q (q (q (w 0x1b340e086bb055e 0xaf44e0824708b2 0x1be449283668673 0x20ec3788a1706c2) (w 0x17e42fd82430672 0x112c4e08b690a3a 0x11dc39e860107f2 0xb741a2c2f1057a)) (q (w 0x11dc0b485b904aa 0xa404e801505ea 0xbc419c80148693 0x224447588ed11ee) (w 0x2740b482f50692 0x840e288c4813b 0x8d406d85b5030a 0xac4231811f014a))) (q (q (w 0x143c13785df028a 0x1a6434887570ab6 0xae415a83bf0486 0x212c32182a9130e) (w 0x6f436f82f11202 0x116433786cd0d72 0x116c556873d0e26 0x3a412382de8043)) (q (w 0xabc4e082ab01b6 0x1d120e2c4590d9a 0x23424182770026 0x1cb4462807103f6) (w 0x71418680650af6 0x5cc0bd88751032 0x5a400882f510d2 0x1b3433788b50042)))) (q (q (q (w 0x300c0de84590dbe 0x248448582f1002a 0x227447a884b1202 0x15d401485b9013a) (w 0xa618d82aa8043 0x1e4204ec3f10f81 0xaf4307809d0eda 0x1b7c00a833b063a)) (q (w 0x70a11ac021037a 0x75447441c3904a 0x14ac07380e9118e 0x2f845cf82db0336) (w 0x6f43c781c30492 0x1cc438984590d9a 0x66e22d877f0e7a 0x2e7c12485270c01))) (q (q (w 0x1dfc2ea81c30336 0x66e22c845b0d9a 0x70e44f85ef12c9 0x7042278a4f1219) (w 0x70c5cf826f17c2 0x1b340de878f0192 0x32622d877f08b2 0x24c4e082d90471)) (q (w 0x70415586b9153e 0x2302049c4590d9a 0x7ec16c80f904c6 0xf84173815f004a) (w 0xabc06d80e90126 0x5a401081c10556 0x116436681bd0dbe 0xaf4064845b155a))))) (q (q (q (q (w 0x8d417a80150aea 0x241c464890c8127 0x1b7c15e8093112a 0x66a049c015037a) (w 0x2e7c3f080e107be 0xaf404980110042 0x116436680910382 0x32611a82f5002a)) (q (w 0x66e01083df0125 0xa043f687fd0671 0x1b3404880e1135e 0x31fc18741c388b2) (w 0x11c423d844f1332 0xb74445888f031a 0x3a4449889f0fc2 0x3e445d833883ab))) (q (q (w 0x57c01281fb05b2 0x3240cd81c303aa 0x66405380db01d2 0x1cc404882ab055e) (w 0x70422c873d0d9a 0xbd40b480210aea 0xaf40498015046a 0x92c1f887ca804b)) (q (w 0x243417889c10123 0x5415e8025112a 0x143a012c0210126 0x741588a6304de) (w 0x21d434c825101d2 0x8f40fd82f5077e 0x93439284fd04c6 0x248417880151806)))) (q (q (q (w 0x1b7c35c86cd155a 0x15d40de845908b6 0x242c480884b113a 0x261a049c0251232) (w 0xdca064c2f107e2 0x1940c688c507c2 0xbd40e2887514a6 0x248417880c902d2)) (q (w 0x116436f86cd0cde 0x227400a8c03037a 0x9448589011096 0x28fa010c0210126) (w 0x9631586270e7e 0x21d40cb80e906dd 0x24e0e089670562 0x13410940f985b2))) (q (q (w 0x209444a857b12ce 0x24c41d833e82bf 0xa140af826f05da 0x9342ec819f1262) (w 0x1b3435c81bd0dbe 0x66e22d877f08b2 0x70e290851b0bad 0x84e43a80e904a1)) (q (w 0x84410280a7029d 0xabc0268019032e 0x15ec4b38b9f0556 0x6e419f414f8382) (w 0x9bc1768b9f05d6 0x98c0a788951076 0x7040a44205849a 0x9340a782628293)))))))) (q (q (q (q (q (w 0x3d607a8b9e829f 0x13443a817b04ed 0x222c45c8829067a 0x1b6c531857b12ce) (w 0x116436686b90382 0x84617a845b155a 0x17640cf82b502bd 0x224c44c8709049a)) (q (w 0x116435c81bd0dbe 0xac400c825082bf 0x19740e0857b10ea 0xb840cb81f7067e) (w 0xc2415c82b508c6 0x70c17a824d040a 0x150c36b401984de 0xcc41fd85310c7e))) (q (q (w 0xac406d846b08ce 0x116c55684590d9a 0x5661c98158840b 0x66c0e08205013d) (w 0x24c427e82b3121a 0x116c3bf81c30c22 0x47c0c2419b84de 0x177c3f980db030b)) (q (w 0xbc404182b109fe 0x9bc0cd891b012a 0x1164366857502be 0x12ec09642358042) (w 0x16a405286470582 0x90c12382b50d06 0xac409e886b0bbe 0xbc4154876d077e)))) (q (q (q (w 0x210c48380951182 0x70c11a819b1236 0x1e6c35c86cd0efe 0x116c13786df0e72) (w 0x23340af81bd08b2 0x8d60108575002a 0x23441380f107b1 0x1d2c2a382948473)) (q (w 0x8e44458b171366 0xad42bd80710906 0x9343e082b30572 0x43444c817b029e) (w 0x224444a889f08f2 0x440b48575104a 0x1ce436f823505ea 0x1b3435c81bd0ede))) (q (q (w 0x5422d8aad08b2 0x1b7c00c891a8493 0x19bc36686b9037a 0x6622d877f08b2) (w 0xbd406d80e706b9 0xb0a160c66f0d9a 0x19741288749080e 0x7040df82c38cca)) (q (w 0x102c15882b9056a 0x65c0fb811f0582 0xbc40a285df08c6 0x92413781c30032) (w 0x116c366866f0efe 0x8d417a801508b2 0x8d601086110aea 0x92628387dd12f9))))) (q (q (q (q (w 0x61c3fe869b0019 0xb02006c2490306 0x60c3644249823e 0x3a4231825085b7) (w 0xb7e1df82b110ea 0x25404f82f10eda 0x66c006891b1086 0x1b3435c81bd0dbe)) (q (w 0x9bc0e184590cde 0x15d422d877f02be 0x360108015046a 0x168c2fa854700b9) (w 0x187431085c30b4a 0xad43f08af3096a 0x93415d83090572 0x225444f8899029e))) (q (q (w 0x1dbc36f88251126 0x1b3435c81bd0f36 0x114c516405d88b2 0x69c3f7839115e6) (w 0xae415a81c1037e 0xb0420582b10576 0x177c0cb81f7023e 0x70c00c82f1028a)) (q (w 0x1dfc006805d04de 0x5422c845b0d9a 0x843088575046a 0x231c0238648801b) (w 0x15d447b890d1236 0x1c4c0de876f0e72 0x2e8200cc4930e7a 0x16fc531857b0662)))) (q (q (q (w 0x11e22d8aad121a 0x1f3c5318331053d 0x11c27e885f120e 0x1b7c53583930a12) (w 0x57c22d8aad037a 0x256202ec575002a 0x1fcc043809f01e6 0x13f404189071182)) (q (w 0x57c006805d0032 0x11a00cc575002a 0x143c04f80db0166 0xb6434c80930562) (w 0x67c1df82b50ff2 0x1c94498867f0bb2 0x243448d85bf0382 0x1b7c2ba884f1206))) (w 0x116436686b9037a 0xbb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805962143481282566),(2,70730683825116388485349511),(4,98967590600871),(6,1080993118621163575),(7,128657893703713),(8,1761313),(10,46),(11,3033037474735649379896063207712596204756017166),(12,72544220182543468266446880),(15,421967084667289578646179748031015021772834),(16,136355214311479),(17,136904298660000),(18,916150893189923075179802419250),(19,123159732002961),(20,93700089475438910080737318),(21,136355146301553),(22,442401),(23,1058472920454586482),(24,747786514153224225637118779406),(26,1080993118353580239),(27,4125794409231288888138392282597397246993645578),(28,85772108693537),(29,123323420558933362234458144),(30,123159598186640),(31,1058466322848129169),(32,4612194984013112729647),(33,1010265462141132823407740248096),(34,15100780598),(35,594280739729472214945906483247),(40,58830448975883),(41,247611886060695529794364915727),(42,41210936187413886117828652423627358263),(43,68725987041312),(44,132506923581645),(45,12415533088),(46,39881606809319318887409796002624167968),(47,20605407258870378477400997210175758358),(48,8302016736099390660722),(49,1058472920454709362),(50,589421233734336549391709442841101262397458),(51,123709756661920),(53,247605841542268906194375720979),(55,1116972981198831730),(57,16107331696),(58,8302016736099390718066),(60,1598832848935682120),(65,562982392705581081),(66,8117288054694513631372),(67,581866276650408881920485548079),(70,1058472370632253579),(72,8892366595144202723375),(74,1080990361922691111),(75,85772107989025),(77,1058472920454684786),(78,132506251116560),(79,1753174),(80,8356649896469834682718156923093024),(86,131956093378672),(88,136905574072434),(90,1121520566727778418),(91,120410952581174),(92,264949393471234821048244518918),(93,2028481148238027729894941034545177),(94,1585384724699553824),(95,554663028300166861997882998806),(96,1117024653010133024),(97,111230030895666729744859183),(98,1035951066040360999),(99,6368961373795883984928796530057262),(100,792356587435803505111870070816),(102,14942407690241203429452),(103,458806),(104,66498779238543056822280332),(105,309519770349819125342000234528),(106,1062978718233100426),(107,554663634312837386727342948385),(108,309519770608100586511955058720),(110,111829918476946136319320103),(111,644071375254192175),(112,132506252435609),(113,1823976541990764550),(117,7708172341678216737237175869120541),(119,581901642269121697734481494150),(122,39555389699232974194579930563875319930081308327969),(123,2535583481010775235092725908193312),(124,28319961776024174450385405958832147912972092923944),(125,7627032855660800925121601107083319),(127,9187559539076595622088),(128,206724829847640),(129,202317723639905),(130,12617969311017995788295),(131,614085963796077076958104993824),(132,1058472921126355058),(133,481918149437308975),(134,123155771768865),(135,856725237610634951045295849498),(136,1121528813870399661),(137,581898317464849825274986209434),(139,11585672236975601967130),(140,1441288234025467936),(142,1841990940500246534),(144,136347160084538),(145,14351922699557398528015),(148,4243160996958571937803),(151,106394622720074104971935776),(152,68462706006797076615730122034721865760),(154,123155503128600),(155,986399382491603083),(158,1585335794821341216),(159,58488567363354081277899218575065088025),(160,136349642883104),(161,1080987066341130273),(162,68723436568618),(163,614036093244564480353424850950),(164,468430992672481327),(165,702628070041591866),(168,41210936229538910693161489344259833970),(169,886472062269703258505560383535),(170,66498779238544706291048588),(171,1058472920723660914),(172,8670956116774759932038),(173,109407246106646),(174,1121528813870399654),(175,72544035156565106905964576),(176,6774572423133787505700802631188494),(177,1360219032015683619),(178,307039356319764441765379637276),(181,7600567508011141423136),(183,11585118260682304167978),(187,1855515485828022301),(192,1117024664687157303),(194,932329245572735003),(197,208915598712892),(198,132506251927705),(199,1824012830304206920),(200,63145348291003744990502837608382251100),(201,132505043697680),(205,5050889478488123965984566084493344),(206,91819019944070),(207,1441214006856851488),(208,119853277462560),(209,75264155689210246304727155),(210,129207382007947),(211,14905419600110310195234),(212,8892312544801043390511),(213,95117554827398),(214,9187564043225844105331),(218,194621209362531),(221,136905372786745),(222,413),(225,203417369485362),(226,26586649251501797787657512950042058790),(227,4243215057748501389391),(228,8486515705333017067720),(230,11275657350),(231,9187311809207695777850),(232,981863890114265121),(234,2121154187180018881967853449273081540256383804014732697618),(235,96723253133213553511587872),(238,4132543599405718667321),(239,123709756276881),(240,66526963794007),(241,8855495625552529277082),(244,1010234331268224044283038490656),(246,1010265466014958086085598085152),(247,9150666051479267647654),(248,136355549880457),(249,1747451636638908488),(255,75264524637600319750635704),(256,1058472920119132274),(257,1035883993348063274),(258,616559126115843452928707149862),(259,1540279456911474758),(260,11544125578),(261,36271944012020025127092256),(264,554659401080031178744746336289),(265,7890624884941170270823672992423946),(266,122406949217166702147682314),(267,707147614735442062),(268,193520556769312),(270,15704399907),(272,1040451924875903126),(273,9150643533478043730034),(274,1058470170803470504),(275,136903493353586),(277,129206173704365),(278,1121528813870096557),(279,15503909071),(280,96722773211589328304013344),(284,39050737860291649165177134168079999034),(285,8782530964222715566986650928168974),(290,255926110645628518909796914346370866223997352501641250),(292,8782568114815531384915487118024727),(295,3991996744684384869592982791661288652735299618),(296,1751918947952836614),(297,8523377609451856724022),(298,69517809965355394629230625),(299,75264524660127114852950131),(300,594277111070053655774618935346),(303,16174973135),(304,9150548914450796593207),(305,1441214007192518703),(306,8892389116448727433330),(309,33800726736819472334964161045312848277314386149382),(313,282280554095039643588122443794),(314,9003029041347177382002),(315,23575307942155871548686342),(316,12081062034),(317,12987052816778924843040),(318,17377065107396725235215872413134773559489896203139951542550534),(319,846820508149536170096906944534),(320,767597783366025994448260227119),(323,36272091640008665385730100),(325,123155504037921),(326,9187564045424867795058),(327,12323352861934378106927),(328,569514683064156327674986815535),(329,124259512541298),(330,309519165997517732022256468002),(331,815239503753166984),(332,136904768290968),(333,7584153648),(334,9150566931048664883227),(336,563012631691485213),(339,4612203985716957077578),(340,68723436552224),(342,1058466323317743731),(347,120960977658003),(352,8782664678673580119171776286826519),(353,33798507800422718754171393896098305341902251180038),(355,25841274978329),(356,9187307279764779655197),(357,544988884380098577),(359,846816878936737813310948958263),(360,33853944816845430664527916),(361,7708172398803540567055427149717520),(362,33798608172834084806772845579677294219875745857570),(363,1441182670238515217),(365,15101190301),(366,69517846858843542249725999),(367,28685426659202458371493434346725726504663029956642),(370,6937153602761000472082443011571767),(372,132505043157008),(377,132506252435616),(378,704545),(379,463901001343385614),(382,4464621029226963460152),(383,2515266397298923014271456770277404),(384,69518990575004807355654203),(385,75264524642109967228846195),(386,53330005327897),(391,1558296054712647754),(392,916146661986501892092209881143),(393,175925887434784),(394,16617114653136088087164933247317655558),(395,579420621525262547955529220151),(396,213862662881379),(398,1441288236307447840),(399,1612415116274950179),(400,9150593953197862887482),(401,3758489632),(403,2028456387322359838346022978994186),(405,2028466283285891480484579008274438),(410,193520556802080),(412,3245485149207303925595685842772015),(416,98531328466168114862940166),(417,14942425704640249831496),(418,38218550373874499573148265308091768879),(419,777520040665255825968759955489),(423,6369444173129812637842476311650351),(424,114859759901061978576609312),(426,226505905635360),(428,193520556802136),(429,12618036865013211848726),(430,4828538781645441308013817529345676446766735378),(431,1121528814138876018),(434,7416298266895443984529),(435,846853145309220565352855535686),(440,1035951070067343393),(445,986399382491603098),(448,1540279456911376406),(449,2211005499581924213504224828604426),(450,247605841542286926641138581510),(456,14942272559708702466054),(458,14698537099),(463,17530678889124769464139782),(468,15200626076826045120544),(470,15052993577442018517068),(471,309515236545922659105659748386),(479,7870322672225898957079418149060642),(480,183623744045126),(481,183623744045070),(483,1504245711217672206),(484,52174227224088951577941800193437548550),(487,14315123814493904920648),(489,1585329197751664672),(491,83569394016289),(499,15101231249),(508,563016481593032760),(510,175934275977248),(511,2332724718724998253256490438705158),(517,30790016974870),(519,846853145309220564801958363154),(523,120410819158130),(525,117112149532786),(526,120410953375858),(529,120410684416114),(531,1441288235904745504),(538,129207784521866),(539,931043344219167655751412285492),(546,1360130521329647633),(547,9003002017000365203609),(549,66528238829624),(552,11806564757959805763600),(553,75264118786715999410110511),(554,11142315338119445266446),(556,432),(557,420),(559,416),(560,70730462468694406227099762),(561,1414163272303001611),(562,34758831188952051725107226),(569,1058473471284396146),(572,123155503333409),(574,247603725516224686323537100806),(577,707149264002883726),(578,424),(580,183631797149710),(581,4243016879570600337430),(582,32438948806682),(584,463918595677175822),(589,4694475664285441633123424192337446827991564322),(590,616566985867709923647262515232),(591,9187537018878160076914),(592,5050891965550729456698782957092896),(601,503637012683250568798615480422418822086662),(606,247606143921333798935885725702),(607,14020088512500852293692),(615,69521499201562003577888790),(616,1058473471284412530),(621,121510733349021),(625,32989308665882),(626,66524144861216),(627,66526963761184),(628,1121528812528042168),(629,563013731606028348),(630,100949106403997718168330257),(631,123154967003169),(632,481941791085092943),(634,940939013525403961419945697309),(637,68727060914224),(638,563012079788089376),(639,131951059501088),(640,53332421115933),(641,8707921672962785788108),(646,194620672491619),(647,194621209395299),(648,1441220604195176496),(649,129208120270962),(650,15705358563),(651,15436898419),(652,15705333875),(660,1035951069262037025),(662,11142887389280432676878),(663,1117015867520909405),(666,1441218405239021600),(679,123709823869130),(682,123159933321309),(683,13282160193960348811304),(684,13282196222757367775272),(688,12765664863547799822362),(690,16174973073),(692,1121528814071316649),(693,1121528814205984944),(694,1121525515402666098),(699,1121520566325100658),(700,123708481208477),(701,463901001410535438),(702,32342566095827116572925966),(710,123709756219537),(720,11585257898659300130863),(724,277331515939561726010775109666),(728,1058470171004977307),(734,32989308600346),(735,131949717233711),(736,202317723697200),(737,202317723664432),(740,134155586650226),(741,2089335806503787954654319904735238),(743,544997681010171936),(746,1666451723256750181),(748,62126433886240),(751,517946946456313882),(754,6510305309),(755,134704402956403),(756,1693419988130136120),(766,20771621605576233810990787261303758882),(767,13724936101522781667380),(768,66527433523256),(769,136905641074802),(771,1035946125889749192),(774,1693419988130267192),(775,30789479956497),(778,1711436585663037532),(784,1711436585662906428),(786,1121530463808970936),(790,487304290122605574901487157182466651111458),(801,4026990624),(802,9150643533480191475826),(803,68726725247035),(806,1441218403963764753),(807,277330306866150144393750110242),(809,1058473471284658290),(814,14315123789751604543522),(815,2312442300355490579888528234397714),(818,15089887040847405711394),(820,925745),(823,3547451),(824,132506251952285),(827,3318031),(831,11806425144171730042905),(833,3186971),(834,123155772473377),(836,3318043),(837,3350811),(838,37783396502000237560561704),(841,14647165183078376472610),(844,3187043),(845,32989040082969),(848,16711065657),(851,3186987),(852,9187564045425672847533),(854,3350827),(855,109411771653779054783848495),(857,16711753912),(858,1058466322848489614),(860,3547439),(861,1396182408629731366),(862,4243233054552609906714),(864,3252585),(866,563012083009683516),(869,2810167),(870,3547447),(874,1085453832127946897),(876,6510280736),(877,108202661326189092844003375),(881,517964540790104090),(883,58830449360938),(884,3547457),(885,2312442300355490579888528234397719),(887,136904701190297),(888,277330306866150144393750085666),(890,9187564043225575850098),(892,3318099),(896,1121523315976560841),(897,1058470171139219594),(901,136905372541043),(902,68725986557981),(903,4026925088),(904,1121528813870358643),(905,3514703),(906,129758143275051),(907,465522895143708307142464802077541291606022),(908,1080944184179867760),(909,1035946126091075698),(912,16643473465),(913,517946396431958042),(914,1360149213027319846),(917,37783174879837282938126358),(918,26391433527334),(920,3514715),(922,1085496717980950733),(925,1657393389933256751),(926,428),(928,1117015867252506713),(933,1585335794821423189),(934,1121528813869736050),(936,202317723664431),(943,981868841540862042),(944,3416427),(950,1441220604195176480),(953,1950089428668399638),(955,563003285842886688),(957,15100780689),(959,3449203),(968,132506251657232),(976,72544220164525770350887084),(981,12322888965331752706122),(989,86322065752118),(1005,120410953269362),(1006,16711753843),(1018,11806479223651947700256),(1022,1278013),(1038,16644243513),(1041,80273610948662),(1043,80273610948666),(1048,689133216293068935),(1054,11585118278274758623261),(1056,15089999657227509891106),(1062,481935743771099215),(1064,80273610948732),(1068,481918149437284378),(1069,11806461172968749006865),(1071,11806479189566281744401),(1072,50031738830877),(1076,1117015862554853409),(1077,3800385095994014294027),(1082,11437373171306787553299),(1089,9187564043223227007144),(1094,1008923972396064826),(1114,96723215838844014482128951),(1121,136904768725107),(1125,1441182120080048145),(1126,1080987062314065952),(1127,4612167936026800947247),(1134,1080925487179907114),(1138,1053968764360220730),(1145,66526963752992),(1156,91277847448039477437923375),(1170,563016480385097815),(1171,1504255607157899334),(1172,720660613043462279),(1174,1058466322848080019),(1176,62126165450784),(1177,69823804979423094368157810),(1178,9150621011627119288416),(1180,136903627808882),(1181,1013429777154179228),(1183,86321730297995),(1190,1085493969134739570),(1193,121510330515570),(1194,3383611),(1195,3481959),(1199,8338910223695174844530),(1200,3383667),(1201,14228775057),(1203,11142297321521979711530),(1204,2515288693821595256373964144181282),(1206,1441214006924009504),(1210,8670956116770867437683),(1211,11142315338119512449038),(1217,1121528813870276723),(1219,11807033179050565034016),(1220,1121528813870391410),(1225,3514721),(1227,3481935),(1235,1013429776415981724),(1237,136354542657593),(1238,123709890977999),(1239,15101288605),(1240,15101231311),(1241,202317723697199),(1248,4026990640),(1249,13355929156955920621615),(1252,3383607),(1259,3088727),(1260,1441220608355901472),(1261,981863890114289680),(1263,1117015867252219958),(1266,136354475016249),(1268,15053101674829869383732),(1273,297137346941367964621597106216),(1274,14315123789751940145186),(1290,136355549880488),(1291,14905419600110645796898),(1292,16108069036),(1294,94905289007702009469853725),(1296,120410080493651),(1299,16644513965),(1302,1035947767102824487),(1307,616564261504849560192244039702),(1315,78620316352528),(1321,136349642858551),(1322,8043708243427744768027),(1324,123709756276893),(1325,6789217058629136621704),(1328,84122774093878),(1329,13208332681418425950255),(1331,129207784136843),(1333,129207784661199),(1335,1441220604195110944),(1336,136905372786872),(1348,12987016787981905813536),(1358,508960090381549647),(1359,131951059410991),(1365,1504255607157899278),(1366,3449191),(1370,127008761258150),(1376,14228750535),(1386,16711614569),(1392,16175079636),(1395,15101173920),(1401,15101296793),(1419,108202698242195238399959087),(1420,563003285842837578),(1422,15503794342),(1434,1008919579853389968),(1460,3514711),(1463,136904701657257),(1465,129758144512172),(1467,136905574195431),(1471,114852565094406981922807837),(1483,127008761233542),(1486,16175079625),(1487,11437499272096421175334),(1489,1085496717511073962),(1496,981868288160776225),(1500,14430126233),(1508,124806650757288),(1520,11437499272096421175318),(1521,13872496536165609562167),(1529,1035941169227751463),(1533,128646484713515),(1541,127558852821160),(1548,1121528814004502732),(1557,11806970107764993884208),(1566,747805852612901954708832616486),(1567,12987052816778052313120),(1572,123705595469969),(1573,224307486441571),(1578,111829881506892948957519927),(1582,1117021358501781547),(1586,1080992560945946667),(1593,128651182333995),(1596,963853889651286074),(1599,981870489063104570),(1601,8486484144393913065499),(1603,9150666047630171045977),(1604,1117015867252219962),(1610,8486430074260350001227),(1623,8486488680436583743688),(1661,1121528814071767266)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2398193 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17427e805711c5 0x27c01389da80bb 0x21c544881b00f6 0x231c47485e50af6) (w 0x1ce4486891b0b7e 0x16a43234093837a 0x91c15a813d0976 0x1db442188e30486)) (q (w 0x17404984fd0552 0x1b7c39c815f0032 0x15d400a88cd037a 0x16343f94019801a) (w 0x1ff42ec84ff0d36 0x17600c8015135e 0xb6c3fe83e109fd 0x27c03087f88127))) (q (q (w 0x246c46380870cfe 0x540de86df121a 0x2ce624881480c3 0x238c3e787f30542) (w 0x18427e885f0106 0x6f436f805d0126 0x15d400c801502be 0xf740ac4019801a)) (q (w 0xcc41e8808900bb 0x29ac1c985090a66 0x4340bd81c10f82 0x2ab400c8891112a) (w 0xf42030c01508b6 0x714198830d01be 0xbd40b481c114c6 0xdc2044c45b155a)))) (q (q (q (w 0x62c0448529007e 0x1424023806105e2 0x1e6c00c8a6b0726 0x1c5201fc015037a) (w 0x1eac39280478b2e 0x226444581c11366 0x6f43b78891112a 0x1cf438984590d72)) (q (w 0x6417a803f00c3 0x21c4634089802a 0xc641084093921a 0x714414830d077e) (w 0x5a42ba81c1010e 0xbc40c584590d72 0x5401f80890126 0x1e6c006801905ea))) (q (q (w 0xd8c1c040df837a 0x19414a89f301ce 0x170c2d182b9056a 0x9344d982630e96) (w 0x20ec4768907117a 0x24c178818b01be 0x34308803f0112 0x1ce436f801905ea)) (q (w 0x19bc0de879b0ede 0x8439e8b6908b2 0x29c157403f802a 0x4c15982770556) (w 0x120c02688270472 0x1f045238725047a 0x22640bd81c1049a 0x224444a8479021a))))) (q (q (q (q (w 0x1b3435c8169104a 0x2341dd801508b2 0x2142026c0190022 0x7ec24182770026) (w 0x22c1eb881b10ea 0x5ec0e089670af6 0x16fc27788e90bca 0xbd442788f7121a)) (q (w 0xeec22c86cd0d72 0x1a6400e81528027 0x65c0fd83bf04ee 0x71418689670af6) (w 0xbd40b481c110ea 0x2ab422c86cd0d72 0x1a84275408988b6 0x22448388df04c6))) (q (q (w 0xeec36f857502f6 0x23400982f10316 0x22e0de879b0022 0xefc03b81fb04a1) (w 0x98c43a8725047a 0x23c40628089049a 0x62c045883511da 0x234026801305e2)) (q (w 0x4400685750776 0x1e6c36f801905ea 0x116436686b9037a 0x4e01f80150042) (w 0x5400c82f500c2 0x15d40438088809b 0x11d4143406185ea 0x1d2c1ac85a3056a)))) (q (q (q (w 0x26cc13184bb09d6 0x5ec030890711be 0x1ce436f82f50c22 0x1e6c178818b0ede) (w 0x21c45c4077837a 0x24c03b808b91da 0x5401f8013009a 0x6417a800d0042)) (q (w 0x5c41f087c08027 0x3fc579403f9006 0x269c1f089b10072 0x640b482db00ce) (w 0xf9a01cc0210026 0x1b6c28480b10c06 0x225444c888b0522 0x5422d8aad05ea))) (q (q (w 0x8400980190072 0x5c4403404d801a 0x19e17a808700c2 0x26bc03384530a0d) (w 0x15e203bc01502d2 0x2a7c28882b30d66 0x6f436f81690ef6 0xe400a804d0126)) (q (w 0x3400c82f50026 0xc0446f40df8042 0x62c03b80df00ce 0x54026809305e2) (w 0x340de879b0072 0x84009801905ea 0x224453581a0801b 0x7ec09440138a2e)))))) (q (q (q (q (q (w 0x27c43a80e904a2 0xac41df82b3040a 0x243447481c1173e 0x116436686b9109e) (w 0x116c3bf826f0386 0x236c164812c8033 0x1b7c25d83508073 0x23b2026c1bd0f36)) (q (w 0x27c01c804d040a 0x1a0c052825101d2 0x65c119865d0562 0xacc15a85df08c6) (w 0xbc40a28243048e 0x29ac00c82a90eda 0x4c13781c3002a 0x1b340de86df0a2e))) (q (q (w 0x116c3bf84590cde 0xa3400640138042 0x15c44740778042 0x224444f807701bf) (w 0x24e412f40778026 0xa1415c80f881ff 0x1ae4387832312ce 0x64a07cc4590d9a)) (q (w 0x3fc04f80f90496 0x3400a8903121a 0x89c12f40ff8042 0x3fc094c76d0566) (w 0x6f436f801300ee 0x2fa009c021001a 0x27c3f08c7901ca 0x3943b940779122)))) (q (q (q (w 0xb3c3fc87270576 0x89c60c862a817f 0x227c153888e81ff 0x5ec174414f9122) (w 0x6142ef41539122 0x2ec40e882f10ebe 0x2c64023864682bf 0xbd4201826f028a)) (q (w 0x44046815f0976 0x145c53581530032 0x840068013002a 0x116412484ce808f) (w 0x20d447582f10bbe 0x54c1378019008e 0x4c00a851714d6 0x14a2023c00d0042))) (q (q (w 0x14242a1814907c6 0xcbc30180b10c46 0x11c1ea801507b6 0xf7c010800d0026) (w 0x32bc1974013801a 0x39439540478e16 0xc143fc408d8576 0xc34341498552)) (q (w 0x118c07380e9025a 0x1164337840b09c6 0xefc10982b08007 0x3a408e803a82a7) (w 0xf0208ec13d10ea 0x1c4c44a888b066e 0x48c1df415f8e7a 0x7042488b9f10ea))))) (q (q (q (q (w 0x616463884f121a 0x285c43a82150561 0xad40cb81fb0466 0x6143b681450552) (w 0x6f436f826f0386 0x1dfc22c86cd0d72 0x10d41ba815f08b6 0x1cd4023809f055a)) (q (w 0x3428b80130042 0x13401c4047802a 0x285c15880a50d12 0x65c0fd82330bbe) (w 0xbc415482b3056a 0x640e1876d028a 0x6f436f81a104de 0x116c3bf84590d9a))) (q (q (w 0x57e074809e8073 0x177c50b80250722 0xaa415882b3056a 0x314137876d05e2) (w 0x20d447588f711b6 0x1b7c02380391122 0x1dfc22c86cd037a 0x54010801308b6)) (q (w 0xf1c03884828073 0x10d44948375104e 0x1f0415683370266 0x145c44a810d1116) (w 0x64e17a801102d2 0xac411b83c317e5 0x65c2ef811f0582 0xdd40c2814505e2)))) (q (q (q (w 0x9bc0e182ad086a 0x116436686b90326 0x116c3bf873d0e26 0x4d40bd82f50022) (w 0x4c00a851702f2 0xe7c37141858072 0x12ec1bf80e901ce 0x223c44f814f04fe)) (q (w 0x28b20c9c8251116 0xae415a81bf0656 0x47c1608be10562 0xbc40cb81f70bbe) (w 0x64c1378019028a 0x1b340b981850baa 0x1dfc39e8b6908b2 0xe417a801108b6))) (q (q (w 0x6160108013002a 0x23ac45c80c501e9 0xbd40c28891106a 0x116433786cd0072) (w 0x1f6a01cc013002a 0xa4c2848a630662 0x1fba062c45b155a 0x225448680831772)) (q (w 0x1f52062c41d018a 0x7fc159860f0aca 0x15ea07ac71b00b2 0xa3c3ea83bd0496) (w 0x298c280881b004e 0x243447480f50a12 0x2ab439e8713118e 0x1340d440f588b6))))))) (q (q (q (q (q (q (w 0x1c6c0d080f50552 0x4c01c800d018a 0x1f2207ac021002a 0xa8442f880d004e) (w 0x3d446d889111ee 0xe40de86df018a 0x11bc03c40c5802a 0x4f436c850f06c6)) (q (w 0x222c44f86db162e 0x1ce44498891112a 0x1e622d8aad037a 0x1f0c07ac2270ac9) (w 0x23b409e81ec830b 0x614043831f0cca 0xae415a818b0486 0x217c17882a90566))) (q (q (w 0x15d403c80930eda 0x1e6c39c86df001a 0x5422d8aad037a 0x27c01c80210026) (w 0x1b6c4454079818a 0x22445e40c5912a 0x180c2b240899176 0x5ec28487c10162)) (q (w 0x2ab40068891018a 0x1e417a802108b6 0x64e00980150072 0x180c20b8953088d) (w 0xc3400182670aca 0x3d20d4c49305ea 0x3d60d489c10566 0xddc187844d0781)))) (q (q (q (w 0x10b41ac847505a2 0x6a62dc82430aca 0x19400081270979 0x191c0d489c10572) (w 0xdc407a88df0976 0x224030831f0a52 0x5e40bd8173026a 0x116433787390aea)) (q (w 0x2ab439e87310e26 0xbc40c582f508b6 0x24c04581bd0f36 0xe403c82f50326) (w 0x4c0068021002a 0xc4c0c187fc8003 0x141c1f284e90566 0xe638581c90c0e))) (q (q (w 0x1f84030c7fd0d35 0x19617981870306 0x61c0c180610ff1 0x9f42fa862080c3) (w 0x6341b187fd18fe 0x71c07280e901ce 0x223c13f82e50806 0x27c58b833700ca)) (q (w 0x22544458039113e 0x13dc30888251126 0x1e6c36f800d0002 0x1cc45b48713037a) (w 0x5422d8aad0e7a 0x114201cc0210026 0x9415983f10c1e 0x116c3bf81bd0dbe))))) (q (q (q (q (w 0x65c1198152804b 0xaa40a2876d08c6 0x27c023801905e2 0xe413781c3004a) (w 0x1ae4366866f0efe 0x6f422c845b0dbe 0x4c0068021002a 0x180c57040258002)) (q (w 0x27c06285090162 0x116c5568015129a 0x400680130073 0x242023c0250042) (w 0x1db41598185010e 0x27c049885f0552 0x540de86df129a 0x340108025008e))) (q (q (w 0x9f2012c0010026 0x39c1b1893b085a 0x71c20180e501d2 0x9fc3388337162e) (w 0x209444a888b111e 0x2da438984f70c22 0x116c556873d0e62 0xb040e082b0808f)) (q (w 0x175422c86cd1906 0x9bc008845b0efe 0x65c33885df023e 0x9bc00c82f1028a) (w 0x543bf85d5008e 0xbd4008801308b6 0x4012816905e6 0x3200cc021001a)))) (q (q (q (w 0x4c00c80010072 0x62c03340218042 0x1cc401080930322 0x116439e879b0cde) (w 0x1ff425a8015037a 0xbcc00c86710a0e 0x4012816905ea 0x7a000c00d0026)) (q (w 0xbb417581d3032a 0x1b343218323173e 0x116c3bf81c308b2 0x173c44c400d84de) (w 0x126a009c015113a 0x116c15c82b505da 0x246449884fd0bb2 0xc7200cc84b1202))) (q (q (w 0x542e781bd0dbe 0x15d4009826f0032 0x4e00a80010a46 0x154c17f821b1365) (w 0x112c300876f0512 0xfe40b981bd1382 0x22646448891049a 0x4400a88251126)) (q (w 0x8ea00cc2bd0026 0x138c391830b046e 0x70c0ca835d023e 0x1dfc06d80e7173e) (w 0x116c20586cd0cde 0x7e13782f508b2 0xaf400980150032 0x1ff452c80548033)))))) (q (q (q (q (q (w 0x429185751382 0xaf400982f502d2 0x226412688930032 0xd3c2884019802a) (w 0xbc437486cd0cde 0xaf400f80188043 0x176a00cc013002a 0x6fc28680e3080e)) (q (w 0x69c32e82b10d32 0x118c08f81f70582 0x19bc3bf84e305c2 0xc2415c82b50d9a) (w 0x9bc00f845908b6 0x6444e884b1202 0x148c2ba801305ea 0x2272009c0150002))) (q (q (w 0x16e40008523020e 0x9c479809e8033 0x216c3fe88f70faa 0x1b7c00a85350fea) (w 0x882012c019037a 0x9c079829d1746 0x14340af84b28073 0xac43a480a50072)) (q (w 0xad40fa82330cca 0x1f4c45a8243048e 0xbc4537876d028a 0x23d4490811710be) (w 0x1dfc0e180251096 0x116c36f86cd0cde 0x6413781bd08b2 0x5400085230aea)))) (q (q (q (w 0x183c04e40198026 0x6400980150e42 0x1fd442d8790804b 0xe406489208073) (w 0x940de86df0073 0x6600980150032 0x25d2012c13306f5 0x118c01b4047811e)) (q (w 0x1b7c073878312aa 0x9bc3b6872b0042 0x3224090403785e2 0x6fc15840558022) (w 0xaf400f406581d2 0x1e60fb82c280cf 0x51415c82b508c6 0x212c490801f05e2))) (q (q (w 0x1dfc03281c300ce 0x116422d86cd0cde 0x15413782f50aea 0x6400a80010a46) (w 0x200c075889e80ab 0x6343cd8731111e 0x9840de873d01c2 0x227417a80110026)) (q (w 0xa72033c0550032 0xaf40a380e1031a 0x1b34032801f14a6 0xbd4009801508b2) (w 0x19c13780550032 0x18c04d89328027 0x2e5a00cc513005e 0x36c07883810662))))) (q (q (q (q (w 0x24c447988f0805f 0x170202ac2bd013e 0x152031c2ed12d2 0x400980150032) (w 0x246427e892080cf 0x19e00a8067113a 0x6c4043c2790445 0x19142af84231816)) (q (w 0x226289815704ca 0x4bc17888f311ed 0x6f415e87390c86 0x19c0448019013e) (w 0xcaa045c0010026 0x19417082e303ee 0x2482047c9c912aa 0x22c47388f500ae))) (q (q (w 0x400980670112 0x72c50a865280cf 0xe341978ab5069a 0x5440d2843500de) (w 0x55c04486450846 0x144c00c80670212 0xa2033c0130002 0xa622c844b0d9a)) (q (w 0x18040db854308e5 0x302a037c5130052 0x144c0f8847303ce 0x289c0f280088117) (w 0xaba004c11b052e 0x2406d802f0d96 0x275c0174009836e 0x7bc2a1811b17c6)))) (q (q (q (w 0x11dc09a800908e6 0xbd40b4851302f2 0x98a004c2bd0116 0x23c40de82f10dbe) (w 0xaf4004889111ee 0x4009801500ce 0x296c07680868013 0x20644e082b30236)) (q (w 0x5e40b982f1026a 0x246447a8921049a 0x5a40458009113a 0x4c0008067002a) (w 0xbd423b806e8013 0x155c2fd860c805f 0x5f434786c10d26 0x1e3c1258243048e))) (q (q (w 0xbc40de82a11382 0x148c17a847f08f6 0x23ac41a88910b72 0xbc47b88db00de) (w 0x2240338015057a 0xbe00080130012 0xf8c281832d04e9 0x191c27585970bda)) (q (w 0x2484473852f05e2 0xbc44e88f510d2 0x4c28980090112 0x2603380110002) (w 0x191421181510a0d 0x2408481570112 0x4c03381690022 0x16dc5b940098002)))))))) (q (q (q (q (q (q (q (w 0xadc533819c8027 0xc0c0198711035a 0x15740ae82570a6e 0xbe00080090026) (w 0x1cd41c685b103c5 0x47c510402f805e 0x1dfc13787230bb6 0x934105403388b6)) (q (w 0x1be412889900cf 0x14240fa858b0065 0xe541c980d4810f 0x249c22683d28113) (w 0x24e0b588c08117 0x29bc0a282470965 0x24c045891b0bee 0x6f439c86df119a))) (q (q (w 0x1b34032873d0e26 0x176c20385d708b2 0x22e22d877f04de 0xc2415a82b904d5) (w 0x1dfc22c866f003e 0x28da049c26f08b6 0xc9c1ff81b901ce 0x1fc199854313e6)) (q (w 0x1d2c14d85a300fa 0x9344d98aab124e 0x2264448889f1116 0x2430888251126) (w 0x101c049409b813e 0x9bc04580650bb6 0x8242c983750136 0x1dfc00a8089055a)))) (q (q (q (w 0x1ce43b786cd0e26 0x6f422c873d08b6 0x68c04f85b70a12 0x2260008009005e) (w 0x22e4c187110955 0xcbc5e4860916ed 0x15ac3ee83f504ba 0x24017808904ae)) (q (w 0x161c04540938002 0x400480890126 0x944014089805e 0x21c448889f0e1a) (w 0x8240198137021a 0xbc284859303ea 0x2864044838d0652 0x24044838d0116))) (q (q (w 0x2fc47b40258002 0x23dc050891a805f 0x70c06980c7109e 0x116c006866f0efe) (w 0x3613781bd08b2 0x70c47180d911d1 0xce137845b0efe 0x17640cf82b505a9)) (q (w 0x70c427891b1262 0xcc026808984de 0x6f422d86df0efe 0x22e30885230aea) (w 0xad415c808f06a9 0x12ec178826f006e 0x233404581a0806f 0x56a045c0090002))))) (q (q (q (q (w 0xdd40b383d101b6 0x291c371814f023e 0x223c0bd84bb0806 0x5a41dd8891113e) (w 0x65c03c408f85ea 0xad415c82e108c6 0x1940e1801f0612 0x116c366866f0efe)) (q (w 0x1e613782f508b2 0x148c2ba808b011e 0x6e42ac408f8002 0x63c356875b187a) (w 0xddc2d28475075a 0x26cc3a583590536 0x222c0a7824d0976 0x2264448889f111e))) (q (q (w 0x4417a85d500f2 0x1dbc35c877f0116 0x6f422c845b0e72 0x148c2ba8015011e) (w 0x9400486110002 0x29c437781ce8117 0x22c117802500ee 0x127203bc0010012)) (q (w 0xb3444140938976 0xda04dca710dde 0x1fa43f587ed0fb2 0x9bc04d802f011a) (w 0x15d41178077013e 0x2404580250a46 0x119a017c0150002 0x2ea01bc0f31306)))) (q (q (q (w 0x213c3fc81490486 0xc4418140779206 0x1dfc03b8037013e 0x227c47b88e908b6) (w 0x22c01280090002 0x2242017c02f002a 0x1b7c0eb407781be 0x40178077037a)) (q (w 0x9604580250012 0x1e2017c09b08f1 0x9401785230aea 0x24000808b002a) (w 0x30f431880dc804b 0x1ae43bf86a70b82 0x116422d865d0ede 0x176415a82b9037a))) (q (q (w 0x226444f8931049a 0xbe2ba88251126 0x1b7c3bf84fd0111 0x6ac0de845b015a) (w 0xe54284802f008e 0x15d400a808f14d6 0x400486110a46 0x8c203bc025041a)) (q (w 0x29c43a182b30dd2 0x227c44784bb066a 0x8a42d782571122 0x2403b86a9043e) (w 0xff2045c0250002 0xc443c18a710dd2 0x3442aa40ad91d2 0x24e24e80930fd2)))))) (q (q (q (q (q (w 0x25840498c5511b5 0x29bc23286df023e 0x22c05682f1011a 0x8a404f87110a12) (w 0x8bc12f81110482 0x1dc12b86a9045a 0x1de01280010012 0x226444886690415)) (q (w 0x19c006408b904a 0x2052006c84f1236 0x190c15980270592 0xbc400a84fd09fe) (w 0x18440458575001a 0x19e00080090a46 0x23ac47b80d911e1 0x7ec08e82b0811b))) (q (q (w 0x23f439c86cd0466 0x116415481451086 0x27c00a84fd037a 0x9bc046800d00ce) (w 0x184429185750116 0x1892006c0010012 0x96c01e85e700b6 0x1dc00686a90482)) (q (w 0x940d980010012 0x56452386b4801b 0x2244086817b008e 0x11c02e403d8776) (w 0xd7202dc4ef1036 0x1b3433781970316 0x28c49681390f36 0x6ac0de8459028a)))) (q (q (q (w 0x5cc02d82f1008e 0x3401e826f072a 0x165c2e04047804a 0x6f4043876f0b26) (w 0x5402388f1049a 0xe4c12b8225007a 0x6bc0d980090002 0x230a01ec00d004a)) (q (w 0xa6c03680d70a86 0x4cc12687c11252 0x43400a817b055a 0x5a444c889108f2) (w 0x65c16140478022 0x19423181c305c2 0x1dfc18482b50572 0x116c00f86cd0cde))) (q (q (w 0xbd42ba801508b2 0x24291804704de 0x40068025041a 0x96c59a822a808f) (w 0x11c02dc6a90fba 0x940008009007a 0xa2c0aa8684807b 0x97c1f182290e22)) (q (w 0x5404786a9045a 0x5a401280010012 0x176a023c03d001a 0x1a2c284812b04e2) (w 0x15842a183ad1816 0xd642e1837706fe 0x9340b984bb0806 0x227c447888b029e))))) (q (q (q (q (w 0x1e42ea88991122 0x1ce43b787310efe 0x540de873d08b6 0x6bc00085230aea) (w 0x3417a8011004a 0x11c02d8047007a 0x360008009004a 0x961c989ad0a9d)) (q (w 0x22642ec82db0ff9 0x96201ec015001a 0x9bc16d87fd0bb2 0x8bc04f8015007a) (w 0x96000800d004a 0x5201ec2db007d 0x9401e803f80f2 0x400685230aea))) (q (q (w 0x77a012c00d07be 0x1ff427f80478312 0xba02dc00d135e 0x176417d88411896) (w 0x6f436f819f002a 0x20944498899113e 0xbe00085230aea 0x20f427f80b30fe5)) (q (w 0x22417884fd0106 0xcc36f866f0efe 0x540de845908b6 0x15d402d802f04de) (w 0x3400086110a46 0x1ff4321402f8012 0x29c428382b30306 0x4017855d1186)))) (q (q (q (w 0xfda017c009001a 0x1dec3ee803395ce 0x150c3a8405b82d2 0x25c57988c3002a) (w 0x22640de876f00b6 0x42918575007e 0xbc0128009001a 0x15744618506804b)) (q (w 0x340178169004a 0x15da006c0010012 0xbac03140258836 0x16fc2ec819f0752) (w 0x1b7c42789031236 0xea017c1bd0ede 0x90c12382b50cca 0xaa43b6818b1086))) (q (q (w 0xbc09e82f109fa 0x1b7c39c879b00de 0x6404f88cd037a 0x18442918575002a) (w 0x660008009001a 0xe3419785630ad9 0x4240ab8b6f093e 0x400485130032)) (q (w 0x1c0c1974019801a 0x4a012c00b004a 0x9e421281b3065a 0x1c04012820112be) (w 0x78a012c513006a 0x4a017c3990276 0xcbc2b184d1035e 0x55c0178435071a))))))) (q (q (q (q (q (q (w 0x6cc3d040138a26 0x257c2128279065a 0x3ba017c5130402 0x144c01780070016) (w 0x6400880250026 0x1e00680010012 0x194c02c86031581 0x144c003855d0162)) (q (w 0x60008009001a 0x7044848307173d 0x227a003c26f0216 0x1dbc44b88990e76) (w 0x2600a8001037a 0x1b7c487819b084d 0x2400a8001037a 0x7f400382028017))) (q (q (w 0xb7c17a400d84de 0x2c01082f10382 0x3441f8915120a 0x54004826f0386) (w 0x1ae4366866f0efe 0x2e000845908b6 0x2b9a009c19702c5 0x4c44f24019830e)) (q (w 0x148c126896d0b9e 0x4c0de876f0dbe 0x30417684590d72 0x1540138a9e804b) (w 0x9440a891909ca 0x2452012c0c105de 0x9bc0e1890f01b2 0x4c2017c45b0efe)))) (q (q (q (w 0x148c46680250c22 0x6f448d876f0016 0x16fc009810b05da 0xbc13781fd028a) (w 0x422c86b90012 0x135c579400b802a 0xe44474800b0ff2 0x19fc39281a7037e)) (q (w 0xbac176891b033e 0x1af408585a1028a 0x70c009802f03fa 0x6f436f800904de) (w 0x1dfc22c866f0d72 0x2e000801508b6 0xbb407381b908f9 0x12c245872505d6))) (q (q (w 0xc40fe86bd0216 0x1dfc0e186b9001e 0x1b34137806508b6 0x93417a800108b2) (w 0x1af4124848a804b 0x940fe88dc805f 0x1ae4009800b001e 0x9bc00a800108b2)) (q (w 0x8c0c040258012 0x6f436f8c2b0566 0x2400581690002 0x7f40174025804a) (w 0x1ae4009800b004a 0x2413781c308b2 0xd1c00a845b0efe 0x1b34337800b0012))))) (q (q (q (q (w 0x592005c01508b2 0x7f4357858306f2 0x25dc0738122804b 0x166c2dd805f03e6) (w 0x112c2a88439004a 0x1d8422c86b90c02 0x1544122402588be 0x11dc5f181010896)) (q (w 0x1cf45b481bd0f1e 0x1c5c1c1402f857a 0xd042cd804f019a 0x10dc4e185850aa2) (w 0x1d2437e878b036a 0xbc4758665034e 0x1d8439e8b690f1e 0x6e4126897708be))) (q (q (w 0x1ae40fe8725037e 0x98c17682eb08b2 0xbe0de86df057a 0x11dc08180251539) (w 0x24c2012c1bd0ede 0x6f436f831d0302 0x243201ac001002a 0xac17e824d119e)) (q (w 0xd1448c403b8002 0x604004803b1236 0x24d4061403b8002 0xbd40b4803b11e2) (w 0x6f43b78035001e 0xba01dc001002a 0xac12688cf004a 0x1ae4009818105ea)))) (q (q (q (w 0xec291817308b2 0x24000800f002a 0x412012c0350016 0x1bc402880e306c2) (w 0x216450b826d0d1a 0x2f8c2f48243048e 0x233c178816f028a 0x23f448d8919190e)) (q (w 0x7f417a8011004a 0x19bc3c7873d16d2 0xec29180130302 0x2401a800f037a) (w 0x5400084590d72 0x23c402088f6804b 0x3c00a80250057 0x960008009006a))) (q (q (w 0x180c26c8417088d 0x2454484890c805f 0x14c201dc24d09fa 0x12c128801d15aa) (w 0x16f41df82b304da 0xbc43b682f7028a 0x241c48d8c65012a 0x2ab4009803b11fa)) (q (w 0x116422d86df0d72 0x540128009037a 0x874050403b8002 0x943088009037a) (w 0x93401d85230002 0x134207403f802a 0x204117801d013e 0x12c33b86f91182)))))) (q (q (q (q (q (w 0x8fc50b89f50246 0x9a413682a3054a 0x21643218b690d72 0x210c39e8459028a) (w 0x233c12582f111fa 0xfc48d890f18ca 0x94004800b0076 0x544668001002a)) (q (w 0x17f41348002803b 0x1b1425d84fb061a 0x62c0b9821d0b32 0xbd40de879b05e2) (w 0xbe01789628007 0x9dc06d812700d5 0x144288049127e 0x240c1dd802f11d2))) (q (q (w 0x102a002c0710906 0xe1418482eb062a 0x26cc03e859d0792 0x6fc4868005118e) (w 0x1c9401889090372 0x246c2df84ef1036 0x1dbc00781fd1206 0x1ae4009866f037a)) (q (w 0x9400a82f508b2 0x5ec000800b0012 0x740bc813502e6 0xbe0df82ae800b) (w 0x12449f83c901b6 0x47c03989290e32 0x2a7c12182470286 0xc42c818b061a)))) (q (q (q (w 0x4d400282f1119e 0x3c0fe816902f2 0x19bc36681bd0f36 0x94308801508b2) (w 0x74000800b0012 0x7400780150056 0xca001c0090002 0xacc62482db0d66)) (q (w 0x24c43fe80610ff2 0x242ec84fd0cfe 0xd40de86df0006 0x89c1f34005802a) (w 0x13fc012c2b3003b 0x1448d82f10eda 0x1b7c001800b0012 0x204a002c035037a))) (q (q (w 0x1fe2015c7cd02e2 0x1232018c7d502ea 0xe14128840b014a 0x1d240da86e7009e) (w 0x6c0dc86650cba 0x31cc48489770e4a 0x30ac17582ed1206 0x2c12682630a22)) (q (w 0x4c0de86df0012 0x5400084590d72 0xbe074802e8037 0x1a640da8051070a) (w 0x2164121824713ea 0x233c0b781450672 0x243c632891905e2 0x60400d88fd1236))))) (q (q (q (q (w 0x1b340b480090016 0x116435c80130cde 0x54000800505ea 0xacc0b480228017) (w 0x2c00280030036 0x1fcc2c688e28017 0x1dec40a816d143a 0x246c48788cf153e)) (q (w 0x5422c866f0016 0x40048003000a 0x1f0419086d88007 0x48c22a40059122) (w 0x42c4fa826d0546 0xad422c86b90e1e 0x5ec17480c48013 0x90c396400b91ca))) (q (q (w 0x29c074865f0172 0x153435d82af0506 0x32245f181c10896 0x20944498891112a) (w 0x1b340de878f057a 0xf8c001401388b2 0x9bc184810a8037 0xfc43e94023803e)) (q (w 0x90c4b340338496 0xc1c231403583f2 0x3a443a80f904a2 0x20fc1df8205013e) (w 0x1ae40e080070562 0x70c22c866f0d9a 0xacc22d877f04de 0x52c01387c0800f)))) (q (q (q (w 0x484448885b1912 0x109c00a800d113a 0x1b3435c81bd0dbe 0x93a01dc00108b2) (w 0x1b7c189832305f2 0xfe22d8aad037a 0xfc15a82b90c59 0x225444f81c1006a)) (q (w 0x2094449889711ca 0x116435c80030b72 0xfe000845b155a 0x1e48280070041) (w 0x5401f800d122a 0x1ae4366803b0c22 0x5201dc00108b2 0xbd400188910016))) (q (q (w 0x422d8aad0076 0x2c00680148017 0x3c22c86b90d9a 0x19c2005c0010076) (w 0x19c4015403b8306 0x1dec3fe404182d2 0xfc42d85350f82 0x540de86df0016)) (q (w 0x24540038426807f 0x6f436f803f001a 0x422c86cd0d72 0xf7c0624007802a) (w 0x2ab4001800b11ca 0xbd400a800108b6 0x21d4128400b800e 0xbc40e083bf08c6))))))))) (q (q (q (q (q (q (q (w 0x20fc48a89050042 0x9bc0e18065001a 0x5400382f50016 0x1ae4366866f0efe) (w 0x1e000845908b6 0x32243e080270ff9 0x227416e885b0a6a 0x91c375400b913e)) (q (w 0xc8c15582af05f2 0x1b340de86df0626 0x15943e0400d88b2 0xacc113870f0496) (w 0x116435c8035001a 0x227c44a81c1112e 0xc00388251126 0x6f436f80150016))) (q (q (w 0x9c04f40218002 0x86403d83ad0f82 0xc1c296825f1116 0x3fc1d180210ffa) (w 0xc448800b044e 0xacc0de87390dbe 0x3415a82b90cca 0x1c449889f0382)) (q (w 0x116435c8015006a 0x20940008897112a 0x1c8400c80fe8017 0xacc15d87e10016) (w 0x540e08035001a 0x224c44b8895113e 0x1ae40038003104a 0x239a005c00108b2)))) (q (q (q (w 0x634070881909ea 0xc00084270fee 0x70415e8028801b 0x5448689210e82) (w 0x1c00085150526 0x241f181188033 0x1db44c3884b0043 0x64178818b0fea)) (q (w 0x1b7c213879b0006 0x540058001037a 0x9c3a080288033 0x216c29a87d50ffa) (w 0x243449081c1057a 0x6f436f80070a2a 0x239a014c0150002 0xa43fa88f500ae))) (q (q (w 0x2c0de86df0032 0xe141df82aa8033 0x231c435807f0246 0x2d404f825f10ea) (w 0x1b3400385150526 0x704481884f0006 0x24544848247006a 0xbdc22c86b90016)) (q (w 0x540008c73121a 0x27c27888c68053 0x218440d802707c6 0x92c3ea802911d2) (w 0x2454639890d1212 0x2c00084590d72 0xd60018019002a 0x199409e804303d1))))) (q (q (q (q (w 0x62c39c883f11de 0x91c121879b05e2 0x1b7c3b682b50552 0x10c310403f837a) (w 0x242e488b90bda 0x42c0cc82670cca 0x2d404f825f007e 0xc39c85150526)) (q (w 0xbc40c580070032 0xaa412382430f36 0xd43b682b5002a 0x2c00081bd0dbe) (w 0x6f436f8128807f 0x23bc02688e08087 0x22e402688b68093 0x12408581990012))) (q (q (w 0x62c3b6803f0086 0xc00c803505e2 0x6f43cd86df000e 0x6600a800b0002) (w 0xf7c4fa8123118d 0x14d435d82eb04da 0x248448481c105ee 0x7f44278903121a)) (q (w 0x1fd4041800c806b 0x1b7c0018427006a 0x1b3435c81bd0f36 0x1cf439884590cde) (w 0x6400a800b0002 0x23a4430881a801b 0xc63980290076 0x6400a800b0002)))) (q (q (q (w 0x6243da4029801a 0xd600180e105e6 0x295200ec01d0f99 0x2401d82d307c2) (w 0x7442c810b0332 0x1db442f82b3006a 0xa4178818b0106 0x2c00a8019001a)) (q (w 0x1e6c36f80070006 0x1cc422c866f037a 0x2272004c0010e7a 0x4400380150026) (w 0x24000800f05ea 0x24843a082548017 0x7040e2400d8022 0x242a009c2f502d2))) (q (q (w 0xc3400988ed068a 0x34178818b119e 0xc2dc800b002a 0xbd40b481bd0f36) (w 0x2e0048001001e 0xe7a006c0b50ac9 0x172c087884d0152 0x1fc006888f0976)) (q (w 0x6c445857d00fa 0x22440bd81730f82 0x224c00a8895113e 0x1c28a8003104a) (w 0x3c17a873d0e62 0x2e00580090002 0x704185830d0389 0x5a4481890d1212)))))) (q (q (q (q (q (w 0x3254096400d85ea 0x5cc1f180510dce 0x1a0c47687cb036a 0x9b44fa80130d32) (w 0x2164186824b0332 0x62c467814502de 0x540fe800d05e2 0x1c001800f0016)) (q (w 0x19bc35c81bd0f36 0x2e004800108b2 0x225444584f1111d 0x75200cc2f5112e) (w 0x38415780e707be 0x227439081c101fa 0xc41288950502 0x1cf439884590d9a))) (q (q (w 0x54005800905ea 0x244c17883388037 0x71200ec8fb122a 0x2424178830d0316) (w 0x5a40e0801d001a 0x244467401d85ea 0x1e6c00e8905121a 0x6c22c86b9037a)) (q (w 0x2c00480010006 0xf400c401b802a 0x10401280128033 0x4a00ec8fb120a) (w 0x233c0c58c83061a 0x6400e800d10b2 0xc33882f30ffa 0x1ae40de879b000e)))) (q (q (q (w 0x5400d800108b2 0x1e00481690016 0x14d442d80050ff9 0x540de86df113a) (w 0x1f5401380bc800b 0x14d442d88f70ffa 0x6f439c86df0fea 0x1db401089868013)) (q (w 0x2404490884b05e2 0x1b7c21380050012 0x540008003037a 0x227442d809c800b) (w 0x5400181bd0dbe 0x540028039000a 0x1600181bd0dbe 0x44015818d062d))) (q (q (w 0x76c3964009857a 0x2e15f81b90c02 0x1bc437c836106cd 0x782006c243142e) (w 0x124c00689c10c66 0x17ec5f1873d16d2 0x1e3c15e85e90bf2 0x2494447400d837a)) (q (w 0x22444468121001a 0x16e44128893113e 0x4400180070a46 0x36002801505ea) (w 0x193c332832513d1 0x42c4e082690486 0x155c19285fe8027 0xbac332875d0f16))))) (q (q (q (q (w 0x17a4005801305da 0x240c47b874117c6 0xaf40de878f109e 0xbc1e4400b83fa) (w 0x1d24009c1b500a2 0x21640c581990cca 0x5140b78243048e 0x7c00588cf05e2)) (q (w 0x16e415e800d03fa 0x6f43cd80070a46 0xc22c866f0d9a 0x3c00a82f50022) (w 0x4a005c0050002 0x90c12388590d32 0x5bc01189f5061a 0x212c62e88cf05e2))) (q (q (w 0x2c44e89011242 0x1b340038523001e 0xbd400084590cde 0x272005c015000a) (w 0x3ec0c6880302e2 0x1b340de878f000e 0xc39e8b6908b2 0x36005800505ea)) (q (w 0xc2008c24b0f21 0x27043fe818d07e2 0xaf4002800b0022 0x582008c003002a) (w 0x1f1c0b780ab00a6 0x11840fe88590216 0x243e187b9085a 0x92c1ef83f115c2)))) (q (q (q (w 0x4417885110316 0x1b7c15e800d003e 0x116433781bd0f36 0x1417a873d0e26) (w 0x40058b9d002a 0xcc46740058006 0x1444e89211226 0xc00080150016)) (q (w 0x11d446583ae800b 0x27c3e085970c2a 0x1bd43a6856b0bda 0x190c191824116ee) (w 0x1400380030db2 0x20940de879b0dbe 0x22440dd889f1126 0x1c0018cfb0a32))) (q (q (w 0x1f52004c001000a 0x14643b682d70e9a 0x6ec0de86df19f6 0x1c00180150012) (w 0x1f02004c001000a 0x1464448817b0e9a 0x14003800319f6 0x4d2005c0090002)) (q (w 0x13bc0bc825b0136 0x15ac12088cf11ee 0x1d8400589c30b2e 0x1424004800f08be) (w 0x4001801519f6 0x33ea004c005000e 0x400380050a32 0x1c00289890006))))))) (q (q (q (q (q (w 0x221a000c0090006 0x1b7c1f187bf10be 0x54000886f037a 0x163bb88868007) (w 0x221a003c2f101ed 0x4437888109fa 0xb40018009802a 0x401640038002)) (q (w 0x401680088017 0x12fc1a18a168013 0x3615489d905e2 0xaa43b68243027d) (w 0x11bc0ee8530801f 0x221a008c13d0466 0x1ce43cd8c3f001a 0x21cc44281bd0dbe))) (q (q (w 0x21bc410887b10f2 0x3600a80030002 0x20740de81771001 0x384000886f008a) (w 0x221a009c00d0012 0x6f4400879b16fe 0x21bc022888510ee 0xb4009800d0002)) (q (w 0x1ec244400d8002 0x9c07987bf08d6 0x40018873013e 0x26426d80848027) (w 0x32c10b811506ca 0x660bf882314c2 0x1b540a6870b09b5 0x34004801900d2)))) (q (q (q (w 0x6600087bb02fe 0x21dc00dc04d110d 0x4c27687bf0032 0xec43c886f0016) (w 0x12144cb887d0012 0x40018873001a 0x3c4434013802a 0x4c3ef82c7001f)) (q (w 0x2c0de86df0e72 0x21e443d882110de 0x5400080090076 0x2c7401b83568027) (w 0xc37781cd0a7e 0xd5a00cc0090aba 0x1c442b4853f0226 0x21dc0f581e50e16))) (q (q (w 0x29c400c84a10532 0x1eec00985230aba 0x21e400585b90006 0x4004800d0076) (w 0x2436a88308027 0xaa4443401981e2 0x2c00c87bf0496 0x4c00a800110de)) (q (w 0x1b7c39c800e8027 0x4c3ef81bd058e 0x21bc410887b10f2 0x2401d800b0002) (w 0xb24443400b802a 0x200417786430566 0xb4006886f0016 0xfc443c400d8002))))) (q (q (q (q (w 0x1c3c12587bf001a 0x21bc016880105de 0x5400580090002 0xb2c00b84e68017) (w 0x193422282eb047a 0x1efc4c3807b0496 0x19e436f888510f6 0x3622c86b9037a)) (q (w 0x101424b8123078d 0xcdc13d8207079e 0x34013809f13be 0x1ce44cb8b69187e) (w 0x21dc0de84850e7a 0x21cc43d882110de 0x443c88850006 0x2dc4ef86d8801f))) (q (q (w 0x54005800f0027 0x21e2007c00110f2 0x4e00580010026 0x5e00085e510ed) (w 0x21e400788010026 0x3840a0400f8002 0x11440082ef0012 0x21bc43e800f0033)) (q (w 0xd6c04f401d8002 0x9cc03a80a7015e 0x83c0ec82c51356 0x1c3c32184e316d2) (w 0x21dc43081250e7a 0x11440082ef003a 0x21cc442887d001e 0xc000886f10f6)))) (q (q (q (w 0x277c002400f8016 0x5c0068801004e 0x21bc0098877002a 0x443c800310e6) (w 0x44378019000b 0x49442c8014801b 0x21dc12980451002 0x11440082ef001a)) (q (w 0x3c005800110de 0x4016800509ee 0x255c00886d8800b 0xcdc15480071326) (w 0x221c067873d090a 0x21bc2dc835f10fa 0xc439802d10f6 0x5400080b7013e))) (q (q (w 0xe004800b000a 0xb443d8007110d 0x2c00a800317f6 0xe000887910de) (w 0x4016801b10dd 0x21e40018877000a 0x92c38740038002 0xb402380150f7e)) (q (w 0xc01d880105de 0x16000886f0012 0x21bc00582a1110d 0x24001803b1002) (w 0x800510ee 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u40 := (R u104 Z2011 104)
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
  have good : Claims4 f s2398193 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3944 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1044,Z2070,Z2991⟩,⟨⟨(R Z322 u15 15),(R Z4046 u91 91),(R Z322 u15 15),(R Z322 u15 15)⟩,(R u18 Z1293 18),Z2235,Z3434⟩,⟨⟨Z574,Z4149,Z574,Z574⟩,(R (R (R Z1548 u93 93) u96 96) u126 126),(R Z2460 u40 40),Z3661⟩,⟨(R u79 Z805 79),Z1868,(R (R Z2722 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3983 u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1107 82),Z2106,(R Z3096 u59 59)⟩,⟨⟨Z400,Z4079,Z400,Z400⟩,Z1337,(R Z2300 u61 61),Z3503⟩,⟨⟨Z625,(R Z4167 u126 126),Z625,Z625⟩,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2561 18) 34),Z3719⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1903 u97 97),Z2762,Z3877⟩⟩,⟨⟨⟨Z184,Z4008,Z184,Z184⟩,Z1182,(R u98 Z2160 98),(R u63 Z3265 63)⟩,⟨⟨(R u65 Z452 65),Z4110,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1404,Z2337,Z3564⟩,⟨Z675,Z1769,(R (R Z2646 u119 119) u123 123),Z3763⟩,⟨Z935,(R (R Z1979 u40 40) u55 55),(R (R Z2883 u40 40) u55 55),(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4026 u87 87),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1230 u87 87) u96 96),(R Z2196 u59 59),Z3325⟩,⟨⟨Z520,Z4128,Z520,Z520⟩,(R (R Z1469 u31 31) u61 61),(R Z2376 u126 126),Z3615⟩,⟨(R u95 (R u79 Z762 79) 95),(R u34 Z1802 34),Z2680,Z3803⟩,⟨Z995,(R u104 Z2046 104),Z2948,(R Z3924 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1070 u87 87) u93 93),Z2083,Z3007⟩,⟨⟨Z333,(R Z4051 u93 93),Z333,Z333⟩,(R u18 Z1306 18),Z2241,Z3447⟩,⟨⟨Z590,Z4155,Z590,Z590⟩,(R u32 Z1618 32),Z2488,Z3670⟩,⟨(R u79 Z812 79),Z1880,Z2736,Z3848⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3993,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1114 82),(R Z2115 u97 97),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u1 Z421 1),Z4091,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1355,Z2320,Z3521⟩,⟨Z638,(R u98 Z1735 98),Z2604,Z3725⟩,⟨(R u82 Z901 82),(R u34 Z1922 34),Z2776,Z3881⟩⟩,⟨⟨⟨Z194,Z4012,Z194,Z194⟩,Z1189,Z2170,(R u63 Z3269 63)⟩,⟨⟨Z472,Z4114,Z472,Z472⟩,(R u32 Z1412 32),Z2344,Z3577⟩,⟨Z704,Z1780,Z2654,Z3774⟩,⟨Z940,(R u104 Z1985 104),(R (R Z2907 u119 119) u128 128),Z3909⟩⟩,⟨⟨⟨Z275,(R Z4031 u87 87),Z275,Z275⟩,Z1236,(R (R Z2220 u108 108) u123 123),Z3333⟩,⟨⟨Z532,(R Z4132 u126 126),Z532,Z532⟩,Z1500,(R Z2381 u126 126),Z3619⟩,⟨Z777,(R u104 (R u98 Z1826 98) 104),Z2691,Z3813⟩,⟨(R u82 Z1000 82),(R u104 Z2053 104),(R (R Z2961 u123 123) u125 125),Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3955,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1081 18),Z2091,Z3071⟩,⟨⟨(R Z349 u87 87),(R Z4056 u93 93),(R Z349 u87 87),(R Z349 u87 87)⟩,(R u82 Z1322 82),Z2249,Z3488⟩,⟨⟨Z599,Z4159,Z599,Z599⟩,(R u32 (R Z1628 u31 31) 32),Z2513,Z3684⟩,⟨Z821,Z1888,(R Z2749 u119 119),Z3859⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3997,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1126,(R u34 Z2122 34),Z3195⟩,⟨⟨(R u65 Z437 65),Z4099,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3538⟩,⟨(R u79 Z646 79),Z1746,(R (R Z2619 u55 55) u59 59),Z3739⟩,⟨(R u82 Z907 82),(R u104 (R u98 Z1942 98) 104),Z2789,Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4016 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1196 32),Z2177,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z498,Z4119,Z498,Z498⟩,(R (R Z1441 u91 91) u96 96),Z2354,Z3591⟩,⟨Z721,Z1790,Z2664,Z3789⟩,⟨Z970,(R (R Z2010 u111 111) u119 119),Z2922,Z3915⟩⟩,⟨⟨⟨Z300,(R Z4036 u91 91),Z300,Z300⟩,Z1251,Z2226,Z3341⟩,⟨⟨(R u79 Z543 79),Z4137,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u32 Z1504 32),(R u63 Z2394 63),Z3635⟩,⟨(R u32 Z791 32),(R u104 (R u98 Z1838 98) 104),(R Z2697 u114 114),Z3827⟩,⟨(R u82 Z1012 82),(R u104 Z2057 104),Z2968,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3959,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1089 18),Z2097,Z3091⟩,⟨⟨Z380,(R Z4061 u93 93),Z380,Z380⟩,(R u82 Z1329 82),Z2283,Z3495⟩,⟨⟨(R Z615 u108 108),Z4163,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u32 Z1632 32),(R (R Z2539 u97 97) u114 114),Z3704⟩,⟨(R u18 (R u1 Z838 1) 18),Z1898,Z2755,Z3868⟩⟩,⟨⟨⟨Z158,Z4003,Z158,Z158⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2134 34),(R Z3200 u61 61)⟩,⟨⟨(R u65 Z446 65),Z4105,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1399 32),Z2331,Z3543⟩,⟨(R u79 Z657 79),Z1764,(R (R Z2642 u119 119) u123 123),Z3758⟩,⟨Z922,(R u98 Z1950 98),Z2859,Z3898⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4022 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1202 32),(R Z2191 u59 59),Z3319⟩,⟨⟨(R Z510 u66 66),(R Z4123 u126 126),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1452,Z2362,Z3596⟩,⟨(R u95 (R u79 Z753 79) 95),(R Z1795 u97 97),Z2671,Z3795⟩,⟨(R u18 Z981 18),(R u104 Z2042 104),(R (R Z2935 u59 59) u61 61),Z3920⟩⟩,⟨⟨⟨Z307,(R Z4041 u91 91),Z307,Z307⟩,(R (R Z1282 u91 91) u93 93),Z2230,Z3392⟩,⟨⟨(R u79 Z556 79),Z4141,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u32 Z1513 32),Z2448,Z3642⟩,⟨(R u32 Z796 32),Z1855,Z2707,Z3832⟩,⟨Z1027,(R u104 Z2063 104),Z2977,(R Z3939 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3945 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1046,Z2076,Z2994⟩,⟨⟨(R u79 Z328 79),(R Z4047 u91 91),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u18 Z1297 18),Z2236,Z3441⟩,⟨⟨Z580,(R Z4151 u126 126),Z580,Z580⟩,(R (R (R Z1549 u93 93) u96 96) u126 126),(R Z2461 u40 40),Z3665⟩,⟨(R u79 Z807 79),Z1874,(R (R Z2724 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3984 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1108 82),Z2109,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z406,Z4081,Z406,Z406⟩,Z1343,(R Z2302 u61 61),Z3505⟩,⟨Z626,(R u34 Z1719 34),Z2594,Z3721⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,Z2767,Z3878⟩⟩,⟨⟨⟨Z185,Z4009,Z185,Z185⟩,(R u32 Z1184 32),(R u98 Z2161 98),(R u63 Z3266 63)⟩,⟨⟨Z455,Z4111,Z455,Z455⟩,(R u32 Z1406 32),Z2339,Z3572⟩,⟨Z689,Z1770,Z2647,Z3764⟩,⟨Z936,(R (R Z1982 u40 40) u55 55),(R (R Z2884 u40 40) u55 55),Z3906⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4028 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1232 u87 87) u96 96),Z2211,Z3327⟩,⟨⟨Z521,Z4129,Z521,Z521⟩,(R (R Z1470 u31 31) u61 61),(R Z2378 u126 126),Z3616⟩,⟨(R u95 (R u79 Z764 79) 95),(R u34 Z1813 34),Z2681,Z3806⟩,⟨(R u82 Z997 82),(R u104 Z2047 104),Z2958,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3951,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1071 u87 87) u93 93),Z2086,(R (R Z3012 u114 114) u126 126)⟩,⟨⟨(R u79 Z335 79),(R Z4053 u93 93),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1311,Z2242,Z3449⟩,⟨⟨Z591,Z4156,Z591,Z591⟩,(R u32 Z1620 32),Z2499,Z3680⟩,⟨Z814,Z1881,Z2745,Z3849⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3994,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1115 82),(R Z2116 u97 97),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4093,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3524⟩,⟨(R Z639 u15 15),(R u98 Z1736 98),Z2610,Z3733⟩,⟨(R u82 Z902 82),(R u104 (R u98 Z1932 98) 104),Z2778,Z3882⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4013,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1190 32),Z2171,(R u63 Z3270 63)⟩,⟨⟨Z486,Z4115,Z486,Z486⟩,(R u32 Z1413 32),Z2345,Z3578⟩,⟨Z718,Z1781,Z2655,Z3784⟩,⟨Z953,(R u104 Z1988 104),Z2912,Z3912⟩⟩,⟨⟨⟨Z276,(R Z4032 u87 87),Z276,Z276⟩,Z1239,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3335⟩,⟨⟨(R Z534 u15 15),Z4133,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u32 Z1501 32),(R u63 Z2385 63),Z3620⟩,⟨Z788,(R u98 Z1828 98),Z2692,Z3816⟩,⟨(R u82 Z1007 82),(R u104 Z2054 104),(R (R Z2964 u123 123) u125 125),Z3931⟩⟩⟩,⟨⟨⟨⟨Z88,Z3956,Z88,Z88⟩,(R u18 Z1082 18),Z2093,Z3085⟩,⟨⟨(R Z377 u40 40),(R Z4057 u93 93),(R Z377 u40 40),(R Z377 u40 40)⟩,(R u82 Z1323 82),Z2276,Z3489⟩,⟨⟨Z612,Z4160,Z612,Z612⟩,(R u32 (R Z1629 u31 31) 32),Z2525,Z3686⟩,⟨Z830,Z1892,(R (R Z2750 u119 119) u125 125),Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1130,(R u34 Z2125 34),Z3196⟩,⟨⟨(R u65 Z440 65),(R Z4101 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1394,(R (R Z2328 u111 111) u125 125),Z3539⟩,⟨(R u79 Z648 79),Z1751,(R (R Z2620 u55 55) u59 59),Z3745⟩,⟨(R u82 Z910 82),(R u104 (R u98 Z1943 98) 104),(R (R Z2800 u114 114) u126 126),Z3886⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4017 u87 87) u91 91),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1197 32),Z2179,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z504,Z4120,Z504,Z504⟩,(R (R Z1442 u91 91) u96 96),Z2356,Z3593⟩,⟨Z722,Z1791,Z2665,Z3791⟩,⟨(R u18 Z971 18),(R u104 Z2039 104),Z2932,Z3916⟩⟩,⟨⟨⟨Z303,(R Z4038 u91 91),Z303,Z303⟩,Z1259,Z2227,Z3357⟩,⟨⟨(R u79 Z545 79),Z4138,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1507,(R u63 Z2396 63),Z3637⟩,⟨(R u32 Z793 32),(R u98 Z1841 98),(R Z2699 u114 114),Z3828⟩,⟨Z1021,(R u104 Z2058 104),Z2969,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3960 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1094 18),Z2100,(R Z3092 u59 59)⟩,⟨⟨Z384,(R Z4062 u93 93),Z384,Z384⟩,(R u82 Z1331 82),Z2294,Z3496⟩,⟨⟨(R Z616 u108 108),(R Z4164 u126 126),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2551 18) 34),Z3706⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1899 u97 97),Z2756,Z3873⟩⟩,⟨⟨⟨Z159,Z4005,Z159,Z159⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),(R Z3201 u61 61)⟩,⟨⟨(R u65 Z447 65),Z4106,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1400 32),Z2332,Z3553⟩,⟨(R u79 Z659 79),Z1765,(R Z2643 u119 119),Z3759⟩,⟨Z924,Z1958,Z2872,Z3899⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4023 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1224,(R Z2193 u59 59),Z3321⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,Z1453,Z2364,Z3602⟩,⟨(R u95 (R u79 Z756 79) 95),(R Z1796 u97 97),Z2673,Z3799⟩,⟨(R u18 Z983 18),(R u104 Z2043 104),(R (R Z2938 u59 59) u61 61),Z3921⟩⟩,⟨⟨⟨Z310,(R Z4042 u91 91),Z310,Z310⟩,(R (R Z1287 u91 91) u93 93),Z2231,Z3395⟩,⟨⟨(R Z562 u91 91),Z4143,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u32 Z1515 32),(R Z2456 u40 40),Z3644⟩,⟨(R u32 Z797 32),Z1860,Z2710,Z3833⟩,⟨Z1037,Z2064,Z2978,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3947,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1048,Z2077,Z2995⟩,⟨⟨Z330,(R Z4048 u91 91),Z330,Z330⟩,(R u18 Z1299 18),Z2239,Z3445⟩,⟨⟨Z586,Z4153,Z586,Z586⟩,(R (R (R Z1550 u93 93) u96 96) u126 126),(R u104 Z2476 104),Z3666⟩,⟨(R u79 Z808 79),Z1875,(R (R Z2726 u55 55) u61 61),Z3842⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3985 u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1109 82),(R Z2112 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4083,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1344,Z2307,Z3512⟩,⟨Z628,(R u34 Z1720 34),Z2597,Z3722⟩,⟨(R u18 Z891 18),(R u34 Z1910 34),Z2768,Z3879⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4010,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1186,(R u98 Z2163 98),(R u63 Z3267 63)⟩,⟨⟨Z460,Z4112,Z460,Z460⟩,(R u32 Z1407 32),Z2341,Z3574⟩,⟨Z697,Z1777,Z2652,Z3765⟩,⟨Z937,(R (R Z1983 u40 40) u55 55),(R u104 Z2897 104),Z3907⟩⟩,⟨⟨⟨Z244,(R Z4029 u87 87),Z244,Z244⟩,(R (R Z1233 u87 87) u96 96),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3328⟩,⟨⟨Z522,Z4130,Z522,Z522⟩,(R (R Z1471 u31 31) u61 61),(R Z2379 u126 126),Z3617⟩,⟨(R u95 (R u79 Z767 79) 95),(R u34 Z1814 34),Z2682,Z3808⟩,⟨(R u82 Z998 82),(R u104 Z2051 104),(R (R Z2959 u123 123) u125 125),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3952,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1076,Z2088,(R (R Z3016 u114 114) u126 126)⟩,⟨⟨(R u79 Z341 79),(R Z4054 u93 93),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u82 Z1316 82),Z2243,Z3452⟩,⟨⟨Z593,(R Z4157 u126 126),Z593,Z593⟩,(R u32 Z1623 32),Z2511,Z3682⟩,⟨Z816,Z1886,(R (R Z2747 u119 119) u125 125),Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3995,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1120 82),Z2117,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4095,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1364 u31 31) u59 59),(R Z2324 u111 111),Z3525⟩,⟨(R Z640 u15 15),(R u98 Z1739 98),(R (R Z2615 u55 55) u59 59),Z3735⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),Z2782,Z3883⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4014,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1191 32),Z2172,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z489,Z4116,Z489,Z489⟩,Z1436,Z2348,Z3579⟩,⟨Z719,Z1782,Z2656,Z3786⟩,⟨(R (R Z964 u87 87) u91 91),(R u104 Z1991 104),Z2920,Z3913⟩⟩,⟨⟨⟨Z287,(R (R Z4033 u87 87) u126 126),Z287,Z287⟩,Z1247,(R (R Z2222 u111 111) u123 123),Z3337⟩,⟨⟨(R u79 Z539 79),Z4135,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u32 Z1502 32),(R u63 Z2388 63),Z3632⟩,⟨(R u32 Z789 32),(R u98 Z1829 98),(R Z2694 u114 114),Z3823⟩,⟨(R u82 Z1010 82),(R u104 Z2055 104),Z2965,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3957,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1083 18),Z2094,Z3086⟩,⟨⟨(R Z378 u40 40),(R Z4059 u93 93),(R Z378 u40 40),(R Z378 u40 40)⟩,(R u82 Z1325 82),Z2277,Z3491⟩,⟨⟨(R Z613 u108 108),(R Z4161 u126 126),(R Z613 u108 108),(R Z613 u108 108)⟩,(R u32 (R Z1630 u31 31) 32),(R (R Z2537 u97 97) u114 114),Z3697⟩,⟨(R u18 (R u1 Z833 1) 18),Z1893,(R (R Z2752 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨Z139,Z3999,Z139,Z139⟩,Z1132,(R u34 Z2128 34),(R Z3198 u61 61)⟩,⟨⟨(R u65 Z441 65),Z4103,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1395 32),Z2329,Z3540⟩,⟨Z651,Z1752,Z2623,Z3749⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u104 (R u98 Z1944 98) 104),(R (R Z2804 u114 114) u126 126),Z3895⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4018 u87 87) u93 93),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1199 32),Z2183,Z3317⟩,⟨⟨(R Z507 u66 66),Z4121,(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1443 u91 91) u96 96),Z2357,Z3594⟩,⟨Z723,Z1792,Z2666,Z3792⟩,⟨(R u18 Z973 18),(R u104 Z2040 104),(R (R Z2933 u59 59) u61 61),(R Z3917 u126 126)⟩⟩,⟨⟨⟨Z304,(R Z4039 u91 91),Z304,Z304⟩,Z1260,Z2228,Z3384⟩,⟨⟨Z547,Z4139,Z547,Z547⟩,Z1510,(R u63 Z2399 63),Z3639⟩,⟨(R u32 Z794 32),Z1852,Z2700,Z3829⟩,⟨Z1023,(R u104 Z2059 104),Z2971,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3981 u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1095 18),Z2102,(R Z3093 u59 59)⟩,⟨⟨(R u104 Z386 104),(R Z4063 u93 93),(R u104 Z386 104),(R u104 Z386 104)⟩,(R u82 Z1332 82),(R Z2297 u61 61),Z3498⟩,⟨⟨(R Z617 u108 108),Z4165,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2557 18) 34),Z3716⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1900 u97 97),Z2757,Z3874⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4006,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),(R u63 Z3235 63)⟩,⟨⟨(R u65 Z449 65),Z4108,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1401 32),Z2333,Z3559⟩,⟨(R Z669 u93 93),Z1766,(R Z2644 u123 123),Z3760⟩,⟨Z926,Z1971,(R (R Z2880 u40 40) u55 55),(R Z3900 u87 87)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4024 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1227,(R Z2194 u59 59),Z3323⟩,⟨⟨Z515,Z4125,Z515,Z515⟩,Z1455,Z2368,Z3613⟩,⟨(R u95 (R u79 Z758 79) 95),Z1799,Z2678,Z3800⟩,⟨(R u18 Z985 18),(R u104 Z2044 104),Z2946,(R Z3922 u87 87)⟩⟩,⟨⟨⟨Z316,(R Z4044 u91 91),Z316,Z316⟩,Z1288,Z2232,Z3422⟩,⟨⟨Z565,Z4145,Z565,Z565⟩,(R u32 Z1516 32),Z2458,Z3651⟩,⟨(R Z799 u15 15),Z1866,Z2719,Z3835⟩,⟨Z1038,Z2065,Z2989,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1059,Z2080,Z3001⟩,⟨⟨(R u79 Z331 79),(R (R Z4049 u91 91) u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u18 Z1303 18),Z2240,Z3446⟩,⟨⟨Z588,Z4154,Z588,Z588⟩,(R u32 Z1617 32),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3668⟩,⟨(R u79 Z810 79),Z1877,Z2732,Z3847⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3986 u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1113 82),(R Z2114 u97 97),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4085,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1349,Z2311,Z3517⟩,⟨Z637,(R u34 (R Z1729 u2 2) 34),Z2598,Z3724⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1911 34),Z2769,Z3880⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4011,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 Z1187 32),(R Z2166 u108 108),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z471,(R Z4113 u126 126),Z471,Z471⟩,(R u32 Z1411 32),Z2343,Z3575⟩,⟨Z702,Z1778,Z2653,Z3773⟩,⟨Z938,(R Z1984 u55 55),(R u104 Z2904 104),Z3908⟩⟩,⟨⟨⟨Z262,(R Z4030 u87 87),Z262,Z262⟩,Z1235,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3331⟩,⟨⟨Z528,Z4131,Z528,Z528⟩,(R (R Z1473 u31 31) u61 61),(R Z2380 u126 126),Z3618⟩,⟨(R (R u79 Z772 79) u111 111),(R Z1824 u40 40),Z2690,Z3809⟩,⟨(R u82 Z999 82),(R u104 Z2052 104),(R (R Z2960 u123 123) u125 125),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3953,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1077 18),Z2089,(R (R Z3017 u114 114) u126 126)⟩,⟨⟨(R u79 Z344 79),(R Z4055 u93 93),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u82 Z1319 82),Z2247,Z3471⟩,⟨⟨Z594,Z4158,Z594,Z594⟩,(R u32 (R Z1627 u31 31) 32),Z2512,Z3683⟩,⟨Z818,Z1887,(R (R Z2748 u119 119) u125 125),Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3996,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),(R u34 Z2119 34),Z3194⟩,⟨⟨(R u1 Z426 1),Z4097,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3536⟩,⟨(R u79 Z645 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2616 u55 55) u59 59),Z3738⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),Z2783,Z3884⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4015 u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1192,Z2174,(R u63 Z3272 63)⟩,⟨⟨Z497,Z4118,Z497,Z497⟩,Z1440,Z2349,Z3589⟩,⟨Z720,Z1789,Z2657,Z3787⟩,⟨(R (R Z965 u87 87) u91 91),Z1997,Z2921,Z3914⟩⟩,⟨⟨⟨Z288,(R (R Z4034 u91 91) u93 93),Z288,Z288⟩,Z1248,Z2224,Z3339⟩,⟨⟨Z542,Z4136,Z542,Z542⟩,(R u32 Z1503 32),(R u63 Z2390 63),Z3633⟩,⟨Z790,(R u104 (R u98 Z1837 98) 104),(R Z2696 u114 114),Z3826⟩,⟨(R u82 Z1011 82),(R u104 Z2056 104),Z2966,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3958,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1087 18),Z2096,Z3087⟩,⟨⟨(R Z379 u40 40),(R Z4060 u93 93),(R Z379 u40 40),(R Z379 u40 40)⟩,(R u82 Z1328 82),Z2281,Z3493⟩,⟨⟨(R Z614 u108 108),Z4162,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u32 (R Z1631 u31 31) 32),(R (R Z2538 u97 97) u114 114),Z3703⟩,⟨(R u18 (R u1 Z836 1) 18),Z1894,Z2753,Z3866⟩⟩,⟨⟨⟨Z146,Z4000,Z146,Z146⟩,Z1141,(R u34 Z2131 34),(R Z3199 u61 61)⟩,⟨⟨(R u65 Z443 65),Z4104,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1398,Z2330,Z3542⟩,⟨Z653,Z1763,(R (R Z2641 u119 119) u123 123),Z3756⟩,⟨Z917,(R u98 Z1948 98),(R (R Z2805 u114 114) u126 126),Z3896⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4020 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 Z1200 32),Z2185,Z3318⟩,⟨⟨(R Z509 u66 66),Z4122,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1445 u91 91) u96 96),Z2359,Z3595⟩,⟨(R u79 Z751 79),(R Z1794 u97 97),Z2670,Z3794⟩,⟨(R u18 Z974 18),(R u104 Z2041 104),(R (R Z2934 u59 59) u61 61),Z3918⟩⟩,⟨⟨⟨Z306,(R Z4040 u91 91),Z306,Z306⟩,Z1271,Z2229,Z3388⟩,⟨⟨(R u79 Z551 79),(R Z4140 u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u32 Z1512 32),Z2435,Z3641⟩,⟨Z795,Z1854,Z2706,Z3830⟩,⟨Z1025,(R u104 Z2060 104),Z2972,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3982 u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1103 82),Z2103,(R Z3094 u59 59)⟩,⟨⟨(R u104 Z399 104),(R (R Z4064 u93 93) u126 126),(R u104 Z399 104),(R u104 Z399 104)⟩,(R u82 Z1334 82),(R Z2299 u61 61),Z3500⟩,⟨⟨Z618,(R Z4166 u126 126),Z618,Z618⟩,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2560 18) 34),Z3718⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1901 u97 97),Z2761,Z3875⟩⟩,⟨⟨⟨Z172,Z4007,Z172,Z172⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z450 65),Z4109,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1403,Z2335,Z3561⟩,⟨Z674,Z1768,(R (R Z2645 u119 119) u123 123),Z3762⟩,⟨Z934,Z1976,(R Z2881 u55 55),(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4025 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1229 u87 87) u96 96),(R Z2195 u59 59),Z3324⟩,⟨⟨Z516,Z4127,Z516,Z516⟩,Z1464,Z2370,Z3614⟩,⟨(R u79 Z761 79),(R u34 Z1801 34),Z2679,Z3801⟩,⟨(R u18 Z986 18),(R u104 Z2045 104),Z2947,(R Z3923 u91 91)⟩⟩,⟨⟨⟨Z319,(R Z4045 u91 91),Z319,Z319⟩,(R u18 Z1290 18),Z2233,Z3424⟩,⟨⟨Z571,Z4147,Z571,Z571⟩,Z1525,(R Z2459 u40 40),Z3654⟩,⟨(R u79 Z804 79),Z1867,(R (R Z2721 u55 55) u61 61),Z3837⟩,⟨Z1039,Z2067,Z2990,(R Z3943 u87 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
