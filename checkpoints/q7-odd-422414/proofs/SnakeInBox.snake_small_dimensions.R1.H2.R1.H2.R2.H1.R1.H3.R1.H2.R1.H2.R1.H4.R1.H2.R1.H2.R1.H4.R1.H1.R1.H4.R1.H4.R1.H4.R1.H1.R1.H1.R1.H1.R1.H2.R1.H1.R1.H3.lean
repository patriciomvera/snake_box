import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2575931 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 10469269532) (lf 155659) (lf 155659)) (lf 123705863938201) (lf 1876181) (lf 1071986469458690250)) (node (node (lf 112710479126669) (lf 15369420854) (lf 112710479126669) (lf 112710479126669)) (lf 15637749897) (lf 6510223377) (lf 1693419988130136120)) (node (node (lf 30238247673863) (lf 131956428636256) (lf 30238247673863) (lf 30238247673863)) (lf 106114751766673) (lf 66526963769431) (lf 3162411)) (node (lf 1286173) (lf 66524279021593) (lf 123710025212121) (lf 3424615))) (node (node (node (lf 1543626759) (lf 136349911810076) (lf 1543626759) (lf 1543626759)) (lf 811043) (lf 7047028807) (lf 1080994217999302828)) (node (node (lf 96217938927759) (lf 133053390143546) (lf 96217938927759) (lf 96217938927759)) (lf 1417261) (lf 1080987069898621072) (lf 942171)) (node (node (lf 118208171532435) (lf 136355146301546) (lf 118208171532435) (lf 118208171532435)) (lf 133602810945683) (lf 136903762043081) (lf 3424567)) (node (lf 1288047087694594062) (lf 136902151184537) (lf 8929260084949279064226) (lf 3375481))) (node (node (node (lf 84122371432583) (lf 11678277678) (lf 84122371432583) (lf 84122371432583)) (lf 1026919682631073954) (lf 8560262142083443769480) (lf 132507057856689)) (node (node (lf 114909770817673) (lf 737347) (lf 114909770817673) (lf 114909770817673)) (lf 1360113478899417126) (lf 14832804051) (lf 3285391)) (node (lf 119307817394327) (lf 16443154611) (lf 51133398212635) (lf 3342661)) (node (lf 18144022470681) (lf 12550774941) (lf 128108608643239) (lf 100065222246416))) (node (node (node (lf 5033517067) (lf 16644333688) (lf 5033517067) (lf 5033517067)) (lf 8486285992611741450374) (lf 15906513101) (lf 134156727763122)) (node (node (lf 10403111059) (lf 131955757547606) (lf 10403111059) (lf 10403111059)) (lf 35737416622097) (lf 119311441748119) (lf 3326235)) (node (lf 50029859659795) (lf 100617327796375) (lf 68725987057693) (lf 3539287)) (node (lf 35736342700049) (lf 614467) (lf 132506789404841) (lf 10939990040)))) (node (node (node (node (lf 1138823) (lf 105563585773596) (lf 1138823) (lf 1138823)) (lf 106113677861009) (lf 6912811079) (lf 1071985919098699946)) (node (node (lf 25840603766799) (lf 133053121708086) (lf 25840603766799) (lf 25840603766799)) (lf 102816082665643) (lf 62128917192721) (lf 136905641107641)) (node (node (lf 47832447049751) (lf 15705350250) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607913) (lf 66526963769429) (lf 3359023)) (node (lf 10805813403) (lf 136901614297269) (lf 123710025113761) (lf 3309929))) (node (node (node (lf 9597689991) (lf 102265185058846) (lf 9597689991) (lf 9597689991)) (lf 1859747) (lf 7047159881) (lf 16040943847)) (node (node (lf 783705509597364358) (lf 117660629778496) (lf 783705509597364358) (lf 783705509597364358)) (lf 11879686315) (lf 50033618214931) (lf 745531)) (node (node (lf 118209782210711) (lf 16107143280) (lf 118209782210711) (lf 118209782210711)) (lf 133603213598867) (lf 123709622493337) (lf 3178809)) (node (lf 122606352326811) (lf 9150449853405433594008) (lf 893029) (lf 3539321))) (node (node (node (lf 92919001391241) (lf 12886237248) (lf 92919001391241) (lf 92919001391241)) (lf 100617059377319) (lf 6107521035) (lf 1085498367919587504)) (node (node (lf 7674638256168252850316) (lf 15436636262) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524510375) (lf 16443449557) (lf 3449251)) (node (lf 6789122479188201341064) (lf 1482901) (lf 6107521051) (lf 3244363)) (node (lf 18144022437905) (lf 102266662387868) (lf 127008828350631) (lf 13087408144))) (node (node (node (lf 10403045515) (lf 13087653934) (lf 10403045515) (lf 10403045515)) (lf 3825541159) (lf 15906480269) (lf 68727597867093)) (node (node (lf 14161240211) (lf 15033172058) (lf 14161240211) (lf 14161240211)) (lf 62126769446929) (lf 122609976631495) (lf 3408159)) (node (lf 87421711769747) (lf 100617260679318) (lf 123160135106716) (lf 3375457)) (node (lf 88521357631641) (lf 1663171) (lf 136905372803241) (lf 13087473688)))) (node (node (node (node (lf 1204363) (lf 10469720092) (lf 1204363) (lf 1204363)) (lf 8264866511433774596240) (lf 127008023060679) (lf 68727060930605)) (node (node (lf 3154239499) (lf 13087752250) (lf 3154239499) (lf 3154239499)) (lf 129205167038635) (lf 132506252353737) (lf 136905573990584)) (node (node (lf 118207768879251) (lf 1015909) (lf 118207768879251) (lf 118207768879251)) (lf 8855301943827497320616) (lf 66526963769369) (lf 3506479)) (node (lf 14832345243) (lf 101717107875993) (lf 1013431976714764448) (lf 3441009))) (node (node (node (lf 11208351879) (lf 10603937822) (lf 11208351879) (lf 11208351879)) (lf 1417379) (lf 15638012103) (lf 1974385)) (node (node (lf 1187857) (lf 15369502784) (lf 1187857) (lf 1187857)) (lf 1450157) (lf 133605092909203) (lf 1711436585663037532)) (node (lf 7896026202252887867526) (lf 1482805) (lf 136904298930329) (lf 3473729)) (node (lf 122606218076303) (lf 12550824107) (lf 1941733) (lf 3416479))) (node (node (node (lf 900812294115631238) (lf 1335386) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005875314855) (lf 7315497035) (lf 1990771)) (node (node (lf 1812127763) (lf 16241942642) (lf 1812127763) (lf 1812127763)) (lf 792729753094504590) (lf 16443416725) (lf 3383707)) (node (lf 7969822190145161576584) (lf 31339772698647) (lf 53332555817037) (lf 3457359)) (node (lf 53328528793617) (lf 175926222979104) (lf 1071984270166769830) (lf 126453501706256))) (node (node (node (lf 13624369291) (lf 131953073193006) (lf 13624369291) (lf 13624369291)) (lf 12416524455) (lf 183623811153934) (lf 136905641320629)) (node (node (lf 99516339658901) (lf 15704342618) (lf 99516339658901) (lf 99516339658901)) (lf 97318524526737) (lf 8191327264458147414166) (lf 3522847)) (node (lf 102814874558603) (lf 35737953558569) (lf 15101321375) (lf 3490145)) (node (lf 88521357598865) (lf 1646787) (lf 9150634525732254580904) (lf 15369175064)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (lf 8265006124671490523280) (lf 963880284776317062) (lf 132507057873069)) (node (node (lf 87420906365067) (lf 15369453626) (lf 87420906365067) (lf 87420906365067)) (lf 129205167022219) (lf 1080987069898653896) (lf 1024107)) (node (node (lf 100615582834823) (lf 136354877866086) (lf 100615582834823) (lf 100615582834823)) (lf 92487031319405306755432466) (lf 119311441764505) (lf 3277107)) (node (lf 14832345237) (lf 136902151184565) (lf 1859683) (lf 3539313))) (node (node (node (lf 13356032135) (lf 131951999451166) (lf 13356032135) (lf 13356032135)) (lf 1876137) (lf 14027399305) (lf 1657386792527724592)) (node (node (lf 114908697059465) (lf 133053792796736) (lf 114908697059465) (lf 114908697059465)) (lf 1941677) (lf 5973385299) (lf 3187075)) (node (lf 84628054252200188107210760) (lf 7852171285) (lf 9150562459341049888920) (lf 3178821)) (node (lf 999887088878043278) (lf 12953542837) (lf 1612345848116297766) (lf 86871082516496))) (node (node (node (lf 2885804043) (lf 16107044899) (lf 2885804043) (lf 2885804043)) (lf 127005338427527) (lf 14832738507) (lf 134706483585203)) (node (node (lf 5570256915) (lf 14362034262) (lf 5570256915) (lf 5570256915)) (lf 1071952929991475342) (lf 1540279456911376406) (lf 3178773)) (node (lf 17044376608779) (lf 1396146674501730326) (lf 68725987057749) (lf 3359063)) (node (lf 53328528777241) (lf 12953526433) (lf 66527500755017) (lf 136349106503696))) (node (node (node (lf 24740957921293) (lf 13087719478) (lf 24740957921293) (lf 24740957921293)) (lf 11879653513) (lf 6510223437) (lf 1117027413064843444)) (node (node (lf 1237015) (lf 1015898) (lf 1237015) (lf 1237015)) (lf 132503030849705) (lf 999917328870719638) (lf 3260709)) (node (lf 837756402579759250) (lf 66524279136281) (lf 1585320401323098192) (lf 3260771)) (node (lf 123705863954577) (lf 1745097) (lf 131407546245291) (lf 133051108442136))))) (node (node (node (node (node (lf 286731) (lf 10940022812) (lf 286731) (lf 286731)) (lf 106113677893777) (lf 1026937276964864194) (lf 1071986469458690218)) (node (node (lf 918828891648401546) (lf 126456051843126) (lf 918828891648401546) (lf 918828891648401546)) (lf 8560118009301034123400) (lf 7583965201) (lf 1693419987324829752)) (node (node (lf 47832447000599) (lf 133055940280416) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607917) (lf 53332287348761) (lf 3244331)) (node (lf 10478164982626875818004) (lf 94300641436780481642561560) (lf 123710025212113) (lf 3457383))) (node (node (node (lf 2617368583) (lf 10469998620) (lf 2617368583) (lf 2617368583)) (lf 1368227) (lf 4899528713) (lf 16175194347)) (node (node (lf 96217938911371) (lf 136351925076026) (lf 96217938911371) (lf 96217938911371)) (lf 3288703019) (lf 1728595) (lf 942139)) (node (node (lf 118209782145171) (lf 15704490090) (lf 118209782145171) (lf 118209782145171)) (lf 102816619585683) (lf 119311441666201) (lf 3473719)) (node (lf 1288047087694561294) (lf 136901614182553) (lf 8929278099347788546210) (lf 3424633))) (node (node (node (lf 92919001325703) (lf 12215148598) (lf 92919001325703) (lf 92919001325703)) (lf 1368103) (lf 1663051) (lf 132507057660081)) (node (node (lf 6493974569610265067656) (lf 1597530) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1360113478899417102) (lf 16443416787) (lf 3293443)) (node (lf 101715094462601) (lf 1515701) (lf 6241869851) (lf 3211591)) (node (lf 18144022470673) (lf 12953493661) (lf 131407277777063) (lf 102264245534736))) (node (node (node (lf 10403029131) (lf 1015843) (lf 10403029131) (lf 10403029131)) (lf 8486322021408760414342) (lf 14027432077) (lf 133605831098546)) (node (node (lf 12013723795) (lf 133055269191766) (lf 12013723795) (lf 12013723795)) (lf 62126769446959) (lf 122610110881991) (lf 3391773)) (node (lf 50029859659787) (lf 101167352135846) (lf 123709890928797) (lf 3277145)) (node (lf 53328528744465) (lf 680003) (lf 136904835915977) (lf 100065759117336)))) (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (lf 123705863905425) (lf 6912925767) (lf 1941613)) (node (node (lf 2080514063) (lf 136351656640566) (lf 2080514063) (lf 2080514063)) (lf 96218878664843) (lf 132506252353741) (lf 136904835801273)) (node (node (lf 84023517546404981246148614) (lf 16107044965) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 132503030800529) (lf 53332287332377) (lf 3408175)) (node (lf 10537361557) (lf 106115288719529) (lf 123709890961569) (lf 3244397))) (node (node (node (lf 10134560903) (lf 105563719991326) (lf 10134560903) (lf 10134560903)) (lf 827437) (lf 5973286921) (lf 16040943791)) (node (node (lf 783713206245908618) (lf 12885639232) (lf 783713206245908618) (lf 783713206245908618)) (lf 1417387) (lf 102158438020455122562727954) (lf 8389566573)) (node (node (lf 118209782145159) (lf 136355683172466) (lf 118209782145159) (lf 118209782145159)) (lf 6863008549520194945170) (lf 136903762026649) (lf 3350935)) (node (lf 122606352326807) (lf 9150449853405433495704) (lf 958565) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 1597603) (lf 110511187435657) (lf 110511187435657)) (lf 96218610196615) (lf 99740291233316286277107722) (lf 1085498367919390896)) (node (node (lf 7674638256168252850312) (lf 15705071722) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524477583) (lf 14564368533) (lf 3482023)) (node (lf 7969714099905612644488) (lf 2007221) (lf 12765561280206010400794) (lf 3342667)) (node (lf 35736342749209) (lf 105565197271196) (lf 1071984270166999238) (lf 117657408552976))) (node (node (node (lf 11476787339) (lf 11677679662) (lf 11476787339) (lf 11476787339)) (lf 2751782921) (lf 8707854109071898132620) (lf 68727597867061)) (node (node (lf 14161436819) (lf 827482) (lf 14161436819) (lf 14161436819)) (lf 91882494582086001678942224) (lf 122609976631447) (lf 3440927)) (node (lf 87421711769739) (lf 1515577) (lf 123160135041180) (lf 3408225)) (node (lf 88521357631633) (lf 1728707) (lf 132506789159081) (lf 117657945423896)))) (node (node (node (node (lf 1335435) (lf 123155772080156) (lf 1335435) (lf 1335435)) (lf 8265006124671624773784) (lf 118210990497927) (lf 110016382146554406048989228)) (node (node (lf 25840603750407) (lf 117660227125306) (lf 25840603750407) (lf 25840603750407)) (lf 102816082649227) (lf 123709085524113) (lf 136904768684216)) (node (node (lf 87421443301511) (lf 1876092) (lf 87421443301511) (lf 87421443301511)) (lf 8855234388183685070992) (lf 103972048137830297449857048) (lf 3522863)) (node (lf 10805813397) (lf 136901614297257) (lf 1013431976714698912) (lf 3457393))) (node (node (node (lf 13355835527) (lf 123155906297886) (lf 13355835527) (lf 13355835527)) (lf 1482915) (lf 13490512009) (lf 62129454063665)) (node (node (lf 82209907429036952849072136) (lf 126456722931776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879686285) (lf 963886882651390098) (lf 1958111)) (node (lf 7896026205551422750854) (lf 3825639475) (lf 136903761928345) (lf 3506497)) (node (lf 122606218043535) (lf 12550824091) (lf 2007269) (lf 3383707))) (node (node (node (lf 900812294652502150) (lf 15033720928) (lf 900812294652502150) (lf 900812294652502150)) (lf 127004935774343) (lf 5436448781) (lf 7852679219)) (node (node (lf 3422740499) (lf 16644595832) (lf 3422740499) (lf 3422740499)) (lf 1071953480082866342) (lf 1761367) (lf 3326217)) (node (lf 7969822190145161560200) (lf 11437233557518980268054) (lf 68725987057755) (lf 3490127)) (node (lf 53330676293663) (lf 175926222913568) (lf 1071983720075411622) (lf 128652524994576))) (node (node (node (lf 13624500363) (lf 11677958190) (lf 13624500363) (lf 13624500363)) (lf 11342766217) (lf 183623811121166) (lf 134706483601589)) (node (node (lf 117108525703317) (lf 16107044954) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849709) (lf 999917878962176150) (lf 3178789)) (node (lf 102815008776339) (lf 35737953558553) (lf 14967038111) (lf 3514795)) (node (lf 106113677910169) (lf 1679555) (lf 9150666052578913616040) (lf 126454038577176)))) (node (node (node (node (lf 873787397950750854) (lf 128653330300956) (lf 873787397950750854) (lf 873787397950750854)) (lf 319523) (lf 1035937878814244998) (lf 130307900154029)) (node (node (lf 96216999387275) (lf 126456320278586) (lf 96216999387275) (lf 96216999387275)) (lf 6862972516324592599178) (lf 1008921229187940496) (lf 1024091)) (node (node (lf 118207768879239) (lf 15436054630) (lf 118207768879239) (lf 118207768879239)) (lf 102816619602099) (lf 123709622509769) (lf 3309875)) (node (lf 8117288054694580748428) (lf 136901614280857) (lf 106994141370980030466244642) (lf 3309941))) (node (node (node (lf 7305658333200028598407) (lf 133051511095326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482925) (lf 15638143177) (lf 1657386792259289136)) (node (node (lf 114909770817679) (lf 136352327729216) (lf 114909770817679) (lf 114909770817679)) (lf 15906218125) (lf 6241853525) (lf 3195139)) (node (lf 119307280507029) (lf 12416622771) (lf 9150593986187708924056) (lf 3195205)) (node (lf 999887088878010510) (lf 12953542829) (lf 1612345848116068390) (lf 9663963152))) (node (node (node (lf 5033287691) (lf 16107462768) (lf 5033287691) (lf 5033287691)) (lf 127005875298439) (lf 15906480331) (lf 133605898215603)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 1540278906820018198) (lf 3211543)) (node (lf 32437673631771) (lf 1396146124410372118) (lf 53332555767837) (lf 3424599)) (node (lf 35736342732817) (lf 12953460897) (lf 108807751488355205353373736) (lf 9664692240))) (node (node (node (lf 86321394720907) (lf 117659958689846) (lf 86321394720907) (lf 86321394720907)) (lf 15637815465) (lf 7583965261) (lf 2039929)) (node (node (lf 30238247673875) (lf 15369764960) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783057) (lf 1777753) (lf 3309861)) (node (lf 837756402579759242) (lf 35737953542169) (lf 1585320401323098144) (lf 3309923)) (node (lf 123708011454623) (lf 1876169) (lf 130307900334251) (lf 136349643374616))))) (node (node (node (node (node (lf 286739) (lf 100066027552796) (lf 286739) (lf 286739)) (lf 123705863938193) (lf 1630279) (lf 1071986469458493610)) (node (node (lf 918828892453707914) (lf 128655075131446) (lf 918828892453707914) (lf 918828892453707914)) (lf 1400875) (lf 53331750395921) (lf 136905641238745)) (node (node (lf 30238650327059) (lf 136354475212896) (lf 30238650327059) (lf 30238650327059)) (lf 132503030833297) (lf 66526426882121) (lf 3309867)) (node (lf 10478164982626875817996) (lf 106115288719541) (lf 123710025179345) (lf 3506535))) (node (node (node (lf 2617434119) (lf 10940039198) (lf 2617434119) (lf 2617434119)) (lf 1400995) (lf 5973352521) (lf 16175194343)) (node (node (lf 96217938911367) (lf 12483264570) (lf 96217938911367) (lf 96217938911367)) (lf 7315234859) (lf 50033618231379) (lf 876635)) (node (node (lf 100615985488007) (lf 133057014022256) (lf 100615985488007) (lf 100615985488007)) (lf 133603213631667) (lf 136903762043033) (lf 3506487)) (node (lf 1288046537603203086) (lf 7084382990303170461848) (lf 827491) (lf 3449251))) (node (node (node (lf 110511187370119) (lf 12483584058) (lf 110511187370119) (lf 110511187370119)) (lf 56628540203047) (lf 6107537483) (lf 132506789224625)) (node (node (lf 7674566190327676371080) (lf 15033983072) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1360113478899384334) (lf 14295916693) (lf 3326211)) (node (lf 101715631349897) (lf 12416622741) (lf 6107586635) (lf 3342663)) (node (lf 35736342749213) (lf 12953428125) (lf 128108608413863) (lf 105562780467216))) (node (node (node (lf 11476770955) (lf 1335420) (lf 11476770955) (lf 11476770955)) (lf 8486322024707295297670) (lf 15906611405) (lf 2007157)) (node (node (lf 14161207443) (lf 136353804124246) (lf 14161207443) (lf 14161207443)) (lf 62125695688721) (lf 122610110881943) (lf 3522845)) (node (lf 50031738740763) (lf 101167352135830) (lf 123709890863261) (lf 3391835)) (node (lf 53330676293657) (lf 811075) (lf 136904835915945) (lf 102264782405656)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (lf 123708011454617) (lf 5839052807) (lf 68727060930667)) (node (node (lf 3154255887) (lf 12214829110) (lf 3154255887) (lf 3154255887)) (lf 129204361732267) (lf 123709085556881) (lf 136905574121688)) (node (node (lf 87421443301523) (lf 16242221170) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607889) (lf 66526963769417) (lf 3440943)) (node (lf 121506572230805) (lf 106115288719513) (lf 123709622460577) (lf 3285391))) (node (node (node (lf 11208302727) (lf 13087522846) (lf 11208302727) (lf 11208302727)) (lf 10773348927599370633250) (lf 14027399367) (lf 16040911023)) (node (node (lf 783713206245908614) (lf 123158187999296) (lf 783713206245908614) (lf 783713206245908614)) (lf 11611234445) (lf 133605092925651) (lf 8389566557)) (node (node (lf 6715326495144419672198) (lf 16241361010) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8929043885775664726162) (lf 136904298930377) (lf 3375425)) (node (lf 122606352326799) (lf 9150449853405299277976) (lf 1876195) (lf 3219847))) (node (node (node (lf 110512261177481) (lf 14362632278) (lf 110512261177481) (lf 110512261177481)) (lf 127005338443943) (lf 129206375243915) (lf 1085498367650955440)) (node (node (lf 7674638256168252833928) (lf 16107724912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 131403519221927) (lf 16443482325) (lf 3514795)) (node (lf 7969822190145161576596) (lf 16443154581) (lf 1810525) (lf 3359055)) (node (lf 53328528793625) (lf 1581121) (lf 1071984270166999206) (lf 9664413712))) (node (node (node (lf 13624270987) (lf 123156980039726) (lf 13624270987) (lf 13624270987)) (lf 3825606697) (lf 5436432455) (lf 112434676543674628493180980)) (node (node (lf 10182981059645284720658) (lf 1876058) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 91882494649641645356941328) (lf 122609976533143) (lf 3473695)) (node (lf 102815008792731) (lf 35737953558581) (lf 121510263619740) (lf 3440993)) (node (lf 106113677910173) (lf 1859779) (lf 136904835670185) (lf 10201284632)))) (node (node (node (node (lf 1597579) (lf 10469810204) (lf 1597579) (lf 1597579)) (lf 8265006124671624773776) (lf 127008023044231) (lf 110016824868412175078228012)) (node (node (lf 2080497671) (lf 12482986042) (lf 2080497671) (lf 2080497671)) (lf 129205167055019) (lf 132505178546321) (lf 1121530463204868280)) (node (node (lf 100615985504407) (lf 131956831289446) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827363070096) (lf 123709622509781) (lf 3178801)) (node (lf 10537312397) (lf 136901614297241) (lf 1013431976446263456) (lf 3482023))) (node (node (node (lf 11208417415) (lf 15369224222) (lf 11208417415) (lf 11208417415)) (lf 1417385) (lf 14564335817) (lf 1657386792527921232)) (node (node (lf 88520417992841) (lf 128655746220096) (lf 88520417992841) (lf 88520417992841)) (lf 15906250925) (lf 1089987672217763986) (lf 1949918)) (node (lf 1253401) (lf 7852171315) (lf 9150593986187843240136) (lf 3522881)) (node (lf 720663361889681550) (lf 12550758555) (lf 1892455) (lf 83572547584016))) (node (node (node (lf 1138699) (lf 15436374118) (lf 1138699) (lf 1138699)) (lf 100617059360903) (lf 7315628109) (lf 134706483716307)) (node (node (lf 5570224147) (lf 1015875) (lf 5570224147) (lf 5570224147)) (lf 1071953480082866318) (lf 1540279456911474758) (lf 3457297)) (node (lf 1269787) (lf 1396146674501828646) (lf 53332555816989) (lf 3539279)) (node (lf 18143888220177) (lf 1441187618644951072) (lf 1908841) (lf 131951059927056))) (node (node (node (lf 7453250302387237781643) (lf 102266795671606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15637749927) (lf 183623408467982) (lf 136905641074869)) (node (node (lf 954862087250813074) (lf 16241279066) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751783081) (lf 972895731106496662) (lf 3195173)) (node (lf 102815008776331) (lf 66524816023607) (lf 123160269340830) (lf 3539297)) (node (lf 123705863954585) (lf 1745091) (lf 1925227) (lf 128653061865496)))) (node (node (node (node (lf 2617319431) (lf 131951865233436) (lf 2617319431) (lf 2617319431)) (lf 352291) (lf 1035945575395639430) (lf 132507057627309)) (node (node (lf 87420906365063) (lf 128655343566906) (lf 87420906365063) (lf 87420906365063)) (lf 8633859947400709554314) (lf 1080978823225868432) (lf 1024059)) (node (node (lf 118209782161559) (lf 131957099724906) (lf 118209782161559) (lf 118209782161559)) (lf 133602945179827) (lf 136904298930391) (lf 3326259)) (node (lf 1302559) (lf 106115288604825) (lf 133606435250403) (lf 3342709))) (node (node (node (lf 1122313) (lf 136350046027806) (lf 1122313) (lf 1122313)) (lf 1876141) (lf 14564270217) (lf 132507192074449)) (node (node (lf 114909770817677) (lf 12885917760) (lf 114909770817677) (lf 114909770817677)) (lf 1433647) (lf 7852433429) (lf 3227907)) (node (lf 88520954929289) (lf 1482931) (lf 6241869907) (lf 3227973)) (node (lf 999886538786652302) (lf 12953542813) (lf 1612345298024710182) (lf 10939924496))) (node (node (node (lf 2885902347) (lf 16241279011) (lf 2885902347) (lf 2885902347)) (lf 6715398561535624495238) (lf 13758980237) (lf 134156727894226)) (node (node (lf 10403094675) (lf 15369683030) (lf 10403094675) (lf 10403094675)) (lf 35737416622125) (lf 122610110882003) (lf 3522841)) (node (lf 50029859676187) (lf 101717107957927) (lf 68725987057741) (lf 3473751)) (node (lf 53328528777233) (lf 106115221553312) (lf 136905372803303) (lf 85772107743256))) (node (node (node (lf 95117487743115) (lf 12214550582) (lf 95117487743115) (lf 95117487743115)) (lf 12416524425) (lf 6510223433) (lf 1693419988130267224)) (node (node (lf 30238650343447) (lf 126458870415456) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607919) (lf 53332287348821) (lf 3326245)) (node (lf 837755303000948874) (lf 35737953443865) (lf 1585320401323032608) (lf 3342691)) (node (lf 88521223381137) (lf 1745101) (lf 130307900137643) (lf 10201563160))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 102265050841116) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123708011454621) (lf 5839069255) (lf 1062978719843958954)) (node (node (lf 1171471) (lf 131953610063926) (lf 1171471) (lf 1171471)) (lf 90068884532266470469812234) (lf 62127843385361) (lf 136905641238713)) (node (node (lf 30238650327047) (lf 15033401440) (lf 30238650327047) (lf 30238650327047)) (lf 106114751733905) (lf 66526426882073) (lf 3326251)) (node (lf 10478164982626875768844) (lf 101717107974297) (lf 123710025179297) (lf 3539303))) (node (node (node (lf 4764917767) (lf 100066161770526) (lf 4764917767) (lf 4764917767)) (lf 1466531) (lf 5436416009) (lf 16175194287)) (node (node (lf 711647915559436422) (lf 13087801408) (lf 711647915559436422) (lf 711647915559436422)) (lf 7315267629) (lf 63228026216531) (lf 876603)) (node (node (lf 118208171532423) (lf 136355548954736) (lf 118208171532423) (lf 118208171532423)) (lf 133602945163411) (lf 136904298930389) (lf 3522871)) (node (lf 88521357615255) (lf 9150449853405433594024) (lf 860261) (lf 3473785))) (node (node (node (lf 110512261111943) (lf 12885426211) (lf 110512261111943) (lf 110512261111943)) (lf 88859811084653856798556166) (lf 7181393995) (lf 1085498367919587536)) (node (node (lf 7674638247921714299016) (lf 1876163) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1360112928808026126) (lf 14832836821) (lf 3350935)) (node (lf 119309428072601) (lf 16443187381) (lf 6107586587) (lf 3162443)) (node (lf 53328528793629) (lf 105565599989932) (lf 131407143526567) (lf 9664225296))) (node (node (node (lf 13624254603) (lf 105564793733166) (lf 13624254603) (lf 13624254603)) (lf 1384489) (lf 14832738445) (lf 68727597867123)) (node (node (lf 12013756563) (lf 14362312790) (lf 12013756563) (lf 12013756563)) (lf 62125695639569) (lf 119311441649815) (lf 3359007)) (node (lf 85232590957988797898440714) (lf 101167352037526) (lf 123160135106764) (lf 3318163)) (node (lf 53330676293649) (lf 1630403) (lf 136905372803273) (lf 105563317338136)))) (node (node (node (node (lf 1597575) (lf 117658213859356) (lf 1597575) (lf 1597575)) (lf 123708011454609) (lf 98531217821732469624815622) (lf 68727060930637)) (node (node (lf 2080497675) (lf 105565599039546) (lf 2080497675) (lf 2080497675)) (lf 102815948431499) (lf 132505178579089) (lf 136905574121656)) (node (node (lf 100615582834835) (lf 16644874360) (lf 100615582834835) (lf 100615582834835)) (lf 7084346957107568115856) (lf 53332287234073) (lf 3457327)) (node (lf 10537361549) (lf 136902151184567) (lf 1013431976714764496) (lf 3375473))) (node (node (node (lf 10134610055) (lf 117658348077086) (lf 10134610055) (lf 10134610055)) (lf 1384611) (lf 14564270279) (lf 1080995317913796782)) (node (node (lf 783713206178758790) (lf 12885729344) (lf 783713206178758790) (lf 783713206178758790)) (lf 15906218155) (lf 118211795902611) (lf 8389501021)) (node (node (lf 7895918115861830975622) (lf 16644014200) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8929061900174174208146) (lf 123709622395033) (lf 3440961)) (node (lf 122606218076311) (lf 1531963) (lf 1908965) (lf 3391869))) (node (node (node (lf 756688309946753158) (lf 737315) (lf 756688309946753158) (lf 756688309946753158)) (lf 100616656707719) (lf 112163810721930) (lf 1085497268139327664)) (node (node (lf 3422724115) (lf 16241279043) (lf 3422724115) (lf 3422724115)) (lf 131403384971431) (lf 14832803989) (lf 3547567)) (node (lf 7969822186296669536392) (lf 1499191) (lf 53332555817045) (lf 3440975)) (node (lf 35736342749201) (lf 175926222979120) (lf 1044962122311188646) (lf 123154966773776))) (node (node (node (lf 11476885643) (lf 15369355310) (lf 11476885643) (lf 11476885643)) (lf 11879653543) (lf 183623811153990) (lf 136905641320661)) (node (node (lf 86321931657363) (lf 15435874394) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783085) (lf 999917878962176198) (lf 3490079)) (node (lf 102814874558611) (lf 31339772813337) (lf 15101321431) (lf 3473761)) (node (lf 123705863954589) (lf 11953940565911115726914) (lf 8855486620552901755048) (lf 123155503644696)))) (node (node (node (node (lf 1335443) (lf 15369207836) (lf 1335443) (lf 1335443)) (lf 8265006124671624741008) (lf 1035945575462789314) (lf 132507057873101)) (node (node (lf 3154370575) (lf 123157785346106) (lf 3154370575) (lf 3154370575)) (lf 129204361715851) (lf 132506252353681) (lf 1024115)) (node (node (lf 118208171548823) (lf 133056342933606) (lf 118208171548823) (lf 118208171548823)) (lf 1466419) (lf 136903762043093) (lf 3211569)) (node (lf 121506572181645) (lf 106115288703129) (lf 1013430876934635680) (lf 3506545))) (node (node (node (lf 13355901063) (lf 126454441230366) (lf 13355901063) (lf 13355901063)) (lf 1482921) (lf 15638077641) (lf 1657386792527921200)) (node (node (lf 97316511015049) (lf 131954281152576) (lf 97316511015049) (lf 97316511015049)) (lf 1417357) (lf 1744981) (lf 3162371)) (node (lf 84628054252200188107210772) (lf 3825639445) (lf 8265118743802991411352) (lf 3547567)) (node (lf 999887088878043286) (lf 102816283967642) (lf 1612345848116297798) (lf 85771570872336))) (node (node (node (lf 1812062219) (lf 15704809578) (lf 1812062219) (lf 1812062219)) (lf 127005875364007) (lf 14027432139) (lf 134706483716275)) (node (node (lf 3422773267) (lf 1597564) (lf 3422773267) (lf 3422773267)) (lf 1071953480082833550) (lf 1540279456911474710) (lf 3522833)) (node (lf 17044376608787) (lf 1396146674501828630) (lf 68725718605853) (lf 3342675)) (node (lf 35736342732825) (lf 12953526449) (lf 66528037642343) (lf 133050571571216))) (node (node (node (lf 15944059559947) (lf 105565330604086) (lf 15944059559947) (lf 15944059559947)) (lf 12416589993) (lf 1712209) (lf 1103514964915290292)) (node (node (lf 954862087519248530) (lf 16643981402) (lf 954862087519248530) (lf 954862087519248530)) (lf 97318524493969) (lf 999917878962077846) (lf 3227941)) (node (lf 711654513434574986) (lf 31339772715033) (lf 1843297) (lf 3162467)) (node (lf 106113677910161) (lf 1679561) (lf 59930564976683) (lf 131951596797976)))) (node (node (node (node (lf 4764803079) (lf 133051376877596) (lf 4764803079) (lf 4764803079)) (lf 417827) (lf 5973286983) (lf 1067481769849749676)) (node (node (lf 96216999387271) (lf 131953878499386) (lf 96216999387271) (lf 96216999387271)) (lf 8633913990596238000266) (lf 1080987069898653840) (lf 942187)) (node (node (lf 100615985488019) (lf 133056611369066) (lf 100615985488019) (lf 100615985488019)) (lf 133603213615283) (lf 123709622509721) (lf 3359031)) (node (lf 1288047087694594070) (lf 136902151184553) (lf 8634112179769926238370) (lf 3252619))) (node (node (node (lf 9740205152083657170950) (lf 10604216350) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1876149) (lf 15638012041) (lf 132507057856721)) (node (node (lf 97317584773257) (lf 14362894422) (lf 97317584773257) (lf 97317584773257)) (lf 26941189316623) (lf 14564368595) (lf 3260675)) (node (lf 101715631349911) (lf 12148170901) (lf 6241869899) (lf 3293509)) (node (lf 1318945) (lf 12550840477) (lf 128108608643271) (lf 95667175669776))) (node (node (node (lf 5033385995) (lf 16241680498) (lf 5033385995) (lf 5033385995)) (lf 8486322024707362447522) (lf 14832771277) (lf 134156727894194)) (node (node (lf 12013707411) (lf 128657222615126) (lf 12013707411) (lf 12013707411)) (lf 35737416622121) (lf 119311441748167) (lf 3244315)) (node (lf 50031738724379) (lf 101717107859607) (lf 53332555702301) (lf 3490135)) (node (lf 53330676293661) (lf 581699) (lf 132506789404873) (lf 86871619387416))) (node (node (node (lf 95118293082253) (lf 123157516910646) (lf 95118293082253) (lf 95118293082253)) (lf 15637881001) (lf 7584096337) (lf 1693419988130267192)) (node (node (lf 47830836387863) (lf 128657893703776) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849681) (lf 53332287348809) (lf 3326247)) (node (lf 837756402512576650) (lf 66524816023577) (lf 1585320401054597152) (lf 3359079)) (node (lf 106113677893785) (lf 1876173) (lf 131407411962027) (lf 86871887822876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24c63e782e510d9 0x219e17282e910cd 0x219c3df82e30f89 0x24ce21a84028f7f) (w 0x1b9a49ac7b30efd 0x24e639689378f66 0x1e94386493b833e 0x241249fc781127b)) (q (w 0x1fca4a0c8fd0bae 0x25162eb89438a22 0x1fda4a3c7b30e59 0x252649389010a22) (w 0xf5439ac6cf0e69 0x1e043d286ea9297 0x24644a188fc929b 0xf5436687329287))) (q (q (w 0x1e943d1494f8dde 0x19fc4a9c72f12a3 0x1e8c3d2879092ab 0x172a4acc63b12af) (w 0x148c201495b8b3a 0x257e3d9870892bb 0x68c4b0c9370f41 0x1e8c3d2876c92c7)) (q (w 0x1a044b2c57f0f47 0x25a649b876892cf 0x1ecc3d0496b8346 0x25be3d9876892db) (w 0x1e0a4b8c9350f41 0x9c41b249738d96 0x251c384497586d2 0x251e4b6871e8e13)))) (q (q (q (w 0x24ca4b6c2750be5 0x1ecc3c7497788ae 0x25ee36786f092f3 0x185439e879f0f15) (w 0xa5416c461587de 0x25fe12282c092fb 0x20724c0c2e307a9 0x1bb24c1c8f30aaa)) (q (w 0x18024c2c70f0f2a 0x15fa4c3c3e907da 0x13da4c4c48903c6 0x1a9c44a498b8236) (w 0x5940d046a78d4a 0x74c0e787ce931b 0x89c194801a931f 0x264e09481bc9323))) (q (q (w 0x19e24cac37506a9 0x10d427b4997868e 0x10b420d4999885a 0xb5403686049337) (w 0xa341798619133b 0x26864c281a0933f 0x1b444d1c72d07a1 0x73407e81a28da3)) (q (w 0x269e19d832a934b 0x26a62b881fb0375 0x1a4a4d5c2570b99 0x24e40d149ad8a4a) (w 0x22924d8c3d3135f 0x6ea4d9c8bd077a 0x213400d49b5822e 0x1dcc3b849b7917e))))) (q (q (q (q (w 0x15f44ddc7331373 0x26fe3ca8750937b 0x243c1d085310d29 0xf7234ac5af0b66) (w 0x12442ca49c18612 0x1d4e3b987529387 0xb1423989c58e22 0x27263648720938f)) (q (w 0x22924e5c9690af9 0x230a4e6c8950d36 0x6a4e7c8d70d36 0x5c4428c8c310a2) (w 0xf4a4e8c89502de 0x235c00d49d3937a 0x212400d49d590ca 0x231400d4849914e))) (q (q (w 0x211400d485390a6 0x1b1c3a048459122 0x2572448c6fd07de 0x1b2c387495d8a32) (w 0x275e39882c50e1f 0x5e60bd801102f1 0x1a020bdc7b30e3d 0x5ec396471f92a6)) (q (w 0x1c924edc35913b3 0x1bbc1ac89dd8d9a 0x1d6e3d2875a93bf 0x278e26c89e18dd6) (w 0x1e844f2c7b30eb1 0x27a64e486ea93cf 0x27ae31d86cf0f31 0x27b637789dd06b5)))) (q (q (q (w 0x27be43c88430035 0xb52367c6cf0e25 0x27943b449f18516 0x1ebe3d887ae93e7) (w 0x902366c6cd0ddd 0xbbc12046ef84ea 0x27d6489886510e6 0x1be418c86c10e31)) (q (w 0x27d417a88728d83 0x237442682408df3 0x237639c83ee909b 0x219648988650481) (w 0x1b1e11686c70df9 0x6da37ec0a30371 0x1ad24fac173021a 0x19c437749f78ade))) (q (q (w 0x88c34886930b66 0x27e62d9865e8ddf 0x6e44fdc06b076d 0x257c3b449fd82ea) (w 0x27d400d49ff858a 0x210e43a88791086 0xda243cc9bb07a5 0x2142500c223044e)) (q (w 0xb4a501c17502e6 0x28c0de4a05852a 0xfac27c4a0782ea 0xa543024a0987ce) (w 0x28362ce86029417 0x1d32507c9d707a5 0x284e3b48a118f66 0x1ec43b24a1588e6)))))) (q (q (q (q (q (w 0x246c2ee89288ecb 0x28663c085ba942f 0x286250dc9bf0dd9 0x17842e846c98d92) (w 0x25cc3ae4a19849a 0x1c8649e8720943b 0x1a4c1a5827b0481 0xd8a49ec2b10d22)) (q (w 0x1a5449e8223044e 0x8341ee867b0a62 0x66407b4695871a 0xd8a0ccc349099e) (w 0x278c0d1493d867a 0x227435488f0943f 0x36c0cc46a78d4e 0x5e60bc80748333))) (q (q (w 0x174a44ec18b01ed 0x68a510c3e707da 0x21a400d494f929e 0x280400d48419082) (w 0x63407b48699412 0x3da0c6c0dd099e 0x5744744a01867e 0x16cc32e4a239026)) (q (w 0x26140d14a258b5a 0x266c3264a27858a 0x146425784f29453 0x98611182609457) (w 0x192c32484370be1 0x92417a82d6945b 0x16bc2d9868e945f 0x43c19183649463)))) (q (q (q (w 0x10d421d864c9467 0x28de3658792946b 0x204c483855711d1 0xaac15c86048aaf) (w 0x16c423086209473 0x255e4ab86829477 0xea61d582370751 0x6da1d5c2e107a9)) (q (w 0xc3a51ec11703d2 0x9c412f4a3f84ee 0xf9c1f584f09483 0x21f412288ee9487) (w 0x291e13f8440948b 0x1ada30fc5b10c3d 0x1c3798a498f56 0x175433f4a4b845a))) (q (q (w 0x280c04e87cc949b 0x294626580f6949f 0xf4a529c43d00a1 0x1a52ac2c30e12) (w 0x1a0a35bc6b90d6e 0x1fea35cc359128e 0x97a4a3c37306ea 0x8dc1e4425f8446)) (q (w 0x9141634a57846a 0x296e1bc868094b3 0x168252ec2450b79 0x1c8a2d0c2290b5a) (w 0x1c43044a5f8d96 0x1b43044a6180de 0xdd41ea4a6380d6 0x25e64bc874c94cb))))) (q (q (q (q (w 0xb52365c6cb0e61 0x1b2c3c94a67852a 0xd5a3c9c3d50d97 0x29ae1e88a6993b2) (w 0x29b615582b105a9 0x1e0a537c26f05a9 0x9141aa478394be 0x1d1e3d5874694bf)) (q (w 0x332538c1030fdd 0x10c41414a73887a 0xb843ea4a758866 0xaf4171887190e2) (w 0x21c63df887094ef 0x18e253cc3791175 0x1e943c04a7b8c1a 0x1e9626384028f03))) (q (q (w 0x191c325827b0be1 0x145428d84028be3 0x14b629684028a37 0x100a53ec2350759) (w 0xd1c33b4a7f8982 0x1a02540c68d0d26 0x17541414a838a0e 0x16ec3c18358950b)) (q (w 0x1a4413f85ee8f07 0x9ec3494a878d1a 0x2a2e14b82d89513 0x1c4a546c2b91475) (w 0x9c4130471393d6 0x2a3e1b489eb86ca 0x2a4608f81b701ce 0x1f863f487e10035)))) (q (q (q (w 0x312549c34307b9 0x264064830700a6 0x1c5248738952b 0x18ac2cf473987de) (w 0x13042c84a498c5a 0x8bc00d4a9789e6 0x2a662488402845f 0x2a6e34685b31501)) (q (w 0x197a54ec0990371 0xc941b44a9f8b32 0x165422f85909543 0x2a9619283b69547) (w 0xf72448c8910459 0x10d42c84aa78562 0x7e40dc4aa98b26 0x16b42cf4aab8132))) (q (q (w 0x8e402684028b3f 0x2abe2178418955b 0x15aa43cc8790af5 0x15fa2b4c56907fa) (w 0x1dcc3cb456b8912 0x262e4ae898a9563 0x27d2559c4cd0cb9 0x1a4255ac57103ea)) (q (w 0xf5255bc68d04fe 0x1b0411649d993b2 0x194e19a86530d83 0x283255cc6a911e5) (w 0x278426b4a0d8c52 0x25a42bd4abb833e 0xc943314abd833e 0x83c2468592957f))))))) (q (q (q (q (q (q (w 0x111422487389583 0x11262ce865c888b 0xd5c561c9e90345 0x1c7e38f83d0958b) (w 0x163c2c882050939 0x1932563c3fd07f2 0x27cc2bf4ac98bba 0x14a42014acb89b2)) (q (w 0x149c296452f8a5e 0x2a662458a988a5b 0x684566c9690afd 0x14444b28682959f) (w 0x70c3ee49658bae 0xa40294ad18f6a 0xb62569c0cd0192 0x7c40dd4a6f94de))) (q (q (w 0x2ac6558877095ab 0x18e256bc3250cbd 0x11fc2be4ad988fe 0x198c1a0867895b7) (w 0x1a6c4394add8cba 0x7c40da4adf90d6 0x284c2374ae18132 0x27743af4ae38afe)) (q (w 0x136a572c35713bb 0x1d740d28ae78a8e 0x2ba63a887950dda 0x67c368c6d10dcd) (w 0x135c4f081a28dcf 0x2bb6566819e95d7 0x67a577c47f0c69 0x15d24f1c10913c6)))) (q (q (q (w 0xa645524af1833a 0x2bd62f085cc95e7 0x11f42bf4af784a2 0x2bee18383dc95f3) (w 0xd9a57ec26f04c1 0x2c061278aff8722 0x5223a0c74107dd 0x94c57a4b038082)) (q (w 0x173257ac2410c42 0x50c0614b058072 0x40c0f28aca8287 0x1d7e3b9875e960f) (w 0x13ba584c2991321 0x1cd41e84b0b8836 0x1c9a587c775161b 0xdc27947278e6e))) (q (q (w 0x2ac42bc4b1189de 0x1c9c1ad4b138c6a 0x2c2e5888b0a962b 0x2a1a58bc3930d25) (w 0x14742c74b198a3a 0x2c7601a82609637 0x2c7258fc36306ca 0x2c761b18365046e)) (q (w 0x1ad2590c109033d 0x1d9c3cd4b238c46 0x1e6e1f7866d0e7e 0x1664592c5d70b6d) (w 0x2ca613b8366964f 0x2cae3b6875b09ad 0xd92596c38b06c5 0x9c43494b2f81ca))))) (q (q (q (q (w 0x197a598c5e50b9a 0x1ad2599c671063a 0x1cf41f74b358c52 0x173401c84188e7b) (w 0x25b42e94b378b96 0x1774346496d8b96 0x2cee28e8b0a9673 0x17ba59ec68906c9)) (q (w 0x2d063498b3f84ea 0x2d0e338831d0cc1 0x27ce26c89f30af1 0x13bc27c811d0a75) (w 0x1cfe39f83ee968b 0x192a5a3c1fb1545 0x1bc40d14b49891e 0x15f2378c73701f2))) (q (q (w 0x74404584711426 0x14fc2384b4b8902 0x12a42528444969b 0x11bc26a85d9004a) (w 0x1d343ac85b70b7a 0x1da43b987b30f0a 0x102c2bc89f30ee2 0x1e5437681a0888b)) (q (w 0x28542bf45d98ea2 0x1d4629586908e9b 0x2c2a2f8c6230be1 0x2c3c2bd47598a2a) (w 0x1804039844e8ee3 0x25bc3bf47738c06 0x164c26385948eff 0xec4155829a8f67)))) (q (q (q (w 0x285623b857e92df 0x6ea5a7c5dd0c8d 0x2d4635981b700d2 0x6825a9c155076d) (w 0xdcc1ea4b558116 0xd9401a836296af 0x2d6e1c7869096b3 0x28022d0c3ed0b41)) (q (w 0x8a42cf4a0181be 0xcbe113832e8b3f 0x99212ec22304b9 0xfac25942658446) (w 0x19de2d986768967 0x10722d1c2290b45 0xf9c20b441d87ce 0x10661f38418882f))) (q (q (w 0x12d2196c2270659 0x89414d44b587d6 0xa7e112829e8537 0x113a14ec2250539) (w 0x88c131444f87d2 0x106e1f3841a84c7 0x265a195c2270655 0x16cc33c49978b66)) (q (w 0x25de1f489768cf3 0x17ca2f7c5af0bdd 0x16c431045f38b5e 0x269e11389a68c43) (w 0x2902438c3cd10e1 0x8a45244a418446 0x2abe1f38aae9493 0x2c6a5a3c571168d)))))) (q (q (q (q (q (w 0x89c4b74b1b8ade 0x19b62d5866c92df 0x112a207c3df081d 0x874143444b87c2) (w 0x176e2d385da850f 0x184a18cc21f0631 0xf8c25546138b52 0x91e10d82468957)) (q (w 0x28aa2cdc2210b35 0x15c45554a2b8222 0x2a2e0518a8a9557 0x267a580c1191601) (w 0xf9c4cd499f8c4e 0x2b1e2b18ac69337 0x28a2329c5ab0ca5 0x140c5834a2987ce))) (q (q (w 0x2bd60068af4960f 0x1a222c5010889 0x1b1400346c38d86 0x1aee35d80068d8b) (w 0x1a35ec6bd000d 0x1bcc11640078d7e 0x1bce37a822c8d7f 0x8b237ac6f70459)) (q (w 0x1cec1f7422d8df6 0x1b8e3d886e287df 0x1b5a36ac7950da9 0x1cdc36e46d78e6e) (w 0x1b9639b86e48dbb 0x1c0237bc7ab0eed 0x1eb435d46fb8f56 0x1bce3d686f28d77)))) (q (q (q (w 0x1af21f7c7ad07dd 0x1e7c37a46bd8f3e 0x1c063cf873c8deb 0x1a39bc78d0ef1) (w 0x1d9c36140078f1a 0x1cee3b3873e8d87 0x1b82369c72b0da5 0x1cac37f46e18e56)) (q (w 0x1c1e39587068dff 0x1b1238ec72b0e39 0x88c00d46c58e56 0x8ce119801a8447) (w 0x6a114c2290035 0x89c00d4225844a 0x8c6118801a844f 0x6a395c8250035))) (q (q (w 0x217c00d473d90aa 0x1d9e42d801a8e7f 0x6a3bbc8030035 0x215c00d477990c2) (w 0x6e3de801a8f1b 0x902006c00d0481 0x5c12040138026 0x9064258240802f)) (q (w 0xf962d283e50b35 0x168a2cdc3ed0b3d 0x16b4524459f8b5a 0x8a61f682288b47) (w 0x2a2a120c8c70481 0x20b439545a58c56 0x1cf6464873c8e57 0x1d9a39fc8d10e7d))))) (q (q (q (q (w 0x20343bb4767919a 0x1de646987788eef 0x6a3c6c8cb0f19 0x87c329401b8f92) (w 0x1e562d88af48ca7 0x3ac11384150965 0x1eae01682608f3f 0x89a3d6c03106d1)) (q (w 0x192a3d8c013001a 0xbc09847bd88ca 0x2c0728a8e9007 0x2096155829c901b) (w 0x1cd41e9484b876e 0xf4c365863890ab 0x1c6e361871a90af 0x2aca42dc15d1641))) (q (q (w 0x130c331485f8982 0x176423a48618cbe 0x196032819a918f 0x8a2468c66f1671) (w 0x12ca524c125023e 0x3ac2594a8b81ca 0x2bd633c86609567 0x164a5aec25b06cd)) (q (w 0x2d7e2b2848d040a 0x1a0a5b0c06b0539 0x1d5a5b1c3d512a6 0x189435a4b658d8a) (w 0x5c006884096cf 0x120c31c48418026 0x17662ec847096d3 0x2a7a5b5c08b0906)))) (q (q (q (w 0x7245b54a9f862e 0xc9c08f836496db 0x2dc62e0836296df 0x2a925b9c26f06c5) (w 0x149c4684825904a 0x2cee2b78b3a91a3 0x18825bac6190c95 0x2de63048b77855e)) (q (w 0x88a5bdc10309ad 0x2c343b04b7d8062 0x2e0604e81ba96ff 0x22425c1c1f51369) (w 0xc4a5c2c6110c1e 0x67a189c3dd0562 0x1b2c31d4b8782aa 0x3ac40646cb87aa))) (q (q (w 0x21064378840901b 0x21be2b9811709e5 0xf4257fc25115fd 0x39425a4b8983ca) (w 0x184a5c5c4f709de 0x10442e546138f16 0x192c21b86488f17 0x256e314895a971b)) (q (w 0x18025c7c59d15b9 0x2e4e3148b918b3a 0x1b125cac11d09ed 0x11cc237805b0042) (w 0x136406a84ab0eae 0x16c225402189aa 0x13ba02dc47308de 0x28040a740d58822)))))))) (q (q (q (q (q (q (q (w 0x174c21885cc972f 0x2cae595857a9733 0x2c7633c89971639 0x1dca5cdc34b0cf1) (w 0x1dce2ce8b9108b2 0xcb25cec41509ed 0x67a5cfc3b7067a 0xde41ab4ba19396)) (q (w 0x2e9654c85929747 0x18825d3c40b09b1 0x2ea630486010522 0x6660a8819902a5) (w 0x15bc5d285150b21 0x2eae19283628a2b 0x5440a980db01ed 0x2ebe2b0857c975b))) (q (q (w 0x1804304846516ed 0x16c3a388dc96ef 0x1d1e20984f680b7 0x17342e5803904b9) (w 0x2ece27d86909763 0x100a5dac5e70805 0x1e2a5dbc5210a2e 0x13f42bc478b8bc6)) (q (w 0x10bc59b44fd8ab2 0x14ac2014bb98b96 0xe841ee4bbb8a66 0x131c22f8932977b) (w 0x2efe53f8b0a9267 0x1a4a5e0c6170c8d 0xd7c12e4bc38742 0x13dc2e7803504e2)))) (q (q (q (w 0x26be4d783d086bf 0x19da5e2c3890d21 0x9dc3494bc78696 0x115c22c8b1a9793) (w 0x17bc11b86769797 0x2f3e01b8aae979b 0x2f025e8c4e30b95 0x2cf432f4bc19532)) (q (w 0x2f163388bc4967b 0x67a5e9cb311761 0x4645ae4bd581fa 0x19c418f866096bb) (w 0x1974559865e97af 0x2f661928b1e9567 0x2f6e2ce86290f15 0xa6a5eec6170805))) (q (q (w 0x130c2014bdf855e 0x17a42ee82608987 0x2dee2818b7a97c3 0x2f4e349839517a5) (w 0x13525f1c4370d19 0x1e8c2bd4be593ca 0x2f9e08481a28f47 0x2fa626b8547033d)) (q (w 0x13ca3d2c4590f49 0x19725f5c4b10246 0x13ca5f6c4ad0cde 0x252c3ba4bef8962) (w 0x2fc613b864c9297 0x192a5f9c02d00a1 0xeda5fac3030572 0x116453f4bf78652))))) (q (q (q (q (w 0x16742ee8bd294ff 0x2ac42bf4bd38d66 0x14042bf4bf98c6a 0x2ff605b805097f7) (w 0x2ffe2f283a30d25 0x15ac600cab10c75 0x199c38f456b8912 0x301608f81b69807)) (q (w 0x100a603c10306b1 0x3f45624c09899a 0x30361cf86929817 0x1a3c607c4c90ced) (w 0x304e600857e9823 0x18ea60ac1150375 0x26e456d4c1788fe 0x306e2ce896c9833))) (q (q (w 0x307601a80e50445 0x221260fc1270379 0x1a6c43e4c218d4a 0x30962b087709847) (w 0x222a613c56110f1 0xaf40544c2986fe 0x30b614a83b69857 0x1822617ca1108e5)) (q (w 0x12042be4c318b3a 0x30d614c83b69867 0x30de288837f0ee1 0x1afa61cc7090585) (w 0x1b0a61dc2dd05be 0x100a361c16102c6 0xeda61ec5650ac6 0x4c4f74c3f867a)))) (q (q (q (w 0x1f02620c881002e 0x346204c438902 0x132425f865c9883 0x311e04f82d6988b) (w 0x311217fc2ff05a9 0xbcc16a4c498b3a 0x313625f84b29897 0x14b250fc0ff143d)) (q (w 0x17325e0c5271782 0x7bc0dc4c4f849a 0x2a2a628c57102da 0x116c2274a8b897e) (w 0x31563048c538c06 0x3102509ca1308e1 0xe741ee4c419102 0x2d8a62cc30718af))) (q (q (w 0x16ea5b1c2e30bae 0x98a4b8c68312e2 0x16745bc4c5b84ea 0x19c432f4b799722) (w 0x7dc1ee4b91863e 0x317e12682d298bb 0x31061dd83b91881 0x20a630c7690af5)) (q (w 0x682631c19b056e 0x114431a4c6582ba 0x1e143a9847b08de 0x240a228c9350f1e) (w 0x1a7434b8897064a 0x18d60ee87fe88f7 0x2a1a633c7810b71 0x18e2540ca81179a)))))) (q (q (q (q (q (w 0x307427b4bcd8c16 0x90c35c4c6989de 0x31ae2e585d30baa 0x31b611a82f31459) (w 0xb12637c78f0c75 0x115c24d47138e26 0xac419e83ca98e3 0x31d61b083b698e7)) (q (w 0x89a4edc9db07a9 0xd041954c7781c6 0x106a63cc6630cba 0x13e42798c7b885e) (w 0x31fe4a8867e98fb 0xd9a640c62705a9 0x88c16c4c8384ae 0xdcc4ed4c85844a))) (q (q (w 0x49c090885093b7 0x174c13a825c990f 0x7943f64c898b96 0x32362eb88f69917) (w 0x1802647c2450589 0x6da5efc60917be 0x10ec2e84c918242 0x1fac09087e09927)) (q (w 0x325e17287c2992b 0x1afa64cca31121d 0xb8c4ed46bf8df6 0x2d5e1718b569937) (w 0x13da384c7090581 0x31ea64ec43b0862 0x13e627c84f30066 0x174a63dc2b90c41)))) (q (q (q (w 0x4c264fc0310066 0x23f2098c0090022 0x19844814ca1848a 0x32962ee85cc9947) (w 0x329e086811310a1 0x2f72654c60511e1 0x1e45254bdd946a 0x179c323407780ee)) (q (w 0x292e1d8832a80f3 0x116e301845b0c11 0x1ee2655c4dd1565 0x22f2656c08d012e) (w 0x32c64558caf8d36 0x241c659c69b11d1 0x32de2058472996b 0x23ca65cc4830c75))) (q (q (w 0x32f64948cbb8d36 0x10ec2f782371495 0x292e32f865d01d6 0x32f465a847f17f1) (w 0x66c1ee83ca97f3 0x32fc0df8bf8997f 0x2fe6305846508d2 0x21fa660c69b1155)) (q (w 0x120c3e74ca19942 0x11fc509857e9987 0x21c27d8cbd196a 0x32fc11381bf0076) (w 0x110c22c845d089a 0x137c07a8bf90c0e 0x2acc28e852509c2 0x2cfc34585d509f6))))) (q (q (q (q (w 0x8dc13d8281046a 0x100c32f80eb0bde 0x19741f58c450876 0x102c50f468b8b5e) (w 0x2fe612289da9427 0x32fe477869b1235 0x1f12662cc231119 0x331e456882b03a2)) (q (w 0x8dc19583b30d15 0x292c2f7865f01d6 0x2b7a345c65d0876 0x293c0dd4a4b94be) (w 0x26240e68831036e 0x6da4c4c1bf0fda 0x73441f8a5f82da 0x154c2aa87fd1046))) (q (q (w 0x15e42bf81bf1312 0x26e465a8cbd08fe 0x262627d8a4b0e4a 0x32fa664c69b1119) (w 0x1ad43158cc51312 0x147429284e109ba 0x1a3c1b589a71566 0x197407583170d16)) (q (w 0x2072345cc450cbe 0x262644f883902b6 0x225c665c69d120d 0x333e2b0857a999b) (w 0x311432e8cab1669 0x334e07e894e99a3 0x2c8a345ccd10d15 0x1974622868b1956)))) (q (q (q (w 0x188c30c86028d17 0x334615c86029957 0xcec3d88cd58522 0x3ac34889a7156e) (w 0x1a342d783eb0cbe 0x331a66bc65d0d16 0x33660df80cd131e 0x305a66dc1091589)) (q (w 0x305e45b88ad0f7e 0x28dc60b8871129d 0x305e66c81a30dda 0x20fc66cc69b1061) (w 0x2b7c6568c1719bb 0xe940638b1b022e 0xf041dd806d0ada 0xdac15c8607089e))) (q (q (w 0xfe41fb862b0baa 0x327407c8437087e 0xa446558629150e 0x1a4419d87b1134e) (w 0x19741f580eb156e 0x1a2c34685af0cbe 0x113a60bccd70d66 0x305c15d860700ce)) (q (w 0x18a454383f70562 0x269c1488cab19ae 0x2adc348833b0f62 0x197c32e83eb01d6) (w 0x305e345868d0b5e 0x32b264ec47f08e1 0x2aca66fc087018e 0x18a454383f9182e))))))) (q (q (q (q (q (q (w 0x1ec41488cab19ae 0x1a344d3833b0b5e 0xfac3458691156e 0x1a2e32f865d01d6) (w 0x269e22d8c7b0c05 0x20aa364c6c90e9d 0x3439f4c17812e 0x3263dc90d0026)) (q (w 0x1ec266bc2f505de 0xa7a670c2f505de 0x344224ce38556 0x6ea672c8990026) (w 0x98a673c113014a 0x33a616a82d10c5a 0x34112822305a5 0x2df2675c2410026))) (q (q (w 0x2df616a82d300d2 0x33aa672c01719c9 0x102c41b4ceb802e 0x34009872a99db) (w 0x20d641a8017106a 0x33be12a811906d1 0x265a636c62718d9 0x2122678c65f10c2)) (q (w 0x189c1694cf3814a 0x1934230861e99eb 0x28c6794cf78c92 0xa2c052822499e7) (w 0xbcc67a862705ae 0x5cc0ba884899f3 0x33f615583b699f7 0x9c419d835d074d)))) (q (q (q (w 0x34065cc841899ff 0x22a2681c59d0ba5 0x1732682c8b30816 0x9c41694d078b3a) (w 0x7c45c04d0984ee 0x343620285d29a17 0x52a687c4c10965 0x102c5f24045808a)) (q (w 0x154c2aa882297cb 0x5d40b988529a23 0x7d40dd4d13912e 0x18645164d158ae2) (w 0x11fc2bf4d17847a 0x346e1fe849a9a33 0x347647b85110fd9 0x201a68fca990c99))) (q (q (w 0x3242690c8970aaa 0x12c463e4d2382d2 0x15cc0b98c909a4b 0x284051801a9923) (w 0xe7c0064d27814a 0x12042bf4d298732 0x34b63158c549a57 0x15cc04c809d10d1)) (q (w 0x17fc2cd4d2f8252 0x20442b088f89a63 0x18942cd4d339a22 0x2a8c2b64d358c46) (w 0x29440a44d378b22 0x2946089804302a2 0x6d269cc2790291 0x34b269dc173021a))))) (q (q (q (q (w 0x18ac4be4d2d852a 0x34f614a860892fb 0xeec1dc8d0919d5 0xfdc1fc856c9a7f) (w 0x155e69985569a83 0x3422554cd411551 0xe7c1ee4d43852a 0x351e2b784b29a8b)) (q (w 0x2c462798b110259 0x352664f825905ad 0x100a623c24b188d 0xb5a6a5c48d0926) (w 0x1acc6a6c02f006a 0x353e1b3836318ee 0x2cfa6a8c28d1955 0x354e34786910876))) (q (q (w 0x19dc26483f91681 0x11dc2ca4b419aa6 0xfa6aac63b037e 0x346a00ec42b003a) (w 0xfdc2504d1b87f2 0x175c31b449f893e 0x16826abc2e30943 0x7c01f4d598cae)) (q (w 0x2cc2bf84730856 0x1894324401f8902 0x1aa4418403f8bba 0x252c2bd442b9052) (w 0x356e54c858e9297 0x347a6aec4e506cd 0x271a6afcd5b0d66 0x271e205824505c2)))) (q (q (q (w 0x106a6b0c4950805 0x2e2e25a8b8b0016 0x256a6b1c5531061 0x17326b2c43b085e) (w 0x2c2594d678bca 0x27141624d698832 0x35b667883649ad7 0x100a6b7c3670655)) (q (w 0x100a6b8c6170bbe 0xe3c1b14d738bc6 0x228c28387e49aeb 0x222c28387e29aef) (w 0x35ee1c786929af3 0x35f628085070fdd 0x35f43fd85031209 0x236c28887ea9afb))) (q (q (w 0x36061c583dc9aff 0x10dc6044d8385ea 0x15c42ca8aa30b22 0x361620585ba9813) (w 0x10dc2f786451901 0x361e51b8cb89903 0x36261fc83fd0939 0x23966be8d7f11c9)) (q (w 0xd8a6bfc4471245 0x21a44db4d8b8682 0x26de21f80c690d3 0xcba6c6c06b05a5) (w 0x363e1b3836301c6 0x1426c8c62b0d69 0x106c27a4d938872 0x267614b899c9b2b)))))) (q (q (q (q (q (w 0x270a6c6cd8d05ad 0x2f726cbc3f70a5e 0x1a4c67b868f0992 0x9ec13a82d697bb) (w 0x5d40b988689b33 0x33da6cdc1291326 0x7045ea4d9d8bd2 0x166c1268cea97ab)) (q (w 0x18b435a4d9f8b5a 0x15e435786389b43 0x368e50887690f1e 0x1d2a6d2c6af0af1) (w 0x18422582870e0e 0x1b3c161869b0d3a 0x183c3088da50eea 0x8ac143460f8c72))) (q (q (w 0x1d243a587010e0e 0x15e4030855d0896 0xb0c34d869d09fa 0x1e643cb86cf1372) (w 0x11cc1f084070c1e 0x8ae23f8da308e2 0x263c3dc81e71065 0x28041de832a8897)) (q (w 0x25c0d240df81be 0x183e28d859489fb 0x68a380c02b00a1 0x25c0d04707812e) (w 0x1d2e1fe85368e93 0xfb42cf479787ee 0x168e1f685a28b3f 0x2a2a4c7c3eb1839)))) (q (q (q (w 0x16bc59f4a8b89c2 0x282e3158a0a967f 0x264a5a7c625169d 0x112c66349938ae6) (w 0x30761048c588897 0x723d2c3e90f49 0xfac53f401d84d6 0x29fe2b98b8284d7)) (q (w 0x1ec250cc6251431 0x18b462f47b1802e 0x317e0898d0a9707 0x1e7a06fc33f01bd) (w 0x16c46b8433f87d6 0x2676315899c8f3f 0x2b724c5c00f1315 0x188c5e04add944a))) (q (q (w 0x2f4e5e98b229783 0x354a604c5af1811 0x77c6134cc79462 0x342e11a8d16984f) (w 0x3672528c23714a1 0x2454a4d17846a 0x2e162d48b84952b 0x2ae05580090159)) (q (w 0x18043018073089d 0x1ec612087b0815b 0x31b25bcc62916f1 0x188c6854c6d847a) (w 0x29460058a509a17 0x2a526a9c5731b35 0x18a43b94a9583ee 0x30de0f28c368ee7))))) (q (q (q (q (w 0x11ca60dc6291835 0x35c62058481011a 0x208a6cdc3b90cf1 0x33926cec907038e) (w 0x19e432f48999132 0x338c1684ce590c2 0x1674582841899c7 0x171462d4b0592b6)) (q (w 0x33ac4204da38072 0x193432585af0572 0x369e24087da9b4b 0x113a6d4c4810f6d) (w 0x1d2c24d4dab88ae 0x36b62d880ac8e97 0x36c62d68daf87fe 0x21061c583851081))) (q (q (w 0x36ce197800b04c1 0x36d62d785b10c91 0xd9a6dbc40b1235 0xc9c1b44db9805e) (w 0x9041114dbb823e 0x36fe0ec88089b7b 0x37062e68b990be5 0x182c30084431939)) (q (w 0x102c23f84729b87 0x20cc10787b89b8b 0x246c2eb892e9b8f 0x372e42f8ab29b93) (w 0xa6a6e6c115036d 0x373e301860100e6 0x197a6e8c59f0b95 0x1dc0c34dd38b8e)))) (q (q (q (w 0x61e6c387a680ef 0x18826c3c34b0d1d 0x24aa6eac60308b6 0x32126ebc9170bae) (w 0x335c0098dd9802e 0x376e17782f50482 0x3400980170ef1 0x34042e94ddd921e)) (q (w 0x2f3651b8bcc9a03 0x1a0a6efc40b122d 0x3840bb47a38f46 0x378e21f80529bc3) (w 0x37961dd83b919d5 0x33c26f3c11d06c9 0x9442cd4de9864a 0xc945d58deb99ca))) (q (q (w 0x37be2b2851a9bdb 0x2eaa243c4871709 0x244a5c2cbd904de 0x243e487890d0cce) (w 0x1de44ea866718f5 0x243c0068013002e 0x4c00b82288ef3 0x1ec2487c5ad001a)) (q (w 0x5c1114df18636 0x37d612080131be7 0x1a426bccd7910f5 0xfcc5d44df78696) (w 0x1b125d4c3ed07d2 0xd926fcc15902ae 0x37ee1928bab006a 0xd41278df106c9))))))))) (q (q (q (q (q (q (q (q (w 0x3c00a872a9bfb 0x38064dc8d189bff 0x1a4a6dcc0311b71 0x4ba701c437086a) (w 0x3632702c51d0a62 0x3841b24e078562 0x25f43158a629c13 0x375415a86029c17)) (q (w 0x383e17287b89c1b 0x37c2708c12306c9 0x384e1b2836704a2 0x16e270ac4e1157d) (w 0x30446bd4e178bae 0x8620580209823 0xf742c882790331 0x8341ee4e19841a))) (q (q (w 0x1ae270ec39d1c37 0x1ae61bc85070206 0x34261a18d09121d 0x387e1c48393121d) (w 0x1a42710c34b15ad 0x49c64a4e23874a 0x275c1e74c9589a6 0x4c00b87e09c4b)) (q (w 0x1fc63f8800d0fe2 0x5c009800d0f19 0x9241b349099212 0x341124e278722) (w 0x9c41208e29802e 0x38ae1b483650686 0xe3c1c5890f19c9 0x189c12582d29c5b)))) (q (q (q (w 0x24fc1624e2f8612 0x38ce0ad88109c63 0x23a24c6c1a1131a 0x38ca71ac9030d42) (w 0x3f43f54e3382ca 0x9143c147eb8212 0x5c00688528f07 0x7643da4e378026)) (q (w 0x5943ff4e3983ba 0x3fc449415f82be 0x21ea0b2c7e51052 0x1fae3f587e301fe) (w 0x21ee0e481cd0f9d 0x31ea47dc8fb1c6d 0x9145134e37802e 0x20a407e80891c77))) (q (q (w 0x20a63f287c31136 0x271616189c508e1 0x38f644582451231 0x38fe56d809712d5) (w 0xd62720c09708e9 0x1e4c6ab4e438212 0x9bc16c479385c6 0x16e43328a9e9aaf)) (q (w 0x27243c0867f132a 0x25c4194a9f92a2 0x391e14282c09c8b 0xb12724c2e307a5) (w 0x72c1e84e4b812e 0x11a43104e4d86e6 0x44408d82249c9f 0x394e2f28c0c9ca3))))) (q (q (q (q (w 0x253a72ac097144d 0x1e7272bc2e10112 0x3024349471d8e3a 0x1423cec5310d22) (w 0x1a3205cc4390172 0x22da604c5b30b5e 0xc423dfca770f7e 0x441954a7784ee)) (q (w 0x31413c83109cb3 0x72c41b4e5b8192 0xfd456e4e5d8fe6 0x198272fc3ed07d6) (w 0x38c2794e61864a 0x168c2ff829c9cc7 0xbfe05082fe853b 0x2e2253ec23b14f9))) (q (q (w 0x156439d4e658e6a 0x1a0c4a983ce8e77 0x399e02c828692a7 0x39a62ae85590e81) (w 0x399e1608e670589 0x1cea57cc50d15f1 0x10b459b473b8aba 0x10b420c4e6b8b96)) (q (w 0x17346cc8dc09cdb 0x18e4357857c9cdf 0x1ccc4dc8731146e 0x39ce34d88d89ce3) (w 0xb5222ac4550c29 0x327c20c4615852e 0x198a73acb990ba6 0x2bba73bc327165e)))) (q (q (q (w 0x5ac54e4dc39b86 0x39e62ee868e82d7 0x359a73dc5310d21 0x359e315859d049a) (w 0x192a309c6f50c25 0x158c6a5479f8f3e 0x14bc73ec5950b22 0xba465c4e7f96be)) (q (w 0x4340b481b49d03 0x198c43084b29d07 0x3a1e04382d69d0b 0x2b6a744c6270d69) (w 0xb4a745c9370ed2 0xe643484e8d8486 0x352c2ca4e8f8ce2 0x3a4e08386b69d23))) (q (q (w 0x1932526c6651499 0x1d0274ac43f0872 0xb45294e978a12 0xd0c1a4814d0292) (w 0x306660c873294a7 0x68274cc03118b5 0x179c68f4e9b926e 0x2e9429385909d3b)) (q (w 0x315e0f98c569d3f 0x2d524b2c47f12c9 0x3a862be877512f6 0x16e42de84210bb5) (w 0x28d423284028843 0xd440d145db8c96 0x3a4e0828e9286a3 0x16ea751c3e50b71)))))) (q (q (q (q (q (w 0x159429646338c66 0xcaa752c5930b2a 0x188c3254ea781d6 0x7e424b85929d53) (w 0x3ab63f5882e9d57 0x39ea2edc4c70bb5 0x26141614eaf8742 0x3ace2ce8d009d63)) (q (w 0x3ad615482b50c09 0x192c326861d1769 0x2ed62478d608c3b 0xc7458f461d8c3a) (w 0xc2c182884c9ac3 0x36346a68c76909b 0x320e12b8c8306c6 0x3ade66383411681))) (q (q (w 0x53a6a7cd8d1a9d 0x12543264eb981f2 0xd0c1b145df8bbe 0x9fc3244ebb867a) (w 0x3afe2f584029d7b 0x1642760c2491b1d 0x2a647524ec38a5a 0x2f743244ec58ac6)) (q (w 0x177417e8b1e97bb 0x2341614ec7871e 0x3b2e45e8ec985c2 0x22ac40882e1184d) (w 0x3b3656f8ecb0d36 0x24864908699125d 0x3b3e34d869911e1 0x2234768c37507a1)))) (q (q (q (w 0x24847678ed3917a 0x1dd439a82d5052a 0xb8443c4ed58af6 0x3b5676a8adf1962) (w 0x248476983d31981 0xf2c19e83b7052a 0x29b42bd87750e6a 0xa1463983b69daf)) (q (w 0x3b5416d8ed71d9a 0x3b362bd87750d9e 0x3b56497869b11ed 0x3b362ab8ecd0a02) (w 0x3b5e34d869711e9 0x3b6647c86a11259 0x3b761928edb9dae 0x6ac7668edf86ca))) (q (q (w 0x6fc10a81ad0352 0x1c6e38d83189dc3 0x3b8e497855311ed 0x1c7a772c08b17cd) (w 0x134c2ba4ee78d5a 0x3b84775c1e91dd3 0x29961708a649dc3 0x268a4b5c96b0afd)) (q (w 0x155c3b84eed82f6 0xc62777c1bf03d2 0x1c64601871f0cd6 0x15c01180d7000e) (w 0x2f9c5908e4306ae 0x3bb477787b90212 0xebc3e083750da2 0x1f6c3dd87c7037e))))) (q (q (q (q (w 0x1f5a38fc5010f8a 0x6ac1b283250d2e 0x1f6c3ec871f1dd2 0x27a472147bb9dc2) (w 0x7a40d48ecc8f8f 0x300e0df8ee9035a 0x1c7e601871f0fb1 0x1de63bc848112cd)) (q (w 0x34009822306d1 0x259e6f88241002e 0x243c2808de90ef1 0x32c23bcc36b1bba) (w 0x30cc3ba87350756 0x155c3bc8a6d15be 0x6fc77481ad03d2 0x1c7c1c3839106d6))) (q (q (w 0x3bbc774471f8f76 0x1c7c3ec87c50a02 0xf2a38fc7bb06d6 0x15d23bcc3b70556) (w 0x1c7e38f84d303e2 0x249a229c4531121 0x1b7c0b347bb95b6 0x25c4a746bd8d7a)) (q (w 0x224634d88108dbf 0x26160d18985058d 0x90c07c8c03850a 0x37761b18365076e) (w 0x3772766c4a31cc1 0x24aa6eec325012e 0x224513492b8d2e 0x3bb649c81a09dc3)))) (q (q (q (w 0x1d5a38fc71f1969 0x36425581670dc2 0xc00281668eaf 0x1cec3a0822d0dc2) (w 0xe2a985590aba 0x161ef83e309b5 0x2b7a0b3ce7107a5 0x21c12182bf05ae)) (q (w 0x35c38d422d85b6 0x17a432643e3843e 0xa5404587d28ab3 0x3182370ccad15be) (w 0x375238dc93709f6 0x1a4434986570bd2 0x1f4e29e8aba8e77 0x181255dc0891361))) (q (q (w 0x6a4774461b8c36 0x1a6434b891e98c3 0x29762058a5c9ddf 0xc2c778c5e917b9) (w 0xcdc13684529de7 0xf4c1e881850542 0x1a4a0c1c3cb0306 0x15ec56d84fb142e)) (q (w 0x2b7c1718928830b 0xf4c1588b7d0c3a 0xae41e5426d8796 0x13ec59543378c0a) (w 0x19c45eb86910946 0x2cae0ce8ee888a7 0x21e43ba822d1629 0xd0434884fb0af6))))))) (q (q (q (q (q (q (w 0x29b456f4b15862e 0x1a2a774c087012e 0x2b7a77ac6590cb6 0xf4c16d82e114ce) (w 0x12042be87750e6a 0x8540d687cd11e2 0x7c466c4a67837e 0x3bac34c869b14ce)) (q (w 0x15844084a679656 0x3bac5338b2b9a22 0xae4158803e94cf 0x3bde7748cda99b3) (w 0x61456d824505d5 0x24dc4e4876906b6 0x2f9c4d887170dd6 0x24441508ee90de6))) (q (q (w 0xdb41e5810910c6 0x1de418b8a6b06e2 0x2f9a0c2c0b10212 0x2c5434882a18e36) (w 0xa82175c1090682 0xd2c56f8691012e 0x248c17583b7052a 0x614229892d0d3e)) (q (w 0x11f456541858212 0x612150c40709fe 0xc5c77b41858aae 0xe6c1d1877910ca) (w 0x67410a818506d6 0x3184533888d037e 0x2b7a0c2c71f1dd6 0xbae14282951d96)))) (q (q (q (w 0xb8416d82d510e5 0x1cd436782eb07a6 0x15f435287751246 0x369c2ab88f90fb6) (w 0x61441f81ad03e2 0x61677581bf14ce 0x1de41b281411789 0x114a175c395064a)) (q (w 0xc941b2833701f2 0x23c447a806f00e2 0x6fc0d4855702ee 0x1a6c34c83951466) (w 0xbac47a406f8d2e 0x1be34d869700de 0x60a19bc3050c39 0x15f42bd84b709fe))) (q (q (w 0x1cb43b4826d0aae 0x24dc1a580150dc6 0x67c34889d50dd2 0x3e40a08119076a) (w 0x28cc51881bf06ca 0x218c48888d5072a 0x20fc10a81551046 0x3b620c1c06f0352)) (q (w 0x60e0378183064a 0x3b62136c2910c35 0x614037818305d6 0x2f9a037c71f1dd6) (w 0x1204045857d12d2 0x1be0378cb08307 0x32d20c2c2e11575 0xf6c16a406f80de))))) (q (q (q (q (w 0x1adc06c84d685d7 0xe0c348872909f6 0xb5c6ed83310682 0x90c10d82690046) (w 0xd5c002808700ae 0x4245f38b2106b6 0x28c433d8317079a 0x8e280857a800b)) (q (w 0x30cc2bd85010fb1 0x20846d48bfa81b3 0x24bc6d38bfa86e3 0x36606c83710ac2) (w 0x1f521b8c3091de1 0x1f421c1c48108fe 0x2f0c1c185dd0902 0x101e2be857b09f6))) (q (q (w 0x2064239859d1a19 0x15846d4881b103e 0xd6c1218245080e 0x24dc4e489bf0ed2) (w 0x4245f386eb0dda 0x256c2f287b088a7 0x35c420288830776 0x15f43b48a1108e6)) (q (w 0x22144448561063e 0x114c40287c11886 0xe8433d8c99195a 0x17a43d84453862e) (w 0xe0c27d833d1786 0x30c227fc57d0af6 0xa5423888830886 0x2214444808b196e)))) (q (q (q (w 0x279400287c11886 0x1da44bd87271422 0x1cec3d840058eea 0x15fc14a831f09f6) (w 0x15846d4881b103e 0x2b7c1dd800509fe 0x4d434c869708a6 0x161d0867b1932)) (q (w 0x174412382e5142d 0x246c202840d003e 0x32dc239824304d2 0x1b544df876906b6) (w 0x24dc36986ff1392 0x157c3a086eb0dda 0xa845f38cdb0ab6 0x369c084808b0306))) (q (q (w 0x2444411888d0fb6 0x4d418b800511aa 0x2f0c2ea8d84800b 0x15ec20384fb048a) (w 0x1bac49b87810ed2 0x1794620401f97ce 0x11cc441840512b6 0x15f43b48a111ae2)) (q (w 0x1f0462188851112 0x369200fccad003e 0xbf45e183b90bd2 0x15ec23b838309f6) (w 0x1b845a942478afa 0x2d4a134cbe71642 0x1f044428b55052a 0x91c3ba897b04d2)))))) (q (q (q (q (q (w 0x1a6434b801f15be 0x22340c187da803f 0x1bbc2e9401f803e 0x206420284fb0b3a) (w 0x1da465b84730afe 0x22c3768937137e 0x36a440d881f04d2 0x1a5c2b088050f6e)) (q (w 0xb9c36341838d32 0x2bbc31d8331054e 0x394c2ea8a1710ca 0x15fc48d84fb1786) (w 0x28dc4df8769196e 0x2f9c3a086ed126e 0x157c084808b0542 0x22343ed8da70ab6))) (q (q (w 0x235448888631046 0x141dd801f0306 0x7cc10481ff037e 0x160f98cdd0742) (w 0x32b437082eb15bd 0x7e0df8be7010e 0x16744ad82750ba5 0xeec44184050f62)) (q (w 0x22c18f8cb708e6 0x1f0462188851112 0x1a6434b801f1102 0x223477287da8307) (w 0xee42ce8ce4848f 0x22240458cb71106 0x7c3e08c43110a 0x91c34c86970306)))) (q (q (q (w 0x1dd43b4897b1422 0x1466e81bf01b2 0x160f9820903fe 0x245a00fc34b0025) (w 0x32dc1dd80f91c26 0x384c48d41838346 0x68c65b83bb01f2 0x1bc76e8004848f)) (q (w 0x275434b873e84d3 0x2d6c3778275003e 0xeec0a081191786 0x28c4134836506c6) (w 0x1bc002838d1466 0x28bc6ed8cea84d3 0x21c0448adf0776 0x25ec50881828543))) (q (q (w 0x120404587750ed2 0x1a5c3eb890d01b2 0x28441234183864a 0x369c3ba876912f6) (w 0x244c3ed82a101b2 0x243a0c1c31b0306 0x3a141118af31bda 0x36f2123c3631cbe)) (q (w 0xedc51783b90526 0x21c656815515be 0x1dd44bd81a3033e 0x3e41dd836301b2) (w 0x57455e40d986ca 0xd9408c80d88543 0x7fc0df82690306 0xe3451981f30412))))) (q (q (q (q (w 0x7cc66e806f000a 0x1a6447f400580de 0x160028cb480df 0x174206cc47b120d) (w 0x121439c41838bca 0xa9e495892e84d3 0x154c5088d7111dd 0xb841e988790e5a)) (q (w 0x1f32173cadf1982 0x40c53542eb8d36 0x1a6c3f6431b86e6 0x101e21d85368663) (w 0x3b3c49186a511f1 0x17b45d48402881b 0xc2c32644538bd2 0xb5227fc5e9090b))) (q (q (w 0x26da30dc28905e2 0x25c41346b79c06 0x1b8e34c87f48dc3 0x30a43f146f38ffa) (w 0x29e43f346ff928e 0x213c35e4717928e 0x1fac08187de8e37 0x1a6c3fe471f89a6)) (q (w 0xa4465547298fda 0x1cfe34b87f88e77 0x1ff240dc0ff0e0d 0x92416b481f8e7e) (w 0x4c714488185ee 0x4c0bb48898482 0x1a9448f4917802e 0x3dc0a7491f8d42)))) (q (q (q (w 0x251e74988dc9257 0xd941c8838712cd 0xa862aa82a092cf 0x9a24b4c6a511fd) (w 0x15f40b185090a1a 0x24dc4dc81a10af6 0x1cb43998107020a 0x9a60448a651cae)) (q (w 0x1acc2f4830b0c91 0x285e4868e36936f 0x247c47a869f11e1 0x22ac35288b4923f) (w 0xb840468a5494cf 0x2aee359800494f3 0x2af63ec83750f81 0xd8a58ac2e315b1))) (q (q (w 0x340098b538446 0x30a623f88b697f7 0x30ce0d483c10429 0x2ac658a8ab115b5) (w 0x247404b8447118d 0x305a463c8f31072 0x28dc239863b05c6 0x2b6c3b4876f1422)) (q (w 0x3da463c8c708fe 0xfe4025814f01ba 0x37426880f68097 0x174c32a859e9883) (w 0x17bc463840509ea 0x104060825d0c96 0xac415c804b029e 0x8d456f81bf0d66)))))))) (q (q (q (q (q (q (q (w 0x26b42ea81a902aa 0x7f429286911882 0x300456d425d8476 0x22da600c47f118f) (w 0x300441c80971362 0x17542f786b705b6 0x195c3378c89066e 0x8ec56f86b3065a)) (q (w 0xcb6348823d046a 0x31c23b8ba119b9 0x5dc03e80690562 0x97407c8111027a) (w 0x7f40d48155037e 0x17bc2df84f4827b 0x53c06080bf0c96 0x8d411d86b30096))) (q (q (w 0x5dc074811103fa 0x28e415c80710c06 0x31040d486b30522 0x23a2025c23b03fa) (w 0x12c09e825d92d2 0x155c29289ad0d22 0x30cc0fe81a90aea 0x24a42a988f28097)) (q (w 0x26e43c7857d0c76 0x1efc161871112be 0x1f3209ecadf0706 0x274a19bc7db0aa6) (w 0x1f2c2ab848105c2 0x8542b988db1152 0x2aec0df83c10b7f 0xb8c60046b795be)))) (q (q (q (w 0x28025d0ccbd12d3 0x1bc43ba4c3389a2 0x11dc060857d029e 0x3a2c63246f1837e) (w 0x22ac60b8809116e 0x1bc25d0cba11056 0x13b41968dff012e 0x53c07c811b0222)) (q (w 0x192c06080bd0176 0x6fc3598ba1060a 0x26b42ea81f115be 0x7f429286911866) (w 0x7f42ba8557196a 0x213432540c183e2 0x1de415c80c0865b 0x8ec02586b703fa))) (q (q (w 0x12044de83aa8097 0x13b66b1883e8183 0x22a43e585570181 0xf0410a857311b6) (w 0xdac56f8abb037e 0xae419640c18096 0x15f456d847711c2 0x15841e887331372)) (q (w 0x1acc45488e7101e 0x25c66e432d8476 0x24dc0d08cdc8d6f 0x32c40aa89a30de3) (w 0x574479484d8d6e 0x26ec4c048a9903a 0xa3c03a49bb95b6 0xec1f580eb044e))))) (q (q (q (q (w 0x11cc221840509ea 0x11dc05e80bb08e2 0xc1401f864b04be 0x2ee15c82350d66) (w 0x2ec41c88a90341 0x268c49b8a111376 0xcb442687790d6e 0x2f611d81bf15be)) (q (w 0x1da405d8adb116d 0x31943768937137e 0x20ac4558c171012 0x155c4268779017a) (w 0x8ec56f81bf065a 0x25c77683d08177 0x20cc4568a23017b 0x3040fe81f10176))) (q (q (w 0xdac0a3813f028a 0x2b7c55d81bf0096 0x2ee24082ea8097 0x1da42be80c19b4e) (w 0x2ec2be413f926e 0x1a6c38d41458ed2 0x11cc1f0805f004e 0x51450880bb08e2)) (q (w 0x32f42f4886501a2 0x68c0d085d512d2 0xebc1df8adf027e 0x2b7c6568cdd0302) (w 0xa0475c8184827f 0x6241db87b10326 0x22220a2c1bf0696 0xa1409e85e9077e)))) (q (q (q (w 0x4fc19b84ed028a 0x14943488c09195a 0x6fc0f489ad0baa 0xeda09eccb115be) (w 0xe8c3d888890312 0x1494604813d0736 0x4f60f4804b0aea 0x25ec1d583510589)) (q (w 0x4fe17087350d9e 0x6fc2df813d1969 0x365209ecadf1576 0x5dc005811101d2) (w 0x64e3d88778828b 0x177400f81450696 0x17545d085e90bce 0x149460489ad0d22))) (q (q (w 0xe8c48b8192828b 0x149460481450736 0x32d40a2c5750aae 0x12c09e81fd03e2) (w 0x239a025cadf037e 0xdd4134413d9ce6 0x1dd409f82ea8327 0x2ee61180bb0afa)) (q (w 0x23e444681930fb5 0x23544888863125e 0x2ee6568cdd0176 0x29e40d080610e35) (w 0x414083893708e2 0x4fc72b872d0eaa 0x21f4460837514ca 0x186240855311ee)))))) (q (q (q (q (q (w 0x4fc0c9c7551699 0x120403088f9111a 0x32c405d833709da 0x60465a8573195a) (w 0x6fc09e8573042a 0x41c23c873880c3 0x68c2be815702b2 0x143449b89b90342)) (q (w 0xf4439687330a12 0x23044088375184a 0x1a6c47b88eb109e 0x3b4a05dcc23012e) (w 0x208c63289370e5a 0x25c05d892f11f2 0x32d42ab8cb119ba 0x12c03081fd03e2))) (q (q (w 0x2b7c55d83af037e 0x23cc352891c8097 0x222448b83b680c3 0x37e423c8e968177) (w 0x68457c857d0af6 0x1cb439989371372 0x157c2ad8740827f 0x19fc4b08c6484d3)) (q (w 0xa3e2d585a711d6 0x86c16387211329 0x17dc654421b843a 0x2b6c22185410c16) (w 0x26e40d08c9d162a 0xa1449b8a11146e 0x295439687310e66 0x25c35982e307a6)))) (q (q (q (w 0x11e428488dc865b 0x150c749857d0af6 0x2054400881102c6 0x4fa1a8caf91016) (w 0x213c46086c504d2 0xd441478c6502b2 0x68c57c80d1020e 0x1ccc49b89b90342)) (q (w 0x4fe1ba83d10e5a 0xa3e2e284b509e9 0x379a1a8cabb0279 0x3b6a25ac36b1dba) (w 0x3894121850d9542 0x15cc656811d096a 0x156e12182c6896b 0x157e3e6869b0fb5))) (q (q (w 0x12d656f84b505c2 0x64e3ba81930af9 0x12d61a884b50095 0x85425a8cc11365) (w 0x12d61a88573075e 0x1de439681551d35 0x379c1b5838707a2 0x337404b8edb064a)) (q (w 0x37c44b345bf8ae6 0x2b7c0df85be8e37 0x12d40fe804b06a2 0x22dc16d8b748e43) (w 0x2b6c16288b508ee 0x259c12186a50afa 0xc94550870f0ed2 0x155445c86ed126e))))) (q (q (q (q (w 0x305c45586a118ca 0x22c445688091056 0x47425a81fd0e42 0x12c56f83510ae6) (w 0x23e2025c1bf0d66 0x27341a8c6a90d3a 0x1c8635487cc896b 0x16ea025c04b0969)) (q (w 0x35ac65b45bb9c62 0x1aa44554739848a 0x9ec1874801911e 0x16ac2d3867c861f) (w 0x202e2ee86928b57 0x205646c810910f9 0x21361f683e70b95 0x2fa23e9c5430fa5))) (q (q (w 0x1dd43b4897b13ca 0x22c43e9857a9163 0x14cc5828c0e8fa7 0x17743598e790d26) (w 0x30c23184529163 0x1a4413d866f0196 0x3a12229c6b30d26 0x22d61928dfb0452)) (q (w 0x5da45ccdf1163d 0x238a46ec0090016 0x3352471c8d90d42 0x1ec405d491d8d66) (w 0x17942f489148177 0x258612182450506 0x192a4b4c3410f61 0x227a4d1cb8d18e2)))) (q (q (q (w 0x21e24dec9290d3a 0x17a43494abb9766 0x2045dd8152969b 0x3bc00b819b0092) (w 0x2e86028815296eb 0x1acc325830f0c8d 0x2ece079819a861f 0x2fea5f4c0f10291)) (q (w 0x1c843e14bfb8f62 0x211434e89d48e43 0x2d4e1138b52908b 0x2282607c27306cd) (w 0x1aa447b48a18d2e 0x257c64788ee9847 0xf4c479872d17a6 0x3b5c43e88f1065a))) (q (q (w 0x25c0e9869b0d32 0x914085432d95be 0x1aec3a286db081e 0x11d420f83df0d8a) (w 0x150c2a4802510f2 0x684162816302c2 0x87449b895f1422 0xf4c52a89b10e5a)) (q (w 0x74c09a832d11f2 0x2b7c04b852509a6 0x175437b8ea2804b 0xdac1b689ad1876) (w 0x24dc3c0872d07a2 0x106a085c2450dd6 0x196c22784f50012 0x2e34325877908ae))))))) (q (q (q (q (q (q (w 0xf041558a391956 0x1ac2196c6b30572 0x184c34880030cca 0x102423c836b06da) (w 0x1cb423a847107a2 0x1c444af87af0ea6 0x17402f82c70e16 0xb7c16e82e30d7a)) (q (w 0x8ec1964003848a 0x5540018181028a 0x68407c8105020e 0x2f4c477810b0346) (w 0x1a5c34c8ed711e2 0x14941d781d3033a 0x213c47582db012e 0xb8c479887d1182))) (q (q (w 0x23e456f8af1004a 0x108449f82c68007 0x1c143c483e5050e 0x41c0b186c30ef6) (w 0x91408581a30342 0x3b6c4918bd31236 0x2234431891111aa 0xb7c16e82e30a4a)) (q (w 0x1a84352869b15be 0xb8c001869b1252 0x2bc41d781d3004a 0x982001cadf012e) (w 0xb419284d1051e 0x1a440a8814d04ea 0xd9c1b28a33135a 0x1494001811d072a)))) (q (q (q (w 0xe76a8af10096 0x17541f785090d05 0x11e447785d10e86 0x90c1228405081e) (w 0x17c163847508e2 0x34408386bd00ba 0x26e40d081a315f2 0x24dc4af8a1112a2)) (q (w 0x604396872f0e66 0x21f41ba813f07a2 0x1acc475884f1182 0x25c1d784d303a6) (w 0x9656f8af10006 0x251a016c21f0435 0x68c52a821d1222 0x74c1e8872d126e))) (q (q (w 0xa1c52c840e80bb 0x1b0c36287050e8a 0xb41ef816102c6 0x14241ef805d05ba) (w 0x1524083857b08ea 0x2be423c81630a86 0x26e40c981a10346 0x1cd449b895f1422)) (q (w 0x1a6c352872d0e66 0xebc0e9837507a2 0x134c0128cc9012e 0xe56f8af10006) (w 0x961e0832512cd 0x23b408e85bf1db6 0x74c56f8af10006 0x244c012892c805b))))) (q (q (q (q (w 0x1a6c350811d0b7e 0x74c56f8003005a 0xc746f3400395e2 0xc25a4025870e) (w 0xb634d89068007 0x59a001c0031969 0x77c4a5405d83be 0x39d2082cd331046)) (q (w 0x1acc62a410b8d66 0x77c0f387b6827f 0x5862058b24828b 0x8a20b1c5990b79) (w 0x33720c0c59b04b6 0xe8c5a6421b8ae6 0xe6c3388690843b 0x1acc30b8b48851f))) (q (q (w 0x28444f28020865b 0x15e4356868086db 0x12dc1b687690f42 0x193423b84950806) (w 0x102c12289710baa 0xfbe1228d8487bf 0x135423b854508dd 0x17544df875f0c9a)) (q (w 0x26544b887230e4a 0xdd435982450816 0x103e1718cbc8813 0x218430c831f0f61) (w 0x2c142ce85e1015a 0x309220fc4030d66 0x177c20f442183be 0x107e19686b31b6a)))) (q (q (q (w 0x3402268c00319b9 0x1bbc5ff859d001a 0xf3c1f7836b11de 0x1e643c78735126a) (w 0x142647686b30c76 0x22242dfc90f027d 0x1a4c34683a3003e 0x7e47685090baa)) (q (w 0x329c4bb829900e9 0x20404381b51cb6 0x13ec2958bbb0456 0x59c0f387cd003e) (w 0x20440b683c1077e 0x21f4476847f00ba 0x3b3c34d86991752 0x3b6c65e8adf0d66))) (q (q (w 0x59e39a8192803f 0x64e0f3808d07a6 0xe8c22981b302a1 0x2dd411744538092) (w 0x33404c809d1266 0x20402483a30186 0x24cc0cd45099776 0x21c0da80c50276)) (q (w 0x9ec582891b0e72 0x14cc5dd80810a12 0xefc432804908a6 0x244c359816d0782) (w 0x77c60c83d28277 0x1f6c09d8d331046 0x11fc4918ba90326 0x7c44688f90d4a)))))) (q (q (q (q (q (w 0x2b7c3598cbd1db6 0x7e56f840f027a 0x192c0ef847713a5 0xae4699881108a7) (w 0x177e35983c10562 0x16fe44480130b7d 0xc2c3e681e705cd 0x8744588bdd09f6)) (q (w 0x1acc2df83a30bd2 0xb9e47688c311b2 0x204434884fb184d 0xb9c1df839b0696) (w 0xb9e34d8ecf0bbe 0xae469984531045 0x114e35983c10562 0x64e3ed8da70325))) (q (q (w 0x4ec432847709fd 0x235c47386b3077e 0xe6c1a58aba8277 0x34cc41183cb03be) (w 0x248c22981930276 0xb9c44688f90d4a 0x87209dcadf1db6 0x5b41df88650a12)) (q (w 0xb9e46b86b31b6a 0x5d457080990285 0x28e4337844f0d22 0xcb45dd82b70c3a) (w 0x37da0a1c6b31b6a 0x50c2df84ff8736 0x1f341968bbb043a 0x36d434d8ecf1186)))) (q (q (q (w 0x13fc1e545098d66 0xcb40a18bbb05ce 0x235c3ed86a51246 0x36d476d850911f2) (w 0x7c09d82db05c2 0x23da00fcadf0d66 0x17209dc87d06ea 0x17634d881108fe)) (q (w 0x24bc1ba85010209 0x50e02e88e7111a 0x28dc34086ab1629 0xf3c397873112a2) (w 0x236447b813b0a02 0xec467242e78d36 0x248c6e4859d1baa 0x1a941ba850112a6))) (q (q (w 0x239c44688f9125e 0x50c1e083bf05ce 0x1acc2078cbd1db6 0x11dc24287cc8287) (w 0x1ab443c857903ce 0x26e41df86810b7e 0x1ccc2ea881112a2 0xf3c4a98c270e5e)) (q (w 0x23dc2ef813b0a02 0x1a6c76788d911da 0x14f426a42e78d66 0x107c23b8db70af2) (w 0x26e4432830b0c9a 0x1ccc2ea83bf13ca 0xf3c4a981050e5a 0x64c1ba85011246))))) (q (q (q (q (w 0x23e4229892f0d4a 0x397c17388e7111a 0x23ba082c6b31db6 0x107c196850107be) (w 0x230447b813b0f9a 0x397c43e88d9109e 0x3b6c34d86971d9e 0x1acc16d8db505c2)) (q (w 0xedc0b685568277 0x21842cc85fb088a 0x193423b84950806 0x25c418b85d50c92) (w 0x246c6db82450812 0x1a94491841f065a 0x1f6c1ba85011db6 0x235447c88d7125e))) (q (q (w 0x239c44688631222 0xb6c1708db50276 0x1acc00f8143020a 0x2734268804b15be) (w 0x3400b8776803f 0x1dfc1f741058026 0x50e205889a8277 0x7e00f80030435)) (q (w 0x64e4388ae10ecd 0xe542ba81151dbd 0x1a6c47642e7803e 0xefc38d8865065b) (w 0x2b6a1efc1150782 0x32f402e882303be 0xdac1e787331372 0x177a02ecd331dbe)))) (q (q (q (w 0xf2a204c4530d36 0x174204871b047e 0x3b7a02ec11507be 0x17608a805d0722) (w 0xc9455085c11ad9 0xae43248a2d1db6 0x1acc2078db50e36 0x4fa1efc2db022a)) (q (w 0x6d40c98cf714c6 0xc941d882750b42 0x28cc1b38e1302da 0xe4458083cb12ce) (w 0xf7c11b82350472 0x45402e82db05c6 0x2b7c35982e719ba 0x273400f804b0006))) (q (q (w 0x3bca001c0030436 0xa00fca310d66 0x9cc3d5400386a2 0x248c2a988f08097) (w 0xf1c15b819a80bb 0x180c1558dce8327 0x3a9c32f419b8d66 0x19c473c41b58cba)) (q (w 0xe0018cb485cf 0xe441efcc0f02a1 0xe0018cb08813 0xd6a20fc753196d) (w 0x19c43474445862e 0x1216584845a88a7 0x2022268c3f71835 0x15544044509838e)))))))))) (q (q (q (q (q (w 0x184e0b888488bbf 0x9ec154c2a91111 0x111c0ae8b6a8c3b 0x1ec400b8e84888f) (w 0x25c0e3898c8d03 0x1a8644a88311022 0x15562aa89cb18c9 0x1ab60e381d10f6d)) (q (w 0x20e235dc0350295 0xb140d086bd9c1e 0x3a12361c6cf12f6 0x15cc34046db8f62) (w 0x1bde1a5865e8d03 0x13740a64705867a 0x1a74432470b89d6 0x367441f471b9132))) (q (q (w 0x1a0648786808e87 0xd9a3a2c6991211 0x5c5fd4767822a 0x2e5c6f3477b8482) (w 0x18d43dc477f823a 0x9bc1b346358d5a 0x7cc08a83dd0626 0x325c44f46ad871a)) (q (w 0x203c2b08e3e8f13 0x3e408e88e111ce 0x20622b0c11d105e 0x23ba3d5c8050e72) (w 0x1552417c87d0e72 0x268c51c487188fe 0x36d42df86b30c32 0x1a7449648798d66)))) (q (q (q (w 0x228445246a38d46 0x1a7444b46a38d46 0xeec6da85be9143 0x8241868c590772) (w 0xee443c430d8d66 0x22fa43cc30d18ae 0x1acc1b8821d0a4a 0x1374258892a9163)) (q (w 0xa646cd8e510cc2 0x126c30283fd0762 0x19245c6828118e2 0xef418686b30c96) (w 0x1da478ce5f0772 0x1b64334866b01da 0x1f3447b8e930d62 0x23e4475884f10fa))) (q (q (w 0x152402f80271022 0x344238847307c2 0x28443d781a10346 0x1da43b5897b0dca) (w 0x182c060857d0eea 0x15d42ab8edb11e2 0x33740df830d026a 0xee405d88b104ce)) (q (w 0xf740028879077a 0x32b43598db50776 0x1665a8879061a 0x1acc6da83bb0175) (w 0xef4002839d072e 0x243c6d7400590f2 0x1acc1dc80278b7e 0x14184830300ef))))) (q (q (q (w 0xc56f840d096a 0x10341dd8076800b 0x8ba03bc4b50006 0x195c22683b702e6) (w 0x2ea411a8dd50c0a 0x2a469d40c18d66 0x32f2068c299044a 0x15e4060876f179a)) (q (w 0x13ec2958bbb178e 0x294411c8bc30d1e 0x2ea462b827b05b6 0xe741de85570d66) (w 0x3060f98c590706 0x1a6c0ee8dc91801 0x4f4046882f0f56 0x32f476d859d0abe))) (q (w 0x31642b983830182 0xef42ab8c5705b6 0x7cc11a86b31baa 0x31645d480d1196a) (w 0x103435981f314a2 0xe741de8adf000a 0x30600184b500ee 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1008928924963815577),(2,8892339572452296605849),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,1188999232510689289),(15,616566985572872814676323672209),(16,465561775529117575924051373723523234676770),(17,12987052816778924843040),(18,1094492919233421465),(19,8781708647605806137512),(22,15033172059),(31,1121528814205984944),(34,65289410570967669760229511),(37,126455515504777),(45,55497419007053436558229601451265015874),(46,128649974784093),(48,16108044400),(50,66497229585940075653529739),(55,128657893859424),(59,1008928923755806873),(60,9187564047075276095689),(85,95668115996815),(86,1071986469458690252),(92,941344690694856838),(93,68915671611059932532818076),(94,2398328957002045448218),(96,8265145747806019117209),(106,8523395679932775022793),(108,123157584699488),(111,954869236089905301),(130,8412526040113757782044),(133,8523413698179507732623),(152,963870386017198219),(157,13023869747030877724719),(158,1753174),(159,1058470172212674698),(161,1035930174715650106),(162,702640713217089569),(175,711654509138894875),(176,13208413754460270772311),(177,1612413468081176614),(178,7896044219949998620695),(179,11843246594518535110670),(181,8191075032089131884683),(188,500183997194510350889679683723),(189,3383607),(192,8634098644228005576842),(193,9187550532425552830630),(194,2398288416358994722833),(195,1697919188905361425),(198,121508115734677),(201,544751652587908354480348020884),(204,8154433759264942268552),(205,8707921672963121168558),(218,9003105606937009897652),(269,14967037982),(270,1121528812863299737),(273,873790146729820294),(274,873792345753075846),(275,873796743799586950),(276,124804368777350),(277,2535581006945450583438105581576206),(278,130845172359183),(279,873791246241448070),(280,873793445264703622),(281,873797843311214726),(288,107214464712872),(291,2765623194639086575196547383369849788999811206),(302,15705309280),(303,1035927981531660455),(304,1035923583082487942),(305,1035927981128999046),(306,1035927981531652230),(308,123314123386407213708361757),(309,1026942225236975816),(310,8781708637711678005421),(323,10994736881380184383498),(327,1121529912375025817),(333,837765199746654346),(334,1076485117055426698),(335,1053944578930204810),(336,29319808829410534100279318),(339,16644980856),(340,1026919682966642856),(371,9187573055923462537397),(373,9664700432),(383,8892402596457995296913),(391,596758433787095266784433242256),(393,72542670448848202592682128),(396,11289920815357093109778),(397,3210026233041166532633),(405,837769598330101906),(406,1876093),(407,1089973376486105234),(408,10201571352),(411,79171347521552),(415,8523350641186648252554),(424,59),(431,4706091024657837519533771406647470),(438,68623707732133950399835851584589807650),(440,5050916750347700345027857330045097),(449,131951059804241),(468,1116998273120780440),(469,11806208971939372072977),(495,65288783485260751829147798),(497,282270278373146871828672757766),(498,194621209395299),(503,13208337187767973240879),(515,8597191663976556691608),(516,7969817691493806317718),(518,234),(519,131945757810735),(523,126458200129735),(524,117661167575174),(525,126457260597382),(526,126458200121478),(527,1932100870829899790),(528,4612122915974116999197),(533,12483543070),(546,1396214294466838550),(547,34156102417190208386867217),(548,1099011915513651410),(549,1008911880251637793),(551,13691871370),(552,1616854395612930118),(553,1121529913448792245),(554,2515288693821595332952751874785324),(557,1071985919098724522),(573,1008906933858443360),(578,4929214864178786508055403566620806),(579,20771479616320842147974504603294384145),(591,131956429430928),(592,13577348635934797389872),(597,12470512453668838203410),(601,117661972979858),(602,186),(609,9039931532844889342146),(616,614091710584585833374241366214),(630,86867928915998),(636,8486502191235264069775),(638,1288055334031802390),(639,136903694655641),(644,7084252339176946802719),(646,102816619479190),(650,72846193360509896198996128),(653,8412728726839155589314),(662,9187505493132019597506),(663,8412728726838417309849),(682,29319808793381737081315342),(683,15033663581),(684,9187564047073396785321),(685,1360178899841269774),(687,1179664),(688,39880551945741150609330714992273907744),(692,15034196124),(693,34155991763778151360233489),(717,15705358563),(719,16242262243),(720,16242229475),(721,16040878255),(722,1058442130840871051),(725,206716307021912),(733,31435871654537908059422734),(735,8670996657966157234344),(748,2951812335760220307470),(749,596759038434531075377449156784),(751,7084252339178893434944),(759,1080992019110232232),(760,614091105974102072920221810888),(761,1117024664621220008),(775,564568668182809485254904529056),(777,58035339130936131205513280),(778,8781708621766947094667),(781,8781492448434943303822),(782,1049464069583937707),(783,130307833036972),(784,131957301805228),(793,108203030283585266032975910),(794,711654512695975969),(809,4316799350066922192914),(822,13724936101522781667380),(827,134706416484532),(828,136355885252788),(832,73450656261288018413158559),(837,9187577560622870315190),(842,1121520015226888345),(848,86445059002895915486494767),(849,1982650),(851,1917114),(854,72542670444344602361274512),(859,10603585551),(860,4464580488031405129753),(861,65288156192370657376403591),(862,8855148803289835233310),(863,11031603344631304355874),(864,2312442300355490579888528234397714),(865,8782877617357913024862267493269518),(866,15089733908562725388294),(867,15089887040847405711394),(868,1508763056686546982),(869,34155991687204313848217632),(870,3514655),(871,3547439),(872,157784281120800),(873,3350793),(874,3481873),(875,3547409),(877,601707776203305038068497842322),(878,3547417),(879,19647110820272602343530518),(880,819741997224288271),(881,128653062021144),(883,2398328948755641090070),(887,9187573042176412975271),(888,1860073509670305806),(889,15704719384),(890,14647165183078376472610),(891,133605830860978),(892,869293696008290350),(893,3186987),(894,8191142586633432547467),(895,1116992773347090489),(896,900812294585450633),(898,16309305525),(899,1288055334098952214),(900,1445681871819456550),(901,67405547493827958780666004),(903,3481903),(905,34155991687194967395319822),(907,1116998270905163831),(909,102266662387880),(910,3055923),(911,6715326495140123959319),(912,12483428368),(915,3547447),(916,1245208),(917,711649014735487006),(922,3547457),(923,3285347),(924,31133049948863736691679246),(925,1085496717980688557),(926,1035908187906162790),(927,133051108532248),(928,15052993570294320398402),(929,1008893188419584033),(930,1053941280395296893),(931,8191327264457543041159),(932,1288055334098952218),(933,67707852749232456374354064),(934,3579064711052024610830),(936,1121530461929537689),(937,3514703),(939,282277532887434866873424109578),(940,569520428339951009103682797762),(941,3449175),(943,3514711),(946,3416411),(947,828762947891486873),(952,3579082729848245256224),(953,8966180598543021744322),(955,702641815480746012),(956,7084391996402779259034),(957,8412544060560386654376),(959,534855084556336815274632355976),(960,3449191),(961,31435871654542306642878486),(964,8855274904080005603375),(965,9187550532427432255689),(966,1053922586415644778),(969,299615645646426766220542205984),(970,589331096078066865362450088071),(971,1008925627905581208),(973,2515308503280075497729613917339700),(974,75263934179643328942039193),(975,4888650044971741538728028323463344),(977,36573843403009611417452576),(978,1026942225639629000),(982,824256598411174023),(983,3416445),(984,1026919683100868776),(985,1013431976244936864),(989,106394622792077815088644128),(990,8892402621749313249456),(991,8855301942176215605295),(995,10588822942266880737311),(1001,29319808829440770737168406),(1008,684627416971264024),(1013,963870386016215063),(1016,810742502202212376),(1024,12886425664),(1025,7896026202252887867535),(1029,1121528813870317752),(1030,1035943925054292115),(1034,963870381855465495),(1037,10551929449170115747865),(1039,16241590296),(1042,73450877460088965743984778),(1044,38219077798237607464932362195090923552),(1050,810742502202261534),(1056,7121276478999942758446),(1057,4503145590547870250863577975439414),(1058,102264380407942),(1060,864771402066083904),(1061,8633918497494601515146),(1062,130857454854339),(1064,80273610948698),(1065,1008886590141939808),(1066,238048629882912),(1067,4169450593402942259232),(1069,86441553801710807428620317),(1071,133605831188693),(1072,133605831123122),(1074,98967590600828),(1075,864786793550454801),(1076,67102135172563114608607318),(1079,972895731106177177),(1080,34155733482308734195834894),(1085,1008885483583037465),(1088,8781474434036165386382),(1092,1026919682631098536),(1096,10470006812),(1100,837768498281513018),(1102,954862087452139666),(1104,123157785583712),(1108,1080949679992332315),(1114,73450139590326567721648266),(1116,569521333742904006832356163752),(1123,34155991763780352531103776),(1128,9187573055923462873301),(1134,86871888846983),(1137,16242098262),(1138,1117015867252736089),(1149,1008905284121591904),(1156,1053941280395296874),(1159,124806650757288),(1163,68915413320611903885770907),(1166,1058470172212813997),(1167,1982698),(1168,16644915320),(1176,8264925050529462878257),(1177,1026942225639678146),(1178,3383655),(1179,3383583),(1180,2629919),(1181,1445673074652561430),(1182,101167352160422),(1184,9150621011627119288416),(1185,9150621011629736509529),(1186,69518842983037269615321177),(1188,9150666047626010296409),(1190,2941215),(1191,19647110820264355939139598),(1192,3449209),(1194,1445722008624889912),(1195,1661894789933236280),(1196,1697919188905623600),(1197,1094503917638443206),(1198,8412692696941886718105),(1199,3383599),(1200,5050775606442694630595751628365863),(1201,1697874653785276430),(1202,36574175471427282584993817),(1204,1103507265045233832),(1205,29319698112917294823948302),(1206,614090803816416130059610947782),(1207,98417969029258),(1208,36573843430029008950460454),(1209,3481959),(1210,100617260703894),(1211,1026940026280878283),(1212,3023183),(1213,3547423),(1214,1058448728514674830),(1215,11142297321521979711530),(1216,11806425149669892284448),(1217,1080949679992873053),(1218,14206428078128464511811598),(1219,130857723322563),(1220,8855274911783164182555),(1221,68916963040788673358667911),(1222,10552240204141474078734),(1223,116009685147786),(1224,8965991420966902775942),(1225,968374535870169230),(1226,11437526296992653131814),(1227,136355885252793),(1228,999917328803635350),(1229,126457864577158),(1230,1062978716488294539),(1231,1085496714558021771),(1232,1364608281359892494),(1234,10551974489564368805902),(1235,1080994768225058986),(1236,1013416029701980302),(1237,8781695141208057634991),(1238,1121523864993988761),(1239,2398328948755641057294),(1240,2398292919958622093326),(1241,86319984803898),(1242,8191322730618527359118),(1243,9187564045974891733137),(1244,3514721),(1245,34155733486830477442932768),(1246,16107651184),(1247,3481935),(1248,1085473625417785504),(1249,8892344075504450085024),(1250,2951812344557387202574),(1251,255041945181136770822800809998),(1252,3449143),(1254,1523770),(1255,195),(1256,707150362641645626),(1258,80273610948732),(1259,1445681871819423758),(1260,1400655221998616608),(1261,19647073926779507122053142),(1262,2810167),(1263,1292563883072208918),(1264,2810143),(1265,26599578080272879938953242),(1266,3383639),(1267,3088727),(1268,2547999),(1269,69519986937908557633470598),(1270,1292563332980850710),(1271,819735405792378934),(1272,8781442908839042203787),(1273,29319845722928921377816598),(1274,8191196629828960985235),(1275,15973753047),(1276,133606032556210),(1277,842270997189091467),(1278,8191196639724632793227),(1279,1589797059895279630),(1280,116560246309013),(1281,842260551895662682),(1282,8781708627814328426662),(1283,8191196638075298168971),(1284,122060220686486),(1285,1062978718233223343),(1286,1094504467595583658),(1287,2398292928205429145614),(1288,3383631),(1289,31133086873864435977625614),(1290,1585381974309797920),(1291,1089970077414260850),(1292,1085494517078286505),(1293,2744607),(1294,2941271),(1295,26599578080260235488075790),(1296,130857387450534),(1297,1008892084880662555),(1298,16309330130),(1299,14508844000472858901004302),(1300,72846562326922064265871494),(1301,999917329071677587),(1302,614091106047893552814687125672),(1303,8781519474430888452238),(1304,16711983288),(1305,842274297670213779),(1306,1085498366644265136),(1307,3481969),(1308,130857655943341),(1309,131957301846188),(1310,8191322730068637335705),(1311,7084382987553988771984),(1312,1035929631336022183),(1313,999917878962053270),(1314,1035927975893524519),(1315,65289669010057027776749704),(1316,1022417731398590602),(1317,11437765008663691845682),(1318,1693488165703065656),(1319,6899798441129872670736),(1320,55616823422433217888854151),(1321,54710092195759845534777488),(1322,2398292928205697581070),(1323,12483633308),(1325,13872496542762075086873),(1326,13208332681419566800943),(1327,8191196629828961018006),(1328,1071985919098314891),(1329,1071985919098216587),(1330,96718529974000387191210001),(1331,15705047104),(1332,1445686270402904086),(1333,2398328961401299927062),(1334,130853629173902),(1335,1071952929991499918),(1336,8264825944947636494359),(1337,65591900464948588764602508),(1338,7416487435123968778406),(1339,8855301948225745174700),(1340,292759817121169425),(1341,13577366650333239574576),(1342,1116998273120706712),(1343,1013428124329910414),(1344,616567288431679170618536394952),(1345,13872496542762007986201),(1346,6789194545579405934697),(1347,75264635363109006095352008),(1348,1121515066820534441),(1349,14564352151),(1350,16108069073),(1351,8486326530506415587462),(1352,569519520206555583657253429382),(1353,106115020226720),(1354,515043509754858294182025461899),(1355,68010268680587349425651862),(1356,8892357587952331268290),(1357,1121529363693240532),(1358,8191075032088930558091),(1359,8539496118570289373311757392994342),(1360,1094477526070509718),(1361,1013431976446238880),(1362,1094477526070542490),(1363,106115221528736),(1364,1013431975439237276),(1365,1013397337668722827),(1366,7822338328240803946633),(1367,119311374540934),(1368,34156139337732941200875552),(1369,1099011914909532372),(1370,1013412731167121555),(1371,136905573990569),(1372,16107044923),(1374,9150404794861318774800),(1375,1094498968359362743),(1376,8302034753246612430993),(1377,1400637078378823694),(1378,16926990841650492131688462),(1379,8855450587357031080093),(1380,9187564047074940551344),(1381,29319698144468883111936022),(1382,1292586425275514912),(1383,29319698112917294823981070),(1384,5756068777307792465944),(1385,515043509127709532471063355532),(1386,8191070525190499868814),(1387,1099011914909311159),(1388,1657386792527863856),(1389,1585329197751697440),(1390,1117026313418997970),(1391,1425454),(1393,3579064711052293357600),(1394,1544765462205054998),(1395,12617982821816877670422),(1396,101250895091998261088796686),(1397,26599578134303431016497166),(1398,29319698112917294823981078),(1399,1657386792527921249),(1401,8966176068551893532811),(1402,9150679551831715512498),(1403,8892402627248079167657),(1405,869295894494970001),(1406,1035925232752582790),(1407,1040432130579177622),(1408,100616656593031),(1409,55616491349509745386070151),(1410,73451025250241279394758856),(1411,29319661219450040407744537),(1412,73450914385104509913620614),(1413,69521425955105635693035714),(1414,238048629948448),(1415,194068164837408),(1416,549710667370013839713662861458),(1417,34156139369260889183813712),(1419,1121523865061089449),(1420,616567892894588977933727752392),(1421,1121520017039089872),(1422,74962440756647601322213550),(1423,8486331036855090659496),(1424,10551929453568162258970),(1425,16175161566),(1426,13208413754460270772294),(1427,13208891140419489685574),(1428,824256049930616982),(1429,85770296369245),(1430,869295345343209638),(1431,950360688727310483),(1432,9187550532427432263849),(1433,1121529913046130869),(1434,15772475614),(1435,71939646596776410226426050),(1436,1121530463808970968),(1437,75264118786712700272050370),(1438,75264598406563314047271062),(1439,1080992019110232231),(1440,616567288431679170616388649127),(1441,1121529911972389045),(1442,5030592245946530158944270576828599),(1443,1013428677173059743),(1445,436899746356125713),(1447,1121528814205984976),(1448,1076448282543308939),(1449,7158165463545855164550),(1450,1288047087694594065),(1451,96718234826095207838384153),(1452,101167352135815),(1453,1121530462130938039),(1454,1040432681274515591),(1455,1013431975707648145),(1456,1053937981860438159),(1457,299615645461891771489036132384),(1458,12507189738243388162054),(1459,16175128798),(1460,1657386792527462417),(1462,4169297444074959347729),(1463,1094475876803010707),(1464,8597223194669492920498),(1465,828762948696940713),(1467,8855509141299683631306),(1468,8966198612941531087050),(1469,12618009843415447429145),(1470,71938244396500788295458962),(1471,188570606698528),(1472,8191075032088662122631),(1473,1040428282691272873),(1474,73450729886136926427553966),(1475,1288114707726852118),(1476,1441205211435040793),(1477,599232500440079158687003467976),(1479,74962366992199753001500882),(1480,1121529913046163637),(1481,1094504467595583690),(1482,8191327264457341984921),(1484,1071983720075436198),(1485,16645005524),(1486,8523395679932774531207),(1487,8929066404872709161106),(1488,4381495706021261492624337325392006),(1489,11437526291494759243798),(1490,596756016009306079611418329248),(1491,1540287703315832854),(1492,1080994768224805051),(1493,1094477526137757862),(1494,534854176828936409132123234440),(1495,12987070831176628568093),(1496,71939646596776408078729384),(1497,66498779112442267255906444),(1498,8892357580805304238225),(1499,9187505488733838868674),(1500,71939646596776410427867330),(1501,9187505488733100589209),(1502,1121502421899804825),(1503,4665518776601335753301451318296770),(1504,616566986015765833424005963970),(1505,1121523865061171353),(1506,1121529912375042229),(1507,16443654356),(1508,1121523865061040297),(1509,1121520016703463627),(1511,119311374540951),(1512,71939646596776410830545111),(1514,10551785325185745502233),(1515,1121529911972421813),(1516,73450729886136926427529384),(1517,9187573052624927908041),(1518,5050916750347848072103384092901548),(1519,71939757254709658328088714),(1520,9187564044322335940742),(1521,1121530462131069129),(1522,1860043276859138130),(1523,10551929453568162258958),(1524,55617266144289887205113992),(1525,8966117537701804040339),(1526,1121529913046393045),(1527,8966117537701803770003),(1528,8892402627796627038377),(1529,900812295659192457),(1530,1085498366040219821),(1531,1094477525197996179),(1532,255035295166715121084143968278),(1534,7379494858986439647366),(1535,1121523315305160857),(1536,4169432588352093552672),(1537,51683312953622706023219214),(1538,8191178615430451511443),(1539,11437373169657520111641),(1540,16711983320),(1541,16926990841650492131713038),(1542,1121523865061171369),(1544,75264561540083570320007348),(1545,34155991763778153507848224),(1546,8191178615430451503246),(1547,864777994169081871),(1549,614091710584585833374241325254),(1550,106114214731921),(1551,8191322730068435910791),(1552,128655075008566),(1553,16643981371),(1556,1080969470195408960),(1557,648596970684858415),(1558,1058448728716075162),(1559,227054520418318),(1560,8966189605742276329642),(1561,134702188167317),(1562,1058448728715903115),(1563,544988887400325145),(1564,1445681871819456526),(1566,8412728729037172129949),(1567,102816485294234),(1570,133605831155925),(1571,8781442908838773792903),(1572,1094503917571219669),(1573,8892402596458196713614),(1574,119311374639250),(1575,8781695141208057569449),(1576,1013412731167154318),(1577,8781708649256617066634),(1579,869291496448450713),(1580,869287647553724561),(1581,1049465169229701254),(1582,869295894964723857),(1583,999886538719502471),(1585,544755278406032920444406988938),(1586,10551947455322220896270),(1587,1896072624640639014),(1588,67103352950434546278785162),(1589,4827785482278861670450123736801302),(1590,9150670557827942441133),(1591,1855545175863590960),(1592,1008921229120831632),(1593,105565130203292),(1594,6899906535768877908119),(1595,873796744135131270),(1596,8966135548799832473746),(1597,8929034874177625145458),(1598,8486502191235264069766),(1599,1896081971361939512),(1600,70428415436174596618125454),(1601,71939609536631984769859759),(1602,71938244391981243870298246),(1603,968361341193633882),(1604,71939609680754869359984774),(1605,684600475714592801),(1606,1116954837042126938),(1607,11142297321521979711502),(1608,968376734960574611),(1609,8781690629910171271334),(1610,7932816107608877383704),(1612,15369437304),(1613,279794095952418218034696757270),(1614,1504264404458881038),(1615,1071983720074961031),(1616,8486511180284925698087),(1617,9003020029747459407968),(1618,9187564047074940698790),(1621,1085496717980573866),(1622,86871082655759),(1623,12885647424),(1624,1572928),(1625,15033409632),(1626,1835104),(1627,1504258906229702670),(1628,1657386792259026961),(1629,16107151472),(1630,1966192),(1631,1884262),(1632,12885925952),(1633,1008885488952279121),(1634,1490998),(1635,9187577558973266985127),(1636,12214558774),(1637,15033172027),(1638,15033909344),(1639,12987070831177165439005),(1640,1071985919098462378),(1641,160949132097932079029763121166),(1643,8412584591307564245127),(1644,136905372786861),(1646,1294366),(1647,62870636585520378912563215),(1648,564559297937638673671957897362),(1649,70729023428980979499384970),(1650,1117026313418735794),(1651,8191142586633432539271),(1652,55012618834602977764950150),(1654,1035914781552861214),(1655,824256600088977543),(1656,1117026313418776754),(1657,7084337941660231131200),(1658,1085464278964977830),(1659,8892402628897749205164),(1660,72844938756707060769087634),(1661,7084391984856363483200),(1662,102816283992218),(1663,1116998273120755879),(1664,8781690634858845749382),(1665,8966189605742276296870),(1666,1035945574924869696),(1667,8966189605742343676070),(1668,8781672597917730701482),(1669,9150670557278186635437),(1671,121510397894802),(1672,85768417288283),(1673,8264857502583775559738),(1674,1013397337601654926),(1675,9187564047075141615785),(1676,1585329197751664672),(1677,123159598211216),(1678,1116976276981891161),(1679,596759038582136557562832109744),(1680,8264979100320718872634),(1681,8191322730618527391891),(1682,73450730043779953600913542),(1683,788217355763310608),(1684,9187505475537685807239),(1685,1585320401054203921),(1686,1058470169796796554),(1687,7932924197847889485967),(1688,131407076417707),(1689,10469777501),(1690,16175194339),(1691,8302034751048058667164),(1692,55617118610871343442477204),(1693,6899802946929194852494),(1694,8781708649256550097071),(1695,589328374592844532013784752298),(1696,14832705692),(1697,8781708627814932406441),(1698,1121502421899878560),(1699,1013432525933666450),(1700,8781690634856295686279),(1701,8412728724089973784721),(1702,1071953480082710663),(1703,589326863472449989976341733542),(1704,1085496717980590253),(1705,64986662710816038026526806),(1706,911191879182720413592772280353),(1707,8781447412438468468878),(1708,134705611301043),(1709,596756016009306079611686912194),(1710,8228225256203448934566),(1711,4888635187575354732396552516026544),(1712,73450729872625577655386280),(1714,1094503917571219657),(1715,9187573052624927580329),(1716,963886882651439303),(1719,56221839824645732097507474),(1721,75264229494205887253414082),(1722,1121502422369714342),(1723,9150422813659485626426),(1724,9150548930945954291766),(1725,1121523865061171383),(1726,1117015863091470423),(1727,128651182694475),(1728,869295345208991904),(1729,869295345141883040),(1731,136904768422069),(1732,131955691233424),(1733,1103483076057931942),(1734,1071953480082833547),(1735,8929061902373466046630),(1736,15772401839),(1737,941344690761965702),(1738,69521204589670402100478086),(1739,596756016009306069164849627289),(1740,1071984816164249742),(1741,1117027411990945979),(1743,589330189235921020824535269543),(1744,15503966383),(1745,128106460790951),(1747,79173159493713),(1749,14027415690),(1750,1071985919300223180),(1752,15973834981),(1753,599232499111751435999570624679),(1754,132507124932784),(1755,126452159406151),(1756,101167351849095),(1757,1094475325906346131),(1759,7084252339176946802713),(1760,74962256325246109491724454),(1761,7464753750029814604696945645330446),(1762,12322934004627232448526),(1763,7121168378859754864656),(1764,1117019159747502185),(1765,1099011914909589718),(1766,8191178615430451511449),(1768,8929296117045168758982),(1769,9003105614086855344295),(1770,8855509141299683229866),(1771,9150675058121249792105),(1772,39549157744366023161490262293113553030),(1773,71939498851661743459262606),(1774,601695383163987860037365399583),(1775,1089997561311977543),(1776,711654513434615946),(1777,1049431082355728518),(1778,71939498851665591682850984),(1779,968375087236792473),(1780,9150679559526753444023),(1781,614091710362990689268201234599),(1782,614091710363008705866069606569),(1783,68917073748281861346967709),(1784,8412557571359201657000),(1785,564559297457987292910505246854),(1786,8412526040113757872262),(1787,136903694680245),(1789,1094477526137757831),(1790,68915671629080378624761991),(1792,1932106369059192864),(1793,136903225057464),(1794,75263934283211826116313222),(1795,1071952930192801931),(1796,828762948696760467),(1797,8670987630975357599883),(1798,8855509141299683270826),(1800,968375087236792467),(1801,69823878640316744065187990),(1802,73450582447309368270971031),(1803,13208413754460270772262),(1804,68010268680575252851663001),(1805,1013416031379914905),(1806,1013416030842986649),(1807,1121521114201645228),(1808,1094498966815826101),(1809,616567892008974100318041473176),(1811,824254950418882710),(1813,68915524028100143802925194),(1814,73449364818067722708861100),(1815,8892199934474763706503),(1816,1616818657659502606),(1817,85765866643483),(1818,16242180192),(1820,684626314707345437),(1821,255032272593907155633241767950),(1822,9150620988537844391975),(1823,34155733486820580227538966),(1824,1504242962169978911),(1825,11437373169657520111647),(1826,1008893184392421391),(1827,1360181098931675174),(1828,1441214007527989280),(1829,1360113478899384351),(1830,1441187618577702937),(1831,131957301543053),(1832,7932973744041330139274),(1833,1121523315305357481),(1834,1771099121151472033814),(1835,19647110815760756311769105),(1836,837769598330101899),(1838,8486213926217247629345),(1839,16644989123),(1840,1099011913835569335),(1841,8191327264458147258515),(1842,1950111969327906841),(1843,747805852612901954708832616486),(1844,123315045737123898500644930),(1845,71939646596776410226499778),(1846,117661771554950),(1847,614090803816416128956676489358),(1848,97020909219052508233990176),(1849,14362320982),(1851,1094498966614499475),(1852,1121530463808970936),(1853,1121530462734844057),(1854,564568668182813981154997411985),(1855,564568668182714883271296229521),(1856,1657386792259166225),(1857,5903674262249740066958),(1858,1094498968627724434),(1859,1071953480082833423),(1860,16175055023),(1862,1071953480082866215),(1863,1121529912375124149),(1864,564568668182813991052883787921),(1866,1085498365570318473),(1868,1049465169229701263),(1870,5050916750347700484649892280025264),(1871,616566985757479887895810031776),(1872,29319845686869884500394001),(1874,616563056637872157411526312093),(1876,1085497268340654256),(1877,8892344075504718176401),(1878,7896026205551489368087),(1879,1121530462734917785),(1880,1292559484488859662),(1881,73451025250240728497700998),(1882,1071985917487882413),(1883,616567288431679170616388640935),(1885,12282405030),(1886,8892402629994106716329),(1887,72846377841457033391915177),(1888,73146875104243433854066857),(1889,616563056637872164009267445920),(1890,5050916747325275241643025536123037),(1891,616566985941803192001534238888),(1892,1360122824748253201),(1894,1099011912292032595),(1896,1441218405574565920),(1898,2031736),(1901,242),(1902,12550856883),(1904,14508844000472858901004305),(1905,136347495702621),(1907,37783396393906147640672288),(1911,16242262141),(1914,9187573052623585460403)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575931,get4 s2575931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1428c80df076d 0x9e4161814902a2 0x3461ce83dd05b6 0x18ec01e82431509) (w 0x157c17280b3058a 0x22a407c80d107b6 0x28dc0d081a302aa 0x1dbc367897b0dae)) (q (w 0xe0c31a857d0eea 0x3074656839d077a 0x142ba8557196a 0x337456f8077077a) (w 0x1625a80030182 0xf66ea8657076d 0x88a060c1c31025 0xd941b18b59021e))) (q (q (w 0x1f0c0ad87b681a3 0x1ab206fc98905ca 0x3b660e8c570612 0x56e3db85550f99) (w 0xc3640e855511e5 0x1a844c68d210af9 0xb1438886cd1372 0x10ac0ad830d05ca)) (q (w 0xf220adccad0706 0xd9c13783dd03fe 0x8dc1c68575023a 0x1403b80ed046a) (w 0x744390430d8006 0x31c41fc877e87c3 0x116c32683e912ba 0x16841d88dd50c12)))) (q (q (q (w 0xc94137827504e6 0x4746f3836715fe 0x307411c82350d66 0xc342ba838d077a) (w 0x1034002807701da 0x7343f340038006 0x7943ef400583a6 0x1aa43f2407783a6)) (q (w 0x2f4459840ed8fda 0x140c3e9430d8d66 0x243c36d455581fe 0x3442846a1802e) (w 0x1f72356c0170026 0x1ffa36bc1cd038e 0x1b6636b87df03b2 0x21c236dc40b1229))) (q (q (w 0x23b435646e5812e 0x1f6428887b48d5b 0x1dfe2bd857d0902 0x5c484869f18f5) (w 0x2bea2dfc5bf0d02 0x78c3db468183ee 0x26ca34fce390fba 0xabc5c947ab8d52)) (q (w 0x144449747d39862 0x154c6d3482f8ffa 0x20ba438c57f0af6 0x239a43cc77f0aa6) (w 0x21c2454c7fd0a06 0x1a5c486487190f2 0x219448785b315ae 0x12d41dc83bb0ef6))))) (q (q (q (q (w 0x22c634b8a1690f3 0xeec432890f1bd2 0x23c61c2838f096a 0xc242ac487990f2) (w 0xc1c1018d448ab3 0xc1c10183dc9213 0x248e1de84b4921b 0x9bc13d8bab1821)) (q (w 0xd9a495c38b046e 0xc9475b493f9d6e 0x3e41b383651c26 0x230c1b888f31c7e) (w 0xe2c11c86b30aae 0x8dc49183c919ba 0x251e2bb8879046a 0x9d44a5cbab1db5))) (q (q (w 0xe2c2bd84fb1af6 0x344411a82370792 0x254e43c89471246 0xfb41f58abf1821) (w 0x8dc35983710bd2 0x259e1c58239046a 0x2626411809718c9 0x1dd44bd898d8d36)) (q (w 0x248c66e894712a6 0x254e34d882e928f 0x1da42bd89a39a3a 0x377447a49cb926e) (w 0x23e43a4869702aa 0xf2466e838b131a 0x21e44e58235046e 0xc4a389230aae)))) (q (q (q (w 0x25223a4c577057a 0x15dc2bd857d08fe 0x7440f187de91eb 0x1ee40e687b4928f) (w 0x1b644868947928e 0xc43c838b0e92 0x27023a4c577057a 0x16b400948798716)) (q (w 0x22d41dd8e850772 0x12d42b98b6f064a 0x21924a4c7491db6 0x2706356898d8d36) (w 0x25224e5c3bb0969 0x2343e648f191e2 0x252417282c49293 0x384a4e9c8f30f9a))) (q (q (w 0x38b250bc1ab0776 0xc9452cc3850776 0xd941928b40950b 0x35140d58a1706ce) (w 0x8e411b89671256 0x5d412341ab8716 0x2dbc1928dfb116a 0xe2c1e481ab1db6)) (q (w 0x248c4788237046a 0x20720d5c7490ae6 0x32c2123c7f703b2 0x96c09741ab8356) (w 0x1d2658f836306ca 0x25aa478cc990f61 0x5a4b3ccad0706 0xeec3a485c71666)))))) (q (q (q (q (q (w 0x28c41928bab17b2 0x20923a4c6b5071e 0x3845fb8abf0bfe 0x9440978011101a) (w 0x2eac6fd86b506ca 0x34d46f44825864a 0x285e5b386b517b2 0x198a55dc02f1541)) (q (w 0x2bc66ba8ae18b8e 0x35ea570cae106c5 0xd946ba8a8b0b86 0x347469545c3871e) (w 0x1dfe3bf8871066e 0x2be61c287b11c59 0x2cb257fc45f0acd 0x38b258ac2371bd6))) (q (q (w 0x2e1c5524b49870a 0x2afc3ba85ff12f6 0x3e427d84e10af6 0x25ec5c344e18d6a) (w 0x23d4111877515e6 0x155c2708d7b1cbe 0x209413a8123077a 0x2c8c2bb8b3517b2)) (q (w 0xd9407c8dfb1756 0x138619283bb1692 0xe3c58f85c315e1 0x243a2e1c6b5064a) (w 0x2d366728af18776 0x170e19283b90b86 0xe3c6f485c70b35 0x2dae19283651542)))) (q (q (q (w 0x2dd6091812b0451 0x166c6bd8a8b157d 0x94413a8ded06ca 0xee42e1838b165a) (w 0xaf425a832509c2 0x73409a83cd0356 0x2cb645888648b87 0x2e1e1e681ab1645)) (q (w 0x22e25c6cc231145 0x22e61c78a310776 0x25aa5cbcb23123d 0x2c7a4b5c09708fe) (w 0x24fe1c78a31127e 0x3b6a5e6cb35123d 0x346f945c38b86 0x20825e8c0130482))) (q (q (w 0x1b9649388f70dca 0x20e25e9c5e119ed 0x170c66e4bfb88fe 0x35d2607c0ed0b87) (w 0x3460cc0170446 0xf1400982410f62 0x139c5574c258786 0x2cd435344e7806e)) (q (w 0x2252557c3cd0356 0x28c46124c2782ba 0x31062ee8d7a9877 0x13cc0a684c51401) (w 0x1f2a621c11d1bce 0x7443ea87db0456 0xd9c4d680f912ce 0x2ef413782db04f6))))) (q (q (q (q (w 0x8ae65681ff1876 0x68412180df1c95 0x3e4367897b06ce 0x37e2bf89670eea) (w 0xe0c656822b0c6a 0x30ec13d8bbc8457 0x155c2be4c3b83fe 0x1c1c49b876918ab)) (q (w 0x30cc21f814f01f2 0xe0c2bb8b1f0bde 0x35ec61d86350d22 0x6ac591822b09f6) (w 0x303c2fa82bd079a 0x8d41e44c33955e 0x35ec5e28c3b1866 0x2c8c2fa822b09f6))) (q (q (w 0x8ae1e681ab181e 0x30ce5188b411b1d 0x24fc189814116b5 0x8ac61982370696) (w 0x6ac15e8c0f1646 0x2c7a115caaf079a 0xc0461283c9067a 0x3b41048bbd060e)) (q (w 0x170c15e8a310456 0xf844b3422b955e 0xf74137836701f2 0x7fc5c382bd0626) (w 0x17e403a43e1981e 0x1104201844d08d6 0x3cc0ca818b083a 0x6640a9811d18ee)))) (q (q (q (w 0x9bc13c836706c6 0x2ac11c8b0104f6 0x1ad418983dd093e 0x15dc1f084fb03fe) (w 0x2e1c60783cd0356 0x8ac72f82bd155e 0x32b41c180de80eb 0x37e03a8b870c6a)) (q (w 0x15841b3824302b5 0x18d42bb8b8d0a02 0x1d45c3822b181e 0xb0a03ac6a301be) (w 0xc1c38d40df995a 0x8241e283c307ba 0xc1c6b083c882b7 0xaf40ad83dd154e))) (q (q (w 0x1d46078209155e 0x2c7c6d98d8e82b7 0x8241e18afb0317 0x2c7c19e818a832b) (w 0x303c0ad819514ae 0x1d603a8aaf057a 0x1a9a0adc0ef0291 0x3b203ac42b00ea)) (q (w 0x1d62e18075071a 0x4120c5c2e50ad5 0x2cd43714195860e 0x170c3fe83cd0356) (w 0x166c70a86ee8457 0x13841dd8365104a 0xe3c1928bab17b2 0x1ff43fd822b0e7e))))))) (q (q (q (q (q (q (w 0x170c1e681ab057a 0x4c4c7422b80ea 0x1ad41dd83b915c2 0x94419283651932) (w 0xe345e683e19756 0xf340d580750456 0x2c5431186e488d7 0x9d41ee81411af6)) (q (w 0x2f645c286b506ca 0x6ac15e83251756 0xe341de846b079a 0x8ae76d80750456) (w 0x412235c3bd0dad 0x2ef41dc83bb1256 0x127e1c683bd1462 0x11ac24f83bd1041))) (q (q (w 0x1d411581bf038e 0xeec58a87f08457 0x1cfc27083250772 0x1d41e681ab057a) (w 0x8ac2e187fd0cf6 0x1b5c1de807488d7 0x171c672446b88d6 0xc945d586b50772)) (q (w 0x11ac1c6891f093f 0x1d459a822b0cf6 0x2d32270c3cd0356 0xc9459a8b150772) (w 0x158428089668ad7 0xf7407c86230412 0x2e1435a8365162a 0x6ac15e832517b2)))) (q (q (q (w 0x1384115867b079a 0x1d4235838d077a 0x2684161422b9db6 0x41640b810489c3) (w 0x18d22b0c29916a5 0x170e03a822b077a 0xf741dc83bb0329 0x170c0e383bd102e)) (q (w 0x11ac1c6822b037e 0xb94270407580ea 0x1d603a8cdc832b 0x2382115c00902f9) (w 0x2e02235c7f70a06 0x4a40dd45c3824a 0xf7c02845f99a5e 0x1a6c42843df82a2))) (q (q (w 0x32421c80528daf 0x187c32740c98186 0x1bbc29b83f71c06 0xeec6ba8b850bd2) (w 0x4a408a838f1172 0x34d45b58ce510c2 0x1ad45b38b230772 0xa046f1464f864a)) (q (w 0x2e601480b88dc7 0x1efa372c2bb1c9d 0x45c64a473f857a 0x205e3128af68f7f) (w 0x1c7a410c6291861 0x18a43e9471f869e 0x22e62698d528fa7 0xbfa470c62d1355))))) (q (q (q (q (w 0x15c475542ff8c4e 0x259e0f48e82927f 0x5aa186c5e50619 0x18a4582416b83d6) (w 0x26ae1f88d969343 0x3422557c39d1c31 0x18b46414ae18b46 0x2c162f48ec695ef)) (q (w 0x353a529c23714a5 0x15cc2fc4b4d8d66 0x28b66da8a2c8bf3 0x38aa5b5c5a31b3d) (w 0xfe474e4b878556 0x11562d48454971b 0x6120fec1fd1cfd 0x73c72b4185839e))) (q (q (w 0x7e11a801e981f 0x3042223c1c3088d 0x28c45a04c11871e 0x309611b8dec9683) (w 0x2f72618ca311d6d 0x15cc4da4bdd9b6a 0x26aa61dc1f3136b 0xfc45c649ab87f6)) (q (w 0x176e6da85da971b 0xdc2150c1c70541 0x193c76d43718472 0x15dc15e83cd0356) (w 0x18ba630c4b500ea 0xfc45a98c7195e6 0xf84663866f0a6e 0x2eac6fd867b0dde)))) (q (q (q (w 0x339263bc6b50776 0x1ad463b849f1a62 0x2dbc0d383b70772 0xf6419281f306ca) (w 0x12d46308edb034f 0x15dc1e681ab00ea 0x2ea42b043d9857a 0x49408f82248ac3)) (q (w 0x5d45798b1498c3 0x397c2b58b5317b2 0x31de5b78dfb064a 0x19ec1f08b8507b9) (w 0x6ac15e8edb18ee 0xf6425a8075079a 0xf645428eda87b3 0x29641b243d9896a))) (q (q (w 0xf640948edb064a 0x222203ac075096a 0xaf431743d9855e 0x29661838d808c5f) (w 0x24144a081870cf9 0x61c59a806e830f 0x199c15e89310f9e 0x240c0fb8905120e)) (q (w 0x1d40f988db1afa 0x7ec03a890103f6 0x19a41c0848680df 0x1a0c31b863b0cd6) (w 0x69c45041878cfa 0x7ec48382bd00de 0x7ec71a406f80ea 0x193c353438180ea)))))) (q (q (q (q (q (w 0xaf403783811646 0x25e465b406f83f6 0x121e03a8e348703 0x1ff46db8cad143d) (w 0x1a5c59a8667907e 0x375c0c34669923e 0x3bbc4a88a37166a 0x3fc0d186eb0dda)) (q (w 0x1fe4492808905ca 0x233c49687d710ba 0xa9c47186691076 0x19a6283881e830f) (w 0x61e153818711c6 0x61c34b8b670ccd 0x287c5b38dde8ccf 0x20ec3eb87f90112))) (q (q (w 0x238c33481870cce 0x121c107820d054e 0x2c7a0c3c06f037e 0x2cd4153cb49104a) (w 0x11ec47f88970776 0xaf448386990d3a 0x199e03a818700de 0x90c4808931144d)) (q (w 0xd941b18b2301f2 0x22434c847b11fe 0x199c1c682090f9e 0x1d415e8833120e) (w 0xa9a333c06f037e 0x1ad431483250776 0x36dc34e8143054f 0x68c375875b09b2)))) (q (q (q (w 0xaf42068629195a 0xa9c0b241438d6a 0x1ff434c869d0fea 0x2c54578416581fe) (w 0x1a9c1dc832519ca 0x24bc28387fc8cd3 0x19a41538d770d3a 0x337415e81650286)) (q (w 0x61c333820f041a 0x224a0a1c1bf00de 0x1a6434e88df054e 0x1bc15e814311ce) (w 0x1be333820d030e 0x69a0a1c3811971 0x1bbc0a088250c9e 0xf8458f83650776))) (q (q (w 0xe3c33d83251756 0x121c15e89071142 0x32e20a0c07500de 0x31020b2c7b90d7a) (w 0x20943a441879782 0x26fc65b41a7871e 0x1a540d384b4854f 0x5040fd806f057a)) (q (w 0xfac32e406f9db6 0x69e0b588528283 0xe06341847712b1 0xf862ca87b30a71) (w 0x20c43e681c90fd9 0x14e60e487b6890f 0x208a327cad10fbd 0x14e2333c83f0382))))) (q (q (q (q (w 0x2e9229cc64f0382 0x3062294c5910a52 0x904478800d0026 0x28c433d83b91256) (w 0x1c6a334c2b1071e 0x255c65c4699870a 0x1d2604687da8d7b 0x1af23d9c483196d)) (q (w 0x1ff43ed8dc90a0e 0x1af634e88e7125e 0x1f5e5918a170d4d 0x1a9c24fc49f1709) (w 0x1fe615e8edb07ae 0x50e04684830285 0x227c3e1889b0bae 0x246a3e1c8931146))) (q (q (w 0x239c3ed8dc90286 0x1bc52c87c30d3a 0xf5c24f87f9166a 0x2ae416d82bd1db6) (w 0xb6c0378a590f86 0x2cd415e83d7093e 0x1c6a0a1cedb0ff2 0x2cd40a18b1f063a)) (q (w 0xf5c158849f0ff2 0x1a9a0a1cedb057a 0x1bc0a183dd150a 0x31142ca471b9db6) (w 0x128c2cc847715ba 0x28dc26a8b250c76 0x1e843d389e5126a 0x226c2eb840b0d06)))) (q (q (q (w 0x224c44b88a31aee 0x16545398ad289ab 0x1e9c28383808f4f 0x241c47387fd1b92) (w 0x135435e8c230d3a 0xdac03a8699056e 0xf74542838d0716 0x1c6c59a806f0286)) (q (w 0xafc61743819db6 0x1a0c4b884770f42 0xadc2eb840b0f4e 0x22646bb889b0f12) (w 0xafe44988971146 0x1aa43d084b706d9 0x1e9c34184771a96 0x372448d82b70a0e))) (q (q (w 0x239c43287db0ffa 0x2354489890710c6 0xdac54986510d3a 0x397c1ee838d0716) (w 0xe0417282bf1846 0xe2c1b58a9300ea 0x50c1ee8a85071a 0x3b6c38d8b3500de)) (q (w 0x50c1ee8a85137a 0x1f5a0a1cedb00de 0x3b6c0a1806f10f2 0x88c680406f857a) (w 0x9040068013002e 0x281215fc90f0287 0x37021b6c2490c56 0x247a1c0c2570c5a)))))))) (q (q (q (q (q (q (q (w 0xe360378adf1b22 0x95c3168a2115ed 0x1a6674a805089ab 0x1ff46db808b143d) (w 0x1af6473883f0fb6 0x18d43e780c11065 0x180e31586028183 0x168c31ac3b919c9)) (q (w 0x1c6e35a832515be 0x239a3e1cd910d4d 0x2b7a3ebc9070a02 0xe34037871b0f86) (w 0x189c58a8b1e80df 0x166c35a83251bd2 0xe3659186a71646 0x59238dc1c11025))) (q (q (w 0x20e441e88370bae 0xc942cd863482cb 0x32f4172855e8f87 0x245417287d08ff3) (w 0x5943fc8a26903f 0x83c65686c30f32 0x2b7c0df8075196a 0xf7407c8af302aa)) (q (w 0x38441b282230486 0x37ec5d5849f18ee 0x397c3e183bb1692 0x1be0378edb064a) (w 0x5961f383f51689 0x166c48f83250c69 0x1be25a806f1b22 0x3b0224fc28d05a9)))) (q (q (q (w 0x2f340374635846e 0x2cd42b586a68f87 0x2a5a037c06f0f86 0x12345048d4b0a36) (w 0x35606a84028ad7 0x1bc1c68b9700dd 0x18d2037c06f16ce 0x2dcc58f438d8716)) (q (w 0x1a9e03a8ccc8c6b 0x193c3ff81d50f71 0xbd41ee45398a72 0x1f0e1918e108c9f) (w 0x5961f883eb02c9 0x1852412c2491b19 0x8946ea46158136 0x21761bf8b629077))) (q (q (w 0x224e00280771055 0x349a44cc1e30f89 0x1f9244dccf303ce 0x33923f2c88f03ca) (w 0xc94579859b1c42 0xc944f58aa0911f 0x228e0f58c04913f 0x233e1918123151d)) (q (w 0x27d246dce010e65 0x47443448df83e2 0x8a46f48b52823b 0x5bc30948699cbe) (w 0x33ec41581c71012 0x238e1428a548c27 0x5c43ff4903876e 0x5b43bb492582ea))))) (q (q (q (q (w 0x1c241e9492b82e6 0x226644c87e68e13 0x1da2284c5091055 0x4743f0492d97ca) (w 0x8cc09a83ac823b 0x59408e8b53045e 0x177c455411d89a6 0x77c0e987fe82cb)) (q (w 0x74c41b45098a12 0x74c39545df9166 0x255e284861302de 0x47230ac62b0c29) (w 0xbe4412411d919e 0x20364068c7c904b 0xb4a467c69b13a9 0x256631382f90492))) (q (q (w 0x10324b8c61918d9 0x10cc20d49bd9646 0x27ae0758b2e8867 0x1102434c88f10d1) (w 0x1fd2447c5eb155a 0x3a43314a178d4a 0x131c5854a5581ce 0x79c0f287b494e7)) (q (w 0x5d40ef892a950b 0x5c44ab46138c26 0x217c2b349578a12 0x20240ee87c4952f) (w 0xe427b4145828a 0x35d46a08b3e9573 0x4a568c2071af6 0x2c624f8cddb13e2)))) (q (q (q (w 0x12c43314af18cde 0xf9c2774b15864e 0x4541d64b2f87d6 0x88c1138b5306d2) (w 0x275a5a2c233045e 0x27ea5a4c98105c6 0x22e645c832502ea 0x2cba38fc71f1d59)) (q (w 0x9ac5bb49fb8a3a 0x1ed25a9c85f15ba 0x49c5c04b6383b6 0x75c0f087b696e7) (w 0x2e060908bee96ef 0x20ea5b1cb630fb9 0x104c278483b8462 0x20ee114883a89e3))) (q (q (w 0x19342208279009d 0xace1598084809f 0x16425b4c2e916d1 0x7ec2c84b9783ea) (w 0x2f3621684ee974b 0x34525d1c3171745 0x6463c4bef8226 0x2aaa60cc3ed07d6)) (q (w 0xa641124c2382ea 0x5441a280f6985f 0x2ddc5b14c6d8296 0x1c5e38b887696c7) (w 0x305c4598e3b10ed 0xbc27b4c779056 0x7143db4c7b8066 0x31ec20d4c7d839e)))))) (q (q (q (q (q (w 0x264e094899309ee 0x20ca57fcd1b15fd 0x21ee4a387ef10f6 0x22aa4a3c1d31155) (w 0x20c2641c7cd03ce 0x75c4084947928e 0x7144084c958fda 0x7044154c979062)) (q (w 0x1f72653c8090fce 0x322c4554ca98396 0x33561bc8c6a9917 0x270a66dc1cb114d) (w 0x15b2675cc3d03de 0x1dcc2ce846510be 0x393407e893a99e7 0x33de2d68dac9277))) (q (q (w 0x34261fb83f90acd 0x1f3a59cc6711671 0x2a1654287ef03c2 0x3512686c1e510a5) (w 0x251c4744d118612 0x16742328a969a43 0x12047504a978ee6 0xc2c18286ac9a4f)) (q (w 0x1ef622f87bc9a57 0x34be22f84650be1 0x34c622c8eb50f79 0x353e00580e31b29) (w 0x106a06aca2501a9 0x13dc6a089930456 0x124c2ca422b8252 0x354e0f7856f1327)))) (q (q (q (w 0x358611f85ad19c9 0x15946048d730d19 0x2f8c7524d638ac6 0x35ae2b98b1903de) (w 0x2a1a6b6c3951bcd 0x3f471f4a879812 0x2a246a24d71839a 0x18b43c54a89873e)) (q (w 0x264a1afc69306be 0x7146544993840a 0x35ce17a8d449953 0x193a6bbc47f11e5) (w 0xf14487864f873a 0x262a0ffc1ff0786 0x16bc5d8498b8826 0x20ca6bec5ad0472))) (q (q (w 0x14244568813038a 0x36064ef819e8a13 0x16bc51284e90b95 0x52a512c6b30b5a) (w 0x26c26c2c0ef0222 0x4ac3a34d8f812e 0x36560ed87cc8e8f 0x2c9a6cbc2e3079d)) (q (w 0x2264456446d88da 0x2c3c56d4899950a 0x2c9e07e8984950b 0x2e6427b80351911) (w 0x3676314859d0822 0x35126c0c0fd1b01 0x15bc4fd4d9f860e 0xfcc1fa8e5f0ace))))) (q (q (q (q (w 0x2b5c1928b1c93f7 0x1f8461187b49b4b 0x2dda611c1d703b6 0x1f743bb89251556) (w 0x1ffa492c19d1846 0x2d8a5bbc7df03ae 0x249409381bb013a 0x2dda492cc910ade)) (q (w 0x2efa5bbcca71952 0x36c42b78d2f0a36 0x13043ac4bbf8c46 0x2ae444f47598ade) (w 0x1bfc1e84ab99542 0xdfc24186ca9847 0x7d40fc87fd0abe 0x11b431d4ca7837e))) (q (q (w 0x1e0451b86070a96 0x1bac37682850eca 0x25c4c484e10dd2 0xb8c6538cdd02ba) (w 0x24bc45e891b1b92 0x128c34d8cbd1046 0x15340df858b1616 0x282c56f8bbf0ade)) (q (w 0x15b42328459096a 0x15a42068cf30eb2 0x15bc69b446d9a82 0x33cc3ac846d0a97) (w 0x162e2068d410ad2 0x13ec28f885d0ff9 0x24bc45e891b1a6e 0x2efc2b7869b197a)))) (q (q (q (w 0x116425a8a0b15be 0x33cc3ac856d08ca 0x11b46a08569081a 0x147c4928cae8dd3) (w 0x71445e47658a96 0x147c2c5485d9046 0x11b4374876516ee 0x10346798759096a)) (q (w 0x6da236c5691a82 0x1fb453f8117149e 0x7140eb81db1062 0xdfc3f6458b8ade) (w 0x1aac3e6867f0416 0x254451b84a11d02 0x6fc724872f0e62 0x1fb2374c2e30bae))) (q (q (w 0xdd41bf887d1886 0x19f433f84fb06d6 0x254451b84a10d56 0x162c724872f0e62) (w 0x282c56f82e30dd2 0x15b42eb846508b2 0x2efc3ac88ef11e6 0x2044455840d19e6)) (q (w 0x11b447c889511ee 0x15a42b78d4106a2 0x16646cd865e88db 0x24d452585b9062e) (w 0x1a0c3d487a10e4e 0x1ff4446824506f2 0x32f4497891b1b92 0x152c27d851f0d36))))))) (q (q (q (q (q (q (w 0x2b7c2b7806f03f6 0x11b45df84b51416 0x1d642b6845908ca 0x35042b4840d19e6) (w 0x162e0ae8bd48943 0x1fe436187991971 0x32f40df820f0abe 0x7041bc8d808cfb)) (q (w 0x19f469b851f0ffa 0x223404b815d048a 0x208c497891b1b92 0x128434d8cbd19ba) (w 0x119425a8a0b15be 0x1bc3ac856d08b2 0x15a42b78d41177e 0x12862068cf308da))) (q (q (w 0x3e4428809d1351 0x1c9c4e98359152a 0xde434187a90d9e 0x152c27d851f0fda) (w 0x23cc2eb81fb1922 0x31ba2a5c8ef048a 0x1f344af848305ca 0x1a0a33ec8f313a6)) (q (w 0x7041bc80fd12c6 0x34dc27d851f0fda 0x20c404b867d041e 0x175c56f82450a96) (w 0x23bc479887d1416 0x128444a88f71022 0x117c232846708b2 0x2efc3ac856d00de)))) (q (q (q (w 0xd44236840d19e6 0x11b62b4856f1a82 0x12863fb8373110d 0x15a42a5c56f1379) (w 0x1f4412287c08d87 0x1d9653c87090dd3 0x15bc11581291571 0x1d94455422b8ad2)) (q (w 0x275a3b2c73f0d36 0x9145ab87f9811a 0x24a444687fd0fb6 0x8ac3b288bd1236) (w 0x6fc0fa81f90e7e 0x1de2115c56915be 0x8ac4e6829902ee 0x2c9a115c28506a2))) (q (q (w 0x1fdc41c888712c2 0x21f4122867c8ecb 0x6524b0c69b11de 0x208c41f87db02ba) (w 0xa043b2896111f2 0x34a41ed86930baa 0xa6414882251112 0x8345688cad139a)) (q (w 0x2b7c1158b47041e 0x1804303862b050a 0x2a1c33886590caa 0x34dc23281bf0d86) (w 0x1d64258826b0ada 0x30242068cf31676 0x15a42b7846d0a3a 0x2c420cac3511a82))))) (q (q (q (q (w 0x8d45e9422b9cc6 0x2644425426b8c4a 0x11b60958aa087b7 0x303a2b4c5731479) (w 0x2cf2361c36b01f2 0x5b42b447599516 0x25860b782288ad3 0x30f42f1841106bd)) (q (w 0x358c06a8c090caa 0x15bc2b185650a3a 0x18b4126818281ab 0x105412c85d28307) (w 0x5c44b0435f8c5a 0x387c128836292c3 0xf040094963864a 0x26a607e87069313))) (q (q (w 0x1d661928759157d 0x8924dec16d183d 0x18ac4fb49d78526 0x116450549f7881a) (w 0x2bfc3264a3d88ca 0x92c1118c5b0136 0x1ec417c8cf505aa 0x2b6a4b8c62b12e2)) (q (w 0x74c5424a4b83a6 0x2234497883f06ea 0x1a6c65e88bd120e 0xca44b883bd0ae6) (w 0x39843308b0b063e 0x33dc26084cd098e 0x342454b8a3d0ace 0x153414a862b13ee)))) (q (q (q (w 0x293e25a840d032a 0x35f45a98def1b39 0x2a162b786290b3a 0x2a7a545c1cf106d) (w 0x35544c04a9586ea 0xdd454a872f0f22 0x24bc6e482e3048a 0x32f445e891b111a)) (q (w 0x2a142b78adf0d36 0x37bc2068a4f0a96 0x65425a83bd032a 0x152c34d89128a97) (w 0x1d1c4b088688a97 0x36946f78c3d17d6 0x152c1928b351ac2 0x10340ca856f0ac6))) (q (q (w 0x29ca2a5ca4f096a 0x34bc2b347918982 0x152c54b8d090f22 0x25c6054869881a) (w 0x20fc3fe86ff00ee 0x1a6c45e8907111a 0x13042668661062e 0x15cc0018d2f0ace)) (q (w 0x34245278adf10d2 0xef4206854b152e 0x3392434c4b5032a 0x29ce1db83bf0bfe) (w 0x181c5848c7b1379 0x14ec5858a730cb6 0x2a160b685690d6a 0x221c43f8a4b104d)))))) (q (q (q (q (q (w 0x37240e98c009497 0x22f4483883f05c6 0x1164542869b197a 0x15343c8856708ca) (w 0x2a5c68484b5032a 0x2b7c2a58869081a 0x35c43fe4a9f949e 0x32f4483888d107e)) (q (w 0x15cc0018ad18d36 0x293c2a68adf153e 0x12d41de88690a96 0x10042b34869832a) (w 0x944874a9f87fe 0x2ae4550853b049e 0x181414c811d16ea 0x644539402584da))) (q (q (w 0x36942328459004a 0x34240ca87910ace 0x96192840d152e 0x47626084cd1cc1) (w 0x18142758299170d 0x119454f80250d66 0x2c74730856708b2 0xc942068a97023a)) (q (w 0x2a7c43483bd004b 0x65425a8a4f0a96 0x81430c8a3e8a77 0x270c03c8b8d0d26) (w 0x30243118a990bce 0xa6432c83b680f3 0xbc21680a909de 0x35ac7528d53036e)))) (q (q (q (w 0x15bc0f7816d18a2 0x14746048c3d01aa 0x15240e78b548a97 0x11dc6a584710abe) (w 0x8045ab87fc90d3 0x1cb44348ea5037e 0x1c444af86cd0ea6 0xb8c1228097058a)) (q (w 0x22f448d888d107e 0x1e42a5869b197a 0x158c2b7840d15be 0x14746048c3d01aa) (w 0x14ec25a89f7032a 0x21a60ca84b5077a 0x6445528af30449 0x21a45f58747096a))) (q (q (w 0x15bc28e8c09187a 0x21a629d840d032a 0x1ef430282db1c8d 0x28fe22c84650c46) (w 0x293e5858655150d 0x26f456d81d3107d 0x27543888c7b1372 0x181c14282990582)) (q (w 0xb8c5858a4f0962 0x7941b989ba937b 0x1ff429289bc94e7 0x241c446824514e6) (w 0x1a6c65e88bd1236 0x14ec0ca854d1646 0x28f456f845908ca 0x2a5c3c88567096a))))) (q (q (q (q (w 0x248c20688691a12 0xf0448749bd832a 0x133442f8bd7156e 0x28f42b38bb70982) (w 0x2adc7114aff953e 0x2c2626084cd17ae 0xc3c30289b71111 0x1374136846517ae)) (q (w 0x1acc3d28bb71266 0x91407e89da861f 0x20fc3fe82db00ee 0x22f448d8907111a) (w 0x2c242b3869b0f7a 0x2bfc0018adf061e 0x12d454f8d09032a 0x2a5c4de86b30ae6))) (q (q (w 0x1de206853b10d2 0x2edc187c4cd150d 0x1e9654f8d090ace 0xc56f857315a1) (w 0x12d403b87a5147a 0x103454b853b0a9a 0x65449189bd10d2 0x1e963118d3080ef)) (q (w 0x1e943008e1f1709 0x116423286230f7a 0x30bc30347a5947a 0x2ae45278beb0256) (w 0x17fc0c88aa48257 0x65435a812b0eb2 0x28f422c84651a12 0x1dc08e85670f4a)))) (q (q (q (w 0x103429d8869152e 0x37ec3e185608257 0x1804302826d1c3e 0x11643d2812b0d66) (w 0x12d408e856708ca 0x10344348a970a76 0x3f4607407780ee 0x81441887ed0f9a)) (q (w 0x30f44e18ceb0402 0x264c33e412b91da 0x91409588f30bae 0x27dc6ce886b11de) (w 0x6542b78def187a 0x22ac1ba88ed081a 0x26ea095c07710fa 0x2a1443588f3128e))) (q (q (w 0x119422c8a3d1a5e 0x6542a687910ace 0x22ac1a8889511da 0x23a42068a971a12) (w 0xa544b8419180ee 0x25c60587ec84db 0xca4136886b0006 0x13343308317063e)) (q (w 0x23b469785670982 0x9b654b8d0910fa 0xb6c54a82951d19 0x26ec365876d10d6) (w 0x23cc23f85d715b6 0x15cc418894704da 0x23a447781910d66 0x22ac1ba812b152e))))))))) (q (q (q (q (q (q (q (q (w 0xd4444a840d0a9a 0xef403b88f710fa 0x1dc1a88895032a 0x266436187cc8257) (w 0x15bc4768d4b1c06 0x8045ab87ec8323 0x1cb40c88ea5037e 0xb8c04b82c512be)) (q (w 0x9142a588f31062 0x27dc477886b00f2 0x158c28e80d5187a 0x23b420681950ade) (w 0x4ac43e8351112a 0x319a03cc0771156 0x191c38685990baa 0x117c3118a3f0c02))) (q (q (w 0x283a06ac45908ca 0x15a44188947012e 0x22ac1718a730fda 0x64406a88f28323) (w 0x153451e886b048a 0x2bfc00140d5912a 0x159c5db87911612 0x2a5c47488ef01aa)) (q (w 0x10340ca80791a12 0x21f41a8889511da 0x22541de812b00ee 0x1e603b819506a2) (w 0x1d1c4e88af310a1 0x15bc6f78c3d17d6 0x399a06ac89511da 0x1bd436782430e06)))) (q (q (q (w 0xdec3ba86111756 0x2b6c558836b06fa 0x23ca095c2e31376 0x1fb4645812b0f4a) (w 0x153445580251ada 0x23e442788eb0bea 0x21ac54b88e9064a 0x65406a8567147a)) (q (w 0xd4444a8079023a 0x21ac03a8077081a 0x3544748567147a 0x1dc44a8079023a) (w 0x961a88195081a 0x264203bc9df0e0d 0x23438940799b1a 0x47607e807681ab))) (q (q (w 0x4ae3ff81db0f71 0x20f20c8c11715a9 0x4720cac90503a6 0xde403b426d848a) (w 0x1f3c223883286fb 0x23a440988ff1202 0x117e1718d8e888f 0x4aa012c9fb0049)) (q (w 0x1e445c5412b98fa 0xd92260c0251616 0x1acc70344cd8686 0x152e2f48c0c8a77) (w 0x209a0a0c3ed0281 0x23c22a6c7eb0e3e 0x20a443a4561863a 0xfb42d68a988acf))))) (q (q (q (q (w 0x18463378ab68bff 0x98a33ec9e109b5 0x18fc05646c38062 0x161c348471f8916) (w 0x33d474c82d48e8f 0x23641f7887c8eb3 0x22c0d1476d91de 0xc4c05b8bbc8f23)) (q (w 0x45c0f98c3b02a2 0x1d0205bc3a10a4a 0xe92285c50b0a1e 0x2545b2450f868e) (w 0xb6c57b8ade8e83 0xf4c72483d106d6 0xe246c586908f4b 0x176e2ed85948f7b))) (q (q (w 0x1a4c34885e70985 0x179e04b84728987 0x312a3e1ca1b1939 0x3ac40d147eb8c4e) (w 0x2612414c0890fff 0x18945644869812e 0x23c65a782b510eb 0x6da406c00b1019)) (q (w 0x52a47fc16d03d6 0x30d20c6c591031a 0xa54537493382ea 0x21c56f89718c56) (w 0x236e46d89809327 0xf42029c43d00a5 0x11fc3a6499986e6 0x19b438e83188e9b)))) (q (q (q (w 0x82c29785968cdb 0x1c760f981b68a5f 0x297a4dbc45d089d 0x1eb454741ef83de) (w 0x26f604d861a8f5b 0x38619180e1076d 0x4a191c62d0ba5 0x270e1498a6d14de)) (q (w 0xd924efc6651d99 0x6ac45649f78726 0x27ee1c383648357 0x1c7a51ec67d0349) (w 0xfc324864b0b42 0x129c6514a3f8d66 0x380c29b4a4f8946 0xbe413b80030d26))) (q (q (w 0x297e35985e90c92 0x1a42542cbbb0439 0x16145e44a8f8686 0x1acc2f486470c92) (w 0x4c0068dd8952f 0x1774312884c953f 0x1c5e37f87169573 0x113a45fcb2f117d)) (q (w 0x213459b4ac98022 0x129e25384da95a3 0x21fc3f78a231275 0x115c0564ad5915a) (w 0x72c49d4af78c02 0x2bfe1248b4c9277 0xcc4be4b098726 0x17262e4842d0832)))))) (q (q (q (q (q (w 0xf72588c2e907a5 0x265c7304b37841e 0x141c07f84d6932f 0x1c14126801289af) (w 0x4fc0368e0b14da 0xa54359859d1042 0x42c6cc85cc967b 0x2cda085c6b31b82)) (q (w 0x72c58645cd860e 0xc9470488b4966f 0x232e35288ca968f 0x2d3e1a5833d0cc1) (w 0x28bc1248d8d014d 0x2d4e34d86ac945f 0x1edc3ee80ff0f21 0x2d560df820f041a))) (q (q (w 0x2a9e2ba820d154d 0x2d961b38bcf0d25 0xa5417e8d3f07b9 0x30f42944b878c46) (w 0x154c2bd49ab9356 0x1784312864c9717 0x20424780cc977f 0x1cb449b8706891f)) (q (w 0x133e26780f69793 0xc425e7c3431b0d 0x114a188c2370476 0xc29b43998732) (w 0x1a34287869297a7 0x260404b8c388a1f 0xb8c36f4bd585c6 0xb5436182d28dbf)))) (q (q (q (w 0x9925f5c2b10d87 0x15c40014c0b8062 0x307e244857c981b 0x9a24d5c2011355) (w 0x2ed432642698da6 0xf9439b87188da7 0xd642dc80d30632 0x19fc335824506aa)) (q (w 0x34e4a889c90f02 0xc6618f8d350ded 0x69641888150349 0x15fa1aac2770551) (w 0x29bc131466b8a06 0x167409f467f85b2 0x2c6c28e84c08def 0x166c55f44c18ade))) (q (q (w 0xa545d58257131e 0x325c45547198526 0x204435488068e6f 0x30be1dc80ba931f) (w 0x2b7a002c0051159 0xb8c1604c35985a 0xe3c33483dc9873 0x310e3598de48cd3)) (q (w 0x12aa625c43b0bdd 0x12ae26c84db0972 0x100c5568435018d 0x2b1e56384988973) (w 0x265262dc37319a5 0x1b2a4cac37513b2 0x2d40a649d98bae 0xa1427040b5829e))))) (q (q (q (q (w 0x6840aa890289c3 0x319e724872d126e 0x319a637c06d1b55 0x9a400e4c6785c6) (w 0x2cc2be857f0846 0x1b544dc82c508e6 0x1cc4399895f1422 0x1ab200ec4810e5a)) (q (w 0x1e0a059c391070e 0x38c452e42698bae 0x2b7a211c245012e 0x25c56f46d58e0e) (w 0x42433e8be698fb 0x1b8c64080c68cfb 0x147473d812e8dc7 0x2b7c03a80d89903))) (q (q (w 0x325e3158d3c81b3 0x2bda06fc73f01bd 0x1264ec6b31476 0x1fbc41980058396) (w 0x1ed2653c8931947 0x2db43ed4ca98a06 0x3b0a5b6c9290ffa 0x334e61e8b5f040a)) (q (w 0x3292253c40b094d 0x11ac4804ca58c4a 0x24a417188bc88d7 0x3206640869099d7) (w 0x3902276c4ed1065 0x240250dc7071436 0x1f42661c3831986 0x6164598837030a)))) (q (q (q (w 0x33ce3598299134d 0x1dea301c2950c05 0x21a267bc3b90492 0x1d465a4869850a) (w 0x33dc694cadf1a13 0x34c676e83630776 0x8fc2d68ad71161 0x16cc48982390776)) (q (w 0x2b5c596423f9a62 0xe142d685b3047a 0x310a11ec23f0716 0x21021ebc38b07ae) (w 0xe2c1c288fb00ea 0x8fc11e83d70776 0x8fe18e89fa847b 0x1dea1c2c23d0969))) (q (q (w 0xf5e33d838f1932 0xf72353c6a715bd 0x225a3bdc1bf0602 0x302474848418d52) (w 0x27ee0fc85f89163 0x11ca596c2f115bd 0x18b430d4c438906 0x25c0458adf0f82)) (q (w 0x8140654d31810e 0x9c41a188889a6f 0x1704229890e9a7b 0xb9a229ce1f04a2) (w 0x14c434942e78712 0xbec1ee45c1872a 0x2a6429b4d3f841e 0x202c43a84c9146a))))))) (q (q (q (q (q (q (w 0x35063128db51cf2 0x140c6a9c10309b1 0x24c451388329aab 0x9bc1894a279202) (w 0x7ec7024d6187ba 0x35d421d8b3e9ac7 0x35ae18e8e8f0732 0x92412a83b91be9)) (q (w 0x28c41dd8edd06c6 0x3b746ba4a31871e 0xe401b8aa09adb 0xc60188aba9afb) (w 0x27e255dc2ab01c1 0x2a941558d3d121e 0x27e61a18271064a 0x32c2378c6f10e59))) (q (q (w 0x1bc63788d3d87a2 0x89411483eb157d 0x2aec14e8abe9b03 0xa7600880e101ca) (w 0xc941b289f906d1 0x168c2e3889e93f3 0xa741b489f914aa 0x260214ec3250016)) (q (w 0x3afc68f45a392aa 0x2aee04b8c6692ab 0x319e2f486270c99 0x361e12783931295) (w 0x20c445587370dcd 0xf662d883d88dcf 0xf422d8c29d0d69 0x70c3e24bc99792)))) (q (q (q (w 0x4ae09588091056 0xaf437c82f50e89 0x202631388248e8b 0x2e02412c1751255) (w 0x18a4683492b8ae6 0x1609a80049703 0x2e32683c0251b95 0x5a44514b8d87f6)) (q (w 0x6462b981909147 0x31a2627c62d189d 0x2445c4c69965e 0x262e1fb898a9173) (w 0x316a542c2391509 0xae43014c5b8396 0x2c2e5978b0a8c07 0xdc25dcc84d1771))) (q (q (w 0xe2c57c4371873e 0x2bc61fc8af095f3 0x349a548c00b1521 0x6fc4924d2783a2) (w 0x34be1fb8d2e924b 0x39aa3acc6270eb1 0x90454f4d8b909a 0x3ae0758d4e8483)) (q (w 0x183a261c3eb0985 0x7342aa460f8ade 0x15ae2b7856a8aab 0x1c7a447c3f9111d) (w 0x2a5c52f463d8c7a 0x8e611c84b88e3f 0x2a0225cc3f9158d 0x23400e4a5f9812))))) (q (q (q (q (w 0x173c2738b16803b 0x1794128839306ce 0xa5431582d48b9f 0x262e1fd898a9503) (w 0x2bc21b8c23506e1 0xffc69744018802 0x173e4b185ce87ff 0x203224ac495111d)) (q (w 0x28c4e141238246 0x12e61fe84b8901b 0x72447c2f5145d 0xe5c006401d83ba) (w 0x17745ee4963873a 0x12f4067866c9387 0x296c09b8357066a 0x1b74283810306f2))) (q (q (w 0x27943d087610e4e 0xcd6352878c819f 0x68a25ec8cb1185 0xb6c743466d8f86) (w 0x1e3610385908d4b 0x33723e1c38500dd 0x203a465c7c303f6 0x31942b7820716aa)) (q (w 0x300c56f480f837e 0x3e41218cf701c2 0x2d641b28363025e 0xeec192808b15f2) (w 0x103425a855f1b62 0x7ec10681bf1db6 0x15bc35988cb041e 0x2b7a037c7c300de)))) (q (q (q (w 0x83e0438097093e 0x68c40780ff0fd9 0x12d224fc20d037e 0xeec21547c38772) (w 0x12d41dc89c0901f 0x21e603789cb10f2 0x29646c18d611295 0xee41dd89c10716)) (q (w 0x1be25a887900de 0x309a013c6b3004d 0xf5c037438b9c66 0x1bc33484b487af) (w 0xeec1dc83d68cd3 0x12d44a5825110f3 0x358a465c06f071e 0x2c5c1b285870b62))) (q (q (w 0x37f476e8b4104ea 0x232c1dd83b910f2 0x326433484b51296 0x232e037838f0cf6) (w 0x8d45a08bd91141 0x2b7c03a89070476 0x2706037838f1196 0x19ec58f85611861)) (q (w 0x2102517c06f071e 0x2d041c288530b62 0x27045178237049e 0x2b7c03a806f071e) (w 0x2b7c03a88e91196 0x11ec6ba45b19196 0x241c03785b108f7 0x16c64658adf00ea)))))) (q (q (q (q (q (w 0x1d4483847b00dd 0x228223dc8cb15be 0x16c423d825110f2 0x232c56f8075120e) (w 0x232c1c28d908b63 0x312c34748418b62 0x30cc1c683410f7a 0x232c1c28da1071e)) (q (w 0x1bc6b68d750b62 0x210466b8ce2871b 0xe3c33d8c991b72 0x36841c68d6b1ada) (w 0x1bc2d888cb070a 0x35b41b380e3108a 0x38e037838f1aea 0x2114037838f1ced))) (q (q (w 0x1bc6b583d70776 0x166c07182550492 0x16c446583851b42 0x16c41c28d91123e) (w 0x3e444f40e39196 0x1d46568b41144e 0x244658adf0696 0x252c663824301c6)) (q (w 0x1d6037838f096a 0x8f403a8d910819 0x21e203ac4b51196 0x28c4037438d8492) (w 0x2d0463886b48b63 0x1d40ba85b10696 0x12d44a5823d198e 0x38c465806f071e)))) (q (q (q (w 0xe344658d2880eb 0x8f6037838f1296 0x14c063897702f1 0xb3c03e86e31af6) (w 0x30cc4f883d70cde 0x326466382490696 0x26c11e80090cf6 0x8241018c5d01c6)) (q (w 0x1bc1c782fb07ba 0xa2c1e4405380ea 0x80c0298ebb05a2 0xe3c17d809b07ba) (w 0x8f403a80e300de 0x14e465823d0d4e 0xb2c137834b13e1 0x32646638afd059a))) (q (q (w 0x36203ac0090cf6 0x1d46ba8ebb19c2 0x326402981bf07ba 0x232c037838f0cf6) (w 0x14e0718011002a 0x232c23d83851b41 0x95c694407580a6 0x14e465805300ea)) (q (w 0x23441f81f70fb5 0x33644e14075812e 0xb9c2738dd080fb 0x18d458286251882) (w 0xf5c037838f06ca 0x36602983030612 0x19ec18183090ac1 0x38e029806f071e))))) (q (q (q (q (w 0x5e620586c9196d 0xe146848e8915bd 0x19bc5ad420380a6 0xae4325858d1532) (w 0x326419e832f07ae 0x16c431382030cf6 0xe3c02982fd07ba 0x122c261420980de)) (q (w 0x358c09784c11676 0x54008820906ca 0x13540fd888f014e 0xbf469f8b8d07ba) (w 0x14c33d8c990c4e 0xe3c6dc82030d2a 0x2ae40c3412f80de 0x326431a8b0501b2))) (q (q (w 0x80c037838f0cf6 0x1a8a06cc05305fa 0x36606c80e31dba 0xaac029812f0fd5) (w 0x61e2058a1a81c7 0x1f2104cedd0969 0x193203ecab90c4a 0x16346b183c9053a)) (q (w 0x14c6bd8bcf1822 0x3641018669040e 0x8241b28363006a 0xa7a11ec06f071e) (w 0x1d1c64080111646 0x189c097834b05aa 0x17a45f0887907ae 0x19a40fd8053047a)))) (q (q (q (w 0xd8c01a80d90406 0x1bc1c7820906ca 0x8d40718b1e825f 0x364104807d025e) (w 0x14e037838f00a6 0x12d455285a10e75 0x188c3028dab00e2 0xac47548cd90556)) (q (w 0x1f9444b406f8572 0x1b6438d87ee80fb 0x38e531897081b3 0x33a415a833d0f61) (w 0x93414b8a63141a 0xd7c191822704ae 0x167425884e90cbe 0x5043598db10892))) (q (q (w 0x38e0718d2c825f 0x354401385e1189d 0x1bdc72c8ce48407 0x9c1c0828d0c06) (w 0x181211ec59d0406 0x267c179864b1b56 0x34b2145c619051a 0x1884056429f99e6)) (q (w 0x298c70682d4856b 0x192c30e86468597 0xb3622d861715ee 0x1bec38a8c2305d9) (w 0x31e40df83af050e 0x19c00880550186 0xa8c41086f718de 0x1b3c16382c5050a)))))))) (q (q (q (q (q (q (q (w 0x25c23987550e6a 0x2efc23b849b0162 0x90c139826f080a 0x178440b8b8112b6) (w 0xc56f802704ce 0xfe431882030c32 0x17d4256856f17da 0x337435983fd015a)) (q (w 0x33cc25a40558ae6 0x1545bc844f059f 0xb3c09f405587fa 0xff40568621055e) (w 0xc9425a42cf8d66 0x3312173c86105a3 0x21f2176c097158a 0x223217dc7ed01fa))) (q (q (w 0xbec34d87fd01fa 0x106c09684f485fb 0xc1d8813f0012 0x9c1738c7901c6) (w 0x15407582cf0c32 0x15bc2b986b3015a 0x218462283fd07f2 0xef436c4055895a)) (q (w 0x15420640eb9126 0x3224097840c80ab 0x1acc56e867909d2 0x1e2097c32500aa) (w 0x934627827b1442 0xb3e359848480f3 0x504173c68509e9 0x1acc1f583e7109a)))) (q (q (q (w 0xb9e173865c8607 0xb9c26e86590d21 0x1acc2e583bb074a 0x4b4512830d0f62) (w 0xb9e2b98329064a 0x155c60082e314cd 0xeec36c8adf00c2 0x17542ee85c50a76)) (q (w 0xc8c1dd850e8647 0x262416782e709c6 0x1ec418189910806 0x4b4097830d0f16) (w 0x1542b785730d66 0x4be1948325144a 0xc343d886030819 0x15bc0978003144a))) (q (q (w 0x33fc3858adc859f 0x26f41dd8a01042a 0x15cc35989890a76 0x1ec42b7800300aa) (w 0xb9c72f899085cf 0x1e4167812f144a 0x15bc359812f0006 0x313c13d8b8280f3)) (q (w 0x33644de8446825f 0x1ec417389890c06 0x1acc0018293025e 0x1e44298573144a) (w 0x22b2167c3290ade 0x24dc39683bb1332 0x262451180d9033e 0xca44298a250f62))))) (q (q (q (q (w 0x21fc16787ef01fa 0x15cc03c8833064a 0x13a456e42cf8ade 0xb9e02a86b31912) (w 0xc341738293025d 0x15bc03c8853059e 0x1203cc329064a 0x162c3838813078a)) (q (w 0x1641987ef01fa 0xd4c1b983bb1159 0x3f400286eb1392 0x20cc474887f0fde) (w 0xc5c4f68706800b 0x174c12180fd039a 0x1bdc610412f8d66 0x1bb438782c7050a))) (q (q (w 0xf0440242cf90fa 0x21f469882cf18ca 0x90c19281cd025e 0x1f72097c6b30ba6) (w 0xb3e1e086d918ca 0xb1c14286f7142d 0x25c16786ed0e1e 0x14004812f0fda)) (q (w 0x90c51282530f62 0x2b7c35984150ba6 0xc9403c835f0006 0x33742b9856f062e) (w 0xa4437b40058ae6 0x33f420686b314c2 0x172c2e9827517a2 0x1acc002866309d2)))) (q (q (q (w 0xa3437b4005944a 0x1600284b480f3 0x17bc1fb82b90159 0x208a097c6b3046a) (w 0x38fa167c8110d36 0xb9e511815d05f6 0x291434d8adb120d 0x24dc3878769058e)) (q (w 0xb3c17381a10dda 0x20ec01d80870eca 0x198c27584b109d2 0xf246798ba90762) (w 0xc2ab821b01b2 0xa1434286ef15be 0x9ec14086b31baa 0x1a2c343812f004e))) (q (q (w 0xb3e2b9856f000a 0xb9e0df8d451125 0x6fc1738d451945 0x284451b8dc285cf) (w 0x1acc56d87690ede 0x15bc65a82e70eca 0x1b9405643038ae6 0x21c65680c70102)) (q (w 0xcdc17289c4861b 0x154c67543238706 0x242433689c505f6 0x2912191c47f0646) (w 0x25ec16381a10a82 0x182c57787990d9e 0x13b419184430c02 0x32d418687650606)))))) (q (q (q (q (q (w 0xa0413d82cf05ce 0x375464e8027050a 0x1acc0018adf025e 0x17542b9856f000a) (w 0x1b0a097c68b0d0e 0x1acc01382cf851a 0xc3614f84b48607 0x1174300412f825e)) (q (w 0x3832197c6b308d2 0x22aa1a9c6b306aa 0x155c5ea83230a7e 0xc8e65e8cb509da) (w 0x32f419189bb1961 0x337c2b9856f196a 0x9f41a9839f05ce 0x36c42b7857306d6))) (q (q (w 0xcbc6ea8285193a 0xb9e3598235056a 0x198c1d88e590535 0x3754173869309ba) (w 0x15bc00186b3046a 0x12d2173c30d15be 0x334401383238522 0x1acc09782e7004e)) (q (w 0xa7c4b7813e825f 0x339433c81b519e6 0x2222097c055025e 0x89458e82911b0e) (w 0x2ea41928ad7027e 0x12d43598db119e6 0x4bc58a800500aa 0x29840bf412f861a)))) (q (q (q (w 0x1acc165813e82ff 0x36046c38678836b 0x198a14fcb1515ae 0x2ac01d84eb12de) (w 0x104c34984951482 0x3c2018bb7008e 0xa6c14f8573000a 0x9c2f48055027e)) (q (w 0x36c416680ad0c32 0x2c9a165c12f0d66 0x1f841228097039a 0x27bc429873d0e56) (w 0x12c4194866285cf 0xec367855a861b 0x1dfc0558cad0eea 0x13ac65a849501d6))) (q (q (w 0x2b74023841309ba 0xb9c00782cb0806 0xa6c142829f061a 0x9c0028055027e) (w 0x36c416680ad0c32 0x2b7c2b780030d66 0x12d2023c573025e 0x3ae02380ab8532)) (q (w 0x1acc5308af30969 0x1da4438429f808e 0x176417d8a111446 0xcac17683bd08e2) (w 0x33941d48cdd062e 0x15bc2b9887b195a 0x38cc2ec42cb86d6 0xedc0c989cd0436))))) (q (q (q (q (w 0xb2c1b88ef5042e 0x11dc32184390506 0x1254656887b009e 0x2b7c01284dd09d2) (w 0x4407a8a610ae6 0x100c2f5856f0006 0x18640138055002a 0x4bc6d882cd015a)) (q (w 0x1acc07586090886 0x24002829f04ca 0x9dc514404f808e 0x2b745db869309ea) (w 0x17ac14f812d009e 0x2400a80110806 0x15bc2b98003008e 0x1864013800500aa))) (q (q (w 0x1acc6d882cd015a 0x38c25a4005825e 0x2b430c8027000a 0x1acc0978db1059a) (w 0x11e1378b28800b 0x13e0058011014d 0x23e202ac15d1009 0xccc1f140eb9afe)) (q (w 0x16002840c825f 0xb543ac86d3009d 0x65445d421785f2 0xbec68e8aec832b) (w 0x1a46ab8b7c853f 0x22da0bbc3b702ee 0x22cc45d87e712ca 0x167420642cb915a)))) (q (q (q (w 0x18c4db860485cf 0x2c3c16540638576 0xaee516871711ea 0x14844bb864b0bdd) (w 0xaec348868f0a2e 0xc1d2821b15aa 0x10342ce8a390606 0x31cc15c85570a12)) (q (w 0x195c19283bb0782 0x16b42b785730d66 0x176215dc005121e 0x2b4c56f8cad0706) (w 0x84c10d8ad50606 0x13d4344852506ca 0xff4330841b0cf2 0x3784258864b07ee))) (q (q (w 0x1c41148dab089e 0x28e428488dd0886 0xeec1e082b10572 0x1acc148859d00c6) (w 0x33f40aa856f0ae6 0x18e002890f0576 0x1032109c4c90cf1 0x146457a406380c6)) (q (w 0x18c25a42bb89ba 0x15cc06c821a80c7 0x316c3f742cb8ade 0x83c59687cc865f) (w 0x311a107c0970116 0x106a1a9c2f70d66 0x25845fb435594ea 0x8d41e584b5052a))))))) (q (q (q (w 0x141f68353045e 0xd7e03182f70c2a 0x3aa432685fb0eb1 0x145c30843818d66) (w 0xe1661684b48707 0x2c421c6c37513b1 0x24a43ed808b02ce 0xd7c2258cb50d36)) (q (w 0x307a0b3c56f0ae6 0x215c39986af1372 0x1f34174c2e907a6 0x32d40b388f911e6) (w 0x15bc2b9844b1962 0x2eaa0b3c35f0436 0xdb6124836d04ee 0x15bc1af8cc302cd))) (w 0x2d342fd8ebc82cf 0xfb4359824912b2 0xa5425a438f85f2 0x3a999ea)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123160269013145),(2,1094498969232007348),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,6510901100098929594213157218484241),(15,75264524606063576010268817),(16,465561775529117575924051373723523234676770),(17,12987052816778924843040),(18,16309264599),(19,1058468520059568296),(22,15033172059),(24,1094477526070321287),(30,4969792064298082834186242081767578),(31,1121528814205984944),(34,65289410570967669760229511),(35,100617193595030),(37,126455515504777),(39,86871284777103),(41,1581239),(42,6715317454403549782043),(45,55497419007053436558229601451265015874),(46,128649974784093),(48,16108044400),(49,1094497319427408040),(50,66497229585940075653529739),(55,1121528814138482861),(58,869283247090425871),(59,16926990828142991851642902),(60,73450914551757487067209866),(62,8265006138415116664865),(85,15771984011),(86,1071986469458690252),(89,833266547921461338),(90,65288783350142316842197135),(91,616566683046265496742223143065),(92,114910240563337),(93,68915671611059932532818076),(94,2398328957002045448218),(96,1008893188419747873),(100,435805674616520401644369838214),(103,6957173539756478022558477596229657),(104,7158165463548002771082),(105,573056277536748356194017755358364885770287),(106,34155991687194967395319825),(108,8264852999535111446559),(111,91282754682837882812882986),(112,842273747041968275),(113,8781708649255543365801),(117,15704490059),(118,12483493912),(130,810742502202245148),(133,614090803558139192279955792038),(142,16926990828142991851642905),(145,8486502191233452327059),(149,864778000343892001),(151,282270278373169389826809610246),(152,963870386017198219),(157,13023869747030877724719),(158,1753174),(159,1058470172212674698),(160,16376553667),(161,589329282578656984473988858024),(162,864776900026572833),(173,55616491367525793297227912),(175,711654509138894875),(176,13208413754460270772311),(177,1612413468081176614),(178,864776896872423488),(179,601711403312845826922235986095),(181,999886538987937931),(187,39548468125107733991781710274969698450),(188,3837386685927330725902),(189,3383607),(191,71939757254700860355862674),(192,8634098644228005576842),(193,1121523314097250473),(194,69520318889213394820653078),(195,31133049921837739807072278),(197,34155991763778151293124625),(198,4564091871487704361947860422541448),(200,968361341327909006),(201,544751652587908354480348020884),(202,9150593972440189042721),(204,8154433759264942268552),(205,8707921672963121168558),(210,86446092128651533319618574),(211,554664238849610735929219137632),(213,8265145753304180457519),(218,8855495625552797491370),(247,8302034735101583270038),(254,68917073752772812697968785),(255,1022423230030520473),(257,72846451641951824968581295),(260,1499315),(263,8781708620111974490127),(265,136355885293748),(267,2687563783456178615123451385977127868260663443),(269,14967037982),(270,1121528812863299737),(273,873790146729820294),(274,873792345753075846),(275,873796743799586950),(276,124804368777350),(277,549710667370013839715072196760),(278,130845172359183),(279,873791246241448070),(280,873793445264703622),(281,873797843311214726),(284,4401807832231444413006250855481484),(286,614091710400100373837368385704),(287,1094475326912929942),(288,71939498793112199188775054),(291,8855139800492855271457),(302,15705309280),(303,1035927981531660455),(304,1035923583082487942),(305,1035927981128999046),(306,1035927981531652230),(308,299615645461810701747874029590),(309,1085496168560328873),(310,31131906138136776894832665),(323,10994736881380184383498),(325,1085498367852011693),(327,1121529912375025817),(333,837765199746654346),(334,1094506113641406611),(335,5030488237822674362633138968191002),(336,3579078226246335963158),(339,1914086472320417806),(340,1026919682966642856),(345,918831641232777354),(346,8855509141299683492012),(349,614091709957315461275509473433),(351,71939609689770864573513896),(357,1004420924873834529),(358,72846562340431765448532148),(359,589330491578065396123341004968),(360,16308953267),(371,16309346531),(372,37783101264010968750620689),(373,9664700432),(374,55008191053007704958427158),(381,819738701105192983),(382,100065758928919),(383,1085463728873529489),(385,581901339926824181354634535080),(390,1094498968694907027),(391,75264487744115471537578184),(392,1080969475833340078),(393,72542670448848202592682128),(396,1094507216642728117),(397,3210026233041166532633),(401,15772000427),(405,837769598330101906),(406,1876093),(407,554643080323063345431250722830),(408,10201571352),(410,1053922586415644763),(411,79171347521552),(415,8523350641186648252554),(424,59),(425,1004398935513636999),(426,69520577260741613749321862),(431,601709891712813409424530333841),(438,8966176068551893704873),(440,9187564047072457400489),(446,299598113971246824985544826902),(448,4888642615820127154968210158518447),(449,1121529912308179113),(450,129204563075226),(453,837755294678491163),(454,299615645461855742691950067744),(455,72846451623935774507262121),(460,1121529913448865973),(468,1085496714625147046),(469,11806208971939372072977),(492,130304208887976),(493,601709588411321238805166506118),(495,4381495706021814894946548746158214),(496,614086269754220192650973413528),(497,282270278373146871828672757766),(498,194621209395299),(503,13208337187767973240879),(511,9150670557278187004109),(512,75264598469620858474914005),(515,8597191663976556691608),(516,7969817691493806317718),(518,234),(519,131945757810735),(523,126458200129735),(524,117661167575174),(525,126457260597382),(526,126458200121478),(527,1932100870829899790),(528,4612122915974116999197),(529,31133455808758555693408287),(533,12483543070),(537,126457192980614),(546,1396214294466838550),(548,1099011915513651410),(549,1008911880251637793),(551,13691871370),(552,1616854395612930118),(553,75264598429086809742213287),(554,307042076882487431396084695084),(557,1071985919098724522),(559,4169256920474808737814),(565,8855446079355061403737),(566,8966085996559346221191),(579,711652313672663073),(583,72845344589573134576918664),(591,708169712776707980252443566094),(592,8855256894083166642233),(595,12618090917005437362198),(597,846853145309220564801958363154),(601,117661972979858),(602,186),(604,8855437073259412725917),(606,1917123),(614,100617462104214),(615,995394484165582994),(616,614091710584585833374241366214),(619,12618117929806504124441),(624,51683349887643250088689678),(632,67103352950441143818174599),(636,8486502191235264069775),(638,1288055334031802390),(639,136903694655641),(644,1008911880251736097),(645,123314123386405014953541657),(646,102816619479190),(647,75264192533143952200892568),(650,72846193360509896198996128),(653,8412728726839155589314),(660,596756016009306079610210091161),(662,9187505493132019597506),(663,564568668108990981562980049041),(668,711654513233231905),(677,1121528812863496361),(678,963870386419859479),(682,436899197472727065),(683,15033663581),(684,9187564047073396924585),(687,1179664),(691,38219077857660543034895253730585075744),(692,968376734893449369),(693,68917073721255861844885649),(709,10551947467966604615705),(717,15705358563),(719,16242262243),(721,299616552525263421529146122272),(722,1058442130840871051),(725,206716307021912),(733,31435871654537908059422734),(735,8412719699296049758367),(736,1121523865665069209),(737,8191178615430451437703),(740,581901642305997168734142685359),(742,1013416031379857553),(743,75264598429064819509657769),(749,4888650041949021116283637539930272),(751,8486367051903113371681),(755,1504246260704862239),(759,1080992019110232232),(760,614091105974102072920221810888),(761,1117024664621220008),(764,7932924198398517723281),(767,1085492319867273425),(769,1058470169796796589),(775,68917073721255315042222240),(777,58035339139943329654644769),(781,8781492448434943303822),(783,130307833036972),(784,131957301805228),(791,1080995317913796655),(793,108203030283585266032975910),(798,8892389117548709028049),(807,869290946692645017),(809,4316799350066922192914),(819,711654511353274393),(821,12986944724889504055321),(827,134706416484532),(828,136355885252788),(830,26297162157928485549760526),(831,71939572589095693147291782),(832,869295894494961809),(837,9187577560622870315190),(844,72846562074686396581355654),(847,702645114417979425),(848,8966144558197707735208),(850,1071952929722081295),(854,98967590600794),(859,10603585551),(860,4464580488031405129753),(861,65288156192370657376403591),(862,569517101432480062723181969440),(863,11031603344631304355874),(864,2312442300355490579888528234397714),(865,71939572589096243238879400),(866,15089733908562725388294),(867,15089887040847405711394),(869,34155991687204313848217632),(870,3514655),(871,3547439),(872,157784281120800),(874,1288125153087315990),(875,80273610948733),(876,711654513232846881),(877,1080990361923018823),(878,3547417),(879,34154552733070276230897686),(880,819741997224288271),(883,58034269215240516255563798),(884,8486322008206566809616),(887,9187573042176412975271),(888,7084261323834065633294),(889,15704719384),(890,14647165183078376472610),(891,8966176092743833829514),(892,869293696008290350),(894,8191142586633432547467),(895,1116992773347090489),(896,900812294585450633),(898,16309305525),(899,1288055334098952214),(900,2398292928205697630240),(901,67405547493827958780666004),(903,3481903),(905,34155991687194967395319822),(907,1116998272919207993),(908,73449143452635238231269527),(910,8191223650876633850006),(911,616566986052618781477324857513),(912,12483428368),(915,3547447),(916,1245208),(917,711649014735487006),(922,3547457),(923,864778000343449633),(924,31133049948863736691679246),(925,1085496717980688557),(926,1035908187906162790),(927,1080969473349263407),(928,102458898335696983186071562),(929,1008893188419584033),(930,8633945520192078864556),(932,79173159084047),(933,67707852749232456374354064),(934,4169401058205423108110),(936,1121530461929537689),(937,3514703),(939,282277532887434866873424109578),(940,72846377850447738093035690),(941,3449175),(943,3514711),(947,828762947891486873),(950,108207347321653600325419055),(952,3579082729848245256224),(953,8966180598543021744322),(955,702641815480746012),(956,7084391996402779259034),(957,869295894763282465),(959,12987624804171660402720),(960,3449191),(961,31435871654542306642878486),(964,8855274904080005603375),(966,8302034753247350628509),(968,1288047087694561297),(969,299615645646426766220542205984),(970,589331096078066865362450088071),(971,1008925627905581208),(973,2515308503280075497729613917339700),(974,75263934179643328942039193),(975,4888650044971741538728028323463344),(977,36573843403009611417452576),(978,96722588838731328396992544),(979,4564091869069705184797558127599756),(981,86319985025088),(982,8486326530506415587471),(983,3416445),(985,12322934004626560786446),(989,106394622792077815088644128),(991,968361341193633816),(993,1581237),(995,10588822942266880737311),(1001,1094503917571096749),(1003,1008923972597653593),(1008,684627416971264024),(1013,1085463729074946190),(1016,810742502202212376),(1020,1445681871819423761),(1023,14508844018487257410486286),(1024,12886425664),(1025,7896026202252887867535),(1028,1085468127255666827),(1029,1121528813870317752),(1030,71939498824640145560690827),(1031,106114483208222),(1034,963870381855465495),(1037,10551929449170115747865),(1039,8855473062466562695215),(1040,1094503917571096746),(1042,842260551895662620),(1044,14508844018487257410486289),(1047,1116976278793887833),(1050,810742502202261534),(1053,72544330885509411087925382),(1057,4503145590547870250863577975439414),(1058,102264380407942),(1060,864771402066083904),(1061,8633918497494601515146),(1062,130857454854339),(1064,80273610948698),(1065,1008886590141939808),(1066,238048629882912),(1069,86441553801710807428620317),(1070,864776898683871263),(1071,133605831188693),(1072,133605831123122),(1074,98967590600828),(1075,864786793550454801),(1076,6308998163284021731350),(1079,972895731106177177),(1082,1121528813870252208),(1088,8781474434036165386382),(1092,1026919682631098536),(1096,10470006812),(1100,1008911879848984609),(1101,58034896418080613427060769),(1102,954862087452139666),(1105,8191178614880561422481),(1108,963853891463290969),(1112,616562149832799962598647005329),(1114,73450139590326567721648266),(1116,8966085996559346163851),(1119,122060287795286),(1123,34155991763780352531103776),(1127,80273610948699),(1128,9187573055923462873301),(1133,34155733468816078933450784),(1134,86871888846983),(1135,8191196629278802469009),(1136,1044962122311065775),(1137,6309079233575879180302),(1138,1117015867252736089),(1144,1121528813870252205),(1146,106394622792095407274688544),(1149,1008905284121591904),(1151,8191196629279070929041),(1153,463043377573595008880301309966),(1158,869295894494945425),(1159,124806650757288),(1163,68915413320611903885770907),(1166,1058470172212813997),(1168,16644915320),(1169,1581213),(1170,557138004341023851702978617377),(1173,1094493471136538771),(1174,1589827299216908370),(1176,8264925050529462878257),(1177,1058448728715944075),(1178,3383655),(1179,3383583),(1180,2629919),(1181,292764214429433881),(1182,101167352160422),(1183,1085491220019667089),(1184,9150621011627119288416),(1185,9150621011629736509529),(1186,69518842983037269615321177),(1187,864777996384026657),(1188,79170877382671),(1189,102816686727334),(1190,2941215),(1191,19647110820264355939139598),(1192,3449209),(1193,1116976276981899353),(1194,4888650042855826120924456008679593),(1195,58035339135439730027274273),(1196,1085468127255675049),(1197,1094503917638443206),(1198,8412692696941886718105),(1199,3383599),(1200,1022419930287661190),(1201,8412584594056007590023),(1202,36574175471427282584993817),(1203,716158662683549838),(1204,1103507265045233832),(1205,34155733468806181718056982),(1206,614090803816416130059610947782),(1207,98417969029258),(1208,1058448728514699406),(1209,3481959),(1210,100617260703894),(1211,1026940026280878283),(1212,3023183),(1213,3547423),(1214,1058448728514674830),(1215,11142297321521979711530),(1216,11806425149669892284448),(1217,1080949679992873053),(1218,14206428078128464511811598),(1219,130857723322563),(1221,999917328266371207),(1222,98967590600795),(1223,12483526684),(1224,8965991420966902775942),(1225,1058448728111038479),(1226,36572404367797585294180384),(1227,74962366888605413948203191),(1229,126457864577158),(1230,1062978716488294539),(1232,8966176093294126874824),(1233,136349643186265),(1234,10551974489564368805902),(1235,1080994768225058986),(1236,10551785333982039891993),(1237,72846193360510994301034649),(1238,1121523864993988761),(1239,2398328948755641057294),(1240,2398292919958622093326),(1241,86319984803898),(1242,968361891486441614),(1244,3514721),(1245,34155733486830477442932768),(1247,3481935),(1251,255041945181136770822800809998),(1252,3449143),(1253,1581229),(1255,195),(1256,707150362641645626),(1257,11142914363602015477798),(1258,80273610948732),(1259,7158178969948368552070),(1261,19647073926779507122053142),(1262,2810167),(1263,1094477526070108243),(1264,2810143),(1265,26599578080272879938953242),(1266,3383639),(1267,3088727),(1268,2547999),(1269,116010826260627),(1273,29319845722928921377816598),(1274,8191196629828960985235),(1275,1121496924475957398),(1276,1094477526070411414),(1277,8302003207705168330897),(1278,8191196639724632793227),(1279,1589797059895279630),(1281,842260551895662682),(1282,8781708627814328426662),(1283,8191196638075298168971),(1284,122060220686486),(1285,1062978718233223343),(1286,1094504467595583658),(1287,2398292928205429145614),(1288,3383631),(1289,31133086873864435977625614),(1290,1585381974309797920),(1292,1085494517078286505),(1294,2941271),(1295,26599578080260235488075790),(1296,130857387450534),(1300,72846562326922064265871494),(1301,999917329071677587),(1305,842274297670213779),(1306,1085498366644265136),(1307,3481969),(1309,131957301846188),(1310,26297162157915291007500302),(1311,616567288468599684212614488240),(1313,999917878962053270),(1314,1035927975893524519),(1315,65289669010057027776749704),(1316,1022417731398590602),(1317,871582331471045678301119520822),(1318,1693488165703065656),(1319,73752739939530917873901651),(1320,55616823422433217888854151),(1321,6678473543791827665040),(1322,133605830647955),(1323,12483633308),(1326,13208332681419566800943),(1327,75264561576132710451806408),(1329,1071985919098216587),(1330,96718529974000387191210001),(1332,1445686270402904086),(1333,2398328961401299927062),(1334,130853629173902),(1335,1071952929991499918),(1336,8264825944947636494359),(1337,34155733486830477375823897),(1339,8855301948225745174700),(1340,292759817121169425),(1341,13577366650333239574576),(1342,1116998273120706712),(1343,1013428124329910414),(1344,1058448728581857422),(1345,13872496542762007986201),(1346,9187564028380759531673),(1347,9187577558973267247304),(1348,1121515067424448672),(1349,8486213898726973644817),(1350,16108069073),(1351,136905573990581),(1352,69521425806464304645660819),(1353,106115020226720),(1354,1042418959786412277015595376678),(1356,8892357587952331268290),(1357,1121529363693240532),(1358,8191075032088930558091),(1360,1094477526070509718),(1361,1013431976446238880),(1362,1094477526070542490),(1363,67405510519275018941350041),(1364,1013431975439237276),(1365,1013397337668722827),(1366,7822338328240803946633),(1367,8302034751046783672473),(1368,34156139337732941200875552),(1369,1099011914909532372),(1370,1013412731167121555),(1371,136905573990569),(1372,136905372786883),(1373,56523849616816649693036575),(1374,9150404794861318774800),(1375,1094498968359362743),(1376,8302034753246612430993),(1377,1400637078378823694),(1380,13691871379),(1381,29319698144468883111936022),(1382,1292586425275514912),(1383,29319698112917294823981070),(1384,8781695141208057888968),(1387,1099011914909311159),(1388,1657386792527863856),(1389,1585329197751697440),(1390,1117026313418997970),(1391,1425454),(1392,1022418831984132266),(1393,3579064711052293357600),(1394,1544765462205054998),(1395,12617982821816877670422),(1396,101250895091998261088796686),(1397,26599578134303431016497166),(1399,1657386792527921249),(1401,8966176068551893532811),(1403,1071986469458690257),(1405,869295894494970001),(1407,67404772608979124358602921),(1408,100616656593031),(1409,55616491349509745386070151),(1411,29319661219450040407744537),(1412,75263860392666485421891753),(1413,8486502191785355919560),(1414,238048629948448),(1415,194068164837408),(1417,34156139369260889183813712),(1419,1121523865061089449),(1420,616567892894588977933727752392),(1421,1121520017039089872),(1423,8486331036855090659496),(1424,10551929453568162258970),(1425,16175161566),(1426,13208413754460270772294),(1429,85770296369245),(1431,122060287959235),(1432,9187550532427432263849),(1433,1121529913046130869),(1434,15772475614),(1435,1950094376537677849),(1436,9187573055923462799541),(1438,73450914551760239067619503),(1439,1080992019110232231),(1441,1121529911972389045),(1442,614076899472173896322188918918),(1443,73450139590326567721721994),(1444,34154552733070276633559054),(1445,436899746356125713),(1447,16309174453),(1448,1076448282543308939),(1449,98967590600829),(1451,96718234826095207838384153),(1452,101167352135815),(1454,1040432681274515591),(1455,1013431975707648145),(1456,1053937981860438159),(1457,702645114417717281),(1458,75264192524140601371189414),(1459,16175128798),(1460,1657386792527601681),(1461,70730536080009972552138919),(1462,72541157635662679214645274),(1463,1094475876803010707),(1464,8597223194669492920498),(1465,8191322730618527293575),(1466,1022435325195247754),(1467,864778000343957537),(1468,8966198612941531087050),(1469,12618009843415447429145),(1470,71938244396500788295458962),(1471,188570606698528),(1472,1094503917638443174),(1473,1040428282691272873),(1474,73450729886136926427553966),(1475,72846451628422881728651424),(1476,1441205211435040793),(1477,12987070831177367224352),(1479,74962366992199753001500882),(1480,1121529913046163637),(1481,1094504467595583690),(1482,8191327264457341984921),(1483,8302034753247350349977),(1484,1071983720075436198),(1485,16645005524),(1486,8523395679932774531207),(1487,8929066404872709161106),(1488,4381495706021261492624337325392006),(1489,11437787536557365993494),(1490,8302034753247350628511),(1491,1540287703315832854),(1493,1094477526137757862),(1494,534854176828936409132123234440),(1495,12987070831176628568093),(1496,71939646596776408078729384),(1497,66498779112442267255906444),(1498,8892357580805304238225),(1499,9187505488733838868674),(1500,8781695141208057913558),(1501,9187505488733100589209),(1502,1121502421899804825),(1503,1085494517749383337),(1504,616566986015765833424005963970),(1505,1121523865061171353),(1506,1121529912375042229),(1507,16443654356),(1508,2398328957002045448214),(1509,1121520016703463627),(1510,8191327264458147504329),(1512,1026919682631073959),(1513,67708074123674889355853998),(1515,1121529911972421813),(1516,73450729886136926427529384),(1517,9187573052624927908041),(1518,616566986126446279171813802156),(1519,71939757254709658328088714),(1521,1121530462131069129),(1522,1860043276859138130),(1523,10551929453568162258958),(1524,55617266144289887205113992),(1525,71939572589095693348847784),(1527,1013397337601589383),(1528,8892402627796627038377),(1529,900812295659192457),(1530,1085498366040219821),(1531,1094477525197996179),(1532,255035295166715121084143968278),(1533,1080950778497736734),(1534,7379494858986439647366),(1535,1121523315305160857),(1536,4169432588352093552672),(1538,8191178615430451511443),(1539,11437373169657520111641),(1540,16711983320),(1541,1035927981531652239),(1542,122607224742041),(1543,2398328957001978265617),(1545,34155991763778153507848224),(1546,8191178615430451503246),(1547,864777994169081871),(1548,133603750527158),(1549,614091710584585833374241325254),(1550,106114214731921),(1551,12987016787981905428497),(1554,74962366987671961165291689),(1556,1080969470195408960),(1557,648596970684858415),(1558,1058448728716075162),(1559,68915893003514014439030940),(1562,1058448728715903022),(1563,544988887400325145),(1564,11142342363015744405542),(1565,968380033428299918),(1566,8412728729037172129949),(1567,102816485294234),(1569,1504264402646474766),(1570,133605831155925),(1572,1094503917571219669),(1574,119311374639250),(1576,1013412731167154318),(1577,8781708649256617066634),(1578,12987516719976472510496),(1579,869291496448450713),(1580,869287647553724561),(1581,2398324453952106733582),(1582,869295894964723857),(1583,999886538719502471),(1584,7158160953350030549130),(1585,544755278406032920444406988938),(1587,9187564030578574876841),(1588,8191327264457341853834),(1589,4827785482278861670450123736801302),(1590,534854175943384603354314457224),(1591,14027415695),(1594,6899906535768877908119),(1595,4665429632826924035383116312084502),(1596,8966135548799832473746),(1597,999917878961627271),(1598,11677196303),(1599,1896081971361939512),(1601,864770299802632225),(1602,71938244391981243870298246),(1603,968361341193633882),(1604,71939609680754869359984774),(1605,864774697849143329),(1606,1116954837042126938),(1607,11142297321521979711502),(1608,968376734960574611),(1609,8781690629910171271334),(1610,702645110793838625),(1611,1058470170803527855),(1613,279794095952418218034696757270),(1614,8855495625552797769900),(1615,1071983720074961031),(1616,8486511180284925698087),(1618,1121528813870399654),(1619,1008911880251703329),(1620,5608458770086332391440),(1621,1085496717980573866),(1622,86871082655759),(1623,12885647424),(1624,1572928),(1625,15033409632),(1626,1835104),(1627,1504258906229702670),(1628,1657386792259026961),(1629,16107151472),(1630,1966192),(1631,1884262),(1632,12885925952),(1633,131956428898385),(1634,1490998),(1635,9187577558973266985127),(1636,12214558774),(1637,15033172027),(1638,15033909344),(1639,12987070831177165439005),(1640,1071985919098462378),(1641,616563056637872153013479776401),(1642,4827785482278861670450123669446678),(1644,136905372786861),(1645,878307482668359705),(1646,1294366),(1650,1117026313418735794),(1651,8191142586633432539271),(1652,55012618834602977764950150),(1653,1080969472007086127),(1654,1035914781552861214),(1655,824256600088977543),(1656,1117026313418776754),(1657,8855495625552797589643),(1658,1085464278964977830),(1660,72844938756707060769087634),(1661,7084391984856363483200),(1662,102816283992218),(1664,8781690634858845749382),(1665,8966189605742276296870),(1666,1035945574924869696),(1667,134156727894237),(1669,9150670557278186635437),(1670,67705232969259177191153689),(1671,121510397894802),(1672,1121528811319795872),(1673,8264857502583775559738),(1674,1013397337601654926),(1675,9187564047075141615785),(1676,1585329197751664672),(1677,123159598211216),(1679,596759038582136557562832109744),(1680,1008911880251195425),(1681,8191322730618527391891),(1682,73450730043779953600913542),(1683,436899743470403601),(1685,1085466478122246234),(1689,10469777501),(1690,16175194339),(1691,68009751991577410062631048),(1692,55617118610871343442477204),(1693,6899802946929194852494),(1694,175934745804832),(1696,616566985868110797346587410584),(1697,8781708627814932406441),(1698,1121502421899878560),(1699,1013432525933666450),(1700,8781690634856295686279),(1701,8412728724089973784721),(1702,1071953480082710663),(1705,12617969311017995788313),(1706,12618009843414642122777),(1708,134705611301043),(1709,596756016009306079611686912194),(1710,8228225256203448934566),(1711,4888635187575354732396552516026544),(1714,1094503917571219657),(1715,9187573052624927580329),(1716,963886882651439303),(1719,56221839824645732097507474),(1720,34155733486824979280683033),(1721,1121502421832769696),(1723,131947905630289),(1724,9150548930945954291766),(1726,1094484123408851079),(1728,73449143448125039587704966),(1730,65289927079803932852248712),(1731,1121499123834757255),(1732,131955691233424),(1733,8781695141208057888977),(1734,1071953480082833547),(1736,15772401839),(1737,941344690761965702),(1738,648567828726947869),(1739,1441214007528063023),(1743,1121502421430042769),(1744,15503966383),(1745,128106460790951),(1747,79173159493713),(1749,14027415690),(1752,15973834981),(1755,126452159406151),(1756,101167351849095),(1757,1094475325906346131),(1759,7084252339176946802713),(1760,74962256325246109491724454),(1762,12322934004627232448526),(1763,7121168378859754864656),(1764,1117019159747502185),(1766,8191178615430451511449),(1769,9003105614086855344295),(1770,8855509141299683229866),(1780,9150679559526753444023),(1784,8412557571359201657000),(1787,136903694680245),(1789,1094477526137757831),(1790,68915671629080378624761991),(1793,136903225057464),(1798,8855509141299683270826),(1803,13208413754460270772262),(1805,1013416031379914905),(1806,1013416030842986649),(1807,1121521114201645228),(1811,824254950418882710),(1815,8892199934474763706503),(1817,85765866643483),(1822,9150620988537844391975),(1825,11437373169657520111647),(1826,1008893184392421391),(1832,7932973744041330139274),(1833,1121523315305357481),(1834,1771099121151472033814),(1838,8486213926217247629345),(1839,16644989123),(1840,1099011913835569335),(1842,1950111969327906841),(1844,123315045737123898500644930),(1846,117661771554950),(1847,614090803816416128956676489358),(1848,97020909219052508233990176),(1849,14362320982),(1853,1121530462734844057),(1854,564568668182813981154997411985),(1858,1094498968627724434),(1863,1121529912375124149),(1871,616566985757479887895810031776),(1874,616563056637872157411526312093),(1879,1121530462734917785),(1881,73451025250240728497700998),(1890,5050916747325275241643025536123037),(1892,1360122824748253201),(1896,1441218405574565920),(1898,2031736),(1901,242),(1902,12550856883),(1904,14508844000472858901004305),(1905,136347495702621),(1907,37783396393906147640672288),(1914,9187573052623585460403)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d407c8ac306b5 0xe141ebc3170cb6 0x2df40438435198a 0x185c10b82d50936) (w 0x19245148cdd0bf6 0xea412182750496 0x112c2d683ed0d66 0xe3c1c08d1b0ae6)) (q (w 0x1674031816705f2 0x59e2b7835f000a 0x2b3a10bcb0f0efd 0x15ea14fc29f12a6) (w 0x1a6c2a189b9105e 0xbb41e882fb0e66 0xa7c0aa83b7062e 0x15cc6538adf012e))) (q (q (w 0x12d42b780030e2e 0xd7e2b98cdd1962 0x21fc3f78ca10239 0x33742fd835f070b) (w 0x329c56f86b30c92 0xc38b859d0ae6 0x31fc71e438f8ade 0xb7437580d70ca6)) (q (w 0x1ffc38382ed130a 0xbf404b829f012e 0x12d41af83af050a 0x2b7c66e8cb1070a) (w 0xc38b8573194e 0x99c1c785d50ade 0x59c002859d00c6 0x99e5d583c681af)))) (q (q (q (w 0xa7e11a827504fe 0x2a944b0824f08d9 0x19241e583c70bf6 0x8d400286b3053e) (w 0x35e06b829f80c6 0x9dc2ce8b850969 0x32c417e894e85db 0xbb438b8ca719ba)) (q (w 0x35c16d830b195a 0x15bc001800500c6 0x35e2b9816715be 0x25dc0aa84e10c09) (w 0x185c25a86471206 0x1a4c6568657176e 0xb6c13b830b0d1e 0x16b41f685730d66))) (q (q (w 0x18c1c185e9000a 0x3e4607855e85db 0x2adc216865509ea 0x2ed430b8bb70806) (w 0x2f74326864906d6 0x1acc66e8cb105da 0x1411a85ad07da 0x59c0018ca715be)) (q (w 0xe0c2f485730ade 0x10aa06bc0d700c6 0x2e1465680f91362 0xb6c13b830b008e) (w 0xc653859d053e 0x59c56f856f0356 0xa7e00280630ae6 0x1acc325827b0c8d))))) (q (q (q (q (w 0x15bc65389ae85db 0x34c45e435f8ae6 0x32fc37588771176 0x25c1d7870706be) (w 0x15bc6538cdd0e2e 0x337425a82fd0ae6 0x17d432885d50bd2 0x59c0018adf0b3a)) (q (w 0xa7c00285730ade 0x85c3e240d380c6 0x1c5c66e83850902 0x2edc3494217994e) (w 0x193413b830b042e 0xbb430b829f01a6 0xfb435980d708ee 0x142ce80630b5a))) (q (q (w 0x15bc0b3800315be 0xb8c65d40d38ae6 0x1ff206bccb119d6 0x21fa10bc88d18b6) (w 0x316c198429f865e 0x21543ba8a4a85db 0xa7c176887d0aa6 0x337465880d7042e)) (q (w 0x1adc2b9856f194e 0x59c0018adf0ae6 0x357206bc0d30ade 0x1bba0b3cab7198e) (w 0x195c4fb836309ca 0x8d40028e1f02ce 0x1c4302416780c6 0x188425a8af30532)))) (q (q (q (w 0x2dd4330867907fa 0x18c11a86b309d6 0x167406980d702ce 0x35c0318975000a) (w 0x1a4a069c0d705a2 0x35e2f2818309c6 0x20e2069c0d30819 0x9ac2cd4167812e)) (q (w 0x34c00280630612 0x85e49180d28307 0x1c1c135c9930345 0x15ec3ba897b05fa) (w 0x8d41e485571346 0x60c10d82170596 0x1acc00283ed06e2 0x15bc03180d300a6))) (q (q (w 0x331210bc56f196a 0x28a430b895d07ae 0x38bc50581770486 0x31bc027875919ea) (w 0x33744b88295010e 0x7fc1c080c114ae 0x167410b8003183a 0x15cc35983090306)) (q (w 0x142d683ed0ade 0x60e069805300c6 0x13ec2a48c8d1625 0x157c1eb8d271696) (w 0x3046628cbf197a 0x21c66e85571986 0x14c13a89ad0486 0x18841fb841b0c16)))))) (q (q (q (q (q (w 0x13c0bb8991133a 0x15cc1f68c1d12e2 0xa54169824b0306 0xe740ff82350792) (w 0x18c06982f50d66 0x142ce856f0006 0x3da0bbc56f196a 0x10c0a784f5095a)) (q (w 0x29c02782bb082a 0x363416b8e510762 0x166c5b58b8301ae 0x15cc35983c902ee) (w 0x7fc60e823507da 0xc17a839d000a 0x29e03180d30ade 0x155c6b88a0515bd))) (q (q (w 0x1bbc349827b077a 0x269206bc39f046a 0x25ec17a8a81010e 0x15fc4b5877515be) (w 0x21f425a80d709f6 0x1fb40e6805305f6 0x7fe1bc896482ef 0x1fb40e6817711ee)) (q (w 0x21f447788f31aee 0x26cc411417780a6 0x24bc06b84fb0542 0x73435488a503fe) (w 0x24a43fe891b01fa 0x1acc0bb869b111a 0x14c0538183079a 0x16742b7806301a6)))) (q (q (q (w 0x32d410d8005081a 0x15bc65a40058ade 0x29e338892e80c7 0x2252069c7c30009) (w 0xd2438540d78d3a 0x1419e86610686 0x60e002834b02ef 0x85e26e84eb029d)) (q (w 0x85a10dcb4f0009 0xd0c002821b0692 0x2fe0c180bf000a 0x15bc05f821502ed) (w 0x141a580d30ae6 0x15bc10a8182817f 0x10320bbc0d30ae6 0x10416a8233052e))) (q (q (w 0x13ac2588217016a 0x19841a1834909ba 0xc00286b3067a 0x5040bb80bf0ade) (w 0x32c205ac0050696 0x18c4d1857b161e 0x34c38b85730a12 0x18e2b78557016a)) (q (w 0x12d45eb84dd151d 0x18e00280630ce2 0x32fc1228cc91489 0x2fe1df84b4816b) (w 0x1332031c063000a 0x18c002831d09d6 0x3b6a002c005169e 0x7ac2e14025804a))))) (q (q (q (q (w 0x18041ec860880c7 0x5de5dd8bc281a7 0x1fca0c1ca1d09b5 0x76c3e742158206) (w 0x5160a28813115a 0xc3a10bc52d0d25 0x120c39c421b898e 0x167459880d2853f)) (q (w 0x44c01481ba8543 0xbe463342bb837e 0x19c4599868a8597 0x44c052803a85a3) (w 0xbb616880d28077 0x1f2187c75f174d 0x200407681e51996 0x3b639c891480fb))) (q (q (w 0x39a2197c92d1a31 0xcf62bd857f08fa 0xd7e3ef837f1079 0x334a1c1c2f915fd) (w 0x3b6a1c2cea50926 0x96416c431f863e 0x352c24b84b8871f 0xea65af860f0a36)) (q (w 0x123c297856312a9 0x39ea1ebc049092e 0x32b439c43d9872a 0x1ce43e8441b85ca) (w 0xb9439c44358f82 0xa7c3e64447811a 0x15c45cb429f9292 0x11a65598eda88bb)))) (q (q (q (w 0xd160a883450295 0x201a236c6611db5 0x38cc44a815d02be 0xc6e18b831a82bf) (w 0x3b6a135c81b04d5 0x58447b447b8ca2 0xdcc455416191de 0x73c3e0447d8fda)) (q (w 0x73c3e6448590ee 0x161c220448f9156 0x136249804d018a 0x42440a80550341) (w 0x15604b813d0e0e 0x125623a85450cf9 0x126e41c81c51039 0x37a25cc9870979))) (q (q (w 0xf44026872d12be 0x1362b8836b04fe 0x130641e85070fbd 0x3492261ce7107a9) (w 0x21d2263c00b000a 0x295226ac03f08c2 0x146427944dd8b3a 0x2e62270c005095a)) (q (w 0x142088d6518d2 0x1ad2271c6290b3a 0x204a272c625000a 0xa9c37644e783ae) (w 0xa9e3c884810116 0x6aa274c6291a05 0x152451e41ab8ae2 0x13b64c88c2c89d7))))))) (q (q (q (q (q (q (w 0x106a27ac0051db5 0x22dc45988770906 0x1ce4413441b8f8a 0x14660e78483106e) (w 0x14863ea81cf1071 0x22da297c6050819 0x121441345218a42 0x31246b28402890b)) (q (w 0x14fe02086ba8a77 0x52a2a0ca810819 0x123c4184543897e 0xda413f8df08a93) (w 0xd9c53e85af06ce 0x72c41e455b80a6 0x122417445618ff6 0x12261c38be885d3))) (q (q (w 0x304a2a1c4c50a85 0x3944fc458d85c6 0xc9455f8e8501d2 0x30242b5859481cb) (w 0x7143bb40e98ade 0x96473741c59092 0x45c38e456b993e 0x11dc58d8cc28b43)) (q (w 0x2f444878ca48b63 0x17a45f886928b8b 0x145c2568b0a8b97 0x2c2a28bc00507f2) (w 0xf1400b45d9979a 0xc7474243c38786 0x18060438a808bd7 0x32e2304c5731a45)))) (q (q (q (w 0x1ae4482460f92f2 0xea2308c87f0fde 0x18ac4d343a9840a 0x27fc60f4615852a) (w 0x2b04296461785ca 0xb94414452d8b22 0x18d62988aae8c3b 0x13622edc5db0b25)) (q (w 0xd62323c40b0a02 0x141c6a9465386f2 0x196e1ca83648cb3 0x310a330c97b04d5) (w 0x18a4759460f8c1e 0x6ae02981aa8cd3 0x163c6ad84ad0bb1 0x18ac206466d8ade))) (q (q (w 0x1a564958eda8cf7 0x1c341db89c90889 0x20842064445858a 0x95c4a5469d973e) (w 0x13a62748eda8d47 0x1a9e1f683e9192d 0x1f32357c75f1aa9 0x187641888f30c3a)) (q (w 0x240447e8cc3088d 0x240235bc87f0f9e 0x23f443f87cf088e 0x184235cccc310da) (w 0x328447e89010bae 0x25ac36d4611920a 0x1fdc08188868d77 0x1b4e538887e8d93))))) (q (q (q (q (w 0x2b2a187c30f0e49 0x3b6a371c40b0902 0x23407646e59702 0x1ca2076c8870faa) (w 0x13e40de46fb81fa 0x16cc4b444f98ae6 0x1c2e3318eda8b67 0x1c2a053c0a71db5)) (q (w 0x232238ac4a30b32 0x1674706471b909a 0x1d1e2ce85ee8e3b 0x3b6a2b3c7890acd) (w 0x83429447598ee6 0x1d961848e1c8a53 0x1d123b9c08b0f65 0xbd41dc890f0c2a))) (q (q (w 0x33c476d42ef85de 0xcb619689128e8b 0x157c223c483088d 0x1a8465f83070eef) (w 0x103465e8edb166a 0xcb456f8cc5027a 0x15c417783b90776 0x2cd420642ef80a6)) (q (w 0x1e265fb8eda8eff 0x1712263c4c71db5 0x1cda2e2c8f11672 0x1cde66e885d0d36) (w 0x90c0cf894d0b79 0xc941b28bab01f2 0x3fc05987ec8f17 0xdac37886e7041e)))) (q (q (q (w 0x1cdc07285990f16 0x102c66e840d0d66 0x1b9a059c00511b2 0x83e43e881506ea) (w 0x83c059c0b30969 0x83e66e8cb1000a 0x1de411b834317b1 0x1e465528325052a)) (q (w 0x24dc25587410345 0xf44586872d0ec2 0x1e4443e881506ea 0x5541c5815902ae) (w 0x23bc47b840b041e 0x1a6c460884f11b2 0x32c400287370ca2 0x55e4488cdd081a))) (q (q (w 0x2ce34d80b311dd 0x2b7c2cc80e30605 0x175416d876d0b6e 0x1cb4349828f07a6) (w 0x13ec25a836b0f02 0x1b9c3f686eb126e 0x1cdc49d8b2113c6 0x21f42068cb10d66)) (q (w 0x23bc2058cdd102a 0xf2a0acc005027a 0xa3c3bc8d59123a 0xdac23e85311cf6) (w 0xc5c02a8c34841f 0xf443968a6b126e 0x5640aa838b041e 0x1cdc34d887d102a)))))) (q (q (q (q (q (w 0x55c66e840d1962 0x144a0abc891000a 0xf443b1837506e6 0x2542378007084a) (w 0x151425484a5011e 0x26fc39684db092a 0x1bac37689370eb6 0x574084885b13c6)) (q (w 0x208c47c888d1b6e 0x1cdc0ab886311aa 0x4f466e85771962 0x1e440af4007800a) (w 0x1c66e840d02aa 0x29b404386f0811f 0x1cdc14a8ae102af 0x394047840d0d66))) (q (q (w 0x5661b58005000e 0x56456f80970de1 0x3942cc878b06d6 0x36dc48d8cdd0e6e) (w 0x1c04780b311ce 0x12d2003c4b5000a 0x1c2ce800501ca 0x1904056408f881a)) (q (w 0x3bd4259856b07fa 0x9647428c791702 0x14359800b1a92 0x190467440b38b3a) (w 0xa5c531896d015a 0x2acc11983f907fa 0x36c411e83410642 0x368c126859d0d66)))) (q (q (q (w 0x6d20acc0050cd2 0x134415a415d851a 0x57e2ce86b31b62 0x1c1439d85e10d41) (w 0xb0a0dac59d000a 0x1bb4142870f081e 0x33cc04b80550dee 0x2cf456f859d000a)) (q (w 0x2efa02ac6b31b62 0x1a845c08d8b04de 0x1c1402a873b036a 0x1acc6d88005096a) (w 0x3374003808f0b3a 0x166588737081a 0xfb417682351939 0xa84543866f1a96))) (q (q (w 0x124c24b8c090d66 0x352c0388bb2800f 0x12341f4844f00ce 0xe6c33a8e7a80ab) (w 0x2d40bc8cbe80e3 0x1f440e788b2811f 0xf64047813c841f 0xfc656866f0baa)) (q (w 0x186456f8a3f0c92 0x1acc20680270516 0x1c423b85710ade 0xfe2c28d89043a) (w 0x1a34038c66f1db5 0x16146c4803f0c8a 0x230c57b8334807f 0x190c00780150032))))) (q (q (q (q (w 0x30243598a990bfe 0xac4350428d8b0a 0x1a4c14783a30543 0x1614604856f1536) (w 0xaa42974335807e 0x161460486b30736 0x127422b846104f6 0xfc1468335086e)) (q (w 0x9ec15883148717 0x2f1c1a586a0862b 0x15c473d8315154e 0xa342c28c090ade) (w 0xe2c19a827b007e 0xc5632b8b70851b 0xc5433183610ba5 0x10641ef810f1a8e))) (q (q (w 0x16142b786b316ba 0x99a18ac4370b12 0xc542f78b3f046a 0xa345de803f0cee) (w 0x10dc1ca83d90b12 0x2d645d042678b82 0xc5611b8341069a 0xcd654c863f0971)) (q (w 0xe5421b831504ce 0x162435985c107b2 0x99e01f85851812 0x161460486b30669) (w 0x2b7c656808e862b 0x54407781331a9a 0x17bc002828102a6 0x11dc2b886b314be)))) (q (q (q (w 0x380c2c4828d177a 0x161434983150baa 0xfc2b78267027a 0x11845c9840c811f) (w 0x1a4c18a849d08ae 0x16140478e03007e 0x53438081528267 0x2ffc0998677069a)) (q (w 0x161473d8e03011e 0x2aca047c03f0b12 0x4ce2b7868705ce 0x3b6c09982e71b15) (w 0x23c2b7803f0d66 0xb9e05a8b488267 0x106c21a80ed0a32 0xc0c56f8cad0e7e))) (q (q (w 0x15bc09e8571081a 0xd3634d88d6866b 0x11dc19a89cf1531 0x4cc1b585851812) (w 0x99c047839b0746 0x162401f828d177a 0x19bc4e78d4a807f 0x3b6c01f8c091cf6)) (q (w 0x1c206408f8b0a 0x23c1d0800500aa 0x15c401f8edb051e 0x161460485890b06) (w 0x2a1c38e80c8807f 0x24039866f156e 0x36ac63780670806 0x1234206800707d2)))))))) (q (q (q (q (q (q (q (w 0x162435984970926 0x1e01f85851812 0x362403789cb0749 0x2adc3508007007e) (w 0x1562c28c090ade 0x1545598a990e8d 0x5043468ab7086e 0x1562c28c090ade)) (q (w 0x15c41e083bb0009 0x1212047c4b500cf 0x1cfc0c2804d0e72 0x2b7c1428cad0836) (w 0x100c041897d17ee 0x13c0b7841d1abe 0x11dc00580190022 0x1413b85850b06))) (q (q (w 0x4f41388b810ae2 0x17fc51d404d8ade 0xecc1da8e850c0a 0x15bc3598dab18c6) (w 0xf2041c5890b06 0x5414c81711abe 0xf62c285830d66 0x153402680f50105)) (q (w 0xfc1e3803d162e 0x15c42c48a89000a 0x23c2b786a104ee 0x1543378687000e) (w 0x1c42026c5851812 0x37c6568185083e 0x1814505828515be 0x36ac026848b08c2)))) (q (q (q (w 0x4f42a683c7007a 0x9dc58b80051702 0x23c3508a8904e2 0x1acc02a866f0d0e) (w 0x162423b85710ade 0x1c01f85851812 0x1acc15f4007881a 0x1c76d403d8ade)) (q (w 0xfe0028eda800f 0xc52003c343000d 0x1614349869100e2 0x2a24150404d800e) (w 0x30242c4856f07ba 0x1c3488edb0ce2 0xf0425a40558b0a 0x30242b786a10107))) (q (q (w 0x161400386910ce2 0x15c476d8055000a 0x22c433860e811f 0x32fc2af8a0b0816) (w 0x115c2068cdd197a 0x17547018571093a 0x8d451d85e500aa 0x1a4c047813d009a)) (q (w 0x3262b78585000e 0x302435984b91a95 0x1c3488edb0cde 0x23c11a8a3b0b0a) (w 0x3241e3404d809a 0x1540478235009a 0x1c3488edb0ce2 0x72c3da40078b0a))))) (q (q (q (q (w 0x73c3ef404d8f72 0x2682026c04d03c2 0xda202ac59d0c7a 0x23e204814b17e6) (w 0x2ba4064c1091991 0x32fa06fc40b196e 0x1562488edb00aa 0x4f42af808b01be)) (q (w 0x11ca099c4770ade 0x1f4c0af418595d2 0x36aa133cedb197e 0x32fc133859d19e6) (w 0x12d40c284051db6 0x1c2af808b01be 0x4cc23b856f027a 0x10342b7813d0192))) (q (q (w 0x17c0e187568193 0x1d6c0d28be709b6 0x12dc3aa874f12f6 0x15454c840b196e) (w 0x23b4045813d08ee 0x1a5c40a887d1186 0x111c477405591f2 0x2a345058b9315be)) (q (w 0x15c4221805511e6 0x103476d813d075e 0x15bc2af80c910fa 0xef44084055896a) (w 0x2f9c0e1848f00bf 0x154238875512f6 0x11dc04580c910fa 0x157c2b7813d096a)))) (q (q (q (w 0x2a0a02ac57119ba 0x1d843d484d713be 0x3261bf8edb166e 0x8a44b080651549) (w 0x3cc0478119021e 0x16142c184911532 0x140038e5f0b12 0x16b4192857100a6)) (q (w 0x1542b784b501ca 0x2e6c6a38e6080cb 0x265a047c9f9021e 0x5bc0b88b471a8e) (w 0x140328d89011e 0x12d4003856f0ae2 0x1676d805500a6 0x167a032c0531961))) (q (q (w 0x156c47085d10b92 0x1c2b786b31542 0x23e02a8257096a 0x1f2c3ec80c90f69) (w 0x36dc0c240df8ade 0x39447380ff0b3a 0x3b6c206869b0e52 0x19425a80df0116)) (q (w 0x15bc23b800700aa 0x13c42840df800a 0x23c6c682d71a9a 0x2b7c16d88ef04ae) (w 0x287c607894f0816 0x141c1bf808b01fe 0x236447b87cd0fda 0x14032804d01be)))))) (q (q (q (q (q (w 0x1c2b8856f0d66 0x162b88cdd00aa 0x2bda027c57119b9 0x1424b86b3151a) (w 0x15bc09e4055881a 0x22e0b088d880cb 0x239c4978db71649 0x22e65f808b0d36)) (q (w 0x21c16d854115bd 0x36dc65b863b0bce 0x16a047c8e71b92 0x842eb84510a0a) (w 0x23ac460884f0816 0x23c34d88d911ee 0x24d43a9875f0f1e 0x167465f808b0f0a))) (q (q (w 0x12d465e86510bea 0x12dc2cc8edb081a 0x1542d683ed1a96 0x1c0028497009e) (w 0x1122002c56f08ee 0x1ba2003cb8f0ce6 0x283476d4021811a 0x15604682ea809f)) (q (w 0x3b6a02dc59d05a1 0xc8476d408f863a 0x4ce3388eda81bf 0x3b6a0b0c65f1db5) (w 0x167476d41858cba 0x70e4c88eda834b 0x3b6a133c6571db5 0x12b476d428d8caa)))) (q (q (q (w 0xa862588eda851f 0x3b6a15fc3291db5 0x1bbc76d42eb864e 0xc7655f8eda862b) (w 0x3b6a190cadd1db5 0x2e3c76d43259686 0xca64688eda864f 0x3b6a19ac95b1db5)) (q (w 0x217c76d436996de 0xe6e4308eda8717 0x3b6a1d9cbdb1db5 0x2f1476d43b59726) (w 0xf7e5ec8eda87b3 0x3b6a1f4cc1b1db5 0x1a2c76d4409988a 0x106e5bc8eda881f))) (q (q (w 0x3b6a20ecb911db5 0x37a476d441f9aca 0x10de6728eda884b 0x3b6a224c9a11db5) (w 0x37ec76d4451970a 0x121656b8eda88e7 0x3b6a245cc251db5 0x2f5c76d448d9cbe)) (q (w 0x124663c8eda891f 0x3b6a249ce851db5 0x359c76d44959042 0x12a645a8eda894b) (w 0x3b6a255c7051db5 0x100476d44ad9ba6 0x12c645c8eda8803 0x3b6a25bca951db5))))) (q (q (q (q (w 0x3bd476d44b99832 0xf6e1ed8eda89a3 0x3b6a26bc5cf1db5 0x1a8476d4505954a) (w 0x5060a08eda8a27 0x3b6a28cce8f1db5 0x1c6476d452f967a 0xe661cc8eda8ab7)) (q (w 0x3b6a18cc3191db5 0x114c76d456b969e 0x160e6838eda88a7 0x3b6a2c2cd811db5) (w 0xa7476d458993f2 0xc60188eda853b 0x3b6a2cecd7d1db5 0xb4476d407980f2))) (q (q (w 0x8f611e8eda85a3 0x3b6a186c30d1db5 0xbb476d436d86da 0x13962728eda85db) (w 0x3b6a271c4e31db5 0x137476d459f8bd6 0x14ee29d8eda89bb 0x3b6a276c4ed1db5)) (q (w 0x145c76d44e189c2 0x3960728eda8a2f 0x3b6a2e0cdbb1db5 0x19b476d45c98cd2) (w 0x17162e28eda8b9f 0x3b6a11fc23f1db5 0x56476d40b38166 0x57e0af8eda82b3)))) (q (q (q (w 0x3b6a0dac1b51db5 0x1c76d406780ce 0x16e02d8eda800f 0x25fa2e9cabd0f89) (w 0x16cc1b145e7854a 0xd1e11d8237068e 0x1ad22f5c57309ed 0x16422ffc67b0ae6)) (q (w 0x7ec28e8605804a 0xa5c33f460f8ae6 0x18f631580090146 0x18fe1958b6b0925) (w 0x1ca2321c20d0df5 0x2dcc0d3464583ca 0x194623f8ae2834f 0x195640d85031599))) (q (q (w 0x2fba32bc3bb185d 0x66421c80510172 0x18d429883a10b2a 0x307432b40518ae2) (w 0x6661a183a68173 0x2ec231ac2051cf9 0x69430a46578c2a 0x33340f387208cbb)) (q (w 0xa24361465f9002 0x332331c2350c4e 0x324a334c30500fe 0x2dcc424442f885e) (w 0x19b62b9860902d6 0x22b2273c1e509cd 0x139e39484e71b7e 0x1f3440881d50fd9))))))) (q (q (q (q (q (q (w 0x19c636c88328cdf 0x2dca339c3f90891 0x226c42946758ae6 0x2b42051c0a3014a) (w 0x15f21fdc3fb0b5e 0x241c3ed8da703ba 0xfc42f9871a83bb 0x96467c43f18d66)) (q (w 0x16be005800f001a 0xfea021c0430291 0x2941c743fb8b5a 0x2ae426a8402871f) (w 0x32a43e744d58a6a 0x2ae41828d408a6b 0xe2470f81428b5b 0x1bf20a1c3fb0726))) (q (q (w 0x281c0ba813103e6 0x7be2b881ee87f7 0x2ac233bc2a5050d 0x1a0a2a9c5530c1a) (w 0x74c45b460d93ce 0x1a2e3eb892e8cf7 0xcde3e783370af9 0x246c45e8bf90ff9)) (q (w 0x1a5e675868d911a 0xb321d4c32d0751 0xcb420142cd865a 0x1a86196895c8807) (w 0x2a6228dc32d0a35 0xcb458c46d9865a 0xc9e19683268dcf 0x4a00bc32d002d)))) (q (q (q (w 0xcb40064013865a 0x14561968514801b 0x2f02377c32d1775 0xcb41f446f1865a) (w 0x1bde1968d4a87d3 0x37f2380c32d1a3d 0xcb47524705865a 0x7f619681fc8e23)) (q (w 0x222238cc32d122d 0xcb42df471b865a 0x1c761968c3c8b7f 0x2ed22f8c32d0be1) (w 0xcb41204741865a 0x144e19685128483 0x203205dc32d0175 0xcb44d54747865a))) (q (q (w 0x14be196852e8ea7 0x2e1a3abc32d185d 0xcb41544763865a 0x1db61968bd08553) (w 0x5da3c2c32d12c5 0xcb41eb4177865a 0x85e196821687af 0x14ea1c2c32d0709)) (q (w 0xcb41e1453b865a 0x14b6196852c8787 0x14a23c5c32d1d3d 0xcb42e74529865a) (w 0x6d619681b48b9f 0x1a01ec32d0079 0xcb42e24007865a 0x1e3e1968ec48b8b))))) (q (q (q (q (w 0x18d205cc32d0171 0xcb42d74635865a 0xcb619684d48b5f 0x194a166c6230599) (w 0x1c144a544d58206 0x15d2329c23b0712 0x1ec60ce879189ea 0x1ece46a869b1181)) (q (w 0x1c6a3dac7351b2d 0x18dc305804f0522 0x69420e85d50bca 0x1ef627a8b348c6f) (w 0x10923e0c2f905ad 0x102423447cb95c2 0x147401285ce8fa7 0x1f660d2840c8faf))) (q (q (w 0x25ec1ea86a50345 0x18a464443d58e6a 0xf9c25e86a7063a 0x12f61f6800f07d6) (w 0xd042d980670655 0x113c0da8bde8657 0x11a41fc83fd07d2 0x1ad427a84930656)) (q (w 0xcd413a81a50c52 0x2c274825904b6 0xcac24942598012 0x115c5e584590b1e) (w 0xbb403886850806 0x18a412c840f0bc6 0x2c19a8275034a 0x966274825b001e)))) (q (q (q (w 0x18a40d28da11911 0xd0627a832b84b2 0x124424984d102b1 0x57a22bc4b9034a) (w 0x37c02d839b0f3e 0x1e409f80270592 0x14bc25c84570022 0x32241a0832b000a)) (q (w 0xcd413a81a50c52 0x66a03cc25909d2 0x3945ef813f0bfa 0x1cc66840df89ea) (w 0x442cf80d30eda 0x69431484f501be 0x1e412b833504ea 0x125203ccb3509d2))) (q (q (w 0x85c19340df98a6 0x116c2018b9906ba 0x195a0afc1a50c52 0x12441938b310b8a) (w 0x4424984b302be 0x10b42188411089e 0x116c29d84950806 0x1e41f381a50c52)) (q (w 0x18a419489a682bf 0x11220cdc1a502be 0x85e31082350be6 0xa3c22780090831) (w 0x1e4314845b092a 0x9660d2815f07f2 0x32ac3ca84e50831 0x1e4314845b009e)))))) (q (q (q (q (q (w 0x1c0d2815f07f2 0x1242147c19b04b2 0x37042f983610cae 0x85c11a84f509e6) (w 0x14ec027828f0c42 0x1e41f3862908b6 0x6940af839b07f2 0x125456482590336)) (q (w 0x57e0d2862908b6 0x11220cdc4df1ad1 0x6141938b1b0d0a 0x61603c81a50336) (w 0xe401b86871add 0x1124033870b0016 0x144c2348d690832 0xb445988b1b0b1e))) (q (q (w 0x61403c81a50c52 0x10541508232806f 0xc9c19f8d69086e 0x2b43ac83f7006e) (w 0xf9c0d2862915ee 0x57c1da807300f2 0x1cc1fe80ac80e7 0x2f7a039c1a50c52)) (q (w 0xe432081b505ae 0x10642248009193e 0x1e4314858f09ea 0x17f41fe841b07f2) (w 0x10241c5815f00e6 0x1435a4039834a 0x163a01cc6290072 0xdc1938d6909ea)))) (q (q (q (w 0x100c2328461030a 0xe4039807907ce 0x394008829a806f 0xb242d98bb10926) (w 0x106c380846904de 0xfdc5cc84310822 0x1e41f381a50c52 0x57c03982af0bfa)) (q (w 0x1f0201bc0370072 0x2c6a01cc62d049a 0x15bc1d440738dee 0x320afc3f300f3) (w 0x233c4e841859b0e 0x5be0b8816f075e 0x157c07c8c0f1961 0x30c1b5850d15be))) (q (q (w 0x93c4b8827704fa 0x5bc006803108e6 0x63c1df83c119ba 0x14c0b6840d0312) (w 0x72c1b9807682df 0xa44382822480ef 0x4d400e41718532 0x1f6c10c82e10756)) (q (w 0x6fc02988bd1222 0x763d989071046 0xb1c16d807507b9 0x275203ac24512fe) (w 0x98a090c1270242 0x9020c4c97d12e2 0xa544b88a6d187e 0xb5412f418f8c56))))) (q (q (q (q (w 0x2141598235055a 0x66e11a82ce810b 0x166c1b4817118e9 0xe4c4a583651406) (w 0x3b7426b818501ca 0x230c11a823709ea 0x6d455d8830836b 0x3b741b688ab15be)) (q (w 0x6d620684b500a6 0x128c49a81630e15 0x23a468c832f0ed2 0x236441885710816) (w 0x19843f6416389ea 0x15d426c85310ec2 0x67427d88d90816 0x390c02b812e842f))) (q (q (w 0x1c9c5908be706b6 0x85a097c7b312f6 0x103427a8163102a 0x1a4c27d8243096a) (w 0x86613881b504ea 0x33cc6ea861512dd 0x1acc47782191ab2 0x103425a8631046a)) (q (w 0x86613882750d1e 0x197401b841f17a5 0x1a4c34780710432 0x18c427a827504e2) (w 0x1b9210cc40d096a 0xc1c14f42418bca 0xa0c16d89db1962 0x29143f6843d0206)))) (q (q (q (w 0x236456f800317a6 0x1f32127c87d11de 0xbd417b88ab05d2 0x23a4127829505a6) (w 0x93e47c84f50d66 0x14c441886fb042d 0x93a10bc87d0ae2 0x6d4347821700e2)) (q (w 0x90447784b509ea 0x350a10bc40d0432 0x291464d424f8d66 0x93c56f825990fa) (w 0x22ac43e87ed0206 0x97e1cf83930746 0x90412f82170d25 0x236425a840d0432))) (q (q (w 0x1acc502421789ea 0x4bc0498be684c7 0x2044667877512f6 0x1f3462e83bd1062) (w 0x140c12c818b1156 0x23a400187ed0206 0x21f41d784f511b2 0x68a12ccadf148a)) (q (w 0x25c1f78815129a 0x23e412c85711062 0x175413d826315be 0x97c0da821710fa) (w 0x103410c824111de 0x6d627a88d9096a 0x1acc00286f10b95 0x285432642178bd2))))))))) (q (q (q (q (q (q (q (q (w 0x276c39282db1372 0x291423e810306b2 0x140c45586b310fa 0x114406b42198fda) (w 0x8641c988f917ba 0x17a427a88d9046a 0x1acc0da88f306e2 0x2cc206bc86b1186)) (q (w 0x1acc0d282199772 0x35a12cc5e909ea 0x103206bc8e90006 0x6d447980d7042e) (w 0x96420640d79186 0x35e0da88f301ae 0x140c2bf8e650ee9 0x23a454287ed08fa))) (q (q (w 0x21f423b800508c2 0xbe458482cb0c92 0xdc42f488ab01ae 0x230c35981b511e6) (w 0x1d0206bc4f511b2 0x322c641821d0a56 0x23a446186b306e2 0x118c24c41b5800a)) (q (w 0x28417b80490186 0x193c70189471906 0x1447481bf0746 0x15c441841b5836a) (w 0x1fb464581cb11d2 0x17b438e421d9156 0xfc29886930b2e 0x32a12cc3a30ae2)))) (q (q (q (w 0x320c17b80490142 0x6d412c88e9128e 0x6fc4618d73043a 0x2a2412c41b581ae) (w 0x97e00180050a62 0x121c0f1857111d1 0xe7c1ee83070f9a 0x6d412f87ed043a)) (q (w 0x35e46180d7037e 0x10bc35c89230d3d 0x14c09e86b317a6 0x78e4918538836b) (w 0x1a3c03881b50ae2 0xc1c6b9826f04f6 0xe7c6888a8907ba 0x20aa0dac4f5037e))) (q (q (w 0x1343f387c50392 0x32bc0e58cdc809b 0x1ca4147c57104eb 0xcc03d80ae8537) (w 0x17b422080cb019a 0x1c42b2871d155a 0x142b88ab70b2e 0x6d414d80d68067)) (q (w 0xb40f28cae80f7 0x6d403d872901ae 0x20b466d87e880f7 0x6d6131840c815f) (w 0xc16b80a30ae9 0x73c00d429b8d66 0x3c00a88a7019a 0x165c12c8cdd032e))))) (q (q (q (q (w 0x36c14d8571000a 0x9ec0a98bad02a2 0xc5434980710502 0x8dc27a8ab71512) (w 0x1ec1d181bf046a 0x12e40718d1681b7 0x118c377849907da 0x28444080cb0186)) (q (w 0x1e4429986b30092 0x36c29881bf0006 0x79c3e440cb80f6 0x56a0a9c8c5114e) (w 0xc0df80a30366 0x321414b863e8147 0x29bc4b3824b13ae 0x8dc27a86b305ae))) (q (q (w 0x8dc1e3415b846a 0x28c13981b5046a 0x5140a98b0902b6 0x35cc3c883a30196) (w 0x36c29881bf0006 0x45402340cb80f6 0x105c01d822e808f 0x11c20684a50c7a)) (q (w 0x5140a980a312ce 0x32c13782f704f2 0x14c40018d730f22 0x1ec1d180db0a66) (w 0x13b203dc4f5037e 0x1a9c0c480a38362 0x14cc20b803b096a 0x9ec02385a50d26)))) (q (q (q (w 0xe8c27a826f04f2 0x88a01dc003094a 0xa5405281b10f12 0x11e3538a8104c6) (w 0xec252863d096a 0x9243b3403b8006 0x10341d180030076 0xd3412c403b8f22)) (q (w 0x9ec70d803f0402 0x15c400285310d26 0xee06b83a30076 0x32e07c83670a99) (w 0xe4c1288b650ba1 0x64a06dc5e50d66 0x3b746ac80f502fe 0x8dc359836305d6))) (q (q (w 0xfc20680370076 0x161c347826f0ae2 0x9ec34985270b02 0xbdc56f40f584ee) (w 0x3d434d86bd0d1a 0x9ec065869309f6 0x35c16d826f04ee 0xdc27a803b00f6)) (q (w 0xca065c571081a 0x157c23a82050c02 0x136c3b984fb0a8a 0x1bb43ad89bf09b2) (w 0x85c1358cbd0dd6 0x235c4738db701fe 0x1a6c3948cdd197e 0xec03d80d7096a)))))) (q (q (q (q (q (w 0xfc206803709ea 0x2232019c0cb0ae2 0x32fc2af8cbd088e 0xc5413140cb8d36) (w 0x35cc10385870792 0xe7c11a823705ea 0x2b7c2ac80ca81eb 0xe7c2e6813d01ea)) (q (w 0x103401b803300a6 0x35c27a86b3000a 0xdc41fa85368067 0x1acc184854b146a) (w 0xef4354856681eb 0x27ca0a9c0530422 0x330c34d85571b6e 0x4f40a981ed0d72))) (q (q (w 0x56e15e805309ea 0x157a0bfc6810f21 0x56c36486b90316 0x132434785d502fe) (w 0xf7409e807b01ae 0x14ec02984fb073e 0x1acc11a8621130e 0xcc07a82bd0f2e)) (q (w 0x32a0bfc4f50076 0x8e20c4c0530d02 0x15340ad890d010a 0x99460580090312) (w 0x14dc21d843d0506 0x18844c3853b02fe 0x8d435984fb0f2e 0x14c09e807b01ae)))) (q (q (q (w 0x13d401d803301ea 0x2161cf83dd057a 0x1a6c3948555120d 0x62e3408cdd02ff) (w 0xb9435c85571801 0x54c235853503da 0x1ec06b818b02b6 0xaf4029813d073e)) (q (w 0x13d401d803301ea 0x54c0c4854c82a7 0x21472986930baa 0x4f41cf80d707ba) (w 0xec01980f500a6 0x904065408589ea 0x35c042826f060e 0xcc07a8053027a))) (q (q (w 0x1e42042c4f50076 0x8d411b83c903da 0x2140198adf1ae6 0x25c40d687908197) (w 0x21456f8d730196 0x1a5a042c40d0066 0x1a6c394888d0206 0x35c25a824f15be)) (q (w 0x14ec042813d00f6 0xcc3cb86890282 0x2232065c4f50076 0x1a6c39480b5180e) (w 0x17ec67a8adf01eb 0x103c29d80cb0c92 0xcc3cb80d70d66 0xdac27a813d0076))))) (q (q (q (q (w 0x50413b827104fe 0x1f4a065c17b0d12 0x32c206415389ea 0x1ff45c488bc8197) (w 0xec06b869b120e 0x1cb41b580850066 0x1a6c06b40cb8196 0x1e5c29d840c82b7)) (q (w 0xcc0ad88d709ea 0x7c65e417b8076 0x1b8c583855f08fe 0x40c0bd891b1b6e) (w 0x241c46b87fd117a 0x4f40658cc902b6 0xec03d80d709ea 0x7e27d80850066))) (q (q (w 0x32e19785450ca1 0x2f741c184510969 0x36dc06589290bd2 0x1ec06b82350d66) (w 0x241c00f839309f6 0x239c48d88d70066 0x24cc2cd407b89ea 0x32e0728edd0952)) (q (w 0x7c27a80db00f5 0xda427a80ca803f 0x35c34d801e80f7 0x32e4a584b4803f) (w 0x7c11a8393062a 0x172c230871e81b7 0x9046db415b8d66 0x11dc30f8271160e)))) (q (q (q (w 0x17a42e5815b0d26 0x1c411a84f50d66 0x1acc2e5871f156e 0x56e55b807109ea) (w 0x2c1c6db81a51661 0x10340ad892908fe 0x241c3fe88bd111a 0x36c27a813d0d66)) (q (w 0xec0198085003e 0x196200fc0d70d36 0x24bc3fe8db7019e 0x15442a7879a8077) (w 0x69421b40858f66 0x33f4013801f0076 0x1aa420683bf0386 0x23e40f2847b096a))) (q (q (w 0x15c43fe88e7120e 0xaf446b8c0d0ae6 0x22340b480110016 0x1dfc59186968023) (w 0xf341a7840d026a 0xee473810303ca 0x36dc07a89dd1aa9 0x56e1a788f9026a)) (q (w 0x694473831b0925 0x443bc4169881a 0x12ac0b484dd057e 0x103425a815b034a) (w 0x15dc473817f107e 0xf341a788f9026a 0x4601d837303ca 0x27946aa8b351b6d))))))) (q (q (q (q (q (q (w 0x208c0ec857b0ed2 0x12d420683bd1a66 0x24bc5d184368077 0xa4422d840282d3) (w 0x2ec401380710bc6 0x694359801f081e 0x1c9420286ae804f 0x9c497816919aa)) (q (w 0x11ec46b81a50956 0x40c1a7840d096a 0x22f401d86b3057a 0x4d447388a90022) (w 0x1664499813e82f7 0xd6c52e8285062e 0x1b3c393897300ea 0x35541b587610eba))) (q (q (w 0x246c6db80b502b6 0x4445e803b02f6 0x5fc41f840d1152 0x12d447c81350aee) (w 0x464738103069e 0x180c0338873120e 0x12ac0b4801f10ca 0x40c20684b508f6)) (q (w 0x294051403b91ce 0x16f4121897d00eb 0x36dc6aa875d12e6 0x4441f8adf0c7a) (w 0x23e447388d70aaa 0x246c1a7840d096a 0xdcc0e583d48147 0x208c12183bd117a)))) (q (q (q (w 0x25ec4b9858b0b7a 0x12d447c87610eba 0xbc45b6413f8d66 0x7c432830305e6) (w 0x151c2a2892f091e 0x4fc26d86590946 0x12d423d88f9026a 0x246c081834f081a)) (q (w 0x25ec24f413f9b6e 0xb6c3c388bd07ba 0x25c52e807706d6 0x21cc05a80f50846) (w 0x241c2b8883f027e 0x4d401d85990146 0x239c081834f11f2 0x297443940779236))) (q (q (w 0x15c44b9883f027e 0x246c03b89070e46 0x10342cc81a50146 0x144a03bc4f511ce) (w 0x12ac359860301c6 0x2b9c27e40a389ea 0x15c401b883f1b6e 0x28c4398011120e)) (q (w 0xec39286cd0ebe 0x13d4473810300ee 0x4620684b511f2 0x2ba423a854509d5) (w 0x34cc0ee403b812e 0x146a03bc8230aee 0x157c5d280e39582 0x75c0ea8907117a))))) (q (q (q (q (w 0x235c411866703b2 0x48404c855e827f 0x22f40db81b903c2 0x12d40df83bd02da) (w 0x241c1d4855e82b7 0x20fc0b4c1cd0392 0x235c012813f02b6 0xb6c1e788bc827f)) (q (w 0xa5449482d30ec6 0x90c56f8dc90c56 0x1e8426a80f50d06 0x1d844f287350e4e) (w 0x239c6db85070cb2 0x12d42068011027e 0xde409a834f11f2 0x199a07ac1bf125e))) (q (q (w 0x56e46b883f02d2 0x2c8c43282ef1a89 0x6fc1dd80f50772 0xdc25a8011027e) (w 0xe1407a4169881a 0x78441180f58abe 0xdc0b488bd03ae 0x4420681bf11ae)) (q (w 0x208c1de88bc82d3 0x5a448381d903ca 0xdc07a4169896a 0x20fc333817f0392) (w 0x4409f88e702d2 0x235c0df88f9081a 0x5ac4ea40f5826a 0x1032031c8a300c6)))) (q (q (q (w 0x29340b04169806e 0x90c20681a50dca 0x25441ab8359062e 0x2d9c1f4417b9392) (w 0x12d4148871b083a 0x13a4129800909c6 0x28245ce853b08b6 0x13d420a8629034a)) (q (w 0x23e04784cc8313 0x37da0c2c6530309 0xa54158851315c2 0x1034051863d008e) (w 0x1a6c4978573003e 0x4f428084fb096a 0x11e2da847b0ae6 0x19ca053c69b014d))) (q (q (w 0x29c0b0846902b2 0x2cc680824d047a 0x234c35981a50146 0x24842b9813d0a02) (w 0x15cc09e85011232 0x5742df40a7808e 0x7c0d2805b0406 0x16fc15883028167)) (q (w 0x2cc3f984ff02b3 0x11c053801f081a 0x4f427d850308f6 0x7c0ac40478ae6) (w 0x293c0c140a78166 0x1754081833b0b6e 0x143c3f785990d22 0x21fc27f82d10266)))))) (q (q (q (q (q (w 0x7c2b9813d0ae2 0x2cc47e840b014e 0x10342b9813d0ae2 0x15cc34d868a814f) (w 0x11c27d80a70ae2 0x129c00f404788f6 0x1c942ea875f0a1e 0x328420583590f06)) (q (w 0x40c456837311fa 0x4f42b8887f0fde 0x18dc12e40a78ae6 0x5662ee8901096a) (w 0x1cd44c0869b01e9 0xb8c0ac83730f32 0x7c28785dd1202 0x22b43f780a708f6))) (q (q (w 0x239456f84fb10fe 0x15cc2b88047181a 0x4f42818728814f 0x11c60680a70ae6) (w 0x2cc158819a808f 0x35c356840d0d66 0x1fb4001847b09fe 0x23a4280850311ee)) (q (w 0x15c42b9813d008e 0xf04289404789f6 0x35e27a83bf014f 0x2c840438155031d) (w 0x1054274415997ce 0x5320aec189006a 0x147c1008d8504fa 0x6944d340ef81de)))) (q (q (q (w 0x17020b0c2990c52 0x91c2bd418384ae 0x626480846b1306 0x2f9a0c5c24509a9) (w 0x1ad20c7ced11272 0x1bdc24e4193853a 0x16545518e0300e2 0x83429883a11d5e)) (q (w 0x7263d986c4836b 0xf8a0eec7b308a9 0x1ecc28541ed8f66 0x80e3d9833c8403) (w 0x1812103c16f0a09 0x67406c42118a3e 0xfe2b8803e81b3 0x255a06cc0d90ce1))) (q (q (w 0x9468742178c26 0x8f63c7878a8473 0xfea0e6c1cd0ca9 0x18ac0cd424180a6) (w 0x2ce23d80b28337 0x166a123c0531689 0x7ec02842498702 0x92e313828a80a3)) (q (w 0xc04432878517d1 0x10404080c3060e 0x7440e987db117a 0x20fc0df89070e86) (w 0x93c28f8aa2849f 0x235c4ea898b0806 0x56c3fe84e1037e 0x31641e1424f89ea))))) (q (q (q (q (w 0x7440e987db117a 0x13cc28f89070e86 0x6fc12782538542 0x13d40ad87fd107e) (w 0x20fc0df8252849f 0x94e27a815b0ffa 0x241c3a181d30f55 0x94c4ea8c7b0a3e)) (q (w 0x56c3fe88f9049e 0x3132127c83f09ea 0xc941c4825393d6 0xe4c432425987b2) (w 0x122c12f838484c7 0x5c41e083bf10ca 0x252c1b28a330ab6 0x97e1038edd11ae))) (q (q (w 0xe1c1c882ab10c9 0x241c10387db04be 0x74c39b81cf0ffa 0x22f40ce81bf0396) (w 0xfc35a425f80a6 0x14c12d85c712c2 0x96e45285890a1a 0x24a449a8dc90b71)) (q (w 0xac41e88d0b0e5a 0x16641b58053117a 0x99648d84250b36 0x994135c34310c9) (w 0x90c212825f04b6 0x96e452850d04e2 0x6840438a8118f9 0xf44396893704cb)))) (q (q (q (w 0x22f41a188650562 0x1434138836b00a6 0x9be452858902aa 0x303462f801d0375) (w 0x5b41b5805314fa 0x275412a8adf0062 0x3b74499858902e6 0x9bc41f826b0a1a)) (q (w 0x15dc452850d04e2 0x36dc07c803a803b 0x1e4447388f904b6 0x2aec4948b2309ea) (w 0x69402988bd1dba 0x6744528425081a 0x1f2c0aa815684b7 0x2b7c3158295185a))) (q (q (w 0x3b74029819d04b6 0x55e206836b114a 0x24a40fc87491691 0xc45918adf0376) (w 0x241c4ea857104aa 0x162400e824302e6 0x20fc4998a490a1a 0x3b74212840d02ae)) (q (w 0xdac02988bd114a 0x7e462a8906803b 0x30e06380c308ee 0x1f6c170808d141d) (w 0x2b7c02582430186 0xc40928a810a1a 0x3b74499817313aa 0x81c2828053117a)))))))) (q (q (q (q (q (q (w 0x12c132883e8097 0x1cb439989371372 0xac40aa83d1009e 0x22f414885050572) (w 0x2f2025c2b700a6 0x14c45e83df06d6 0x13c20640bd95be 0xae43bc8155017a)) (q (w 0x8ec11a83c10556 0x1e42027c0531dba 0xefc25686b5007e 0x252c12888650696) (w 0x98a05ecedd00a6 0x81a061c01d0686 0x3e411b83cb10d2 0xd9405e824304c2))) (q (q (w 0x13c061894b08e6 0x2b7c0ce80531dba 0xb6c2a0404f875e 0x1a449b872d07a6) (w 0x3840aa89d5033e 0xd9407c855b0a0a 0x14c45e8edd08e6 0x12c206404f809e)) (q (w 0x741c4839310ca 0x13e1d7804f06d6 0x155c2298c37125d 0x45406b8cfd0ffa) (w 0xd9403d8251035e 0x14c45e8edd1296 0x15c448384f501ca 0x6bc0c0850c817b)))) (q (q (q (w 0x33f4025817502e6 0x2f41b5801d1c3e 0x3b741d784f501ca 0x13da061c04f107e) (w 0x167424280e50d12 0x5d40b989d50302 0x13c41f850d0b12 0xe24432804b0186)) (q (w 0xdac1d7801d0726 0xf040ba87788097 0x14c08f812513aa 0xe4c432804b1dba) (w 0x20fc1d7801d0712 0xc6435a401d809e 0x33ac3ed80630ef2 0xa4c56f870914f2))) (q (q (w 0x27540ba83b7050a 0xda44a584730486 0x13c41f80c3003a 0x7602988bd1dba) (w 0x11cc05e89fd13a9 0x20fc0df8edd06d2 0x241a025c01d04be 0x1de43fe8c5103ca)) (q (w 0xd0c630806b022a 0x3b7446b83b70b12 0x97c41f8053117a 0x241a025c04b003a) (w 0xc409287fd1a2a 0x208c4ea81d703be 0x12c0b6817502e6 0x22f400e825f107e))))) (q (q (q (q (w 0xeec432401d80a6 0x6ec1dc8c0d0c9e 0x22a4371404b83e6 0x239c3fe810311ce) (w 0xb6c39c86f8809f 0x15fc3458bbd0772 0x239c65b8a110ed2 0x18e029888d0aee)) (q (w 0x275c12086b30cfd 0x12c56f811313aa 0x18c043808d1a76 0x235c029888d009e) (w 0x15145f2404b9236 0x23e42bf8ae30ed2 0x5d44ea4047808e 0x34ec56f81b919ce))) (q (q (w 0x1bf2031c087011a 0x27d467389d502ea 0x2f44e38ade817b 0x12c45e804700c6) (w 0x246c027834f11ce 0x18e04689c68097 0x12c45286a911f1 0x239c20585b50902)) (q (w 0x11c6c880ea8097 0x18c56f840b069e 0x11bc24081f3117a 0x1204027804b0816) (w 0x1da403b404791ce 0x7a405880471422 0xa9a023c04f0096 0x239c023883f0212)))) (q (q (q (w 0x11c00e888c808f 0x7425a4047896a 0xfe46a3846c8097 0x9dc15485f1068e) (w 0x13e002805314ee 0x34dc026869b0c39 0x17ec0c2804f0c96 0xfc10382850522)) (q (w 0x744a58edd01ca 0xd40178119081a 0x2c02980f90056 0x15bc00285710d66) (w 0x760b482bd096a 0x14c2c4816f007d 0x25f200ec01d096a 0x2b7c12a840d0062))) (q (q (w 0x1fda00ec4b5003a 0x74c0e5890103fa 0x20e4466849b0a42 0x74441c402b916e) (w 0x19ec41c402f8faa 0x20fc0e988bc806b 0x18e48780d2809f 0x2824597851f0259)) (q (w 0x8a41d8870a80ef 0x2f6422822507d6 0x30e2058503143d 0xd1203bc4f500ed) (w 0x10da063c11b0082 0x1a6c02f40d39a6a 0x76427a813f096a 0x13d40d340e18e52)))))) (q (q (q (q (w 0x38466640eb8c12 0x2a74429411f877a 0x13d41d78c911a26 0x1f3c66681258cea) (w 0x6fc08f881303aa 0x2142070c0e10e52 0x12d433a8c91119e 0x5d425a413f837e)) (q (w 0x38409f8aab02af 0x4fe122881e81c3 0x5be3ed81d51045 0xef40b7869b0cdd) (w 0x38639480e1096a 0x5be00a80250a29 0x1e4007801900ed 0x660708053023e))) (q (q (w 0x1de31481a51761 0x38e27a80e30b21 0x33740e0889102b5 0x38439484f50032) (w 0x56c34d84868033 0x13d439480e10032 0x38627a82108033 0x2c0a08fc1bf0032)) (q (w 0x71c47d415b8236 0x203c082c105106a 0x248c08f8019073a 0x20d20cec77b030b) (w 0x6140ce81bf15f6 0x67608f8ccc830b 0x263a0d3cc1d0209 0x614491819d038e)))) (q (q (q (w 0x6141dd81a6830b 0x61608f89230032 0x263c66681c70855 0x6141dc811f1246) (w 0x1e14021800c830b 0x248c06040438236 0x47e08f81850183 0x116291811b0089)) (q (w 0x5c62b839d1a71 0x8bc5a9401781ba 0x5e034801713aa 0x3761148227086d) (w 0x2c1e283bb02f9 0x13d44da85a100d2 0x5f444e804282fb 0x138427a85a10016))) (w 0x5c4da4043822e 0x13d408b8a090b42 0x6fc00c811f0086 0x2f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123160269013145),(2,15101321425),(3,1117021915708014773),(6,98967590600839),(8,122603868446745),(9,98967590600843),(11,968380034837741601),(12,118210453241889),(13,657604719695413264),(14,123710024900743),(15,136904164319346),(16,8486322008206566809615),(17,12987052816778924843040),(18,1810647),(19,41376988307058067609148798732426657906),(21,8855437060061581410337),(22,15033172059),(23,8855148803294063501345),(24,102816619290759),(25,1121520017240039538),(26,8855301933377975492641),(27,15772475617),(28,1085494515534733454),(29,3357699273068780970006),(30,8523409194577598709928),(31,123710024974492),(33,64986884058234674555854983),(34,7933005263191407755399),(35,7895764966532840685585),(37,1499260),(38,864778000075456545),(39,864777998196023329),(40,75263934301245466616209552),(41,1581239),(42,79173226192911),(45,136904970133685),(46,128649974784093),(47,106115422175260),(48,16108044400),(49,8781708636060934045864),(50,15101321302),(51,123710024933549),(55,1121528814138482861),(56,16712114389),(57,75263934296753965173850257),(58,581899223236751214726641475722),(59,8671014676762847461544),(60,1013428126678753425),(61,8486506679439984091295),(62,1008911882130751521),(65,1417373),(66,2515308503280075556285756197109812),(69,13208985775941826256994),(71,12282405014),(81,1058470172212813999),(83,963873136675455133),(85,15771984011),(86,1071986469458690252),(87,878307491057958945),(89,9187537021628348489887),(90,126456051392551),(91,616566683046265496742223143065),(92,7121285472454094037137),(93,6899893026069574566044),(94,94018043199622),(95,1482909),(96,1008912430007451681),(97,31133418915257762749554702),(99,65289927174381174294454407),(100,56524034120298279643373593),(101,12349530278),(103,6957173539756478022558477596229657),(104,7158165463548002771082),(105,1117025214779523250),(106,34155991687194967395319825),(107,122608097231005),(108,1008893188419813409),(109,1121518915044057202),(110,9150458857853493002374),(111,8781708652006939639946),(112,123709487841433),(113,68010194889095908745805969),(114,124259176767671),(116,75263934278739563174346897),(117,67707778719034290981707872),(118,4868347812305910135883642096189487),(119,68010010214469245141696659),(122,68173412179993),(130,67706487500997274711064609),(133,614090803558139192279955792038),(142,16926990828142991851642905),(143,118210453291041),(144,968361341193633916),(145,8486502191233452327059),(146,67707778840632030810742880),(149,864778000343892001),(151,71946777681972486200700469567958466566),(152,963870386017198219),(153,16712114357),(157,13023869747030877724719),(158,1753174),(159,72544035327700243075948583),(160,1999043),(161,75264413961638925955424428),(162,1008911880117420065),(169,134155587018969),(171,10671579275),(172,708172733763010338040922243103),(173,64986551926765506207555719),(174,129208120172679),(175,1013428127416950929),(176,1080993118688862347),(177,4523418082424262938682907003453470),(178,864776896872423488),(179,1080950779504091151),(180,1892577),(181,999886538987937931),(183,1085491219684130955),(184,581890458266291085233161035922),(187,9187523495984113393817),(188,3837386685927330725902),(189,15533198908101577072662),(191,1008889885522321439),(192,8634098644228005576842),(193,1040432130981879955),(195,31133049921837739807072278),(196,106394327572166722704310384),(197,93696215596118192817561625),(198,4564091871487704361947860422541448),(199,36573216069575572493426702),(200,968361341327909006),(201,122058341539987),(202,9150593972440189042721),(204,1116998273120780456),(205,8671005642625155195053),(210,15772475619),(213,1004403332888395823),(218,75264487721598021679980697),(225,873801144060690566),(226,58034195383254618657267743),(228,1841990940500246534),(230,3579060207450853728281),(238,37480722275694266527842348),(241,869281599702827041),(246,34456525915544701768908806),(247,1013412731167154326),(255,36574175471427282517884953),(256,15052993577442018426905),(257,123323420671525002857349152),(259,102816619511965),(260,1499315),(263,8486367044206531452959),(265,136355885293748),(266,8486186877130685997079),(267,7084391982655930638369),(268,75264413966151874183348393),(269,9187559539076595622088),(270,1004408280221171745),(273,873790146729820294),(274,873792345753075846),(276,124804368777350),(277,549710667370013839715072196760),(278,130845172359183),(279,873791246241448070),(280,873793445264703622),(281,873797843311214726),(284,14832787602),(286,75264524615086169098813597),(287,100617461899414),(291,74960558977053760920043654),(292,596756620546007360221388079279),(293,132506923163821),(295,7932811602908865855521),(297,977398781045047479),(300,136903560454325),(302,15705309280),(307,16443531443),(308,299615645461810701747874029590),(310,31131906138136776894832665),(314,864777995980906521),(323,10994736881380184383498),(326,16443531475),(327,8302039241445425291289),(336,14430134419),(346,8855509141299683492012),(349,8191070525189627371553),(358,1085496717980836020),(371,569507428365324317504663977998),(374,9187550534626455404712),(381,819738701105192983),(382,100065758928919),(383,1085463728873529489),(390,124259243876499),(391,1400676114867347478),(392,1080969475833340078),(393,72542670448848202592682128),(394,1121515066820493479),(396,132507191697589),(398,124258908332215),(399,12550840499),(400,136354610184402),(401,15772000427),(402,136903292018869),(406,596756922666754781139208569008),(408,10201571352),(411,12987516713378261499920),(418,7969808679346279465096),(424,59),(425,1004398935513636999),(426,69520577260741613749321862),(431,9150296712868308394014),(446,299598113971246824985544826902),(450,75263934305749616066535569),(454,299615645461855742691950067744),(455,8781690606818346393735),(460,136904768495797),(461,15168348338),(473,1121525515335426249),(491,40047821143637916843475630610585952401),(492,136903694672053),(493,70729318626425204192133254),(495,8486344548204064129192),(496,614086269754220192650973413528),(498,194621209395299),(504,9150666047079140622438),(511,9150670557278187004109),(512,9187559539076864073941),(513,116561924391106),(515,8597191663976556691608),(518,234),(519,1121530463406276790),(526,136904365793461),(528,4612122915974116999197),(530,1117016964952694967),(537,126457192980614),(538,4665404862538723675837768451358734),(539,136354609922226),(546,3793231542041892811781556156940302),(547,4169428079252425007121),(548,1058473471284789448),(549,1008911880251637793),(551,13691871370),(557,1071985919098724522),(558,1013430876934234265),(559,4169256920474808737814),(566,16376283314),(573,115),(574,864774697379110967),(578,134155586724023),(580,55315034689386229911437448),(581,9150639005689429024937),(582,2031811),(583,136903292051637),(585,124259176693906),(592,8855256894083166642233),(597,1851573),(600,968376736504078475),(602,186),(603,127243907094936548807204902),(606,15503745211),(608,9150296712869919252510),(609,309519165554777856006695551008),(611,126458266828947),(615,995394484165582994),(616,1121525513992978611),(618,11437526309087280939033),(627,1008911880117485601),(630,71031550081329411241623686),(632,67103352950441143818174599),(634,1827031),(636,8486470663285670887574),(642,102816619511962),(644,1008911880251736097),(646,102816619479190),(649,117659825176744),(651,136904634458325),(652,136903694753973),(653,1013429227600052418),(660,72846082666534653650280601),(662,616562149832817967101484728465),(668,711654513233231905),(669,1058472920589369538),(671,65288156192370657376477319),(673,7859263322892843270280),(676,864777999538143265),(678,963870386419859479),(681,309519165923789312968807014432),(683,15033663581),(687,1179664),(688,9150296712871999447073),(692,968376734893449369),(693,1720501),(705,16376414429),(706,6899906536317224304774),(708,102816619380886),(710,279805884528870633537433624608),(717,15705358563),(718,109413957820551),(720,8191322748760469225625),(721,299616552525263421529146122272),(725,206716307021912),(726,616566985868110791848290877585),(727,72846303838287613058605191),(728,9187559533578634264657),(733,31435871654537908059422734),(735,1004401684494221471),(737,8191178615430451437703),(740,1058472920387731590),(743,72846267147486191104483522),(745,9150449851753615007760),(748,8486502191785355919569),(749,596759038323855109586077221024),(751,8486367051903113371681),(755,91277921235013572783104045),(757,972895730300870806),(759,1080992019110232232),(764,7932924198398517723281),(767,14429839519),(770,1013431976446320800),(772,968361891486474387),(774,1544801199621603384),(775,1121520016703365279),(776,5030631862445970836595770831593519),(779,279803768724034196522601160718),(781,8781492448434943303822),(791,1080995317913796655),(793,108203030283585266032975910),(794,8302034751046850683025),(801,8301904116411758010391),(802,83569393803297),(803,12618117938603604238358),(807,869290946692645017),(812,12618117929805699014681),(813,1121496924475826326),(815,1008911882130685985),(817,72846266976328511858794669),(820,72845455256526777952116872),(821,12986944724889504055321),(822,64986847074673984699244608),(826,968361891486376071),(827,10994750418568285085706),(828,136355885252788),(830,26297162157928485549760526),(842,118761685508243),(844,72846562074686396581355654),(846,69822919409623810784313490),(847,702645114417979425),(848,977399330331181209),(849,1040434330609311919),(854,98967590600794),(859,594280740356571452454466150447),(861,39881505067943283270760265088156033046),(863,11031603344631304355874),(864,2312442300355490579888528234397714),(865,71939572589096243238879400),(867,15089887040847405711394),(869,34155991687204313848217632),(871,3547439),(872,157784281120800),(873,8264961083723387428887),(874,1288125153087315990),(875,80273610948733),(876,1085491219483205826),(877,1080990361923018823),(878,3547417),(879,34154552733070276230897686),(880,819741997224288271),(882,129208187412646),(883,75264635363109005894017224),(884,8486322008206566809616),(889,15704719384),(890,14647165183078376472610),(891,1013426478418247825),(893,83566574952471),(895,1116992773347090489),(899,1288055334098952214),(903,3481903),(904,75263934305757314929655965),(905,34155991687194967395319822),(906,11946188883),(907,1116998272919207993),(908,6641602578040927518875),(909,98967590625448),(910,1013431425616593053),(912,12483428368),(915,3547447),(916,1245208),(917,711649014735487006),(922,3547457),(923,105563720744993),(924,31133049948863736691679246),(925,1085496717980688557),(926,1035908187906162790),(927,1080969473349263407),(930,136354609963186),(931,8781492451183856705675),(933,67707852749232456374354064),(934,4169401058205423108110),(936,1121530461929537689),(937,8892344075502973329561),(939,7121285480151480778908),(941,3449175),(943,3514711),(946,1085491218207809689),(950,98967590600871),(952,3579082729848245256224),(953,12322934004626560901137),(955,5313171256616931483695),(959,1892574),(960,3449191),(964,102815746965651),(966,8302034753247350628509),(968,15034212510),(969,299615645646426766220542205984),(971,1008925627905581208),(974,75263934179643328942039193),(977,36573843403009611417452576),(978,96722588838731328396992544),(979,4564091869069705184797558127599756),(982,8486326530506415587471),(983,3416445),(984,15034212383),(986,1950120765420929071),(989,106394622792077815088644128),(990,15772475607),(991,968361341193633816),(993,1581237),(995,10588822942266880737311),(1003,9187564042676491444418),(1004,1892579),(1008,684627416971264024),(1013,1085463729074946190),(1016,810742502202212376),(1020,1445681871819423761),(1023,14508844018487257410486286),(1024,12886425664),(1025,7896026202252887867535),(1028,1085468127255666827),(1029,1121528813870317752),(1037,10551929449170115747865),(1042,842260551895662620),(1053,72544330885509411087925382),(1057,4503145590547870250863577975439414),(1058,102264380407942),(1060,864771402066083904),(1061,8633918497494601515146),(1065,1008886590141939808),(1074,98967590600828),(1079,972895731106177177),(1088,8781474434036165386382),(1100,1008911879848984609),(1108,963853891463290969),(1112,616562149832799962598647005329),(1119,122060287795286),(1123,34155991763780352531103776),(1133,34155733468816078933450784),(1134,86871888846983),(1135,8191196629278802469009),(1137,6309079233575879180302),(1138,1117015867252736089),(1144,1121528813870252205),(1146,106394622792095407274688544),(1151,8191196629279070929041),(1159,124806650757288),(1169,1581213),(1170,557138004341023851702978617377),(1176,8264925050529462878257),(1177,1058448728715944075),(1178,3383655),(1179,3383583),(1182,101167352160422),(1183,1085491220019667089),(1184,9150621011627119288416),(1185,9150621011629736509529),(1186,69518842983037269615321177),(1188,79170877382671),(1191,19647110820264355939139598),(1196,1085468127255675049),(1199,3383599),(1200,1022419930287661190),(1202,36574175471427282584993817),(1205,34155733468806181718056982),(1208,1058448728514699406),(1210,100617260703894),(1213,3547423),(1215,11142297321521979711530),(1216,11806425149669892284448),(1218,14206428078128464511811598),(1222,98967590600795),(1226,36572404367797585294180384),(1229,126457864577158),(1236,10551785333982039891993),(1238,1121523864993988761),(1242,968361891486441614),(1244,3514721),(1245,34155733486830477442932768),(1247,3481935),(1252,3449143),(1253,1581229),(1255,195),(1257,11142914363602015477798),(1258,80273610948732),(1261,19647073926779507122053142),(1262,2810167),(1264,2810143),(1266,3383639),(1268,2547999),(1273,29319845722928921377816598),(1274,8191196629828960985235),(1277,8302003207705168330897),(1284,122060220686486),(1287,2398292928205429145614),(1288,3383631),(1289,31133086873864435977625614),(1292,1085494517078286505),(1296,130857387450534),(1301,999917329071677587),(1306,1085498366644265136),(1307,3481969),(1313,999917878962053270),(1315,65289669010057027776749704),(1316,1022417731398590602),(1320,55616823422433217888854151),(1321,6678473543791827665040),(1326,13208332681419566800943),(1330,96718529974000387191210001),(1332,1445686270402904086),(1337,34155733486830477375823897),(1341,13577366650333239574576),(1343,1013428124329910414),(1345,13872496542762007986201),(1347,9187577558973267247304),(1348,1121515067424448672),(1349,8486213898726973644817),(1352,69521425806464304645660819),(1353,106115020226720),(1361,1013431976446238880),(1364,1013431975439237276),(1365,1013397337668722827),(1370,1013412731167121555),(1372,136905372786883),(1381,29319698144468883111936022),(1388,1657386792527863856),(1389,1585329197751697440),(1391,1425454),(1394,1544765462205054998),(1397,26599578134303431016497166),(1399,1657386792527921249),(1408,100616656593031),(1421,1121520017039089872),(1423,8486331036855090659496),(1425,16175161566),(1429,85770296369245),(1432,9187550532427432263849),(1434,15772475614),(1444,34154552733070276633559054),(1448,1076448282543308939),(1451,96718234826095207838384153),(1456,1053937981860438159),(1457,702645114417717281),(1460,1657386792527601681),(1467,864778000343957537),(1469,12618009843415447429145),(1471,188570606698528),(1477,12987070831177367224352),(1482,8191327264457341984921),(1495,12987070831176628568093),(1502,1121502421899804825),(1503,1085494517749383337),(1508,2398328957002045448214),(1521,1121530462131069129),(1523,10551929453568162258958),(1525,71939572589095693348847784),(1530,1085498366040219821),(1533,1080950778497736734),(1534,7379494858986439647366),(1535,1121523315305160857),(1538,8191178615430451511443),(1546,8191178615430451503246),(1547,864777994169081871),(1550,106114214731921),(1556,1080969470195408960),(1557,648596970684858415),(1558,1058448728716075162),(1563,544988887400325145),(1564,11142342363015744405542),(1565,968380033428299918),(1574,119311374639250),(1582,869295894964723857),(1583,999886538719502471),(1588,8191327264457341853834),(1589,4827785482278861670450123736801302),(1590,534854175943384603354314457224),(1595,4665429632826924035383116312084502),(1597,999917878961627271),(1603,968361341193633882),(1604,71939609680754869359984774),(1606,1116954837042126938),(1607,11142297321521979711502),(1608,968376734960574611),(1610,702645110793838625),(1616,8486511180284925698087),(1619,1008911880251703329),(1622,86871082655759),(1624,1572928),(1625,15033409632),(1626,1835104),(1627,1504258906229702670),(1630,1966192),(1631,1884262),(1632,12885925952),(1633,131956428898385),(1634,1490998),(1636,12214558774),(1644,136905372786861),(1646,1294366),(1654,1035914781552861214),(1655,824256600088977543),(1660,72844938756707060769087634),(1661,7084391984856363483200),(1662,102816283992218),(1666,1035945574924869696),(1670,67705232969259177191153689),(1672,1121528811319795872),(1673,8264857502583775559738),(1674,1013397337601654926),(1676,1585329197751664672),(1680,1008911880251195425),(1685,1085466478122246234),(1689,10469777501),(1690,16175194339),(1694,175934745804832),(1706,12618009843414642122777),(1723,131947905630289),(1724,9150548930945954291766),(1730,65289927079803932852248712),(1736,15772401839),(1737,941344690761965702),(1738,648567828726947869),(1743,1121502421430042769),(1749,14027415690),(1755,126452159406151),(1756,101167351849095),(1762,12322934004627232448526),(1763,7121168378859754864656),(1764,1117019159747502185),(1766,8191178615430451511449),(1787,136903694680245),(1793,136903225057464),(1803,13208413754460270772262),(1811,824254950418882710),(1826,1008893184392421391),(1834,1771099121151472033814),(1838,8486213926217247629345),(1846,117661771554950),(1849,14362320982),(1892,1360122824748253201),(1898,2031736),(1902,12550856883),(1904,14508844000472858901004305),(1905,136347495702621),(1907,37783396393906147640672288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a54292821308d9 0x5c11882a101ce 0x6fc4da80690086 0x47c08b8a090b42) (w 0x2ff200bc4f50032 0x5340a485230576 0x26d427a8a930692 0x8dc08f8117037e)) (q (w 0x5e00b8019072e 0x6627a851f0319 0x2740a285690cbd 0xa400c8043802e) (w 0x6fc27a8127036e 0xd1428f80428033 0xa409381bf0032 0x1f440f388fc8033))) (q (q (w 0x1ef420640299166 0x13d400c81ba8087 0x32c200cc127037e 0x6dc44c816d124a) (w 0x5c0df84f50cea 0x19d204ec019024e 0x78440040e7837e 0x64394809d0e42)) (q (w 0x13200cc0e7002e 0x3204ec51b02be 0x39e06682770562 0x100c0068413148d) (w 0x1fe007808100fe 0x13d40208c7b0189 0x1654225411f837e 0x5c0df84f5023e)))) (q (q (q (w 0x1654653411f8032 0x6fc27a811f02bf 0x57a08fc019002e 0x6400b81bf09ea) (w 0x1c740cb804482bf 0x1fa022c00f0b2e 0x31c0a8814b01e6 0x46c022844b0082)) (q (w 0x5c0df811f02be 0x165428440458032 0x5c0df84f5008a 0x177c47e40458032) (w 0x12240cc815a80ff 0x19a4185800d01e2 0x10406685250236 0x3c3508081037e))) (q (q (w 0x11428f844b0a12 0x36e2063c0170032 0x27c066831101ce 0x142404081bf018a) (w 0x12dc38640e78896 0x175c1228cb1058a 0x10c03f40f1810e 0xac0738cc501e2)) (q (w 0x14940ca84f5018e 0x27c56f80cd05b6 0x2040df8041018a 0x112c284800f0d42) (w 0x64022851f002e 0x114007809c8057 0x5c0158b77194e 0x1c742c8402b8032))))) (q (q (q (q (w 0x134225812b0a3e 0x3c00b81bf09ea 0xae01584390032 0x104653807916ed) (w 0x6400780170056 0x2ddc03c804c8057 0x6400780170083 0x1c7411c84f0808b)) (q (w 0x3c00584f50b22 0x6fc022851f0236 0x3c2678590801f 0x46c28f83450296) (w 0x2c0df84f5008a 0x1a6c690400f8056 0x329c08d8009049e 0x2600b8019001e))) (q (q (w 0x1812007c04f120d 0x290a00cc4f50a36 0x78439487bf0a3e 0x13d400a88a70f92) (w 0x8cc1d3402b802e 0x12bc0a680490bf2 0x1bdc43784c50a86 0x6fc0748009002e)) (q (w 0x45c27a851f1486 0x6fc27a851f0b2a 0x36140778d92808b 0x147c00481bf0222) (w 0x6c0e788488093 0xd4480404f8e56 0x1e627a8b94806b 0x102040c5611175)))) (q (q (q (w 0x444263409d815e 0x348434d800e813f 0x1bdc2ca400f802e 0x134c45f81bf1456) (w 0x712057c51f09ea 0x22fc057872b0c6a 0x2400b84f509a6 0x1652057c00f0a3e)) (q (w 0x2bc095804f0092 0x5c0df84f50a3e 0x5c04e800f0012 0x4d40204049801e) (w 0x5c0248015001e 0x540708728802b 0x1ba2007c1bf001e 0x2b7c64884450d3a))) (q (q (w 0x3e40dc80870bfe 0x12d40db8129198a 0x78400781bf09ea 0x1ac08b87291962) (w 0x6e40db873f00da 0x5c27a81751556 0x3c2ff8adf037e 0x29fc3f84015896a)) (q (w 0x8cc117823103c2 0x17fc015801b0152 0x12d40078c911092 0x6e0048017037e) (w 0x321a015c045001d 0x24940f781210d36 0x54424801b0056 0x6fc6488009002e)))))) (q (q (q (q (q (w 0x24fa00ac4b5001e 0x54007801b004a 0x560df801502de 0x45c0928217036d) (w 0x6fc27a84e7028a 0x12d40078009002e 0x7943364009802a 0x15a4394889901d6)) (q (w 0x12d400780150012 0x1b5a004c1bf002e 0x49c0f581211922 0x3e27a816b11fe) (w 0x211200ac23301b9 0x13d433a860902d6 0x144a007c00f03d6 0x5e27a83050616))) (q (q (w 0xcc427a88a90fdd 0x140c73988a88037 0x6e65a84f50036 0x6a015c3431bed) (w 0x141c76a404180ca 0x13d409e40418082 0x144c4b08cfc808b 0xf6476e80e5007e)) (q (w 0xcc27a8053003a 0x46008888c8093 0x1ae024804f8d36 0x1b6125802b0d59) (w 0x128c2b5806700c5 0x25c0c3867d0886 0x276022840b0d66 0x26fc17887730f99)))) (q (q (q (w 0x1bb4361851311e6 0x56414a802b00da 0x5a465f809d15be 0x3fc035887d081a) (w 0xcc02284f50d66 0xc5c38a406b8092 0x1b61228a5d06b6 0x10425a806b19b9)) (q (w 0x11ec00d857109f6 0xf14289406b8e52 0x13d410e88110a32 0x6c019806b09f6) (w 0x1240e0804f08f6 0x6c23d8041096a 0x15c466e806b09f6 0xeb200dc7290036))) (q (q (w 0x292403d8975011e 0x14c2068933034a 0x12d427a80e51dba 0x3b9c61b40418f22) (w 0x14c03e404986fe 0x186c1df890e80d7 0x284440806b01ca 0x13d435981ab15be)) (q (w 0x14c65384e71132 0x1acc0d28c6a80d7 0xce4213808480fb 0x15ec5c585ab1506) (w 0x1da43d081370272 0x2b2c3b089e50dba 0x2232042c1031aaa 0x14f461b408f8092))))) (q (q (q (q (w 0xebc04780cf16f6 0x6c27a813d0092 0x101403e88ee811f 0x40c0678d550c8e) (w 0x3b54024808f10fa 0x13d409e847b0036 0x10437f84b5075e 0x1f46db408f881a)) (q (w 0x40c1bc8085080a 0x13d409e869b111a 0xc5c5728d54810b 0x1f42558437080a) (w 0x2861bc8103034a 0x1da41de8b2b0af5 0x284477864713ca 0x21f4455810311f2))) (q (q (w 0x23c76a847b010a 0x6c020813d096a 0x23f2042c40d09ea 0x1964202807d0816) (w 0x974354869b019e 0x21fc081837911d2 0x11ec00d8085120a 0x1f627a8041027a)) (q (w 0x872042c1590da9 0x331407a869b00be 0x12d403e81d90082 0x13c43e4041996a) (w 0x12d40648cdc80fb 0x1f40298cb10ae2 0x1f602080651daa 0x102c04289e10cb1)))) (q (q (q (w 0x15c466e84b5197e 0x1f401b8ed50206 0x872032c04100ca 0x15c4032805304ea) (w 0x13c10e407d8082 0x12d40e0805e811f 0x23c2b8804f19ba 0x1034020806500fa)) (q (w 0x94c19240418e52 0x1acc01e814307b2 0x1d2a01ec0db09ea 0x23c42d6880b1c06) (w 0x96202fc04109ea 0x35c25a406589ea 0x10406d87b1007e 0x101c347407d88f6))) (q (q (w 0x123c0158343097e 0x10409984f5096a 0xac05f803e8057 0x10841e088108057) (w 0x23a443e88f908fa 0x6c25a817f1156 0xac27a8513008a 0x10423d801f00fa)) (q (w 0x11403384b4808b 0x13d400f802b0a26 0x3374015c47b0082 0x10402d840c808b) (w 0x1dc2ea858c80fb 0x10400d80b315be 0x2a634d804a8143 0x336402040af809e))))))) (q (q (q (q (q (q (w 0x1dd439a87a4818b 0x6c06288f31a32 0x3162b888e91186 0x23cc6bb80a10819) (w 0x23a406283a500be 0x1f42df80af1156 0x10400f80450ae2 0x1bc289405f88f6)) (q (w 0x10400f84f500ca 0x1d3411684c280cb 0x23cc6bb836b02c6 0x12d4032807b1dba) (w 0x23bc47c840b081a 0x13d435980a911b2 0x17c0158cb10036 0x15c465a804508f6))) (q (q (w 0x13c418401b808a 0xdcc5bf8d54808b 0x1a6c477887d0816 0x13d409e8cb10022) (w 0x15c465a805f0036 0x46015801b008a 0x87403581e50059 0xa3c008808f0022)) (q (w 0x9a008c011043a 0x12d425e805b0166 0x100a00dc47b081a 0x1e5c0a0843b097e) (w 0x146409983990ad6 0x9e008804109ea 0x13d4015c9cb0a25 0x10423d801f004e)))) (q (q (q (w 0x1f0c00840278022 0x1163598bf4805b 0x9c019802d0055 0x10427a801108f6) (w 0xe5435140118e52 0xae1798662804f 0x4f404b8be71989 0xe1c49e402d89ea)) (q (w 0x2f2019c01104ae 0x2c044048959021e 0x66a020c0111c4e 0x33e4289404f85e2) (w 0xcc02081831442 0xce27a86b304ae 0xcb2020c7d90955 0x5440a48a350996))) (q (q (w 0x1fac34c81ad0366 0x16bc14482f305fe 0x13d435983a70a26 0x440018033096a) (w 0x2efc0528e6c8067 0xcc01c82f91432 0x4400184f50082 0x5cc3c440338f22)) (q (w 0x144c144838f0462 0x1d1c2da84f507e2 0x1f6408540398d66 0xcc0208039049a) (w 0x12d4008800309ea 0x6c3c840338f22 0x12d40018033004e 0x313429f401b8022))))) (q (q (q (q (w 0x11b41148a530692 0x6c40d781a905b2 0x30b414a834b02e6 0x12ac18f859b1266) (w 0x9e00884f50d66 0x33bc28281730451 0x4427a80e51dba 0x13d4289828917d6)) (q (w 0xce35980270e8e 0xfb42cd807512e1 0xe4051840c8073 0x9c01986b30e8e) (w 0xc25a801b0f22 0x2584276401b8022 0xce27a80a6804f 0x7cc32783b90a25))) (q (q (w 0x12d400d83bb0f22 0xe008800309ea 0x1df200dc7c717cd 0x122a01cc3e50392) (w 0x33f406b803d0722 0x740728edd12c2 0xc01b801109ea 0x5a4001401d88f6)) (q (w 0x35c1c880d0807b 0x81c1f6859b0532 0x4427a80e51dba 0x92417c85128083) (w 0xc00284f50056 0xac0458cbc8057 0x5642cc86eb0f02 0x13d409e840d0146)))) (q (q (q (w 0xfc1df8041198a 0xae01e84b50006 0xefc015801f0065 0x12d423d8003007e) (w 0x22ac0c788f68057 0x42404b840b0076 0x104662813d197e 0x13d425a8003007e)) (q (w 0xce0158adf007a 0x7c206809d197d 0x4240158adf0066 0xf4020813d198a) (w 0xc23d84f5007e 0xeec3ab402b896a 0x8342b8864f077a 0x144a019c0030022))) (q (q (w 0x1427a8765008a 0x32da022c0030022 0x32f4162840b0c66 0x1c3c4df80b5197e) (w 0x25c37586ed0f02 0xcc56f8045005a 0x14c09e83b9007a 0xae25a84f50056)) (q (w 0x337200ec01d0081 0xae00185710056 0xc2b186790b05 0x165c1098152805b) (w 0x73c45e402d805a 0x15c42a4855f0d36 0x9a020c02b0006 0x144c4b883530136)))))) (q (q (q (q (q (w 0x13d40518041009e 0xfc1df848d003a 0x9e01e84b50006 0xefc013859b0059) (w 0xfc01581bf000a 0x1601e84b50006 0x1524107840b0075 0x7466281090ae2)) (q (w 0x4f4001803f096a 0x144a013c4f50056 0x13d4359801707ae 0xac0df80030022) (w 0x5e24683c1077e 0xb8c2dd803b1919 0x2d465f8cbd0816 0x42404b80171962))) (q (q (w 0x7466284f5027a 0x9c001803f096a 0x1601e800515be 0x7c27a80670a25) (w 0x11ec01f84b5077e 0x15c466e8003000a 0x1ddc65e40058006 0x15c405c8017997e)) (q (w 0x14c66284f5027a 0xee4022803315be 0xf400180050022 0xe00284b5077a) (w 0xc59140059b22 0x760018b348023 0x15f200fc6590fcd 0x80a013c4790aba)))) (q (q (q (w 0x9c1bd86c70402 0x160028ade804f 0x1eea015c0030d69 0x16a457740238046) (w 0x41c0d1402d8b4e 0xee02387da8067 0x2b459886190ed9 0x69437282cd0a76)) (q (w 0x2ae42ee862500b6 0xce04a8032807b 0x6201fc5e30805 0x134c45f86431546) (w 0xa8409640198006 0x10600184f709de 0x1d42022c0030efd 0x147c37d404780e2))) (q (q (w 0x88401c40198032 0xd6419981ec8073 0x15c122809306b6 0x25ec393819f0346) (w 0x23dc70b88f2809f 0x1c9c0c5405791de 0x277432c405b8ec2 0xb94647405f8316)) (q (w 0x20743db8819011a 0x19e001859480cb 0x164a035c0030b1d 0xc0dd406f8006) (w 0x1ee00181bc80eb 0x6e203ec003036d 0xc4fa408b8006 0x24e0018842811f))))) (q (q (q (q (w 0x31a204ac0031809 0xc62f409b8006 0x2860018aa8813b 0xf82051c0030e21) (w 0xc3d340a58006 0x2a6001816a814f 0x2a42056c0030b85 0xc6e640af8006)) (q (w 0x2e600188de8167 0x48a05ec0030455 0xc3a940c58006 0x32600188b0818f) (w 0xe12066c0030f19 0xc2ec40d18006 0x36e0018c1481af 0x14a206ec0030a59))) (q (q (w 0xc2ed40e78006 0x3ae001823c81d3 0x64a077c0030c69 0xc0da40f18006) (w 0xe00185a081e7 0x18a06ac2e501a9 0x14422e4063889e 0xc0405340518a62)) (q (w 0x15b41cc84670a26 0x9410d85ef0dee 0x34406e8d9f0142 0x21c04540a781e6) (w 0x3fe15e893081bb 0xf7a083c2bd0625 0xaf4644410b857a 0x46e15e8b1e8223)))) (q (q (q (w 0x2ba08fc2bd16c1 0xaf442540af857a 0x48e15e83da8243 0x312092c2bd0f59) (w 0xaf405b40c5857a 0x1de15e8076816f 0x22a093c0090279 0x240df807d1006)) (q (w 0x4b625b872e8257 0x183200fcd05003d 0x4ce20586590a0e 0x1f6a09bc20501a1) (w 0x204209cc82303b6 0x7c409841419b2a 0x50e138876c8263 0x11c20a5c5e50431))) (q (q (w 0x2da404684830bee 0x94039414d9d92 0x2a468640738802 0x6fc44c8729015a) (w 0x546008840c8153 0x12d201dc03b1235 0x5b425a41538386 0x56e0b984b482b3)) (q (w 0xa1a0afc3b70969 0x23c25a416386a2 0x24e1a88092811f 0x12d20b5c31d0969) (w 0x143425a416d956a 0x42e08584b482df 0x344a0b9c41d0969 0x33ec25a417586a2)))))))) (q (q (q (q (q (q (q (w 0x5fe21284b482fb 0x12d20c1c4850969 0x209425a40b98172 0x61e2b484b4830b) (w 0x12d2090c1210969 0x141425a41238246 0x2ee05d84b48317 0x12d20c6c9330969)) (q (w 0x161425a418f8632 0x6562c484b48327 0x12d20cbc3510d81 0xd4406741998e76) (w 0xc601884b4819f 0x12d20cdc59d0969 0x39425a419d861a 0x67e25884b481cb))) (q (q (w 0x19da0d3c2170969 0x7bc25a41a986a2 0x6b610384b48357 0x4ba0b8c1710969) (w 0x58425a412f86a2 0x3c607884b482c3 0x13a042c0850969 0xec483404f86a2)) (q (w 0x16002840c8077 0x19620b2c16515b5 0x69c0ba40cf819e 0x2a605484e682eb) (w 0x4ba0d3c10313b5 0x17ba019c1090066 0x2f8c373412f8502 0x6c60388a86835f)))) (q (q (q (w 0x6a00fc01f1175 0x1afc0d4401b86ea 0x1b426d41a9854a 0x6ce04b8b4880db) (w 0xb7416f802707a1 0x3ba013c72d0ed2 0x272c08240ef89f6 0x32a082c7c31246)) (q (w 0x367c08241b5872a 0x272c3564105837e 0x1fb43e687c3183a 0x30608280c0836f) (w 0x2b2a082c1651159 0x41445b41658a06 0x1ec098808a820b 0x2a465840998132))) (q (q (w 0x2560df80950166 0x19d2054c40b00d9 0x8940af40b383ee 0x5f40eb87e08263) (w 0x5f60ad8157030a 0x22cc3e28447116d 0x1b840d1418590ee 0x13643b0897b0066)) (q (w 0x17240888243080a 0x1431481a519ba 0x22ca019c13d08f6 0x446415887704da) (w 0x1ae035899b0081 0x652088c1110fcd 0x1c1c0d080f902aa 0x5560028097000a))))) (q (q (q (q (w 0x22b43f38c290399 0x6e62a686de8343 0x2f9c4a78937004d 0x242c42c8929110e) (w 0x6e40b389010fee 0x12013c54d027a 0x68401384a108be 0x153409e8cdd000a)) (q (w 0xf601e8ca70f7a 0x329c09e80270341 0x2140bd86ea804f 0x59e66e88771176) (w 0xfe400685e10891 0x6940cc8321000e 0x128c04b8aea800f 0x23940198027000e))) (q (q (w 0x14653803d0e2e 0x1ef42a6813d19ba 0x249c0bd8886800f 0x1c1c4a786eb05c6) (w 0x33740b38005012e 0x1e01b8006801b 0x44466e809705cd 0x32f46538005000e)) (q (w 0x1405a8e54804f 0xbec1b98cc88067 0x1417180330e52 0xdcc413403d997a) (w 0x9c658803d0fbe 0x9e0088ca7000e 0x1c0c0cb800102c5 0xa8c4e486f506b6)))) (q (q (q (w 0x91463b86eb130a 0xddc37d836f1352 0x1f9c60b88b30222 0x20ac42388af10ee) (w 0x2f22000c00508f6 0x1c000800505fa 0x1ca201eccdd0bea 0x401e8cc506e6)) (q (w 0x7a000c5f5000e 0x7e3f388b300b6 0x1c943af80ef09b1 0x3974122840b06b2) (w 0x34438b8081003e 0x1cdc662804d0a9a 0x40df8009024e 0x60028007004e))) (q (q (w 0x1e0008cc10095 0x6b200fc6d102a9 0x90c1e582c7050a 0x42c0658237046a) (w 0xdac00f4027800a 0x554376870f004e 0x337400e8005012e 0x4653801f800e)) (q (w 0x600f8000807b 0x1ea200fc1cb0e51 0x13042eb86830f6a 0x397400f883906be) (w 0x1340688081000e 0x40df81270e6e 0x1400e803d0022 0x2c6c0694001881a)))))) (q (q (q (q (q (w 0x5ac1cd82390db2 0xac0788d35031e 0x2c09140078412 0x22640ac80990256) (w 0x3312005c00509ce 0x7e05a872913b6 0xf6171800901f2 0x1ec0af808711c5)) (q (w 0x29cc662404d800a 0x5642ab8729196a 0x13e4268804c80b7 0x32c465e82e30012) (w 0x16c00087bd000a 0x32f46588005007a 0x112201ec0010f7a 0xad438d83f70bca))) (q (q (w 0x6940b986290646 0x6940b080df0103 0xb8c00f40cb8c52 0x32d46588645000a) (w 0x331439c8214803f 0x1ec04386d308fe 0x14171801f01f2 0x7e65e8cb10002)) (q (w 0x32c00f805b1979 0x32c4000803d027a 0x179c445401f800a 0x12ec214894503ba) (w 0x236c56c86cb1286 0x257c17188f508fe 0x26e43988a370e5a 0x12da01ec9810e66)))) (q (q (q (w 0x328447e89051282 0x3b8a02dc00510fe 0x32fc39488f512ca 0x1ccc4dc801d00b6) (w 0x2465e89810e5e 0x7c38b80051962 0x1b6c067892680b7 0x11ec01e88870fee)) (q (w 0x249a01ec0050c22 0xf446d87f70092 0x239400e86110c8a 0x7c38b805b027a) (w 0x7e0028cb10bea 0x26e4007814d066d 0x34cc4af8a11146e 0x1cb4398873300ba))) (q (q (w 0x11fc00489811376 0xf61b98cc4801f 0x1ff43fa85530fd9 0x24002800f007a) (w 0x32c400f825d197a 0x29ec446400f8002 0x1dbc1b98a37110a 0xb8c281866b11b6)) (q (w 0x18412e86f308fe 0x32c400f80010016 0x544007813d000a 0x30e401082c28017) (w 0x182c6d58607050a 0x13441468639031a 0x6bc06b895f146e 0x2c6c2d8872d0e62))))) (q (q (q (q (w 0x1cc0128b5705c6 0x32c4394851d197a 0x140058011003a 0xb8c0d3400f8002) (w 0x4f465e80b50e52 0x4400e8cb1001e 0x4dc408400f800a 0x75c0f0869b0abe)) (q (w 0x32c4007872901ea 0x3722007ccc50016 0xe402b85b90d36 0x2d2407d810100b2) (w 0x2d465f89db0582 0x2604396895f126a 0xdc2fa8cbd05c6 0x1ca4008847b000a))) (q (q (w 0x3c38b800b1962 0x23dc2eb8132803f 0x3d465e8cbf0d36 0xe63948021824e) (w 0x2fc695403d8e2e 0x1a6c24b8c9501d2 0x7840df80f50abe 0x1ca401e800b1962)) (q (w 0x7c01b803d0c46 0x1034662800f0016 0x155c4dd8cb28017 0x6541b2815906d6) (w 0x8240028129197a 0x2b6c659400f8096 0xf4439989b90312 0xd940ac836b0aae)))) (q (q (q (w 0x3c0258209032a 0x7e0008cb10016 0x7c524818d0819 0x32c4000800f01ca) (w 0x252007c00b0412 0x400784e702b2 0x1a2404d400f8016 0x6040cd81830e8a)) (q (w 0x5bc1b2815b0446 0x140cf81290242 0x34d4015401f8412 0x4400f803d81ca) (w 0x3e005800f0002 0x90c1b580551691 0x3140b7836513f6 0x8240028129197a))) (q (q (w 0x257c34d89d2803f 0x1d41e881f90e5a 0xd94092824306d6 0x7c0728a4902de) (w 0x14104818d003a 0x32c4000840d0096 0xf200fc00f0016 0x1e007800b000e)) (q (w 0x8a4524803100e9 0x63400e80af01ca 0x47a007c209000a 0x140c5808b0556) (w 0x5f40568b62807b 0x24007803d02b2 0x2c003801f037e 0x102000c0011962))))))) (q (q (q (q (q (q (w 0x57c38c88dd06aa 0xa1449189cb062a 0x4744c282db06d6 0x14c05a80970066) (w 0x428c8005003a 0x134405e400781fa 0x402980070017 0x13ec4b58cb4800f)) (q (w 0x32f400280fd000e 0x3314394801119ba 0x3b52003c00100a6 0x1407e80b506fa) (w 0x740038729001f 0x20ca00fc00100a6 0x1f7c41b883d03fe 0x4465e801d003e))) (q (q (w 0x40298cc5000e 0x140c35d8d54800f 0x7e40d86eb0eb6 0x1e0400f80a911f9) (w 0x206c37589c90eb6 0x7e09e8729000a 0x33b44198bfb02c9 0x30c43f40338fbe)) (q (w 0x7c37087e31106 0x4f400280110066 0x402980070a9a 0x4fc4c24007803a) (w 0x337466280190ffe 0x32b446e815f050a 0x9403980cd00d6 0x74029851d0016)))) (q (q (q (w 0x40088007000a 0x14c0078cdc8017 0x14c394800b198a 0x12005c01d0002) (w 0x1e0465f800f8152 0x206c37589c90eb6 0x1e040074019800a 0x1bac3f989c90eb6)) (q (w 0x153409e80850032 0x400e80530016 0x1ee46e380a68033 0x6441b8839088e) (w 0x1c2bb801d000a 0x4008800b027a 0x1e0008053198a 0x33b441b805f1079))) (q (q (w 0x7400280190fbe 0x66003800b027a 0x1f8c4418d791425 0x1c00c88270dc2) (w 0x1400e800b027a 0x1e206800100a6 0xb6c1728c5d0abd 0x25fc04881a88017)) (q (w 0xdbc0058639058a 0xb410f836b06ee 0x1c9c51b835b06b2 0x2b6c3ba876f0d9e) (w 0x23430b400b88fe 0x1f0c36b88648033 0x272c0598d9f16a2 0x131c00c855f03ee))))) (q (q (q (q (w 0x155c65a800b01f2 0x32f465f8729016a 0x1c4918053000a 0x4401585f5008a) (w 0x40c00540198002 0x2d42ab8cbd196a 0x6409e8cbf0e52 0x14c00285f50022)) (q (w 0x11400080071246 0x14443d1400b881a 0x155c65a85d706f2 0x32f465f8ed50e52) (w 0x7400089230022 0x5a005c40d0016 0x44307813d014e 0x400e81fb000a))) (q (q (w 0x157c23b80d4802f 0x3b54071806f0bae 0x32fc05a8025197a 0x7ec02980050022) (w 0xc3a00cc001003a 0x3b5408184d50a0e 0x4f465f8729016a 0x1400e80170032)) (q (w 0x103400bc00100a6 0x144a003c0070016 0x1c662400b9b3e 0x362003c00100a6) (w 0x6600080071246 0x7400880a703c5 0x400c8007037e 0x1f0c4e5800a803f)))) (q (q (q (w 0xb60b480188017 0x34444e580eb0175 0x6fc00087c30032 0x7c016862f000e) (w 0x200fc0050056 0xdac01c402d8f86 0x2ec24b830707ba 0x2844e580a5005a)) (q (w 0x2466281bf0a72 0x7400f8053000e 0x449180010032 0x1a7c35b4019881a) (w 0x6fc00280110016 0x1c49181270012 0x7e00e800100a6 0x1ca476a83790041))) (q (q (w 0x40298007198a 0x5c008801f003a 0x640008053198a 0xfe40d84001881a) (w 0x5e21f812e800f 0x662808ee70ee1 0x100c41d844d05d9 0xecc0ae819d17fe)) (q (w 0x18a40d280010a4a 0x116c01f8076803f 0x18a400280810296 0x6942078071003e) (w 0x25c05a8a0e803f 0x32f4658800505c6 0x25aa00fc01f19ba 0x1ef409e81090a02)))))) (q (q (q (q (q (w 0x22ec43b8cdd000a 0x8600f88ad116e 0x42400683751da9 0x337401087bd027a) (w 0x4b2006ccc5003e 0x260405a8cbf0bae 0x32c40028ed506ea 0x7c0068cbd198a)) (q (w 0x8d40d683ca801b 0x43c08d8171046e 0x1432d8395036a 0x7e00e82090002) (w 0x243c04183d10209 0xdac1c8838702fe 0x1c3c3968769004e 0x55404b86ed126e))) (q (q (w 0x7c00e8001000a 0x36008800d19ba 0x1c4c1b585d51359 0x9404b85b11692) (w 0x32f4171800100e6 0x32200fc037000a 0x424770855f0416 0x32f4171801f027a)) (q (w 0x429880b5000e 0x1f5a003c037000a 0x27a4007401f806e 0x13c3c387610e0e) (w 0x4f423d80050212 0xdc65f8007003e 0x1e0068cb1198a 0x2d476a83750365)))) (q (q (q (w 0x147c01285cf197a 0x6a007c001000a 0x4f405a8ed5012e 0x3401b8005001e) (w 0x33746628cb1000e 0x9c1b58d3c800f 0x1bb449b870f0e5a 0x740028155012e)) (q (w 0x1b2003c00719ba 0x1c9c006c75b0f02 0x34146e287550e9e 0x49c0048005182e) (w 0x49c084807f115a 0x3e0038cc5003a 0x3c00dc0110069 0x2724006400f800e))) (q (q (w 0x391420582c50e1a 0x4241718005024e 0x74c6508cc5024e 0x1c00e807f001e) (w 0x3374003801b000a 0x43c08c8192801b 0x8fc0a1400f8002 0xc8c007816f06ca)) (q (w 0x410481ad0156 0x10d439c8a8a801f 0x32b439f818508ee 0x1401b80d10146) (w 0x31c6628127037e 0x1cdc000800f001a 0xdc65f401b800e 0x1c39b800f001a))))) (q (q (q (q (w 0x32f41ba8268803f 0x49c084840b1daa 0x6c0028cb1003e 0x33140068001018e) (w 0x33740038737001e 0x11fc39c4007881a 0x22c39e8093010e 0x2740f880050132)) (q (w 0x3609e80010172 0x55c0a982290925 0x2640068852801f 0x57c0868224801b) (w 0x6e0a98001009a 0x145c2f5843318d9 0x7c408b81870a4a 0x7e00080b9013a))) (q (q (w 0x7c00780990035 0xb8c00080b9013a 0x140038cb1197a 0xf441b589ac8037) (w 0x231c3ba85d50e6a 0x155c65a80010afa 0x1cfc0038001030e 0x32c400280450036)) (q (w 0x23bc4a48738803f 0x4f401d869b198a 0x330c002873f003e 0x7e65e80450036) (w 0x3b54662847f0719 0x32c41718cb5197e 0x7c0228005197a 0x404e800c803f)))) (q (q (q (w 0x32f465882e302ea 0x240228005013a 0x400f81bf011e 0x56406e400d800e) (w 0x1cfc0a28cc30e72 0x49c662800d0052 0x1c002801f037e 0x54c098400d808a)) (q (w 0x360a8800c803f 0x3b5405a87f914c9 0x249a010c55f05c2 0x3a013c919088e) (w 0x5b468a808b0226 0xb9a014c00103ea 0x4f401480ed010e 0xdac23b80250e7e))) (q (q (w 0x11740338cb10036 0x7d429880110f3a 0x1c006801d0002 0x1aac4ea401b800a) (w 0x168c18b8793031a 0x3b542eb899506ea 0xb8c6628cbf016a 0x5b4002809d197a)) (q (w 0x1c0068cb1003a 0x8466240258002 0x6c0028cb1004a 0x6e2068011003a) (w 0xc5c07c8a69079d 0x30ac007818d00fa 0x111c40c4021800a 0x9609381db103a))))))))) (q (q (q (q (q (w 0x7a016c1690019 0x5b404e800f1556 0x9200fc0090002 0x8421a81130356) (w 0x1e74033836b08ee 0x7d40b680050a62 0x21c66281270002 0x502012c0090052)) (q (w 0x9a019c1390d36 0x44c01085d306ea 0xa401280330356 0x49c00481f502da) (w 0xb40008cb1198a 0x3400d801f0e7e 0x862068005000e 0x6c00f80331961))) (q (q (w 0x340108001018e 0x6446c400d800e 0x32c434d88e911ee 0x5140a380790096) (w 0x66c04e8d1501b6 0x56c1b582470062 0xd9432d815702b2 0x341048115032a)) (q (w 0x192003c001000e 0x24dc3878769175e 0x111c41c400d8dda 0x345f387b9106e) (w 0x272c05d400d995a 0x272c3e180ba8033 0x248c0008007183a 0x175c0bc401b800e)))) (q (q (q (w 0x1465f80b51daa 0x3fa00fc00700a6 0x28dc3b4863b0afa 0x3e40d186ed126e) (w 0x3dc2ea8017029e 0x27c65e89ad0a32 0x248c66180050a4a 0x1c00083a1008e)) (q (w 0x1adc0068cc4802f 0x337400b813d0076 0x14c49180c10aae 0x330c0028cad000e) (w 0x2d430b8cbc801b 0x14c2ab8cb50abe 0x1c4a00bc005000e 0x32fc05a82e50bae))) (q (q (w 0x1c02980050abe 0x32b449180168043 0x1c00e801b000a 0x1adc00f802e804b) (w 0x740068025024e 0x32b400380531986 0x103400880050036 0x8bc05b8014801b)) (q (w 0x140c8800300d2 0x404e81f3011e 0x2c0034003800e 0x8c2eb813a8017) (w 0x11465a8cbf1daa 0xc09e800b198a 0x40f98053197a 0x344918557000a))))) (q (q (q (q (w 0x10c00b4003800e 0x248c0008c3b010e 0x460018007001a 0x7401d8055002d) (w 0x248c0018011081a 0x52001c005000e 0x274005800f0132 0x1c0f9808f00a6)) (q (w 0x1ac2004c0090002 0x36dc3b5860b0f5e 0x3e44f985790c0e 0x13ec226866504ce) (w 0x1a3c0a480ab031a 0x29441178a8902ee 0x41c13c827b01ee 0x1f0c5de80470c5e))) (q (q (w 0x248c002802b0742 0x400381f3011e 0x32f4046801e8017 0x2c007c0050abe) (w 0x2466180450d6e 0x1400181270aae 0x1c006892300a6 0x120c010400382a2)) (q (w 0xdc0798cbd1daa 0x33742af8089081a 0x1c00080030036 0x1d9400c4005800a) (w 0x1c00187c3018e 0x6da002c0050002 0x2c460e89cb131a 0x400387c3026a)))) (q (q (w 0xdc241800e8013 0x4f40028051081a 0x240708cbd0abe 0x1c0008003041a) (w 0xffc00980628017 0x39c3b289cb0c46 0xdc00480510016 0x400187c3081a)) (w 0x4e78007000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h39 h55 h59 h61 h94 h95 h109 h123 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575931 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3941,(R u1 Z12 1),(R u1 Z12 1)⟩,Z816,(R u98 Z1742 98),(R Z2747 u125 125)⟩,⟨⟨Z288,Z4043,Z288,Z288⟩,(R u82 Z1012 82),(R u39 Z2020 39),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z520,Z4137,Z520,Z520⟩,Z1222,Z2229,Z3517⟩,⟨Z671,Z1414,Z2462,Z3787⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3959,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R Z2805 u126 126)⟩,⟨⟨Z334,Z4062,Z334,Z334⟩,Z1076,(R Z2062 u103 103),(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z551,Z4160,Z551,Z551⟩,Z1271,Z2257,Z3575⟩,⟨(R (R Z748 u31 31) u47 47),Z1439,Z2538,Z3858⟩⟩,⟨⟨⟨Z172,Z3982,Z172,Z172⟩,(R u82 (R Z916 u66 66) 82),Z1850,Z2898⟩,⟨⟨Z397,(R Z4083 u109 109),Z397,Z397⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),Z3324⟩,⟨Z598,(R u82 Z1323 82),Z2285,Z3641⟩,⟨Z778,(R u94 Z1534 94),Z2624,Z3901⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4014,(R u1 Z213 1),(R u1 Z213 1)⟩,Z966,(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),Z4120,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1190,Z2200,Z3449⟩,⟨Z631,Z1381,Z2345,Z3724⟩,⟨Z794,(R u34 (R u1 Z1666 1) 34),Z2680,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3946,(R u65 Z24 65),(R u65 Z24 65)⟩,Z820,(R u39 Z1752 39),(R Z2752 u125 125)⟩,⟨⟨Z308,Z4047,Z308,Z308⟩,Z1051,Z2031,Z3113⟩,⟨⟨Z531,Z4144,Z531,Z531⟩,Z1226,Z2235,Z3536⟩,⟨(R u94 Z700 94),Z1424,Z2470,Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3965,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),(R u127 Z2843 127)⟩,⟨⟨(R Z349 u103 103),Z4068,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u82 Z1103 82),Z2077,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z557,(R Z4164 u126 126),Z557,Z557⟩,Z1280,Z2262,Z3581⟩,⟨Z754,Z1443,(R u34 (R u18 Z2560 18) 34),Z3864⟩⟩,⟨⟨⟨Z184,Z3988,Z184,Z184⟩,Z948,(R u39 Z1867 39),(R Z2907 u128 128)⟩,⟨⟨Z403,Z4092,Z403,Z403⟩,Z1156,(R u98 Z2157 98),Z3333⟩,⟨Z612,(R u94 (R u82 Z1331 82) 94),(R u61 Z2296 61),Z3665⟩,⟨Z782,(R (R u94 Z1551 94) u126 126),Z2636,Z3905⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4021,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z972 18),(R u98 Z1950 98),Z2977⟩,⟨⟨(R u65 Z450 65),(R Z4124 u109 109),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1202,Z2207,Z3462⟩,⟨Z645,(R (R Z1393 u95 95) u123 123),(R (R Z2378 u109 109) u126 126),Z3758⟩,⟨Z804,(R u98 (R u65 Z1692 65) 98),Z2691,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3951 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,Z825,Z1780,Z2768⟩,⟨⟨(R u39 Z316 39),Z4052,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1058,Z2054,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z542,(R Z4151 u126 126),Z542,Z542⟩,Z1230,Z2242,Z3542⟩,⟨(R u94 Z707 94),Z1428,(R Z2484 u128 128),Z3828⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3971 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z902 82),(R u98 Z1828 98),Z2859⟩,⟨⟨Z353,Z4072,Z353,Z353⟩,(R u94 (R u82 Z1113 82) 94),Z2106,(R (R Z3203 u30 30) u64 64)⟩,⟨Z562,Z1288,Z2268,Z3617⟩,⟨Z765,(R u94 Z1478 94),(R u98 (R u82 Z2586 82) 98),Z3875⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3998 u109 109),(R Z190 u66 66),(R Z190 u66 66)⟩,Z952,(R u34 Z1911 34),Z2912⟩,⟨⟨(R u1 Z417 1),Z4098,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1176 u95 95),(R u98 Z2163 98),Z3341⟩,⟨Z616,Z1349,Z2331,Z3684⟩,⟨Z786,(R (R (R Z1629 u30 30) u31 31) u64 64),(R Z2645 u123 123),Z3912⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4030,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z998 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2995⟩,⟨⟨Z497,(R Z4128 u109 109),Z497,Z497⟩,Z1211,Z2218,Z3467⟩,⟨Z652,Z1399,(R u127 Z2418 127),Z3762⟩,⟨Z808,(R u98 Z1730 98),Z2697,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3955,(R u65 Z32 65),(R u65 Z32 65)⟩,Z829,(R Z1794 u103 103),Z2783⟩,⟨⟨Z328,Z4058,Z328,Z328⟩,Z1069,(R Z2058 u103 103),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z546,Z4156,Z546,Z546⟩,Z1260,Z2253,Z3559⟩,⟨(R u94 Z716 94),Z1433,Z2488,Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3977,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z909 82),(R u98 Z1838 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z386,Z4076,Z386,Z386⟩,(R u94 (R u82 Z1120 82) 94),(R u34 Z2119 34),Z3318⟩,⟨Z590,(R u18 Z1308 18),Z2273,Z3632⟩,⟨(R Z774 u95 95),(R u94 Z1527 94),(R (R Z2616 u55 55) u59 59),Z3897⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4009,(R u1 Z206 1),(R u1 Z206 1)⟩,Z962,(R u98 Z1936 98),Z2948⟩,⟨⟨(R u1 Z424 1),(R Z4114 u109 109),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1181 u95 95),(R (R Z2195 u47 47) u59 59),Z3412⟩,⟨Z620,(R (R Z1366 u31 31) u59 59),Z2341,Z3716⟩,⟨Z790,(R u94 Z1644 94),Z2655,Z3916⟩⟩,⟨⟨⟨Z261,Z4037,Z261,Z261⟩,(R u82 Z1008 82),(R u39 Z2013 39),(R Z3017 u126 126)⟩,⟨⟨Z512,(R (R Z4132 u109 109) u126 126),Z512,Z512⟩,Z1215,(R Z2222 u123 123),Z3493⟩,⟨(R Z667 u109 109),Z1404,(R (R Z2456 u47 47) u64 64),Z3771⟩,⟨Z812,(R u98 Z1736 98),Z2730,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3942,(R u1 Z13 1),(R u1 Z13 1)⟩,Z817,(R u98 (R Z1745 u66 66) 98),(R Z2748 u125 125)⟩,⟨⟨(R Z296 u66 66),Z4044,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1021,(R u39 Z2021 39),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z522,Z4138,Z522,Z522⟩,Z1223,Z2230,Z3521⟩,⟨(R Z694 u30 30),Z1420,Z2463,Z3789⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3960 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1803 34),(R u127 Z2834 127)⟩,⟨⟨Z340,Z4063,Z340,Z340⟩,(R u18 Z1077 18),Z2064,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z554,(R Z4161 u126 126),Z554,Z554⟩,Z1273,Z2258,Z3577⟩,⟨(R (R Z749 u31 31) u47 47),Z1440,Z2539,Z3860⟩⟩,⟨⟨⟨Z175,Z3984,Z175,Z175⟩,Z917,Z1852,Z2901⟩,⟨⟨Z400,(R Z4084 u109 109),Z400,Z400⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),Z3325⟩,⟨Z599,(R u94 (R u82 Z1325 82) 94),(R u61 Z2286 61),Z3644⟩,⟨Z779,(R u94 Z1538 94),Z2627,Z3902⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4015 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,Z967,(R u98 Z1944 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z446 65),Z4121,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1191,Z2201,Z3452⟩,⟨Z633,(R (R Z1389 u95 95) u123 123),Z2368,Z3729⟩,⟨Z795,(R u34 (R u1 Z1668 1) 34),Z2681,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3947,(R u65 Z25 65),(R u65 Z25 65)⟩,Z821,(R u39 Z1763 39),Z2753⟩,⟨⟨(R u39 Z309 39),Z4048,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1052,Z2051,Z3117⟩,⟨⟨Z536,Z4145,Z536,Z536⟩,Z1227,Z2236,Z3538⟩,⟨(R u94 Z703 94),Z1425,Z2474,Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3966,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z896 18),(R u34 Z1814 34),(R u127 Z2847 127)⟩,⟨⟨(R Z350 u103 103),(R Z4069 u109 109),(R Z350 u103 103),(R Z350 u103 103)⟩,(R u94 (R u82 Z1107 82) 94),Z2089,(R u61 Z3182 61)⟩,⟨⟨Z558,Z4165,Z558,Z558⟩,Z1282,Z2265,Z3613⟩,⟨Z757,Z1445,(R u34 (R u18 Z2561 18) 34),Z3866⟩⟩,⟨⟨⟨Z185,Z3992,Z185,Z185⟩,Z949,Z1877,(R Z2909 u128 128)⟩,⟨⟨Z404,Z4094,Z404,Z404⟩,Z1161,(R u98 Z2158 98),Z3335⟩,⟨Z613,(R u94 (R u82 Z1332 82) 94),(R Z2298 u47 47),Z3670⟩,⟨Z783,(R (R u94 Z1552 94) u126 126),(R Z2641 u123 123),Z3907⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4024 u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z973 18),Z1955,Z2978⟩,⟨⟨(R u65 Z452 65),(R Z4125 u109 109),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1205,Z2209,Z3463⟩,⟨Z646,Z1394,(R (R Z2379 u109 109) u126 126),Z3759⟩,⟨Z805,(R u98 (R u65 Z1694 65) 98),Z2692,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3952,(R u65 Z29 65),(R u65 Z29 65)⟩,Z826,Z1781,Z2776⟩,⟨⟨Z317,Z4054,Z317,Z317⟩,Z1063,Z2055,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z543,(R Z4152 u126 126),Z543,Z543⟩,Z1231,Z2249,Z3543⟩,⟨(R u94 Z709 94),Z1429,(R Z2485 u128 128),Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3972,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z903 82),(R u98 Z1829 98),Z2878⟩,⟨⟨Z378,Z4073,Z378,Z378⟩,(R u82 Z1114 82),(R Z2112 u109 109),(R u127 Z3260 127)⟩,⟨Z564,(R u18 Z1290 18),Z2269,Z3618⟩,⟨Z768,(R u94 Z1479 94),(R u98 (R u82 Z2587 82) 98),Z3881⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4000,(R Z191 u66 66),(R Z191 u66 66)⟩,Z953,(R u34 Z1918 34),(R u61 Z2919 61)⟩,⟨⟨(R u1 Z420 1),Z4100,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1177 u95 95),Z2170,Z3359⟩,⟨Z617,(R Z1362 u31 31),Z2332,Z3686⟩,⟨Z787,(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z2646 u123 123),Z3913⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4033 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z999 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3001⟩,⟨⟨Z498,(R Z4129 u109 109),Z498,Z498⟩,Z1212,(R Z2219 u123 123),Z3488⟩,⟨Z656,Z1400,(R u127 Z2427 127),Z3763⟩,⟨Z809,(R u98 Z1731 98),Z2699,Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3956,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 (R u1 Z833 1) 18),(R Z1795 u103 103),Z2789⟩,⟨⟨Z329,Z4059,Z329,Z329⟩,Z1070,(R Z2059 u103 103),(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z547,(R Z4157 u126 126),Z547,Z547⟩,Z1262,Z2254,Z3560⟩,⟨Z719,Z1436,Z2513,Z3848⟩⟩,⟨⟨⟨Z139,Z3978,Z139,Z139⟩,(R u82 Z910 82),(R u98 Z1839 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z388,Z4077,Z388,Z388⟩,(R u82 Z1121 82),(R u34 Z2128 34),Z3319⟩,⟨Z595,(R u82 Z1316 82),Z2275,Z3633⟩,⟨(R Z775 u95 95),(R u94 Z1528 94),(R (R Z2619 u55 55) u59 59),Z3898⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4010,(R u1 Z207 1),(R u1 Z207 1)⟩,Z963,(R u98 Z1937 98),Z2958⟩,⟨⟨(R u65 Z434 65),Z4115,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1182,(R (R Z2196 u47 47) u59 59),Z3424⟩,⟨Z621,(R (R Z1367 u31 31) u59 59),Z2342,Z3719⟩,⟨Z791,(R u94 Z1646 94),Z2673,(R Z3917 u126 126)⟩⟩,⟨⟨⟨Z275,Z4039,Z275,Z275⟩,(R u82 Z1009 82),(R u39 Z2014 39),Z3071⟩,⟨⟨Z515,Z4134,Z515,Z515⟩,Z1216,Z2223,Z3495⟩,⟨(R Z668 u109 109),Z1406,(R (R Z2458 u47 47) u64 64),Z3773⟩,⟨Z813,(R u98 Z1737 98),Z2733,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3944,(R u1 Z15 1),(R u1 Z15 1)⟩,Z818,Z1746,(R Z2750 u125 125)⟩,⟨⟨(R Z298 u66 66),Z4045,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1023,Z2026,Z3111⟩,⟨⟨Z524,Z4139,Z524,Z524⟩,Z1224,Z2231,Z3524⟩,⟨(R Z695 u30 30),Z1421,Z2466,Z3791⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3962,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),(R u127 Z2837 127)⟩,⟨⟨Z343,(R Z4064 u126 126),Z343,Z343⟩,(R u18 Z1083 18),Z2065,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z555,Z4162,Z555,Z555⟩,Z1274,Z2259,Z3578⟩,⟨(R (R Z750 u31 31) u47 47),Z1441,(R u34 (R u18 Z2551 18) 34),Z3861⟩⟩,⟨⟨⟨Z176,Z3986,Z176,Z176⟩,Z935,(R u39 Z1854 39),Z2904⟩,⟨⟨Z401,Z4086,Z401,Z401⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2152 98),Z3327⟩,⟨Z608,(R u82 Z1328 82),(R u61 Z2293 61),Z3651⟩,⟨Z780,(R u94 Z1540 94),Z2630,Z3903⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4016 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,Z969,(R u98 Z1948 98),Z2965⟩,⟨⟨(R u65 Z447 65),Z4122,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1192,Z2203,Z3458⟩,⟨Z634,(R (R Z1390 u95 95) u123 123),Z2370,Z3735⟩,⟨Z796,(R u34 (R u1 Z1669 1) 34),Z2682,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3948,(R u65 Z26 65),(R u65 Z26 65)⟩,Z822,(R u39 Z1764 39),Z2755⟩,⟨⟨(R u39 Z310 39),(R Z4049 u126 126),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1053,Z2052,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z539,Z4148,Z539,Z539⟩,Z1228,Z2240,Z3539⟩,⟨Z704,Z1426,Z2479,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3968,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),(R u127 Z2850 127)⟩,⟨⟨(R Z351 u103 103),Z4070,(R Z351 u103 103),(R Z351 u103 103)⟩,(R u82 Z1108 82),Z2093,(R u61 Z3183 61)⟩,⟨⟨Z559,(R Z4166 u126 126),Z559,Z559⟩,Z1285,Z2266,Z3614⟩,⟨Z759,Z1446,(R u98 (R u82 Z2577 82) 98),Z3868⟩⟩,⟨⟨⟨Z186,Z3996,Z186,Z186⟩,Z950,Z1888,(R Z2910 u128 128)⟩,⟨⟨Z405,Z4096,Z405,Z405⟩,Z1162,(R u98 Z2160 98),Z3337⟩,⟨Z614,(R u82 Z1334 82),Z2329,Z3680⟩,⟨Z784,Z1606,(R Z2642 u123 123),(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4025,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z981 18),(R u39 Z1959 39),Z2990⟩,⟨⟨(R Z483 u2 2),(R Z4126 u109 109),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1208,Z2214,Z3464⟩,⟨Z647,Z1395,(R (R Z2380 u109 109) u126 126),Z3760⟩,⟨Z806,(R u98 (R u65 Z1695 65) 98),Z2693,(R Z3930 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3953,(R u65 Z30 65),(R u65 Z30 65)⟩,Z827,Z1792,Z2778⟩,⟨⟨(R u39 Z318 39),(R Z4055 u109 109),(R u39 Z318 39),(R u39 Z318 39)⟩,Z1064,Z2056,(R Z3123 u128 128)⟩,⟨⟨Z544,Z4154,Z544,Z544⟩,Z1234,Z2250,Z3545⟩,⟨(R u94 Z714 94),Z1430,(R Z2486 u128 128),Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3974,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z906 82),(R u98 Z1836 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z384,Z4074,Z384,Z384⟩,(R u82 Z1115 82),(R Z2115 u109 109),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z565,(R u18 Z1297 18),Z2270,Z3619⟩,⟨(R Z771 u95 95),(R u94 Z1481 94),Z2594,Z3895⟩⟩,⟨⟨⟨Z194,Z4006,Z194,Z194⟩,Z960,(R u34 Z1922 34),Z2946⟩,⟨⟨(R u1 Z421 1),(R Z4101 u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1179 u95 95),(R (R Z2191 u47 47) u59 59),Z3395⟩,⟨Z618,(R (R Z1363 u31 31) u59 59),Z2333,Z3688⟩,⟨Z788,(R (R Z1631 u31 31) u64 64),Z2647,Z3914⟩⟩,⟨⟨⟨Z244,Z4034,Z244,Z244⟩,(R u82 Z1000 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3007⟩,⟨⟨(R Z509 u66 66),(R Z4130 u109 109),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1213,(R Z2220 u123 123),Z3489⟩,⟨Z658,Z1401,(R (R Z2430 u103 103) u109 109),Z3764⟩,⟨Z810,(R u98 Z1732 98),Z2700,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3957,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 (R u1 Z836 1) 18),(R Z1798 u103 103),Z2795⟩,⟨⟨Z331,Z4060,Z331,Z331⟩,Z1072,(R Z2060 u103 103),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z548,Z4158,Z548,Z548⟩,Z1265,Z2255,Z3561⟩,⟨Z724,Z1437,Z2525,Z3849⟩⟩,⟨⟨⟨Z141,Z3979,Z141,Z141⟩,(R u82 Z912 82),(R u98 Z1840 98),Z2891⟩,⟨⟨Z394,(R Z4078 u126 126),Z394,Z394⟩,Z1129,(R u34 Z2137 34),Z3321⟩,⟨Z596,(R u94 (R u82 Z1319 82) 94),(R u61 Z2282 61),Z3635⟩,⟨(R Z776 u95 95),(R u94 Z1529 94),(R (R Z2620 u55 55) u59 59),Z3899⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4011,(R u1 Z211 1),(R u1 Z211 1)⟩,Z964,(R u98 Z1938 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),Z4117,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1184,Z2197,Z3439⟩,⟨Z622,Z1369,Z2343,Z3721⟩,⟨Z792,(R (R Z1657 u95 95) u128 128),Z2678,Z3918⟩⟩,⟨⟨⟨Z276,(R Z4040 u109 109),Z276,Z276⟩,(R u82 Z1010 82),(R u39 Z2016 39),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z518,Z4135,Z518,Z518⟩,Z1217,Z2224,Z3496⟩,⟨(R Z669 u109 109),Z1411,(R (R Z2459 u47 47) u64 64),Z3774⟩,⟨Z814,(R u98 Z1739 98),Z2736,(R Z3939 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3945,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z819,(R u39 Z1751 39),(R Z2751 u125 125)⟩,⟨⟨Z300,Z4046,Z300,Z300⟩,Z1048,Z2030,Z3112⟩,⟨⟨Z529,(R Z4140 u126 126),Z529,Z529⟩,Z1225,Z2233,Z3525⟩,⟨(R Z697 u30 30),Z1423,Z2468,Z3792⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3964,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1812 34),(R u127 Z2841 127)⟩,⟨⟨(R Z348 u103 103),Z4066,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u18 Z1089 18),Z2076,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z556,Z4163,Z556,Z556⟩,Z1277,Z2261,Z3579⟩,⟨Z751,Z1442,(R u34 (R u18 Z2557 18) 34),Z3862⟩⟩,⟨⟨⟨Z177,Z3987,Z177,Z177⟩,Z940,(R u39 Z1866 39),(R Z2906 u128 128)⟩,⟨⟨Z402,Z4090,Z402,Z402⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2154 98),Z3328⟩,⟨Z610,(R u82 Z1329 82),(R u61 Z2295 61),Z3661⟩,⟨Z781,(R (R u94 Z1548 94) u126 126),Z2633,Z3904⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4019,(R u65 Z227 65),(R u65 Z227 65)⟩,Z970,(R u98 Z1949 98),Z2966⟩,⟨⟨(R u65 Z449 65),(R Z4123 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1201,Z2205,Z3460⟩,⟨Z643,(R (R Z1392 u95 95) u123 123),(R (R Z2376 u109 109) u126 126),Z3756⟩,⟨Z797,(R u98 (R u65 Z1689 65) 98),Z2690,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3950,(R u65 Z27 65),(R u65 Z27 65)⟩,Z823,Z1770,Z2767⟩,⟨⟨(R u39 Z315 39),Z4050,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1057,Z2053,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z541,Z4150,Z541,Z541⟩,Z1229,Z2241,Z3540⟩,⟨(R u94 Z705 94),Z1427,(R Z2482 u128 128),Z3826⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3970,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z901 82),(R u98 Z1827 98),(R Z2855 u103 103)⟩,⟨⟨(R Z352 u103 103),Z4071,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u82 Z1109 82),Z2094,(R u61 Z3185 61)⟩,⟨⟨Z560,(R Z4167 u126 126),Z560,Z560⟩,Z1286,Z2267,Z3616⟩,⟨Z763,Z1447,(R u98 (R u82 Z2583 82) 98),Z3874⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3997 u109 109),(R Z188 u66 66),(R Z188 u66 66)⟩,Z951,(R (R Z1900 u103 103) u109 109),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z414 1),Z4097,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1168,(R u98 Z2161 98),Z3339⟩,⟨Z615,Z1341,Z2330,Z3683⟩,⟨Z785,(R (R (R Z1628 u30 30) u31 31) u64 64),(R Z2644 u123 123),Z3909⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4027,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z997 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2994⟩,⟨⟨Z486,(R Z4127 u109 109),Z486,Z486⟩,Z1210,(R Z2217 u123 123),Z3465⟩,⟨Z650,Z1397,(R u127 Z2414 127),Z3761⟩,⟨Z807,(R u34 (R Z1729 u2 2) 34),Z2696,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3954,(R u65 Z31 65),(R u65 Z31 65)⟩,Z828,(R Z1793 u103 103),Z2782⟩,⟨⟨(R u39 Z320 39),Z4056,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1065,Z2057,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z545,Z4155,Z545,Z545⟩,Z1235,Z2252,Z3546⟩,⟨Z715,Z1432,(R Z2487 u128 128),Z3831⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3975,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z907 82),(R u98 Z1837 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z385,Z4075,Z385,Z385⟩,(R u94 (R u82 Z1119 82) 94),Z2117,Z3317⟩,⟨Z588,(R u18 Z1302 18),Z2271,Z3620⟩,⟨(R Z773 u95 95),(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3896⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4008,(R u1 Z205 1),(R u1 Z205 1)⟩,Z961,(R u98 Z1932 98),Z2947⟩,⟨⟨(R u1 Z423 1),(R Z4102 u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1180 u95 95),(R (R Z2193 u47 47) u59 59),Z3399⟩,⟨Z619,(R (R Z1364 u31 31) u59 59),Z2339,Z3706⟩,⟨Z789,(R u94 Z1643 94),Z2652,Z3915⟩⟩,⟨⟨⟨Z249,Z4035,Z249,Z249⟩,(R u82 Z1007 82),Z2011,(R Z3016 u126 126)⟩,⟨⟨(R Z510 u66 66),(R Z4131 u109 109),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1214,(R Z2221 u123 123),Z3491⟩,⟨(R Z666 u109 109),Z1402,Z2435,Z3765⟩,⟨Z811,(R u98 Z1735 98),Z2710,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3958,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),(R Z2804 u126 126)⟩,⟨⟨Z332,Z4061,Z332,Z332⟩,Z1074,(R Z2061 u103 103),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z550,Z4159,Z550,Z550⟩,Z1268,Z2256,Z3572⟩,⟨(R (R Z747 u31 31) u47 47),Z1438,Z2537,Z3854⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3980 u126 126),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z914 82),(R u98 Z1841 98),Z2897⟩,⟨⟨Z396,Z4082,Z396,Z396⟩,Z1135,(R u98 Z2145 98),Z3323⟩,⟨Z597,(R u82 Z1322 82),(R u61 Z2284 61),Z3639⟩,⟨Z777,(R u94 Z1532 94),Z2623,Z3900⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4012,(R u1 Z212 1),(R u1 Z212 1)⟩,Z965,(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4119,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1187,Z2198,Z3445⟩,⟨Z628,Z1375,Z2344,Z3722⟩,⟨Z793,(R u34 (R u1 Z1663 1) 34),Z2679,Z3919⟩⟩,⟨⟨⟨Z287,Z4041,Z287,Z287⟩,(R u82 Z1011 82),(R u39 Z2019 39),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z519,Z4136,Z519,Z519⟩,Z1218,Z2228,Z3506⟩,⟨(R Z670 u109 109),Z1413,(R (R Z2460 u47 47) u64 64),Z3784⟩,⟨Z815,(R u98 Z1740 98),Z2739,Z3940⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
