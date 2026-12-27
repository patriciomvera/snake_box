import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3178845) (lf 155655) (lf 155655)) (lf 53328528744465) (lf 12027736550504451858438) (lf 127558852821158)) (node (node (lf 25839664226311) (lf 3408255) (lf 25839664226311) (lf 25839664226311)) (lf 58827831877675) (lf 6510223437) (lf 1080994218401956012)) (node (node (lf 99516339626131) (lf 126456320278586) (lf 99516339626131) (lf 99516339626131)) (lf 132503030800529) (lf 14832803989) (lf 1693423836756508728)) (node (lf 87421711769739) (lf 136901614297269) (lf 123709890977997) (lf 3260709))) (node (node (node (lf 11208302727) (lf 3408231) (lf 11208302727) (lf 11208302727)) (lf 434217) (lf 1712329) (lf 132506789404873)) (node (node (lf 96217938911371) (lf 85772107743256) (lf 96217938911371) (lf 96217938911371)) (lf 1053937981860438154) (lf 132505178579089) (lf 132506990739632)) (node (node (lf 30238650327047) (lf 123159932829786) (lf 30238650327047) (lf 30238650327047)) (lf 133603213615283) (lf 16711950551) (lf 139104597410012)) (node (lf 8043618171440365453450) (lf 1414162721943142426) (lf 8265136760400524181660) (lf 3162419))) (node (node (node (lf 900812294652502150) (lf 3244397) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005338443943) (lf 129207314768011) (lf 1630361895557480490)) (node (node (lf 97317584773263) (lf 123155772080156) (lf 97317584773263) (lf 97317584773263)) (lf 15906250925) (lf 63228026216531) (lf 134156727894194)) (node (node (lf 31338296188951) (lf 136355146301546) (lf 31338296188951) (lf 31338296188951)) (lf 12416622771) (lf 1794139) (lf 3195139)) (node (lf 8117288054694580748428) (lf 11658900734476825231388) (lf 70925010313297) (lf 3178813))) (node (node (node (lf 11476885643) (lf 3277173) (lf 11476885643) (lf 11476885643)) (lf 7046832169) (lf 14832771277) (lf 68727060930605)) (node (node (lf 3422740499) (lf 138549069316126) (lf 3422740499) (lf 3422740499)) (lf 11745452199) (lf 981902380739747986) (lf 136905641320661)) (node (lf 50029859676187) (lf 1396146674501730326) (lf 990912328639266970) (lf 3522841)) (node (lf 88521357615247) (lf 102266796621982) (lf 15705358563) (lf 3490127)))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (lf 88521357631633) (lf 126458200129735) (lf 1908841)) (node (node (lf 25840603750411) (lf 3539327) (lf 25840603750411) (lf 25840603750411)) (lf 58827831861259) (lf 5436416017) (lf 62129722695729)) (node (node (lf 954862087250813074) (lf 136351925076026) (lf 954862087250813074) (lf 954862087250813074)) (lf 32439284441139) (lf 1540282755446358086) (lf 2072701)) (node (lf 102814874558603) (lf 136901614280857) (lf 121510733455517) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3539303) (lf 13355835527) (lf 13355835527)) (lf 1482925) (lf 15638012041) (lf 128108608430249)) (node (node (lf 783713206245908614) (lf 1245208) (lf 783713206245908614) (lf 783713206245908614)) (lf 3288703019) (lf 132506252353681) (lf 1990771)) (node (node (lf 87421443301523) (lf 136354072559706) (lf 87421443301523) (lf 87421443301523)) (lf 133603213598867) (lf 16711868569) (lf 1139544861982818492)) (node (lf 51129505521691) (lf 103916399648939) (lf 9298167940976408625308) (lf 3424567))) (node (node (node (lf 2885804043) (lf 3375473) (lf 2885804043) (lf 2885804043)) (lf 127005875364007) (lf 128657491845258) (lf 129758144512202)) (node (node (lf 114910844559501) (lf 138548935098396) (lf 114910844559501) (lf 114910844559501)) (lf 8707709976289488486540) (lf 12470404365078758055954) (lf 2007157)) (node (lf 84122774184073) (lf 12685090997) (lf 12765570287955625001034) (lf 3293443)) (node (lf 8117414157133615890572) (lf 139100906021037) (lf 106390194929471084095471648) (lf 3178821))) (node (node (node (lf 9887797121271134789642) (lf 3375481) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11342766217) (lf 14832738445) (lf 13429788193594314162220)) (node (node (lf 5570453523) (lf 1490998) (lf 5570453523) (lf 5570453523)) (lf 26941189365777) (lf 6241820755) (lf 134706483601589)) (node (lf 50029725442059) (lf 12282388631) (lf 53332555817037) (lf 3440927)) (node (lf 10671579279) (lf 1679561) (lf 57731273482311) (lf 3293523)))) (node (node (node (node (lf 2617368583) (lf 3490145) (lf 2617368583) (lf 2617368583)) (lf 123705863954577) (lf 5436416071) (lf 66527500755017)) (node (node (lf 2080497671) (lf 102264245534736) (lf 2080497671) (lf 2080497671)) (lf 102815948431499) (lf 62128917192781) (lf 13577380161132188991536)) (node (node (lf 17044108140551) (lf 1835104) (lf 17044108140551) (lf 17044108140551)) (lf 32439284424723) (lf 14430134471) (lf 68726792364093)) (node (lf 120407194820755) (lf 1531963) (lf 139103322218709) (lf 3457325))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628003282983) (lf 58829979623499) (lf 1080992019110232232)) (node (node (lf 26940249612303) (lf 126454038577176) (lf 26940249612303) (lf 26940249612303)) (lf 7315267629) (lf 1080987069898653840) (lf 1666395641519816786)) (node (node (lf 118208171548823) (lf 131956428636256) (lf 118208171548823) (lf 118208171548823)) (lf 1089973376486105234) (lf 16711950537) (lf 8658067577)) (node (lf 103914654638235) (lf 846779546229620890) (lf 6510338079) (lf 3211577))) (node (node (node (lf 5033517067) (lf 3506545) (lf 5033517067) (lf 5033517067)) (lf 1035927981531660455) (lf 7315497035) (lf 129207784521898)) (node (node (lf 7674638247921714299016) (lf 117658348077086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1360113478899417126) (lf 133605092925651) (lf 68727329415253)) (node (lf 10268876937) (lf 16443154581) (lf 121510733439179) (lf 3449251)) (node (lf 18144022421519) (lf 851282596235411612) (lf 15101206689) (lf 3293509))) (node (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (lf 15637815465) (lf 5436432399) (lf 139104127639757)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 11215841098488869093392) (lf 1745107) (lf 1135043461982863540)) (node (lf 32437673615371) (lf 1515577) (lf 68725718605853) (lf 3178785)) (node (lf 18144022470673) (lf 1630279) (lf 1612345848116297766) (lf 3473751)))) (node (node (node (node (lf 4765048839) (lf 3228003) (lf 4765048839) (lf 4765048839)) (lf 123705863905425) (lf 14027399367) (lf 13282160193960348811304)) (node (node (lf 96216999387275) (lf 128652524994576) (lf 96216999387275) (lf 96216999387275)) (lf 129205167055019) (lf 62127843385361) (lf 132507057856689)) (node (node (lf 47832447000599) (lf 1982578) (lf 47832447000599) (lf 47832447000599)) (lf 11289668611578937106450) (lf 15101255893) (lf 14020102025498287898684)) (node (lf 120409073868939) (lf 32439015923739) (lf 139103322218653) (lf 3457327))) (node (node (node (lf 92918464454791) (lf 3457387) (lf 92918464454791) (lf 92918464454791)) (lf 56628003266567) (lf 12175328519691929477130) (lf 59930564976683)) (node (node (lf 82208726765350394861289480) (lf 86871887822876) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12684992683) (lf 63227757764691) (lf 134706483716307)) (node (node (lf 118208171532435) (lf 131956831289446) (lf 118208171532435) (lf 118208171532435)) (lf 7852171315) (lf 1117015867253227720) (lf 8658034785)) (node (lf 121508719730843) (lf 33539064438813) (lf 778327) (lf 3440955))) (node (node (node (lf 13624254603) (lf 3506547) (lf 13624254603) (lf 13624254603)) (lf 3288670247) (lf 14027432139) (lf 62129722712109)) (node (node (lf 1204243) (lf 128653464518686) (lf 1204243) (lf 1204243)) (lf 97318524510375) (lf 133605361377491) (lf 13724918087124272185396)) (node (lf 1269787) (lf 31339772698647) (lf 120960977617098) (lf 3383707)) (node (lf 10551960966121102983182) (lf 1532063) (lf 194620672491619) (lf 3359055))) (node (node (node (lf 774704907479523466) (lf 3416479) (lf 774704907479523466) (lf 774704907479523466)) (lf 8560118009301034123400) (lf 1504253957957566478) (lf 139104396091565)) (node (node (lf 14161436819) (lf 138550679928886) (lf 14161436819) (lf 14161436819)) (lf 97318524493969) (lf 1810645) (lf 2039929)) (node (lf 50031738707979) (lf 66524279136281) (lf 68725987057693) (lf 3293473)) (node (lf 53328528793617) (lf 6912925767) (lf 128108608643239) (lf 3391835))))) (node (node (node (node (node (lf 141838208024582) (lf 3244381) (lf 141838208024582) (lf 141838208024582)) (lf 10625473221738958618640) (lf 127008023060679) (lf 1044962122311188646)) (node (node (lf 25840603766799) (lf 3441023) (lf 25840603766799) (lf 25840603766799)) (lf 32438747488267) (lf 7583965261) (lf 1135037413930401964)) (node (node (lf 117108525670547) (lf 128655343566906) (lf 117108525670547) (lf 117108525670547)) (lf 797232803100295312) (lf 16443416725) (lf 16712114409)) (node (lf 120407194837147) (lf 101717107875993) (lf 139103322218715) (lf 3309861))) (node (node (node (lf 13355786375) (lf 3424615) (lf 13355786375) (lf 13355786375)) (lf 160532187676712) (lf 15638077641) (lf 132506789404841)) (node (node (lf 96217938911367) (lf 86871619387416) (lf 96217938911367) (lf 96217938911367)) (lf 1053944578930204810) (lf 132506252353737) (lf 132506990543024)) (node (node (lf 47830836371463) (lf 126458467762266) (lf 47830836371463) (lf 47830836371463)) (lf 133602810945683) (lf 15101255833) (lf 139104597409980)) (node (lf 8043618172539877081226) (lf 12685107379) (lf 9298167940976811344028) (lf 3277107))) (node (node (node (lf 900812294652559497) (lf 3309933) (lf 900812294652559497) (lf 900812294652559497)) (lf 100616656707719) (lf 128657491853515) (lf 130307900334283)) (node (node (lf 97316510998665) (lf 126454307012636) (lf 97316510998665) (lf 97316510998665)) (lf 12684992653) (lf 50033618214931) (lf 134156727763122)) (node (node (lf 10330320810210796666888) (lf 138554169589866) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12685058227) (lf 51133398278219) (lf 3227907)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 53332555735073) (lf 3309885))) (node (node (node (lf 13624369291) (lf 3309941) (lf 13624369291) (lf 13624369291)) (lf 7046897705) (lf 15906513101) (lf 68726792233005)) (node (node (lf 5570224147) (lf 1425454) (lf 5570224147) (lf 5570224147)) (lf 11745452175) (lf 1089988771796639890) (lf 136905641320629)) (node (lf 32437539397651) (lf 1396146124410372118) (lf 120410617757850) (lf 3244315)) (node (lf 10805829787) (lf 630857) (lf 16242229475) (lf 3539279)))) (node (node (node (node (lf 9799024774) (lf 3375457) (lf 9799024774) (lf 9799024774)) (lf 123705863954589) (lf 117661167575174) (lf 66528037642343)) (node (node (lf 2080497675) (lf 83572547584016) (lf 2080497675) (lf 2080497675)) (lf 10994520702001000833034) (lf 7584096337) (lf 70926084186193)) (node (node (lf 1237015) (lf 138550948364346) (lf 1237015) (lf 1237015)) (lf 63225610018867) (lf 1540282755446358038) (lf 68727329366109)) (node (lf 120407060603019) (lf 136901614182553) (lf 139103053766861) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (lf 12081004712) (lf 1663051) (lf 136905372803273)) (node (node (lf 783713206178758790) (lf 117657945423896) (lf 783713206178758790) (lf 783713206178758790)) (lf 4094009387) (lf 1080987069898653896) (lf 64329148555315)) (node (node (lf 100615582834835) (lf 138553095848026) (lf 100615582834835) (lf 100615582834835)) (lf 837769598330101906) (lf 16711950549) (lf 1139544861982818492)) (node (lf 51131384569883) (lf 12550824107) (lf 6510338139) (lf 3473719))) (node (node (node (lf 5033287691) (lf 3408241) (lf 5033287691) (lf 5033287691)) (lf 127005338427527) (lf 1679437) (lf 129758144512170)) (node (node (lf 114910844690577) (lf 100066161770526) (lf 114910844690577) (lf 114910844690577)) (lf 1433647) (lf 12470512451469814947858) (lf 68727597867123)) (node (lf 10268893333) (lf 16443187381) (lf 12765570287955625000986) (lf 3326211)) (node (lf 1302559) (lf 139100906021021) (lf 12987084341976450596896) (lf 3195205))) (node (node (node (lf 86321394720907) (lf 3424633) (lf 86321394720907) (lf 86321394720907)) (lf 15637749927) (lf 15906480269) (lf 139104396091627)) (node (node (lf 10403094675) (lf 117659958689846) (lf 10403094675) (lf 10403094675)) (lf 62125695688749) (lf 7852433491) (lf 139104933028053)) (node (lf 50031738724379) (lf 100617327796375) (lf 68725987057755) (lf 3473695)) (node (lf 720663361889681550) (lf 1745097) (lf 57731273482279) (lf 3342675)))) (node (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (lf 88521223381137) (lf 7047028807) (lf 66527500754985)) (node (node (lf 3154239495) (lf 1179664) (lf 3154239495) (lf 3154239495)) (lf 129205167038635) (lf 53331750395921) (lf 13577380161132188794928)) (node (node (lf 30238650343447) (lf 1884262) (lf 30238650343447) (lf 30238650343447)) (lf 63225878470707) (lf 14430134423) (lf 14020102025498824900700)) (node (lf 102815008776331) (lf 33539064487979) (lf 123709890928797) (lf 3359023))) (node (node (node (lf 13745036271623) (lf 3359083) (lf 13745036271623) (lf 13745036271623)) (lf 56628540153895) (lf 7181393995) (lf 1117020816129196200)) (node (node (lf 44532435656719) (lf 131951596797976) (lf 44532435656719) (lf 44532435656719)) (lf 7315365933) (lf 1080987069898621072) (lf 1666395641519816754)) (node (node (lf 100615582834823) (lf 136354475212896) (lf 100615582834823) (lf 100615582834823)) (lf 1482805) (lf 15101141145) (lf 8658067569)) (node (lf 121506840682651) (lf 1548349) (lf 6376087639) (lf 3277113))) (node (node (node (lf 9597722763) (lf 3539313) (lf 9597722763) (lf 9597722763)) (lf 1035923583082487942) (lf 6241787981) (lf 1941613)) (node (node (lf 7674638256168252850316) (lf 119857371365406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1360113478899417102) (lf 118211795902611) (lf 68727329415221)) (node (lf 12416393365) (lf 1499191) (lf 121510733439131) (lf 3482023)) (node (lf 17044242358287) (lf 1135011022429913260) (lf 123709823778976) (lf 3342661))) (node (node (node (lf 112710479126669) (lf 3219847) (lf 112710479126669) (lf 112710479126669)) (lf 12416524425) (lf 5436399631) (lf 139104127639725)) (node (node (lf 12013723795) (lf 128655075131446) (lf 12013723795) (lf 12013723795)) (lf 11216124826914660876304) (lf 14832804051) (lf 1117027414004367540)) (node (lf 50029859659787) (lf 31339772813337) (lf 68725987057749) (lf 3211553)) (node (lf 53328528793629) (lf 5839069255) (lf 1612345848116068390) (lf 3490135)))) (node (node (node (node (lf 79187223900077411688054791) (lf 3309923) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 725166411895472272) (lf 1646791) (lf 13282196222757367775272)) (node (node (lf 87420906365063) (lf 131951059927056) (lf 87420906365063) (lf 87420906365063)) (lf 129204361715851) (lf 62128917192721) (lf 132507057660081)) (node (node (lf 30238650327059) (lf 2031736) (lf 30238650327059) (lf 30238650327059)) (lf 11289920813158069854226) (lf 16711868629) (lf 139104664527069)) (node (lf 6862900449933387776138) (lf 1414163272303001642) (lf 139103053717661) (lf 3506479))) (node (node (node (lf 92919001325703) (lf 3506539) (lf 92919001325703) (lf 92919001325703)) (lf 56628540137479) (lf 129207314784459) (lf 1630362445917470794)) (node (node (lf 82209907356971112272592904) (lf 102265050841116) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 15906218155) (lf 47834460741651) (lf 134706483716275)) (node (node (lf 118208171532423) (lf 133056342933606) (lf 118208171532423) (lf 118208171532423)) (lf 4094107701) (lf 1008923978503880856) (lf 8657969249)) (node (lf 121506840682637) (lf 68723570860077) (lf 6376054815) (lf 3473723))) (node (node (node (lf 10403045515) (lf 3539315) (lf 10403045515) (lf 10403045515)) (lf 3825541159) (lf 14832738507) (lf 68726792478797)) (node (node (lf 1812111379) (lf 131951999451166) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 120410953375891) (lf 13724936101522781667380)) (node (lf 17044376608787) (lf 30239992635415) (lf 990912328639266970) (lf 3522823)) (node (lf 10551960966121102950414) (lf 1499311) (lf 194621209362531) (lf 3408207))) (node (node (node (lf 918828891648401546) (lf 3473789) (lf 918828891648401546) (lf 918828891648401546)) (lf 1400875) (lf 1504253957957533710) (lf 132507057627309)) (node (node (lf 7748434236364146507923) (lf 1523770) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849705) (lf 2007253) (lf 1693423836756607080)) (node (lf 85231410240267290920763402) (lf 11511025036863824265240) (lf 105180088500219139439820828) (lf 3178789)) (node (lf 18143888220177) (lf 5839052807) (lf 128108608413863) (lf 3440987))))) (node (node (node (node (node (lf 1138823) (lf 3293533) (lf 1138823) (lf 1138823)) (lf 10625756950164750401552) (lf 118210990497927) (lf 127558852591782)) (node (node (lf 2080514063) (lf 3473791) (lf 2080514063) (lf 2080514063)) (lf 58827831894059) (lf 6510223433) (lf 1135039063399170220)) (node (node (lf 99516339658901) (lf 131953878499386) (lf 99516339658901) (lf 99516339658901)) (lf 1080961229026328744) (lf 1761367) (lf 16712114361)) (node (lf 102814874558611) (lf 136901614297257) (lf 123709890977949) (lf 3326245))) (node (node (node (lf 10134610055) (lf 3457383) (lf 10134610055) (lf 10134610055)) (lf 1417385) (lf 1908937) (lf 136904835915977)) (node (node (lf 783705509597364358) (lf 100065759117336) (lf 783705509597364358) (lf 783705509597364358)) (lf 1053944579064422538) (lf 123709085524113) (lf 132506722107568)) (node (node (lf 47832447049751) (lf 128657491050586) (lf 47832447049751) (lf 47832447049751)) (lf 133603213631667) (lf 16711868617) (lf 139104597278908)) (node (lf 1286173) (lf 12685107371) (lf 9298167940976811278492) (lf 3359031))) (node (node (node (lf 1138699) (lf 3342701) (lf 1138699) (lf 1138699)) (lf 127005875314855) (lf 119860459298954) (lf 130307900137643)) (node (node (lf 114908697043081) (lf 128653330300956) (lf 114908697043081) (lf 114908697043081)) (lf 15906349229) (lf 63227757748243) (lf 1099011914909499570)) (node (node (lf 10330428900450345598996) (lf 136355548954736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12148170901) (lf 51133398278171) (lf 3260675)) (node (lf 8117414157133615939724) (lf 139100906021045) (lf 12987084341976450695248) (lf 3350935))) (node (node (node (lf 13624500363) (lf 3342709) (lf 13624500363) (lf 13624500363)) (lf 11879653543) (lf 14027432077) (lf 13429734148749316948012)) (node (node (lf 3422773267) (lf 136351119769646) (lf 3422773267) (lf 3422773267)) (lf 792729753094504590) (lf 1089990970819895442) (lf 139104664576213)) (node (lf 50029725442067) (lf 12416639155) (lf 1810525) (lf 3359007)) (node (lf 10805829775) (lf 696393) (lf 16242262243) (lf 3162451)))) (node (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (lf 88521357598865) (lf 126457260597382) (lf 62129454243913)) (node (node (lf 3154239499) (lf 85771570872336) (lf 3154239499) (lf 3154239499)) (lf 10994736881380184383498) (lf 6510223377) (lf 62129722499121)) (node (node (lf 17044108140563) (lf 1753174) (lf 17044108140563) (lf 17044108140563)) (lf 63225878454323) (lf 1540282755446259734) (lf 68727329366077)) (node (lf 120409073885339) (lf 833265998702641304) (lf 121510733389981) (lf 3326247))) (node (node (node (lf 13355901063) (lf 3211625) (lf 13355901063) (lf 13355901063)) (lf 1368103) (lf 6107537483) (lf 136905372803241)) (node (node (lf 1187857) (lf 119856968712216) (lf 1187857) (lf 1187857)) (lf 7315234859) (lf 1008921229187940496) (lf 64329148424243)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 1089973376620331187) (lf 15101239449) (lf 1056863)) (node (lf 51131384602653) (lf 12550824091) (lf 6510338135) (lf 3506487))) (node (node (node (lf 2885902347) (lf 3457393) (lf 2885902347) (lf 2885902347)) (lf 127005875298439) (lf 5436448843) (lf 129758144315562)) (node (node (lf 6493974569610265067656) (lf 102265185058846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941189316623) (lf 12470512453668838203410) (lf 66528306159701)) (node (lf 10805780631) (lf 12685058197) (lf 12765570287955624935450) (lf 3350935)) (node (lf 18144022454295) (lf 139100905971869) (lf 15101305041) (lf 3227973))) (node (node (node (lf 95117487743115) (lf 3449251) (lf 95117487743115) (lf 95117487743115)) (lf 12416589993) (lf 8707854109071898132620) (lf 132507057873101)) (node (node (lf 12013707411) (lf 119858981978166) (lf 12013707411) (lf 12013707411)) (lf 62125695688745) (lf 7852499029) (lf 139104933028021)) (node (lf 32437673615379) (lf 12282290327) (lf 53332555816989) (lf 3490079)) (node (lf 1318945) (lf 1745101) (lf 57731273252903) (lf 3408215)))) (node (node (node (node (lf 2617434119) (lf 3539297) (lf 2617434119) (lf 2617434119)) (lf 123705863938201) (lf 7047094345) (lf 66528037642313)) (node (node (lf 3154370575) (lf 119856431841296) (lf 3154370575) (lf 3154370575)) (lf 129204227498123) (lf 62127843418129) (lf 13577380161131920359472)) (node (node (lf 47830836387863) (lf 1917034) (lf 47830836387863) (lf 47830836387863)) (lf 63225610002451) (lf 118211661586583) (lf 14020102025498824900668)) (node (lf 120407194820747) (lf 33539064487963) (lf 139103322218701) (lf 3408175))) (node (node (node (lf 40133852274697) (lf 3391851) (lf 40133852274697) (lf 40133852274697)) (lf 30239724199943) (lf 6107521035) (lf 1117024664621220008)) (node (node (lf 44533509398543) (lf 136349643374616) (lf 44533509398543) (lf 44533509398543)) (lf 90673421238059478307651596) (lf 1728595) (lf 1666395641519685682)) (node (node (lf 118207768879239) (lf 138553498501216) (lf 118207768879239) (lf 118207768879239)) (lf 4094074931) (lf 16711950489) (lf 8658067553)) (node (lf 103914386186389) (lf 33539064504349) (lf 778331) (lf 3359035))) (node (node (node (lf 10403029131) (lf 3391859) (lf 10403029131) (lf 10403029131)) (lf 1035927981531652230) (lf 7315529805) (lf 68727060930667)) (node (node (lf 7674638256168252850312) (lf 123155906297886) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1360113478899384334) (lf 133605361361107) (lf 68727597867093)) (node (lf 10805780617) (lf 31339772796967) (lf 121510733373595) (lf 3514795)) (node (lf 86441664234464075638292494) (lf 1532087) (lf 1859683) (lf 3342663))) (node (node (node (lf 112711552868493) (lf 3375485) (lf 112711552868493) (lf 112711552868493)) (lf 15637881001) (lf 5033746447) (lf 130307900154029)) (node (node (lf 12013756563) (lf 131953610063926) (lf 12013756563) (lf 12013756563)) (lf 97318524526737) (lf 16443416787) (lf 1135041812513849524)) (node (lf 50031738740763) (lf 66524279136309) (lf 53332555767837) (lf 3244321)) (node (lf 18144022437905) (lf 6912811079) (lf 1612345298024710182) (lf 3539287)))) (node (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (lf 1008894837821505688) (lf 15638012103) (lf 13282196226605859799080)) (node (node (lf 96216999387271) (lf 136349106503696) (lf 96216999387271) (lf 96216999387271)) (lf 129205167022219) (lf 132506252353741) (lf 132506789224625)) (node (node (lf 47830836371475) (lf 2064508) (lf 47830836371475) (lf 47830836371475)) (lf 11289920815357093109778) (lf 14430150809) (lf 139104664395965)) (node (lf 8043618172539944263826) (lf 1414163272303001626) (lf 139103053652125) (lf 3522863))) (node (node (node (lf 92919001391241) (lf 3539307) (lf 92919001391241) (lf 92919001391241)) (lf 10847144907794660253702) (lf 120410282221707) (lf 1630362445917470762)) (node (node (lf 97316511015053) (lf 1277980) (lf 97316511015053) (lf 97316511015053)) (lf 12685025453) (lf 63228026200147) (lf 133605898215603)) (node (node (lf 118209782145159) (lf 136354877866086) (lf 118209782145159) (lf 118209782145159)) (lf 7852204085) (lf 1117010369560772760) (lf 3162371)) (node (lf 121508719763613) (lf 68723570860061) (lf 778271) (lf 3506491))) (node (node (node (lf 11476787339) (lf 3178869) (lf 11476787339) (lf 11476787339)) (lf 7046766631) (lf 15906480331) (lf 68726792478765)) (node (node (lf 3422724115) (lf 133051511095326) (lf 3422724115) (lf 3422724115)) (lf 11879702695) (lf 133605092909203) (lf 13724936103172250435636)) (node (lf 17044376608779) (lf 1396146674501828646) (lf 120960977617050) (lf 3244301)) (node (lf 10551960965571011592206) (lf 1499295) (lf 194621209395299) (lf 3440975))) (node (node (node (lf 918828892453707914) (lf 3359103) (lf 918828892453707914) (lf 918828892453707914)) (lf 32438747504683) (lf 1504253957554880526) (lf 139104127393965)) (node (node (lf 15944596496403) (lf 119859250413626) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849681) (lf 1745045) (lf 13872528070710125199416)) (node (lf 85232590957988797898440714) (lf 11511308765289616048152) (lf 105181121517887267174711324) (lf 3195173)) (node (lf 53328528777241) (lf 6912794631) (lf 127008828350631) (lf 3473755))))) (node (node (node (node (node (lf 1204359) (lf 3342685) (lf 1204359) (lf 1204359)) (lf 88521357631641) (lf 127008023044231) (lf 127008761233574)) (node (node (lf 3154255887) (lf 3506559) (lf 3154255887) (lf 3154255887)) (lf 58827026554891) (lf 7583965257) (lf 1974385)) (node (node (lf 117108525703317) (lf 133053390143546) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 47834326425623) (lf 136905574121656)) (node (lf 120407060603027) (lf 136901614297241) (lf 139103053766869) (lf 3162407))) (node (node (node (lf 11208351879) (lf 3506535) (lf 11208351879) (lf 11208351879)) (lf 1482921) (lf 1646729) (lf 136904835915945)) (node (node (lf 783713206245908618) (lf 102264782405656) (lf 783713206245908618) (lf 783713206245908618)) (lf 1417261) (lf 132505178546321) (lf 1085497268139327664)) (node (node (lf 47832446984199) (lf 131956025983066) (lf 47832446984199) (lf 47832446984199)) (lf 133602945163411) (lf 14430052505) (lf 139104060407996)) (node (lf 33537319477275) (lf 12685107355) (lf 9298154428528259072156) (lf 3408183))) (node (node (node (lf 1812062219) (lf 3285391) (lf 1812062219) (lf 1812062219)) (lf 127004935774343) (lf 128656552321162) (lf 129207851638955)) (node (node (lf 97317584773261) (lf 136349911810076) (lf 97317584773261) (lf 97317584773261)) (lf 15906218125) (lf 63228026183699) (lf 133605831098546)) (node (node (lf 10330428900450345598984) (lf 138555109113976) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 16443154611) (lf 51133398212635) (lf 3285391)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 12987084341976450695200) (lf 3547567))) (node (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416524455) (lf 15906611405) (lf 13429788191944845393964)) (node (node (lf 5570256915) (lf 102266795671606) (lf 5570256915) (lf 5570256915)) (lf 1450033) (lf 1744981) (lf 139104664576181)) (node (lf 32437539397643) (lf 12282388647) (lf 53332555817045) (lf 3408159)) (node (lf 10671579287) (lf 178126521466952) (lf 1892455) (lf 3277139)))) (node (node (node (node (lf 1543626759) (lf 3473761) (lf 1543626759) (lf 1543626759)) (lf 123705863954585) (lf 1646665) (lf 62129454243881)) (node (node (lf 25840603750407) (lf 86871082516496) (lf 25840603750407) (lf 25840603750407)) (lf 129204361732267) (lf 7583965201) (lf 13577380161132188991568)) (node (node (lf 47830433718291) (lf 1785946) (lf 47830433718291) (lf 47830433718291)) (lf 63225475784723) (lf 12617996332616565440534) (lf 68727329235005)) (node (lf 102815008776339) (lf 1116994424628740264) (lf 139103053766813) (lf 3309867))) (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (lf 30239724216359) (lf 7181279307) (lf 132506789159081)) (node (node (lf 44531361898509) (lf 123155503644696) (lf 44531361898509) (lf 44531361898509)) (lf 4094042157) (lf 1080978823225868432) (lf 63228563054643)) (node (node (lf 87421443301511) (lf 128657893703776) (lf 87421443301511) (lf 87421443301511)) (lf 1089971177462849682) (lf 16711852185) (lf 25636634718)) (node (lf 88521223397517) (lf 12550758555) (lf 794719) (lf 3522871))) (node (node (node (lf 5033385995) (lf 3482023) (lf 5033385995) (lf 5033385995)) (lf 819750800968704134) (lf 6241755211) (lf 1062978719843958954)) (node (node (lf 7674566190327676371080) (lf 1294366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 25841409253391) (lf 120410953392339) (lf 66528306159669)) (node (lf 10268893321) (lf 16443220149) (lf 12765570287405265141786) (lf 3416479)) (node (lf 18144022454287) (lf 139100905906333) (lf 15101304993) (lf 3260741))) (node (node (node (lf 95118293049483) (lf 3539321) (lf 95118293049483) (lf 95118293049483)) (lf 11879653513) (lf 5436432455) (lf 132507057873069)) (node (node (lf 14161191059) (lf 123157516910646) (lf 14161191059) (lf 14161191059)) (lf 62125695688721) (lf 6241820693) (lf 139104664330421)) (node (lf 50029859659795) (lf 828762948696850582) (lf 51133398294557) (lf 3522847)) (node (lf 18144022470681) (lf 14228750536) (lf 1612345848116297798) (lf 3424599)))) (node (node (node (node (lf 4764917767) (lf 3162467) (lf 4764917767) (lf 4764917767)) (lf 123705863938193) (lf 5436416009) (lf 66528037642281)) (node (node (lf 87420906365067) (lf 123154966773776) (lf 87420906365067) (lf 87420906365067)) (lf 102816082649227) (lf 62128917192777) (lf 132507057856721)) (node (node (lf 47830433718279) (lf 1966192) (lf 47830433718279) (lf 47830433718279)) (lf 63225878437907) (lf 118211594469526) (lf 14020102025498824769596)) (node (lf 120409073901723) (lf 33539064422427) (lf 123709890863261) (lf 3440943))) (node (node (node (lf 84122371432583) (lf 3441003) (lf 84122371432583) (lf 84122371432583)) (lf 56628540203047) (lf 7181262859) (lf 1925227)) (node (node (lf 44533509529617) (lf 138548666662936) (lf 44533509529617) (lf 44533509529617)) (lf 11879686315) (lf 50033618231379) (lf 1666395090623021106)) (node (node (lf 118209782161559) (lf 128658296356966) (lf 118209782161559) (lf 118209782161559)) (lf 3557187605) (lf 16711753881) (lf 8658034801)) (node (lf 121506572230797) (lf 68723570860085) (lf 6376087583) (lf 3391803))) (node (node (node (lf 11476770955) (lf 3424627) (lf 11476770955) (lf 11476770955)) (lf 1384489) (lf 7315628109) (lf 62129722712141)) (node (node (lf 7674638256168252833928) (lf 126454441230366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1360112928808026126) (lf 120410819158163) (lf 68727597867061)) (node (lf 6789122479188201341064) (lf 31339772796951) (lf 120410684874907) (lf 3547567)) (node (lf 10551960966121102983190) (lf 1532079) (lf 63229100089443) (lf 3342667))) (node (node (node (lf 112711552966797) (lf 3391869) (lf 112711552966797) (lf 112711552966797)) (lf 15637749897) (lf 1504253957957566534) (lf 139104396091597)) (node (node (lf 14161240211) (lf 136351656640566) (lf 14161240211) (lf 14161240211)) (lf 132503030849709) (lf 14295916693) (lf 1135043461982617780)) (node (lf 50031738707987) (lf 66524279136297) (lf 68725987057741) (lf 3277089)) (node (lf 53328528793625) (lf 56630687899719) (lf 128108608643271) (lf 3359067)))) (node (node (node (node (lf 10134560903) (lf 3359079) (lf 10134560903) (lf 10134560903)) (lf 368681) (lf 13490512009) (lf 136905372803303)) (node (node (lf 96217938927759) (lf 138548129792016) (lf 96217938927759) (lf 96217938927759)) (lf 837765199746654346) (lf 123709085556881) (lf 132506990739664)) (node (node (lf 47832446984211) (lf 138552827412566) (lf 47832446984211) (lf 47832446984211)) (lf 133602945179827) (lf 15101255881) (lf 139104127525053)) (node (lf 8043618172539944263818) (lf 1414163272302936090) (lf 9298167940976811344076) (lf 3244337))) (node (node (node (lf 110511187435657) (lf 3178861) (lf 110511187435657) (lf 110511187435657)) (lf 10847144912192706764806) (lf 129206375243915) (lf 1630362445917274154)) (node (node (lf 114908697059469) (lf 119857237147676) (lf 114908697059469) (lf 114908697059469)) (lf 11879686285) (lf 63227623530515) (lf 134156727894226)) (node (node (lf 1253401) (lf 138553901154406) (lf 1253401) (lf 1253401)) (lf 7852236853) (lf 1117015867118911640) (lf 3187075)) (node (lf 6936696433977169445004) (lf 68723570810909) (lf 1843297) (lf 3522875))) (node (node (node (lf 13624270987) (lf 3228021) (lf 13624270987) (lf 13624270987)) (lf 3825606697) (lf 13758980237) (lf 68727060930637)) (node (node (lf 1812127763) (lf 136350046027806) (lf 1812127763) (lf 1812127763)) (lf 97318524477583) (lf 133605361344659) (lf 139104933028083)) (node (lf 32437673631771) (lf 1396146674501828630) (lf 120960977551514) (lf 3522833)) (node (lf 88521357615255) (lf 1433759) (lf 133606435250403) (lf 3457359))) (node (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (lf 58827026571307) (lf 1712209) (lf 1135039063399415980)) (node (node (lf 86321931657363) (lf 123157785346106) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833297) (lf 16443482325) (lf 1693423836756607032)) (node (lf 87421711769747) (lf 101717107974297) (lf 123709890978005) (lf 3227941)) (node (lf 53328528777233) (lf 56630687883271) (lf 127558852821190) (lf 3490139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x252644982ef11c5 0x252e24585af08ed 0xb4a4a6c42107dd 0x21fc40f494f8106) (w 0x1d9643f8764903f 0x75a4a8c86d0f2d 0x21b4435495382ea 0x255e0ba88fe92ab)) (q (w 0xfba4acc5df0bfd 0x21fc3c9495b8a4e 0x21ac436880c8f27 0x1bea435c5cb101b) (w 0x1d94405495d8c16 0x1cba4b0c1db12bf 0x21a24b1c75910fa 0x21fc43e496590fe))) (q (q (w 0x259e397880b10fb 0x21fc3da49698b96 0x20963a988248f6b 0x21f4434496b8bea) (w 0x1e924b6c72f10fb 0x9ac31a496592ca 0x25c622c894c92df 0x21024b9c7570edd)) (q (w 0xf9c33387cd10ce 0x25de11b82d092eb 0x21224bcc6b90c91 0x221c39747938f26) (w 0x1cbc3ab888892f7 0x213c3b5476f8ede 0x5d40ec497d8f32 0x260614282d292ff)))) (q (q (q (w 0x1e824c1c3290015 0x88c18d877b10e2 0x1e861a586f68637 0x1cc436b83b70e29) (w 0xbb430b8690930b 0x26264be81d8930f 0x262e0fb811303b5 0x1c8a4c6c3410655)) (q (w 0x24424c7c2b90576 0x160c48e4991842a 0x1a7a4c9c90f1222 0x19ac32649958cd6) (w 0x174c2788970932f 0x1f324ccc55f0aba 0x15ec1f3880310ce 0x267636f86c29337))) (q (q (w 0x267e48e83cb11f5 0x20424d0c38302ad 0x213c3ef49a39026 0x1f8640987e08fbf) (w 0x1d443d449a58f36 0x269e0c5800a8ea3 0x21fc3fb49a9830e 0x1ef24d5c80b0fef)) (q (w 0x21e43db49ad8eaa 0x1ffa4d8c767135f 0x1cd448e49ad935a 0x26d63fb88749367) (w 0x26de0bf81810015 0x1e141f3874d0fa5 0x220e441872e9373 0x26ee2ca859107dd))))) (q (q (q (q (w 0x1e624dec51d12b5 0x240ce49bf8ea6 0x16e4468419d833e 0x654005419f8b7a) (w 0xd824e1c1911383 0xc1c1ce496592ca 0x271e3aa87ac938b 0x160c2e989710ab1)) (q (w 0x1fbe43687ee9393 0x273628689cb8ed2 0x214a4e7c7510ed1 0xd8a4e8c6950eae) (w 0x22124e9c76d138e 0x1e663978799109e 0x1d5c3ce49d585aa 0x1fd44ecc2d513af))) (q (q (w 0x27763f787dc93b7 0x21da4efc58b07dd 0x1d543b649e190f2 0x1ec4439877c8eab) (w 0x27340ea476d8446 0xc743a387a283ab 0x1f241f3431d8f02 0x88c3a687848e8f)) (q (w 0x1e161ec88fa8e9b 0x2a4f1c2990c99 0x26bc3d349e581ea 0x1b024f3c363073a) (w 0x177c32549e98dbe 0x1f6643f87d893d7 0x128c4dd49ed9016 0x27c643c87f893df)))) (q (q (q (w 0x1cc448d49f38fda 0x27de39b891a93eb 0xfbc4dd849d0ba5 0x1daa4fcc91d122e) (w 0x27f623d89fb8fbe 0x246a4ffc6770d45 0x1fc2500c9110e72 0x25443d44a03904a)) (q (w 0x25461b082d50f53 0x1f72502c9cd03b5 0x130448c4a0790da 0x182c2f94a09921e) (w 0x28362eb88d89417 0x76a507c58d0381 0x71a508c2d512fa 0x1a7a509c59d079e))) (q (q (w 0x9ac3524a158cf6 0x108c3194a1784ca 0x221a50cc6a30d42 0x1dbc0ed48879026) (w 0x108421286a49437 0x1d4e3a9884c943b 0x230449a85711241 0xae4162864c943f)) (q (w 0x20ce43f88329443 0x21fe1de8285073d 0x215a511c4b50ac5 0x1ee63dc8a2590da) (w 0x289e02b805d0199 0x1a0a514c6530d41 0x1a943508a2b88c6 0x28be26783ee945b)))))) (q (q (q (q (q (w 0x28c609d81390015 0xa1416b87a906b9 0x21c439e47a98626 0x88c001877b1467) (w 0x28de13f8287146b 0x215251cc6cb11bd 0xa1416b485590f2 0x28e651c88e09477)) (q (w 0x1cf639f873d0005 0x1ad239fc9e11095 0x21e43ca484b8d96 0x242414288e4947b) (w 0x28fe0cb855c91cb 0x19223abc7570f7d 0xde437f47bf8baa 0x290e11b85f49483))) (q (q (w 0x1942522c7b510e9 0x1942523c06100c6 0x192a524c05d00be 0x1b243904a4b8cd6) (w 0x293e3358720949b 0x15644efc58713bd 0x294e27d86f294a3 0x293252ac2370f51)) (q (w 0x1c92526c6b10ca6 0x29662b28a578d92 0x1eec52dc84f1071 0x1c9c1a7872094bb) (w 0x2986189839c94bf 0xe7a531c2850c7d 0x20d2532c63f14ba 0x29a63d38a6790f2)))) (q (q (q (w 0x20da535c6530e4d 0x1ac431d885710da 0x29b63ab839a90af 0xb4a537c6210d3d) (w 0x28f441a47938f26 0x28f611b835c906b 0x1f92538c4ff0e4d 0x1c623f2c7c910e2)) (q (w 0x3dc4e04a738caa 0x246a4e0c5590abe 0x16e44864a7586f2 0x16f41ee88ce94ef) (w 0x29ee26c856294f3 0x208a53ec6550d25 0x16041f7486d90da 0x2a061de88bc94ff))) (q (q (w 0x2a0e015802f0a2d 0x158a542c4f907dd 0x233c4878a831386 0x2a1e53b85bd0b6a) (w 0x133c544c5b5121d 0xfba545ca8714ee 0x1c9448e4a8d8a3e 0xe7436486cb0766)) (q (w 0x1d3c43487b70dfe 0xd743d287a70eb2 0x5640cb88fb0626 0xfbc1bc85810abe) (w 0x148428f88a91236 0x23a4116872d0a46 0x16f44678a8b14f2 0x16d448784d91232))))) (q (q (q (q (w 0x2442396ca77150e 0x1cb6396874f8b5e 0xfba3acc5cf0ab9 0x136c267800b087a) (w 0xf7c12a84030eb2 0x1e9601789c303d6 0x157212ac3df04a9 0x95420183ef0afe)) (q (w 0x1e9428a8a31087a 0x233c488890f1386 0x29dc2de85af0b6a 0x956017872d14f2) (w 0xbc3d2c41b0819 0x2a1e22d855c8f6f 0x1edc201851907de 0x2444487819109b6))) (q (q (w 0x16f42d785b5119e 0xbc12a805f0016 0x233a12ac72d14ee 0x145c09c87b78b7a) (w 0x2a2412a8a7709b6 0x147c48842558016 0xfba545ca770b5e 0x16d4487843d0a32)) (q (w 0x16bc4888a8b14ee 0x1ea212ac72d04aa 0x23ec4718915010e 0xf7c1bc843b1126) (w 0xfbc48d821107b2 0x14840f589191152 0x155c26c85230a3e 0x29dc1168a83099e)))) (q (q (q (w 0x9c3968a7911d2 0x16f446782550056 0x16d448785af1222 0x1a8c138863284ab) (w 0x13ec1f746338d3e 0x1ea621d8a888e5b 0x243453cc5191519 0x1ea42d785b91222)) (q (w 0x24440f185d29507 0x116c2de85af119e 0x2a0c031844708b2 0x2a2e10585d29507) (w 0x179452a86071225 0xfbc1bc87a9122a 0x148428f85111236 0x136426780871232))) (q (q (w 0x1d6447d88e311d2 0xf7c1ee88931152 0x7ac108820f07b2 0x233c488890f121a) (w 0x16f42d785b50b72 0xfba3acca8304aa 0x106c1f747a98a62 0x25c40f285d29507)) (q (w 0x1d6428b84f10aa2 0x16bc48885bd119e 0x16e448685b5121e 0x136c5438a7883cb) (w 0x79401489c30016 0x16f4467875900be 0x16d448785af1222 0x24520f2c5b9121a))))))) (q (q (q (q (q (q (w 0x244c2f18a550ca2 0x18140438379053e 0x9dc47188e9044a 0x23ec1ef83dd0086) (w 0x6544e181970062 0x16f444988cf03d6 0x79412a85d1093e 0x65e45483e91232)) (q (w 0x233c0f281e30abd 0x246c0cb85d30b7a 0x7940f4855e832f 0x13640cb85bd119e) (w 0x65e53c85210a46 0x145a12ac64d1229 0x2a243a78a77032e 0x1d662c08a78832f))) (q (q (w 0x16bc2da8911121e 0x15620cbca77032e 0x65c487851103ca 0x29fa52ac5b9121a) (w 0x101452a8a7f8afe 0x16e4467890d1386 0x295648781970b7a 0x65a546c3dd11d1)) (q (w 0x15fc2c083ef0836 0x243c52a855f121e 0x65e3a785b503ca 0x79648985d71229) (w 0x1eda52ac7590e9d 0x1572547c1971462 0x6543db4a5594aa 0x18ea3dbca8f14aa)))) (q (q (q (w 0x144c0cb4a4d949a 0xd041c641978f6e 0x65e0cb8a888a27 0x29da3dbca5b0c7d) (w 0x1e4c3494197832e 0x1e764e8879c8f27 0xf9c0018a330f91 0xc241888a348f93)) (q (w 0x28ce1a786f693a3 0x128c1f74a558e3a 0x26e64dc822294ef 0x1c9a544c4210ba5) (w 0x13ec3904a8f8766 0x2a4e20d840a9523 0x168e2d183ed0b49 0x21422d2c49b0b95))) (q (q (w 0x10ec2af48519026 0x13fc35f4a958b16 0x2a6626a855d152f 0x1c9254dc5850ab9) (w 0x106c28b4a9d8b06 0xc7618e8222953f 0x75a543ca870ac5 0x1d9a550c5bb022a)) (q (w 0x21f437f4aa390f2 0x2a96365887d8e5e 0x2202553c9670b8d 0x1cbc2a48aa993e2) (w 0x16ac39a856b1557 0x10b421a87c8955b 0x108c20c8604955f 0x2ace2ef86be9563))))) (q (q (q (q (w 0x111a4d8c9b1073d 0x2ad62ae855900c6 0x1ada55bc4670d05 0x1bea55cc6410732) (w 0x18ea55dc6090d92 0x107c0204abd8caa 0x187c352441f8046 0x1fe655187f8957f)) (q (w 0x2a8e0ba854d12a6 0x2b0626184b70f91 0x213c442c8850e5d 0x14cc29683ee9587) (w 0x2b1e30486a4958b 0x29da3d4c52b0f51 0x5842a64a77893a 0xb0455b4ac98866))) (q (q (w 0x1ff255bc6a50d3e 0x19042a48839109e 0x257c2e547fd8866 0x20e6042848d03b2) (w 0x21ae305886b0e01 0x35c069801d0081 0x2b2e2b5854c803b 0x2b362a589ab0b8d)) (q (w 0x2042567c6710c91 0xc94360481190a2 0x183424b868e90a3 0x2b4e24585c895a3) (w 0xd7c4e3c9c70fe5 0x273e4e7835e95ab 0x1a3a56bc66f0455 0x15b45534ad98916)))) (q (q (q (w 0x27364e681d695b7 0x2b7612286230c01 0x94a56fc4850b95 0x221c3f94ae184ca) (w 0x2b8e28688878e5e 0x1cba572c76f12a5 0x15ac5534ae79102 0x21dc43c888095d3)) (q (w 0x21e638988778e5e 0x55a3e9c7d307cd 0x21d438a4881806e 0x1fce40987f295d7) (w 0xa7a571c12515c5 0x2bbe1958aed8012 0xe84578c7571111 0x1f1c3d74af38e5e))) (q (q (w 0x1cbc1af88890f5f 0x2bde08c837915eb 0x174a57cc3bd0739 0x1ebc1b14afb83da) (w 0x2bfe4b6895c95fb 0x2132580c17515e5 0x2b0e347884d9586 0x75a581c3f90a11)) (q (w 0x221c2844b05824a 0x182c2f74b0787f2 0x189c12286009613 0x1b8c18f86c09617) (w 0x1f363e683e6961b 0x2c3e24589670b89 0x2c46300802f0815 0x25bc3034b138bfe)))))) (q (q (q (q (q (w 0x1b7c390496f8bfe 0x2c5e0ba83a0962b 0x2c6621d85810ab1 0x14fa58dc1750a99) (w 0xf9a58ec517026e 0x175435f47d18fa2 0x1b1c1a386f6963f 0x25b43804b218d7e)) (q (w 0x25d6158897492db 0xa7a406c80d0df5 0x12dc5574b23856e 0x1f941f34b258986) (w 0x1ffe40987fe8fcb 0x1cba0ccc1990ac5 0x18242f7481395e2 0x2c9e092835e95e3))) (q (q (w 0x1c82409c8130739 0x1942224b298b0e 0x208a595c64b0c92 0x16443904823940e) (w 0x1922596c6e5140f 0x2aa42a54b2f8856 0x13e42e94aa98e5e 0x2cce4dd87209663)) (q (w 0x252a59ac3f908ed 0xae414f4b3787f2 0x1a7a59dc3a91673 0x21450d4b3d8c3e) (w 0x2d0604281d8967f 0x27f604289fd03b1 0x257252ac4ff14a9 0x16c44c5495d8e6e)))) (q (q (q (w 0x1de03b8a129317 0x254a509c7391481 0x16ac56549538b6e 0x261e39b89869483) (w 0x20e22d2c73b0b49 0x16ac57448398b7a 0x2b362d58acc9597 0x21aa4fec5bd13f9)) (q (w 0x1d24001486b8e72 0x1d2e3a580028e93 0xa3a0c7410005 0x1d1400147438e86) (w 0x6e3ad801a8007 0x88a3a2c77b0445 0x1dfc111475b8efa 0x1df63c082228ef7))) (q (q (w 0xad2111c7830445 0x1f2c1f342b58f22 0xf9e3e783e68eff 0xad2397c8890e5d) (w 0x1f1c3af42b5909e 0x1d863e387608ebf 0x205a00dc7c70035 0x21c43c3478190e2)) (q (w 0x1d0643987408f07 0x1dfa3adc8730eb5 0x219c40c477f90e6 0x1e46433885e8f0f) (w 0x1dea3a1c8670e85 0x219c3e6477b90ce 0xe42380028f8f 0xf9a3bec8470ef9))))) (q (q (q (q (w 0x20243bc43e7908e 0x1f2e40487e88ef3 0x1d223e6c8091009 0x20243e847499012) (w 0x1e363e2878c8f9f 0x2c123a5c7c50e95 0x16dc55147c58b76 0x1fa60fc88388fa3)) (q (w 0x2b8a402c7351595 0x280c2f748098b76 0x8a4126832a902f 0x1384203829f0c0e) (w 0x206607c800b0756 0x3e4005840709c1 0x211e2198b349073 0x153a427c16b15f1))) (q (q (w 0x10cc555485f8866 0x138407c86c090cf 0x21ce23386a290e3 0x222630886131371) (w 0x18fa551c84d0d25 0x10f42af4aab872e 0x2b8e0af839c9597 0x18ca574c9dd08f9)) (q (w 0x13cc54b4af98cee 0x1b0427a86c6952f 0x27ee4fd81d8960b 0x27cc2a74b3588fa) (w 0x1a94160868293e7 0xb143404b438d3e 0x281c5a3c725168b 0x48c08e874a940f)))) (q (q (q (w 0x26d42a64b4983b6 0xef42b8816b0e32 0xfec1f987c8936b 0x2c7e25a8b1e9697) (w 0x1b1a5a6c5d50c75 0x1d2c40e4b4f8baa 0x2d4e10b85d296a3 0x75a5aac597093e)) (q (w 0x12d43614b578ede 0x18125adc30716b3 0xfc43048b5d845a 0x2d861f98ac096bf) (w 0x11e25b1c10b03d5 0x27ee042848f13f6 0x2d3e18384b5169d 0x2ada5b2c1611541))) (q (q (w 0x10cc4da4b678c3e 0x2a8e32a8aa2936b 0x1c9c31182bd0605 0x2da633b869f0d46) (w 0x15725b5c4070015 0x2dbe0ac8b6d896a 0x2ad25b8c4070a2d 0x131c5574b7389aa)) (q (w 0x2dde43b871696eb 0x1c5c42786ad0a95 0x2dee356871696f3 0x1a125bec3cb0e49) (w 0x2e063288b7f8576 0x2b525c1c1190a15 0xfcc5574ad58626 0x1f3c4174b8587f6)))))))) (q (q (q (q (q (q (q (w 0x19943e78842970f 0x2d442ec4b898566 0x18ec52d87f09717 0x10cc1fc85d70a12) (w 0x2140ea4b8d8982 0x1dbc5a041d587f2 0x2e460fa8aa0971f 0x197e330865f1371)) (q (w 0x8aa330c6550d1d 0x2d1c3904b938692 0x2e563758720968f 0x2de25cbc42b0ab1) (w 0x152a5bcc57102d6 0x1c9a5ccc1610ae2 0xd3c3794b9b869e 0x1fee51287fa973b))) (q (q (w 0x7240e280eb0211 0x2e860148516973f 0x1c9a5d1c6090d3d 0x19225cec721173a) (w 0x194c5a64ba588b6 0x2e9e3f284ca969b 0xfba5d4c2630c31 0x1c9c5d5c59b0b3a)) (q (w 0x21163a68844975b 0x8aa548c4f91521 0x2e725d7c30105fe 0x19543894bb19522) (w 0x2ed631085fe9767 0x2443a54bb78806 0x2eee2ea86b29773 0x1a7a5dec4b50a95)))) (q (q (q (w 0x1a825dfc41d0832 0x206a211c6a30846 0x2f062ed84cb0f96 0x11f25e1c5df1641) (w 0x2f161fd850d001e 0x1b6a5e3c5df0c91 0x1afa5e4c701067a 0x1bea5e5c6e509a2)) (q (w 0x100c3024bc99792 0x2f3e37386c0979b 0x113c23b4bd1863e 0x38c2664bd388a6) (w 0x157a266c5090a1a 0x2f5e0c58bd58882 0x2ea637d8ba90dfd 0x15f25ecc3cd0455))) (q (q (w 0x1762401c7c71006 0x10ec3244bdb9036 0x136c4d34bdd8cda 0x145a4d3c5590abe) (w 0x117c0674bdf826a 0x4f609e8b7097c3 0x25d25f1c4db0015 0x182c347869508ae)) (q (w 0x115c227863a92eb 0x2f9e3a6883097cb 0x18125f4c71b0d3d 0x100c3108a9f06da) (w 0x2ece3658bb297d7 0x19425f6c03d04f1 0x2fbe220855f00c2 0x2fc6303841d0c01))))) (q (q (q (q (w 0x17ba1d3c3a70e4d 0x25e45274bf39746 0x116c59549798cd6 0x26525fac5df178e) (w 0x3ea5fbc421084a 0x3dc2714bf981fe 0x10ec58c8bfb8abe 0x174a5fec3ed0b02)) (q (w 0x5644e24bff94ee 0x1a9a4e2c55d0d86 0xa4c3424c018ca6 0x2ffa601c6510c92) (w 0x18246004c058a32 0xfa43108b429803 0x3026215855e980f 0x157a605c6771739))) (q (q (w 0x138c00480f7088e 0x16241f74c0d956a 0x119c5bf4c0f8b1a 0x17225bfc6490ca2) (w 0x2e1c30d496792ce 0xbe017824e9823 0x2932609c6770e41 0x15742af84b50856)) (q (w 0x180401785fe949b 0x305621d83ee805f 0x305e33684a10d3d 0x143a60cc4b50ab1) (w 0xfba60dc4c5023a 0x146c1f74c1d8c56 0x18414f4c1f8a4a 0x308632486510cea)))) (q (q (q (w 0x2c4a611c5730b89 0xfba612c5ff0836 0x2532613c5370a5e 0x1a7a4a6c4f908c2) (w 0x9b41154c298cda 0x2fec2ac4c2b857a 0x19cc510872697f7 0x30be33883ee985b)) (q (w 0x1c1a618c1870ab9 0x1e2a619c6ed0702 0x10ec567478b8e92 0x220c51286b0959f) (w 0x30de30485fe986b 0x19cc61cc3cf0e4d 0x30f61c2822a9877 0x265261fc2b70605))) (q (q (w 0xf3c1154c4194ee 0x12f45ba4c43879a 0x3116621872496eb 0x2c0a623c47f0d49) (w 0x29dc6144c498982 0x221e4438c489853 0x1a9a625c4df0d8d 0x10846034c4d85fe)) (q (w 0x31461628724989f 0x1562629c11303ad 0x2c5262ac46708ba 0x2e5c55e4c578b16) (w 0x315460f4b978baa 0x11841f74c5989b2 0x1986245866098b7 0x317637183210d85)))))) (q (q (q (q (q (w 0x315e60f8c5918ad 0x1c8a62cc0710199 0x19dc58a4c5f8cf2 0x13544ef8c6187de) (w 0x21c643886be98c7 0x18c25bcc3bd16f1 0x19b41f74c6584e2 0x31a615d829e98cf)) (q (w 0x1ac435b83390db9 0x277c5ca83ee98d7 0x31b6607855e972b 0x31be369830b0d65) (w 0x31c61f786711739 0x1682639c6cb0e2d 0x8cc2f84c7587d6 0x4940ed42338c26))) (q (q (w 0x31e6013824e98ef 0x1b663e788630db1 0x181263dc45b1509 0x1ffc2a64c7d8c12) (w 0x1b8435f4c7f92f6 0x320e22e869e9903 0x2fdc642ca9107dd 0xfb429c4c878cd6)) (q (w 0x109429c4c8987d2 0x32361a1832a9917 0x1b0a641cc831685 0x1e8c18c4c8f8d92) (w 0x1e8e18386b68633 0x30c2648c7cf10c5 0x13c42724c3189be 0x17fc212896e9927)))) (q (q (q (w 0x203640685ca992b 0x302a64bc7f310b1 0x9941274c0b87da 0x1c842318b449933) (w 0xe143834b458e4a 0x204434a43858c4e 0x326e260850a9023 0x142264ec17f03d5)) (q (w 0x182c34a4c9f8982 0x26b64d6839e9943 0x1ea4290858117f5 0x31c64dd8c709947) (w 0x1c823e8c1130fa1 0x14c44dd4ca5929a 0x1c8a654c5d3194f 0x1f8441d4cab8dce))) (q (q (w 0x32be3ab839e995b 0x32c61f784670d3d 0x32ce1f784f11569 0x19dc39087030d3d) (w 0x32de27d86f4996b 0x32e621282710c69 0x25ba65dc16b0a95 0x177c328496f8bbe)) (q (w 0x32fe1de8718997b 0x197a660c4330a99 0x1d2a30bc6150c2e 0x1d2232fc16d02e2) (w 0xfba661c16f02e6 0x27fa662c5970b26 0xb7c64c49ff8942 0x175461b42df804e))))) (q (q (q (q (w 0x13ec27886be986f 0x1382663c5df1933 0x3dc2ac4cc989e2 0x4545024ccb8abe) (w 0x14ac61487a8940b 0x333612086009853 0x1522667c4330c81 0x3122668c5c71356)) (q (w 0x3122574c3f915d2 0x11124f9c4c113e6 0x2f22669c64b08ba 0x9bc20f4c919922) (w 0x72266ac0cf01a6 0x7266bc1c501d6 0x7606b82770852 0x10a65e385df1701))) (q (q (w 0x30945c0c42507dd 0x1b0266cc5df198e 0x2af266dc3210dc6 0xaf43514b1f963e) (w 0x70c161807a99bb 0x16dc0ec407b8382 0x20945f94cdf82c2 0x33864ef855c97e7)) (q (w 0x338e11282f71431 0xb52672c9d705a5 0xaec341479d8f3a 0x339e22c84ac8d07) (w 0x33a61f784f90ab9 0x316a675c0f30015 0x316e2b1855f09e6 0x1b1c35f83470655)))) (q (q (q (w 0x33be32e871499db 0x1b1a678c7a50a2d 0xd1c3634cf389b2 0x1b1a67ac4d90d7e) (w 0x33d626c8cf50656 0x93a674ca8719d1 0x33de2ff860704d6 0x33a25b1c07f16c5)) (q (w 0x33e626d8ce9953e 0x192267dc4670d09 0x18fa634c65118d2 0x10943024cfd906a) (w 0x1c8c23385a099ff 0x1ee435a4d018e4a 0x340e18986b48f73 0x341621586530c99))) (q (q (w 0x1ad2683c6090be1 0x275c1684d0990aa 0x3436189835c9a17 0x1e9267cc19119f1) (w 0x181a3d2c5170052 0x157a687c0270052 0x138a688c1830b1e 0x13546704d1389e6)) (q (w 0x187c3004d1587de 0x2b1e23f8ac69a2f 0x346618483b70735 0x2142633ca1d18cd) (w 0x18ac34f48518dbe 0x154460f88709a37 0xeac1d186510e4a 0x347636f86bf0d82))))))) (q (q (q (q (q (q (w 0x2e064c68b810e0d 0x1b0435f80f91a3a 0xea41954d1d8dbe 0x1c8c22d83430c9e) (w 0x34721d4c6710e42 0x1afc07c83a91932 0x1a121d4c6df0d82 0xe34112826d0d4a)) (q (w 0xfbc4b884250e0e 0x336c3258651184e 0x3e41d48b810756 0x193e64c86c10d7e) (w 0x2e06325845d0ca1 0x2244466848f13f9 0x24743998af293fb 0x27f60f6891713fa))) (q (q (w 0x157c06885d302b2 0x20e420f853b033e 0xf7c30383f1080e 0x2c14f8d0f0496) (w 0x8a4113827b060e 0x107e07c83ab0656 0xa6c67b85110815 0x27f40ab4cdb800a)) (q (w 0x263413d8307083e 0x67c01683f1068a 0xb6c01180d1080e 0x20e42af81591a1e) (w 0xf7c005824b0c0e 0xeac1958229053e 0x19b43188cdb01f2 0x119c231845d08d6)))) (q (q (q (w 0xeac195822707d2 0x18c2016c0f91702 0xb6c17086a30c0e 0x1164438829f0a22) (w 0xb4324843b087e 0x263411382290e0e 0xfa45c083ab0656 0x1afc07c83a90c9e)) (q (w 0x223a016cc990d82 0x1a520cfc087012a 0x25450d441f891e 0x18c6247889688d7) (w 0x224a327c1250a15 0x7e648888cf03f2 0x20e621d85810abd 0x171a447ca3d11c5))) (q (q (w 0x19bc32549fd8af2 0x336e2458478947b 0x347649c83f908f9 0x1cba56cc73b15b1) (w 0x2544674a6d94da 0x34863a4878e9a3f 0xfe446b428b8516 0x154c27984e49a47)) (q (w 0x1b0458287a09a4b 0x349e051800a8f43 0x349a694c433121d 0x64c00540a18142) (w 0x2fc4205418f831e 0x34ae2ef86069a4f 0x34b648983f91219 0x181a697c5df0c01))))) (q (q (q (q (w 0x13cc2704d3187e2 0x158c54384469a67 0x29c653886f29a6b 0x192a628cc510e41) (w 0x1bc269bc28f0ce6 0x15b446446f194e2 0xfb42564a718ad6 0x34ee53b86a49a73)) (q (w 0x1a8269ec7d908f1 0x20742ed4d3f8cd6 0x11da6a1c74d1a83 0x13746784d458866) (w 0x22fc2bc892a9a8f 0x1b7c3914a7194e2 0x352e2eb88f09a93 0x1a026a6c05f14f5))) (q (q (w 0xf406a4d4f88ce 0x2d663648b589aa3 0x354e1f483eb0b4d 0x1c9250fca71143d) (w 0x2a6a7c7231a9e 0xfba6aac09d0132 0x8aa252c49f094a 0x277c2d04d578576)) (q (w 0x13fc5d584611376 0x34e61f58d389ab3 0x12c625883e90965 0x12ce1a583410d81) (w 0x285a6adc60b0d21 0x18bc30085ff0832 0x357e180822a9abb 0x358628489dd08ed)))) (q (q (q (w 0x301e1f58a77180d 0x2e6e3358b9b149d 0x35663918d590e4d 0x33726b1c61f0d41) (w 0xf143914d658cf2 0x289435b4d678dda 0x35ae13686a69ad3 0x1c826b6c66b0e45)) (q (w 0x27c46604d6f8dda 0x129c1f74d7195ce 0x35d60c6855c9ae7 0x2b0a411c8230bdd) (w 0x1c92561c7330caa 0x307c6644d77879a 0x35ee142863c9af3 0x25626bec56b11a5))) (q (q (w 0x18026bfc4250836 0x18d40174d818c4e 0x13826c1c225051e 0xb526c2c40b000e) (w 0xc7c0164d87934a 0x18841f74d898d82 0xf5414f4d8b8cda 0x15943934d8d8492)) (q (w 0x364603181a29b1f 0x1caa4d9c9b31221 0x22126c9cbab079e 0x31fa4b5c5d712d6) (w 0xfe42f94c7f82d6 0xfac1f684ae9b2b 0x3666424868e9b2f 0x366e2c0843d0ab5)))))) (q (q (q (q (q (w 0xfb42c886810e55 0x36761f48ac48d03 0x319a6cfc4a9033d 0x319e516870709f6) (w 0x130464d8c970d6d 0x368e3168a2c9b43 0x3042629c1ef18a5 0xf744664c1187e6)) (q (w 0x1b9c6bb48cd87aa 0x369633887269aef 0x1f26d3c5970ba5 0x16144cc407d80b2) (w 0x1164231864c9b53 0x36b604a81da9b57 0x1cb2377c6ef07dd 0x25346ac872508c6))) (q (q (w 0x8442e94daf8842 0xfa41f6853a9b63 0x349607b8d249b67 0x2c6a594c6e51651) (w 0x1ccc53e4b1b8b6e 0x31ce3988c7294fb 0x193a539c73314e5 0x16cc64d464f8b76)) (q (w 0x2b262da8ac89937 0x2e62423c5b5108d 0x16f45a04b998b6e 0x308e2d68c229683) (w 0x31224bfc5b712fd 0x16ec60d4c498b6a 0x2d960f78b649837 0x2b4a63bc5bb18ed)))) (q (q (q (w 0x1cec3304ad38e76 0x221e2da88868cc3 0x30426d1c2251b45 0x1cdc57f4c1187f2) (w 0x2a963988aa495ff 0x2f123fec5b50ff9 0x1cec5874bc58b72 0x27ee2de89fa961f)) (q (w 0x28124f9c5b513e5 0x36341b74a058b76 0x35862dc8d609b1b 0x2d22406c7391019) (w 0x16e40ea45bb8b76 0x2d262958ca283ab 0x29e05380050151 0x308a054c73b15a1))) (q (q (w 0x16b45c14ad18e6a 0x308e2d98c9e9707 0x2b4a64fc5af19b5 0x1cdc5d94ad38b5e) (w 0x2c3e2d78b0e9767 0x2ba2433c5b510cd 0x16e45c64ae98b72 0x25d639b8974971b)) (q (w 0xfe4246808708f5 0x1bdc36045ad8b5a 0x945d046f7960a 0x2e8617e8d3a804b) (w 0x2c464ac85df1621 0x224a651c5d70be1 0x20742ee4cdb891a 0x36de22c84449b6b))))) (q (q (q (q (w 0x22f26dcc3f9127d 0x2fc431a4dbb83fa 0x1ec41bd4dbd8c02 0x122c4964dbf8eb6) (w 0x1924032829e9b83 0x1945914dc38c96 0x2b02591c9eb178e 0x123c4494dc587ee)) (q (w 0x37261a787069b8f 0x1a126e5c3bd18e5 0x1c926e6c64b1702 0x349c3034dcf87a2) (w 0x10ac21982549a4f 0x19e43788c5e9ba3 0x37562cb8a789ba7 0x111a6ebc48f14f9))) (q (q (w 0x1b2c47b4dd988b2 0x377630586fc9bb7 0x157a6efc1110e95 0x11040cc4de1831a) (w 0x29cc39f8a7c8333 0x378e37887228e7f 0x379628b841b1509 0x31ca64bcc970d69)) (q (w 0x1c5a43bc73110ee 0x1ffc43a854b16b2 0x1c1a5acc97b12c6 0xc4c1af4de7996e) (w 0x30f61c08c3c9bd3 0x37ae4bd87e108f9 0x37b6030806514f5 0xe824ecc23713b1)))) (q (q (q (w 0x15640ac84b50f72 0x1dbc4bf47b98abe 0x57c45f476f810a 0x37be0ec897f117f) (w 0x20d616888351af5 0x33f61428cfd1301 0x1c1a6f8c61f005d 0xa145324df38dbe)) (q (w 0x37d6219892094cb 0xd7245fc175117d 0x175c11b8d7b14d2 0x13ac5c34a698626) (w 0x104c130861d08a2 0x17d432086b70d66 0xa1453482d10be2 0x296c41289bf0bae))) (q (q (w 0xd743d388550f56 0x22aa3d3c2370626 0x259a455c1250226 0x1ce45534a698e72) (w 0x222a3a7c74f11fe 0x25a20fec1ff03fa 0x5d445c488b8e72 0x16d46a248b982d6)) (q (w 0x35162da885e970f 0x22ac452811511d5 0xb4c4be897e914b 0x23ae11b8a109157) (w 0x269616989a508f1 0x1cba455c0831155 0x37de11b8d0b9a16 0x31ea674c4d919d1))))))))) (q (q (q (q (q (q (q (q (w 0x13642ae8a7b084a 0x2b4c04a89609bf3 0x2cd62de8b3492c3 0x11f26fdc7331109) (w 0xd826fec3f9012a 0x57c6294dff824a 0x380e04a88d49c03 0x88a702c31106c5)) (q (w 0x2842703c25b067a 0x1cc2cf4a11812a 0x340a704c1c3037e 0x252448b4d038982) (w 0x23cc11b89369c17 0xc12706c2d51302 0x19546bd4e0f84da 0x33c13783049c23))) (q (q (w 0xc943614e1381a6 0x385e27d853c9c2b 0x153270cc3f908f5 0xb040694e1b935a) (w 0x15940e242c7858e 0x5d404181d89c3b 0x22ae14288aa8107 0x1f4a70fc5730f9d)) (q (w 0x1942710c5770ae6 0x15dc70f4e238882 0x389640d85da9c3f 0x10662ff84191625) (w 0x1d32713c0150479 0xdd43a64e2984fa 0x343c2054e2b86ee 0x18f2716cbf10c0e)))) (q (q (q (w 0x9940174e2f94b6 0x38ce0b8873c9c63 0x25a271ac61f0e0d 0x9046c04e378916) (w 0x180271cc5df1b03 0x38bc6fd4e3b8c12 0x32bc3974e3d8caa 0x28a63048a28995f)) (q (w 0x38fe336843b0c99 0x39063638b0509c1 0x390e38c86390a99 0x2b22722c52b14ed) (w 0x1cf2723c97b0ffe 0x9ec1724e498242 0x1ef44d185c69c97 0xef40af8579073a))) (q (q (w 0x34fa2d8c7350b62 0x1fe456447bd8c46 0x34fe21189de9593 0x32ea726c4631589) (w 0x13ac36e4e4f8ada 0x39463c187448dbb 0x394e1a183470e49 0x293a72ac52b17fd)) (q (w 0x13f40e44e578d92 0x174c29684a49cb3 0x397636f87249cb7 0x377272fc3b90e89) (w 0x11fc59e4ddd8e6e 0x398e2ea8d7a9cc3 0x17c42fa84130c39 0x287423383ee9ccb))))) (q (q (q (q (w 0x8bc1ae4e678d46 0x74c1b14e6986ee 0x5b47194e6b85ae 0x8bc736c7451c67) (w 0x346473583bb046a 0x1ebc4eb8af30736 0x3922735c72f0eae 0xa145364e498236)) (q (w 0x174c2cb87a894db 0x1d143c085d89cdf 0x1acc36e86b69ce3 0xea62ef83a88dbb) (w 0x29ba739c6591af5 0x1b3c3594ab19562 0x39d640d82230bb2 0x1c9273bc2e705a9))) (q (q (w 0x2243a44e7993be 0x3e41954e7b811e 0x39fe37287249cfb 0x1a4c34884150c35) (w 0x1a8a30dc2af0566 0x12a42e94e818cd6 0x2d4a742c2111d07 0x22944684e878952)) (q (w 0x399e27c8e6691a3 0x160c2e98e4d1761 0x3a264be82d29c9b 0x1a8a745c4331635) (w 0xb043264e8d85fa 0x19ec60e4e8f856e 0x35ca60ec6a30d4a 0x307660e8d738942)))) (q (q (q (w 0x11da748c2850735 0x1f4c21c83f5090a 0xd2439144398fae 0x175c35b434b8696) (w 0x311e1738c468faf 0x3a4e2b283b30e55 0x31966f9842518c9 0x37cc72e84251755)) (q (w 0x3a5e2ef8bd09d2b 0x19a274cc4a714dd 0x129c3524845908a 0x106c3024e9b8c42) (w 0x2eb674c8bac9d3b 0x2d4a74cc8311cc9 0x2544bf4b538b0a 0x312e1938c4a9d3f))) (q (q (w 0x396a531c43314c5 0x29dc7374e5b8432 0x319c3504ea18b26 0x3a8e402890e98cf) (w 0x15ac4944ea5923a 0x1d8c0be4929928e 0x273c3e2417d8e86 0x15c0e34947824a)) (q (w 0x3a9e2b58716939f 0x290a33ac6750c99 0xaf46b14ea987f2 0x347c50d4eab858a) (w 0x226a756c8cf11c6 0x181244dc48d0916 0x109429d4eaf8c4e 0x2dda758c70709f2)))))) (q (q (q (q (q (w 0x2544654b778ad6 0x29d653a88a89d67 0x141445281191145 0xa4e1498a3c9147) (w 0x21c251ec1151b59 0x213434a4eb58dbe 0x275611b89d4909b 0x25aa75bc3f11845)) (q (w 0x1a9275cc23707f2 0x1104326462f8c5e 0x3af624589169d77 0x1ef275fc0871125) (w 0x20445694ec18602 0x35f447048118916 0x3b0e39e883e9afb 0x337a564cac919bd))) (q (q (w 0x39c39e4ec592e6 0x234238854d0a92 0x361c70c4ec78126 0xc1c4094d87846e) (w 0x3b2e13286a09d93 0x2e2266fc75519bd 0x1c4e389871708aa 0x27c45c4c44d0a99)) (q (w 0x3b362b48ae712ce 0x8aa767c0710389 0x1c0d14ed1868e 0x1cc0e04ed3800a) (w 0x3b3e1e78ece9dab 0x3b5e2368cd71b21 0x3b662c481070381 0x250276dc10502ad)))) (q (q (q (w 0x99406a48e591ca 0x330c08e8b569dbb 0x2a76fc08f1cf6 0x33a770c189030a) (w 0x3b5c0e24ee380d6 0x3b9618988129daf 0x152a773c4850b89 0x3652774c54d16ea)) (q (w 0x29ac31f4d95846e 0x3bae4a681c094d7 0xe2e1c586270e0d 0x1ada776c48512d1) (w 0xb22777c3130982 0xbfc44e4ef180e2 0xf4c16181c09de7 0x3bd60bc87488587))) (q (q (w 0x1a8277bcce71679 0x5dc77a4b4d969a 0x267e4cf88bc9deb 0xdf277cc3c90455) (w 0x12d42b0476d8eda 0x3bee25c87c88ac3 0xc9447d82851601 0x37142864325860e)) (q (w 0x18445e44b018a16 0x159c43187d31793 0x20145538edf0e96 0x22458081d1023a) (w 0x1fbc4b18869011e 0x73c5c44dc59106 0x37142b48aa70b8a 0x258c573880b13e2))))) (q (q (q (q (w 0x37160f988bc9713 0x304258bc285162d 0x15b445e4edf885e 0x3bfe33b8b3c9dfb) (w 0x130464d81cd0a95 0x3c0e15b822a9e03 0x8dc6514f0584e2 0x3c2662489369e0f)) (q (w 0x27ee219816113f5 0x240c46c80831131 0x22661278dbc8107 0x3c2e485897f11c1) (w 0x33422c803f0955 0x194c3c94f0d81a6 0x20c492479384f6 0x3c3e43a8a728107))) (q (q (w 0x22a2788c5d71af5 0x8044464f1383ee 0x4220fec1fd1142 0x221c489488d81da) (w 0x21c44a48a19232 0x3c5664c8870912b 0x370a78bc4ed1921 0x3c2c4954f198cd6)) (q (w 0x242c0ba892a9e17 0x3c761f6853e9e37 0x34f278fc45d0abd 0x194269ec80b091a) (w 0x106c29f4f21853a 0x182c4b64f238a2e 0x3c9e1f88b1c9e4b 0x2c3c4b1870b1b31)))) (q (q (q (w 0x1c2e245860b15fe 0x3c5a6ccc2eb0445 0x2bfc4348491092e 0x182c4b1888b154e) (w 0x22ec0b088fc9e2f 0x3cae1318dbe9e53 0x182c24d82ef0d29 0x2136305884c9e5b)) (q (w 0x21e2526c5d71499 0x9c43004f2f8caa 0x26241694f31848a 0x10ec5bf8bfa9313) (w 0xcd418d4f3387da 0x1d3e3a789089e6b 0x382a79bc19519d1 0xd4c4514e0b8596))) (q (q (w 0x38662dc8e189147 0x37f2727c5ab1c9d 0x16f45084dfd8b72 0x2b7e2d78ade9423) (w 0x3b9a6adc7371ab5 0x1cdc7964ee78e72 0x281e2c88a069e5b 0x28f26e9c2291ba5)) (q (w 0x7c44fd4a3d8b72 0x25862d7896093f7 0x186a2d8c1f30b61 0x1cd45bb421f843e) (w 0x11ae2de846a8c37 0x37aa2dcc5b91d71 0x16f45c74b778b6a 0x2e3e39a8aa68b7b))))))) (q (q (q (q (q (q (w 0x17126f5c5b31e01 0x16d47634eb98e72 0x2c062d98b009d8f 0x3b9a56fc73915bd) (w 0x1cd47534ee78b5e 0x33062da8cc09d4f 0x2042503c6e5140d 0x16cc6d048118e76)) (q (w 0x2a8e3998aa28b67 0x186a60ec2ff1839 0x2f7479945ab8b56 0x36862da8ee88c37) (w 0x10e22dac5b50edd 0x16dc19244398b5e 0x16be2468478864b 0x23122dbcc930049))) (q (q (w 0x21c4c0476f82d6 0x2e462380ba9dd3 0x2ee598853c8173 0x3962623c16b1191) (w 0x7bc4644f018b26 0x25c45fd4f3391c2 0x14b45ff4f398ba6 0x261c4c28d429e77)) (q (w 0x38624c3c6551c22 0xb146e64d43891e 0x230c0b589229e7b 0x3d062c185d29e7f) (w 0x75218cc0030631 0x21450241d5822a 0x238444f88b71b72 0x2d6c65d48b7923e)))) (q (q (q (w 0x247e3da87f7073a 0x3d0e26c8b1914f1 0x2b8a7a2c4d90ab1 0x127c53c4ae3877a) (w 0x33f62198cfc893f 0x8fa6e5c5711b95 0x1d6c18d87890002 0xabc19a82590003)) (q (w 0x260458b839f05ae 0x1dac4d789bf050a 0x2bca18dc1750ece 0xc6c74f4767850a) (w 0x3d1e2458e188637 0x94a7a4cf13119d 0x804449426984d2 0x3d3668f82d69e97))) (q (q (w 0x24722d5c6cb0b55 0x3d3e48b89130e16 0x22f27a8c56b14e5 0x63c46781f31dc2) (w 0x3b863298728831f 0x25d27a9cbab1d9d 0xfd421985c50ace 0x347c245847b193e)) (q (w 0x202c42487e107ba 0x244c487896312f6 0x22a24bac8e30e12 0xb9c4264f559e96) (w 0x157c02f8f0d0916 0x7cc45e858f00d6 0xf747a481f9119e 0x25d40f685bf1226))))) (q (q (q (q (w 0x70a4bacf4f1c6e 0xfc5d58ecf17b2 0xf3c0df4ecf807a 0xdfc1c1822b00e2) (w 0x22f407f8ecf02ae 0x7e4467812b03e6 0x38dc0f683dd1e92 0x25d47a785bf0016)) (q (w 0x3fc109815692eb 0xfc5d587289e1b 0x34c0678e13057a 0x21346ad847f0ca6) (w 0x36fa394c9631092 0x1b2439482ed05d6 0xd4c4b68aff067a 0x3cb4449813f0c16))) (q (q (w 0x244c47189631092 0x233c0f988bd03da 0x15402d83dd1e92 0x9a41b747299c6e) (w 0xf747a4819d1e1a 0x233a7abc0f101ea 0x6440c38dc59b8a 0x3cb47ab88929eb3)) (q (w 0x258c4b6884906e2 0x38dc394800b1eb2 0x25d447189130c16 0x1ca648b8f4f07aa) (w 0x6fa4bac29b1c45 0x3bf44874e238426 0x3cb62c7855c9dfb 0x243a7a7cf530455)))) (q (q (q (w 0x1f4a7a9c91510be 0x3c08e874b1dda 0x1ca61ed87289ddb 0x33c27abc345038d) (w 0x1ca448d4bbd977a 0x4741fb87c88e53 0x3d6664d8c230246 0x24523ebc4c10fad)) (q (w 0x3d6e489891912d6 0x235a7aecb8912fd 0x201448e4f5f9d3e 0x23ec57288ce9ec3) (w 0x23ec74f88ce9ec7 0x238c4bd875507ba 0x10445604f6587aa 0x24ec286850b07fe))) (q (q (w 0x324c6784f679936 0x241c776897e9ed3 0x25ec3f987551eb2 0x241e55385690ace) (w 0x3da4776c10b1ec5 0x3d8e1ed8f649eb3 0x10442a18bc51581 0x3d96486850d0a16)) (q (w 0x3c2e4708b891e15 0x3dae48a8325119d 0x1d1a7aecf5d11b1 0x47439e885d1792) (w 0x238242ec8cd0246 0x29aa466c943162e 0x29b457983b30a8e 0x3d74535c565050a)))))) (q (q (q (q (q (w 0x25ec3aa885d119a 0x2b9c533872f0eae 0x159c4418955100a 0x21761ee8aa70ad2) (w 0xfba466c30714d5 0x23340414a6b95f2 0x8ac136830106de 0x1a7c352867915c2)) (q (w 0x3d845e88a6b084a 0x222c776847f11f6 0x1d542f08729154e 0x238c5738a6712f6) (w 0x1d5474f88e08107 0x2652466c3dd12f6 0x159423f8a4f1576 0x220c553888b12aa))) (q (q (w 0x312474f88dc9577 0x134c0054ae19ebe 0x292c15c8dd295f3 0x302c2224bc99e32) (w 0x1112776c66b0c92 0x19247768f5d88b6 0x3d7e1ed88e29ddb 0x243a7b6c66f19c5)) (q (w 0x4dc7b44f639ec6 0x292c15c8f189ed3 0x1bec60087149edf 0x293652689149ee3) (w 0x2aec2b28a2514ce 0x2464553888315ce 0x1c7c69f4abb9226 0x11045f1890c9a7f)))) (q (q (q (w 0x175c2f489150a12 0x15742af84b5186a 0x1b2c55386fb0aca 0x25ec3f9896310d2) (w 0x3d8c4898919123a 0x94e50b82528bd3 0x1ca42f48abb1ec5 0x244c52689188bd3)) (q (w 0x2aee6968508949b 0x1364486897b0fe6 0x3d8c2f4855d096a 0x2f8e2b28aa68bd3) (w 0x15e445e45e98bd2 0x3dce5538f63923a 0x61c7b94f758316 0x17a47528f750016))) (q (q (w 0x243c56d88bc9ee7 0x130442f8f0895b7 0x24ec48388dc90bf 0x24344878f6710be) (w 0x17a40d1804502b2 0x114c4bd87ff0fe6 0xf541ee8aa712d2 0xf541ee8f5890bf)) (q (w 0x238a42fc85f121e 0x3c467848dd87be 0x5fc56d490781ee 0x23ea49dc5e910be) (w 0x1fcc3aa890d15c2 0xf5449d88e312f6 0x3dc67883db121e 0x217e2f4885f01e2))))) (q (q (q (q (w 0x217c3358a471dd9 0x1ca47b985e30bd2 0x156425a8aba90bf 0x243400580631277) (w 0x2a9c4bd87f30aca 0x2b6e42f85e91577 0x2ad2129c25306dd 0x3dc55385651816)) (q (w 0x217c39485e915b6 0x42c7564adb9ee6 0x23ec788891895c3 0x299c47189151226) (w 0x133c5ce865315ce 0x159460583db156a 0x217c56d83d5154e 0xf4256dc7291ee6))) (q (q (w 0x2c5cd8727030e 0x291c3248ce30aaa 0x217c56d866b1792 0x1ca42f18f7307aa) (w 0x60478545558bd2 0x217e0058a71127e 0x21744808767126d 0x390402283071eca)) (q (w 0x3b342f086a90016 0x22143ef87ef02b2 0x220c4878aa712d2 0x1b1a3b3c90d11c6) (w 0x1d9c42ec0f501ee 0x15542f483db0bc2 0xf74041476787aa 0xf544878f611796)))) (q (q (q (w 0xf6c2f087670aaa 0x1d9e2f48abb0107 0x2c0318be30ab1 0x20c42e876709b2) (w 0x20e2f485550bc2 0x1cbc553897310bd 0x1934335890f100a 0x2434005806300c2)) (q (w 0x1aa42f483d511c6 0x1d9e2aa80830e52 0x21f423f837104a5 0x3c4394825392d2) (w 0x3d407b86c30d92 0x1d9e2aa85e90ece 0x243c47d88051199 0x18c030864d0cd6))) (q (q (w 0x1ca41ea88e30016 0x33c2402c5e90106 0x241c402485f81ee 0x1d9e1ed85e90ece) (w 0x2a9c3f785651275 0x16a2402c90d1106 0x201426c855909f2 0x62c326866b0cda)) (q (w 0x16fc005806300c2 0x155404187290bd2 0x1b2412940838ece 0x3d407880f70d86) (w 0x15542f487290106 0x2284487408387b6 0x3da47a44253921a 0x24722f4c3dd0aab)))))))) (q (q (q (q (q (q (q (w 0xecc48c890f0b56 0x16fc0fc81ed1c12 0x149c7a745ab9b8a 0x3b3c786837f0706) (w 0x14742d580ff026e 0x371412985e901fe 0x16fc1ee8f4903f2 0x15522d5c08303da)) (q (w 0x3d24129813710be 0x94e04185ab07ba 0x243c2f08f6b1c81 0x37f43088b248aab) (w 0x177469685ef0a12 0x1d2440d85550c6e 0x5d40ee811d0246 0x23ec48788cf1712))) (q (q (w 0x220c43687ef0d52 0x22143ef872f12e6 0x1556489890d008a 0x38722d5c56b1779) (w 0x12d4657854b0766 0x3dac48a86c7050a 0x5d457389f10bc2 0x10ac4bc45e9919e)) (q (w 0x12d42a5854f0aca 0x16ac48e85e919e2 0x23ec48788cf02ea 0x4dc0358ae713e2) (w 0x7b4394800b0aaa 0x37142df81f91e92 0x24322f4c08307ba 0x3ec25a84dd1606)))) (q (q (q (w 0x17a4193812b01fe 0x244c1ea88830fde 0xf744718f491b8a 0x3d4a2f4c2530106) (w 0x17847b586c7096a 0x16ac48e8997121e 0x155409b8729121e 0x5640058d9100c2)) (q (w 0x63c57389f11e92 0x323c37f418f8106 0x9a40ab455586e2 0x3ac07b855506de) (w 0x21a40c780f501e2 0xf747a488e312c6 0x20c0f682530bd2 0x3c621e8c6c81d7))) (q (q (w 0x21da0c7c527137a 0x18441bd8e21076e 0x1b2c55286fb04c6 0x2472129c96310d2) (w 0x1d2c3d882531e5a 0x143460d81230e82 0x11448684e31a5a 0x23ec48c88830fde)) (q (w 0x4fc1a988cf031e 0x3d240358ed91226 0x2c1ea8dc503da 0x16fc07583dd03f2) (w 0x2f24526418f8106 0x3dc2129c5e30b1e 0x7041d980c50186 0x3c3401f8c0f0386))))) (q (q (q (q (w 0x24743658aa506e2 0x21d45128a6704a6 0x258c4418ae710d2 0x16fc0fc81ed1232) (w 0x37147a480ff0256 0x3ac0c783d507ba 0x2c82061c7290106 0x158c2c784410bc2)) (q (w 0x2c1c48640c58aba 0x3b6406284b509b2 0x7e47a481ed00d6 0x3164898dc50b7e) (w 0x137c193812b17f1 0x3d2406180c50016 0x20c07583dd1b8a 0x3ac1ee8dc51352))) (q (q (w 0x2a5c2cf40838106 0x31627883ee8187 0x3ae45e81ff1125 0x3bea041c3db0105) (w 0x31446e7418f898a 0x94e00385b683ff 0x9a61f486711665 0xdee19384dd0d8d)) (q (w 0x2fea2aac43d0ab1 0x86a2d5c3ed08ba 0xa6418145b7838e 0x17a60ca8aca8533) (w 0x15622aac5551569 0x2ec23b3cab50882 0x1ec62908a7908c6 0x2342402cce510b5)))) (q (q (q (w 0xf5c471485b9146 0x22860f18f1e90bf 0x31c203cc05500f1 0x2dca451c5191e86) (w 0x6545ea48cd87da 0x241e30f8c2491a3 0x1a7c13882b70531 0x368a14cc6a30c96)) (q (w 0x37c430f860104ca 0x265e53f85d29277 0x212a538ca7f1199 0x19ac5954abb96da) (w 0x2b6e53a88e89597 0x2c0e4a18cc11255 0x110a495cc471255 0x23ac4744b0788b6))) (q (q (w 0x65c4678d1f1226 0x195439989b491d7 0x22f44878915123a 0x152a4dac197122e) (w 0x23525b6c19702ea 0x24bc4578df50fa2 0x7bc46747d191de 0x386a0f7c8bd1152)) (q (w 0x10cc0cb816b077a 0x33041cb8a72915f 0x296c3ff88750c7e 0x1ccc6fd897b12c6) (w 0x243a477c1970caa 0x26043ca89f11982 0x245474588ce8f2b 0x171c40587f7121e)))))) (q (q (q (q (q (w 0x65c5534b73832e 0x2c6c4d585c49713 0x10cc48b88cf0916 0x26ae4878915032e) (w 0x33025dec0871349 0x20cc3fb84331556 0x65c7648b589557 0x119c54b85a696b3)) (q (w 0x2d622d3cbf50bbe 0xfac2cf4b5982d6 0x2d3c2a44bd587d2 0x10cc1428e910c82) (w 0x65c41987f70f6a 0x21c69e85c88f6b 0x2ab25a7c197091a 0x1e6416b4be3896a))) (q (q (w 0x30a5fcc197046e 0x30e5fa85df08ce 0x1a94351862d15ad 0x21ce230887295af) (w 0x306e0cb8d71125d 0x311e23084670c65 0x323e22d8e8f10e5 0x2b9c4f88cc11229)) (q (w 0x10cc4774ce3832e 0x2d62477c917122a 0x339645e8b59877a 0x2a69ec175119d) (w 0x202c2e24d71812e 0x244432a8aab0916 0x2aae0cb8917122a 0x18ec33083f1186d)))) (q (q (q (w 0x1f644198753170e 0x1954245887510f6 0x245a3ecc43314e6 0x44c4b0487b8e66) (w 0x27d4672496183ee 0x37542b2890f0a42 0x33964c08914986f 0x4c40f588e300fe)) (q (w 0x5d446783df040e 0x1cbc67189d702b2 0x168c2b281971366 0xb9c5ea853f0186) (w 0x30dc2cf84611cce 0x26ac4884da389f2 0x15946d188ee9357 0x23be4878c370186))) (q (q (w 0x24543da8f0f122d 0x26ac48788dd1556 0x159406188ef16ce 0x26cc27c859f08c2) (w 0x1c2c48948ef986e 0x246c3198911122e 0x119c23081971366 0x30dc27c859f17aa)) (q (w 0x2f8c35f49ab91de 0x1ed443a87170d92 0xd144464aab8866 0x12d44498e090d8e) (w 0x219c0f6820102b2 0x26cc4888b8f19c6 0xecc0cb89151152 0x238c48889151556))))) (q (q (q (q (w 0x168c2f089b307be 0x26ac29488ef09f2 0x22364878565186e 0x15944888f4916e5) (w 0x14a461b89b3111a 0x2c3c48b488d9356 0x9ec6fb88e89557 0x399c32683dd05ce)) (q (w 0x238c55581971226 0x15944d9891107be 0x119c22d88ef111a 0x13e461b859f08c2) (w 0x23be1ed88e8911b 0x24445b9cf49154d 0x26cc4d58529111a 0x22360cb8c370aca))) (q (q (w 0x236a4d5c65514c5 0x2a9c58788b303ee 0x10cc55e4b8f832e 0x2236446891c97c7) (w 0x65c4338cbb1189 0x30de0cb8ae713e2 0x258a4fbc9f7122d 0x2bd44744ce3832e)) (q (w 0x24526d1c19715b6 0x37144884dcf90ce 0x33b407986c69bef 0x3b2617e8e9a9d17) (w 0x2442766c66b0845 0x2f2c2d04ecf8b32 0x3b665fa85df08ce 0x245a63ac3e918e9)))) (q (q (q (w 0x3d544884eed8e76 0x3c265fb83ee9df7 0xe72785cd590c65 0x147c4dd4f0f9172) (w 0x1bec779822a9e23 0x17dc35f86c90dce 0x29ac34f86090c46 0x145c4a684f91cce)) (q (w 0x171461b848d096a 0x25ec4b189a310d2 0x24442d084671402 0x31d429f81310aca) (w 0x65c4468f1109f2 0x24445008aa71bee 0x65c2b2888d1e22 0x31d476c8c46986f))) (q (q (w 0x3bcc61b890e9de7 0x223427c8f110b42 0x3b3e4468ecf186f 0x12d42ea8e8b1bc9) (w 0xa1421988670c82 0x299c2b28391122a 0x238c1ee819715ce 0x26f45b98a0107be)) (q (w 0x1664500859d0aca 0x30dc4468ecf032e 0x30dc2ce8c87121e 0x2aac4884b73911a) (w 0x3c445b98c378aca 0x37dc3e84b73911a 0xa1447183db07be 0x23046fa816b1c36))))))) (q (q (q (q (q (q (w 0x65c2948521125e 0xf4415e8e668fa3 0x2cf42f089e90686 0x223436f8d010722) (w 0x13e42d0846708c2 0x202a6facb730a42 0x3af42e247b58f6a 0x2452745c1971dda)) (q (w 0x2d6c2a547b58f6a 0x20543ab88b91e1e 0xf7c0cb880b0fee 0x37d474587b511c6) (w 0x13e468083b30fa2 0x22345b985210dbe 0x2cf4745454b8aca 0x1f460b5891e8f6b))) (q (q (w 0x22345d5854b121d 0x24422a5cb730a4a 0x26b465d47f78a42 0x1b0c25a88bd02d6) (w 0x2884115827b0686 0x1b7c4ca862d0c9a 0x1f4248fc1970766 0x3a2c40588bd032e)) (q (w 0xecc36f87f7123e 0x119c22d890f0fa3 0x13e468085a108c2 0x1594446854b0dbe) (w 0x14945d58b730a42 0x24722a5c88d16e6 0x391c46747f793ea 0x22360cb8915117a)))) (q (q (q (w 0x23ec1ec87f70aca 0x1b2458f491f8a96 0x2b9c797886714ce 0x311c53c49ad8866) (w 0x28862a588fa93eb 0x245c4898adb1e49 0xf540cb87f71236 0x169c51089f50a46)) (q (w 0x243c6a985a3123e 0x247e0cb89ac8b4f 0x237c47b816118a5 0x22d60cb88b5118e) (w 0x224c219808708f9 0x23624d6c197122a 0x152421988c51732 0xf5c47d48c5832e))) (q (q (w 0x10cc2478bbc93eb 0x382c48a89171126 0x5844c44b1f832e 0x65c45e88cf1a3e) (w 0x244c5fc88e896b7 0x14842d34b739a3e 0x301c1f745a38b46 0x2d3a2c9c5930b2e)) (q (w 0x224447f85a78866 0xf64448c90311c6 0x2d9c29f4b4f87be 0x23f25cccbd509f2) (w 0x15941048b4f07b2 0x164c4d981ed0a96 0xf5c3a74b4f8b46 0x152c2c981ed0aca))))) (q (q (q (q (w 0x21cc34186a28e9f 0x2d9c3a74683987e 0x164c27c859f08c2 0x2a9c490474f8b46) (w 0x1e660cb879890e7 0x19c4c184070061 0xb54341822d0762 0x399c55b82e70c46)) (q (w 0x1594448879911c6 0x238c0cf88731366 0x5540a6874f014e 0x167c2308b990426) (w 0x2c1c2a5856509f2 0x6ec0d981bd03da 0x2d3c2d185931366 0xf5c510414d832e))) (q (q (w 0x24542d3889282ab 0x1ac03882a08377 0x169e5538910837b 0x168c2c989b30aca) (w 0x11845cc4683832e 0x1d3e27c85290b3e 0x38223ccc5931221 0x1b540a58ea70766)) (q (w 0xfc45d3851709ce 0x11f40ac80e70902 0x12d46608ee708f2 0x27c44f0880b0fbe) (w 0x2b9c4b1888510ce 0x246c48a8d1f0866 0xf640fc8f49123a 0x159428288e30f32)))) (q (q (q (w 0x164c47d89b30d52 0x5340aa86830a96 0x1d3c48781970b46 0x373a0a6c5a30b26) (w 0x178459084b50fee 0x5342f08a970aca 0x29dc3158b428d07 0x28822cbc597198a)) (q (w 0x26cc2d3474f87b2 0x1a0c2cb8565032e 0x5342f08a970b46 0x24442948f488b4f) (w 0x1a0c2cb85a70f33 0x5342f08a970b46 0x245a0a6c90f0e9e 0x1fdc48e8915123e))) (q (q (w 0x3aba2cbc14d0aca 0x92c30345a78482 0x165c4874683880e 0x1594399891e8b2f) (w 0x21ce48589051206 0x2472448c5210b2d 0x14a45c7487b90f6 0x159443d891107b2)) (q (w 0x22442a5859710e6 0x31a20a6c90f029a 0x116c4f145978baa 0x37542d1487388ce) (w 0x22461ea8a208b47 0xf6413d89b316e5 0x238c22d84670c9a 0x13e4510859f10e6)))))) (q (q (q (q (q (w 0x22440a685a30186 0x5360cb88828187 0x25445e8ac91229 0x3c4406145a3919e) (w 0x1594500888c90e7 0x243c4398a2107b2 0x22361ec8df69107 0x165448fcd7f07dd)) (q (w 0x30c2ef8ed91796 0x123c043879c92c7 0x278e48b88931c16 0x199c3c3c7871081) (w 0x1d4c2f88ad90bba 0x202c40782eb103e 0x245c3058ad31022 0x238c2258ef3046e))) (q (q (w 0x159427c83d70b42 0x18dc06187090d52 0x2234488891b1226 0x220c4b18a2111d2) (w 0xf5c570466790e6 0x219c25a83d91bca 0x203e0cb8565122a 0x233c4b085271151)) (q (w 0x159478483d9122e 0x1664488859b0b3a 0xf5c47180c31756 0x2804510859d101e) (w 0x199c2cc88e9121e 0x149c7a4480f8186 0x24445d5880f07b2 0x30c33385991442)))) (q (q (q (w 0x203e0cb8aa88ccf 0x319240fc66b1e15 0x27ec46a487384da 0x23044978931112e) (w 0x6ec48748839242 0x37ca0ddceed03fa 0x2236115862d1ad6 0x9cc06b81bb1105)) (q (w 0x238c3138df31c1e 0xf1411541bb843a 0xe8c4f448838792 0x223444181bb0bc2) (w 0xf2423084690e9e 0x34042d0871f078a 0x1b7c510856509f2 0x55406186670a42))) (q (q (w 0x199a0aac6670a52 0x204448b41bb8a42 0x7f6705891103fa 0x7f2408c62d0d3d) (w 0x233a00ec609003a 0x205448788bd1d8a 0x35c0cf89111d16 0x21cc00e8df304e6)) (q (w 0x1d3c6fb821d1022 0x1184234822b0a52 0x168438f83c50792 0x238c0dd84f91a02) (w 0x1b7c510856507ae 0x30c333815512c6 0x742ce8c1e803b 0x7644880c30cce))))) (q (q (q (q (w 0x5566e58a45109d 0x76a0ddc19703ad 0x65c28441d7832e 0x7f60cb85ca83b7) (w 0x76210ec1970b8d 0x65c0ee41d9832e 0x9ce0cb854c83bb 0x1722284c1970a91)) (q (w 0x65c2e24549832e 0x14360cb850c8a9b 0x142a287c1970a1d 0x65c2a7450b832e) (w 0x11e60cb84788a9f 0x11da23dc19708f5 0x65c23e4477832e 0x17160cb8a1a88fb))) (q (q (w 0x2a922d2c1970b49 0x65c43545c7832e 0x172e0cb8af48b93 0x21f2333c19715ed) (w 0x65c397471f832e 0x1d3e0cb8ae68e5f 0x2212435c19712f5 0x65c5794873832e)) (q (w 0x13360cb84cc90fb 0x2de2441c19716ad 0x65c5e94885832e 0x22460cb8d1c911b) (w 0x31fa4b0c19712d1 0x65c5614963832e 0x25ae0cb896a92d3 0x20324bdc1971869)))) (q (q (q (w 0x65c4b3480d832e 0x27ee0cb8afe92cf 0x21e24d2c1971349 0x65c6f74879832e) (w 0x21de0cb88769437 0x386a409c1971025 0x65c7004a21832e 0x222e0cb888a948b)) (q (w 0x37ea534c19714d1 0x65c71e4a97832e 0x2a9e0cb8e42954b 0x2a8a536c19714d9) (w 0x65c7354aa3832e 0x2b0e0cb8eb89553 0x2752564c1971a15 0x65c6c349d5832e))) (q (q (w 0x2b9e0cb8eac95c3 0x2cfa579c197195d 0x65c7724af5832e 0x2bfe0cb8f1695ef) (w 0x3c924c4c1971311 0x65c7974b07832e 0x1c2e0cb870a967f 0x27f22d7c1970b5d)) (q (w 0x65c4b649fd832e 0x2d0e0cb8dac92db 0x3d6a041c1970105 0x65c7a94b4f832e) (w 0x1ca60cb872896af 0x21325b3c1971c6d 0x65c4e6484d832e 0x2b960cb8ae4939b)))))))))) (q (q (q (q (q (q (w 0x32da0cbc19719a1 0x2de66b18e350cf2 0x21aa5c7ccdf10d5 0x2547af4b998ffe) (w 0x273608a89cc974f 0x1a9461e826d0a25 0x19b42f0861f1c6a 0x2bf441445138cf6)) (q (w 0x17bc11b811915fb 0x22a448688e91226 0x28144674bbd9a5a 0x71c0f78d2d1152) (w 0x4241ee819f1b22 0x2ef41ea8327121a 0xafc74782f711c6 0x14841158baf057a))) (q (q (w 0x17842ea83070a6a 0x2ef63f9850c864f 0x244c2f78119104e 0x243469688a911d2) (w 0x14d42908327063e 0x18243168b190baa 0x1a8c59e869f0bc2 0x1afc53b87a90a26)) (q (w 0x232a193c5350d86 0x76a289c8a510b6 0x36e449f8817902e 0x34b440b891290b7) (w 0x17846148609121a 0x233a40bc5d50a42 0x5640f681e31542 0x10cc487855f17fe)))) (q (q (q (w 0x1fc44b98a5b0c76 0x23a408c850b0fea 0x2434452c8a9122a 0x194c33d845d187a) (w 0x205c59e8e350bbe 0x14842ea8a770f52 0x205e19384b50a6a 0x9425e5c521120d)) (q (w 0xf825e9c2dd06ce 0x8ac18183210422 0x314e1ec821a986b 0xbfc1958109038e) (w 0x16da0e3c229057a 0xd0c1a282fd07be 0x71e0e3822b186a 0x2ebc05380430061))) (q (q (w 0xc7c1ee83db06d2 0x18b40058bd3038e 0x320c2ab843d0d46 0x318429a845d08be) (w 0x14c4290840901f2 0x1e20e3c7a90ba6 0x11b406382bf035e 0xd944c640798d46)) (q (w 0x25cc0dd88ce835f 0x2434289850b0fea 0x1c1c316822b063e 0x78c03c867b035e) (w 0x71c2af8159075a 0x174c3d481ed17ba 0x3e45e584b50a6a 0x205c43883270d82))))) (q (q (q (q (w 0x22f203cca770a42 0x1f7c23e41c78416 0x243c3f089ac864f 0xfc431e8c551076) (w 0x181414285d50d72 0x285c18088e30c02 0x245447d822b05f6 0x29dc34f8653145a)) (q (w 0x1ea42988c610dc6 0x28da1a2c0790e06 0xd7c019833701ba 0x229219bc147028a) (w 0xd43a487cf0976 0xb3c05c40338066 0x3f406e806906c6 0x20411a801a806b))) (q (q (w 0xcc0a18035146e 0xdcc3bd82230eba 0x1d843af8c83066e 0x9fc14387f50f5e) (w 0x14343f88a5b0c7a 0x29dc34f86530232 0x17541f888e915f6 0x243445489151126)) (q (w 0x238c300860507aa 0x95c17d82650602 0x112c1a2822b14ee 0x1b8c29a85210f52) (w 0x318403c8703145a 0x29dc3d48a150a62 0x143200dc0790e06 0xce08c823713b6)))) (q (q (q (w 0xf7446781f51409 0x224c043803311d2 0x243445489131a5a 0xb9c17d830111c6) (w 0x34ec34f867b0456 0x14d42908a770f52 0x1e438186e30036 0x6e03c87031852)) (q (w 0xd61fc882308f9 0x6e48c852b0035 0x22f447d83bd1d21 0x2d6a034c91d122a) (w 0x19341ee827b03de 0x23ec0b58795122a 0x243c01988e907aa 0x22f448983f91152))) (q (q (w 0x7ac62e81a080f3 0x14003801f1992 0x3074067822b0082 0x1e403f8ebf1a3e) (w 0x2cf463d8469121a 0x1a7c3168e6705ce 0x173c2988cc50a6a 0x119c48c85650a56)) (q (w 0x75200fc01b0f52 0x7ec1ef88cf02c2 0x7c47182fd1126 0x244c486890f117a) (w 0x331429a88a91cce 0x1ea42338b3d0a62 0x6c48c80c30036 0x143a00fc01b0b9a)))))) (q (q (q (q (w 0x14c453f40799396 0x7e00d801f0103 0x2e646183bd1201 0x6e00d8ca7003d) (w 0x30e24e86971655 0x70206ec08503ad 0xa144d240fd80d6 0x2d7c23d41438866)) (q (w 0x179448341d585aa 0x127477f42cf9852 0xd1604a847a866f 0xd9624085690a91) (w 0x75a1b4c15f03b1 0x202c0fe43739d12 0x39c3e444098eca 0x96c168446989d2))) (q (q (w 0x13bc06d87c88977 0x188c1c18bec89df 0x27b42a445b7848a 0x2cf41608abe8b9f) (w 0x1d763378d628cf7 0x4340a280db0375 0x1d7e671880a81b7 0x18246ca47958a9a)) (q (w 0x1e5639c8794902f 0x21aa411c09503b9 0x230e0ee88a58eaa 0x33a4c6c94d01ad) (w 0x3240e441b7836e 0xfc45ae83608193 0x7040a880d6935b 0x6040e049db80e6)))) (q (q (q (w 0x89c31a49ed80d6 0x2d6e142887c942b 0x2d763b487511bfd 0x243a4a7c2ef129d) (w 0x7d44544b5f9936 0x2f4e4f8854e9797 0x153a5f6c0851125 0x246a3fdc6b70ff6)) (q (w 0x1b2c48e4c358106 0x24442b881c698bb 0x27c4219850898c3 0x15ac6304c658fda) (w 0x3afc247847898c3 0x45c3e44c7f9126 0x326c2b7816902ca 0x27c43f785090a9e))) (q (w 0x59626087db0fba 0x5a670c89dd1891 0x2e522b7c4c1101d 0x251a3eec4a70942) (w 0x1fcc61149478626 0x13bb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(13,136905372737650),(14,133605495619799),(15,1135044011470102642),(18,118211594018951),(22,9187577560622870315190),(23,8560329705972183711912),(25,255041944812156849504045441038),(26,3837386691975114735630),(52,94909975052706117683920943),(59,9334975834338937225364),(60,1292580927314640918),(61,544755278406032920444406988938),(62,918845935957803149),(64,136904298963163),(65,74961887142613322904313953),(80,96217938935951),(83,95668115996815),(84,13577312604388663763017),(92,8486340029207381065789),(93,74961702814824861019668632),(97,72846451650959024357851345),(98,14161641672),(100,544756790596415182150296567953),(109,86448526531346436739768339),(110,1288047087694561297),(117,85771571437601),(120,8080597252170094690443),(126,66496823744058005491163275),(158,1040449725516931207),(161,32342123342433154566053902),(166,3440768),(170,37783396492986988307562525),(178,6794891970938617701501453608394777),(180,4243215057748434223118),(190,27202970889757340920266758),(199,34759827421229969580310534),(203,38689205310399632244293664),(204,1058466323049701515),(206,981886983952629915),(207,86871082655759),(215,102266997989522),(219,547232367410423296172934414472),(221,1288047087694594070),(222,8633859946850014077069),(227,123705863954460),(234,827035228664883612133678768142),(235,1288047087694561294),(236,1288047087694594062),(237,188022327492678),(238,1288046537603203086),(242,128658296430691),(247,86871888822305),(252,123155906691105),(254,1585337444088807456),(255,9335151500564874297500),(270,1585337444088905760),(271,911232676960712175905661231149),(273,222104838832168),(281,13208413748962376736809),(297,1089990971020664967),(298,129755929460842),(308,1139544861915750605),(313,1558296054712582170),(325,17531121683048928624328710),(329,1085496717980688557),(332,72846488553454369890590864),(346,128452353101016640017219596),(353,5111711970866114490478215791067284),(355,8744693534779314937998),(359,75264561580637410597544150),(367,100067437764751),(396,17531416866987303042629638),(397,18943669410329915171187442776304508942),(398,34456525915544702910005266),(402,601694174053453080856019460127),(403,233651187531790),(411,9335174030110903509197),(418,1504246260704862239),(421,139104060121269),(434,12987084341976249245728),(436,10551803340134145040398),(441,14508844018487257410486286),(445,1094498968694874259),(450,1121530463137489065),(453,1121530463137374361),(467,1139540462862295195),(468,9335174031210683621558),(499,220457719136328),(516,1292603468309725216),(524,1044962122311319761),(527,13577380161131920097297),(529,132506990485680),(532,76171292834334579537576138),(540,8276050094276458852959615952977930),(564,28110587807869520008265734),(565,576486592974413846),(571,183623811153990),(572,183623811153934),(573,183623811121166),(574,183623408467982),(591,123709488242833),(594,123709286916241),(600,131956429430928),(601,133605830893749),(605,11142090152090762821673),(614,103375628089504463476916294),(631,28110329535413350150782982),(644,1558296054712647754),(645,188022327492630),(646,188022327394326),(647,1540278906820018198),(649,963870386419859479),(676,12987084341976316379168),(677,1094496220117393467),(678,1585337444088905808),(679,1558295504352788506),(682,1053963273782313099),(688,990912328102002771),(695,4722884447410435317786),(713,76171219020334487509377181),(715,8670879544034477555811),(721,70727990321195224450588704),(722,1585329197751205905),(723,1121523314097250473),(725,8929291605748087439565),(726,12322888965331752443921),(727,1504255606821888014),(728,4612122900030191558685),(729,4243192539750297124886),(730,4722776342873476685841),(731,72846303851798961763590289),(732,38689869460746877603864623),(733,123623216985036756824997898),(734,576478346570055697),(738,576478346570022926),(739,68727597850680),(740,36574175471427284195803168),(741,576491542320398358),(743,12359895043470191624224),(756,990912328303370379),(779,37783396483989687744757812),(781,76171255918323485374070989),(791,1085481872895901865),(792,1008885488952279121),(793,9150670557827942711496),(807,1540278906819895327),(815,1842004685268148230),(816,13577366650333239771233),(819,4722911466257004249113),(826,1058458625931321514),(829,1121528813870252205),(832,626471413208890032881357258924),(833,1040455773166362759),(876,36272091640008665385730100),(878,921139219441970303187357696050),(887,1139545409590984885),(888,9150688575525389566132),(891,9298276039463032750258),(901,4722929499351104151649),(905,63140926257732844179407098236942032968),(911,70376865300536),(916,74962256289190918019350625),(918,16443343048),(919,3539072),(926,213856219643910),(927,37783101309053563100954672),(928,216055242899462),(929,218254266155014),(930,213308745809960),(931,213310893555784),(932,222652312666118),(933,224851335921670),(934,224853617901608),(935,3408000),(936,3449143),(937,3481969),(938,3514655),(939,3547451),(940,123709890978007),(941,216057524879400),(942,9187564045425672847533),(943,2891904),(944,3547417),(946,3383583),(947,990912328639283339),(950,4427475311459307946008),(951,8633778846318163615771),(956,3318049),(957,218256548134952),(958,220455571390504),(959,216059672625224),(960,3187043),(961,3186983),(962,1302586),(963,2990435),(965,162179173138438),(966,3350823),(968,3252597),(969,586835264922934209310628372494),(970,66526963794000),(972,1121519466947264545),(974,316946806048744545341571121166),(976,9298276039463032791218),(977,1666430276136091730),(978,1035946125889290383),(979,2434173912501107104681488659439663),(980,16711950540),(983,3547447),(984,9335142496116680614097),(986,106394659667612594342731868),(987,1914089222441615402),(988,544759813427198308464242081834),(990,9335137998015349260457),(991,129758144315491),(994,10551929453568162258970),(995,218258695880776),(996,3099395317538511470598),(997,3318099),(998,3318109),(999,222656742391880),(1000,23112771413865797096603363065533169679677973553211),(1001,224306009833544),(1003,111829881547431942942285874),(1004,571966081251154743316080975932),(1006,76473745654671269923790993),(1007,3481935),(1008,3514703),(1010,186372858675272),(1012,576514080697958417),(1015,3449175),(1017,3514711),(1019,16913465473),(1020,2842911),(1021,34760233285631686878838810),(1022,3948044635120968810538),(1023,3514715),(1025,37480131907821365445066780),(1026,1670861853187981326),(1028,576508585757302815),(1030,4464634540575601328160),(1031,576511335945879578),(1032,1121528814205796521),(1033,576493741612089370),(1035,13208918152119904034863),(1036,4685796233235572398658551666794634),(1039,76473708761182573486997692),(1041,1288055334031802390),(1042,3481959),(1049,3383659),(1050,267427390867144407925154725926),(1052,1058469622188712090),(1058,37480832969660159670714408),(1059,12322906983029065572432),(1061,13651153631026661179442),(1062,4722911480553876881456),(1063,11585118278274758623261),(1064,9335174031210079281335),(1066,3416435),(1067,35063092006408789468790858),(1069,76170812696499079376199762),(1070,133605830647955),(1071,1531950),(1075,576519582350270546),(1077,3506304),(1078,3449191),(1080,9003105606939157643476),(1081,3473536),(1083,563016481593065532),(1084,576529479565672540),(1085,16913399937),(1086,576493191252230170),(1087,94905289007684416478355482),(1088,55616491349509745386070151),(1089,576478346570055702),(1090,7708172398800220013494626989596701),(1091,576523981134979159),(1092,36573880323514957748928556),(1093,66526963695648),(1094,183624683593798),(1095,11437765008663691845682),(1096,100954161410866409458188302),(1098,981863889644150799),(1100,614090803558139169737283010694),(1101,131951059804241),(1104,8744747603266630852767),(1105,76473708734155477426561224),(1106,2351232),(1109,264946673646399610962649014289),(1111,37782879880570133010530333),(1114,708176662587380121594640662619),(1115,623991300930377615588065247264),(1116,711654509138894875),(1119,981870484633411611),(1121,576477796478664718),(1122,856725235175804363596653879378),(1126,1094503367077224661),(1128,1058466873409265803),(1134,1302574),(1138,9150639005139001606187),(1141,69519949954279140380377110),(1143,1433654),(1155,1121528813870399702),(1167,1094503917571178700),(1172,9298276025712023183453),(1173,9298140883638609731611),(1181,623997044324487282064853745838),(1187,284752505349182113926925770778),(1188,95667176218673),(1189,1504264404458881094),(1190,1810641),(1191,11142342353119804121105),(1192,16926990832651539683917838),(1193,10551947470165694996502),(1194,3449209),(1195,8264979067335235330075),(1196,1094503917638443206),(1197,118211728736409),(1198,1693419988130340967),(1199,2892063),(1200,70375254392864),(1201,4722780864068108902429),(1202,1697887849535553558),(1203,576514084792041504),(1204,563012083009781840),(1205,4722884455657577693222),(1206,70376865202232),(1207,74962367014719950362837190),(1208,14228791499),(1209,3547423),(1210,1058470171944280203),(1211,11142297321521979711530),(1212,76473524293741835720483018),(1213,576524531696156754),(1214,2482463),(1215,10551947470165694996494),(1216,11142315338119512449038),(1217,1094477525801844870),(1218,14020088512500382261301),(1219,4237642543515028428393852329292736487647207468),(1220,14508844018487257410519054),(1221,10551974489564368805902),(1222,8154253602084701175944),(1223,139104596893867),(1224,88521223381088),(1225,121504357154906),(1226,1139543212648366288),(1227,1013430326641885344),(1228,1013430877135569050),(1229,29017651170518961222123548),(1230,1139547611231568050),(1231,103912170799132),(1232,55314591967526261657600136),(1233,3514721),(1234,2951812344557387202574),(1235,8117553798961654112390),(1236,120407060603014),(1237,109412398870107955571154991),(1238,93700311349754512615596054),(1239,3416379),(1240,1292566082363932698),(1241,16913268865),(1242,9298240005717674393659),(1243,87421711769734),(1244,3099395317540793450536),(1245,139103322218696),(1246,14430077081),(1247,3481903),(1248,990912328102043782),(1249,120407194820742),(1250,777500098112323837167787278395),(1251,2810167),(1252,9335065931623943520416),(1253,2810143),(1254,3210048738393644548121),(1255,66497856824778177679360139),(1256,17833685210871661313736710),(1257,1292563332980850710),(1258,4722830383871055749134),(1259,3547439),(1260,15975344268833882234894),(1261,4462645157823652441288706662539409),(1262,1932107468168159302),(1263,139103053766856),(1264,3416445),(1265,8855085744102650011686),(1266,98416693690502),(1267,18136064257745605194104854),(1268,1139547611231699122),(1269,1094504467595583658),(1270,66496823753066854013345931),(1271,1139543211977187537),(1272,3416411),(1273,4243215057748434173978),(1274,1433658),(1275,16644964481),(1276,8301989706252201984112),(1277,66528239034471),(1278,12987084357369814319133),(1279,1139543210634641553),(1280,16644833409),(1281,2941271),(1282,3210048738393644539918),(1283,76473524289237686672859340),(1284,133055537406035),(1285,13208413754460270542886),(1286,8633787858466026315806),(1287,66196252509633430609363084),(1288,1771099121151472033814),(1289,13872496542762679066649),(1290,1117024664621220021),(1291,132505111175335),(1292,9150670557827942449320),(1293,86446239585456102966550542),(1294,16174882992),(1295,1135030266030686301),(1296,27808651491857247890653210),(1297,120410080493651),(1298,3449203),(1299,6494024117452704669832),(1300,132502963200105),(1301,1135037413930442924),(1302,9298244509318241452204),(1303,986406530055766216),(1304,118208171532426),(1305,1135043461982617789),(1306,1918659564040838266886),(1307,32340684347767820887670790),(1308,9298275992726473170974),(1309,11142315338119445266446),(1310,10551929449170115747865),(1311,990912328639144095),(1312,12765709902292852490266),(1313,13208332681418425950255),(1314,10551803352778528759833),(1315,129207784136843),(1316,129207784038539),(1317,1139543212648317098),(1318,7505387898413048040905252072546458),(1319,1139544862318485724),(1320,1139531116342493384),(1321,136355885498548),(1322,136355885326525),(1323,139102986403957),(1324,139100838338653),(1325,3481963),(1326,2974011),(1327,139104060407989),(1328,11585073225236054728730),(1329,13355929156955450859567),(1330,32644945066126123295170586),(1331,3416427),(1332,544988887400448032),(1333,76473708761179823500034248),(1334,4722848401019082522671),(1335,1085497268072218825),(1336,8966171585845403492552),(1337,14020088508102268911676),(1338,136349642858551),(1339,132506252378321),(1340,15101255884),(1341,1094495120404332698),(1342,13577366650333239574576),(1343,123709890977992),(1344,85770296074299),(1345,14228750535),(1346,14832730312),(1347,120410617782426),(1348,123709823721632),(1349,1013430876397363357),(1350,1302582),(1351,139104060407869),(1352,16980476117),(1353,14362927238),(1354,1139539913039519898),(1355,28455182449),(1356,1094498968963555482),(1357,1013430326775750810),(1358,1139544861244612796),(1359,118211594494102),(1360,10551929440923711389721),(1361,563012083009585200),(1362,563012083009732650),(1363,63145347830456800377835441619514777626),(1364,316950431165883833704062992415),(1365,16106922076),(1366,563003285842837578),(1367,3357685765020355543046),(1368,1085497268072161446),(1369,1099011915513651410),(1370,1053963273782313164),(1371,9298244509318241820880),(1372,7505387856700126030729720984199195),(1373,916142128071627735384957280306),(1374,13356005721448725102666),(1375,1121528813870252208),(1376,27506272503542194532073478),(1377,1585333595798208592),(1378,15101165721),(1379,132502963167313),(1380,576487143736950822),(1381,9335137998015014060236),(1382,38689205310399632243949594),(1383,1139539913509396685),(1384,12987070831177098764368),(1385,1585329197751697440),(1386,12654984380961251581974),(1387,9187564045424129376432),(1388,1657386792527921249),(1389,136351656902713),(1390,1085494518957400233),(1391,1585333595798052896),(1392,31133049948863736691679246),(1393,11585118260681968443421),(1394,4722776342873476685846),(1395,783713205171257366),(1396,4243215057748434173966),(1397,15200693646216236204092),(1398,837765199746654355),(1399,56221766037669437796352171),(1400,1612416766616289350),(1401,576493741612023834),(1402,576478346570022929),(1403,4722884429816101527578),(1404,968391032034115718),(1405,123709823778849),(1406,1616822506151526422),(1407,316950131222090942203143397408),(1408,846782120068754461097887612934),(1409,104581381609640741120475162),(1410,133605831123122),(1411,576527280341049400),(1412,13208413754460270772294),(1413,1121523315976364201),(1414,1121529913046130869),(1415,7584096348),(1416,8966176093294126874824),(1417,1044962122311319752),(1418,1139547611231781084),(1419,94904624852840169098043423),(1420,1058469622188753101),(1421,12765561280205473407007),(1422,614085967264501865862003212471),(1423,8855491076864333963306),(1424,9298276039463033012434),(1425,73450951463264431780536494),(1426,3357699280217485934598),(1427,11437373169657520209951),(1428,1139544312226996437),(1429,1062978719844090060),(1430,1139544312227045589),(1431,129758144512075),(1432,123709354016928),(1433,1139544861982859464),(1434,2730433392477196206094),(1435,12322934004627232448586),(1436,851282595832750218),(1437,851278747542053002),(1438,1121528814205984976),(1439,4722929496602325114972),(1440,1288047087694594065),(1441,1288055334098952214),(1442,9335151511563212128465),(1443,9335151511563212128460),(1444,1121529363223503050),(1445,3210111812980367835146),(1446,109416679050727388246532170),(1447,8929278100440655380518),(1448,195164521971718),(1449,1013430326641533073),(1450,123708816728209),(1451,1558374128561045530),(1452,73446966471072129072193565),(1453,4722848400468722704410),(1454,10588822942266880737311),(1455,1540350927046369302),(1456,27506272503542194464964614),(1457,720663361888641039),(1458,10551947485558790660121),(1459,70376328273952),(1460,626470506182420868841535291536),(1461,1040449724778430602),(1462,12765561280206010277919),(1463,120960976576539),(1464,1040449725516660871),(1465,8486322015908584087594),(1466,4243161010154053894150),(1467,576510785049116686),(1468,616567288468577138173910843565),(1469,940873120095320660024565923891),(1470,1139544860908806301),(1471,9298240006267967611082),(1472,129207784546474),(1473,12618009843415447429145),(1474,3357699280767241740306),(1475,1504261105521393734),(1476,70375254491168),(1477,3911169165215450349574),(1478,4243237584543737929815),(1479,4722776328030002585614),(1480,10551929440373620023313),(1481,103916265373864),(1482,9335174027361318961352),(1483,896337203100432245440337813611),(1484,2842752),(1485,1139543212648267957),(1486,9335169527061367455956),(1487,544757697290793403921059741836),(1488,8892375602350840471697),(1489,132506990542953),(1490,1062978719844114637),(1491,12281176079),(1492,931039717589282765553613455432),(1493,139103053611165),(1494,76473450484245341574242449),(1495,132503232192657),(1496,1139547061408858332),(1497,114852565094406983399596124),(1498,1085494518957547718),(1499,1085494518957662409),(1500,1841989291232845834),(1501,1666456664482406450),(1502,235851083202582),(1503,132506990485703),(1504,34458149440711615975153682),(1505,76171477315286115515269330),(1506,1540414696841625607),(1507,1094504467595583690),(1508,626472622208528154501192302766),(1509,83565098557457),(1510,1044962121573015718),(1511,1139544311555596466),(1512,1139544311555612853),(1513,1878051077896093722),(1514,1135030266232520905),(1515,1058466873409249419),(1516,1139514621117661341),(1517,222108463186019),(1518,1085496717980950733),(1519,968389381894381703),(1520,62871706699349633019265160),(1521,13356005721448725102683),(1522,1630361895557636173),(1523,198465338834984),(1524,9335156015712461103312),(1525,8892371093253520957623),(1526,9663930383),(1527,1058470172011749515),(1528,127008761258150),(1529,128457260727661745998151750),(1530,8966180598543021744346),(1531,139104396075209),(1532,4722830383870988599310),(1533,8929215044004330766538),(1534,8929282601297611768013),(1535,1085491220020101280),(1536,1085481871217631337),(1537,76171182131347189529133243),(1538,1085491220020125856),(1539,9298244509318174744777),(1540,120960977158219),(1541,9335169527061703000269),(1542,73148646153823890047664332),(1543,121510733349021),(1544,36271648796553706417479720),(1545,1139544862318362829),(1546,1058466323184050376),(1547,1085496718383489169),(1548,120960977551443),(1549,70730425165314363635752986),(1550,1121528812594897041),(1551,16711868620),(1552,71032730754029767500349595),(1553,1540294300586926150),(1554,127558852821206),(1555,16711778457),(1556,1121528814138884321),(1557,103916265439409),(1558,1139539913106604205),(1559,1139541013624946888),(1560,1094495670428213395),(1561,1139547610493149365),(1562,9150620989088540393569),(1563,16107962589),(1564,1139540462862180509),(1565,1139539913106366621),(1566,136901614297260),(1567,797232803033186448),(1568,9335137998015416770772),(1569,139100905865373),(1570,1139544860908650653),(1571,9150670554528803823816),(1572,1540294301392265303),(1573,1094498968963309715),(1574,8892393620597372199057),(1575,1135039612953878729),(1576,139104597278893),(1577,842261651474546832),(1578,130306826453197),(1579,1139547611231641815),(1580,53199119357155448965939336),(1581,986403230916870298),(1582,138546586230899),(1583,1139544862318100653),(1584,725166959570427995),(1585,76473745663681217957617864),(1586,1544793502234927186),(1587,76171514199765411257778348),(1588,8670987639222433071242),(1589,921139219441970303187357958226),(1590,986399382491603098),(1591,13651153627726985224245),(1592,76473708765686172778922184),(1593,14020088512500852293692),(1594,1008927827197239452),(1595,10551929453568162258958),(1596,819750800968704143),(1597,14832722120),(1598,127006881923177),(1599,1504281447962853423),(1600,1121529913046376658),(1601,9298244509318241714379),(1602,139104060276936),(1603,139104396075212),(1604,136354475983053),(1605,1117020815726657748),(1606,851282596369686674),(1607,1085496717645291693),(1608,7626502961104250170341420549374024),(1609,133055538421906),(1610,1117024664487215302),(1611,1544798451580682290),(1612,16309305557),(1613,1540294300586926102),(1614,5903674262249538740366),(1615,1504264404458881038),(1616,111225898316026437949849648),(1617,13208386729564038815782),(1618,139104597410001),(1619,139104932864221),(1620,1139547610023592096),(1621,1139544312226742453),(1622,2974031),(1624,8892375600151817486536),(1625,1053963273782264008),(1626,9335174030110165172429),(1627,138554908754100),(1628,136355549880497),(1630,1094503917571096746),(1631,114852675792881974466011165),(1632,1558304301117038618),(1633,1824007878944710662),(1634,123709890822301),(1635,133606435250389),(1636,119861130453138),(1637,120960977551507),(1638,1044962122311000233),(1639,1630361895557619754),(1641,8670987648019666911370),(1642,62871485144761566481203340),(1643,8117414157133615882380),(1644,1094503917571195084),(1645,9664471121),(1646,1085497266528559277),(1648,1139531116342476954),(1649,3383424),(1650,11142887295272188502030),(1651,1008921229120831632),(1652,1094495120403939478),(1653,98416425255046),(1654,8966135548799832473746),(1655,114852675792886373519163437),(1656,1035946125889290374),(1657,1094498968963571890),(1658,73450582456316567458594962),(1659,8523413684433464967302),(1660,986406526565662867),(1661,1135039063399309484),(1662,32644945142686766466457614),(1663,127007083511974),(1664,76473561110659443088392348),(1665,111829918476942290041921591),(1666,129204025663563),(1667,1612416766616289318),(1668,1878064824006098994),(1670,11437499272096421175334),(1671,127008760782983),(1672,1139531115805270173),(1673,1089992620221554834),(1674,9335146996416699236506),(1675,1121528813870399654),(1676,11585118260682304167978),(1677,1121528814205796553),(1679,10603585551),(1680,164378196393990),(1681,1035914781552861214),(1682,133055739748507),(1683,1040455773099180166),(1684,14630608971),(1685,1094503917571063974),(1686,15436791879),(1687,1094503917638443174),(1688,127008760971335),(1689,995415378779332754),(1690,1053962723422060682),(1691,1139539913509036205),(1692,123159598211216),(1693,1085495068646342832),(1694,86867525984283),(1695,9335137990317962666160),(1696,224308023312483),(1697,12322934004626560786446),(1698,1558304301049856026),(1699,8966153565944704819334),(1700,1139547611231781052),(1701,8486321992267675230262),(1702,8966104026349072146571),(1703,9335151511563211866284),(1704,62870636635070971071570062),(1706,96217066512527),(1707,130304208887976),(1708,1139540462124204220),(1709,13577348635934797389872),(1710,1085494518957547689),(1711,1085466478122467473),(1712,391858252927287366),(1713,1121528814205984944),(1714,1139543210836074669),(1715,1139547610761617589),(1716,1896078671618916402),(1718,1139544862318485692),(1719,1139547610761887925),(1720,716152614832693382),(1721,132505379938449),(1722,990912328639144093),(1723,1139544311152943261),(1724,1121516168144322706),(1725,13355929156955920621615),(1726,9298140884736309698590),(1727,133606435250377),(1728,1121523315976298665),(1729,5030631863957386563715866889134251),(1730,8043744303020015943879),(1732,9187577560622870315189),(1733,8892398125847945208020),(1734,571983915489858026226276548746),(1735,139104060145757),(1737,9335151509361906786461),(1738,13208337187767973240879),(1739,131955691233424),(1740,14905478146905801613352),(1741,8302021236950171861131),(1742,15101141145),(1743,8892344068353730928655),(1744,104576326562183575138156550),(1745,9150404799263593086998),(1746,1139539913106628796),(1747,1013424279126278301),(1748,1013430323420307610),(1749,129206643695786),(1751,16980254908),(1752,1013430876397363345),(1753,123159665287320),(1754,224308023345251),(1755,119860794843274),(1756,1135033558256771143),(1757,85768416796697),(1758,9150666051479267508390),(1759,2103172047373022330904),(1760,1035951067181662289),(1761,8707921672960638042284),(1762,86871888371745),(1763,9664602193),(1764,1121523863249158325),(1766,9298240006267967209642),(1768,129753781329995),(1769,9335169527061702738093),(1770,123709890945181),(1771,13577366650333239312401),(1772,128656887865482),(1773,9150404784419448447030),(1774,13872496542763753201720),(1775,15089576277628300705802),(1776,990912328102273181),(1777,9335169527061367193780),(1778,995413729243398294),(1779,9298280542513306992820),(1780,11437499272096421175318),(1781,856757874586225719177164103711),(1782,1094495120404078731),(1784,75264524642109965081100456),(1785,1139547611231748280),(1787,123155906789409),(1788,1094502817254269082),(1790,12322888959833321889823),(1791,11437373169657520111647),(1793,1008893184392421391),(1794,11437247068317056942099),(1795,1819518574713471015),(1797,131951059410991),(1798,747786514375139103323181146126),(1800,109412398870107956040917039),(1801,594274089419844137426158207116),(1802,1099011913835569335),(1803,1117027412125221016),(1804,1504258906229702670),(1806,6936696433977169379421),(1807,1824026575072108616),(1808,1837537373954220104),(1809,56825306493165181198278796),(1810,222109000056931),(1811,10847144907794660253719),(1812,15089702393262884872232),(1813,1842038771873669164),(1814,1040455773099180175),(1815,1914089222441812010),(1816,70126220951324129169359015),(1817,1751932692720738310),(1818,1121530463808970936),(1820,9187573052624927580329),(1821,127008760971369),(1823,1085496717511073962),(1824,8966135553199758000274),(1826,136905372737745),(1828,1751930493697449994),(1829,792729752825872427),(1830,76473708765680674817704089),(1831,12765583798204147130397),(1832,162181455118376),(1833,139102986346675),(1834,1121528813467697312),(1835,1139543212648267893),(1836,8117526762517664342156),(1837,123709823328401),(1838,1139547611231649980),(1839,14314948153214964662301),(1840,1121528814205984849),(1841,13356465085861937504303),(1842,891425031574052344718489354278),(1843,132505983910064),(1844,11437526291494759424041),(1846,17833574498879822037737478),(1847,1121520016233332893),(1848,3911169165217732329512),(1849,109411956121223638827786285),(1850,8195009592078595304595239553302568),(1851,1360184397399375886),(1852,1139544860841803964),(1853,1823983689688825871),(1854,950361788171845811),(1855,1139544311153205436),(1856,1139543212648169648),(1857,1085491220019675281),(1858,1085491220019667089),(1859,1085491220019650705),(1862,1085497266528444561),(1863,129206173704365),(1864,11585037196439035723823),(1865,1139544861981777981),(1866,9335174031207529119901),(1867,9335147005214604058805),(1868,1010267275345448851108805279782),(1869,1085494517279621265),(1870,127558852616358),(1871,10551947470166701637663),(1872,9187564039927443488925),(1873,119855156830240),(1874,138553095626784),(1876,13208332681419566800943),(1877,1121528813870096557),(1880,75264635291046463315312792),(1881,819741997224288271),(1882,76473745663672971553325268),(1883,1540340481685938263),(1885,1062978719373934731),(1886,16106922065),(1887,9664061455),(1888,9335137998015349203089),(1889,200662080110598),(1891,117580801518802893183246351),(1892,1085494517279613073),(1893,1085497268139008167),(1894,1139543212648112304),(1896,134702188298408),(1897,981886983952621703),(1898,66498483964537087903039633),(1899,321263112565330333312722423503567937839244),(1901,55617266144289887205113992),(1902,62870378371646739346210952),(1903,297137952068374072137322389544),(1904,1139544860908814445),(1905,62870046285209169762017416),(1907,1585333595798208585),(1908,11142315338119512449041),(1909,7711459685072970612876),(1910,16107184225),(1911,111829881506892948957519927),(1912,71333560125763489681875089),(1914,1824007880823758854),(1915,616566986052654815771297906832),(1916,1139514622124392616),(1917,123155504037921),(1918,119857237205085),(1919,9335174030110903369933),(1920,8301994203254759858316),(1921,98967926169768),(1922,128105185681579),(1923,108203104088588605979025455),(1926,55616380669045303061651592),(1928,139103322218711),(1929,83569393541151),(1930,1099011914909565142),(1932,76473450479738993033724076),(1933,9298140900131283918875),(1934,1117015866649149592),(1936,1058470170803527819),(1937,74961665925842512922214550),(1939,614085967264501865862003089479),(1940,8043618171433854951451),(1941,3874072990348069928984),(1942,1139531116342124698),(1944,1040455771018895529),(1945,9297870667660967288857),(1946,34456636605016344422055954),(1947,8966104026349407748235),(1948,73148314112430563275735200),(1949,1085491220019675289),(1950,76171182140359338062487722),(1951,8486484144393913065499),(1952,1139534415481405600),(1953,1094503917168582871),(1954,1094495670428688586),(1955,12322934004627232448526),(1956,86871619936289),(1957,79171347030041),(1958,1360173952038944806),(1960,114852565058373787260248124),(1963,66497856869826268782346380),(1966,121510666264714),(1967,1499182),(1969,138548934877277),(1974,9150670557278186627245),(1975,76473450479738993235148974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x267e0ba8161133d 0x2502657c08508f1 0x1fe42a74cbb8bae 0xb3e30f82ce8ff3) (w 0x82c29a8521116e 0x1aa47378b5503da 0x1fdc3d4849d003e 0x250a45bc9b310f6)) (q (w 0x182442d85d70c92 0x1a7c260893f0bc6 0x29fc233890f167a 0x2434298801f0d52) (w 0x1fdc3d4849d0a42 0x86a668c9b310f6 0x31c181821b87be 0x1a8c236862d057e))) (q (q (w 0x12742e985350d3e 0x26cc43d87f70f52 0x2e345a4890e818f 0x31c329866d1286) (w 0x243400f86a9127e 0x1ea466888b70a42 0xb3c4d9887b0fee 0x148443d801f0d52)) (q (w 0x19a2063c9b30fee 0xab402482cf9d86 0x299c5e2863b0c82 0x209c41087e10fe6) (w 0x216c2f78035098a 0x250c2eb869f0c12 0x10ac2258687003e 0x117459e8db9127e)))) (q (q (q (w 0x21ec3d4849d018e 0x26cc3fb8521121a 0x242c742829890b7 0x27cc0b0892b119e) (w 0x178c42d8bfd121e 0x117463d8b3d127e 0x22dc46480c70856 0x2434298801f0d52)) (q (w 0x1fdc3d4849d0a42 0x233a063c9b310f6 0x22f4105821717da 0x14242b285710ba6) (w 0x27c4260849d15d2 0x187c4898c490fda 0x2ff448780c71852 0x1ea443d801f0d52))) (q (q (w 0x26cc3fb8521121a 0x159463085d28533 0x178c597829890b7 0x1aa4614866d0c3e) (w 0x21ec3fb87a9003e 0x241c69642999366 0x1aa414c85e503b6 0x7c290890d0982)) (q (w 0x31944d987f710f6 0x24543d4849d10b6 0x24342608299018e 0x1fdc43d801f0a42) (w 0x37444940c79366 0x22f47378b5503da 0x326c3fa897316ca 0x7c06388cf022a))))) (q (q (q (q (w 0x14d44548521121a 0x21ec3fb87a9093a 0x3a3444940c79366 0x281404a808511c6) (w 0x174c0f68b3d1a5a 0x243c24e853114fe 0x243429a88a9018e 0x21ec3fb87a90a42)) (q (w 0x2d54449485b9366 0x14842d5885a916f 0x243c53f801f0d52 0x1fdc3d48531018e) (w 0x237242dc9b310f6 0x216c4678e851d7e 0x14c4063890f14fe 0x216e4d987f710f6))) (q (q (w 0x10ac22e8ba30069 0x244c2eb885b1692 0x1484486801f0d52 0x31c4878299122a) (w 0x21ec3fb87a9093a 0x179429089071366 0x21ec00f86a90532 0x238a00fc9b30fee)) (q (w 0x25cc0ec403585aa 0x22ac46740c78fc6 0xa660fc8893122a 0x23a23fbceed1221) (w 0x244c48a89190f4e 0x359c77c87228f4f 0x21ee316885b803e 0x22ae48c894711d1)))) (q (q (q (w 0x24ae00f8d651725 0x1fda4a1cd650455 0x8aa4a3c9f70a62 0x39743618eab0686) (w 0x17fc30285e504ce 0x3a424d9ce350c3e 0x238c6bd89f394ba 0x23ec00482a305ca)) (q (w 0xe8c2ea85fd035e 0x3aac329869b060e 0x2c5436186bf0766 0x38d448a801f1cba) (w 0x5d40e388ce8547 0xf2c62941c782d6 0x1dba172c01f0e4a 0x32122fec9251d22))) (q (q (w 0x2fcc3f8476f94de 0xfe45c68c490ca6 0x122444b49258bae 0x153c27485c10f8e) (w 0xccc36e83991982 0xbf417b87910456 0xa1433488e31082 0x21545c38ccf0502)) (q (w 0x20843f087ff14ce 0x7c38485ef104e 0x1fdc3438a010df2 0x1fea2e0c5d70866) (w 0xb3a263c4c7062e 0x3302167c2890502 0x1ffc3c8c39f1d26 0x333c41e883b0eae)))))) (q (q (q (q (q (w 0x10cc38484c7059e 0x289427686b08ff7 0x333c25e88370ffa 0x5dc39e82cf0e8e) (w 0xfd41fe87fb02f2 0x1a1c00f87090b82 0x215a2e0c5d70fee 0x28942a28c6b09da)) (q (w 0x1e423fdc63b106e 0x131a3c8c1790512 0x1fec28444c782ee 0x21943e984bd0a9e) (w 0xfd43c884c70e96 0x1ffc2f885ef0032 0x20dc41d875710da 0x18b42e0863b107a))) (q (q (w 0x1a8c34f86090e06 0x243460f844b0cee 0x7c38485d7124a 0x10cc50086f90fee) (w 0x307c2a58c12898f 0x246436f8c9910e2 0x280400f890f098e 0x109438344c78fee)) (q (w 0x1afc63180f9035e 0x22f20d7c6df13d2 0x7e446788ab02be 0x163c47182fd07be) (w 0x30cc48687250f4e 0x9b41158c1f1256 0x1c1c33c867706e2 0x1a1c37c869f0d4a)))) (q (q (q (w 0x244c48a84c7035e 0x28043fb83910bc2 0x32d4659454b803e 0x1c6c2a545c193be) (w 0x109468d8525181a 0x6bc2e083e907d6 0x7c48a85e1098e 0xe4448987f71402)) (q (w 0x243e88cc8835f 0xb6c14f85e30d86 0x1934324890f0686 0x277c647872307a2) (w 0x1c0c2b2859d08b6 0x19ac4ca8e81196a 0xe440d78bf7190e 0x6be3fb8a01003e))) (q (q (w 0x2654408870310b5 0x1fdc500801f0cd6 0x1a7c381887a898f 0x3c522a5c7f71402) (w 0x243c5c689190dbe 0x18b64868a01003e 0x163c4b981ef1685 0x24ac28687250fea)) (q (w 0x238c13688cf0a26 0xf541eb870707b2 0x243400f87f71402 0x1b7c38d8c0c8f23) (w 0xfac50e84250f22 0x24341fc862d0b82 0x194c33b8c27183e 0x131c48a85e10a96))))) (q (q (q (q (w 0x7c48981af11f6 0x20d20d7c7f71402 0x154c1d888fb050a 0x1400382a11992) (w 0x8b416e88e3049e 0x1b0c1f7841b0c0a 0x8ac392834109f2 0x37cc1368c3d1256)) (q (w 0x30942ea85e50dbe 0x194c33b8915183e 0x2cf433d899505ce 0x7c0d7861f157e) (w 0x23ea0d7c7f71402 0xe8c6ac42a187aa 0x2cec3268298898f 0xb2c00f8d5907ba))) (q (q (w 0x3e4670890f19ce 0xcc4196800901ea 0x2c5417384c711f6 0x7c4a6869b1ade) (w 0x6bc2108a010fee 0x9ec142825481f3 0x9941b7810b06e6 0x1c1446781f90456)) (q (w 0x356439083dd057a 0x253434d8d6f05ce 0x108467387f7003e 0xa8450080f9035e) (w 0x244c4ec87e281f3 0x1794219860108f2 0xe94487864d122a 0x8ac1d382650abe)))) (q (q (q (w 0xb9c23f8d59057a 0x253434d8d6f162a 0x28043fb869d003e 0x23a40d7842119ce) (w 0x2014359425581f2 0x3c6432685d504f6 0x34444878143122a 0xaf436483d107c2)) (q (w 0x23ec1898d590e42 0x339c07c88e904aa 0xb9c165842108fe 0x1a6c58a89191ade) (w 0x253400f8a010fee 0x1a6c6b78baf035e 0x25343fb8a01003e 0x5a448740f9835e))) (q (q (w 0x2c543ee89131232 0x1fdc500801f1ac6 0x241c489425588fe 0x18ec2ea862d0533) (w 0x10cc23c87db14ce 0x321c48a847f121e 0x954329801f0942 0x28046b9851b121a)) (q (w 0x6bc3fb894d01f2 0x12842788c87156a 0x25343fb801f1ae6 0x1c0c3504255835e) (w 0x95425684630e42 0x1fdc500801f01f2 0x3e60d78421129a 0x24343298b8d0531))))))) (q (q (q (q (q (q (w 0x2ad448789150a36 0x24644a684a1190e 0x35cc27884fb0d7e 0x7c50087f7035e) (w 0x7c0d78d731522 0xa8c4d942558fee 0x321c12a85e50bc2 0x35cc25084fb09e2)) (q (w 0x7c07c807f1d7e 0x6bc4a687f71402 0x102c01482a281f3 0x321c2f285e11366) (w 0x95427d851b09e2 0x280400f8d730942 0x1fdc0d78421129a 0xbec6b7822a84ab))) (q (q (w 0x1fdc500801f05ee 0x1a843818c128533 0x95425684630532 0x253421080f911c6) (w 0x7c50087f7035e 0x7c5488bfe81f3 0x6be07c85d10b9a 0x309212aca5f0455)) (q (w 0x1ea14cc6a90bca 0xcac07a83d10012 0x1c941ed83d71ca6 0x12a414c89190d86) (w 0x13ec53c86970cf2 0x17445ff84f109fa 0x6bc00f866b0b9a 0x2ffa03dc0f9093a)))) (q (q (q (w 0x3e42e685d11932 0x6bc335807b0bc2 0x2e344864299803e 0x1ec48982991232) (w 0x29e42788ab5121e 0x194c335891517fe 0x12742e6801f035e 0x244a03dc0f90ba2)) (q (w 0x194c34b8b8d184a 0x7c6438915121a 0x243c5d880f9093a 0x14ac64385e5156a) (w 0x12742e6801f0a32 0x3e20d7c0f91232 0x13c40d7429994ee 0x27cc47d41af8532))) (q (q (w 0x32642ea83a30c76 0xecc21986c3060e 0x2ad43928653121e 0x13ec2788b2d122a) (w 0x238c0d78bff190e 0x173424e85d100f6 0xe7203dc0f9003e 0xe8c3ab88fb038e)) (q (w 0x32642ea863b107a 0x243c219807b1662 0x2cb43298915156a 0xc1c27c87250766) (w 0xfb464384fb0d86 0x6be27880f9003e 0xa66454811911d1 0x188c352830105c9))))) (q (q (q (q (w 0xf145c6822b1226 0x2ec439286530cf2 0x27c42a781c711f6 0x2cc429684fb0fda) (w 0x130448a843300f6 0x146448681af1232 0x13c46438ab5121e 0x14ac00f84f907da)) (q (w 0x71c53242a381f2 0x194c1d983d511f6 0x2cc427d8bb10e4a 0x238c48a843300f6) (w 0x308c1f886070492 0x14b464d82990bca 0x24341518c491226 0x243c0d789190a32))) (q (q (w 0x13e42788c87156a 0xfb407c852b003e 0xacc156839e835f 0x29e42128c24838f) (w 0x160c60642a387de 0x2ec42b2850885cb 0x13043f6865313e2 0x243c2198c49171a)) (q (w 0x29e4489890d05ca 0xb9648a80f9003e 0xa8a1b9c5951815 0xdcc64382e50bca) (w 0x3e448c81af003e 0xdce07c87a905cb 0x7c1b985951969 0xb9607c82e500f6)))) (q (q (q (w 0x6bc00f85e714d5 0x1ec17286a90036 0x250a1b9c42501f2 0x1ec1b989130c46) (w 0x1a7c00f872714be 0xfe4019437380f6 0x181411689508067 0x106c21280331226)) (q (w 0x2b6c47481af07de 0x2b1453c890d0532 0x3e417286a90036 0x25474288ce8037) (w 0xe9e1738a1c8747 0x2b1445483dd0035 0xdcc33b88e301f2 0x1814696401b803e))) (q (q (w 0x4545088a05045a 0x174c0f6801b119e 0x109453c890d00f6 0x238c0d783ef0836) (w 0xdcc33b8ac51152 0x3afa00dc0f9003e 0xe9c00d43a38746 0x6bc1f788e30746)) (q (w 0x3e400f83730cee 0x1c941e6821a8037 0x287417d822b0dce 0xfbc212801b1742) (w 0xdcc33c8677158a 0x174c172801f035e 0x233a00dc0f900f6 0xb4404a82850f0a)))))) (q (q (q (q (q (w 0x238c41e89d705aa 0xb9c11682dd0c76 0x287430286530baa 0x6bc03d876f0546) (w 0x243c219841b084a 0x2fdc2ca89150b06 0x3e400f801b1376 0x17845f488708437)) (q (w 0x3c445fb84250436 0xb9400d89bb0b06 0x3e400f807b035e 0x1ee1ef88ce8037) (w 0x254c47d41af822a 0x25cc289821b87ae 0x7b441e83db119e 0x1754654863b07be))) (q (q (w 0x2c5475a865308c6 0xfbc2ca85350a42 0x6c4a389f70a56 0xa8e2a0801f01f2) (w 0x24345b28c451179 0x165429a88a90a42 0x251c4fb852b07de 0x1ec00f80f90036)) (q (w 0x14846c08c250e06 0x1ee07c801b13ee 0x2434172cd2d1ac1 0x6c07c89f70a42) (w 0x39414543738866 0x190455c82ad0022 0x2e342fa80470b66 0x24e444885d707f2)))) (q (q (q (w 0x1fc452d88250fbe 0x1fb44f8854f10aa 0x39621984c10a16 0x3943458b8d1225) (w 0x1fd44b9807b06e6 0x18dc2f282cb0a16 0x10cc15189190982 0x3e44fb8521121a)) (q (w 0x148448681af0036 0x3e44fb85351152 0x12942e9407b8036 0x153a0d7c21101cb) (w 0xfcc4f8816502f6 0x11e46b087630fb6 0xa14143848f0e86 0x245c58f8ebf1126))) (q (q (w 0x238c21986370896 0x45c08784c100f6 0x243408a88cf035e 0x165429a88a90a42) (w 0x14ac4a383ef003e 0x43e07c801b13ee 0x1c9208bc01b122d 0x30944678703133e)) (q (w 0x1654290870907b2 0x3e44a3852b07de 0x23ec00f801b13ee 0x179403d88e3050a) (w 0x27c42a786370d52 0x1304087850b0fda 0x3e44fb8521121a 0x347a0b2c4330036))))) (q (q (q (q (w 0x1a2c58f8479035e 0x27dc29583ef0b2a 0x7c07c801b128e 0x296c0b2863f122e) (w 0x43c28587f10fbe 0x27dc290890d0982 0x10cc31b80f90036 0x45a087c07b11c6)) (q (w 0x28f446781af18fe 0x20f441d89730fc2 0x1754654863b03da 0x2c5475a865308c6) (w 0x1484486810f1232 0xfbc2ca85351152 0x6c4a389f70a56 0x10cc2a0801f01f2))) (q (q (w 0x2462087c07b11c6 0x2ba447488fb10a2 0x2c7c75f8033050a 0x1484486801f1c16) (w 0x3e44fb85351152 0x178403d88e30866 0x6c08789130c6e 0x347c0b08b348067)) (q (w 0x6bc45e81ef119e 0x165429a803316aa 0x7c4a3852b07de 0xfe403d88e30866) (w 0x1484486810f1226 0xce00d80f913ee 0x56428589cb0375 0x117462a855f096a)))) (q (q (q (w 0x43e2ff8d2c80f7 0x14d445489cd07e2 0x3ce40f686370bca 0x243c2d587210e06) (w 0x14ac1f785950066 0x1484486801f128e 0x45e00d80f913ee 0x1f7c01883f108ed)) (q (w 0x10c4f387bb045a 0x23a4112831314c2 0xf44005848f0532 0x64444983dd11f6) (w 0x6bc0ef81e1147e 0x246448b890d0a6a 0x297c5fd843d0856 0x2a1c0d881590766))) (q (q (w 0x14842d587271e72 0x27dc29583ef0b2a 0x7c07c801b128e 0x10c08b88ce8087) (w 0x251c1f78a8702b2 0x27dc019890f0a56 0x2932021c0f90036 0x1fb452d88550bfe)) (q (w 0x243408a850b0fe2 0x1c0c2f285351152 0x165429085ab0e42 0x3e44a3852b07de) (w 0x45e00d89f7003e 0x224c247810f1ac1 0x2a4c08b88cf035e 0x12d42ab84e3000e)))))))) (q (q (q (q (q (q (q (w 0x10ac39087030086 0x24342f28bfb0b56 0x14ac1f785950a42 0x18dc07c894713ee) (w 0x245c00f8033121e 0x228465440438036 0xfbc2ca8b1508c6 0x6c4a389f70a56)) (q (w 0x1ea087c01f01f2 0x7b408788cf022a 0x10c58a84631952 0x14844868033121e) (w 0xfbc2ca85351152 0x6c4a389f70a56 0x16ca019c01f01f2 0xa6447485d50626))) (q (q (w 0xf641ee8c2511f6 0x3afc24781691226 0xf7c0d788e31126 0x246448b890d0a6a) (w 0x2ff448787210e06 0x7c2ca8671162a 0x27dc29583ef0a42 0x6c0198915128e)) (q (w 0x22dc45e404381f2 0x1fd44b98b651722 0x233c08a899f1936 0x24645fe890f0086) (w 0x24543388b150e4e 0x22a41f785950066 0x148429a852b121a 0x3e400d89f7128e)))) (q (q (q (w 0x23a200dc01f0e12 0xc4c47d401f9ebe 0x10e18983628067 0x7ac07cc3df0149) (w 0x45e6948478821f 0x22f2063c0c708f1 0x19e468d4165842a 0x5ee35f891882d3)) (q (w 0x338421581591669 0x19e461c41b18ab2 0x7867a4891083bf 0x2452145cc7711d1) (w 0x1fe44bf42a38866 0x2754473437382ea 0x143a1d1ce0d1202 0x19ac6ac43a78982))) (q (q (w 0x192422c8b2a898f 0x323c15c87268a57 0x5322a5c6791496 0x15222a9c6b3144a) (w 0x1d4c43945ab8aca 0x170608a850a8b67 0x143a316c57116b1 0x141c23e468b8fe6)) (q (w 0x1d3a283c7e103ba 0x11d428746979a12 0x16f234dc54f03ba 0xdc06a469d83e2) (w 0x1edc4394705813a 0x36746628f3a8ec7 0xec09989a08edf 0x1e162b5821c8077))))) (q (q (q (q (w 0x21aa2d7c4330b5d 0x6ec3aa87918036 0x2fe05f8eea8f4f 0x35a3dbc6230d49) (w 0x7023ddc0730942 0x6c5c447d181fe 0x1f8e1a48dc88fbb 0x1fb611382290609)) (q (w 0x21ca3f8c09503b1 0x338c57547f594b6 0x2a8a3fbc6550e66 0x14cc4dd47f98916) (w 0x9ca3fece5b0ff7 0x1bb46a748058ada 0x188469d48218452 0x1dba2c8c9bb0b22))) (q (q (w 0x1f84435476f842a 0x19ac4a68726904f 0x17942f18623132a 0x1d8e2198762906b) (w 0x11e241bc43b1bc1 0x28245ab483b8856 0x215e584891290a3 0x12400782811469)) (q (w 0x1d5444181d9073e 0x1263a789af10d6 0x1f4a423c827108d 0x2012241c4870906) (w 0x2ef4435448782d6 0x21e242dc3f9100b 0x2b040ed487b8d96 0x177411c85f49123)))) (q (q (q (w 0x228628f88a28beb 0x1902451c01b0e9d 0x5d448247f58fea 0x3c4c48848ab924e) (w 0x89433c8a18916f 0x2496189887c920b 0x1432493c73310d5 0x192a495c11915aa)) (q (w 0x2f8249cc7270572 0x44c572494388b2 0x3a041388994928f 0x26861f489bc92a3) (w 0x26ce2cc82150ba5 0x272e0ab84271509 0x6fa4e6c05f1b6d 0x14cc63849d9830a))) (q (q (w 0x122c2e449e78a5a 0x6ce0d981b68b93 0x2a0a064c0cb0191 0x11f2065c7070dd6) (w 0x1e463b41b7812a 0x25347334079824a 0x154e2eb855293e7 0x1ea24fbcc970a15)) (q (w 0xfe41d34a0196aa 0x1f622f807c874f 0x2442504cb5f1219 0x10fc3264a118cc2) (w 0x28fe6be88d49433 0x37dc0fc818901f9 0x18c44984a4d83da 0x3340fc489b9136)))))) (q (q (q (q (q (w 0x22944bf493183da 0x38d4297838c914b 0x8941148c1d0dc2 0x25fe722867a8dc3) (w 0x2af252ec48f08f5 0x1b8c71a4a6b8856 0x29dc29d43818702 0x38d455f84fb143a)) (q (w 0x1044209868e8a77 0x2a1608c850c9507 0x76a548c7ef0299 0x1f5c4874a93896a) (w 0x2454489890d1232 0x244c2a989189547 0xfba2a9c01b122a 0x162c6054ad5943a))) (q (q (w 0x2bae1258bf095d3 0xfae1f586eb1cf1 0x3ce2549c3f91525 0x2c7e7a084fb0f62) (w 0x2cbe37284d50d85 0x111a598cf2d1bed 0x224a223c07300d6 0x7c645e88cf03e2)) (q (w 0x22da59ac6df0d7d 0xfb45034b59827e 0x27f639a89fc940f 0x16da2f4c5810bd1) (w 0x166454545b78602 0x27b610489ec96bf 0x20a39ac7350f09 0x15c445740838e72)))) (q (q (q (w 0x186e567861a8e73 0x30d23c2c3e9188d 0x14d44f348af8036 0x2cfe3998b3e93cf) (w 0x276a426c7371099 0x1cec38549db8426 0x2d9600d8da28e17 0x20a03dc46700f5)) (q (w 0x1cdc58340838df2 0x2c1e00d8b4e8e6f 0x21ea5a7c22916f1 0x1cec5b347318e62) (w 0x21ee29088a08e77 0x1ec2450c01b15cd 0x6c5b945cd8b9a 0xc9600d83248f63))) (q (q (w 0x28aa3ecc56b0fb1 0x1b866b18abf0dc2 0x28ae39284671a91 0x33a428b819116d5) (w 0x32520c8c4d91e6e 0xeec6774ae7880e 0x23060b588c096cf 0xbce3bd879f05e5)) (q (w 0x26c61b4815f1361 0x12742788c871569 0x38725b5cf4117fe 0x2dce2a7850902b2) (w 0xdca221c4590885 0x243c47d88cf1a3e 0x2de63428b2a86e7 0x14ac3518f050d3d))))) (q (q (q (q (w 0x23b25c6cb810cda 0x722476c8ad0226 0x6760d1819d00aa 0x1802161c2c30385) (w 0x1c7a5c8c6231d96 0x5d46a24b9386f2 0x286c79481d89743 0x137419486c69437)) (q (w 0x2ef602d81a28653 0x37da5f0c05f0891 0x2bca5f4c1ed038a 0x2e345654bed9172) (w 0x246c2e4891697e7 0x1fc22e4c9111226 0x26223f8c86b0eaa 0x2c524c4c19f1c16))) (q (q (w 0x18c2606ce5d058a 0x11e2318c479193e 0x76261ac63b195a 0x4b478644098812) (w 0x30f603989bc9873 0x243c44985b511f5 0x311646785b58036 0x3ea3afc01b0ebd)) (q (w 0x6740e14c47825a 0x31261fc81da833b 0x314e2af8d130ac5 0x31863248d570ca1) (w 0x1932631c51f0c65 0x1f7c0db4b399672 0x253465847ab8f56 0x12d42854c6589f2)))) (q (q (q (w 0x3ae075891098d7 0x3622408c66d1021 0x32166308c7f8dc6 0x1b0a57ecafd0be1) (w 0x8ac3738e53018a 0x7f42428e20818b 0x47c51a4c97843a 0x8aa656c377024e)) (q (w 0x36a217ac2f505f2 0xfc40ed42f9831a 0x266e22b899a9963 0x27624cbc533132d) (w 0x2d5453c49d981fe 0x1664544872c9967 0x32d64f088a28e5b 0x2a9a668c61f18c9))) (q (q (w 0x1d3c5f6887513e2 0x5525f6c8b919c6 0xbbc57041558626 0x328448d4ae1810e) (w 0x328600d89171226 0x11e2193c32710e5 0x22e445d4cdf8866 0x22e645f88fd02c2)) (q (w 0x26ea45dc67914dd 0x2e6442848bf8c4a 0x1d5428348518036 0x2e661428af28a0f) (w 0x33be48b87371225 0x22a23dec2fb0f79 0x25bc6964a3d947a 0x296c31d4d0987e2))))))) (q (q (q (q (q (q (w 0x243c48a843310e6 0x18a44ac4d0b8036 0x2f4a314c3f11a5a 0x10cc45187910a0e) (w 0x382c6eb4bd3812a 0x72689c9171126 0x1c6a34d1d94f6 0xa0c0468bf89a8b)) (q (w 0x353e08f8e049a8f 0x113622684550c75 0x354e131825b0be1 0x2afa49cc6731271) (w 0x21726b0cd6308c6 0x166c73f4d678bbe 0x2e365ee8b8c9ad7 0x35f64548dbb1221))) (q (q (w 0x25da6a5cd4b11e5 0x2ba46434d87850a 0x1cbc4b9821a9b13 0x44c2df8b590036) (w 0x5f210dc8a911d2 0xd846f48011008e 0x1ebc4c581bb01b6 0x1bfc43789730ec2)) (q (w 0x265448e86cb13fa 0x2d6400d81fd08fe 0x27d206dc1130b7e 0x27f608987af1bd2) (w 0x1c0430480db1d79 0x27f440a886f03fa 0x23a448d801b0436 0x22a42df8b5915b6)))) (q (q (q (w 0x24744ca8ebc81b7 0x284c38086cb0c12 0x86e23f801b10de 0x44044841709dd) (w 0x6ec0a3814506c2 0x25cc3b087af1316 0x7f410e84530436 0x44c2df8b590036)) (q (w 0x22a406d88e30ebe 0x36e56d88e91236 0x11f20a2ccc51515 0x6c41341478fc2) (w 0x21b440b86a483fb 0x11fc4ea814d05ce 0x7f452e847b122e 0x33a210dc3f90036))) (q (q (w 0x34b419344179462 0x18a419344ef8036 0x2a646258c7907de 0x105c27785df1a4e) (w 0x137c54385630856 0x25c04f800b1386 0xc9e03f801b0136 0xc9c2778d0f01f1)) (q (w 0x31a207cc42b00fe 0x158c26f80a107b2 0x2862ef8a4901f2 0x21ac2b187f31525) (w 0x28448984ef0856 0x6c03f890d03d2 0x270c6a684168143 0x28605084d9004a))))) (q (q (q (q (w 0x3a0207cc21b1125 0x318a10dc979139a 0x2ab422e89110a42 0x243c21589cd088a) (w 0x24441008ea4864f 0x19b44de8a791152 0x86c48e83270c9a 0x275413d82e71c16)) (q (w 0x1400d807f17f2 0x238c0138d2b1226 0x7404d88930146 0x9425a80290142) (w 0x3e454640a1951a 0x26c47180a1121a 0x34ac489807f0146 0xa32050c0270052))) (q (q (w 0x330c0ba80f98f1e 0x275446182a902e6 0x5d4150420197f2 0x25cc10081dd11d2) (w 0x2472150c01b0e5e 0x2b43fe82050c5a 0xa0c3a18775014e 0x229408a88a9023a)) (q (w 0x49447483d511f6 0x1fc31b800d0542 0x238c48680a1119e 0x9c0148d2b1226) (w 0x3cd2193c9110036 0xb4c1d08231055e 0x2242118c39f05ae 0x13bc70c842d090a)))) (q (q (q (w 0x8c414183271a5a 0x23a41ea88fb02ea 0x1fcc1508125023a 0x21ac4eb87570fc2) (w 0x1aa403f88e30e5e 0x233c006801b0c6e 0x244c486890f0142 0x8c601380291a56)) (q (w 0x12245928a910a1d 0x4944138e1908fa 0x224c69683db11d2 0x1fc4868231013a) (w 0x34ac489800d0036 0x28446780270052 0xf5c2da4231921e 0x233c04e889303ea))) (q (q (w 0x8c429188a90142 0x6c0898200864f 0x33ba100c8a9121e 0x7b40a0856517fe) (w 0x5d445282a1101e 0x80447483d511f6 0x18dc03f832711c6 0x233c489800d0036)) (q (w 0x12d4278890f0142 0x246c29188a9004a 0xa469582310a42 0x5d44fa4201804e) (w 0x6c04e88930fd2 0x244448780a1119e 0x73415043278402 0x58445e83cb1d4a)))))) (q (q (q (q (q (w 0x30f45f44417921e 0x2b6c2e4448983c2 0x2f4039821b137a 0xc9c05080a7004a) (w 0x24441188ea5003a 0x9c0148d2b0402 0x2b6c10d85c88b6b 0x16d40e282130182)) (q (w 0x105c2448ea51cba 0x1fc0ac8161117a 0x243c467800d0c6e 0x238c1008911004a) (w 0x7419380a1014e 0x34ac48983d50462 0x86a060c0270052 0x1dac75e89bf1cee))) (q (q (w 0x1fc75281d90812 0x9405088cf0036 0x8c400e82011222 0x244c1ea88e9046e) (w 0x238c01380291a56 0x369210dc0c1064e 0x15ac40744178796 0x7844de8417123a)) (q (w 0x6c060821b1bee 0x244401284b5121e 0x8c400e80a10402 0x11ec1fa8aae8183) (w 0x1f842e185670a9e 0xa8440780e113e2 0xecc409874f10d6 0x244c00d8df70912)))) (q (q (q (w 0x86e46781751222 0x3af42b589791239 0xdcc2048acd0856 0x23ec76981750436) (w 0x1fc053801d0182 0x233c006801b0c6e 0x9425a890f0142 0x34ac10089110462)) (q (w 0xc9c47180270052 0x29e26c80248143 0x306397897306d1 0x1562100c01b1521) (w 0x29fa10dc42b1526 0x6c06042318a66 0x245421984ee8183 0x2e9456542a1921e))) (q (q (w 0x9946f843278cd6 0x25b21b9cd171ac6 0x17c42ee881d1c56 0x3c1a204c873104a) (w 0x1ea475844178c16 0x1942244c6df184e 0x2f2a277c6490f26 0x247a2dac8930ede)) (q (w 0x131c4ca45c9998e 0x1d0e2b587948c53 0x7aa3afc4331441 0x7123b0c09b025e) (w 0x240358109069a 0x245c7058a7c8213 0x16ce2d986948f27 0x235c46987d711b1))))) (q (q (q (q (w 0x205e36f8a2a8fd3 0x3b6a437c7f30a15 0x169448b437f86fe 0x132a2d2c9111126) (w 0x148c0f7489189d2 0x3cf432548d39bee 0x25dc73d8e24923f 0x176a4bcc2851302)) (q (w 0x88c3c08e7b17f2 0x25e417582ed0e8a 0x1b0a4bcc2851c22 0x7aa4c5cc8d14aa) (w 0x1d7a4e6c181012e 0x1d7e484894111ca 0x239667b851519d9 0x1802484cd61183d))) (q (q (w 0x44c4a949f59c62 0xcac6468f5692a7 0x273610489cc93fb 0x1b0c2fb80f30a2d) (w 0x288638186bf8d7e 0x1cb478080710d01 0x16642e98b55094a 0x367453f8f3a8d03)) (q (w 0x2060408e548e5b 0x1c9a515c58f1bc1 0x1f4a52ac3c90cf2 0x2e244b08567090a) (w 0x29f643589a306ca 0x153a545ce670ba5 0x1ffc0b7888301c6 0xfe4286486b90d6)))) (q (q (q (w 0x15942e784789107 0x173e2b1855d0856 0x10ac40585ab0ab1 0x5640ec80c70eca) (w 0xde41b040c78b9e 0x173e69f8a4e8b57 0x11da263cecd098d 0x47434d47658a86)) (q (w 0x131c740411d8986 0x1a6e0ba81dc898f 0x2ae2548c16b1179 0x12fc35b4a938856) (w 0x210439e87c7061e 0x1a243348845107e 0x12c00982b104c2 0x328c16b8ac90826))) (q (q (w 0x21cc412872f13ae 0x1fd4228874f10aa 0x175464a430f8bae 0x246426c89c4897f) (w 0x20fe1de88768f8f 0x2e1a420c6cb0fed 0x108453f4827904e 0x6c67149c5803a)) (q (w 0x2abe2eb8be2955b 0x1cce39983bd1025 0x330455cc9f11145 0x194c7314acd82d6) (w 0x177c5ee8cd896b3 0x2bdc2a28696970f 0x2e96365831310ee 0x9ca5e5cd2b1231))))))))) (q (q (q (q (q (q (q (q (w 0x1d1a23bc4770b86 0x153263cc5670ad2 0x17d459247658eca 0x1e04763847d0866) (w 0x121424085c30e8e 0x1ffc4d188250eca 0x12dc260879110e6 0x4244f645f587f2)) (q (w 0x27b427e81088ecb 0x12042a64c8d8302 0x205c48c45698ad2 0x328e0398cd4902f) (w 0x25e2677c2851551 0x296c18983090622 0x1cbc4398cef13ae 0x33ce679891892f3))) (q (q (w 0xc4c4928b6f0d2d 0x37fc12f82d49a57 0x26fc3b48751045e 0x3c4460247698ed6) (w 0x2dae2c18b6a9a9b 0x36466ce89bb1e75 0x2c063cb87ef1601 0x15726d1c1131151)) (q (w 0x1b1c48c4dad8b06 0x1a8c2118d588d8f 0x36ee53b86a29b73 0xe6a538ca711231) (w 0x1abc3634dc993a2 0x2462357c4b50baa 0x267448c4dcb97ea 0x1a6e04a869a933b)))) (q (q (q (w 0x3a726e7c01d1629 0x2146a14dd78c4a 0xa2421b86409a87 0x216e00d885a8c83) (w 0x372570c48f15c1 0x351448c40dd93a6 0x2454420891693a7 0x1fdc48a4d45923a)) (q (w 0x37be3618b190d92 0x34247af8b991229 0x12d40ed864f11d2 0x24342998ac51bde) (w 0xc1c0a687ef11a6 0xef4467815f1026 0x7bc0f887fd123a 0x6c6fb8917117a))) (q (q (w 0x37be6fb81ef0a6a 0x24746f7862d121d 0x37dc0f781f10ffa 0x24526f7c01b117a) (w 0x2fb465f82731a0a 0x37bc396890f0ae2 0x2bcc43a89f104f6 0x57c0f68ce30e9e)) (q (w 0x1ff448e83bd119e 0x22f46fb81ef03e2 0x21d45bd4bed8036 0x6c6718813101e) (w 0x7b4396890f0ae2 0x24741de88cf02be 0x37dc0f781f10ffa 0x2ff45624b7b917a))))) (q (q (q (q (w 0x243c29a891b1a8a 0x26bc4f8888511a6 0x2dec671874f10ea 0x1ff448e83bd1232) (w 0x22f46fb81ef03e2 0x7ba5bdcbed0036 0x37be6fb8bed8a6a 0x3854684880911d1)) (q (w 0x1c5c53986c9122a 0x2b026fac01b122e 0x230c54180130096 0x385447481251012) (w 0x6c25a86c90e1a 0x21e430b86fa9bf7 0x9cc6fa83bf1bf6 0x2554424887513e2))) (q (q (w 0x338c3a784b5096e 0x15c447d880f029a 0x22f45bd891702c2 0x24742258997121e) (w 0x246c3fe8ac5094a 0x14cc291890d119e 0x7bc0f881ed0a5a 0x58600d8def1bee)) (q (w 0x5cc5e28b6108f9 0x23146608433039e 0x1f7c0a687ef122a 0x6c3a789f110e6) (w 0x73c5fa8784839f 0x14d4562844b08ce 0x15c4291890d1cb6 0x5840f6872d121e)))) (q (q (q (w 0x7c43fe891d117a 0x5864678df703de 0x23ea0e7c01b0fe1 0x6c2d943bf96f6) (w 0xafc15e8b9e8b67 0x1304365897a8c2f 0x10d42a7474f8036 0x5bc08e478582e6)) (q (w 0x1fc642b8916823b 0x2aca42bcb8508f1 0x2462374cbc30dd2 0x177c63f487993d6) (w 0x2e4c52c8b88918b 0x136448c49978036 0xcc6354833089b3 0x246218fc31f1231))) (q (q (w 0xc8c48c43218642 0x1b8e37189188647 0x2462373c6e71231 0x1b0c48c46c18d82) (w 0x1b1636289188d87 0x1bca2efc5df1231 0x1aa437a46f38d52 0x260e4c189188deb)) (q (w 0x24622f2c6a90bc9 0x1af448c46bb8d76 0x1ae635c89188d7b 0x1392197c6a9065d) (w 0x6c10e44e58d52 0x1b7e36f8918843b 0x1bfa372c6e51231 0x6c38046ff8036)))))) (q (q (q (q (q (w 0x1bee00d86fa8e03 0x246237ec01b0df9 0x135448c44d189a2 0x138e35484e289ab) (w 0x246226fc4df1231 0x6c34944dd89ba 0x1a3e00d868e8d27 0x1a4238cc01b0e31)) (q (w 0x6c38a46918036 0x152600d85488e2b 0x1c5a2a6c01b0a99 0x1aa419647178036) (w 0x1a5600d8694865b 0x24622e2c01b0b89 0x1aa42f149eb94f6 0x294e3548a528bc7))) (q (q (w 0x246252cca991231 0x6c2e54a7b9642 0x2a6658a89188b97 0x2462333c01b0ccd) (w 0x6c4044b15965a 0x281e50389189013 0x2e72590cbc31231 0x256448c4b2d8d52)) (q (w 0x1c7e00d871e92b3 0x1cba5b0c01b1751 0x6c0a6472f8036 0x21ce00d8872829b) (w 0x21f2433c01b10cd 0x2c1448c487d8036 0x2ca65948918960b 0x2462442c01b1109)))) (q (q (q (w 0x315c48c4b7b978e 0x2e263548bfa970b 0x2ff2438c8711231 0x6c4434b9d8d52) (w 0x2ea63548c70910f 0x302a5d8c6a91761 0x25bc48c4bc38d52 0x2d263548b4892df)) (q (w 0x24625e3ccc71231 0x33d448c4bf59862 0xb6016891897f7 0x24624b0c01b12c1) (w 0x345448c44298852 0x302e00d8c9097fb 0x1bc2618ccd91231 0x1aa469246f18d52))) (q (q (w 0x258e00d896298af 0x25ea4b5c01b12d5 0x6c20f497b8036 0x31c664c8918883f) (w 0x2462259c4b31231 0x27a448c47a18f42 0x1bde37b891893d3 0x259a588cb111231)) (q (w 0x1aa46e949678036 0x32466a4891898ff 0x378a5e7cbcf1231 0x37cc48c4c998d52) (w 0x33666768918998f 0x204a671cded1231 0x37e448c48138036 0x33a6674891899db))))) (q (q (q (q (w 0x32da5bbc01b16ed 0x1aa47264cb78d52 0x2a9e00d8aa699eb 0x2462536c01b14d9) (w 0x3a5448c4d159cba 0x2c8e59189189a4b 0x24626a4ce971231 0x2c3448c4bd197a2)) (q (w 0x374e7208918961b 0x2aa21d4c3a91231 0x6c10f4aa98036 0x32f665e8918843f) (w 0x24622dec01b0b79 0x6c5644de39c72 0x275600d89d49593 0x11aa389c01b0e25))) (q (q (w 0x6c579446b8036 0x2bd600d8af495e7 0x24622dcc01b0b71 0x6c57b4325864a) (w 0x2bfe00d8afe95ef 0x2462559cab31231 0x6c4b64ded9e86 0x32fe00d8cbe92db)) (q (w 0x2c1a30dc6a90c35 0x6c3944b078d52 0xdee1bd89188e53 0x2f22625cc4b1231) (w 0x6c5724bc98d52 0x2ba63548ae895cb 0x1732129c6a904a5 0x6c0cb45cd8d52)))) (q (q (q (w 0x217642e8918832f 0x2fe200ec01d1231 0x233448c4bf98036 0x37be7a28918919b) (w 0x203a4f1c01b13c5 0x6c316480f8036 0x6c3ce462d9232 0x2d3e3548b4e8f3b)) (q (w 0x15ba1b2c01b06c9 0x6c1d1456f8036 0x37ce75a89188747 0x249259acb351231) (w 0x6c02449258036 0x1a7600d869c8093 0x24624a3c01b128d 0x6c5c74d2f9a5e))) (q (q (w 0x1fd600d87f4971f 0x20d23b1c01b0ec5 0x6c42348358d52 0x230e00d88c2908f) (w 0x2462402c01b1009 0x1b8448c43818702 0x2a8e3548aa28dc3 0x154a6f3c6a91bcd)) (q (w 0x6c54145538d52 0x324e3548c929507 0x279a58fc6a9163d 0x64448c49e78d52) (w 0x1a5e00d86968323 0x2d9a597cb2f1231 0x320448c4b678036 0x314e3548c529903))))))) (q (q (q (q (q (q (w 0x2142606cc0d1231 0x347448c48518d52 0x35de6bb89189a3b 0x2e4a5adc01b16b5) (w 0x6c4524b938036 0x325e00d8c96914b 0x2462194c3291231 0x342448c40c5818a)) (q (w 0x321664289189a13 0x24626a3c01b1a8d 0x35fc48c4d6b9ad6 0x122624489189aff) (w 0x24625ccc01b1731 0x1afc48c4d679ace 0x17262e489188d7f 0x306a4c5c98b1231))) (q (q (w 0x28448c4c1b8036 0x29f600d8a7c8143 0x13ba472c8e51231 0x1aa46c444ef8036) (w 0x288651089188d53 0x31a053c0a71231 0x6c43540c78036 0x102600d840890d7)) (q (w 0x209a187c01b061d 0x271448c48278036 0x2e1e5c38918938b 0x17d25d2c01b1749) (w 0x6c2b445f58036 0x33be00d8cee8ad3 0x34aa4bcc01b12f1 0x32ac48c401b8036)))) (q (q (q (w 0x34ae6e789189957 0x24620b0c1611231 0x231448c46e98dd2 0xd64a48034918b) (w 0x283a118c2311cb5 0x2c5c48a49198426 0x252648788cf11f6 0x14fc28884270061)) (q (w 0x3af4650453f9e46 0x2c5e25a8b56941f 0x243c650c5d7199d 0x136469a4d899226) (w 0xef4553839e9a6b 0x259a553c16b0ae2 0x2a3a6e7c893091a 0x1844e74a8f8aca))) (q (q (w 0x1c9433b86ee939f 0x175c71746ef8e4e 0x25844884df590e6 0x245439c88bc9bf3) (w 0x240c4b589008e73 0x3a4419f86969bf7 0x38063978757061a 0x381666b81a30389)) (q (w 0x154a33ec67d1b25 0x23a26c9c8e90626 0x382648989151e0e 0x2d6a706cebd104d) (w 0x1b2438f4e0f8626 0x77270dc6c31c2b 0x3b9c6d04e1d8122 0x36863c887ff1346))))) (q (q (q (q (w 0x1f72712c5951911 0x194c38a4e2f8aca 0x38de1f48f1c9c63 0x2e2271cc579107d) (w 0x2e2271ec3ed0876 0x39061f6843b0b16 0x2e262ac84f11711 0x1b2c639899b0e29)) (q (w 0x390e07784e29337 0x391e10581831b51 0x33a726c2011935 0x321c2554e5d82a2) (w 0x116455a83ef0a32 0x398e6f7842109b2 0x14061f685011395 0xe3a733c2bd07a5))) (q (q (w 0x275c39743498692 0x39de18386c29cd7 0x1c9a73fc5851811 0x3a161e589b308c6) (w 0x1f72744c56b12cd 0x34fa745c5bf01d6 0x30346488d3f857a 0x2032749c6791d1b)) (q (w 0x1a7c304891119b6 0x3a563ee8910901b 0x3a5e2b282ff01d6 0x19e421185830b1e) (w 0x11fc3ca4e9d93be 0x339c6f785389d4f 0x108c6b28a771ae6 0x2ca474e8727057a)))) (q (q (q (w 0x14e633c8e8d0cf2 0x346a69fcd3f18bd 0x275268dc96708fe 0xb9c17b88e3010e) (w 0x35cc44b8db91d1b 0x161c68d892d02d2 0x160c69f89df0e3a 0x31320b4c6790aca)) (q (w 0x3ac0b44587894e 0x19e44ef862b0b0e 0x24420b4c58f0b06 0x5a459e847f12ce) (w 0x277c315858701d6 0x163c2c186790aca 0x1c760ac8af682d3 0x2bdc35a81590ac1))) (q (q (w 0x359422c88fb0626 0x2e540a68a250d92 0x19e439383b30c56 0x5a4628853914aa) (w 0x5a439382bd0d42 0x57c57b41698cf2 0x29b447183df119e 0xecc18988bd122a)) (q (w 0x14e40b48c7f079e 0x5a463f83c911f6 0x1c7467045618a72 0x173c1f784f511f6) (w 0xf2415e84230ac2 0x5a45748c7f0766 0x1a5a0b4c6790a72 0xaf463f45618626)))))) (q (q (q (q (q (w 0x38941f784250d4e 0x314433c894d09f2 0x3262350c22914a6 0x1c8a35ac2290792) (w 0x1c7648d86791c2a 0x225e17f86791b71 0x24b633c8b151b75 0x1b0c07985011af9)) (q (w 0x1b9439084f31316 0x24b40758cdd1ae6 0xf241e782bd071e 0x8a41a986a10e3a) (w 0xe3e0f68679044a 0x337425089bd1af9 0x35341e7867901d6 0x7439344f383da))) (q (q (w 0x1a8633c8c7f0a03 0xe3e0b4838f09e6 0x31fc6e9864d0bc1 0x2eac02e805f1562) (w 0x1bc19581c503d6 0x19e411483d90302 0x13cc44b80ea89e7 0x89400583df049e)) (q (w 0xd4c0f681690d42 0x22f477e8acc89e7 0xb24038890f122a 0xbfc1ef84c7054a) (w 0x23ec00481690cf2 0x272c0e146e587b2 0x3ac07f817f00ee 0x244453a83710dca)))) (q (q (q (w 0x1e5203bc1ed071e 0x246c0ef8565091a 0x1b96488889301d6 0xdc62c83d90341) (w 0x1b9417f87610136 0x5a403b84f3000a 0x1de1c781ed14ea 0x334069803f1ab1)) (q (w 0x19e417f809700da 0x2ac442d891280db 0x60403781c51756 0xf7c127806d01d6) (w 0x42c09781290016 0x29d433c822500ee 0xe3c0b486a1121a 0x1fd2037c35303da))) (q (q (w 0x393421980778bb6 0x245413d885b0f02 0xdd426382c90e8a 0x1c417f812506ee) (w 0x7e4467891b121e 0x243433c82a71bee 0x1bc1c781690d42 0xe3c0f68a751b22)) (q (w 0x337477e8ea680df 0x19e46c8891b1222 0x29d41e781ed02d2 0x393a037c06f071e) (w 0x243c45e89130bea 0x34ac48689110253 0x228c4f888730fbe 0x3dbc53685fc825f))))) (q (q (q (q (w 0x4bc2f1831315ee 0x238c397875711f6 0xecc0b4867907be 0x1bc1e483cf1d56) (w 0x39544f78ca8825f 0x4bc6fb42a783da 0x4be03783cf054e 0x244409489bd1219)) (q (w 0x23ec15282c900ea 0xf7c03688e307b2 0x21cc3ef8df703da 0x358c6be88a313e2) (w 0x4bc07582ff098e 0x1b633c816900de 0x77a03ac62b0b0d 0x1d633c80751756))) (q (q (w 0x7140ac8b5b11b9 0x22a42ce8c268253 0x1bc03680751e96 0x4a415f8d62854b) (w 0x30ec36489151b26 0x23ec18982a50e56 0xf6433c8c9106a6 0x4bc036807503f2)) (q (w 0xa9c48881ed00de 0xbdc6f8406d80de 0x2ed2037c2251ac6 0x166474a4075977e) (w 0xf3c33c87270aca 0x3bd4111412980da 0x28ec12f8235121e 0x2b2a097c28505a6)))) (q (q (q (w 0xf642d142a58a96 0x1c9c1eb856511c6 0xa9448788fb0792 0x178c094806d0cf2) (w 0x1b246c942a582d2 0x9ec1d98a4b0e46 0x243c0b5892515ee 0x178c0b4867906a6)) (q (w 0x5ae09488bd054a 0x31fc3648bbb00dd 0x243a152c6790e46 0xecc53082a79522) (w 0x4a41a98313054a 0x2894397875702d6 0x31d2152c169029a 0x179431487270946))) (q (q (w 0x1bc30f8b3d1d56 0x230449042c98cf2 0x1ad415288fa871f 0x5ac0b481290592) (w 0x259a0b5c3530cf2 0x30342b286a308fe 0x3bf44b342a58cf2 0x11fc094806d02d2)) (q (w 0x244433c82c98d46 0x243c406875e8947 0xbdc17f806d0722 0x32442308c8f0aca) (w 0x1c8c27f85a102d6 0x128c15e872702d2 0x5a415381290cf2 0xbfc74542f78252)))))))) (q (q (q (q (q (q (q (w 0x244477e83c91b72 0x4a40b4867911f6 0x268c2a442f785ee 0xf261e488fa8947) (w 0x19e462f82bd0591 0x306a164c2f70d92 0x21e41648921071e 0xf2415e898f120a)) (q (w 0x1c842b2812902d2 0xbdc3648c5f0cf2 0xa9448842c982d6 0x1b2462f82bd0592) (w 0x1b60b5806d05ee 0x2412152cca71819 0x5ac03682a50b22 0x244c7468892854b))) (q (q (w 0x26ea152c2a505fe 0x29dc03682a51176 0x5ac0368679162a 0x1c9c15e8dba854b) (w 0x1b433c8b15054a 0x2e8c37e406d82d6 0x1b240a689551236 0x1c9c39184ff14ee)) (q (w 0x19e403683b31922 0x14cc53a42a582d6 0x5ac64889bb054a 0x19e403683b30e4e) (w 0x118474b86a282d7 0x5ac39184ff0b42 0xecc094872702d2 0x1c62036c67900da)))) (q (q (q (w 0x12442a641298cc6 0xd7c713835c82d3 0x24340858e4c82d7 0xd2c6558c391e1a) (w 0x2452152c3cd007e 0xc8c36142c990ce 0x1c6c16484b50982 0x243c2b282a50cd6)) (q (w 0x2eac4de890d0b1e 0xa962ce81e103f2 0xbde17f807101ad 0xbdc11583010c5d) (w 0x2eac6b9803f054a 0x166c0f681f903c2 0x149c15042a59bee 0x3a6c76680d500fe))) (q (q (w 0xfc6fb858f03da 0x1d2a150c1f903c2 0x5cc25b87d3178a 0x12043f087f302de) (w 0x10cc3c88bd30592 0x149c48a890d0f2a 0x246c20781e117ee 0xa8417e88e3184e)) (q (w 0x163c487859d0aca 0xa866fb81f903c2 0x1b9c47f83210d85 0x1ffc60d8deb02ea) (w 0xc0411587910fe6 0x149c664890d143a 0xfc17b82a117ee 0x78448783ef1ae6))))) (q (q (q (q (w 0xa942b281ed03f2 0x37dc2ce858f0b36 0x106c67f42a1919e 0xb260598980854b) (w 0xa64190ce4d121d 0x163c546890d06a6 0x24521a5c59903c2 0x12d443386b70b2e)) (q (w 0x15947ae8a31153e 0xf7c0a68a25121e 0xe3e21380ce86bf 0xc4c1af809700d6) (w 0x23ec1ee842111d2 0x24441f78f4b07b2 0x16640f681e11152 0xd2c2ce858f0b36))) (q (q (w 0xf7414c8e4c8697 0x1c244c98a79121a 0x35f42ca85bf03de 0xd7e3fd834b8696) (w 0xf262ec8e070d65 0x37da25bc23506c5 0x1814489435f86be 0x182401a8a5d0bda)) (q (w 0x1e442d989d70fc2 0x238c3438e0b0e5e 0x2cc2279c893091e 0x3cc67444ff9b5a) (w 0x3ce5fd8cf310ba 0xfba299c6c91ced 0x2f743358b2900ea 0x13b44bd45878bbe)))) (q (q (q (w 0xfdc2f745918972 0xbf46b043f7882a 0x166e1f88a5c8b2f 0x24722d0c1791249) (w 0x17b648785a38ad6 0x532196c3430659 0x128c42c45f5944a 0x17f649489328947)) (q (w 0x246a314c4c10d2d 0x1e1c332462b9a8a 0xd8447b462f8bb2 0x198e4aa87510dfa) (w 0x1a5a332ca811239 0x130457b856f0e1e 0x32d453946798626 0x1ad632a8df48d43))) (q (q (w 0x2752372c2ad0519 0x804285471b85ce 0x16403181c08e3b 0x1a2e345879080b3) (w 0x23ea07ec21301f9 0x1646fb46658cca 0x1544699405983da 0x1d86272801c8ebf)) (q (w 0x11ea3c3c3ed0b1a 0x118455b47fb891a 0xfa46628bfe901b 0xed472f485d87da) (w 0x59c0b18a6d0e7a 0x8bc11a8e0f0626 0x16ae08c85aa912f 0x267245dc58b0911)))))) (q (q (q (q (q (w 0x1fcc183850b096a 0x230608c87910b96 0x2c9423781270a19 0x170c242880f04e6) (w 0x170e3c887ff0fe6 0x172242bc85708f5 0x21ca482c5df17ba 0x13546404929904a)) (q (w 0x292c7818e80925b 0x24ce2ef8add1a92 0x8a418f87a11b19 0x1b7c6098c1e8f43) (w 0x174c3b784ae9317 0x166454487fd1d0a 0x2dec2318c02931f 0x334c63049cb8bbe))) (q (q (w 0x1b1c66c83470756 0x144ac826b02f6 0x2f2c12685df000e 0x1bfc45a88ec868f) (w 0x1e6c4aa86630eaa 0x1b2446782d10f2e 0x1b0456d83d9042e 0xadc1738b230606)) (q (w 0x362c351827b1032 0x25bc5c0849d180a 0x148c00e8d7f07de 0x8b41a38bc709c2) (w 0x177c4ac826b0c12 0x92c4718005000e 0xb21a3cbcb049a 0x177c1a383ab8e06)))) (q (q (q (w 0xd1e5e5824d12b2 0xb8424ecb810b91 0xd1c2ef8cf71796 0x12762ef849c868f) (w 0x362c31a83e90851 0xc7c5868bd1160a 0x12740328b7b18c2 0x2f2c4ac826b0bbe)) (q (w 0x11146344663868e 0x177c31a83e907aa 0xd1c124895904d6 0x1b02124c6631796) (w 0x9ae2ef83670e06 0xd9c49987a10ded 0x9ac12480c306da 0xd1c4ac8bcb0bbe))) (q (q (w 0x334c65e40c38cc6 0x30e2ef86630186 0x1a1411286351621 0x9ae33885c88493) (w 0xfa41a3c5111b09 0x30c1358b151656 0x85c62243678bbe 0x2cec0f683d107be)) (q (w 0x297c2e986c7074a 0x372c1b387271272 0x9ac5bd80650a56 0x2c42135c49d0bbe) (w 0x5ec59085210e06 0x9ac06185df068e 0x177c59583e902f7 0xd1c1f68b2a868f))))) (q (q (q (q (w 0xc7c01743478bbe 0xcaa1b3c5df044e 0x34bc1b38c61048a 0x2f1c0bd43678bbe) (w 0x374c1ea8aec82f7 0x99416c8ed1005e 0x100c2148d3b10e2 0x177c1f48bf1083a)) (q (w 0xaec322826b0186 0x5ec5e3849d068e 0x22c0b981d88187 0x9960868dde82f7) (w 0x6ec2e2816f1771 0x78453e817b04ca 0x25cc46789111152 0xc9436341bb8e5e))) (q (q (w 0x18dc0f287f484cb 0x2d5c25a826484d7 0x233c3d881751572 0x9ac31b85e10a82) (w 0x9961ee8433050a 0xa9c4b18a8f1731 0x1a8a15dc541117a 0xc9663882d99ae6)) (q (w 0x245a1a3c2611469 0x18dc2f089ab064a 0x2fe475f843304d6 0x1d8c32988a314ce) (w 0xa1411b8ac905ce 0xdb6489826511d2 0x372448683b30a01 0x245c34682ed108e)))) (q (q (q (w 0x18dc2f08541064a 0x2fe40498ebf1a8e 0xac4329872f0eae 0x8dc56482e70ec6) (w 0x2474489826511d2 0x10cc142826b06da 0x247421982ba84cb 0xaee31b82850e72)) (q (w 0xa1415d86530ec5 0xc96428890c8577 0x66e2af8ccb0335 0x22a444981f5119d) (w 0x100e2ef86f686db 0x7d449a8cb3113d 0x7d64708f3303ee 0x17220fbc1831535))) (q (q (w 0x12762ef841d959e 0x244448785a3032d 0x250c61f86a2832f 0x14ac215819703da) (w 0x2e044b7866d16f6 0x3dba0cbc0c30bbe 0x65c3358727074a 0x13643b083ab12de)) (q (w 0x9340108247096a 0x25645e585171702 0x1a0c6bf8bc70b92 0x177c00384071a1e) (w 0x370c120822a8043 0x65e2fd89951b06 0x20543ab839b11f5 0x3446d283b30b4a))))))) (q (q (q (q (w 0x360a120cb8104f6 0x9021d5c3e90a96 0x9d40ab81ed05c6 0x8ac311827704e2) (w 0x65c69783ab1b86 0x145c183832301da 0x1374194837b0d8e 0x116c695800b1c6e)) (q (w 0x2dec22c845f087e 0x30c1f48b810ce2 0x842ef849d0b92 0x13746388b2082af) (w 0x28541b341978bbe 0x89c44c42418656 0x117414d82410dee 0x177c2e483e91702))) (q (q (w 0x3c8401081970016 0x177c336800b08ba 0x90601081970b92 0x26240cf84ef1155) (w 0x2fa4068889b1c16 0xf4c1b38f3104ee 0x292406186f70456 0x34646788e30bbe)) (q (w 0x25416b897d1435 0x28cc1a88be9139e 0xc7c6de86c1045a 0xf7446780d1044e) (w 0x3474471866d0482 0xa745bd846300ae 0x184032829b052a 0xfb401081970016)))) (w 0x177c2e48b8104f6 0x578186 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(13,66499000275189672045895722),(14,121510666362994),(15,442414),(16,8671010164364979265650),(18,118211594018951),(22,9187577556224219463794),(23,8560329705972183711912),(25,102262299353139),(26,11142617126028152455182),(29,6752269527285920596103),(33,11437499272096353927190),(36,2170366398229017461856369264246802),(43,623996741871657931576599298162),(44,67707963380129261694312481),(52,94909975052706117683920943),(54,139104395567159),(55,75264524664630714949877933),(58,1085497268072366281),(59,13060808273374600577066),(60,26297162157928485549760526),(61,71636935409356817899446294),(62,111611974221965),(64,1121528813467689120),(65,1035928528602734689),(80,1058465768797167730),(83,986406525491798130),(84,13577312604388663763017),(92,8486340029207381065789),(93,74961702814824861019668632),(95,63172277740117775260721295),(96,265729972281516046),(97,1058472921126355058),(98,76472675576862014193336434),(99,66196436693305051794628622),(100,66498631664601462463430801),(101,9335174025161289031864),(109,74962071605560355104497695),(110,16624574865262902214049809),(114,1013430876665806993),(117,123155772473377),(120,8080597252170094690443),(121,8338914727845095194738),(124,14905446625006609326090),(126,66496713050082214595928203),(132,4462655047742850250367179798225035),(135,48362899542837422277607558),(139,1504322129490477070),(142,104584702257691367991140371),(148,14020088496555383291949),(151,411097322873742724565879870324358512861198),(158,1040449725516931207),(161,32342123342433154566053902),(162,1013424278790725789),(163,235850210787342),(166,420),(170,37783396492986988307603485),(171,9335110974217487827058),(176,86871888511009),(178,123705863905308),(180,1585329197751697485),(181,767611684168065468537604784168),(189,1288079523354763275),(190,27202970889757340920266758),(199,34759827421229969580310534),(200,8523382168580378509426),(204,1058466323049701515),(205,66499000662538279307149450),(206,4462669911486872350414054800654482),(207,86871082655759),(215,1013430876665798801),(216,5131994389537595341749926045671438),(217,66800826086393288456257672),(219,1504242962169978911),(221,123155906756699),(222,8633859946850014077069),(227,1414190210337841178),(231,25840670990362),(234,827035228664883612133678768142),(235,1288047087694561294),(236,1288047087694594062),(237,188022327492678),(238,1288046537603203086),(239,1139543211641249949),(240,123155906756641),(242,128658296430691),(247,86871888822305),(248,86871888756769),(250,9298127373939239034905),(251,1013430326775767197),(252,123155906691105),(254,335),(255,9335151500564874297500),(256,343),(269,12618563858738790981707),(270,193520556802080),(271,111234457600773039487164461),(273,222104838832168),(280,123709756219537),(281,13208413748962376736809),(292,41875712499089411993539923866178617458),(297,981902925864427635),(298,1139540462862172328),(306,1035886744274690095),(308,1139544861915750605),(309,1035891143395065898),(313,1558296054712582170),(325,10552357313124948500494),(329,1085496717980688557),(332,100065759387671),(336,9335137991967364071457),(337,15704219723),(338,15503794342),(339,119857236893723),(346,128452353101016640017219596),(349,702620371849273391),(353,623988277582909994478114914452),(355,8744693534779314937998),(356,747748125482682656079890096145),(359,2515296122368783587787465577086982),(364,1085497266796888209),(367,100067437764751),(370,8486466092060910420042),(377,4132304886632550826000),(378,98967926202513),(379,72845455256526777952116872),(380,1013430325232271517),(391,2515303550009019421672902249234470),(396,17531416866987303042629638),(397,18943669410329915171187442776304508942),(398,34456525915544702910005266),(400,119854485659670),(401,99517816004722),(402,1053962173934362650),(403,9335137998015014084826),(404,1017931725836279922),(406,851282596369686643),(407,819754100241612915),(408,837768498751094899),(411,9335174030110903509197),(418,1504246260704862239),(419,31736221446968253834412038),(420,1116996623853338792),(421,1139532211961094177),(431,9335047883686570516513),(434,1585320401255899168),(436,10551803340134145040398),(438,86871620321313),(441,75264524664630714949877934),(445,1017931725567844466),(447,55315034689386229911437448),(448,9187564043223428407410),(450,1121530463137489065),(453,1121530463137374361),(455,7674750846158937112716),(465,747786514375157185341655736334),(467,12618090917005437362198),(468,9335174026812368273522),(479,102265185861665),(484,67133519155187911042231414372339908647),(499,220457719136328),(501,1139547609620979900),(507,13208332681419567013961),(513,76171477279255116050219122),(516,299615947804099218073278840870),(523,886401642377635721902182293551),(524,1044962122311319761),(526,9335110974218226589810),(527,1657386792259026961),(529,132506990485680),(532,76171182131349938308202610),(540,8276050094276458852959615952977930),(545,128657491894475),(547,1053953923772194957),(550,1630361895557537869),(564,28110587807869520008265734),(565,25840670990358),(571,856755456070499190318653775898),(572,183623811153934),(573,183623811121166),(574,183623408467982),(577,224307956056145),(579,12765583798203610259485),(580,76473745564587181741637746),(590,1139539913844940914),(591,123709488242833),(593,1670888794243072032),(594,123709286916241),(600,131956429430928),(601,124257230561394),(603,11437229051170372370439),(605,11142090152090762821673),(607,1117024664486985827),(611,1139543212648005808),(614,103375628089504463476916294),(616,118211795902578),(618,120410819158130),(620,120410953375858),(622,118211661160562),(623,120410684416114),(625,963886882650996851),(626,981901281160478835),(633,7305694370793274613774),(639,9335038905074752634913),(643,129660504260977257531785230),(644,1558296054712647754),(645,188022327492630),(646,188022327394326),(647,1540278906820018198),(649,963870386419859479),(665,115456573587507),(668,1139543211574141042),(669,75264524642103368145567896),(671,5030592243830799086956755211632775),(676,1585320401323032608),(678,193520556802128),(679,1558295504352788506),(681,1053968764427460658),(682,1053963273782313099),(688,522480784196984887),(692,193520556793933),(695,517964540790104090),(707,9335137998015349612658),(712,517967839459205205),(713,76171219020334487509377181),(715,9187564043224904753297),(717,1504311684532150286),(720,4243160996958571937803),(723,1121523314097250473),(725,11437526309087280939033),(726,12322888965331752443921),(727,12322906979730530115598),(728,4612122900030191558685),(729,62129386946608),(730,8892344039765488967711),(731,8892371075658583056529),(732,4243233078744013266991),(733,123623216985036756824997898),(734,17594266632209),(736,1540278906819698713),(737,29319808824933874118434842),(738,17594266599438),(739,68727597850680),(740,129208120082546),(741,30790016974870),(742,1139534415212978291),(743,76473561187229983072297136),(751,129208120270962),(753,15436898419),(754,15705333875),(756,1013430326440222859),(758,138553095626845),(762,371),(766,9298276029017134923869),(779,544757696995631995089851752600),(781,8670987648570161209459),(788,522480784801194034),(789,9298276037814301646908),(790,563012631691485213),(791,33853944816855327812714540),(792,12323433926726932578318),(793,9150670557827942711496),(800,1630361895557357579),(807,1540278906819895327),(815,1842004685268148230),(816,13577366650333239771233),(818,138550948626493),(819,544983387359035417),(826,1058458625931321514),(828,37783175023969513712836634),(829,1121528813870252205),(830,9335151492319476555933),(832,626470204061668936626499461265),(833,1040455773166362759),(837,47834259308566),(839,1657386792527921232),(840,1657386792527921200),(841,1657386792527724592),(842,1657386792259289136),(843,63779392602162),(845,10551947470166701629462),(846,17044376600593),(848,563012083009683516),(852,9335169526511544524915),(855,97863179329587),(858,4612203994514123972650),(860,134705409843314),(861,134705409581170),(862,124808731189362),(863,73753072219680453824766066),(864,134155586650226),(865,134154512908402),(866,1099002567986659442),(867,124258908258418),(876,36272091640008665385730100),(878,921139219441970303187357696050),(879,139104933027954),(880,5111783787106199814651092227203186),(881,136905640812658),(882,10994750418568285085706),(883,139104664068210),(884,76171477279255118063509618),(887,9335137989766931775669),(888,9150688572223633391731),(889,1117027411990839411),(890,1135041810500321395),(893,206716307144808),(894,1693419988130267192),(895,206716307144760),(896,206716307046456),(898,62870636662092568835793031),(901,563016481458937953),(905,7707625169460437423097580949741640),(906,1711436585663037500),(907,1711436585662906428),(908,1711436585126035516),(909,797193762584780814),(910,5839142934),(911,8121122872),(916,9150666050926625734753),(918,1085491219952566425),(919,432),(920,563016481593196636),(921,4612194957624229470234),(922,1585335794821455904),(923,66528037625912),(925,7584096288),(926,213856219643910),(927,37783101309053563100954672),(928,216055242899462),(929,563016480385097808),(930,213308745809960),(931,213310893555784),(932,222652312666118),(933,224851335921670),(934,224853617901608),(935,4612231017210795745367),(936,3449143),(937,3481969),(938,3514655),(939,3547451),(940,123709890978007),(941,216057524879400),(942,9187564045425672847533),(943,995413179554685074),(944,8154442783510117376146),(946,4462655047742924050855373231497355),(947,990912328639283339),(948,86743637538542289527496718),(950,4427475311459307946008),(951,132506251927705),(956,3318049),(957,218256548134952),(958,220455571390504),(959,216059672625224),(960,3187043),(961,3186983),(962,1558295504352436235),(963,8154429270511741804690),(965,162179173138438),(966,3350823),(968,428),(969,111230030490288337657135151),(970,66526963794000),(972,1121519466947264545),(974,34155991687194967395319822),(977,1666430276136091730),(978,1035946125889290383),(979,17594266632214),(980,16711950540),(981,1400660170740457503),(983,3547447),(984,1035927980456927274),(986,106394659667612594342731868),(987,1085494517749383337),(988,544759813427198308464242081834),(989,72845344589573134576918664),(990,9335137998015349252265),(991,129758144315491),(994,10551929453568162258970),(995,777500097263769103972054827067),(996,3099395317538511470598),(997,3318099),(998,3318109),(999,222656742391880),(1000,66496823744058005826723980),(1001,224306009833544),(1003,111829881547431942942285874),(1004,69820078277728850502443068),(1006,6510313504),(1007,3481935),(1008,3514703),(1009,136904768463029),(1010,186372858675272),(1012,7505070978810781734718419558088734),(1014,131953543487662),(1015,3449175),(1016,13208949747138566045766),(1017,3514711),(1018,58830449360938),(1019,563013732679901244),(1020,563012083009724464),(1021,1504255606553452558),(1022,139103321661585),(1023,3514715),(1025,37480131907821365445066780),(1026,5839044630),(1028,47833453879327),(1030,9298244509318241820877),(1031,50583642456090),(1032,9187564045424129581225),(1033,32989308665882),(1035,1139547608681250930),(1039,76473708761182573486997692),(1040,9335174029561348718773),(1041,1288055334031802390),(1042,3481959),(1043,58829979648070),(1049,3383659),(1050,9335137993614417010803),(1051,8670960626971792859293),(1052,1058469622188712090),(1053,183632065593358),(1055,4612231017210392829981),(1056,4612231017211802509372),(1058,37480832969660159670714408),(1059,481941791085092944),(1061,13651153631026661179442),(1062,544997684231667760),(1063,11585118278274758623261),(1066,3416435),(1067,100948663637102303664816142),(1069,6912925718),(1070,1085491219013042333),(1071,1531950),(1075,58830046847058),(1077,409868250168680467),(1078,3449191),(1079,235851083300886),(1080,9003029041347177382002),(1081,424),(1083,563016481593065532),(1084,1062978720179241074),(1085,1139539913442287831),(1086,32438948806682),(1087,94905289007684416478355482),(1088,55616491349509745386070151),(1089,188023401275414),(1090,940939013525403965817992208413),(1091,63228831555671),(1092,36573880323514957748928556),(1093,66526963695648),(1094,183624683593798),(1095,11437765008663691845682),(1096,12470512455318239862802),(1098,981863889644150799),(1099,34760565182894980355907613),(1104,95668115079190),(1105,416),(1106,409860003831472142),(1111,1117019163707097185),(1115,123155503128607),(1116,8043618172539943247899),(1117,76473745564589931191795826),(1119,9335174025712856998109),(1120,76473745082632192691462169),(1121,17044175241230),(1122,1121525515335147634),(1126,1053963273782337650),(1128,1058466873409265803),(1129,118208104464417),(1134,1302574),(1138,38386042735230309766337391595998986354),(1141,69519949954279140380377110),(1143,1433654),(1154,1085496718316494962),(1155,1121528813870399702),(1156,1121528813870309552),(1164,542279700448223087761007190156),(1167,9298240006267967348906),(1170,517946396431958042),(1171,28723617905),(1172,359),(1173,34759827362673827502284825),(1174,1121520566727778418),(1176,67706339863979995392180257),(1180,1139539913509404845),(1181,623997044324487282064853745838),(1185,7564079388915934544008),(1187,3357573164031870754841),(1188,94909310897861870236352559),(1189,1504264404458881094),(1190,1810641),(1191,11142342353119804121105),(1192,1139543212648169641),(1193,86441553675610017862246425),(1194,3449209),(1195,8264979067335235330075),(1196,1058473471284658290),(1197,118211728736409),(1198,1693419988130340967),(1199,2892063),(1200,6510215200),(1202,1697887849535553558),(1203,53332488618016),(1204,563012083009781840),(1205,517972787932479526),(1206,8121024568),(1207,74962256311735308865028210),(1208,14228791499),(1209,3547423),(1210,1058470171944280203),(1211,11142297321521979711530),(1212,37783101309035419481268255),(1213,63779392733266),(1215,1121528813870391469),(1216,11142315338119512449038),(1217,842271545871089778),(1218,14020088512500382261301),(1219,4237642543515028428393852329292736487647207468),(1221,9335174030110165229682),(1222,8154253602084701175944),(1223,9335065914028267380889),(1224,88521223381088),(1225,121504357154906),(1226,1139543212648366288),(1227,76471494611385895008600089),(1228,1013430877135569050),(1229,63140865400600210088290008187105935388),(1230,1139547609016713330),(1231,851248505401106459),(1232,14430052505),(1233,3514721),(1234,2951812344557387202574),(1235,8117553798961654112390),(1236,120407060603014),(1237,109412398870107955571154991),(1238,93700311349754512615596054),(1239,3416379),(1240,18136064199188913963900942),(1241,1139534414742790297),(1242,9298240005717674393659),(1243,87421711769734),(1244,3099395317540793450536),(1245,139103322218696),(1246,14430077081),(1247,3481903),(1248,990912328102043782),(1249,120407194820742),(1250,1013431426623348850),(1251,2810167),(1252,9335065931623943520416),(1253,623994324020018697369575448690),(1254,716158662482206859),(1256,17833685210871661313736710),(1257,1035946121862733938),(1258,463901001410535438),(1259,3547439),(1260,56826413324833400894414988),(1261,544756488992145071750031548561),(1262,1932107468168159302),(1263,139103053766856),(1264,3416445),(1265,1080943082385825830),(1266,98416693690502),(1267,1139539913441747059),(1268,1139547610090455154),(1269,986406529451376754),(1270,8117283551094550700171),(1272,3416411),(1273,16175046832),(1274,8560329705972183736494),(1275,4280162586892022726678),(1276,8301989706252201984112),(1277,66528239034471),(1278,544749839051600474697813344396),(1279,1139543210634641553),(1280,136904298438801),(1281,2941271),(1282,3210048738393644539918),(1283,9335133493865563725938),(1284,1540350933690376214),(1285,13208413754460270542886),(1286,8633787858466026315806),(1287,13577920662914649038896),(1288,13577812513293821894760),(1289,13872496542762679066649),(1291,132505111175335),(1292,1062978718434410635),(1295,1135030266030686301),(1296,75264229494198740293148786),(1297,120410080493651),(1298,3449203),(1299,6494024117452704669832),(1300,132502963200105),(1301,1139531115805499549),(1302,9298244509318241452204),(1303,986406530055766216),(1304,118208171532426),(1305,1135043461982617789),(1306,1918659564040838266886),(1307,32340684347767820887670790),(1308,9298275992726473170974),(1309,11142315338119445266446),(1310,10552222205137134026783),(1311,9298167939323516395550),(1312,12765709902292852490266),(1313,13208332681418425950255),(1314,10551803352778528759833),(1315,129207784136843),(1317,1139543212648317098),(1318,67707963308071667656384545),(1319,1139544862318485724),(1320,1139531116342493384),(1321,136355884990579),(1323,139102986403957),(1324,1017933926604423282),(1325,3481963),(1327,139104060407989),(1329,13355929156955450859567),(1330,32644945066126123295170586),(1331,3416427),(1332,544988887400448032),(1333,13356357008817132494946),(1334,481918149437308975),(1335,1085497268072218825),(1336,8634089656823047585906),(1339,132506252378321),(1340,15101255884),(1341,9298276030116244635762),(1343,123709890977992),(1345,1657386792527667271),(1346,1540278906014588953),(1347,120410617782426),(1348,123709823721632),(1349,1085491219214500000),(1353,7505387883296789250697935456788507),(1354,1139539913039519898),(1355,28455182449),(1356,1139547610761887858),(1358,1139544861244612796),(1359,118211594494102),(1360,10551929440923711389721),(1361,111834272426527470155358258),(1362,563012083009732650),(1363,940939013525403961419945697309),(1364,37781108826483329887191071),(1365,16106922076),(1366,413),(1367,109412398879118454434881627),(1369,1099007517198532722),(1370,1053963273782313164),(1371,9298244509318241820880),(1373,916142128071627735384957280306),(1374,13356005721448725102666),(1375,1121528813870252208),(1376,27506272503542194532073478),(1377,1585333595798208592),(1378,15101165721),(1379,132502963167313),(1380,26391433527334),(1383,1139539913509396685),(1384,12987070831177098764368),(1385,1585329197751697440),(1386,132505379897520),(1387,9187564045424129376432),(1388,1657386792527921249),(1389,136351656902713),(1390,1085494518957400233),(1391,1585333595798052896),(1392,4169428079252425007121),(1393,11585118260681968443421),(1394,409860003831472150),(1395,9150666051479267893383),(1396,9335169526510470668403),(1397,1040455772226838663),(1399,56221766037669437796352171),(1400,1612416766616289350),(1401,32989308600346),(1402,17594266599441),(1403,517946946456313882),(1404,968391032034115718),(1405,123709823778849),(1406,31435871780642546117820438),(1407,37481165033591828967596064),(1408,750222797004494799655755923462),(1409,104581381609640741120475162),(1410,124259109585010),(1411,1053968764359983142),(1412,13208413754460270772294),(1413,1121523315976364201),(1414,1121520564311597170),(1415,7584096348),(1416,8671014676764995158130),(1417,1044962122311319752),(1418,1139540463198052466),(1419,1558374128562102298),(1420,1058469622188753101),(1421,12765561280205473407007),(1422,614085967264501865862003212471),(1423,76473598008652290116026483),(1424,76171477279255118197964914),(1426,3357699280217485934598),(1427,11437373169657520209951),(1428,1139540462795399282),(1430,9335169523761758765171),(1431,1139531116543623282),(1433,1139544861982859464),(1434,1139547610090717298),(1435,12322934004627232448586),(1436,71335294236808805858263178),(1438,1121528814205984976),(1439,563013732679901276),(1440,1288047087694594065),(1441,1288055334098952214),(1442,9335151511563212128465),(1443,9335151511563212128460),(1444,1121520016971874419),(1445,3210111812980367835146),(1446,109416679050727388246532170),(1447,75264524642086874934255731),(1448,195164521971718),(1449,1013430326641533073),(1450,123708816728209),(1451,1558374128561045530),(1452,13356510187279153061935),(1453,481917599077490714),(1454,10588822942266880737311),(1455,1139534414742806685),(1456,113652309244507547402813512),(1457,720663361888641039),(1458,1116992773346967574),(1459,14020088509751536082989),(1460,626470506182420868841535291536),(1461,1139543211977171104),(1462,12765561280206010277919),(1463,120960976576539),(1464,1040449725516660871),(1465,856711332602670283501880361034),(1466,4243161010154053894150),(1467,50032745693198),(1468,76171182131347190468673708),(1469,1062978720179503218),(1470,1139544860908806301),(1471,9298240006267967611082),(1472,129207784546474),(1473,12618009843415447429145),(1474,1139547609620996210),(1475,8892389116448727548018),(1476,990912328907702387),(1477,3911169165215450349574),(1478,1085496717980836020),(1479,409845160357371918),(1480,1085497268072366249),(1481,66528238559257),(1482,9335174027361318961352),(1483,896337203100432245440337813611),(1484,481918149437284378),(1485,1139543212648267957),(1486,8670983144970533838963),(1487,544757697290793403921059741836),(1488,12765628834200420835359),(1490,37783396492986988374745143),(1491,12281176079),(1492,76473708734155476956676211),(1493,139103053611165),(1494,76473450484245341574242449),(1495,132503232192657),(1496,1139547061006073971),(1497,114852565094406983399596124),(1499,1085494518957662409),(1502,8043618172539877081231),(1504,34458149440711615975153682),(1505,9335169526510537777267),(1508,626472622171607639805522198643),(1509,1058472919313989746),(1510,1044962121573015718),(1511,1139534962686836850),(1513,3948013107171844939802),(1514,1135030266232520905),(1515,1058466873409249419),(1516,1139514621117661341),(1517,222108463186019),(1518,1085496717980950733),(1519,968389381894381703),(1520,128657491845263),(1521,13356005721448725102683),(1522,1630361895557636173),(1523,198465338834984),(1524,67707963312575267686416417),(1525,8892371093253520957623),(1526,1121520012877856801),(1527,1058470172011749515),(1528,127008761258150),(1529,9335137998015014060212),(1530,990912325082046578),(1531,139104396075209),(1532,463901001343385614),(1534,9335038901779036323954),(1535,1085491220020101280),(1536,1085481871217631337),(1538,1085491220020125856),(1539,9298244509318174744777),(1540,120960977158219),(1541,930968390707639553604031447112),(1543,121510733349021),(1544,36271648796553706417479720),(1545,1139544862318362829),(1546,1058466323184050376),(1547,1085496718383489169),(1548,120960977551443),(1550,1121528812594897041),(1551,16711868620),(1552,71032730754029767500349595),(1553,1540294300586926150),(1554,127558852821206),(1555,16711778457),(1556,1121528814138884321),(1557,103916265439409),(1558,1139539913106604205),(1559,1139541013624946888),(1560,1058472920388042866),(1561,1139547610493149365),(1562,3984978658962830868494),(1563,16107962589),(1564,64986551913254707258335368),(1566,968360241816281229),(1568,9335137998015416770772),(1569,139100905865373),(1570,981886983952531488),(1571,64987511238522682488291475),(1572,188023401275474),(1573,1017933924591100018),(1575,1135039612953878729),(1576,139104597278893),(1577,8080637785666051260531),(1578,130306826453197),(1579,121510196109427),(1580,53199119357155448965939336),(1581,986403230916870298),(1582,138546586230899),(1584,1058470170803470504),(1585,74962293209726507833549008),(1586,132506722214088),(1587,76171514199765411257778348),(1588,8670987639222433071242),(1589,188030649032726),(1590,986399382491603098),(1591,13651153627726985224245),(1593,14020088512500852293692),(1595,10551929453568162258958),(1596,1747449987975569480),(1597,14832722120),(1598,127006881923177),(1599,9335169526508390031475),(1601,9298244509318241714379),(1602,9187537018878160076914),(1603,139104396075212),(1604,136354475983053),(1605,1117020815726657748),(1606,66496823753066854281781387),(1609,119860928594035),(1610,1117024664487215302),(1611,1837662170403053600),(1612,9335169523759611019379),(1613,1540294300586926102),(1614,5903674262249538740366),(1615,1504264404458881038),(1616,13355960682153648021546),(1617,515045021133498247701884706958),(1618,139104597410001),(1619,139104932864221),(1620,1139547610023592096),(1622,299607785746815195682787483658),(1623,1504246260973166609),(1624,188029843726418),(1625,123709487816849),(1627,138554908246131),(1628,136355549880497),(1629,9150638968851158327395),(1630,1058472919582457970),(1631,14020088505352482938909),(1632,1558304301117038618),(1633,1824007878944710662),(1634,123709890822301),(1635,1139547610493157490),(1637,120960977551507),(1638,1044962122311000233),(1639,1630361895557619754),(1640,1121528813870358728),(1642,62871485144761566481203340),(1643,8117414157133615882380),(1644,8338874179505261527154),(1645,9664471121),(1647,1504261105521393678),(1648,1139531116342476954),(1649,986406527370879090),(1650,11142887295272188502030),(1651,1008921229120831632),(1652,986406526230118514),(1653,98416425255046),(1654,1049459124130234482),(1655,37782879731931553494065183),(1656,1035946125889290374),(1657,1017933926738837618),(1658,76473708689116178658041971),(1659,8523413684433464967302),(1660,986406526565662867),(1661,1135039063399309484),(1662,32644945142686766466457614),(1664,76473561110659443088392348),(1665,111829918476942290041921591),(1666,129204025663563),(1667,1612416766616289318),(1668,74962256311725963015503943),(1669,128657491066978),(1670,11437499272096421175334),(1671,127008760782983),(1672,1139531115805270173),(1673,13577884581334025592879),(1674,1139547609687883890),(1675,1121528813870399654),(1676,11585118260682304167978),(1679,10603585551),(1680,164378196393990),(1681,1035914781552861214),(1682,9335174000970690699378),(1683,1040455773099180166),(1684,14630608971),(1686,15436791879),(1687,1058473471284396146),(1688,127008760971335),(1689,995415378779332754),(1690,8634062633022300176498),(1691,1139539913509036205),(1692,123159598211216),(1694,86867525984283),(1696,224308023312483),(1697,12322934004626560901137),(1698,9298240005711164497980),(1699,463903200903553035),(1701,8634112154473641828406),(1702,1139543211977138336),(1703,11437373171306787553299),(1704,62870636635070971071570062),(1705,1612345298024603689),(1706,96217066512527),(1707,130304208887976),(1709,13577348635934797389872),(1710,1085494518957547689),(1711,1085466478122467473),(1713,1121528814205984944),(1715,1058472916428152946),(1716,1896078671618916402),(1717,1139527816330846322),(1718,1139544862318485692),(1719,1139547610761887925),(1720,716152614832693382),(1721,132505379938449),(1722,990912328639144093),(1723,1139531664151781490),(1724,1121516168144322706),(1725,13355929156955920621615),(1726,123155772538913),(1728,1121523315976298665),(1731,91277847448039477437923375),(1732,13356478657134496407594),(1733,8892398125847945208020),(1735,139104060145757),(1737,8634112154473709068347),(1738,13208337187767973240879),(1739,131955691233424),(1740,14905478146905801613352),(1741,8302021236950171861131),(1742,15101141145),(1743,8892344068353730928655),(1744,36574249231379233228668934),(1745,83566574952471),(1746,1139539913106628796),(1747,1013424279126278301),(1748,1013430323420307610),(1749,129206643695786),(1750,1139534415481421978),(1751,16980254908),(1752,1013430876397363345),(1753,123159665287320),(1754,224308023345251),(1755,119860794843274),(1758,9150666051479267508390),(1759,2103172047373022330904),(1760,1035951067181662289),(1761,8707921672960638042284),(1762,86871888371745),(1763,9664602193),(1764,6368825186185023938097789209231366),(1765,8707921675711766282354),(1766,9298240006267967209642),(1767,79171347513376),(1768,129753781329995),(1769,8338910223695174844530),(1770,123709890945181),(1771,136904701452454),(1772,128656887865482),(1773,9150404784419448447030),(1774,13872496542763753201720),(1776,990912328102273181),(1777,9187537021625127215218),(1778,995413729243398294),(1779,9298280537012527595635),(1780,11437499272096421175318),(1781,856757874586225719177164103711),(1782,1058469622188793970),(1783,990912328974811250),(1784,75264524642109965081100456),(1785,76473745587107379573063794),(1786,517973337956999210),(1787,123155906789409),(1788,15033040928),(1789,70730646787462470421659686),(1790,12322888959833321889823),(1791,11437373169657520111647),(1792,4243233067197262110767),(1793,1008893184392421391),(1794,4462669911486872350414054800588938),(1796,108207494967663784778072111),(1797,131951059410991),(1798,1080922740951310406),(1799,4243233054552609906714),(1800,109412398870107956040917039),(1801,594274089419844137426158207116),(1803,1117027412125221016),(1804,1504258906229702670),(1805,945853786403782712),(1806,1288046537603203079),(1807,1824026575072108616),(1808,1837537373954220104),(1809,56825306493165181198278796),(1812,15089702393262884872232),(1813,1842038771873669164),(1814,1040455773099180175),(1815,14831853600),(1816,1711498158918238268),(1817,1751932692720738310),(1818,1121530463808970936),(1819,136354475909272),(1820,4612231017210728374301),(1821,127008760971369),(1822,8670960626972396986483),(1823,1085496717511073962),(1824,9335110967620351402099),(1825,963886882651021427),(1826,136905372737745),(1827,123709756268701),(1828,1751930493697449994),(1829,792729752825872427),(1830,63228026216470),(1831,12765583798204147130397),(1832,162181455118376),(1833,139102986346675),(1834,1121528813467697312),(1835,1139543212648267893),(1836,8117526762517664342156),(1837,123709823328401),(1838,62870046267196970477142156),(1840,1121528814205984849),(1841,9335043413626007986290),(1842,891425031574052344718489354278),(1843,1135011022429913265),(1844,11437526291494759424041),(1845,303),(1846,17833574498879822037737478),(1847,1121520016233332893),(1848,3911169165217732329512),(1849,109411956121223638827786285),(1850,8195009592078595304595239553302568),(1852,1139544860841803964),(1853,1823983689688825871),(1854,950361788171845811),(1855,1013430323218956363),(1857,1085491220019675281),(1859,1085491220019650705),(1860,563003285842821152),(1863,129206173704365),(1864,11585037196439035723823),(1865,9335174030110097776754),(1868,1010267275345448851108805279782),(1871,10551947470166701637663),(1872,9187564039927443488925),(1873,119855156830240),(1874,138553095626784),(1876,13208332681419566800943),(1877,1121528813870096557),(1881,819741997224288271),(1883,1540340481685938263),(1885,1062978719373934731),(1886,16106922065),(1887,9664061455),(1888,9335137998015349203089),(1892,1085494517279613073),(1894,1139543212648112304),(1898,66498483964537087903039633),(1899,321263112565330333312722423503567937839244),(1902,62870378371646739346210952),(1903,297137952068374072137322389544),(1904,1139544860908814445),(1905,62870046285209169762017416),(1907,1585333595798208585),(1908,11142315338119512449041),(1909,7711459685072970612876),(1911,111829881506892948957519927),(1912,71333560125763489681875089),(1914,1824007880823758854),(1915,616566986052654815771297906832),(1917,123155504037921),(1918,119857237205085),(1919,9335174030110903369933),(1923,108203104088588605979025455),(1932,76473450479738993033724076),(1933,9298140900131283918875),(1936,1058470170803527819),(1937,74961665925842512922214550),(1939,614085967264501865862003089479),(1941,3874072990348069928984),(1942,1139531116342124698),(1951,8486484144393913065499),(1952,1139534415481405600),(1955,12322934004627232448526),(1956,86871619936289),(1958,1360173952038944806),(1960,114852565058373787260248124),(1966,121510666264714),(1967,1499182),(1969,138548934877277),(1974,9150670557278186627245),(1975,76473450479738993235148974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177c5858b0d0455 0x33dc2888cd880cb 0xa6c14a829d00ca 0x17245c080210012) (w 0x1960ab80570bbe 0xb84127822515dd 0x28843638d2f0646 0x2c26e832906f6)) (q (w 0x2e04010805700ca 0x15e0ab85df0b92 0x338c67489e519e5 0x842e48b8100ae) (w 0x23439e40578bbe 0x82464e40658126 0xcd419f862881a3 0x65e30886fa82af))) (q (q (w 0x2aca120c3271735 0x1b02138c6e90dce 0x3bc213ac3070d92 0x24a42f84277879e) (w 0x5ec7248c7885c7 0x1f743aa8485063f 0x2fca191c79112c2 0x10945e642418482)) (q (w 0xac2038bca864f 0x31f44b640218042 0x22cc1bc896c8057 0x23d42908523128a) (w 0x7f60fe834486a3 0x25821a2c1cf11c5 0x17121b3c80508e6 0x39ac4c0437b824a)))) (q (q (q (w 0x116e0968de48757 0x13be23f82e701ad 0x157471e84d707dd 0x150c62444d7981e) (w 0x1e443f088568a03 0x14ae09c80568a23 0x174a2a1c2370b55 0xd122a5ca790b2a)) (q (w 0x2b7c18f434587b6 0x168e26e8c46863f 0x14ce38f85330b95 0x34ca2d2c1cb1171) (w 0x8a430b45fb8ec2 0x185e7508e548c23 0x30647d80c11179 0x16d40f84629919e))) (q (q (w 0x2bdc47445b583f2 0x1572331c8fb0c8b 0xdc4a1468d89b2 0x1bde52381ea8dd3) (w 0x73a39cc18b18d9 0x1ab4437476182b2 0x4645c985cb0f22 0xd9c2e246ad86f2)) (q (w 0x21242f5869086cf 0x19923b1caad1592 0x1cb20c9c1930302 0x350c449479b841e) (w 0x1e864898917119e 0x2e6a402c82311c5 0x1341ce48158b06 0x170c3a148198736))))) (q (q (q (q (w 0x214617e89168b87 0x322437c5df19b1 0x22666e282f5079a 0x34c382806b0015) (w 0x35546e28f4903da 0x233a382c5bf03f2 0x22ae1fc889b9012 0x16fc0fc8d730e09)) (q (w 0x22ce1878df48e0b 0x326a45ac3f91409 0x51c3c848b983a2 0x3aea476c3f9028f) (w 0x17ac35948f58536 0x187c5a78c668bd7 0x1d544d1831e9267 0x15b44d1821c863f))) (q (q (w 0xf345d586ee8adb 0x11e422789668ddf 0x24d63c887e10902 0x1d224a2c3010f6d) (w 0x5d447d410d821a 0x15ac3984963921e 0x2626089846a92fb 0xd8a382c2fd0e09)) (q (w 0x5061898d0d0282 0x2bcc13e828313a1 0xe763978757073a 0x227e44f81fb1191) (w 0x2272464c01d0ba5 0x22f244ec8c703f6 0x177c017415582aa 0x273e72488c2918f)))) (q (q (q (w 0xd82440c1351101 0x39c435949e58216 0x38cc4e749ef9cd2 0x9f411782350e8a) (w 0x275c16982d50506 0xeac47f49cf8e5e 0x2ab442443ab925e 0x294053801c925f)) (q (w 0x2842d78914814b 0x1fc48789111126 0x28612987910fc2 0x399c31886a3122d) (w 0x7040e287e1020a 0x117c4b887911762 0x33a4636842b08ba 0x147407587870142))) (q (q (w 0x26844de80250a46 0x26c29481e907b2 0x7b409d800700fe 0x117664985168143) (w 0x24444498ebf0ff5 0x1f8422e83f108bf 0x238c00385af8f22 0x7ac075818307be)) (q (w 0x18c60f6813b0142 0x117e3c887e108bd 0x15c5ab47fb87e2 0x1e443ff8517096a) (w 0x153c3368dd0940b 0x382c13d890f16ae 0x1e443ff89d517f2 0x225423a854e942b)))))) (q (q (q (q (q (w 0x117c5028913142a 0x145c25a87910ffe 0x18c428e83ef0ff6 0xf7c47180eb0306) (w 0x7ac0ac83dd11d2 0x7b409d80a11342 0x1e443ff8b5688bf 0x19343368a0e8c63)) (q (w 0x244447d8d87122a 0x2ab4424897704f6 0x238c474872f13ae 0x35423280cc8ff7) (w 0x250c3fd8912819b 0x26f40f680cd05ce 0xf641ee83df0a52 0x284291845f006e))) (q (q (w 0x64402b863088bf 0x145c25a81eb02b2 0x7b4050845f080e 0x295c33247fb8276) (w 0xc4c57b86970766 0x117462b818311f6 0x101c28b84b50ff6 0x23a41ec815908be)) (q (w 0x7b405083dd03d6 0x227a050c13b000e 0x2b6c44e85cd0b8e 0x22a429081af0ba6) (w 0x7ac62b81831afa 0x246a22fc4f103da 0x14843048adb12da 0x26c0138efb0c0a)))) (q (q (q (w 0x117428b80a108be 0xf74003813b080e 0x2454247814288bf 0x23ec4498917121e) (w 0x18c23fdce0b00fe 0x145c26c8159096a 0x4ec22f8057080e 0x11fc2d98350912b)) (q (w 0x30142e986091c16 0x2944718efb0c0a 0xf741ef809b004e 0x7b422f889503d6) (w 0x101c050813b000a 0x29e42c08252814b 0x9ec6d585d286a3 0xd446028e0b05a6))) (q (q (w 0x1fc0f6872f13ae 0xe8a1a8cefb14f2 0x28c471807f07ba 0x29fc6028e0b07b2) (w 0xd4439789d70a3e 0x3bec0f680a311c6 0x94c05280a10136 0x23ec70789148147)) (q (w 0x6843ac85d286a3 0x1c0028cb3093e 0xf741a888e888bf 0x238c0f5815907b2) (w 0x7b409d80a307be 0x36dc202814486a3 0x1c002818308ba 0x7ec45e45818276))))) (q (q (q (q (w 0x22a42c088959126 0x31a40f580a11df6 0x2942f1800506a2 0x4ec05183d907be) (w 0x328c222458183da 0x35f40c1845d1b6e 0xd44634858108be 0x28c0f583df07b2)) (q (w 0x1c00281ed0bc6 0x28e05280a10276 0x145c25a854f121d 0x36dc222807319aa) (w 0x1ffc0ac80050856 0x2846be81830f22 0x26c1ec81eb08be 0x1c1a1a8c1ed0276))) (q (q (w 0x19b434c85e10966 0x184411583050dc6 0x33c069846d0072 0x94201cc0731c6e) (w 0xfbc29f84271dba 0x29400380391af2 0x60c00e83df07ba 0x2841ec845f1afa)) (q (w 0xd4404d81ed03d6 0x4ec051851709e2 0xae41148b9e8073 0x118c318864d053e) (w 0x35cc21084ab00e6 0x145c25a84f10072 0x740ac83df000a 0xf6422f8d7d0306)))) (q (q (q (w 0x26c0f681eb0142 0xe61a880a30276 0xecc128cb991229 0xa7c5cf864d060b) (w 0x118c06686110fda 0x7b425583ed00e6 0x12ae47d8d7d11c6 0x1b0c183888f1225)) (q (w 0x134428d8adb09f6 0x12aa259c72f0f5e 0xfbc03980cf1ae6 0xe401184050966) (w 0x35f40c1801d06a2 0x7ac474845f02b2 0x26c1ee83df07b2 0x28409d800503da))) (q (q (w 0x244a01cc0a3014a 0xf744748ebf13aa 0x30144718e0b014a 0x28477d80a3138a) (w 0x23221a8c03903da 0x28401c8efb0146 0x10160f683df06a2 0x148428c85e114f5)) (q (w 0x152c20284d91bda 0xe477d83df06a2 0x7b405080a50146 0x7b46d38a788073) (w 0x26f2050c03902c2 0x2840f081f90dd2 0x29c01c81ed1bde 0x303c29381e08143))))))) (q (q (q (q (q (q (w 0x5840508dd50147 0x268460740a18072 0xe40f08df7014b 0xd4657d80a78eb2) (w 0x194c3498d5b1b81 0x94302855708da 0x8aa202c029004e 0xc041d1845f86fe)) (q (w 0x10142f1891718d2 0x9c09a80050c0a 0xb0455688490052 0x275c012855708da) (w 0x284294891b0e5e 0xb9c04e88e3031a 0x35c05380cf00fe 0x7b46fb89bd00e6))) (q (q (w 0xd440fc81e1006e 0x1a6465c44058072 0x942ab846d080a 0x33c06b8529014e) (w 0x7b46fb89bd00e6 0xd440fc81e1006e 0xf2c6a244058072 0xecc01c8df7106e)) (q (w 0x10ac64f89168957 0x2a543f08c6d0756 0xc042558e670f22 0x71408282bd0456) (w 0xb9c47184051232 0x33c06b807f013a 0x149c4de891b00e6 0x29c05081ed0a52)))) (q (q (q (w 0x7840fc80371bee 0x712050c03906a2 0x722053c0d71856 0x4141bf88810692) (w 0x4d417b83010456 0x7b401b80d70a52 0x7e46fb89bd00e6 0x23ea1a4c0390a46)) (q (w 0x1af45c0891514da 0xaf41b7829f060e 0x68c70280a70766 0x9c003800507aa) (w 0x27406b87ed11c6 0x37dc03981ed019e 0x1fc4ea40a783f2 0x26045be88fa86a3))) (q (q (w 0x11b44eb82c10cfe 0x2454224872f0d72 0xd4448980570c06 0xd2465c80a711d2) (w 0x1401282530f0e 0x14a409a80a1000e 0xb9c014802700fe 0x33c04e88e301ae)) (q (w 0x26f403981ed006e 0xe429181f91bee 0x276659836c804b 0x94050c1ef03c2) (w 0x148c0fc40258072 0x94e01c836d014f 0xdc0f08cb303dd 0x7ba129c03904a6))))) (q (q (q (q (w 0x148c01c82c1813a 0x244c173884c8693 0x7b40148407019a 0x14a448d825308fe) (w 0x14746b98917137a 0x941a481f903c2 0x2f7c0f040298072 0x24421a8c0390692)) (q (w 0x246c48e84058e16 0x14746b989170a52 0x941a481f903c2 0x34a461a44ab8072) (w 0x9c31a86030baa 0xf4c066822500fe 0x245408286551cce 0x13940d180570382))) (q (q (w 0x37dc129847f03da 0x245c23285290842 0x24740fc851d1ae6 0x1c842558913000a) (w 0x1c012894d08c6 0x4d44de802906a2 0x9e01c834903c2 0x37bc36584bf12f5)) (q (w 0x24742558913004e 0xa41a884b50e42 0x25c4294891b129a 0x14746b989bd08c6) (w 0xd2401281f903c2 0x21a437d40278072 0x91c3018609155a 0xd240f085291236)))) (q (q (q (w 0x101c28b86b90072 0xf3c11589fb1226 0x1b241a78a330de6 0x246c09a8df7004e) (w 0x14746b989170a52 0x941a481f903c2 0x1f8408b40278072 0x2454018807f0f22)) (q (w 0x244c20389cb048e 0x246c129847f080a 0x7e46b989170a52 0x14744b8894d1bc2) (w 0x4d41e5891d004a 0xf0c1e3822b03c2 0xe41a48df7004e 0x244c6498b708053))) (q (q (w 0xf2c48e84050052 0x37dc00380271bc2 0x14a448d894d026a 0x14746b9891712e2) (w 0x941a481f903c2 0x1ffc5b940278072 0x272c48a84330f22 0x101c28b84b509ca)) (q (w 0x247448784051226 0x4d400387271bc2 0x118c4b885291236 0x7e428e8d73122e) (w 0x11940f6894d004e 0x7846fb8025137a 0x23ea014c0390692 0x93425a88e90ac2)))))) (q (q (q (q (q (w 0x1824203860506a2 0x1b2c20286fb1226 0x1cac556891d10d2 0xa47028def14a6) (w 0x245c01381c9020a 0x35cc4b8846508c6 0x14a428e89bd1236 0x7846fb81f9129a)) (q (w 0x1401c80250692 0x61c2ad402583da 0x944d3402789b6 0xa66fb80a31bee) (w 0x61c018c4ff1239 0x26f201ccdf709b6 0xe400580a3887a 0xe601481e1004a))) (q (q (w 0x3f40e281051ccd 0x28c0f040cd80d6 0x70c1a182c28147 0x3fc26d8c47014a) (w 0x940f680a30016 0x26a43848df703c2 0x946fb80290072 0xa404e85230053)) (q (w 0x7bc11881f08073 0x33e2014c0290072 0x366c00540398272 0x270c01c802514f2) (w 0x944e1409d804a 0x12943ac8db08147 0x148c45481fb1126 0x133c0518da9117a)))) (q (q (q (w 0x2a04ec1ed013a 0xa401c80a3804a 0x17c2938c6c822f 0x68e0f6813103d6) (w 0x244c1528c0f1919 0x1ebc0a0822d046e 0x238c4548efb0e5e 0xe3a0f8c1ed07be)) (q (w 0x7c43468c0f0842 0xf7404b806b11d2 0x45c0d18efb11f6 0x45e014809d03da) (w 0x3ac0988d7103d5 0xe401281171afa 0x270c014809d03da 0xb52014c0250052))) (q (q (w 0x1f844eb847b09de 0x11f204ec7910e5e 0x245208bc90f0546 0x68e4878d670576) (w 0x1b24379833313dd 0xecc332891b1a02 0xc4c7078af704fa 0x1ebc51281a3124a)) (q (w 0x33c42f3872f029a 0x56447d8029004a 0x3dc6be851d11d2 0xf7c47183dd0a52) (w 0xa40d08d7d0262 0x45e1f881168343 0x13744e985170a56 0x193454f8c2e8347))))) (q (q (q (q (w 0x10ac25a891504f6 0x393c66089250cca 0x3bf41538663090e 0x1f843ff81a3117a) (w 0x2c487851d0f22 0x7ac474807f1222 0x940f681a107ba 0x35f409888fb0052)) (q (w 0x193433889bc8343 0x18c57b8193122a 0x64e0ac8e0f00c2 0x21d43ff87191605) (w 0x2ab43c88665143e 0xb1c709866d0cee 0xfc1f7846d0ca6 0xc1439341a3819e))) (q (q (w 0x7c4332825083e3 0x10841f784630c9a 0x64c28e801d0346 0xf7c47188fb0052) (w 0x18c0ac83dd11d2 0x25c0f5806100aa 0x35f409880eb0342 0xc1c536405583da)) (q (w 0x2be408b851680c7 0xa401287910fc2 0x26dc0f681eb00fe 0x70a08bc055004a) (w 0x1e946f2852b065a 0x5fc269810301f6 0x28c408b800b01a2 0x1541ee802503da)))) (q (q (q (w 0x307c5b2411787da 0x64e1f688e90626 0x27b44fe85030d85 0x23ec0c9801d09a2) (w 0x2734035810b0262 0xa408b80090302 0x10208bc05507ba 0x10606780d304de)) (q (w 0x1020c9c1810ec9 0xd2c2cf8bd508c2 0x25c0358193003a 0x940f681311462) (w 0x6863da8f228327 0x219c35b87bf1229 0x8dc48981a1096a 0x202c3d78a250282))) (q (q (w 0xc4c556872f029a 0x15947ae801d08ce 0x51a0a0c90f1152 0x24520a3c07f0856) (w 0xf4c33886771c1a 0xfc40a3846d058a 0x7041a680ef0a2e 0x27c4718141038a)) (q (w 0x23ec020800b03d2 0x23a401281ed121e 0x45c0c989cd07ba 0x15403983e90052) (w 0x5060bf87d0813f 0x273401281ed0016 0x29b448a414780e6 0x219c48141a18626)))))))) (q (q (q (q (q (q (q (w 0x12d459c81a111fa 0x388c1d9832d188e 0x119c005817f01fe 0x51c2b28f5d003a) (w 0x9404f83df11c6 0x64c4e683dd11d2 0x1540398029022e 0x2ce40d088e2813f)) (q (w 0x7b466b83df0766 0xf7447480250016 0x27340514147939a 0x26743ec891c8147) (w 0x243c71b80ed122a 0xf7c0e083b31672 0x50448b84dd13a6 0x51c051817f19ae))) (q (q (w 0x11646b9846311f6 0x7b4039809f08c2 0xa408b8193139a 0x17546b4409f80aa) (w 0xecc0d08c69029a 0x137407783130386 0xf7c54f88e3096a 0x23a40f6817f07de)) (q (w 0x2734014844507ba 0x3b654f83ee8147 0x273401280a30015 0xa408b819311f6) (w 0xd2a051c09f00aa 0x28c00e859f137a 0x244408b8029013e 0x7b40bf810e813f)))) (q (q (q (w 0x4c4012800b004a 0x16bc47140a39df6 0x74051800907be 0x1fea087cefb0262) (w 0xb141e986710cee 0x7141a683df11c6 0x4c40f580530382 0x604014810f1df6)) (q (w 0x1540f6809f0146 0xba40978b98822f 0x23ec1ba89150746 0x1ae438f8b911126) (w 0x275c23d83f10a2e 0x1b243c8872f0fc2 0x262c609822b1236 0x23a41ef88e3079e))) (q (q (w 0xd341d9807f07ba 0x17432681c1038a 0x45c23684b108fe 0x6040f5805300be) (w 0x28c77d813103da 0x27c0148055021e 0x24442f6854c825f 0x11b423f8aad1016)) (q (w 0x7ac029805f022e 0x3bec09881ed0302 0xa402a810f0146 0x14a45294141813e) (w 0x12c40a08c13025e 0xd3402f811708da 0x7ac02981c1038a 0xa40878efb0262))))) (q (q (q (q (w 0x7b404f80a30302 0x27c77d89bd00aa 0xb4c13d8dd080a7 0x11fc4878ebf08f2) (w 0x1e4439787e113ae 0x369c42e84631c16 0x7b429188a9112a 0xf7c47180530052)) (q (w 0x232202ac05314f2 0x20fc48e409f83da 0x28e47d88bd1236 0x152c57d85651baa) (w 0x127c04f852103da 0x154029809f8052 0x27c291836c80a7 0x209c48a405580a6))) (q (q (w 0x43e43c8914813f 0x45e33181fd1ebd 0x103408b8d67013d 0x243c23f802507e2) (w 0x149c467802912c6 0x25340e483b30382 0x3fc0f689bd08ca 0x14c02a8df703c2)) (q (w 0x11940e080f70a2e 0x4b407f89bd129a 0x1546fb81e103da 0x414379409f80a6) (w 0x24741d9819d0e56 0x2c3c58e856b0cc6 0x243c6fb81ed1926 0x233c01489631222)))) (q (q (q (w 0x14c0f085290a4e 0x50c0878912822f 0xbd44718d1f109a 0x2ef4030893105ce) (w 0x6745f4810502a2 0x243c47d81e103da 0x1860fc8df700d6 0x2742087c96f0c61)) (q (w 0xd5c3aa82a91c3a 0x204c57985b304be 0x182c39b88e90f22 0x4be48d89130e52) (w 0x1fc48e88991261 0x2e64461856b11c6 0x42c0a7814b161e 0x43c48a84b50a2e))) (q (q (w 0x1841d9812f12de 0x243c47d847f022e 0x233c01489631222 0x1ac0228d73122e) (w 0x37dc012809f0016 0x246c4a6852703f2 0x7844de84630a52 0x36aa022c05300aa)) (q (w 0x7f448a88e30536 0x26f402283f1104e 0xa448781e108fe 0x15404f800b119e) (w 0x78428e802500a6 0x702022c05300aa 0x14c05040618212 0x2864be8910813f)))))) (q (q (q (q (q (w 0x1acc1428313003d 0x299c48a85d71942 0x246c36588a310aa 0xbf417f8dc28213) (w 0x27ec30489170d4e 0x7e42f180450df6 0x28408486530d96 0x2ab4434891d1236)) (q (w 0x23ec014890f1226 0x34a084c05300aa 0x11b41e68be105ea 0xa1432988e31dae) (w 0x175c2198ca10c76 0x243c47d81ed122a 0x43e6fb81f900e6 0x2eac08786711659))) (q (q (w 0x42428e8527137a 0x37dc48988a314ce 0x114029802900aa 0x4b44e94055813e) (w 0x247420289168213 0x10fc23686710cda 0x2e84467410f9236 0x1ffc4de810f122a)) (q (w 0x7e403589130f22 0x740228cf1096a 0x2c014890f11f6 0x584012809f0212) (w 0x238a087c05300aa 0xb9c17a807f13aa 0x4140a480d7019e 0x53c067411780d6)))) (q (q (q (w 0x23a408b81c1177a 0x2c035810f026e 0x940f681f91226 0x740298161008a) (w 0x27c02a81090052 0x1e6202ac09f0a46 0x15602a80530a42 0x27ca04fcb0f1221)) (q (w 0x159404f891705fa 0x1bec4e78f2a813f 0xedc43488cf1a3e 0x21dc55682e70566) (w 0x2ac06985c70e62 0x246c365809f11c6 0x2474039801d0a52 0x33145d583ef11f6))) (q (q (w 0x14c014802503da 0x1474004813f008a 0x13a45e0410f8aca 0x299c139854f0c76) (w 0x194c3c888a30ffe 0x2454224843308da 0x36400485e71ace 0x384a08bc90f02b2)) (q (w 0x284055891d0cee 0xb1457b88e907b6 0xecc01281ed0ca6 0x1ffc23b8e02825f) (w 0x4de3c88b770fc2 0x19120a0c6cb0df5 0x10ac09b88e307b6 0xfc408b812f08da))))) (q (q (q (q (w 0x23ec487891b0a2e 0x14a40ac80f70766 0x1cc0e081c90a46 0x141429383ef021e) (w 0x114029802903da 0x15428e812d0012 0x234c02980a701fe 0xbd447140a780a6)) (q (w 0x43e17e88e281ef 0x2ef472e411794ca 0x37dc0f68be90392 0x1214389412d83f2) (w 0x233c48881fd0916 0x203c21989e1097a 0x56447181371146 0x145c0df809f07e2))) (q (q (w 0x7e40f6814f02a2 0x2eac48e86cb0aca 0x14a448d8df70a4e 0x5404e412f8a46) (w 0x24444b188231b42 0x145c3aa83f1119e 0x238c0df814b0f22 0x33c03f8099177a)) (q (w 0x159400e85fb025e 0x147402281ed025a 0x14a448d8029121e 0x94053800b00d6) (w 0x14c29181f91bee 0x2eac639891c813b 0x2452096cdf70aca 0x334329867114c6)))) (q (q (q (w 0x2784096846d13b6 0x23ec0f688a314ce 0x3360fc8df700d6 0x245432982e719f9) (w 0x7465e846d13b6 0x2645de88e3019a 0x11403f805f00ba 0xa448788fb00aa)) (q (w 0x246c28e852707de 0x29c005806b0a52 0x148c0fc8df7004a 0x26604e83b300a6) (w 0x10cc32981170cfd 0x16448a815908da 0x243c00e805701fa 0x45e0fc8df700d6))) (q (q (w 0x11b2096c6530141 0x7e46fb806b00b2 0x27c06688e280b3 0x4b402c8c7b0372) (w 0xaf4621891d022e 0x34c01e814f02a2 0x2741d98099019e 0x2c1f7891b00d6)) (q (w 0x37dc0fc88fb121e 0x148c28e85270a52 0xa401281ed014e 0x16602a804500a6) (w 0x2b6a030c05b00c1 0xb1433f40999ebe 0x171c061844908da 0x381405582cb0132))))))) (q (q (q (q (q (q (w 0x1cc42e804100c2 0x246c28c851f1baa 0x14842a58a7903ea 0x7840f7836d1152) (w 0x14c022805500b2 0xa601281ed0052 0xfc210805f1dc5 0x2a1c22d8c0f0016)) (q (w 0x63426c868d13d6 0x37dc0f0802503da 0x712022c02903f2 0x6240358053803a) (w 0x168a02ac02903da 0x2c4c1818501fe 0x37dc0f08029004a 0x1864de81e080b3))) (q (q (w 0x1fc489871b01ad 0x19340338cbd08c6 0xf5c4718061087e 0x23a414e806b03da) (w 0x8ac01e818907aa 0x16402a83c70786 0x7840148df7008a 0x11b44de405583f2)) (q (w 0x1640358045003a 0x1860fc81e11bee 0x1f6c4f08f511221 0x19fc030847f19be) (w 0x15448a890f122e 0x24741e383b300fe 0x19c00e8be90796 0x1640358189008a)))) (q (q (q (w 0x1866fb802903f2 0x1846b9830101ad 0xf0c083822b007a 0x745f48a4d078e) (w 0x62402281e103da 0x37dc02c806b0052 0xf0c0df406183f2 0x1cfc48e4067820a)) (q (w 0x2541d983cb147e 0x7421989a517d2 0xb9c180847f122e 0x8ac01e8a27019e) (w 0xa4414b805d11c6 0x2454022890f04f6 0x7e4035806700aa 0x7846fb80590312))) (q (q (w 0x33a04cc1ed0052 0x14a04ec03d0886 0x17c04e822b078e 0x154033809900c2) (w 0x11402c818900d6 0x37dc0f0802903da 0xcbc1d8404583f2 0xa4402ac3d500a7)) (q (w 0xf1c4ec800b0312 0x940f6822900e2 0x7e46fb81e10052 0x19c02a4059808a) (w 0x1eea02ac1ed0052 0x4b4487405f8602 0x210448a80f11432 0x26f448d805f122e))))) (q (q (q (q (w 0x1140f685270a52 0x164115803d0312 0x24741d981f903c2 0x1546fb80290796) (w 0x6240338009008a 0x7b401481e11bee 0x11841d28be8808b 0x3bac083842107de)) (q (w 0xf4022805d019e 0x7b40c480670456 0x7e46fb81e10052 0x9b44c6404580b2) (w 0x704115803d1872 0x2c0c280ff00ce 0xa401281ed008a 0x1640fc8df703c2))) (q (q (w 0x7846fb81f9187a 0x9409f82c0804b 0xf429188a8807b 0x9601483d9004a) (w 0x305a014c0650e89 0x19342f884450c12 0x3c64335829f0baa 0x3af4471823700da)) (q (w 0x21b448a8ea512c2 0x23a4487814d04ca 0xf7401285e71222 0x60c1ef88e307b2) (w 0x26c104813b03d6 0x8458b403d8016 0x101c3ff845d0a2e 0xf409d89130f22)))) (q (q (q (w 0x8240f581590306 0xf6005813b0136 0x23ea022c6711531 0x3b5201ec3d9007a) (w 0x70202ac4451eba 0x10941f7807308ce 0x1666b982d90d4a 0x17648782651229)) (q (w 0x3bc47d805518d2 0x238c4e98cf10bc6 0x5fc1048039000e 0x1cec488405f8272) (w 0x19e48b802500c3 0x119c32687dd0755 0x70414f83ef0aca 0xb7c05e82ff064e))) (q (q (w 0x154033805905ce 0xf7401284d301de 0x5fc104803911c6 0x17c09c80d100fe) (w 0x1561ec83df007a 0x1cc5d78343037d 0x357a02cc0ed00b2 0x3c8c6b98abf183a)) (q (w 0x26607f81010206 0xcb405e86bf0d49 0x13e427d81c30382 0x26407d80bf00b2) (w 0x3441ec83dd0412 0x154033813902fe 0xf41ef83d900be 0x1061c78040807b)))))) (q (q (q (q (q (w 0x104104894d1919 0x1ac04b80050412 0x1601e89cd0262 0xf9a01ec32315c9) (w 0x1db43d983bb0252 0xcf438b404186fa 0x27da020c0410676 0xd8a02ac4b90da2)) (q (w 0x24432f4059860e 0x2584563896c80bf 0x1b6c19c85ca80cf 0x25aa04bc7cf10c6) (w 0x1fd2009c0110026 0x12ea04cc04d009e 0x1754578409b84be 0x27e2d388e2813b))) (q (q (w 0x258c053c56f121d 0xd8c18386ae817b 0x233a05fc2371d52 0x902066c91101b6) (w 0x36d41fb40d18bbe 0x87206bcb250e96 0x24a475440db92be 0x12143f284cc81f7)) (q (w 0x1fbc3ef888d0ae6 0x53443987dd12c2 0x3aac27c8e588203 0x2afa038c071183a) (w 0x8f2081c91710a2 0x130447e41078f16 0x255c49041178626 0x22c0b888c28253)))) (q (q (q (w 0xddc11e87890e82 0x1ebc1898de906c6 0x1fbc504412d8e5e 0x10e0928042825f) (w 0x245c449859b09e5 0xb5411687910fc2 0x1cbc4eb88e31c16 0x4de09283a68263)) (q (w 0x35b209cc3e90815 0xb6209dc6e7079a 0x494474414385fa 0x5265ae8c76828f) (w 0x11aa0a5cb510bb9 0x5cc560414f824a 0x259c238827282a3 0x24444878efd02e7))) (q (q (w 0x1e444f8875503b2 0x16940e58df71146 0x1bc4113830282ff 0x31fc2638d6d175a) (w 0x77c12a41818cd6 0x6142ce8c86830b 0x239a0c4c66b0f7a 0xc8c47b41938646)) (q (w 0x1e9c19188e8833b 0x6861ed89631222 0x17f42b5831f11f1 0x1d540ec87a702e6) (w 0x68e4b189110f22 0x18ba0d0c1a1121d 0x2474050874f038e 0x153c48a842d0312))))) (q (q (q (q (w 0x246c26081751742 0x94486890f11f6 0x5fc34385e70342 0x28645189f1135e) (w 0x6264718963039d 0x395c48e41a18142 0x20742ec874f12f6 0x48c2b289150e96)) (q (w 0x1a6c5b68ba10f0a 0x23ec48d84c1023a 0x179c0d08025121a 0x1fcc3aa88a313e2) (w 0x243c05088e30f22 0x64e0c988fe8143 0x1d1c219886b0e79 0x1e443aa817b11e6))) (q (q (w 0x159c56f803d0343 0x268c1b28173033a 0x1d540ec80910f4e 0x1e9c0c989110f22) (w 0x228c4f883db12c6 0x6260c480a101a2 0x228c4f883db0345 0x1cd478d41938312)) (q (w 0x64c47181cf0252 0x4a60c487911346 0xc044718b4d1999 0x8ac5e984330c46) (w 0x3446bb81df122a 0x16d4012890d0542 0x6260e588a314ce 0x244452084710e85)))) (q (q (q (w 0x5d447481251186 0x243448d88a313e2 0x9ec5794193804a 0x64e1ed8192833b) (w 0x29044078ee71649 0x268c45189f10ad6 0x2444012890d0f22 0x64c471869b0246)) (q (w 0x1e443aa8189123a 0x243447d891b02ea 0x2840bf8129004a 0x1ff46d140a1921e) (w 0x238c1ed88e9188a 0x2840e58ae5039e 0x2a2a094c8fb02ea 0x368c25486651322))) (q (q (w 0x23a4622866310a2 0x2b940e788e307b6 0x72c47d81750252 0x4a605085bf0d0e) (w 0x27c43f985651bd5 0x12a445187910ba6 0x7b4012890d0b6a 0x4a605081cb0252)) (q (w 0xc3f381470995 0x2e84660886b09d2 0x238c1ed89150866 0x2b944528e9f0122) (w 0x1d540bd88fb02ea 0x30c451879113e2 0x164a0bfc0a10252 0x58425485d30b32))))))))) (q (q (q (q (q (q (q (q (w 0x30c0bf81ed0b6a 0x243c05081cb0252 0x4a615c8e048143 0x5fe454876f1179) (w 0x42c09280571219 0x1c943778a528313 0xbec3db41939756 0x61633581848347)) (q (w 0x208a0dcce490e89 0x24420dfc72f12e6 0xf4454890d0a46 0x25cc4748953024a) (w 0x243c3978ae5068a 0x215a0e0c8fb12c6 0x243424588b90ace 0x164442b41e9804a))) (q (q (w 0x206c10285d9091e 0x48c00187490eee 0x13043c280950d36 0x1cbc4b9811d03d2) (w 0x1fcc012890d0ffe 0x4b20f4c7910fc2 0x3d7c47481251c3a 0x1ffc08e85c103d2)) (q (w 0x1e4405e89730fe6 0x179c19286370e5e 0x243426088fb12c6 0xefc0d2890f004a) (w 0x246c48b81cb0382 0x258c1a241c18142 0x33043f5889083d3 0x49448a874b16ae)))) (q (q (q (w 0x24404581890236 0x1e444528ae50ffe 0x243c0e081e911d2 0x3f20f4c8fb12c6) (w 0x166407240fd820a 0x2d2c28640e5940e 0x159c28881d10116 0x202c24585690a9a)) (q (w 0x1fcc3ff811d155a 0x243439789730f22 0x176c5f141f1804a 0x39440e891d03eb) (w 0x24404588930e96 0x2d5c2198507010a 0x7c448880c3122a 0x1fcc3ff8a67023a))) (q (q (w 0x1cbc3c888a312e6 0x72c0b081ed0bce 0x245c4b1890f0382 0x7a4012890d0142) (w 0x12042bb85488143 0x173c27a8ce0823b 0x2ba42638ecd07de 0x34bc5238cec8383)) (q (w 0x84679836b19d6 0x157a0f4c5df00ae 0x7c60e781591c5e 0x277c32682db0845) (w 0x29445e41fb8cd6 0xc4c0fd891d0b62 0x2cb2052c8fb11d2 0x38fc4ad41fb8cd6))))) (q (q (q (q (w 0x247436587b904f6 0x2942ac84cf03f6 0x23a4189891b0142 0x4941b340a591f6) (w 0x294104c90d03f7 0x238c7af88e9019a 0x244405081cb03e2 0x1b3425c897a814b)) (q (w 0x1f543e985d90802 0x6dc00b865f103a 0x1e4440587e115be 0x73c2358935155a) (w 0x8220f8c1cb1a3e 0x3d7c47480cd137a 0x294215843b03e2 0x18dc05085e70396))) (q (q (w 0x296488891b11f6 0x5c40b685731695 0x73c49a87dd0202 0x2412066c1cb1a3e) (w 0x245a052c0a1014a 0x29605281f180c2 0x37e2123c22d1e99 0x1d7c59042519d7a)) (q (w 0x94e2ef857f16fe 0x36f412482251b85 0x2c21d824d17e2 0x177c62581e918d2) (w 0x94c5f7824987b6 0x359c437426f893a 0xa462ef8a5909aa 0xa5e2ef80f3170d)))) (q (q (q (w 0x1b2c45489b31239 0x1764200897b022a 0x5c32f881d0faa 0x11e40db847f0822) (w 0x15742af84b50856 0x1e440ac85850fc2 0x347c23581cf0182 0x28431b85e70396)) (q (w 0x6de48d88fb014a 0x160c4c9866518e5 0x16fc2a085650b0a 0xa763fe88928537) (w 0x1a0c00542a39152 0x2c642ae8767030e 0x1acc25a88bd0baa 0x2474365884b15c6))) (q (q (w 0x28943ab829b10f6 0x2ab40a6872f10ea 0xc4c48d80a1014a 0x4b20c3c8fb11d2) (w 0x1e9c2e2816d0122 0x23a40c3890d024a 0x179c0db88e31ebe 0x5fa0c3c91b11f6)) (q (w 0x11ac1a2811502be 0x7a44868f5f11f6 0x2940f48c4b04de 0x2960c385df0142) (w 0x34244ba8aeb0015 0x12d426f868b1142 0x624486849d1642 0x23a40798291052e)))))) (q (q (q (q (q (w 0x2840c385df014a 0x31ac2ae40a58396 0x1fcc3aa882302b2 0x1074124417f8f22) (w 0x3a0c2da41878bbe 0x142a0c4c1ed0396 0x1fcc389810b0972 0x1e443ca837f10ea)) (q (w 0x2c3c2db822b155a 0x21d438941b78d96 0x1543658aad0f2a 0x6dc47481250626) (w 0x247448b84a705ee 0x163c587840f007e 0x7840f68565181e 0x243448881cb03f2))) (q (q (w 0x10ac2834055804a 0x2c4c2ea897b1712 0x129c17b41b78f22 0x6dc01f837f0456) (w 0x18240bf810b039a 0x247443486cb0df6 0x16dc68f8185155a 0x7e40f081ed1ebe)) (q (w 0x72c1df8055121a 0x28431b88fb1236 0x8aa01fc0a5004a 0x6165cd81df1d82) (w 0xfec262817f0259 0xc4c09288090d2e 0x23a40c2891d0d96 0x9448685e7007e)))) (q (q (q (w 0x72c1df805503f2 0x18dc05288fb1236 0x10ac5c4403f8142 0x1f840e58d1f08f2) (w 0x4b20c2c0250f22 0x202432783fb098a 0x6147af88e9024a 0xfc75e87910fe6)) (q (w 0x28431b85e700aa 0x243448883bf11f6 0x2940e5891b004a 0x1fcc6588958807f) (w 0x2dec21487911b16 0x163459084b50aa2 0x9448685890b1e 0xfc0128b8680ab))) (q (q (w 0x193a0c2c0a50142 0x21bc0dbc4b50402 0x2fd40c2818711d2 0xefc050805517ae) (w 0x294012890d0396 0x2b14454403f807e 0x3d7c0bf811500ab 0xfc1df8585173a)) (q (w 0x9448681cb0142 0x2b145b24185814a 0x61447481250626 0x945ce890d11f6) (w 0x61601f80a1014a 0x12d434583f11929 0x24340c3814710de 0x177c0c48bd7004a))))) (q (q (q (q (w 0xfc2c2818517ea 0x2840e580a5077e 0x296377822a807f 0x540c2c78b047d) (w 0x16ec64b401584b2 0x2ba45178ab4830f 0x25820f4c5e5176e 0x5451d4249891a)) (q (w 0x11ac0b8816d1302 0xd4c7af83451a3e 0x1cbc4eb85e70396 0x9be2b2821c802b) (w 0x2ad448684b50c9d 0x5aa0f4cae903d2 0x38ac37e8d0d04ba 0x2d9c6778c970f1a))) (q (q (w 0x7a20b5c3130d96 0x1e443f980a104de 0x54474816b123a 0x21a443a814d0ea2) (w 0x246c48a8aad1016 0x5ae2f3803f11f6 0x5ac137c73b122d 0x316422f416b9222)) (q (w 0x349c71681330046 0x28ec173822d0c0e 0x3d7c56e8d1f1302 0x275c48a88fb0bca) (w 0x56401840238e5e 0xfec0968e0f19de 0x193c40484b5098a 0x1fcc0e58313024a)))) (q (q (q (w 0xc6012890d0f22 0x63c11f8e011ca1 0x10bc21b83f307f6 0x28ec0fe82ed05d6) (w 0x245c75e8981193e 0x23a47af80231a3e 0x7846fb81f90062 0x5ac0f68025121a)) (q (w 0x1e4439787e113ae 0x23ec48d89151222 0xfc05085e70396 0x233479381b08047) (w 0x2fac47189df012a 0x1f22018c4d907b6 0x57409184850aea 0x25843ee893502b6))) (q (q (w 0x4b604a834508d6 0x56e5fa85550015 0x2a7c08580db1685 0x4f40ad8565181e) (w 0x277c55a40db89b2 0x56e09081d6827b 0x18f40aec5d50d81 0xa045b3865d0d92)) (q (w 0x19944d888bc82d7 0x284011803101b6 0x245447d82851222 0x3d7c0e58d1f007e) (w 0x20ac2768b608063 0x48c4348e331006 0x73c24280cd0fba 0x4b41b38aad126a))))))) (q (q (q (q (q (q (w 0x1a1c018890d1bf2 0x8c05085410bce 0x347c488891b11f6 0x24441288f5f0396) (w 0x5b41fd81848063 0x336411850d02e2 0x2d6c15783350001 0x96406681cd1732)) (q (w 0x1fcc4eb82d305ae 0x24343c8872f0eaa 0x72c68f8031004a 0xa141a980230bce) (w 0xfc48a88fb1ebe 0x3b244ff813c8003 0x1e9a018c3e105fa 0x1d2a02fc5c500be))) (q (q (w 0x33602f81210236 0x325c48e803104dd 0x17544498641019a 0x23ec07984d90492) (w 0x228c53388e9122a 0x824556880b0396 0xe641b140db91d2 0x175428387f5045a)) (q (w 0x29ec23784730c0a 0x303c2c4854d0c42 0x1d44556880b0aca 0x193c25a8125029a) (w 0x20241f887910fe6 0x1c140ac8804825b 0x4b44668bf50aba 0x1d5448a88fb0062)))) (q (q (q (w 0x12d409281f91bee 0x1e443f988e90c9e 0x406d8025121a 0x28401f80230396) (w 0x2af440140319222 0x3364225842b0baa 0x13a45fa8ab50ab2 0xc448b8b0f0aca)) (q (w 0x193c40484b507e6 0x944868df703e6 0x228c3f98a6701b6 0x28401185410f22) (w 0x244401f89150396 0x2452000c00111d2 0x8e01f88fb002a 0x2dac58f8b451e81))) (q (q (w 0x301c53f40318b06 0x62c6ec40db8312 0x16142e98da91712 0xfc05081cb077e) (w 0x8c01281ed0002 0x6d401d822a825b 0x118c0058727079e 0x36a41f7853d0316)) (q (w 0x7b47a08a891aee 0x5842c28bf5004a 0x2bcc1dd8986827b 0x7343a98a5b10ea) (w 0xa140bf8a97155a 0x24547af8917123a 0x233409e88fb1236 0x4b40b085850312))))) (q (q (q (q (w 0x72c0118025121a 0x401f80a10bce 0xfbc16e82a48047 0x368c5b2412d95aa) (w 0x2b8c45e876f027b 0xa6c18981e9123a 0x246c47d80010142 0x1fcc556887511d2)) (q (w 0xfc39787570f22 0x68c12a417f8046 0x23340968a770cee 0x224a096c5830a72) (w 0x29145a088a90432 0x2bd4449418582be 0x22f43b782171b46 0x29c453f8bff030a))) (q (q (w 0x5fc1f0812d180e 0x23ec00080a10396 0x8c3c8875511d2 0x4f4474412d807e) (w 0x5960c28164827b 0x1a4c2278caf05e1 0x201c241879f0af6 0x171c1bb8e2b0ef6)) (q (w 0x212c1db83bb09d2 0x25e432a8bb315c6 0x594018891d0c56 0x2842a08313027a) (w 0x246c47d80010b7e 0x21d442488e9122a 0x1e443f08755155a 0x1cbc3ab814d144a)))) (q (q (q (w 0x4b448b8023007e 0x291434e82a282ff 0x85c072418582be 0x564346890c81cb) (w 0x224c04285bd18ee 0x160c0c288bd01ca 0x2432072c8e911f6 0x1f142b286c90f8e)) (q (w 0x19940af8cbf0fee 0x247432a88fb117a 0x20742ed8aa4830b 0x4f43d3805f0732) (w 0x29aa09ec8e91b46 0x56440e855f0bb6 0x243202fc7a700be 0x17c092818f8a46))) (q (q (w 0x24740c28585027a 0x4b448b817f01ca 0x21d43aa875714ce 0x2ab43c8872f1146) (w 0x179c47d891511d2 0x8c000803f0142 0x441cb88c281cb 0x1e0c227823d0c7e)) (q (w 0x201c02187450af6 0x38ac3a8837709d2 0x172c59f869714b6 0x19541db83bb029a) (w 0x6943658979152e 0x247448b862b0626 0x23ec48d8915077e 0x179c0e5803101b6)))))) (q (q (q (q (q (w 0x16fc01f80a10a82 0x243409281ed0002 0x8c07288e9004a 0x281c0db89c881b7) (w 0x12d45cb8c94825b 0x1fcc404864f07e2 0x245c54b879114b6 0x6240968915123a)) (q (w 0x23a406d81610b0a 0x3940f68025121a 0x28401f80010046 0x24416740018396) (w 0x2294667886b0c76 0x6e364801a8047 0x18ec58d84570045 0x28672588e28047))) (q (q (w 0x18f206dc4b51525 0x3882072c2810cba 0x2fdc40f412d8152 0x5fe10b8680827b) (w 0x62622686570d1d 0x1c9c42885651b9d 0x68e3358687098e 0x70445e82fb17b1)) (q (w 0x2bcc0ac896302be 0x3db413d81a30766 0x23ec2f18bc91496 0x35ec7af41a38002) (w 0x6c415988448363 0x23ec56d87dd17ca 0x21b46a988a314ce 0xcec0008913029a)))) (q (q (q (w 0x1e9c0dc8dbe8363 0x37d402883970556 0x5344368d530c76 0x115c53441b58676) (w 0x6d41598845089a 0x23ec19d81b1027e 0x354c4518a671236 0x4489814d10da)) (q (w 0x56460489628363 0x157c4b141b784d6 0xf6c33141cd82b2 0x10ac3ee8565039a) (w 0x23ec6bd863b11c6 0x24540f288a314ce 0xab40db81c683af 0xc342a941b791f6))) (q (q (w 0x2f940db88450d9e 0x6c40eb87dd0aca 0x68c0f289151aa6 0x2474489891b11f6) (w 0x1d5c0a6886d0d0e 0x44518a670e5e 0x7a617d822a8363 0x5644b188150382)) (q (w 0x9ec09e83b315e6 0x178c5e48a4b1eda 0x43209ec8fb0002 0xaac3d382230222) (w 0x37d40da8051072e 0x5344368d530c76 0x264c393410d8676 0x115c2288b1b036b))))) (q (q (q (q (w 0x43432982b3108a 0x1ffc48e83b30676 0x354c4518a670f22 0x732086c14d10da) (w 0x1220e0c9630b06 0x1e9c40980e1061a 0x70406d8dac8093 0x1240e0c15912c6)) (q (w 0x79448a8d53021a 0x23ec0d88911027a 0x21b4343891d1226 0x228c533814d144a) (w 0x4f4488410d8002 0x184c380413d8346 0x1b3c07187490446 0x7642a986b7001e))) (q (q (w 0xe5c15583930f4e 0x23ec31d8df500a2 0x1d5455688691226 0x299c0a68a250f22) (w 0x14648a81e51146 0x1443298d8f0fb9 0x22f2028c91d0766 0x6dc4b1815f0b1e)) (q (w 0x2cb20d1c8fb038e 0x5d40af857d09ce 0x6c62b2891d11f6 0x7640078317059d) (w 0x6c43d38af31026 0x2f9433488430f9a 0x75c32981a30fba 0x1a1c48d88fb00a2)))) (q (q (q (w 0x1cbc3ab87910eaa 0x79408688a314ce 0x247409e89150002 0x1b2454e8d0a80a3) (w 0x244c6fa83930aa6 0x4361d9891503ca 0x36220d1c1b51239 0x68c2a080230c72)) (q (w 0x23ec1d9810d0ca6 0x299c3c887ff0d0e 0x245400081e51146 0x144488891d027a) (w 0x28940e088fa8047 0x4364518a67029a 0x4343318b991ebd 0x245402889110046))) (q (q (w 0x447d813d03ca 0x1460f88023923a 0x152c44982170181 0x2474696848f08e6) (w 0x14401189170002 0x368c47440c188fe 0x238c44987fd07b6 0x1e9c0ec82cd016a)) (q (w 0x371a086c7910eaa 0x258c0af88bd16a6 0x11fc0608a0b021a 0x182c47d8d5b0d1e) (w 0x2124489891b122e 0x8c0a6886d155a 0x30648e80510002 0x160c39084f51659)))))))) (q (q (q (w 0x4360ac89631b5a 0x203c58d840f16e9 0x68c39385651376 0x16fc3c887ff123a) (w 0x9ec325413d8ca6 0x3c09e83b315e6 0x194c08687a703b2 0x23ec2f180510182)) (q (w 0x43c88755123a 0x3cb406d81cc80a3 0x258c0af88bd0b1e 0x53451288fb02b2) (w 0x282060c8a314ce 0x356c6bd8df505ce 0xf6c6d181a08143 0x330447187fd09d2))) (q (w 0x347c6228b5707ea 0x228c53381890ffe 0x6455688490396 0x21b4489860b0be2) (w 0x1e443aa81d9029a 0x79448a80c10f4e 0x19921e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,220453289410566),(2,1008924524702572689),(9,517972787932028935),(10,8523219979613453418527),(12,2821362810129430786581299695620337014824763423),(13,74054824005140013426073642),(14,121510666362994),(15,442414),(16,1058472920454586482),(17,74962292984488244965277727),(18,1761313),(19,8117553798961654112403),(20,1918673077040220094479),(21,1040440376714797112),(22,9187577556224219463794),(23,8560329705972183711912),(24,9335106467319594090611),(25,102262299353139),(26,11142617126028152455182),(28,120410952949907),(29,6752269527285920596103),(30,3579078210305027997727),(31,1117021915707818015),(32,63140865398117378243453527212329074712),(33,93695994163116321102151711),(34,9335174026811630264434),(36,284758550015187177772763308058),(40,74962071623559360450658335),(41,465521978768795551508016021619),(42,15101165592),(43,1058472920454709362),(44,1396214294466838550),(46,1053968771272106031),(47,4036734365807085182562826316082052394956087318),(48,15033311264),(49,806203161198420015),(50,213858165866511),(51,8892123343589384585248),(52,94909975052706117683920943),(54,139104395567159),(55,75264524664630714949877933),(56,75264524642080826546430097),(58,1085497268072366281),(59,13060808273374600577066),(60,26297162157928485549760526),(61,71636935409356817899446294),(62,111611974221965),(64,1121528813467689120),(65,1035928528602734689),(75,2515308503279485165888258095636502),(76,58830448975883),(77,1360118426701742121),(78,1612416774937829446),(79,1121523314097201198),(80,4103829872981297491254640322379612091230994491),(81,9298276008122253205596),(82,9335137978769936285853),(83,981847946860093466),(84,13577312604388663763017),(92,8486340029207381065789),(93,74961702814824861019668632),(94,8043618148896148742175),(95,886458763679773548573985464342),(96,76471420797393502849982491),(97,1058472921126355058),(98,76472675576862014193336434),(99,66196436693305051794628622),(100,66498631664601462463430801),(101,9335174025161289031864),(102,15089702394911145582602),(104,9335137998015349604466),(107,3991988576910657747944928656694332966159073286),(110,16624574865262902214049809),(114,13356005718149585920045),(117,123155772473377),(118,968390482211733654),(120,8080597252170094690443),(121,8338914727845095194738),(123,98967925956654),(124,14905446625006609326090),(125,463924643527843887),(126,66497598507309101627875467),(128,37783138157504615204569120),(129,9187518994582233817200),(131,30829305680793252013359110),(132,1035946122064060530),(135,132503030603822),(139,65893319875754501448589363),(142,1585335794821341216),(148,36558191909944769534374045653771845770),(150,1010270297844469834767580012637),(151,1896135304252645398),(152,131953073455118),(155,103367400792108542871396383),(156,117661503119494),(157,9335137998011993661554),(160,1693422187489157224),(161,1085497266796880017),(162,1013424278790725789),(163,100061396852759),(164,26296202859673312393682958),(165,4206335084793312657414),(166,420),(167,391843407305375775),(168,225331384349017657608155389958),(170,47152719195987748139262007),(171,517963990765641781),(173,10551785325735635435527),(174,134152364900451),(176,86871888511009),(178,708169710489131515050123853855),(180,1585329197751697485),(181,940943844211168035737010921517),(185,104575662479396918909943823),(189,1288079523354763275),(190,27202970889757340920266758),(191,76473413581746696365514897),(192,5132063720829809807805935500107891),(194,34714165492930016496899826983520864225566054940703),(195,7140116319970370149884897962082314),(199,15100747862),(200,8523382168580378509426),(201,76473708761163329214586995),(203,1693419988130259017),(204,1058466323049701515),(205,66499000662538279307149450),(206,94012271190042),(207,86871082655759),(209,1062952874474733658),(215,1013430876665798801),(217,66800826086393288456257672),(220,16624648679265192862998538),(221,123155906756699),(222,8633859946850014077069),(223,25840603840534),(231,25840670990362),(234,827035228664883612133678768142),(236,1288047087694594062),(237,188022327492678),(238,1288046537603203086),(239,1139543211641249949),(240,123155906756641),(242,128658296430691),(244,1085466478122492076),(247,86871888822305),(248,16107962400),(250,896375582989850704623424028763),(251,1013430326775767197),(252,123155906691105),(253,436896996301996063),(254,43985163116575),(255,9335151500564874297500),(256,343),(269,12618563858738790981707),(270,193520556802080),(271,111234457600773039487164461),(273,222104838832168),(280,123709756219537),(281,13208413748962376736809),(288,1139543212648317146),(291,1360178907290394666),(292,6509821969),(297,343045836792535510081774765780566616981618),(306,1035886744274690095),(308,1139544861915750605),(311,16106922016),(312,9150643533480057020530),(313,1558296054712582170),(314,124252666609715),(315,76473265746556739791331473),(325,10552357313124948500494),(328,71032915284526946693070962),(329,1085496717980688557),(332,100065759387671),(333,114856254893638867550675059),(334,139103321661456),(336,9335137991967364071457),(338,15503794342),(339,119857236893723),(346,128452353101016640017219596),(349,702620371849273391),(353,623988277582909994478114914452),(356,747748125482682656079890096145),(367,100067437764751),(369,57181517660198),(370,8486466092060910420042),(377,4132304886632550826000),(379,72845455256526777952116872),(380,1013430325232271517),(391,2515303550009019421672902249234470),(396,17531416866987303042629638),(397,18943669410329915171187442776304508942),(398,34456525915544702910005266),(400,119854485659670),(401,3579078208104461230103),(404,1017931725836279922),(408,837768498751094899),(411,9335174030110903509197),(418,100607461679130),(419,31736221446968253834412038),(431,9335047883686570516513),(436,10551803340134145040398),(438,86871620321313),(441,75264524664630714949877934),(445,391843406298734606),(447,55315034689386229911437448),(448,9187564043223428407410),(450,1121530463137489065),(453,1121530463137374361),(462,18136064257743956060880902),(467,12618090917005437362198),(468,9335174026812368273522),(479,102265185861665),(484,67133519155187911042231414372339908647),(499,220457719136328),(501,1139547609620979900),(513,76171477279255116050219122),(516,299615947804099218073278840870),(523,886401642377635721902182293551),(524,1044962122311319761),(527,1657386792259026961),(540,8276050094276458852959615952977930),(547,1053953923772194957),(550,1630361895557537869),(564,28110587807869520008265734),(565,25840670990358),(572,183623811153934),(577,224307956056145),(580,76473745564587181741637746),(590,1139539913844940914),(591,123709488242833),(593,1670888794243072032),(594,123709286916241),(603,11437229051170372370439),(611,1139543212648005808),(619,581898015048859899945064489075),(620,120410953375858),(623,120410684416114),(625,963886882650996851),(640,12618036868312350777419),(644,1558296054712647754),(645,188022327492630),(646,188022327394326),(647,1540278906820018198),(649,963870386419859479),(661,8671010164365583343730),(665,7748177509188844838934),(669,75264524642103368145567896),(673,93696215596118192817561625),(677,1139534415212970144),(678,193520556802128),(681,1053968764427460658),(694,1932097572563058717),(707,9335137998015349612658),(715,9187564043224904753297),(720,4243160996958571937803),(722,981886983817388059),(725,11437526309087280939033),(726,12322888965331752443921),(729,62129386946608),(730,1085454381278830623),(731,8892371075658583056529),(732,4243233078744013266991),(733,123623216985036756824997898),(736,1540278906819698713),(737,309521583406466636955506712602),(738,17594266599438),(739,68727597850680),(740,129208120082546),(741,30790016974870),(742,1139534415212978291),(751,129208120270962),(753,15436898419),(754,15705333875),(756,1013430326440222859),(757,111829918476949987696984103),(762,371),(779,1121528813467205789),(781,8670987648570161209459),(788,837756402578751502),(789,9298276037814301646908),(790,563012631691485213),(793,9150670557827942711496),(800,1630361895557357579),(807,1540278906819895327),(815,1842004685268148230),(816,13577366650333239771233),(817,837769593967050778),(818,138550948626493),(819,544983387359035417),(826,1058458625931321514),(828,37783175023969513712836634),(829,1121528813870252205),(830,9335151492319476555933),(833,1040455773166362759),(837,47834259308566),(838,990912328974418034),(840,1657386792527921200),(841,1657386792527724592),(842,1657386792259289136),(843,63779392602162),(845,10551947470166701629462),(848,563012083009683516),(852,9335169526511544524915),(854,544998782669348889),(858,4612203994514123972650),(860,134705409843314),(861,134705409581170),(865,134154512908402),(866,1099002567986659442),(867,124258908258418),(876,36272091640008665385730100),(878,921139219441970303187357696050),(879,139104933027954),(880,5111783787106199814651092227203186),(881,136905640812658),(882,10994750418568285085706),(883,139104664068210),(890,1135041810500321395),(891,71032730551344142352498827),(893,206716307144808),(894,1693419988130267192),(895,206716307144760),(896,206716307046456),(906,1711436585663037500),(907,1711436585662906428),(908,1711436585126035516),(910,5839142934),(911,8121122872),(918,1085491219952566425),(919,432),(920,563016481593196636),(921,4612194957624229470234),(923,66528037625912),(924,986399382491603083),(925,7584096288),(926,213856219643910),(929,563016480385097808),(930,213308745809960),(931,213310893555784),(932,222652312666118),(933,224851335921670),(934,224853617901608),(936,3449143),(937,3481969),(938,3514655),(939,3547451),(941,216057524879400),(942,9187564045425672847533),(944,85215305531423),(945,34156139364758386114945066),(948,86743637538542289527496718),(950,4427475311459307946008),(951,132506251927705),(956,3318049),(957,218256548134952),(958,220455571390504),(959,216059672625224),(960,3187043),(966,3350823),(968,428),(969,111230030490288337657135151),(970,66526963794000),(973,1085491219952558233),(974,34155991687194967395319822),(976,12323506031602990973015),(977,1666430276136091730),(979,17594266632214),(980,16711950540),(981,1400660170740457503),(983,3547447),(984,1035927980456927274),(989,72845344589573134576918664),(994,10551929453568162258970),(997,3318099),(999,222656742391880),(1001,224306009833544),(1003,111829881547431942942285874),(1006,6510313504),(1007,3481935),(1008,3514703),(1009,136904768463029),(1012,7505070978810781734718419558088734),(1015,3449175),(1016,13208949747138566045766),(1017,3514711),(1018,58830449360938),(1019,563013732679901244),(1020,563012083009724464),(1022,139103321661585),(1023,3514715),(1025,37480131907821365445066780),(1028,47833453879327),(1030,9298244509318241820877),(1031,50583642456090),(1032,9187564045424129581225),(1033,32989308665882),(1035,1139547608681250930),(1036,1414163272303001611),(1040,9335174029561348718773),(1041,1288055334031802390),(1042,3481959),(1049,3383659),(1050,9335137993614417010803),(1051,8670960626971792859293),(1052,1058469622188712090),(1053,183632065593358),(1055,4612231017210392829981),(1059,481941791085092944),(1061,13651153631026661179442),(1063,11585118278274758623261),(1064,97318524297328),(1066,3416435),(1067,100948663637102303664816142),(1069,6912925718),(1070,1085491219013042333),(1071,1531950),(1078,3449191),(1079,71032915243979706371031154),(1080,9003029041347177382002),(1081,424),(1083,563016481593065532),(1086,32438948806682),(1087,94905289007684416478355482),(1089,188023401275414),(1090,940939013525403965817992208413),(1091,63228831555671),(1092,36573880323514957748928556),(1093,66526963695648),(1099,34760565182894980355907613),(1101,86867257638967),(1104,95668115079190),(1105,416),(1106,409860003831472142),(1109,86868331520055),(1111,1117019163707097185),(1113,307043890308155370335036063782),(1114,3800421109946015490062),(1115,123155503128607),(1117,76473745564589931191795826),(1119,9335174025712856998109),(1120,76473745082632192691462169),(1121,17044175241230),(1122,1121525515335147634),(1123,71032952232041246404968562),(1126,1053963273782337650),(1128,1058466873409265803),(1134,1302574),(1138,38386042735230309766337391595998986354),(1141,69519949954279140380377110),(1142,56630687907854),(1143,1433654),(1146,1062978719373975691),(1155,1121528813870399702),(1156,1121528813870309552),(1167,9298240006267967348906),(1170,517946396431958042),(1171,28723617905),(1173,34759827362673827502284825),(1174,1121520566727778418),(1175,369),(1176,67706339863979995392180257),(1177,76171514199764861501964403),(1178,53331481591822),(1180,1139539913509404845),(1181,623997044324487282064853745838),(1185,7564079388915934544008),(1186,1085494517749325969),(1187,3357573164031870754841),(1188,94909310897861870236352559),(1189,1504264404458881094),(1190,1810641),(1191,11142342353119804121105),(1192,1139543212648169641),(1194,3449209),(1198,1693419988130340967),(1200,6510215200),(1201,119859249930267),(1202,1697887849535553558),(1204,563012083009781840),(1205,517972787932479526),(1206,8121024568),(1208,14228791499),(1209,3547423),(1210,1058470171944280203),(1211,11142297321521979711530),(1212,37783101309035419481268255),(1213,63779392733266),(1215,1121528813870391469),(1216,11142315338119512449038),(1217,842271545871089778),(1218,14020088512500382261301),(1219,4237642543515028428393852329292736487647207468),(1220,247723820176367641),(1223,9335065914028267380889),(1225,121504357154906),(1226,1139543212648366288),(1227,76471494611385895008600089),(1228,1013430877135569050),(1229,63140865400600210088290008187105935388),(1231,851248505401106459),(1233,3514721),(1237,109412398870107955571154991),(1238,93700311349754512615596054),(1242,9298240005717674393659),(1244,3099395317540793450536),(1246,14430077081),(1247,3481903),(1248,990912328102043782),(1251,2810167),(1256,17833685210871661313736710),(1258,463901001410535438),(1259,3547439),(1262,1932107468168159302),(1263,139103053766856),(1265,1080943082385825830),(1266,1396198901371297830),(1267,1139539913441747059),(1268,1139547610090455154),(1271,4126059831970073725397927969633190445918314540),(1273,16175046832),(1274,8560329705972183736494),(1276,8301989706252201984112),(1277,66528239034471),(1280,136904298438801),(1281,2941271),(1283,9335133493865563725938),(1284,1540350933690376214),(1285,13208413754460270542886),(1286,8633787858466026315806),(1288,13577812513293821894760),(1289,13872496542762679066649),(1291,132505111175335),(1292,1062978718434410635),(1297,120410080493651),(1298,3449203),(1300,132502963200105),(1301,1139531115805499549),(1302,9298244509318241452204),(1306,1918659564040838266886),(1307,32340684347767820887670790),(1308,9298275992726473170974),(1309,11142315338119445266446),(1310,10552222205137134026783),(1313,13208332681418425950255),(1315,129207784136843),(1317,1139543212648317098),(1319,1139544862318485724),(1320,1139531116342493384),(1324,1017933926604423282),(1325,3481963),(1327,139104060407989),(1329,13355929156955450859567),(1331,3416427),(1334,481918149437308975),(1335,1085497268072218825),(1336,8634089656823047585906),(1339,132506252378321),(1340,15101255884),(1341,9298276030116244635762),(1343,123709890977992),(1345,1657386792527667271),(1346,1540278906014588953),(1347,120410617782426),(1348,123709823721632),(1349,1085491219214500000),(1354,1139539913039519898),(1356,1139547610761887858),(1358,1139544861244612796),(1359,118211594494102),(1360,10551929440923711389721),(1361,111834272426527470155358258),(1362,563012083009732650),(1363,940939013525403961419945697309),(1364,37781108826483329887191071),(1365,16106922076),(1366,413),(1367,109412398879118454434881627),(1371,9298244509318241820880),(1373,916142128071627735384957280306),(1374,13356005721448725102666),(1375,1121528813870252208),(1376,27506272503542194532073478),(1377,1585333595798208592),(1378,15101165721),(1380,26391433527334),(1383,1139539913509396685),(1384,12987070831177098764368),(1385,1585329197751697440),(1387,9187564045424129376432),(1388,1657386792527921249),(1389,136351656902713),(1391,1585333595798052896),(1392,4169428079252425007121),(1393,11585118260681968443421),(1394,409860003831472150),(1395,9150666051479267893383),(1403,517946946456313882),(1406,31435871780642546117820438),(1407,37481165033591828967596064),(1408,750222797004494799655755923462),(1410,124259109585010),(1411,1053968764359983142),(1412,13208413754460270772294),(1413,1121523315976364201),(1414,1121520564311597170),(1415,7584096348),(1416,8671014676764995158130),(1417,1044962122311319752),(1418,1139540463198052466),(1420,1058469622188753101),(1424,76171477279255118197964914),(1427,11437373169657520209951),(1428,1139540462795399282),(1431,1139531116543623282),(1433,1139544861982859464),(1434,1139547610090717298),(1435,12322934004627232448586),(1436,71335294236808805858263178),(1438,1121528814205984976),(1439,563013732679901276),(1440,1288047087694594065),(1441,1288055334098952214),(1443,9335151511563212128460),(1444,1121520016971874419),(1445,3210111812980367835146),(1450,123708816728209),(1451,1558374128561045530),(1452,13356510187279153061935),(1453,481917599077490714),(1455,1139534414742806685),(1456,113652309244507547402813512),(1457,720663361888641039),(1458,1116992773346967574),(1459,14020088509751536082989),(1460,626470506182420868841535291536),(1463,120960976576539),(1468,76171182131347190468673708),(1471,9298240006267967611082),(1472,129207784546474),(1473,12618009843415447429145),(1474,1139547609620996210),(1476,990912328907702387),(1477,3911169165215450349574),(1478,1085496717980836020),(1479,409845160357371918),(1480,1085497268072366249),(1482,9335174027361318961352),(1484,481918149437284378),(1486,8670983144970533838963),(1490,37783396492986988374745143),(1491,12281176079),(1492,76473708734155476956676211),(1493,139103053611165),(1495,132503232192657),(1497,114852565094406983399596124),(1499,1085494518957662409),(1505,9335169526510537777267),(1508,626472622171607639805522198643),(1509,1058472919313989746),(1511,1139534962686836850),(1516,1139514621117661341),(1517,222108463186019),(1518,1085496717980950733),(1523,198465338834984),(1524,67707963312575267686416417),(1526,1121520012877856801),(1531,139104396075209),(1532,463901001343385614),(1534,9335038901779036323954),(1536,1085481871217631337),(1538,1085491220020125856),(1539,9298244509318174744777),(1541,930968390707639553604031447112),(1543,121510733349021),(1544,36271648796553706417479720),(1545,1139544862318362829),(1546,1058466323184050376),(1547,1085496718383489169),(1548,120960977551443),(1551,16711868620),(1552,71032730754029767500349595),(1553,1540294300586926150),(1554,127558852821206),(1555,16711778457),(1556,1121528814138884321),(1558,1139539913106604205),(1560,1058472920388042866),(1561,1139547610493149365),(1563,16107962589),(1568,9335137998015416770772),(1569,139100905865373),(1570,981886983952531488),(1572,188023401275474),(1573,1017933924591100018),(1575,1135039612953878729),(1576,139104597278893),(1577,8080637785666051260531),(1578,130306826453197),(1581,986403230916870298),(1582,138546586230899),(1584,1058470170803470504),(1585,74962293209726507833549008),(1586,132506722214088),(1588,8670987639222433071242),(1589,188030649032726),(1590,986399382491603098),(1591,13651153627726985224245),(1595,10551929453568162258958),(1597,14832722120),(1601,9298244509318241714379),(1602,9187537018878160076914),(1604,136354475983053),(1605,1117020815726657748),(1611,1837662170403053600),(1612,9335169523759611019379),(1615,1504264404458881038),(1618,139104597410001),(1619,139104932864221),(1620,1139547610023592096),(1622,299607785746815195682787483658),(1625,123709487816849),(1627,138554908246131),(1629,9150638968851158327395),(1631,14020088505352482938909),(1632,1558304301117038618),(1633,1824007878944710662),(1635,1139547610493157490),(1637,120960977551507),(1638,1044962122311000233),(1639,1630361895557619754),(1640,1121528813870358728),(1645,9664471121),(1647,1504261105521393678),(1650,11142887295272188502030),(1651,1008921229120831632),(1652,986406526230118514),(1657,1017933926738837618),(1658,76473708689116178658041971),(1659,8523413684433464967302),(1661,1135039063399309484),(1665,111829918476942290041921591),(1666,129204025663563),(1667,1612416766616289318),(1669,128657491066978),(1670,11437499272096421175334),(1671,127008760782983),(1672,1139531115805270173),(1673,13577884581334025592879),(1674,1139547609687883890),(1675,1121528813870399654),(1676,11585118260682304167978),(1679,10603585551),(1680,164378196393990),(1681,1035914781552861214),(1682,9335174000970690699378),(1683,1040455773099180166),(1686,15436791879),(1687,1058473471284396146),(1688,127008760971335),(1690,8634062633022300176498),(1691,1139539913509036205),(1692,123159598211216),(1694,86867525984283),(1696,224308023312483),(1699,463903200903553035),(1701,8634112154473641828406),(1702,1139543211977138336),(1703,11437373171306787553299),(1704,62870636635070971071570062),(1705,1612345298024603689),(1707,130304208887976),(1709,13577348635934797389872),(1710,1085494518957547689),(1711,1085466478122467473),(1713,1121528814205984944),(1715,1058472916428152946),(1717,1139527816330846322),(1718,1139544862318485692),(1719,1139547610761887925),(1721,132505379938449),(1722,990912328639144093),(1723,1139531664151781490),(1725,13355929156955920621615),(1726,123155772538913),(1728,1121523315976298665),(1731,91277847448039477437923375),(1737,8634112154473709068347),(1738,13208337187767973240879),(1739,131955691233424),(1740,14905478146905801613352),(1742,15101141145),(1743,8892344068353730928655),(1745,83566574952471),(1746,1139539913106628796),(1748,1013430323420307610),(1749,129206643695786),(1751,16980254908),(1753,123159665287320),(1761,8707921672960638042284),(1764,6368825186185023938097789209231366),(1765,8707921675711766282354),(1766,9298240006267967209642),(1769,8338910223695174844530),(1770,123709890945181),(1771,136904701452454),(1773,9150404784419448447030),(1774,13872496542763753201720),(1777,9187537021625127215218),(1779,9298280537012527595635),(1780,11437499272096421175318),(1782,1058469622188793970),(1783,990912328974811250),(1784,75264524642109965081100456),(1785,76473745587107379573063794),(1786,517973337956999210),(1787,123155906789409),(1788,15033040928),(1789,70730646787462470421659686),(1790,12322888959833321889823),(1791,11437373169657520111647),(1793,1008893184392421391),(1796,108207494967663784778072111),(1797,131951059410991),(1799,4243233054552609906714),(1800,109412398870107956040917039),(1801,594274089419844137426158207116),(1803,1117027412125221016),(1804,1504258906229702670),(1805,945853786403782712),(1807,1824026575072108616),(1808,1837537373954220104),(1812,15089702393262884872232),(1813,1842038771873669164),(1815,14831853600),(1816,1711498158918238268),(1817,1751932692720738310),(1818,1121530463808970936),(1820,4612231017210728374301),(1821,127008760971369),(1823,1085496717511073962),(1824,9335110967620351402099),(1825,963886882651021427),(1826,136905372737745),(1827,123709756268701),(1828,1751930493697449994),(1830,63228026216470),(1833,139102986346675),(1834,1121528813467697312),(1837,123709823328401),(1840,1121528814205984849),(1841,9335043413626007986290),(1842,891425031574052344718489354278),(1844,11437526291494759424041),(1846,17833574498879822037737478),(1847,1121520016233332893),(1849,109411956121223638827786285),(1850,8195009592078595304595239553302568),(1852,1139544860841803964),(1853,1823983689688825871),(1854,950361788171845811),(1855,1013430323218956363),(1859,1085491220019650705),(1860,563003285842821152),(1863,129206173704365),(1864,11585037196439035723823),(1865,9335174030110097776754),(1868,1010267275345448851108805279782),(1873,119855156830240),(1874,138553095626784),(1876,13208332681419566800943),(1877,1121528813870096557),(1881,819741997224288271),(1883,1540340481685938263),(1886,16106922065),(1887,9664061455),(1892,1085494517279613073),(1894,1139543212648112304),(1903,297137952068374072137322389544),(1904,1139544860908814445),(1908,11142315338119512449041),(1911,111829881506892948957519927),(1914,1824007880823758854),(1915,616566986052654815771297906832),(1917,123155504037921),(1918,119857237205085),(1919,9335174030110903369933),(1923,108203104088588605979025455),(1932,76473450479738993033724076),(1936,1058470170803527819),(1942,1139531116342124698),(1951,8486484144393913065499),(1955,12322934004627232448526),(1958,1360173952038944806),(1967,1499182),(1969,138548934877277),(1975,76473450479738993235148974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b240248d530df9 0x160c0d187210766 0x28432980190a82 0x76403f826f1222) (w 0x1fc42f8822d0182 0x299c02881e5122a 0x2124434875510da 0x1e440a688a30c16)) (q (w 0x24740118917155a 0x4489891b11f6 0x15941ca8aba8033 0x56436587310e2a) (w 0x3445788e88047 0x5b464b874b019a 0x202c00c88fb02e2 0x1bea024c001155a))) (q (q (w 0x15cc1dd80519112 0x1cc438a89850aee 0x21d443486cb11f6 0xc5c3a540a1955a) (w 0x9ec43e8c970116 0x3c05086530c96 0x178c02487a703b2 0x246c00c891311f6)) (q (w 0x1e443aa8aad1016 0x11fc63140498002 0x1704042890d08f2 0x224c21584b51152) (w 0x157c2ae82150ca6 0x266445e80231d0e 0x5644b1815f0536 0x2ab443a891b11f6)))) (q (q (q (w 0x28943c887f30fc2 0x3112011c001029a 0x22a4550890d1966 0x243c44288bd0ede) (w 0x2ab443a88fb0396 0x1d5439787570ffe 0x199471840858f22 0x12a417e8e870d46)) (q (w 0x347c5a088e31126 0xa6c0ec87090396 0x1244888023010a 0x21d448d80190d96) (w 0x8e3c88755155a 0x1265a082311125 0x244c01189fb122d 0x448d80190d96))) (q (q (w 0x1bec2b988888047 0x244c050865b043a 0x1b2c5b388691016 0x23ec1868aad10ea) (w 0x21dc274899a810b 0x2860ba815f072a 0x2140508ba703b1 0x21a40cb89151b26)) (q (w 0x154c0f2897b1226 0x2ab443a86cb0046 0x1d5447d891b0032 0x2ea00cc0010f22) (w 0x32cc10b84a51512 0x216a011c5990ffa 0x2434042c8ed03a6 0x3b345fe40a18856))))) (q (q (q (q (w 0x1ae47b740bb952a 0x36e3358a4f0e4e 0x4363358bf70c65 0x398a09ec14311c5) (w 0x136454f810d13be 0x4340a3890c821b 0x343a5410d8216 0x17a006c083192e)) (q (w 0xf400f405f8b0a 0x23ec4878963039e 0x311468f813c803f 0x7c4888b15114a) (w 0x640e5891d0cd6 0x5ca01ec90f11f6 0x15ac45287910ffe 0x258c48788fb0107))) (q (q (w 0x2a2c0b28da2827b 0x1d541ed885111d2 0x2b943c884a911c6 0x23ec0e58c45039e) (w 0x24443438963121e 0x2444137803d027a 0x4940c78da2807b 0x238c1ed88e9027b)) (q (w 0x2b9445281cb1a3e 0xf601e88fb121e 0x132c08a8e5b1151 0x13a42b2874b0fd6) (w 0x2d5c660808b01c6 0x24544b181cb188a 0x243c57288a5001e 0x50e3c887ff11f6)))) (q (q (q (w 0x6401e801f1222 0x36c0ef81e8803f 0x4ec05d8f2d0b1e 0x3406688e8807b) (w 0xf4006c91d192e 0x57c0b8816d117a 0x2ab440588fb02b2 0x33464b891c807b)) (q (w 0x22c1ed88e9021a 0x1e9c0e781d911c6 0x1e444058755007a 0x448d88fb155a) (w 0x9bc488801f0032 0x3d7c0a3403d9222 0x2842af40bb839e 0x57c45e85851bda))) (q (q (w 0x2432050c8fb02b2 0x2843d38ded0176 0x7c00089130032 0x3124486403d807a) (w 0x163c796868d096a 0x5c40b688bd001a 0x244c47d815902be 0x1e443f98aad1016)) (q (w 0x2ee1ed80f2801b 0x2ec48687c511dd 0x246c00681cf11c6 0x1d542f08019003e) (w 0x36000803d0f22 0x57c2ae85851179 0x3cc1a280bb82b2 0x22f206dc8fb09b2)))))) (q (q (q (q (q (w 0x5640af80851cfe 0x216c08a88a90092 0x244c47d80db121a 0x3448887910eaa) (w 0x6400f803d0bc2 0x341438c400d8002 0x74442d401984e6 0x7e012890d11da)) (q (w 0x24343c887f30a02 0x10cc00f403d804a 0x48c06b8e18803f 0x7c42d843503a2) (w 0x53443687910fc2 0x9cc012890d0986 0x7e3c887ff101e 0x14340e8821b11d9))) (q (q (w 0x1fcc012890d07f2 0x35ca024c5850f22 0x21633589511652 0x35e13486b9159d) (w 0x90c27e8c8b04f1 0x8ac01d83010706 0x3af401b82f706fe 0x23a470c88af08fe)) (q (w 0x20243f0810b03a2 0x244c0f6879110b6 0x24440e581f903c2 0xee0128d2d121a) (w 0x77c6bb80850455 0xec1df40858b1e 0xee00681cb0002 0x258c443803d003d)))) (q (q (q (w 0x94489890d121e 0x244a00fc001001a 0x35c58c403d8092 0x401e801e8093) (w 0xec0e5800d077e 0x32943758d72801b 0xc0a00fc66b132a 0x19ec55f8a1705ba)) (q (w 0xbf46198df08077 0x19ec55f89450456 0x146c20c403d8c3e 0xf630f803d1ae6) (w 0x177c06bcb8d0b91 0x319406240db918a 0x3bfc01d826d054a 0x187c663867b157e))) (q (q (w 0x1b8c1c48706818b 0x1aec1b783e0821b 0x246048815a822b 0x48e351866d183d) (w 0x48a09dc045183d 0x2a62091c2fd1ae6 0x1494668415b8cd6 0x157c21d8c1e82cb)) (q (w 0x11fc641416582ca 0x8aa0b9c0c70ab2 0xe0436f8e93070a 0x187c4a68ab682eb) (w 0x63e5bf855e8313 0x25462a8e61018d 0x13641ed88e3183e 0x318421d85c8818f))))) (q (q (q (q (w 0x6862ef8b0b161a 0x1ae46d983871c69 0x5cc4668b1307de 0xf6c47180950312) (w 0x313c0d0861f02ea 0x3c20b9c1a102ea 0xadc26340f18316 0x5d67b78a4b1e32)) (q (w 0x187c00f85e50079 0x2d1c62a8720807b 0x1acc35b86c9096a 0x37bc2cb8ef68313) (w 0x307c40683e118aa 0x14945c284d90c3e 0x1b820c5c0f30bbe 0x187c17e8ec91622))) (q (q (w 0xd8c12d81068347 0x41e1898de902da 0x231a015c22d0055 0x17220d8c6211aba) (w 0x5c408341b59912 0x7062c7835e836f 0xfec327844f08d1 0x1fcc4048b0f07e6)) (q (w 0x12ba0e3c04f0f22 0xf220e6c5d31512 0x197c13e8749103a 0x3a4440c839b02da) (w 0x534512831315ee 0x74611a872f0eae 0x386a0ebc43b1861 0x177c0d841df896a)))) (q (q (q (w 0xa445ee83ee8363 0x12d429941e98bbe 0x1f840e38c9e83e7 0x71e09287911186) (w 0x2742104c2370085 0x132210ac2ed05d6 0x86635b86b309d6 0x1f043f383c10ada)) (q (w 0x1acc7248003067e 0x24942eb82ab0512 0x5345128af70626 0x46c3c887550f8a) (w 0x6fa10dc7a70242 0xedc53641bf824a 0x13a43ee423f861a 0x9462ed80e48487))) (q (q (w 0x23a401281bf1219 0xc541858a36837f 0x17141b1808f04ab 0x3e212cc14d0ea2) (w 0x275402682a90e92 0x46c09081d317f2 0x7640278c9e81f3 0x37b4486408b8116)) (q (w 0x24320a3c14703a7 0x190c362426b90b6 0x24041d388fc84db 0x3cc13542018402) (w 0x49c5c58eee84d7 0x9ce1878a4284df 0x1a5c31f86c91dc1 0x299c2b285450a8e))))))) (q (q (q (q (q (q (w 0x2d45fc42799146 0x2f6a05ac2851b0e 0xa2633c8eef1dea 0x26041dd80af0569) (w 0x9ec00c40af930e 0x240405c8f3f073e 0x2b9c00540b99246 0x110462940398072)) (q (w 0x171a14bc009032a 0xeec2ec881d1c56 0x179c3658ba50d66 0xa6e0a68a250626) (w 0x236a151c60b0cc1 0x9cc6bd42a58e76 0x58c0148a3a84e7 0x383c44b83b50772))) (q (q (w 0x1cbc4eb831314da 0x58e3a68c968053 0x52c09380bf0d15 0xfe47548d471a9e) (w 0x1cbc3d78637046e 0x29ba0a5c14d10da 0x194c2158a510842 0x17542f08d7b0fea)) (q (w 0x299c14280f309b2 0x206c03b42ab9146 0x40470f846f07f2 0x268c56f8961043a) (w 0x15e465f40778f22 0x2cd2157c6550203 0x28a215ac9e91cfa 0x361c7838df505ce)))) (q (q (q (w 0x17ac37e42b9850a 0xb0618986cb1a1a 0x14ca162cdd51809 0xb2c12742c798d6) (w 0xa3e14788e2849f 0x238a125c24b11c5 0xb2c14f42cd85f6 0xb3e1658302853f)) (q (w 0x238a16cc2cb07c1 0xb2c05542db85c2 0xb761658b688157 0x3082017c2cb005d) (w 0xb2c63442e18596 0xbd61658cf685e3 0x37c217bc2cb1c25 0xb2c6e142fb8596))) (q (q (w 0xc0e6f188e285fb 0x2f22182c2cb1141 0xb2c0ba430d8596 0xc3e4ba88e282eb) (w 0x238a18bc2cb1275 0x1a0c471431f9b02 0x6f616581bc864b 0x238a193cec911c5)) (q (w 0x3334471432d9a6e 0xce61658372865f 0x27d219dc2cb11c9 0xb2c01a433f8596) (w 0x4c61658130806b 0x238a081c10311c5 0xb2c463434591ea 0xd2e1658b388693))))) (q (q (q (q (w 0x60208ac2cb0229 0xb2c0d841818596 0x68e0d188e28363 0x2432091c12311c5) (w 0x2cc16a42cb804a 0x6a440940b3816e 0xeec1cd41ad835a 0x28941ba89ef04fa)) (q (w 0x5342e387af0eae 0x29b21a6c3130e5e 0x5aa0d3cb5b034e 0xb22031c3bb00c6) (w 0x18c4c3416b816e 0x175477785de8593 0xbd409c8444869f 0xfc4015413985e2))) (q (q (w 0x123c0438cde8057 0xd4600688ce810f 0x220c7a3804b1959 0xb2c1ba82b1166e) (w 0x21243f087f315b2 0x182c39d85b30e6e 0x245c75e8aad0f22 0xac648d89131222)) (q (w 0x178c158830d11b9 0xbac16842b186a2 0x1cbc20489d704fa 0xd42186c2370c16) (w 0xc3448b435f91ba 0xac431b88fb1226 0x222a158c91b06be 0x17c4304899508fe)))) (q (q (q (w 0x244c11b814d10da 0x5d42ea891b1222 0x244a1b2c2b106be 0xd7c0ba85d501f6) (w 0x3ee1b282cb0562 0x17cc5fc86131c51 0xc243a583fd001e 0x1ebc1ae836101c2)) (q (w 0x8dc0a6886d0e5e 0xc443a5400f9a8e 0xeec5fc839b0126 0x351c0078e2b04fa) (w 0x202c3ab8c9706be 0x244448e8aad0e5e 0x3e07d88fb1226 0xe640f5807f17f1))) (q (q (w 0x124c10141eb82b2 0x22243ad8ac30ee6 0xe741dd83bd0e1e 0x1b5c085812703d6) (w 0xd841ae86130daa 0x8dc0f6896d0e3e 0x1ebc2a18aad1016 0x1420f5c2cb0e5e)) (q (w 0x1e5456885770e1e 0x1d6c3b982030166 0x202c16583bb077a 0x1cbc4eb8aad10d2) (w 0x28d413e839a80a3 0x216c6a3812706ae 0x7ac1bb837500a2 0x1ebc3ab85431a9e)))))) (q (q (q (q (q (w 0x247446e82370e5e 0xd4400688fb1226 0x244400782cb01f6 0x9d41ae400f9236) (w 0x2ab44348ddd1a1a 0x17c42ea872f0f5e 0x534436860b046e 0x2b6c3fe89e280a3)) (q (w 0x245c11b860b00a2 0x310207dc3531226 0x244c58a82371a0e 0x19ac0ba85d50bc6) (w 0x53443688fb01f6 0x6207dc35f001e 0x243c1538571033a 0x1e443ff8aad10ea))) (q (q (w 0x1b2c4fd4019917a 0x23ec489891d061a 0x6761af80fb0c6e 0xb143b782991219) (w 0xa640e941eb8416 0x7ac33280190f36 0x21a41a982c106c2 0x289439787af155a)) (q (w 0x247448988fb029a 0x1e6c332801883a7 0x8dc0e98adb0ede 0xd4c47d8913123a) (w 0x67448b8351001e 0x9b2007c0fb06be 0x1c940ff85590686 0xfbc70b84f1162a)))) (q (q (q (w 0x391c5448049158a 0x3c48d40498b06 0xb2c092885a801f 0x3ee467891303e2) (w 0x4ee09d8b850039 0x116613859d0089 0x244a07dc8dd01f5 0x22a20cec8fb0296)) (q (w 0x331c61383711182 0x1bdc17841d38596 0x10ac03f8d1f0216 0x8dc59b8f4706c6) (w 0x244c48889170626 0x1f8439787af11f6 0x7b407d85e30f22 0xb2a0ffc1f10596))) (q (q (w 0x7c40ff826d833a 0x12d405d40fb81f6 0x4943e2868b12c6 0x2ee47d872f12e6) (w 0x2ec13ec8dd119d 0x14844868d2d0177 0x39b2158c00f01f6 0x31dc02187c50022)) (q (w 0xdb45aa81ee8583 0x2374184c5350f52 0x3ec00782b1061b 0x1b7c13487a88563) (w 0x2b8414e829884d3 0x8dc1b18521121a 0x1ebc1a98913122e 0x3ec47d83130e5e))))) (q (q (q (q (w 0x3ec134800f0562 0x33421c40fb801e 0x2b4c0458e890ae6 0x24744678ebd023a) (w 0x18dc4898911122e 0x25cc556880b01f6 0x23ec3c887e10e5e 0x243c69e8678823b)) (q (w 0x3062134c91d0596 0x494215868b16fe 0x244448b88cf1296 0x1e8214ec7910fc2) (w 0x22f4290890d1402 0xc4c0ff88cf15c6 0x245c49387e111f6 0x1cbc3ab80fb123a))) (q (q (w 0x1ea207dc8dd001e 0xa621b2c025173a 0xd8c290890d0a6a 0xc4c489823706cf) (w 0x1ebc0ff835311f6 0x3ee00780fb0e5e 0x7fe4898209119d 0x51c3d380a11225)) (q (w 0x233c08e80fb06a6 0x243c09e8ae48143 0x233c05088fb023a 0x3af4744890e8143) (w 0x1484486411d923a 0x23740078147833a 0x28607d80a103e2 0xb2a00cc0191239)))) (q (q (q (w 0x24fa104c9131156 0x3ec0ce436b8296 0x28615880a10596 0x168207dc14b0595) (w 0x7ec467414b8506 0xa0e48681fb9222 0x2472158c89b0595 0x20e48789630106)) (q (w 0x146c12481231125 0x237448881fb121a 0x2374104800f0142 0x9261a982d88247) (w 0x353c093874b192d 0x307c5ee8ea486e7 0x351c1b18373121a 0x244448e8313046e))) (q (q (w 0x2ab440588fb1226 0x5d4007872f0f5e 0xdce09180a10bc6 0xf8c1f2884f0871) (w 0x20c43bb861d0406 0x98c093874b0006 0x2a1468683631a9e 0x351c2d68d950396)) (q (w 0x24746968313046e 0x23ec489891103fe 0x1f8439787570f5e 0x53443687910fe6) (w 0x5d41b982cb004a 0x1a1c37c86370bc6 0xe00781230142 0x145c60f81e7150d)))))))) (q (q (q (q (q (q (q (w 0x13642ea8a4307e2 0xb640a6886d01e6 0x1444941e786a6 0x3a24316848d117a) (w 0x4ec48e81e7121e 0x244c488819d121a 0x3c00182d911f6 0x2402002c3530246)) (q (w 0x9b4002413b9d52 0x1484001c1230006 0x2ec0014005801e 0x160028d2d121a) (w 0x7ac3cd86650031 0x148448681ff0532 0xd4c489823706c6 0x178c05081750006))) (q (q (w 0xc4c007872f0f5e 0x56a00cc00511f6 0x51c00240bb994e 0x16001800f0032) (w 0x185c48782a70cf1 0x23f200cc91d0102 0x90400c8901110e 0x7b404082cb0bc6)) (q (w 0x3c0508003000a 0x1c5c364802c8033 0xb2c09d890b0baa 0x39542b280bb0cca) (w 0x5344368aad10ea 0xd4c30b816111ba 0xc050800503da 0x2e2016c00f0032)))) (q (q (q (w 0x1ffc016836b01f6 0x1cbc3c888750eae 0x5842b288dd155a 0x6405d86171caa) (w 0x140f682cb0102 0xe00780a10006 0x2374001803f119d 0x3e2e68b5e800b)) (q (w 0x243c2ea88d10071 0x2474365829b0d66 0xc4c31b8dd5001e 0x23ec0a68a251236) (w 0x7c4001803f119e 0x243c25a81f68033 0x279c48e829b1096 0x6448686671152))) (q (q (w 0x7c418988cf0c6e 0x23ec0a68a251236 0x2ea200cc003007e 0xfa453c402d8a32) (w 0x2dbc487402d805a 0xe642587330aca 0xb448e80a302aa 0x289448d81f10626)) (q (w 0x22f447d8917029a 0xe441f402d8032 0x22a44f3891d02aa 0x22f4016890d0cce) (w 0x245c0a68a250032 0x7c447d83131236 0x142c5b18c9e8033 0x163c2ae842b096a))))) (q (q (q (q (w 0x9ba016c1831a22 0x243c504811f0296 0x2aaa01cc2cb004a 0x28648888bd035a) (w 0x28e48e86cb0699 0x244401c80a1005a 0xc4c48b82cb0c6e 0x28943c887f30fc2)) (q (w 0x28a050c1ed029a 0x199c45480a113ce 0x18dc47d891b0626 0xfc00288cf0bce) (w 0x6600c82cb0006 0x277c1d982a70cc5 0x2fdc5278d6d1756 0x5d42ea86b30d92))) (q (q (w 0x28c0a68a2511f6 0xc2f3863706a6 0x6400288fb0626 0x60c63640199236) (w 0x28e09384b68143 0x8402b852b0675 0x5d40f840b98bbe 0xc00c80050bbe)) (q (w 0x1424e80c2800b 0x7a2002c0190006 0x2ee4888ea50362 0xbc113832b0805) (w 0x7a4590862109be 0x233c46e85df0522 0x2ec46e40fb807e 0x640f8803f119e)))) (q (q (q (w 0x2ee00283530006 0x94c46881d705e1 0xa4407d8b2109be 0x237405c80bb0186) (w 0x177c01f88cf000a 0x1600c83530006 0x2e611686091a5d 0xc00280250369)) (q (w 0x271c1b040bb8032 0x2ec02480c28247 0x64001803f119e 0x126002802503da) (w 0x234417885571331 0x3ec59084df04a6 0x237405d80c30522 0x140f680250092))) (q (q (w 0xfc00c88cf0bbe 0x22a2002c00306a6 0x243408980198a52 0x12660f8004807f) (w 0x2c1158407013d 0x297c0cd8027185a 0x19c42c5843b068a 0x1400182d90092)) (q (w 0x19c4391402786a6 0x12637683cd184e 0xd2a04fceb7013d 0x162c21d872711a2) (w 0x189c61240bb8ce2 0x17fc13380ca81f7 0x37e2065c6270c02 0x7c430f899508fe)))))) (q (q (q (q (q (w 0x78209dc003000a 0x52e46e8147984e 0x21243298ad9122d 0x18243128aad172a) (w 0x186c065814b005e 0x12411540cb804a 0xc7c19681e11bee 0xe447d414b91ba)) (q (w 0x1fcc00185e70c6e 0x52c0a68a250f22 0xc00283530196 0x390461340398276) (w 0xa3c13b40cb804a 0x1fcc04f822b0ce6 0x32c487834f10b2 0x7846fb804901ee))) (q (q (w 0x1446e88fb03f2 0x12609d82cb0006 0x245c613802d1af9 0x1fcc3f082cb03da) (w 0xe402482d90f22 0x94720800506a6 0xd3c487402d8276 0xb2c024c00311f6)) (q (w 0x1acc08b897a813f 0x27a065c14d144a 0xe40a68a25005a 0x32a016c9110276) (w 0x241c2ea8c270176 0x7e477d86c911ba 0x19ac4ca801f194a 0x94165802d0c3e)))) (q (q (q (w 0x7e00180050276 0xbf452f831f0455 0xb63d486710b2a 0xcb449c88bf005d) (w 0x1ea2016c02d044a 0xf42017ca5f0ce2 0x20e46d280270306 0x160c01787a9173a)) (q (w 0x1ea2013c005003e 0x160c0138c2d0876 0xba013c005003e 0x7a017c22b194e) (w 0x311201cc0050f52 0xf445008027001e 0xe411385951b4a 0x3e002801f005e))) (q (q (w 0x1754017c0cb1219 0x19c439086c9004e 0x1401680390b2a 0x27e00f83530006) (w 0x3e04f8025001d 0x31443648521005d 0x9c00780390b2a 0xd4c00f802d0baa)) (q (w 0x2442007c0050006 0x1f841f889171296 0xb6c21586070f22 0x373434282fd0c92) (w 0x241a00fc003001e 0xc002801f183e 0xb84192800a803f 0x63c5bf8ccb148e))))) (q (q (q (q (w 0x7c5ee843b0c36 0x288a00fc00f0006 0xc4c49286b702b2 0x9ec323814d144a) (w 0x51c0fd40278baa 0x1460f890d11ba 0x2d2c2bb8b0e805b 0x245c64f894b011a)) (q (w 0x13ac2628911123a 0x23ec18986b30d6e 0xa5c14f864d0856 0x1f84512802d05b2) (w 0x1a142ea8791029a 0x3c00f8c1f121a 0x12b2016c353000a 0x2cf46b18421021e))) (q (q (w 0xc9c01d8dd6805f 0x190c5c48c65129a 0xbe60f861f005e 0x3240ac86650cc5) (w 0x1f8c27884fd0aba 0xc0466883ef0456 0x2cf46b18421095a 0x3c016861f06a6)) (q (w 0x314a01cc003000a 0x16a412781b3000e 0x109c50b82cf05be 0x25344f984f91bae) (w 0xe43218b8918ca 0xb430f8c1f005e 0xc007800506a6 0x9c47d402d803e)))) (q (q (q (w 0xb421d801f0c9a 0x289401986b6804f 0x9c62a84b5029a 0x7e016801f0baa) (w 0x9e007811d1221 0x2374134402d803e 0xb447d800f003e 0xbe2b580bc805b)) (q (w 0x23ec46e800f04d1 0xa244874033804e 0x28940518039923a 0xb2c397814d0f5e) (w 0x9c01dc8fb0626 0xc2f38637005a 0x2472013c01f001e 0x3a8c488402d801e))) (q (q (w 0x122016c01f005a 0x9416589070bea 0xc00f8027005a 0x15ac251401f800a) (w 0x244448e890f0092 0x25cc04580cc804f 0xb63c887e10e5e 0xe3429480271219)) (q (w 0x34e471f86f51c6a 0x1bc17f82b7095a 0x19bc3ae847f0842 0x141a981f10cf6) (w 0x894114800f0006 0x1e347104027803e 0xfcc12d823d0082 0x4fc0218b2707f6))))))) (q (q (q (q (q (q (w 0x23740f088cf0562 0xc4c48e89110596 0x1cbc3d78aad10ea 0x230c1cb81d08083) (w 0x4945548043164e 0x1ebc18988cf1a3e 0x13dc72140498e5e 0x2c3c2b2855d0586)) (q (w 0x7b400f82290306 0x24740248911004a 0x9c16588fb001e 0x2aaa037c0030bce) (w 0x2b44020806f1ec6 0x245c75e8aad1016 0x179c47d8911123a 0xb2c00780050df2))) (q (q (w 0x3a3a020c003004e 0x1d7421082ff19ce 0xc00280410cf6 0xec0198041803e) (w 0x3c00185e70c6e 0x38d2019c041004e 0x34e40e486f502a6 0xafc6688efb01d6)) (q (w 0x1d74755842105fe 0x9c0f680330cf6 0xc002801f0452 0x6dc3e2401f801e) (w 0x14844868049024a 0x1cbc4b987af0122 0x179c47d891d119e 0x7c00780050006)))) (q (q (q (w 0x365c4b88b48804f 0x3932019ca011cde 0xe64878039024e 0x1ea201dc20b0065) (w 0x198c0ac80419072 0x7c1a9803b0cca 0x1a5201dc005001e 0x11fc7058ebf03aa)) (q (w 0x22f41058e6f1402 0x237401d890f109e 0x21244eb87570fc2 0xc4c556872f0f22) (w 0xc47d891d122e 0x9c002801f001e 0x12630f8c28804f 0x7c01380050006))) (q (q (w 0x243c4b18678804f 0x23ec1b2891d119e 0x9c1658005003e 0x289401c406f801e) (w 0x179c31b803b029a 0x9c03788fb0596 0x7c0248003001e 0x3212007c003000a)) (q (w 0x30c29080fb03ae 0xc00285df03e2 0x1a1417e401f801e 0x359c125800a804f) (w 0x75c1f8818f1796 0x177c1d4830f053a 0xd4c001800f004a 0xe6002801f0596))))) (q (q (q (q (w 0xe4487856b161d 0xea448e8911122e 0x3c0018353000a 0x28040e6403991ba) (w 0x32140b0843b0b0a 0xc0c01c80c311ba 0x3c00f81ed0bbe 0x63a01cc003000a)) (q (w 0x9a01dc441032a 0xfbc3128349044a 0xa4401d82f10876 0x2de2013c5df0752) (w 0x138419583ed0452 0xee2ef886f1ba6 0xec00380090271 0x9c16c403b8bbe))) (q (q (w 0x7c01280390076 0xd4c00180050752 0x231406b401f801e 0x1400785df003e) (w 0xa9446a40038006 0x794060821a800b 0xc4898911122a 0x23ec002800f8e12)) (q (w 0xb40968ad2800b 0x245c46789150caa 0x202c4898911123a 0x23ec0028aad1092) (w 0x96c3b640058006 0x1cbc3d78043164e 0x1b4c46783130596 0x228c53386cb01ca)))) (q (q (q (w 0x53451285d70d66 0x7040c4401f8626 0x3bbc487801f123a 0x7842eb8313027e) (w 0xb2c48a891311f6 0xc0a68a25000a 0x7940c4400591ba 0xc0a68a250b06)) (q (w 0x7e47d8313000a 0x1f4c241860d12d1 0x1904368842f019a 0x24540f28d93157a) (w 0x244c48e8917119e 0xc4518a6706a6 0x7e46e801f11f6 0x8cc36783f51371))) (q (q (w 0x13ac290891b1612 0x2a8c35b86590cae 0x24540f28d931a16 0x21b41a98913122e) (w 0x9e0a68a250626 0xb6108849f0a95 0x7c0028003004d 0xd6c6fd401f91f6)) (q (w 0x23f410083f90fae 0x9e00189011206 0xb2c00688dd0fd1 0xc4c001814d144a) (w 0x28940188027061a 0x7b40028003029a 0x28d2002c01f0596 0x17bc262825d0476)))))) (q (q (q (q (q (w 0x190435b86d312d6 0x7946c98d2d01ca 0xd4c489891d122a 0xc4c4518a6710da) (w 0x23ec013c14d144a 0x7c01282cb000a 0x9c16540058006 0x1a246bd401f804a)) (q (w 0x24540f28e091b0e 0x23ec1a98913122e 0x534436872f13ae 0x1400188a314ce) (w 0x14000827c800b 0x5c400881068003 0x10c0928c770f8a 0xc629081f0804f))) (q (q (w 0xc4486802704f9 0x23ec00285e70002 0x639787af12e6 0x10c1168d310561) (w 0x1ebc16585e5119e 0x14013c0030e5e 0x646e800111f6 0x22f42c7801b0e49)) (q (w 0x57c4a4891d0766 0x25e41428e0f14da 0x245c48a88cf0626 0x4397875711f6) (w 0x36bc5af40318006 0x246c7348029117a 0x29b41d9872f0f5e 0x2a7201cc313122a)))) (q (q (q (w 0x224a00dc5830036 0x243c153808702fe 0x29b41d981f10036 0x245c48a82851c1e) (w 0xc00087910fc2 0x3cb200dc8fb0626 0x1e4a01dc3eb09c6 0x10e48b88930936)) (q (w 0x151c25a855b121d 0x5645d9884b0aca 0x280468940498856 0x7c4024891b00df) (w 0xa1470786550c7e 0x245c48a891d00d2 0x1d5c55688751092 0x299c0a68a250e5e))) (q (q (w 0xc4c00180011146 0x138a00dc01b11f6 0x3cb40e184f701fe 0x10443a340878b1e) (w 0x1e540b4873d0d9a 0x9e40bb8d031846 0x22a4043890f02f2 0x1fcc556880b0cce)) (q (w 0xc4c0a68a250f22 0x87c1e0408b82b2 0x3bd40ab87c3105e 0xec07781c28123) (w 0x244487858f1e5a 0xecc0ac87091236 0xe4488403b917a 0x22f401d86f90116))))) (q (q (q (q (w 0x29b40d380a30766 0xc418982851c1e 0x179c47d8917122a 0x1ebc5568849000a) (w 0x7b400180010e5e 0x1600d82cb004a 0xe654287790405 0x2b441308c110446)) (q (w 0x3af456c87f9085e 0x2b448b86550596 0x2ab4424880b0086 0xee0e587910fe6) (w 0x246c01d806f1221 0x1a41dd863f0092 0x29b40d3823f0caa 0x247418982851c1e))) (q (q (w 0x23ec48b89150062 0x1d5c55688751092 0x299c0a68a250e5e 0x6c00180011146) (w 0xd0c4104001800a 0xc1a989e9056a 0x18940e940058002 0x310c68a8bab0b3a)) (q (w 0xc636f801b8716 0x244c4888aff1235 0xee48b80010e12 0x1b6c1ab84eb0a15) (w 0x38ac023886516b6 0xdd417583ff146a 0x2fe45058d4f06ee 0x8dc028895d1b0e)))) (q (q (q (w 0x21a438489131236 0x1cbc3d789d7155a 0x53443687910fe6 0xd7c1658001050a) (w 0xc01d891511f6 0x176c739403b922e 0x1dc43ba87810ef6 0x22e1778ee88093)) (q (w 0x298c31f842f1005 0x47c0324091850a 0x1a2404b87471302 0x185427680910cae) (w 0x1cbc4eb896d0e3e 0x80a048c8a314ce 0x26c1bc83750092 0x694587808b0122))) (q (q (w 0x228c533872f13ae 0x1c242f38915050a 0x1bea024c2cb1222 0x1b245648d7b0d12) (w 0x1b1c36183550baa 0x299c55688691c36 0x24618382851146 0x28ec564808d0429)) (q (w 0x12d4285812706b6 0x12445e81a70122 0x1fcc39789d70596 0x246c48a82850f22) (w 0xec00688fb06be 0x245c00181f10002 0x37dc00d81e08077 0x436f88dd03e2))))))))) (q (q (q (q (q (q (q (q (w 0xc01d80050bc2 0x194c61b8a988037 0x24544518a671af6 0xec00285d50036) (w 0x6e47d80010006 0x247448882a31235 0x212448b89151226 0xee001801b155a)) (q (w 0x179c48e82c91235 0x299c48b89150076 0x2ab4451884910ea 0x6c47d800106be) (w 0x3cc751403b8006 0xb2c69688088093 0x15dc608408d804a 0x2b4413088090a9a))) (q (q (w 0x1be475e87f90cc2 0x247448a89170076 0x212440582cb1222 0xc00d81f1155a) (w 0x387c3ee409784fa 0x346417682eb0446 0x21243ab87630152 0x244c556872f154a)) (q (w 0x6c48e86551222 0x23ec04b8285122e 0x28204fc003122a 0x15ac70f890f081e) (w 0x206c45e842b0fba 0x233c2ed82af0c7e 0x25e4552887514ce 0xa1432a8aad1146)))) (q (q (q (w 0x23ec000809f0bce 0x24740018915122e 0x27e04b89110036 0x28d411183ff0071) (w 0x353c02582ed05d6 0xb2c11b8bf90ec6 0x1e443f9872f0f5e 0x5a427586d88073)) (q (w 0x2a145418e1f167e 0x206c3bc82031706 0x18fc05680390bb6 0x299c02182af1a32) (w 0x212443a87570fe6 0x228c4bc8aa51016 0xb2c556872f0f22 0x195404b8285013e))) (q (q (w 0x245c48a891d1222 0xc00d88fb0002 0x243a00dc03b0df2 0x2b944868b3300f6) (w 0x148429887a9027a 0xd7c36f88dd119e 0xe600d800111f6 0x243a015c02b1509)) (q (w 0x445e8185154e 0x247448a891711f6 0x1d5c4b98aad10ea 0xc3c887ff0e5e) (w 0x6c29a835e8077 0x243410b87a08087 0x243c0ac80f31b52 0xec6d189470f4e))))) (q (q (q (q (w 0x23ec0008353119e 0x17843c887e10036 0x143203dc8a90006 0x3cc4868d2d0532) (w 0x1484423890c812f 0x26d41058e6f08fe 0x10c03d8097121e 0x23ec1a985e11226)) (q (w 0xd7c0008039122a 0xc3c887f30036 0x251c02f890e80f7 0x245c47d803b1b46) (w 0x6c000891d122a 0x22a400188a314ce 0x1ec2f3804304fa 0xee12480398072))) (q (q (w 0x1ff4021c08b1125 0x6bc15d899280bf 0x245404588930046 0xe42df88fb122e) (w 0x450387090076 0x1cbc4eb801b0006 0x1e4c6ad80ae8047 0x19541428e0b1126)) (q (w 0x2b6c02882c88077 0xec4d5890f0462 0x448d891d0077 0x21d442488730036) (w 0x228c533872f13ae 0x8c5568915122e 0xe447d83530006 0x194c6bd89148047)))) (q (q (q (w 0x1b7c2ea85311666 0x6c00088fb000a 0xe401188a314ce 0x9d43fb40058006) (w 0x344c500866500d2 0x245448e8e110baa 0x400d88fb122e 0x1cbc3ab8aad1092)) (q (w 0xe401188a314ce 0xc34002c0050006 0x8e46e83510036 0xa642e58c6b0121) (w 0xd4c48d805f15b6 0x245448b801b11f6 0x1cbc4eb87910fe6 0xc01180050596))) (q (q (w 0x129402140398002 0x450380391952 0x245c0f6801b11f6 0x1439789d7122a) (w 0x246a01cc0030046 0x212443983530076 0x1cbc4eb8aad10ea 0xee4518a67122e)) (q (w 0x22f45cc81a90d41 0xec037891d0cca 0x2ab44248039123a 0x23ec0008917122a) (w 0xc01180050036 0x367429689f88003 0x163848687041e 0x243a00dcbb70325)))))) (q (q (q (q (q (w 0x564043821d04f2 0x6c15c89128047 0xa445e82070046 0x268c142800d119e) (w 0x53443689d70f22 0x1cbc3d78e690bca 0x29b41d98e0f1236 0xd7c47d80010626)) (q (w 0x1f4a00dc003122a 0x1e543a584110862 0x5e461185090d9a 0x1304681827902ee) (w 0x28c45e8087121e 0x7b401282cb034e 0x1fcc142891b0036 0x1cbc3d787910ffe))) (q (q (w 0x383c0ac814d144a 0x23ec1898a6d0766 0x6e001891506be 0x8dc4b68e3b1225) (w 0x6c56d8d0d045a 0x246c47d83530bca 0xc1af872f0f5e 0x224c03f8d508037)) (q (w 0x361c05a8bf905ce 0x1802011c47f050a 0x188c50b869f16b2 0x35dc11580231226) (w 0x258410e847f0aca 0x233c47d806d040e 0x275c3c889a3001a 0xd7c4518a670e5e)))) (q (q (q (w 0x6c0018001122a 0x1f44e040239222 0x83406a80d3006e 0x2fe4173889300fe) (w 0x11fc1428d87016a 0x2d8411086da8053 0x302c430882d0c32 0xa456f83e70efe)) (q (w 0x114c2b28efd0aea 0x8c45e8961043a 0x23ec03687090d0e 0x268c00688cf1236) (w 0x275c55688690f22 0x448a835f0e5e 0x8e488801b0006 0x2c410180650ee1))) (q (q (w 0x8dc6c38bf91a9e 0xa616582851226 0x8ac2ea86531721 0x10ac6bb87f50c7e) (w 0x228c5338d110b1e 0x1d45c880a48073 0x298c66786530baa 0x6940148039121e)) (q (w 0x275c14288cf00da 0x228c533872f0f5e 0x31241ab81de8053 0xc1c48d891310b6) (w 0xd6c23a8a3a8073 0x12d43fa850b03b6 0x1b9c5e786c30baa 0x2cbc6b989450456))))) (q (q (q (q (w 0xc1c01c82bb121e 0xa407588bd034e 0x1b409f80230596 0x1fcc47d8285001a) (w 0xd7c39789d70f22 0x6c0018001122a 0x7cc5c140239222 0xa61a982cb0532)) (q (w 0xc4402380110e95 0x2e644c082d10fa6 0x114c20a84ed14da 0x222c3ee83b305ce) (w 0x25b4014899700ce 0x8c56d88a91426 0x246c1a989110036 0x1e443f988fb050a))) (q (q (w 0x1cbc4eb8aad10d2 0xc000891506be 0x7ac44b88bc8023 0x1ebc1a98de91a1a) (w 0xaac02e401b8e5e 0x246c4898543121a 0x6c454872f0f5e 0x441a9800515b6)) (q (w 0x245400688cf06be 0x8e00088fb0006 0x7453c85d105b9 0xd4c155802d1a9a) (w 0xb1a00ec0010006 0x8c00e890d0532 0x440028adb0036 0x233c1af87910fe6)))) (q (q (q (w 0xd4c47d89151236 0x16000800d0006 0x29b46bd830702b9 0x1c9439083b30ca6) (w 0x205c60f84888023 0xad41a083431ca6 0x2f9c30e401d93d2 0x309c60f853a8047)) (q (w 0xbec19f867704ce 0xa630f86010672 0x7447d800f04f9 0x1400183530bc2) (w 0x34341b88e34801f 0x1804115822d0dda 0x187c03685e5063e 0x11fc08180c4805b))) (q (q (w 0xb4343891112c2 0x1cbc3d78003001e 0x3e002800111f6 0x794142823704e5) (w 0x299c43689151226 0xc01cc14d1146 0x7400788fb0e12 0x1400183530bc2)) (q (w 0x24447178010803b 0x1b7c4518a67122a 0x3c00e80290bca 0x4001835311f6) (w 0x48c542400f800a 0x22b2008c8a70232 0xb449587ad13ba 0x19dc60f890d0022))))))) (q (q (q (q (q (q (w 0xe2473c8c651ade 0x1f8c71a841b06e2 0x8b41f8822b0dda 0x180401485ff065e) (w 0x1b400183530bca 0x4600080050c3e 0x3c46e813d119d 0x23ec39787af1bd2)) (q (w 0x23ec38480030072 0x37d4159839a803b 0x354c430877d0502 0x244c0f2833d0dba) (w 0x1cbc3ab89150aa6 0xb60a68a2510da 0xc47d8313003a 0x7600286f90e12))) (q (q (w 0x329c4f48e530569 0xc1a985e1003a 0x1ea200ec00f000a 0x4007801d066e) (w 0xe446e400f800a 0x2c9c46787090006 0x1cbc3d788fb0626 0xc4c016800f0596)) (q (w 0x1437c870911f6 0x22ec6f9401d8006 0xad427883411ca6 0x178400e8b3513d2) (w 0x94002800306a6 0x46008801d801e 0x74c1f48c651825 0x7430f80110dbe)))) (q (q (q (w 0x160008005001e 0xc4c48d8c5d0aa5 0x3e001800511f6 0xfa008c0191219) (w 0x761898de9164e 0x1f2c3d3816d0991 0xb041118113128e 0x1adc00e8d530eda)) (q (w 0x233c36886d301ca 0x154c48981e5123a 0x1cbc3d78973122a 0x1be44518a6710da) (w 0x23740a68a250626 0x3c001800511f6 0x29b43868d7a801f 0x24542a981e50072))) (q (q (w 0x23ec18988a314ce 0x1400f8003001e 0xa0a007c8fb0006 0xd4c488891d0092) (w 0xc002800f0bc2 0x50c09e826a803b 0x17841a98913119e 0x237400e800f0006)) (q (w 0x36540498346803b 0x18c4868d4f1a8e 0x21d42f0835301e6 0x53443687af155a) (w 0x275c6c388a314ce 0x1cbc3ab8d19046e 0x24541428bf9123a 0xc002891311f6))))) (q (q (q (q (w 0x243a00fc00f003a 0x23ec48a801f04ca 0x82200ec003003a 0x28d200fc01d11ba) (w 0x3654049826100c6 0x34645fc8d4f1a8e 0x7c1428d87046e 0x3c47d8913123a)) (q (w 0x1ebc4eb8aad10ea 0x534436872f0eae 0xb2c00288a314ce 0x3e00e8003122a) (w 0x1b2c7348b6702c5 0x2ab443a880b0626 0x1d5c1428d190f5e 0x1448e88fb0e5e))) (q (q (w 0x64411789e4803b 0x18c486874d1c56 0x1ebc43a854100ee 0xa1468c88a314ce) (w 0x202c64b872f0eae 0x3c00e8ea5155a 0x76002891d11f6 0xc4c56d876f00d1)) (q (w 0xc00283530036 0x3446788fb0002 0x14f40f18d348037 0x29dc1f785d30bd2) (w 0x7e3cd8a7114fe 0x139c1888ebf10ad 0x24345b2847f0952 0x7ac3b7814507de)))) (q (q (q (w 0xaec105885d058a 0x301c00d801f121e 0x233c48d801d1222 0x1d5c006800f11f6) (w 0x24543c887e10e5e 0xd4c00180050002 0x2dc3ca401d86be 0x18fc67282030e22)) (q (w 0x88c02780470ef2 0x39a40518b67146a 0x38e435680e714da 0x383c18986cb1096) (w 0x275c5568875001a 0x299c0a68a250f5e 0x24541428d191146 0xc397875706be))) (q (q (w 0x2444002891d11f6 0xb600e82cb1236 0x8bc4b682611591 0x9443bd403986ee) (w 0xee3b887750f02 0x1f3c09384110a19 0x196c6e486d50446 0x59c3ca87170cba)) (q (w 0xef42bc887f0202 0x1e443f98aad10ea 0xe439787571a32 0xac2d5403f850a) (w 0x1fcc39787af06f2 0x35043fa402b8f22 0x157c031842b0e9a 0x1e5448785650306)))))) (q (q (q (q (q (w 0xac101816b0e86 0xe401d803f117a 0x3c2f38911005a 0x299c4eb8aad10ea) (w 0x233c00e82cb1146 0xa1468c891b001a 0x1cbc3ab835f122a 0x1448e88fb0006)) (q (w 0x1dbc01588a8805b 0x6c00f890f0576 0x233c48d802d180e 0x3400788fb122a) (w 0x14000872f0eae 0xd7c00e82cb0006 0x6e66d8960801b 0x34341b88933021e))) (q (q (w 0x1ebc2f28d17045a 0x43c622401d8e5e 0xd4c48488dd0316 0x3447d8911003a) (w 0xc0008005001e 0x243446e81fa803b 0x2374013401d803a 0x7e00e88fb001e)) (q (w 0x7c0d188dd03f1 0x41a9801d004a 0x76006800f000a 0xc4c68b822d06cd) (w 0x26b200fc3530bca 0xa6471a850d06e2 0x8ac29a890d0dc6 0x25fc51682cd0a42)))) (q (q (q (w 0x187c1a9801d003e 0x1cbc3d7800f001a 0x447d87910fe6 0x153200ec003000a) (w 0x8bc11a8dc90e22 0x24444c082d10096 0x358c23f8e4505ce 0x35ec3fa8653167a)) (q (w 0xc5c14285d501ca 0x275c3ab8a67003a 0x2ab439788a31016 0xd4c47d8915123a) (w 0x3c00180050002 0x20c47d4001801a 0xe1433e8bd88007 0x1b7c6928c270a6e))) (q (q (w 0x44744005870e 0x32007cf5f001b 0x67c098401d87ba 0x7c4500801f801e) (w 0xda445e402786a2 0x9c47d88cf1a3e 0x9e00787910eaa 0xae00683dd06a1)) (q (w 0x3600683dd004d 0x347c487831b1229 0x9e00088fb119e 0x233c4888ebd03f9) (w 0xb2c48983f9001e 0x28045f6402d801a 0x34015802d0073 0x5642158c52805b))))) (q (q (q (q (w 0x1a6c4118c9f121e 0x9446789111a3e 0x17543d1403b91f6 0x3f201fcd2706de) (w 0x33ec17b822b00b6 0x28646d586750ce2 0x8b41228f4d04f6 0x3c448784c1007e)) (q (w 0x7b429783ef087e 0x26fc0078387004a 0xb2c0a68a2510e6 0xb400088e90a6e) (w 0x37dc03581e10056 0xea021c01f001a 0x3c00580430216 0x1e443aa88730fbe))) (q (q (w 0x243a01dc00d122e 0xfc07a84c109ae 0xe1c6fb802506de 0x4474812b0596) (w 0x31ec6d2403f83c2 0x8a433a82bd196e 0x17e417b80d30e0e 0x3d3413d8b811b56)) (q (w 0xfbc039803f045a 0xec00480ab0a5e 0x3c1c38df703da 0x5345128873137e) (w 0xb400088e90a6e 0x340f0801f0056 0xdbc1bf83308013 0x1c1268133006e)))) (q (q (q (w 0x1e00088e903da 0x179414282470c0d 0x1c2058009122a 0x9443989bf0a6e) (w 0x23ec6fb801f005a 0x3447481e1070e 0x1e007802b0002 0x8ac6e582950251)) (q (w 0x23145c08b0b1aae 0x23a40f681a10bbe 0x182450840098002 0x21247a6822d0c0a) (w 0x247441e883313ae 0xee47d8915050a 0x243c62580f10015 0xec70889ab0baa))) (q (q (w 0x447480250816 0x245448e88fb1bee 0x1d5c1d0403f801a 0x316c348815910a6) (w 0x24c4067894305ce 0x7b45898d0f0c12 0x37dc03988fb004a 0x4cc1b78307006e)) (q (w 0x23a412681e1070e 0x17dc01d40438002 0x175408a8d7b0e0e 0x23a40f0838711f6) (w 0x245c48a86550002 0x21c201dc00d123a 0xec58980430e06 0x195401f824d0266)))))))) (q (q (q (w 0x1cc0048915050a 0x247429b852f07de 0x23ec0078007000a 0x23a401281e11bee) (w 0xac48b802d0002 0x7c01c801f001a 0x1600e800d0056 0x12143e982431891)) (q (w 0x14a44868e190b76 0x25cc3ef87f302e2 0x21cc3c881cf126a 0x244468f89130e5e) (w 0x347c314400791f6 0xd4400780070ede 0x7943584007800a 0x11a448e84ed02ea))) (q (q (w 0x325c2f1857d090a 0x33a440089610fba 0x258c719865f10aa 0x4440ac817102be) (w 0x228c49a89a30216 0x1e4418281cf0376 0x347c48888fb000a 0x2600780071152)) (w 0x244c00488b51219 0x3c0038d1f1152 0x4c3510a42 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,9298140900129471987743),(2,1966266),(3,8486340030308771168287),(4,8486470650091463245855),(7,1523758),(8,16710811672),(9,517972787932028935),(10,8523219979613453418527),(12,16711868440),(13,9664471072),(14,1523871),(16,1058472920454586482),(17,36271907132028932963270696),(18,1761313),(19,579421831705627392782897635360),(20,76473745654668521614262319),(23,539798076791241865829599076383),(24,626472924033776341080682717217),(25,75264487721596370130542707),(26,11142482000992471924750),(30,9335174030110902853747),(32,1121525514932805786),(34,9335174026807401980018),(41,465521978768795551508016021619),(42,15101165592),(43,1058472920454709362),(44,1396214294466838550),(48,15033311264),(54,139104395567159),(56,75264524642080826546430097),(60,26297162157928485549760526),(64,1121528813467689120),(66,76473450479735142796632178),(67,5131991912145547659635698408038515),(70,126447528452127),(76,58830448975883),(77,1360118426701742121),(78,1612416774937829446),(83,981847946860093466),(85,711647365468045359),(89,11142198237931459846161),(92,1058472913676345383),(95,886458763679773548573985464342),(97,1058472921126355058),(99,41377110001514481368096927095084810271),(104,9335137998015349604466),(109,1121528814138876018),(110,16624574865262902214049809),(118,968390482211733654),(124,262474420308425731350280232983),(125,1121523315976618153),(132,1035946122064060530),(134,1121523862712033394),(151,1896135304252645398),(155,103367400792108542871396383),(160,1693422187489157224),(164,26296202859673312393682958),(166,420),(167,391843407305375775),(168,225331384349017657608155389958),(176,86871888511009),(178,75264524660127114853015706),(185,338961285132419011977912709070607423373343),(186,9335137998015013797935),(189,1288079523354763275),(190,27202970889757340920266758),(192,5132063720829809807805934358913071),(195,7140116319970370149884897962082314),(203,1693419988130259017),(204,1058466323049701515),(207,86871082655759),(216,72846451641938078321229871),(220,16624648679265192862998538),(222,8633846428353745231919),(223,819680972919529498),(227,4169401057654660653070),(231,25840670990362),(236,1288047087694594062),(238,1288046537603203086),(240,123155906756641),(242,128658296430691),(247,86871888822305),(248,16107962400),(250,896375582989850704623424028763),(252,123155906691105),(254,43985163116575),(268,916177787546131378791088799762),(273,222104838832168),(280,123709756219537),(281,13208413748962376736809),(298,284758549830683712087677796358),(300,19109822793423367188100046196108943382),(312,9150643533480057020530),(325,10552357313124948500494),(329,1085496717980688557),(336,9335137991967364071457),(357,704545),(359,797231703320035375),(369,57181517660198),(370,8486466092060910420042),(377,4132304886632550826000),(378,8523413684433464639535),(380,1013430325232271517),(386,86864572973078),(388,136904298446881),(395,623997044324487282064853745711),(396,17531416866987303042629638),(398,34456525915544702910005266),(400,119854485659670),(401,3579078208104461230103),(404,1017931725836279922),(420,71032952232041246001872943),(424,16644522142),(438,86871620321313),(445,391843406298734606),(448,9187564043223428407410),(523,886401642377635721902182293551),(527,1657386792259026961),(547,1053953923772194957),(550,1630361895557537869),(564,28110587807869520008265734),(565,25840670990358),(577,224307956056145),(620,120410953375858),(647,1540278906820018198),(649,963870386419859479),(665,7748177509188844838934),(681,1053968764427460658),(707,9335137998015349612658),(722,981886983817388059),(730,1085454381278830623),(731,8892371075658583056529),(732,4243233078744013266991),(736,1540278906819698713),(737,309521583406466636955506712602),(738,17594266599438),(739,68727597850680),(751,129208120270962),(753,15436898419),(754,15705333875),(779,1121528813467205789),(789,9298276037814301646908),(807,1540278906819895327),(841,1657386792527724592),(842,1657386792259289136),(852,9335169526511544524915),(854,544998782669348889),(858,4612203994514123972650),(867,124258908258418),(880,5111783787106199814651092227203186),(882,10994750418568285085706),(894,1693419988130267192),(895,206716307144760),(896,206716307046456),(906,1711436585663037500),(910,5839142934),(918,1085491219952566425),(919,432),(924,986399382491603083),(929,563016480385097808),(930,213308745809960),(932,222652312666118),(933,224851335921670),(936,3449143),(937,3481969),(938,3514655),(944,85215305531423),(948,86743637538542289527496718),(951,132506251927705),(959,216059672625224),(960,3187043),(968,428),(969,111230030490288337657135151),(970,66526963794000),(974,34155991687194967395319822),(981,1400660170740457503),(983,3547447),(984,1035927980456927274),(989,72845344589573134576918664),(1001,224306009833544),(1007,3481935),(1008,3514703),(1009,136904768463029),(1015,3449175),(1017,3514711),(1018,58830449360938),(1020,563012083009724464),(1022,139103321661585),(1028,47833453879327),(1032,9187564045424129581225),(1040,9335174029561348718773),(1041,1288055334031802390),(1042,3481959),(1050,9335137993614417010803),(1051,8670960626971792859293),(1053,183632065593358),(1066,3416435),(1071,1531950),(1078,3449191),(1081,424),(1083,563016481593065532),(1105,416),(1113,307043890308155370335036063782),(1115,123155503128607),(1121,17044175241230),(1141,69519949954279140380377110),(1155,1121528813870399702),(1167,9298240006267967348906),(1174,1121520566727778418),(1175,369),(1186,1085494517749325969),(1191,11142342353119804121105),(1194,3449209),(1198,1693419988130340967),(1200,6510215200),(1202,1697887849535553558),(1205,517972787932479526),(1209,3547423),(1211,11142297321521979711530),(1217,842271545871089778),(1220,247723820176367641),(1223,9335065914028267380889),(1231,851248505401106459),(1233,3514721),(1246,14430077081),(1247,3481903),(1258,463901001410535438),(1259,3547439),(1265,1080943082385825830),(1273,16175046832),(1280,136904298438801),(1281,2941271),(1284,1540350933690376214),(1285,13208413754460270542886),(1286,8633787858466026315806),(1298,3449203),(1301,1139531115805499549),(1306,1918659564040838266886),(1307,32340684347767820887670790),(1308,9298275992726473170974),(1310,10552222205137134026783),(1313,13208332681418425950255),(1317,1139543212648317098),(1324,1017933926604423282),(1325,3481963),(1331,3416427),(1341,9298276030116244635762),(1354,1139539913039519898),(1366,413),(1367,109412398879118454434881627),(1374,13356005721448725102666),(1376,27506272503542194532073478),(1378,15101165721),(1380,26391433527334),(1384,12987070831177098764368),(1387,9187564045424129376432),(1388,1657386792527921249),(1389,136351656902713),(1406,31435871780642546117820438),(1408,750222797004494799655755923462),(1410,124259109585010),(1411,1053968764359983142),(1438,1121528814205984976),(1441,1288055334098952214),(1456,113652309244507547402813512),(1479,409845160357371918),(1486,8670983144970533838963),(1495,132503232192657),(1497,114852565094406983399596124),(1505,9335169526510537777267),(1518,1085496717980950733),(1524,67707963312575267686416417),(1526,1121520012877856801),(1532,463901001343385614),(1536,1085481871217631337),(1541,930968390707639553604031447112),(1543,121510733349021),(1546,1058466323184050376),(1547,1085496718383489169),(1551,16711868620),(1555,16711778457),(1556,1121528814138884321),(1577,8080637785666051260531),(1591,13651153627726985224245),(1595,10551929453568162258958),(1602,9187537018878160076914),(1612,9335169523759611019379),(1615,1504264404458881038),(1618,139104597410001),(1629,9150638968851158327395),(1633,1824007878944710662),(1640,1121528813870358728),(1650,11142887295272188502030),(1652,986406526230118514),(1657,1017933926738837618),(1658,76473708689116178658041971),(1673,13577884581334025592879),(1674,1139547609687883890),(1679,10603585551),(1680,164378196393990),(1681,1035914781552861214),(1686,15436791879),(1687,1058473471284396146),(1701,8634112154473641828406),(1709,13577348635934797389872),(1711,1085466478122467473),(1713,1121528814205984944),(1717,1139527816330846322),(1721,132505379938449),(1722,990912328639144093),(1723,1139531664151781490),(1725,13355929156955920621615),(1740,14905478146905801613352),(1743,8892344068353730928655),(1745,83566574952471),(1749,129206643695786),(1766,9298240006267967209642),(1773,9150404784419448447030),(1779,9298280537012527595635),(1785,76473745587107379573063794),(1786,517973337956999210),(1787,123155906789409),(1790,12322888959833321889823),(1791,11437373169657520111647),(1793,1008893184392421391),(1796,108207494967663784778072111),(1797,131951059410991),(1804,1504258906229702670),(1813,1842038771873669164),(1823,1085496717511073962),(1828,1751930493697449994),(1834,1121528813467697312),(1842,891425031574052344718489354278),(1850,8195009592078595304595239553302568),(1853,1823983689688825871),(1868,1010267275345448851108805279782),(1881,819741997224288271),(1886,16106922065),(1903,297137952068374072137322389544),(1923,108203104088588605979025455),(1936,1058470170803527819),(1967,1499182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x363c887551479 0x24486800f000e 0xf400d4007919e 0xd440038911000a) (w 0x5940c3890c8013 0x5c43aa89a3122a 0x1e4400a800302b2 0x44748005039e)) (q (w 0x244468f8009123a 0xd44003800f11f6 0x1406d80268007 0x31c0b940098bce) (w 0x3c47489110012 0xd4400280010006 0xd442908003800e 0x1c006890c800f))) (q (q (w 0xc1a8800f0a6a 0xbc4874003919e 0x17ba003c9110596 0x175c6bd82e71802) (w 0x23ec002891519ca 0xd445ee8c268013 0x5d448e8007000a 0xfe470c847f0012)) (q (w 0x1f842f181e11226 0x20944518a670f22 0xb2c39789d710e6 0x3c0028003012a) (w 0x15942d280a6800f 0x1c72a8a010102 0x7b41a880050b6a 0x1e46780030596)))) (q (q (q (w 0x1f8c08280730391 0x14dc6f38cd1184e 0x7b40f08df7070e 0x187c000800311d2) (w 0xd440028007007a 0x9448385e51852 0x1c1a8861f0006 0x16d44674007800a)) (q (w 0x27460b4009800a 0x362508811190a 0x34c39c80370155 0x10cc173890f0f76) (w 0x10ac006891519ca 0x20947af80951bfa 0x1cbc43989d70fbe 0x23ec165891307f2))) (q (q (w 0x309c250807307d2 0x7b40b0861703c2 0x14003800111d2 0x361a880030012) (w 0xe0403885b70455 0x3c00688ce801f 0x1c0b0861703c2 0xc0f688e90012)) (q (w 0x74002800106a2 0x2001c3910003 0x260c0004005878a 0x260c68000800f) (w 0x2006c3b10001 0xc146400f8796 0x6e1ea8000802b 0x200ec85f0001))))) (q (q (q (q (w 0xeb4000401f87b2 0xae1d78000804f 0x2016c3a50001 0x664000402f9aea) (w 0xe6001817c806f 0xc7201dcf210001 0xa4c000403f8006 0x11e17c80008087)) (q (w 0xc62024c3290001 0xc37240518006 0x17641b800080b7 0x202fc98f0001) (w 0x14c00040639456 0xe00180f88003 0x3840718d4b0d6d 0x376c35840538236))) (q (q (w 0x24f2032cd4b11f2 0xa2c48640679976 0x23a2034c7910eaa 0x11c0b0406b811a) (w 0x1ec400e406f83da 0x233c03c88e880e7 0x1d64868d1f1a5a 0x1ca03bc125025d)) (q (w 0xc0ec407384f6 0x347c48988e90007 0x1d544678637060a 0x1ee00e80798f22) (w 0x347c001c0030b89 0x23a420b891480fb 0x21cc41289131236 0x1fe00e807b122e)))) (q (q (q (w 0xd8c17186ab12b9 0x246c09282370c16 0x2ab443488cf1226 0xb2c00e814d0ea2) (w 0x282a041c91711d2 0x244c48d82371a5a 0x23a448b8873104a 0x1fe00e807f004a)) (q (w 0x42045c5291219 0x22cc12c8113024a 0x24547048b070c1e 0x244c474823700f6) (w 0x2094384807f119e 0x4648b801d10e6 0x1d5431b807d1225 0x86203ec8e90f22))) (q (q (w 0x1d2c557830b0fd6 0x14c0908125146e 0x1ad4307828704b2 0x245470481e5046e) (w 0x21cc4128913123a 0x215453388e9011b 0x245c03c88cf1146 0xb2a008c01d0022)) (q (w 0x244c3c887f3026e 0x37dc0078087121e 0xc240f681e1004a 0x2464748079919e) (w 0x2b2404d8e7b1b31 0x8dc43989bf17f2 0x9ec48f800c8127 0xc1c18a830b0126)))))) (q (q (q (q (q (w 0x244c11b8dff06c6 0x4940a687510bc6 0x233c00e88e90596 0xffc12a400d922e) (w 0x1ad44b5860f06c6 0x247448a8e09046e 0x74049c1251226 0x21cc41288e90596)) (q (w 0x25aa04bc14d0ea2 0x235c46c82371a46 0x74048800d012e 0x4448b88e90596) (w 0x3c043400d80fe 0xc246fb81e10023 0x326203fc02503da 0x178c525866b005a))) (q (q (w 0x1b3c2a94087801a 0x14c0908a370616 0x184c4b588b304b2 0x23a448a8e09046e) (w 0x209446789131236 0x2460a68a2510e6 0x21e00e8709010e 0x20aa04bc0731495)) (q (w 0x9641438e651c92 0x290c11588b304ae 0x24540f2823700da 0x1a1c467891311d2) (w 0x26e43988250e12 0x494045c08b1161 0x26a04ec46b1312 0x7404386f9012e)))) (q (q (q (w 0xa043c00d0bc6 0x1d5431b801d012a 0x25400e40978f22 0x1e443aa80028137) (w 0xc2c1ba835c8007 0x1d241198222813f 0x484143827f0bae 0x17145fc800300a6)) (q (w 0x27c5128873104a 0x2540a68751046e 0x1d2c74c40a1803a 0x14c0908261050e) (w 0x28942e289d517f2 0x209411b85f1029a 0x250404a80a390e6 0x7434380a100ce))) (q (q (w 0x2861ac85c680cf 0x28dc1bb82610df9 0x28404f82d505ae 0x17140298121014b) (w 0x21cc4df8aad10d2 0x24dc0a68a250ea2 0x24f449f80950d96 0x28d2029c01d00ce)) (q (w 0x1fd4009865d0096 0x28da009cbf91bea 0x27c18a801307fa 0x8dc1198a430d66) (w 0x237c46c88e1141a 0x209402988d71472 0x534512875110e6 0x115c2344013803a))))) (q (q (q (q (w 0x14419a88770e2a 0x5c4b5404b81d2 0x76404c804b0472 0x21d43c887550b8a) (w 0x65c0a68a250d66 0x23cc7598aad10d2 0x23e46a588f71bb6 0x4c47888cb00ca)) (q (w 0x7403d814d144a 0x27200bc087001a 0x12e00b801d012e 0x2b5c328847f1075) (w 0x27545fc82e704f6 0x2584701405191ae 0x2ebc56b847f1b3e 0x1e443f08051033e))) (q (q (w 0x178c00680170096 0x175c051404b803a 0x1a1c028c0950006 0x19600e86f900a7) (w 0x171463b81130115 0x25403287910eaa 0x9fc0114065803a 0x8e4ea8bf904c2)) (q (w 0x194c35384a1183d 0x2ebc23a890d0c76 0x31bc011819f1a46 0x3c1c52186090826) (w 0x235c46c88e1141a 0x209452d8a2500ca 0x740258873029a 0x5c37c80870d0e)))) (q (q (q (w 0xbca00bc8e9001a 0x27545fc825f0552 0x25434385b5015a 0xd841b1830b0047) (w 0xb2c4748125046e 0x244c00e814d0ea2 0x2362006c017001a 0x3446740178b72)) (q (w 0x12e1148dcc801b 0x1c2400288210121 0x289452d808c80cb 0x19448b8873029a) (w 0x7403d88e9119e 0x26fc1694065801a 0x348400a406790e6 0x8bc0dc4015809a))) (q (q (w 0xb542e2827f050e 0x13643989bf00ce 0x4c37c8053119d 0x74489807b00ca) (w 0x1be402888ce8027 0x1c240488687003a 0x1ec03289130026 0x37fa009c8e9003a)) (q (w 0x8dc0a687510046 0xb2c199801d1226 0x233c006801311d2 0x178c039804a8047) (w 0x4a025c023001a 0x23a403c80230106 0x24a025c0130096 0x5343a88873104a))))))) (q (q (q (q (q (q (w 0x12c00988e90596 0x8c48b8017003a 0x7402589130596 0x20a00bc01311d2) (w 0x12c00b80051042 0x1600680130046 0x143a006c01d0ec2 0x344674013817e)) (q (w 0x5e3fe8060801b 0x382c08988a9122e 0x275c16a85c5003a 0x1bfa011c01d0e5e) (w 0x134294891b0d9e 0x4944868aad10d2 0x12e2e281131152 0x245c02580171c15))) (q (q (w 0xd6400e81131152 0x5e48a85c50046 0x171416a83590095 0x2f0a011c72f13ae) (w 0x8c17389bd13e6 0x179400e80291152 0x4944868113002e 0x3404d89150b8a)) (q (w 0x60200bc8e9119e 0x2e3c0e788bd133e 0x1c2400e86a9121e 0x25400b88cf001a) (w 0x36aa011c8cf003a 0x20d421083ef005a 0xf465282cf0dd6 0x8c0148d63167a)))) (q (q (q (w 0x5c00e806d0cd6 0x2a544de4023801a 0x39d418587448053 0x120a016c2ed05d6) (w 0xd6c34986b7097a 0xb403382d500b6 0x1d2c40d878f0bb2 0x243c0bd8cc31c92)) (q (w 0x28940ac88a90052 0x275c4b9811b0242 0x5340e789891092 0x74556872f0b8a) (w 0x245c46786370bce 0x3400b891b0046 0x8e1bd890c802f 0x233c04a88cf002e))) (q (q (w 0x262400c4017803a 0x233c00cc023003a 0x233c00e8095002e 0x11ac00e401791d2) (w 0xb5c15480148047 0x48405089d705aa 0x73c182872f01be 0x18dc00e891b123a)) (q (w 0x309a00ac0170032 0x544674029982e 0x56467801d012a 0x6600e80950031) (w 0x41407f81bd0001 0x22f410981c3038a 0x2ecc1d985650356 0x245c4548d130c56))))) (q (q (q (q (w 0x24740ac891b122a 0x2ab443a88490003 0x1d540ec85c50226 0x6404a801d0f22) (w 0x6600a801d002e 0x246c48a86cb0149 0x275c55688690f5e 0x2474090811b0e5e)) (q (w 0x17942e2801d062e 0x5c0068019012a 0x23a44678015003a 0x50448e400d8036) (w 0x246fb40159236 0xe200bc30900fe 0x13c1fd8c5301b2 0x122c64f81fd0856))) (q (q (w 0x946fb8911034a 0x660ac85410596 0x1e440ac87e10082 0xb2c092801d1186) (w 0x7468f8321001a 0x245c00682cb024a 0x24008402d91d2 0x33d402381ee8023)) (q (w 0x208a01cc00d03da 0x1d5468f89170032 0x49400cc7910fc2 0x7400682cb11d2) (w 0x246c3568054807b 0xf45ce800d0596 0xb400688e9004a 0xb403b814c805b)))) (q (q (q (w 0x3416588e9004a 0x37dc00881e0805b 0x3401281ed0072 0x640198bec8023) (w 0x49400e800d03da 0x6600682cb11d2 0x4441186ad0001 0x1d5447481251236)) (q (w 0x2ab443a88490f22 0x6400e800d0596 0x945044001805a 0x1e443f988e9024a) (w 0x400680198596 0x3400b80108003 0x22dc01485e48023 0x7b430f8081120e))) (q (q (w 0x5e00685b5004a 0x15943bf84810f29 0x12e430c855d105a 0x542098377096a) (w 0x244440485c70c9e 0x246c35688a90e5a 0x1fcc4348159002e 0x24743c88aad1186)) (q (w 0x7b400e8d1f0022 0x179c00682cb024a 0x23a400080190d0e 0x6fc0064001801a) (w 0x40028159003a 0x4a000c8cf0036 0x7c000400587f2 0x42c380d08003)))))) (q (q (q (q (q (w 0x32143128c14801b 0x38fa008c0fb0692 0x136467480ed0056 0x233c08980228027) (w 0x560f088a911d2 0x5e4748da30045 0x14cc3f984b50b81 0x246c00088a90f22)) (q (w 0xdb42898a0115b6 0x94165816111d2 0x233c00a8001002e 0x7200ac01f0036) (w 0x14a400a4005800a 0x6c00e892d0022 0x1a008c0010bbe 0x13646798021006e))) (q (q (w 0x2c12003c0010bbe 0xfba00bca59004e 0x5c00e8bdd0362 0x17200bc0010bbe) (w 0x147400940198b1a 0x42401b800b026a 0x4e00a800109b2 0x36a001cd1f0005)) (q (w 0xc48940238002 0x7c4011800391d2 0x9e467801d0c6e 0x34bc11687ab06c5) (w 0x10ac11583070c46 0x145401d82710d8e 0x42c17a800b07e2 0x7402b80210092)))) (q (q (q (w 0x2e00085df0086 0x74005814f1219 0x2e474802703e2 0xe31b80030039) (w 0x2e00d88cf0016 0xc00080110185 0x2e420f40038016 0x744498e0b006a)) (q (w 0x5411889170002 0x2d0c3b58753137e 0x7447481251a3e 0x2c00b8007121a) (w 0x182c11889e2800f 0x244c11b8015122e 0xfa008c01d11d2 0x1da41ba82e901d2))) (q (q (w 0x31dc0a488eb01ba 0x243403a8893024a 0x347c00880130462 0x246c00580150002) (w 0x1c48982370006 0x1f2001c01d11d2 0x2c00080030186 0xe00d88cf003a)) (q (w 0x1e00a80010089 0x3468f81c7122d 0x244400182cb003a 0x10ac75e82e48017) (w 0xbc0318085096a 0x24440fc80250b1e 0xc00081610596 0x464b28700801b))))) (q (q (q (q (w 0xfc4b9816f03b9 0x17742f88afd1052 0xdd41bb8e2b103a 0x302c275864e8027) (w 0x1e5c4aa87ef12ba 0x1e7416a84970922 0x44000801305d6 0x49400e82370c16)) (q (w 0x17c4501864e8027 0x207473d85dd0986 0xddc0008e2b0446 0x7411b801106ea) (w 0x2c044bb4011824a 0x356c34a82ad08aa 0x22400882eb125e 0x4943058013011e))) (q (q (w 0xa843934011803a 0x4448740138cd6 0x24440058913001a 0x246c38482cb0c6e) (w 0x3c0098917000e 0x23a4001800102c2 0x347c0e34007919e 0x7448b89110596)) (q (w 0x36001800b91d2 0xfec0a840118046 0x202438e8481090a 0xb2c09285c30e86) (w 0x3400b8013921e 0x247447480111236 0x1e4888003000e 0x233c003806b0005)))) (q (q (q (w 0x1c00c8ac4800f 0xc0b080150036 0x30c035400d8002 0x400d8007001a) (w 0x2432001c8cf0006 0x1e085812519d2 0x1b8410980711abd 0x54000861f021a)) (q (w 0x3c2c78d14801b 0x243c19183048023 0x666b98944802f 0x42358761000d) (w 0x2442003c8e9003a 0x23a4003801d002e 0x37ca003c01b119e 0x3c6b580310bc2))) (q (q (w 0x9400a80010022 0x2b441308ede8023 0x2b643fc8c9f03fa 0x24441658d1f1d7a) (w 0x195455688491016 0x7e448a800d122e 0x21cc3ef891d0df2 0x23a400081610022)) (q (w 0x36001801d000e 0x49400680051225 0x53443687ef0ea2 0x233c00382cb11d2) (w 0x18c2238be8800b 0x7e4001800f0b1e 0x400381610012 0x1f4c36a8b60801b)))))))) (q (q (q (q (w 0x113413f8e2b1062 0x29ec2ea87f5157a 0x400e85e70a66 0x162008caad10d2) (w 0x178448986c7046e 0x1e542078011002f 0x15942c48c0f0856 0x193c25a802f0ac6)) (q (w 0x1448d89151222 0x1d444518a67024a 0xc00e814d0fde 0x58400482cb11d2) (w 0x1c006891d0002 0x2e00580068013 0x35dc6b580190455 0x7e4005806d0542))) (q (q (w 0x1c0b0800f11d2 0x193c25a80170002 0x5343f78751024a 0xb2c4748003003a) (w 0x4a005c001000e 0x2444005891d0012 0x1c47480051236 0x52002c01b119e)) (q (w 0x1a2003c0050a46 0x233c00e80071a3e 0x14000806f000f 0x1dc43c081f48013) (w 0x4fc00080ad040a 0x24742f381a50b7e 0x1dbc48b81ed00be 0x2b0438e400b802a)))) (q (q (w 0x126424a8287046a 0x224c3c9894f0166 0x247448789170016 0x21244518a67122a) (w 0x2443989bf155a 0xc0f6805f024a 0x5843b788e90596 0x1400a8001000e)) (w 0x233c003806b003a 0x1f0036 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h39 h55 h59 h61 h95 h96 h97 h108
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3742,(R u1 Z9 1),(R u1 Z9 1)⟩,Z795,(R Z1770 u33 33),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z306,Z3882,Z306,Z306⟩,Z1032,(R u39 Z2013 39),(R Z2802 u114 114)⟩,⟨⟨Z491,Z4059,Z491,Z491⟩,Z1227,(R u98 Z2161 98),(R (R Z3096 u44 44) u59 59)⟩,⟨Z646,Z1424,Z2357,Z3493⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3786,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z891 18),(R u108 (R u98 Z1836 98) 108),Z2679⟩,⟨⟨Z340,Z3918,Z340,Z340⟩,(R Z1072 u81 81),Z2053,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z529,Z4124,Z529,Z529⟩,Z1268,(R u108 Z2255 108),(R (R Z3224 u125 125) u128 128)⟩,⟨Z669,(R (R Z1473 u31 31) u61 61),Z2377,Z3553⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3813,(R Z191 u66 66),(R Z191 u66 66)⟩,Z950,Z1898,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z387,Z3952,Z387,Z387⟩,(R u82 Z1115 82),Z2076,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z571,Z4160,Z571,Z571⟩,(R u82 Z1316 82),Z2276,Z3319⟩,⟨Z719,(R Z1526 u32 32),Z2449,Z3598⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3847,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z983 18),(R u98 Z1942 98),Z2768⟩,⟨⟨(R u1 Z420 1),Z3980,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u95 Z1166 95),(R Z2112 u97 97),Z2994⟩,⟨Z622,(R (R Z1366 u31 31) u59 59),(R Z2327 u125 125),Z3439⟩,⟨Z752,(R (R u95 Z1600 95) u96 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,Z805,(R (R Z1793 u97 97) u103 103),Z2647⟩,⟨⟨Z314,Z3886,Z314,Z314⟩,Z1043,(R u39 Z2018 39),Z2872⟩,⟨⟨(R Z509 u66 66),Z4063,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1236,(R (R Z2191 u44 44) u59 59),Z3177⟩,⟨Z652,Z1436,Z2362,Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3792,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z910 82),(R u98 Z1841 98),Z2683⟩,⟨⟨(R Z351 u103 103),(R (R Z3925 u32 32) u96 96),(R Z351 u103 103),(R Z351 u103 103)⟩,(R u18 Z1077 18),Z2057,Z2912⟩,⟨⟨Z539,Z4131,Z539,Z539⟩,Z1280,(R u108 Z2259 108),(R Z3228 u125 125)⟩,⟨Z675,Z1478,Z2381,Z3575⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3826,(R u1 Z206 1),(R u1 Z206 1)⟩,Z961,(R (R Z1904 u97 97) u103 103),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z395,Z3960,Z395,Z395⟩,Z1126,(R Z2086 u33 33),Z2965⟩,⟨Z593,(R u82 Z1325 82),(R Z2297 u61 61),Z3325⟩,⟨Z723,Z1535,Z2459,Z3632⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3858,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z999 82),(R u98 Z1949 98),(R Z2779 u50 50)⟩,⟨⟨(R u1 Z426 1),(R (R Z4035 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1185,(R u34 Z2122 34),Z3001⟩,⟨Z627,(R u95 Z1379 95),Z2331,Z3463⟩,⟨(R u95 Z764 95),(R u98 Z1735 98),Z2597,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3762,(R u1 Z100 1),(R u1 Z100 1)⟩,Z812,(R u34 Z1800 34),Z2655⟩,⟨⟨(R u39 Z318 39),Z3902,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1057,Z2025,(R Z2881 u55 55)⟩,⟨⟨Z517,(R (R Z4070 u32 32) u96 96),Z517,Z517⟩,Z1247,(R u108 Z2198 108),Z3197⟩,⟨Z657,Z1447,Z2367,Z3531⟩⟩,⟨⟨⟨Z139,Z3800,Z139,Z139⟩,Z924,Z1860,(R Z2696 u114 114)⟩,⟨⟨Z361,Z3934,Z361,Z361⟩,(R u18 Z1089 18),(R Z2061 u103 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z545,Z4137,Z545,Z545⟩,(R Z1286 u81 81),(R u108 Z2266 108),(R u63 Z3265 63)⟩,⟨Z700,(R Z1498 u125 125),(R u63 Z2392 63),Z3582⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3831,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z965 u81 81),(R u34 Z1911 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z402,Z3970,Z402,Z402⟩,(R (R Z1151 u31 31) u55 55),Z2093,Z2971⟩,⟨(R u108 Z606 108),(R u82 Z1334 82),Z2307,Z3333⟩,⟨Z729,(R Z1547 u96 96),(R u108 Z2479 108),Z3639⟩⟩,⟨⟨⟨Z287,Z3866,Z287,Z287⟩,(R u82 Z1009 82),(R u39 Z1962 39),Z2787⟩,⟨⟨(R u65 Z443 65),Z4044,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1203 u32 32),(R u108 (R u98 Z2145 98) 108),(R Z3013 u114 114)⟩,⟨Z632,Z1394,Z2339,Z3469⟩,⟨Z779,Z1746,(R (R Z2616 u55 55) u59 59),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3769,(R u1 Z104 1),(R u1 Z104 1)⟩,Z821,(R u98 Z1826 98),(R Z2670 u50 50)⟩,⟨⟨Z329,Z3913,Z329,Z329⟩,Z1064,Z2030,Z2898⟩,⟨⟨Z522,(R (R Z4076 u32 32) u96 96),Z522,Z522⟩,(R Z1256 u17 17),(R u108 Z2250 108),(R Z3201 u61 61)⟩,⟨Z664,Z1464,Z2371,Z3540⟩⟩,⟨⟨⟨Z173,Z3806,Z173,Z173⟩,Z936,(R Z1877 u33 33),Z2710⟩,⟨⟨Z374,Z3940,Z374,Z374⟩,(R u82 Z1107 82),Z2067,Z2946⟩,⟨⟨Z551,Z4154,Z551,Z551⟩,(R u18 Z1297 18),(R u108 Z2270 108),(R u63 Z3270 63)⟩,⟨Z707,Z1508,(R u63 (R u39 Z2399 39) 63),Z3593⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3840,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z971 18),(R u98 Z1932 98),Z2757⟩,⟨⟨Z406,Z3976,Z406,Z406⟩,Z1156,Z2102,(R Z2989 u50 50)⟩,⟨Z618,Z1349,(R (R Z2323 u111 111) u125 125),Z3341⟩,⟨(R Z748 u31 31),(R u127 (R u95 Z1595 95) 127),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3680⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3875,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1021,(R (R u39 Z1982 39) u55 55),Z2794⟩,⟨⟨(R u65 Z452 65),Z4049,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1214,(R u108 (R u98 Z2154 98) 108),Z3071⟩,⟨Z638,Z1404,Z2345,Z3473⟩,⟨Z786,(R u39 Z1763 39),Z2624,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3745,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z798 u32 32),Z1780,(R Z2644 u123 123)⟩,⟨⟨Z308,Z3883,Z308,Z308⟩,Z1037,(R u39 Z2014 39),(R Z2804 u114 114)⟩,⟨⟨Z492,Z4060,Z492,Z492⟩,(R Z1229 u96 96),(R u98 Z2163 98),(R u108 Z3111 108)⟩,⟨Z648,Z1428,Z2358,Z3495⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3787,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1837 98),Z2680⟩,⟨⟨Z343,Z3919,Z343,Z343⟩,(R Z1074 u81 81),Z2054,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z530,Z4127,Z530,Z530⟩,Z1271,(R u108 Z2256 108),(R (R Z3225 u125 125) u128 128)⟩,⟨Z670,(R u95 Z1474 95),Z2378,Z3559⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3816,(R Z193 u66 66),(R Z193 u66 66)⟩,Z951,(R (R Z1899 u97 97) u103 103),Z2732⟩,⟨⟨Z391,Z3955,Z391,Z391⟩,(R u82 Z1119 82),Z2077,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z587 u44 44),Z4161,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u82 Z1319 82),Z2281,Z3321⟩,⟨Z720,Z1532,Z2450,Z3603⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3848,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z985 18),(R u98 Z1943 98),Z2773⟩,⟨⟨(R u1 Z421 1),(R (R Z4019 u32 32) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u95 Z1169 95),(R Z2114 u97 97),Z2995⟩,⟨Z624,(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3445⟩,⟨(R u95 Z753 95),(R u34 Z1719 34),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3688⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3758,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z807,(R (R Z1794 u97 97) u103 103),Z2652⟩,⟨⟨(R u39 Z315 39),Z3895,(R u39 Z315 39),(R u39 Z315 39)⟩,(R Z1044 u17 17),(R u39 Z2019 39),Z2873⟩,⟨⟨Z512,Z4064,Z512,Z512⟩,Z1239,(R (R Z2193 u44 44) u59 59),Z3194⟩,⟨Z653,Z1440,Z2363,Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1852,Z2690⟩,⟨⟨(R Z352 u103 103),Z3929,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u18 Z1081 18),(R Z2058 u103 103),Z2921⟩,⟨⟨Z541,Z4132,Z541,Z541⟩,(R Z1282 u81 81),(R u108 Z2261 108),(R Z3229 u128 128)⟩,⟨Z681,(R u95 Z1484 95),(R u63 Z2385 63),Z3577⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3827,(R u1 Z207 1),(R u1 Z207 1)⟩,Z962,Z1905,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z399,Z3964,Z399,Z399⟩,Z1129,(R Z2088 u33 33),Z2966⟩,⟨(R u108 Z595 108),(R u82 Z1329 82),(R Z2299 u61 61),Z3327⟩,⟨Z724,Z1536,(R Z2460 u44 44),Z3633⟩⟩,⟨⟨⟨Z275,Z3860,Z275,Z275⟩,(R u82 Z1000 82),(R u98 Z1950 98),Z2781⟩,⟨⟨(R u65 Z437 65),Z4039,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1186,(R u34 Z2125 34),Z3003⟩,⟨Z628,Z1381,Z2332,Z3464⟩,⟨(R Z772 u111 111),(R u98 Z1736 98),Z2598,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3763,(R u1 Z101 1),(R u1 Z101 1)⟩,Z814,(R u34 Z1802 34),Z2656⟩,⟨⟨(R u39 Z319 39),(R (R Z3903 u32 32) u96 96),(R u39 Z319 39),(R u39 Z319 39)⟩,Z1058,Z2026,(R Z2883 u55 55)⟩,⟨⟨Z518,(R (R Z4073 u32 32) u96 96),Z518,Z518⟩,Z1248,(R u108 Z2200 108),(R Z3198 u61 61)⟩,⟨Z658,Z1452,Z2368,Z3536⟩⟩,⟨⟨⟨Z146,Z3801,Z146,Z146⟩,Z926,(R u39 Z1866 39),(R Z2697 u114 114)⟩,⟨⟨Z362,Z3936,Z362,Z362⟩,(R u18 Z1094 18),(R Z2062 u103 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z546,Z4139,Z546,Z546⟩,Z1288,(R u108 Z2267 108),(R u63 Z3266 63)⟩,⟨Z701,Z1500,(R u63 Z2394 63),Z3585⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3832,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z966 u81 81),(R u34 Z1916 34),Z2753⟩,⟨⟨Z403,Z3971,Z403,Z403⟩,(R (R Z1153 u31 31) u55 55),Z2094,Z2972⟩,⟨(R u108 Z607 108),Z1341,Z2309,Z3335⟩,⟨Z735,(R Z1548 u96 96),(R (R Z2485 u111 111) u128 128),Z3641⟩⟩,⟨⟨⟨Z288,Z3868,Z288,Z288⟩,(R u82 Z1010 82),(R u39 Z1965 39),Z2788⟩,⟨⟨(R u65 Z446 65),Z4045,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1208 u32 32),(R u98 Z2148 98),(R Z3015 u114 114)⟩,⟨Z633,Z1397,Z2341,Z3470⟩,⟨Z781,(R u39 Z1751 39),(R (R Z2619 u55 55) u59 59),Z3722⟩⟩⟩,⟨⟨⟨⟨Z113,Z3773,Z113,Z113⟩,(R Z824 u96 96),(R u108 (R u98 Z1827 98) 108),(R Z2671 u50 50)⟩,⟨⟨Z331,Z3914,Z331,Z331⟩,Z1065,Z2031,Z2901⟩,⟨⟨Z524,(R (R Z4077 u32 32) u96 96),Z524,Z524⟩,(R Z1259 u17 17),(R u108 Z2252 108),Z3220⟩,⟨Z665,(R (R Z1469 u31 31) u61 61),Z2374,Z3542⟩⟩,⟨⟨⟨Z175,Z3808,Z175,Z175⟩,Z937,Z1886,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z375,Z3945,Z375,Z375⟩,(R u82 Z1109 82),Z2068,Z2947⟩,⟨⟨Z556,Z4155,Z556,Z556⟩,(R u18 Z1299 18),(R u108 Z2271 108),(R u63 Z3272 63)⟩,⟨Z712,Z1509,(R u63 Z2401 63),Z3594⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3841,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z972 18),(R u98 Z1936 98),Z2761⟩,⟨⟨(R u1 Z411 1),Z3977,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u95 Z1157 95),Z2103,(R Z2990 u50 50)⟩,⟨Z619,Z1355,(R Z2324 u111 111),Z3349⟩,⟨(R Z749 u31 31),(R u127 (R u95 Z1597 95) 127),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3682⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3877,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1023,(R (R u39 Z1983 39) u55 55),Z2795⟩,⟨⟨Z455,(R (R Z4050 u32 32) u96 96),Z455,Z455⟩,Z1215,(R u108 (R u98 Z2157 98) 108),(R (R Z3092 u44 44) u59 59)⟩,⟨Z639,(R Z1415 u32 32),Z2351,Z3488⟩,⟨Z788,(R u39 Z1764 39),Z2630,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3747,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z803 u32 32),Z1781,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u39 Z309 39),Z3884,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1038,(R u39 Z2016 39),(R Z2805 u114 114)⟩,⟨⟨Z497,Z4061,Z497,Z497⟩,(R Z1230 u96 96),Z2170,(R u108 Z3113 108)⟩,⟨Z650,Z1429,Z2359,Z3496⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3789,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z906 82),(R u108 (R u98 Z1839 98) 108),Z2681⟩,⟨⟨(R Z349 u103 103),Z3923,(R Z349 u103 103),(R Z349 u103 103)⟩,(R Z1075 u81 81),Z2055,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z531,Z4128,Z531,Z531⟩,Z1274,(R u108 Z2257 108),(R (R Z3226 u125 125) u128 128)⟩,⟨Z671,(R u95 Z1475 95),Z2379,Z3572⟩⟩,⟨⟨⟨Z194,Z3817,Z194,Z194⟩,Z952,(R (R Z1900 u97 97) u103 103),Z2736⟩,⟨⟨Z392,Z3956,Z392,Z392⟩,(R u82 Z1120 82),Z2080,(R Z2963 u125 125)⟩,⟨⟨(R Z588 u44 44),Z4163,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u82 Z1322 82),Z2283,Z3323⟩,⟨Z721,Z1533,(R Z2456 u44 44),Z3613⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3849,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z997 82),(R u98 Z1944 98),(R Z2776 u50 50)⟩,⟨⟨(R u1 Z423 1),Z4032,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1178 u119 119),(R Z2115 u97 97),Z2997⟩,⟨Z625,(R u95 Z1368 95),Z2329,Z3460⟩,⟨(R u95 Z758 95),(R u34 Z1720 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3697⟩⟩⟩,⟨⟨⟨⟨Z88,Z3760,Z88,Z88⟩,Z808,(R (R Z1795 u97 97) u103 103),Z2653⟩,⟨⟨(R u39 Z316 39),Z3896,(R u39 Z316 39),(R u39 Z316 39)⟩,(R Z1048 u17 17),(R u39 Z2020 39),Z2875⟩,⟨⟨Z513,(R (R Z4068 u32 32) u96 96),Z513,Z513⟩,Z1242,(R (R Z2195 u44 44) u59 59),Z3195⟩,⟨Z654,(R Z1441 u96 96),Z2364,Z3506⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R u65 Z129 65),(R u65 Z129 65)⟩,Z917,(R u39 Z1854 39),Z2691⟩,⟨⟨Z353,Z3930,Z353,Z353⟩,(R u18 Z1083 18),(R Z2059 u103 103),Z2922⟩,⟨⟨Z542,Z4135,Z542,Z542⟩,(R Z1283 u81 81),(R u108 Z2262 108),(R u63 Z3235 63)⟩,⟨Z687,(R u95 Z1485 95),(R u63 Z2388 63),Z3578⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3829,(R u1 Z211 1),(R u1 Z211 1)⟩,Z963,(R u34 Z1906 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z400,Z3965,Z400,Z400⟩,Z1135,(R Z2089 u33 33),Z2968⟩,⟨(R u108 Z598 108),(R u82 Z1331 82),(R Z2300 u61 61),Z3328⟩,⟨Z725,Z1545,(R u108 Z2472 108),Z3635⟩⟩,⟨⟨⟨Z276,Z3861,Z276,Z276⟩,(R u82 Z1007 82),Z1955,Z2782⟩,⟨⟨(R u65 Z440 65),Z4040,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1189,(R u34 Z2134 34),Z3004⟩,⟨Z630,(R u95 Z1384 95),Z2333,Z3465⟩,⟨Z777,(R u98 Z1739 98),Z2604,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3764,(R u1 Z102 1),(R u1 Z102 1)⟩,Z816,(R u34 Z1811 34),Z2664⟩,⟨⟨(R u39 Z320 39),Z3908,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1059,Z2027,(R Z2884 u55 55)⟩,⟨⟨Z519,(R (R Z4074 u32 32) u96 96),Z519,Z519⟩,Z1251,Z2211,(R Z3199 u61 61)⟩,⟨Z659,Z1453,Z2369,Z3538⟩⟩,⟨⟨⟨Z159,Z3803,Z159,Z159⟩,Z934,(R u39 Z1867 39),(R Z2699 u114 114)⟩,⟨⟨Z363,Z3938,Z363,Z363⟩,Z1100,Z2064,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z547,Z4140,Z547,Z547⟩,(R u18 Z1293 18),(R u108 Z2268 108),(R u63 Z3267 63)⟩,⟨Z703,Z1506,(R u63 (R u39 Z2396 39) 63),Z3589⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3835,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z969 u81 81),(R u34 Z1917 34),Z2755⟩,⟨⟨Z404,Z3972,Z404,Z404⟩,(R (R Z1154 u31 31) u55 55),Z2096,Z2977⟩,⟨(R u108 Z609 108),Z1343,Z2311,Z3337⟩,⟨Z746,(R u127 (R u95 Z1592 95) 127),Z2488,Z3651⟩⟩,⟨⟨⟨Z289,Z3873,Z289,Z289⟩,(R u82 Z1011 82),(R u39 Z1971 39),Z2789⟩,⟨⟨(R u65 Z449 65),Z4046,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1211,(R u98 Z2151 98),(R Z3016 u114 114)⟩,⟨Z634,Z1398,Z2342,Z3471⟩,⟨Z782,(R u39 Z1752 39),(R (R Z2620 u55 55) u59 59),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z826 u96 96),(R u98 Z1828 98),(R Z2673 u50 50)⟩,⟨⟨Z332,Z3916,Z332,Z332⟩,Z1069,Z2051,Z2904⟩,⟨⟨Z525,(R (R Z4078 u32 32) u96 96),Z525,Z525⟩,(R Z1260 u17 17),(R u108 Z2253 108),Z3222⟩,⟨Z667,(R (R Z1470 u31 31) u61 61),Z2375,Z3543⟩⟩,⟨⟨⟨Z184,Z3809,Z184,Z184⟩,(R Z940 u17 17),Z1887,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z382,(R (R Z3946 u32 32) u96 96),Z382,Z382⟩,(R u82 Z1113 82),Z2070,Z2958⟩,⟨⟨Z558,Z4156,Z558,Z558⟩,(R u18 Z1303 18),(R u108 Z2273 108),Z3317⟩,⟨Z713,Z1510,(R u63 (R u39 Z2402 39) 63),Z3595⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3842,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z974 18),(R u98 Z1937 98),Z2762⟩,⟨⟨(R u1 Z414 1),Z3978,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u95 Z1160 95),Z2106,(R Z2991 u50 50)⟩,⟨Z620,(R (R Z1363 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3375⟩,⟨(R Z750 u31 31),(R u127 (R u95 Z1598 95) 127),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3683⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3880,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1025,(R (R u39 Z1984 39) u55 55),Z2799⟩,⟨⟨Z460,Z4055,Z460,Z460⟩,Z1218,(R u108 (R u98 Z2158 98) 108),(R Z3093 u59 59)⟩,⟨Z643,(R Z1420 u32 32),Z2354,Z3489⟩,⟨Z790,(R u39 Z1765 39),Z2636,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3749,(R u65 Z25 65),(R u65 Z25 65)⟩,Z804,Z1792,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u39 Z310 39),Z3885,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1039,(R u39 Z2017 39),Z2859⟩,⟨⟨Z498,Z4062,Z498,Z498⟩,Z1235,Z2185,(R (R Z3119 u123 123) u128 128)⟩,⟨Z651,Z1430,Z2361,Z3498⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3791,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z907 82),(R u108 (R u98 Z1840 98) 108),Z2682⟩,⟨⟨(R Z350 u103 103),Z3924,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1076,Z2056,(R Z2911 u128 128)⟩,⟨⟨Z532,Z4129,Z532,Z532⟩,Z1277,(R u108 Z2258 108),(R (R Z3227 u125 125) u128 128)⟩,⟨Z674,(R u95 Z1476 95),Z2380,Z3574⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3823,(R u1 Z205 1),(R u1 Z205 1)⟩,Z953,(R (R Z1901 u97 97) u103 103),Z2745⟩,⟨⟨Z393,Z3959,Z393,Z393⟩,(R u82 Z1121 82),Z2083,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z590 u44 44),Z4167,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u82 Z1323 82),Z2285,Z3324⟩,⟨Z722,Z1534,(R Z2458 u44 44),Z3620⟩⟩,⟨⟨⟨Z244,Z3854,Z244,Z244⟩,(R u82 Z998 82),(R u98 Z1948 98),(R Z2778 u50 50)⟩,⟨⟨(R u1 Z424 1),Z4034,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1182,Z2117,Z2998⟩,⟨Z626,(R u95 Z1378 95),Z2330,Z3462⟩,⟨(R u95 Z762 95),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2594,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3761,(R u1 Z99 1),(R u1 Z99 1)⟩,Z810,Z1799,Z2654⟩,⟨⟨Z317,Z3897,Z317,Z317⟩,Z1053,(R u39 Z2021 39),(R Z2880 u55 55)⟩,⟨⟨Z516,(R (R Z4069 u32 32) u96 96),Z516,Z516⟩,Z1245,(R Z2196 u59 59),Z3196⟩,⟨Z656,(R Z1442 u96 96),Z2365,Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,Z922,(R u39 Z1855 39),Z2692⟩,⟨⟨Z357,Z3931,Z357,Z357⟩,(R u18 Z1087 18),(R Z2060 u103 103),Z2932⟩,⟨⟨Z543,Z4136,Z543,Z543⟩,(R Z1285 u81 81),(R u108 Z2265 108),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z699,(R u95 Z1487 95),(R u63 (R u39 Z2390 39) 63),Z3579⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3830,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z964 u81 81),(R u34 Z1910 34),(R Z2751 u125 125)⟩,⟨⟨Z401,(R (R Z3966 u32 32) u96 96),Z401,Z401⟩,Z1141,Z2091,Z2969⟩,⟨(R u108 Z600 108),(R u82 Z1332 82),(R Z2302 u61 61),Z3331⟩,⟨Z726,Z1546,(R u108 Z2474 108),Z3637⟩⟩,⟨⟨⟨Z281,Z3864,Z281,Z281⟩,(R u82 Z1008 82),(R u39 Z1959 39),Z2783⟩,⟨⟨(R u65 Z441 65),Z4041,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1192,(R u34 Z2135 34),Z3010⟩,⟨Z631,(R Z1391 u123 123),Z2336,Z3467⟩,⟨Z778,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2615 u55 55) u59 59),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3765,(R u1 Z103 1),(R u1 Z103 1)⟩,Z818,(R u34 Z1812 34),Z2665⟩,⟨⟨Z328,Z3909,Z328,Z328⟩,Z1063,Z2028,Z2897⟩,⟨⟨Z521,(R (R Z4075 u32 32) u96 96),Z521,Z521⟩,Z1254,(R (R Z2222 u111 111) u123 123),(R Z3200 u61 61)⟩,⟨Z660,Z1455,Z2370,Z3539⟩⟩,⟨⟨⟨Z172,Z3805,Z172,Z172⟩,Z935,(R u39 Z1868 39),Z2700⟩,⟨⟨Z373,Z3939,Z373,Z373⟩,(R u82 Z1103 82),Z2065,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z548,Z4153,Z548,Z548⟩,(R u18 Z1296 18),(R u108 Z2269 108),(R u63 Z3269 63)⟩,⟨Z706,Z1507,(R u63 Z2398 63),Z3591⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3837,(R u65 Z226 65),(R u65 Z226 65)⟩,Z970,(R u34 Z1922 34),Z2756⟩,⟨⟨Z405,Z3975,Z405,Z405⟩,(R (R Z1155 u31 31) u55 55),Z2097,Z2978⟩,⟨Z612,Z1344,Z2320,Z3339⟩,⟨(R Z747 u31 31),(R u127 (R u95 Z1594 95) 127),Z2499,Z3670⟩⟩,⟨⟨⟨Z293,Z3874,Z293,Z293⟩,(R u82 Z1012 82),(R (R u39 Z1979 39) u55 55),Z2793⟩,⟨⟨(R u65 Z450 65),Z4048,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1212,(R u98 Z2152 98),(R Z3017 u114 114)⟩,⟨Z637,Z1403,Z2343,Z3472⟩,⟨Z784,Z1754,Z2623,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3784,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z890 18),(R u98 Z1829 98),Z2678⟩,⟨⟨Z334,Z3917,Z334,Z334⟩,(R Z1070 u81 81),Z2052,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z528,Z4123,Z528,Z528⟩,Z1265,(R u108 Z2254 108),Z3223⟩,⟨Z668,(R (R Z1471 u31 31) u61 61),Z2376,Z3547⟩⟩,⟨⟨⟨Z185,Z3810,Z185,Z185⟩,(R Z941 u17 17),Z1888,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z383,Z3951,Z383,Z383⟩,(R u82 Z1114 82),Z2074,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z565,Z4157,Z565,Z565⟩,(R u18 Z1306 18),(R u108 Z2275 108),Z3318⟩,⟨Z718,Z1519,Z2435,Z3596⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3845,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z981 18),(R u98 Z1938 98),Z2767⟩,⟨⟨(R u1 Z417 1),Z3979,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1161,Z2109,Z2992⟩,⟨Z621,(R (R Z1364 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3399⟩,⟨Z751,(R u127 (R u95 Z1599 95) 127),Z2525,Z3684⟩⟩,⟨⟨⟨Z300,Z3881,Z300,Z300⟩,Z1027,Z2011,(R Z2801 u114 114)⟩,⟨⟨Z486,Z4056,Z486,Z486⟩,Z1224,(R u98 Z2160 98),(R (R Z3094 u44 44) u59 59)⟩,⟨Z645,Z1423,Z2356,Z3491⟩,⟨Z792,Z1766,(R (R Z2641 u119 119) u123 123),Z3739⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
