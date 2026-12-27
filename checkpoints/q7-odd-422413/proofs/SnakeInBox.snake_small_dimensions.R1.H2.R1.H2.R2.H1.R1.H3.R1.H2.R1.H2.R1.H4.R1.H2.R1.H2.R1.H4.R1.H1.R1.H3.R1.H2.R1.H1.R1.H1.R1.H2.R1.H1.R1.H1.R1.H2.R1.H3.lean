import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2570227 : Store4 := (node (node (node (node (node (lf 286727) (lf 62125695688721) (lf 1810525) (lf 3482023)) (node (lf 122891) (lf 1548349) (lf 13429734148748914294828) (lf 835619)) (node (lf 48932092846089) (lf 14698520779) (lf 136905574121688) (lf 136353804124246)) (node (lf 19193315342) (lf 14832836821) (lf 3162407) (lf 19193315342))) (node (node (lf 11208302727) (lf 102816619585683) (lf 139103053766813) (lf 3383707)) (node (lf 1204243) (lf 105565801365660) (lf 132507057856721) (lf 138550143057966)) (node (lf 1269787) (lf 15906480331) (lf 139104060407996) (lf 16107044965)) (node (lf 1368103) (lf 122610110881943) (lf 3350935) (lf 1368103))) (node (node (lf 13490069641) (lf 31339772698647) (lf 860261) (lf 85772107743256)) (node (lf 14161436819) (lf 614467) (lf 134156727763122) (lf 119859250413626)) (node (lf 102814874558603) (lf 7584096337) (lf 3178761) (lf 102814874558603)) (node (lf 32438747504683) (lf 53332287332377) (lf 3244363) (lf 32438747504683))) (node (node (lf 13624270987) (lf 11511308765289750364184) (lf 16040960203) (lf 10469531676)) (node (lf 3691175943) (lf 5973286983) (lf 991287) (lf 136352327729216)) (node (lf 86322065875085) (lf 133605361377491) (lf 3375389) (lf 86322065875085)) (node (lf 7315234829) (lf 1558296054712647754) (lf 3375457) (lf 7315234829)))) (node (node (node (lf 1204359) (lf 11879702673) (lf 53332555816989) (lf 3309941)) (node (lf 96216999387271) (lf 68723839311931) (lf 16980484301) (lf 16912449571)) (node (lf 10330573028832560971784) (lf 119860459298954) (lf 2072701) (lf 14630568026)) (node (lf 106113677893777) (lf 14832803989) (lf 3408175) (lf 106113677893777))) (node (node (lf 13355835527) (lf 102266796662930) (lf 995415378645057692) (lf 100065222246416)) (node (lf 3422740499) (lf 1581121) (lf 1085498367650955440) (lf 117659958689846)) (node (lf 6107144219) (lf 14027432077) (lf 3162371) (lf 16107044966)) (node (lf 12282355879) (lf 999917878962176198) (lf 3506497) (lf 12282355879))) (node (node (lf 1812062219) (lf 100617327796375) (lf 7047274535) (lf 117657945423896)) (node (lf 29139004497941) (lf 1745097) (lf 68727597867061) (lf 131953878499386)) (node (lf 120409073868939) (lf 62128917192721) (lf 3244301) (lf 120409073868939)) (node (lf 102816082649227) (lf 103972048106303450790821912) (lf 3457359) (lf 102816082649227))) (node (node (lf 7453250302387237781643) (lf 1414163272303001642) (lf 15906463915) (lf 10469810204)) (node (lf 100615582834835) (lf 5973286921) (lf 843863) (lf 786499)) (node (lf 103914654638221) (lf 981902380739747986) (lf 3359007) (lf 103914654638221)) (node (lf 1360113478899417102) (lf 122610379350227) (lf 3514795) (lf 1360113478899417102)))) (node (node (node (lf 1006706695) (lf 132503030849681) (lf 68725987057741) (lf 3449251)) (node (lf 10035389090457605750796) (lf 35738221912093) (lf 16175194287) (lf 11677491246)) (node (lf 119307280490633) (lf 6241787981) (lf 1711436585126035516) (lf 138553095848026)) (node (lf 105563922071696) (lf 5973401671) (lf 3162419) (lf 105563922071696))) (node (node (lf 7305658333200028598407) (lf 3557187605) (lf 14967070935) (lf 117657408552976)) (node (lf 10134659219) (lf 175926223011888) (lf 7852679219) (lf 12214648886)) (node (lf 3959644179) (lf 8707854109071898132620) (lf 3260675) (lf 133057014022256)) (node (lf 1450151) (lf 999917328870719638) (lf 3195205) (lf 1450151))) (node (node (lf 5033385995) (lf 100617260679318) (lf 62129454243913) (lf 131951596797976)) (node (lf 116558702747794) (lf 6912811079) (lf 139104664576213) (lf 12885450816)) (node (lf 981886983818403978) (lf 114912656949392) (lf 3522833) (lf 981886983818403978)) (node (lf 102266259726474) (lf 119311441666201) (lf 3211609) (lf 102266259726474))) (node (node (lf 112710479093899) (lf 103916399648939) (lf 15235375275) (lf 136349911810076)) (node (lf 118209782161559) (lf 14564335817) (lf 2039929) (lf 16643981379)) (node (lf 8117288054694580748428) (lf 6241853525) (lf 3490079) (lf 8117288054694580748428)) (node (lf 1071953480082866342) (lf 122610245066955) (lf 3342697) (lf 1071953480082866342)))) (node (node (node (lf 2617368583) (lf 132504104607889) (lf 139103053766869) (lf 3391869)) (node (lf 7674638247921714299016) (lf 106115557187741) (lf 1657386792527921232) (lf 11677777966)) (node (lf 972865490711134356) (lf 6241755149) (lf 139104127525053) (lf 16241279072)) (node (lf 417827) (lf 122610110882003) (lf 3506491) (lf 417827))) (node (node (lf 9731907719) (lf 4094074901) (lf 193520556802136) (lf 131951059927056)) (node (lf 12013723795) (lf 12953551008) (lf 134706483585203) (lf 138550679928886)) (node (lf 6107389979) (lf 183623408467982) (lf 3482023) (lf 138554706460786)) (node (lf 1908913) (lf 66526963769431) (lf 3342661) (lf 1908913))) (node (node (lf 11476770955) (lf 66524279136281) (lf 16175145161) (lf 10469269532)) (node (lf 3691192343) (lf 118210990497927) (lf 138555110105300) (lf 12885729344)) (node (lf 10478164998020038606868) (lf 63228026200147) (lf 3277079) (lf 10478164998020038606868)) (node (lf 3288702989) (lf 977398781112287384) (lf 3473755) (lf 3288702989))) (node (node (lf 1171471) (lf 103366643826858) (lf 129757540335786) (lf 12885426211)) (node (lf 963870385950048390) (lf 1663051) (lf 8121032761) (lf 14362124374)) (node (lf 8117414157133615890572) (lf 14564368595) (lf 3227941) (lf 8117414157133615890572)) (node (lf 1450033) (lf 999920078253867162) (lf 3285391) (lf 1450033))))) (node (node (node (node (lf 155659) (lf 62126769446957) (lf 53332555817045) (lf 3506545)) (node (lf 122887) (lf 35738222026805) (lf 13429788191944442740780) (lf 16107044899)) (node (lf 10330573011789929414664) (lf 120410282221707) (lf 16712106216) (lf 138552827412566)) (node (lf 157231907782670) (lf 16443449557) (lf 3162411) (lf 157231907782670))) (node (node (lf 13355786375) (lf 133603213631667) (lf 139103053717661) (lf 83572547584016)) (node (lf 1543675923) (lf 138551351550138) (lf 1085498367919587536) (lf 102266795671606)) (node (lf 1946378259) (lf 13758980237) (lf 1139544861982818492) (lf 16241279077)) (node (lf 56628540203047) (lf 122609976631495) (lf 3375425) (lf 56628540203047))) (node (node (lf 900803498022609030) (lf 3825655847) (lf 893029) (lf 100065759117336)) (node (lf 7748434236364146507923) (lf 680003) (lf 133605831098546) (lf 12483035194)) (node (lf 120407060603019) (lf 6510223377) (lf 3227913) (lf 120407060603019)) (node (lf 32438747488267) (lf 66526963769417) (lf 3342667) (lf 32438747488267))) (node (node (lf 11476885643) (lf 1531963) (lf 16040960171) (lf 117658213859356)) (node (lf 5838659591) (lf 4899528713) (lf 942183) (lf 138551351017536)) (node (lf 103914386186389) (lf 120410953375891) (lf 3391773) (lf 103914386186389)) (node (lf 1433647) (lf 1558296054712647706) (lf 3408225) (lf 1433647)))) (node (node (node (lf 1204363) (lf 16174686383) (lf 68725718605853) (lf 3342709)) (node (lf 95667176464522) (lf 68723570860061) (lf 139104396091597) (lf 100067235512366)) (node (lf 119307280507029) (lf 1679437) (lf 1711436585663037532) (lf 131956025983066)) (node (lf 106113677861009) (lf 16443416725) (lf 3457327) (lf 106113677861009))) (node (node (lf 11208417415) (lf 133053122240658) (lf 1135028616763703452) (lf 102264245534736)) (node (lf 3422773267) (lf 35738222010417) (lf 1085497268139327664) (lf 119858981978166)) (node (lf 32437539397651) (lf 15906611405) (lf 3187075) (lf 16241279078)) (node (lf 11745419399) (lf 999917878962176150) (lf 3522881) (lf 11745419399))) (node (node (lf 2885804043) (lf 12282380454) (lf 6912794663) (lf 119856968712216)) (node (lf 86321931657363) (lf 1745101) (lf 112434528969722038816768052) (lf 133053390143546)) (node (lf 837755303000948874) (lf 132505178579089) (lf 3293453) (lf 837755303000948874)) (node (lf 12550791339) (lf 136903762043093) (lf 3490127) (lf 12550791339))) (node (node (lf 9887797121270329483274) (lf 1414163272303001626) (lf 16040878283) (lf 10469818396)) (node (lf 118207768879251) (lf 14027399367) (lf 843831) (lf 835651)) (node (lf 121508719763613) (lf 1089988771796639890) (lf 3408159) (lf 121508719763613)) (node (lf 1360113478899384334) (lf 122610379350171) (lf 3539297) (lf 1360113478899384334)))) (node (node (node (lf 2617319431) (lf 12953460881) (lf 53332555702301) (lf 3187075)) (node (lf 10035389090457605750792) (lf 68723839311917) (lf 1958063) (lf 117659421818926)) (node (lf 119307817394313) (lf 7315529805) (lf 139104664527069) (lf 827488)) (node (lf 105563922038928) (lf 5973401623) (lf 3211577) (lf 105563922038928))) (node (node (lf 1188989885118226438) (lf 4094107701) (lf 14967062742) (lf 119856431841296)) (node (lf 10403094675) (lf 175926222979120) (lf 7718199347) (lf 131953610063926)) (node (lf 6107127827) (lf 183623811153990) (lf 3293443) (lf 136355548954736)) (node (lf 1368201) (lf 1777753) (lf 3227973) (lf 1368201))) (node (node (lf 5033517067) (lf 35737953558581) (lf 13282196222757368004680) (lf 133051108442136)) (node (lf 1237015) (lf 6912925767) (lf 139104933028053) (lf 117660629778496)) (node (lf 981886983751221386) (lf 131955422757008) (lf 3424531) (lf 981886983751221386)) (node (lf 3288703019) (lf 136903762043033) (lf 3277145) (lf 3288703019))) (node (node (lf 112710479126669) (lf 103916399648923) (lf 130857723248842) (lf 138548935098396)) (node (lf 118209782145171) (lf 15638077641) (lf 8121131097) (lf 16912449603)) (node (lf 8117414157133615939732) (lf 7852466261) (lf 3522847) (lf 8117414157133615939732)) (node (lf 1071953480082866318) (lf 122610245066907) (lf 3178861) (lf 1071953480082866318)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 121510733455517) (lf 3416479)) (node (lf 7674638256168252850316) (lf 139101174472891) (lf 1657386792527921200) (lf 131953073193006)) (node (lf 972861642219094152) (lf 7315496973) (lf 139104597410012) (lf 16643981408)) (node (lf 368675) (lf 119311441748167) (lf 3522875) (lf 368675))) (node (node (lf 13490004103) (lf 7852236853) (lf 193520556802128) (lf 133050571571216)) (node (lf 14161207443) (lf 106115489988768) (lf 133605898215603) (lf 105565599039546)) (node (lf 85232590957988797898440714) (lf 1712209) (lf 3514795) (lf 138555109113976)) (node (lf 1908873) (lf 53332287348761) (lf 3162439) (lf 1908873))) (node (node (lf 13624254603) (lf 35737953542169) (lf 16712016073) (lf 100066027552796)) (node (lf 5838675991) (lf 13423403142) (lf 991347) (lf 12885737536)) (node (lf 10478164998020038606860) (lf 63228026183699) (lf 3424537) (lf 10478164998020038606860)) (node (lf 7315267629) (lf 1117012018828214424) (lf 3490139) (lf 7315267629))) (node (node (lf 3154255887) (lf 103366643826842) (lf 130857051963562) (lf 14362001443)) (node (lf 1253401) (lf 6107537483) (lf 8120901689) (lf 14362132566)) (node (lf 157231907782670) (lf 14832804051) (lf 3260709) (lf 157231907782670)) (node (lf 35737416622125) (lf 999920078253801626) (lf 3375473) (lf 35737416622125))))) (node (node (node (node (lf 9518817198302440800262) (lf 62126769446929) (lf 53332555817037) (lf 3539313)) (node (lf 385039) (lf 35738222026797) (lf 16980517101) (lf 16241279011)) (node (lf 10330573028832560988180) (lf 13758980235) (lf 16712106200) (lf 14630518874)) (node (lf 88521223381137) (lf 14564368533) (lf 3244331) (lf 88521223381137))) (node (node (lf 10134610055) (lf 133602945163411) (lf 139103053652125) (lf 85771570872336)) (node (lf 1812111379) (lf 138551150198940) (lf 1085498367919587504) (lf 105565330604086)) (node (lf 1946378251) (lf 14832771277) (lf 1958111) (lf 16643981413)) (node (lf 56628003266567) (lf 122609976631447) (lf 3408193) (lf 56628003266567))) (node (node (lf 1138699) (lf 3825655831) (lf 958565) (lf 102264782405656)) (node (lf 1220629) (lf 11953940565911115726914) (lf 2007157) (lf 12483076154)) (node (lf 120409073885339) (lf 7583965201) (lf 3260681) (lf 120409073885339)) (node (lf 10994466657705893576714) (lf 53332287234073) (lf 3359055) (lf 10994466657705893576714))) (node (node (lf 13624369291) (lf 33539064422427) (lf 15906660555) (lf 119857237147676)) (node (lf 5838921751) (lf 5973352521) (lf 942167) (lf 14362001475)) (node (lf 121508719730843) (lf 133605092909203) (lf 3490077) (lf 121508719730843)) (node (lf 11142049619144025096206) (lf 1558296054712582170) (lf 3473761) (lf 11142049619144025096206)))) (node (node (node (lf 9799024774) (lf 106114751783057) (lf 68725987057749) (lf 3252619)) (node (lf 95667176464518) (lf 35738221977629) (lf 138554573168844) (lf 102266258800686)) (node (lf 88520954929289) (lf 5436448843) (lf 1711436585663037500) (lf 133055537627226)) (node (lf 88521156264080) (lf 1761367) (lf 3506479) (lf 88521156264080))) (node (node (lf 13355901063) (lf 133053390676114) (lf 1135028616763637916) (lf 105562780467216)) (node (lf 5570453523) (lf 1441187618913452080) (lf 1990771) (lf 12214599734)) (node (lf 32437539397643) (lf 14832738445) (lf 3195139) (lf 16643981414)) (node (lf 12282290311) (lf 972895731106496662) (lf 3547567) (lf 12282290311))) (node (node (lf 5033287691) (lf 12282380438) (lf 1908841) (lf 10201333784)) (node (lf 117108525703317) (lf 14228750536) (lf 139104933028083) (lf 136351925076026)) (node (lf 981870491076804746) (lf 132505178546321) (lf 3457297) (lf 981870491076804746)) (node (lf 11745452171) (lf 119311441764505) (lf 3539279) (lf 11745452171))) (node (node (lf 9887797121271134789642) (lf 1414163272302936090) (lf 16040878251) (lf 131951865233436)) (node (lf 100615582834823) (lf 14564270279) (lf 712759) (lf 16107044931)) (node (lf 103914386137229) (lf 1089990970819895442) (lf 3440927) (lf 103914386137229)) (node (lf 1360112928808026126) (lf 121510733439131) (lf 3178857) (lf 1360112928808026126)))) (node (node (node (lf 4764803079) (lf 16174817457) (lf 68725987057693) (lf 3219847)) (node (lf 6493974569610265067656) (lf 68723839311901) (lf 1974385) (lf 119858445107246)) (node (lf 720660063086346376) (lf 5436448781) (lf 139104664527037) (lf 835680)) (node (lf 319523) (lf 5839151127) (lf 3359035) (lf 319523))) (node (node (lf 1188989885655097350) (lf 3825639445) (lf 53332555800657) (lf 9664462864)) (node (lf 12013707411) (lf 106115557105825) (lf 134706483716307) (lf 133053121708086)) (node (lf 3959644171) (lf 183623811153934) (lf 3326211) (lf 138554572243056)) (node (lf 1908903) (lf 53332287348821) (lf 3260741) (lf 1908903))) (node (node (lf 9597722763) (lf 35737953558553) (lf 136905372803273) (lf 136349643374616)) (node (lf 1677910035) (lf 6912794631) (lf 136355885498580) (lf 119859653066816)) (node (lf 1286173) (lf 131955422724240) (lf 3162391) (lf 1286173)) (node (lf 4094009387) (lf 136903762026649) (lf 3359067) (lf 4094009387))) (node (node (lf 112159850864778) (lf 103916399583387) (lf 130857723248810) (lf 12214255651)) (node (lf 118209782145159) (lf 15638143177) (lf 8121131065) (lf 119861129461846)) (node (lf 8117414157133615939724) (lf 5973385237) (lf 3178789) (lf 8117414157133615939724)) (node (lf 1071953480082833550) (lf 122610245001371) (lf 3244397) (lf 1071953480082833550)))) (node (node (node (lf 4764917767) (lf 63225475784723) (lf 139103053766861) (lf 3506557)) (node (lf 7674638256168252850312) (lf 139100906021021) (lf 1657386792527724592) (lf 133052584837166)) (node (lf 972865490711134344) (lf 14027432139) (lf 139104597409980) (lf 16912449632)) (node (lf 434211) (lf 119311441748119) (lf 3277117) (lf 434211))) (node (node (lf 10268844169) (lf 1499191) (lf 193520556769360) (lf 136349106503696)) (node (lf 12013756563) (lf 12953452704) (lf 134156727894226) (lf 12482797626)) (node (lf 102814874558611) (lf 6510223437) (lf 3547567) (lf 102814874558611)) (node (lf 127555161342088) (lf 66526426882073) (lf 3211591) (lf 127555161342088))) (node (node (lf 10403045515) (lf 66524816023605) (lf 136355549880520) (lf 102265050841116)) (node (lf 3691175955) (lf 14362927238) (lf 991335) (lf 131954281152576)) (node (lf 103914654638235) (lf 133605092925651) (lf 3522841) (lf 103914654638235)) (node (lf 4094009357) (lf 1794139) (lf 3244381) (lf 4094009357))) (node (node (lf 139279) (lf 103366643761306) (lf 1941613) (lf 14630469667)) (node (lf 48929945346057) (lf 6107521035) (lf 66527500640313) (lf 131955757547606)) (node (lf 19193348118) (lf 16443416787) (lf 3309861) (lf 19193348118)) (node (lf 35737416622097) (lf 990912328639266970) (lf 3408241) (lf 35737416622097))))) (node (node (node (node (lf 1138823) (lf 12953460911) (lf 68725987057755) (lf 3178869)) (node (lf 96216999387275) (lf 35738222026781) (lf 16175177933) (lf 16643981347)) (node (lf 10330573028832560988168) (lf 14698504331) (lf 16712007896) (lf 14630559834)) (node (lf 106113677893785) (lf 16443482325) (lf 3359023) (lf 106113677893785))) (node (node (lf 11208351879) (lf 133603213598867) (lf 1135028616763703500) (lf 95667175669776)) (node (lf 1812127763) (lf 138551351550108) (lf 1085498367919390896) (lf 12214362166)) (node (lf 3959660571) (lf 15906513101) (lf 1949918) (lf 16912449637)) (node (lf 10847144912192639614982) (lf 122609976533143) (lf 3473729) (lf 10847144912192639614982))) (node (node (lf 1006739467) (lf 3691307031) (lf 7047274567) (lf 105563317338136)) (node (lf 29138736029715) (lf 1679561) (lf 68727597867123) (lf 12483084346)) (node (lf 120409073868947) (lf 62128917192781) (lf 3293449) (lf 120409073868947)) (node (lf 10994520700901422022666) (lf 66526963769369) (lf 3408207) (lf 10994520700901422022666))) (node (node (lf 13624500363) (lf 11584825526706189451290) (lf 15906660523) (lf 10469769244)) (node (lf 84023517546404981246148614) (lf 7047159881) (lf 942135) (lf 14630469699)) (node (lf 103914654638229) (lf 133605361344659) (lf 3522845) (lf 103914654638229)) (node (lf 1360113478899417126) (lf 1558295504352788506) (lf 3490145) (lf 1360113478899417126)))) (node (node (node (lf 1105927) (lf 132504104607919) (lf 53332555767837) (lf 3277175)) (node (lf 1187857) (lf 68723839311925) (lf 1974511) (lf 105564793733166)) (node (lf 119307817394327) (lf 6241755211) (lf 1711436585662906428) (lf 136354072559706)) (node (lf 105563922071704) (lf 5973401683) (lf 3522863) (lf 105563922071704))) (node (node (lf 13356032135) (lf 3825639475) (lf 1135028616360984732) (lf 9664225296)) (node (lf 82814444134824463330082835) (lf 175926223011896) (lf 7852679251) (lf 12214640694)) (node (lf 50031738724379) (lf 15906480269) (lf 3227907) (lf 16912449638)) (node (lf 100617059360903) (lf 999917878962077846) (lf 3178821) (lf 100617059360903))) (node (node (lf 2885902347) (lf 12282282134) (lf 66528037642343) (lf 10201382936)) (node (lf 116558434312338) (lf 1630279) (lf 136905641320661) (lf 138550948364346)) (node (lf 981886983818403986) (lf 131955422757064) (lf 3490065) (lf 981886983818403986)) (node (lf 12550758539) (lf 136903762043081) (lf 3178841) (lf 12550758539))) (node (node (lf 86321394720907) (lf 1414162721943142426) (lf 16040681643) (lf 133051376877596)) (node (lf 118207768879239) (lf 15638012103) (lf 13798705061769037660214) (lf 16241279043)) (node (lf 121508719730837) (lf 5973385299) (lf 3473695) (lf 121508719730837)) (node (lf 792729753094504590) (lf 121510733373595) (lf 3211625) (lf 792729753094504590)))) (node (node (node (lf 1543626759) (lf 16174686353) (lf 105181121517887267174711324) (lf 3375485)) (node (lf 7674566190327676371080) (lf 95509714816837451367415836) (lf 62129722499121) (lf 11677728814)) (node (lf 7969714099905612644488) (lf 7315628109) (lf 139104664395965) (lf 16107044960)) (node (lf 352291) (lf 5839052823) (lf 3391803) (lf 352291))) (node (node (lf 84122371432583) (lf 7852204085) (lf 1585320401323098192) (lf 9664512016)) (node (lf 10403111059) (lf 12953551024) (lf 134706483716275) (lf 136351656640566)) (node (lf 6107127819) (lf 183623811121166) (lf 3350935) (lf 136355683172466)) (node (lf 1450121) (lf 53332287348809) (lf 3293509) (lf 1450121))) (node (node (lf 10403029131) (lf 66524816023607) (lf 16712081641) (lf 138548666662936)) (node (lf 1677910023) (lf 98531217821732469624815622) (lf 138554908754132) (lf 12885688384)) (node (lf 51131384569883) (lf 1728595) (lf 3211543) (lf 51131384569883)) (node (lf 4094042157) (lf 136903761928345) (lf 3391835) (lf 4094042157))) (node (node (lf 112160656171146) (lf 102816351084699) (lf 130857723052202) (lf 12482723875)) (node (lf 963853893275631750) (lf 8560262142083443769480) (lf 8121032793) (lf 14362083414)) (node (lf 8117414155484147122316) (lf 7852433429) (lf 3195173) (lf 8117414155484147122316)) (node (lf 1071952929991475342) (lf 999920078253867210) (lf 3309933) (lf 1071952929991475342)))) (node (node (node (lf 10134560903) (lf 92487031301390908245950482) (lf 121510733389981) (lf 3539325)) (node (lf 7674638256168252833928) (lf 139101174472861) (lf 1657386792259289136) (lf 136351119769646)) (node (lf 972865490711117960) (lf 14832738507) (lf 139104597278908) (lf 835685)) (node (lf 1315106070263595042) (lf 122610110881991) (lf 3326269) (lf 1315106070263595042))) (node (node (lf 110511187435657) (lf 3825655859) (lf 1982691) (lf 138548129792016)) (node (lf 14161240211) (lf 581699) (lf 134156727894194) (lf 117660227125306)) (node (lf 120407060603027) (lf 6510223433) (lf 3383707) (lf 120407060603027)) (node (lf 1400875) (lf 66526963769429) (lf 3162443) (lf 1400875))) (node (node (lf 11476787339) (lf 66524816023577) (lf 16040960227) (lf 105563585773596)) (node (lf 5838659603) (lf 1646665) (lf 991319) (lf 133053792796736)) (node (lf 121506840682651) (lf 133605361361107) (lf 3244315) (lf 121506840682651)) (node (lf 7315365933) (lf 51133398212635) (lf 3318163) (lf 7315365933))) (node (node (lf 3154255887) (lf 102816283967642) (lf 68727060930605) (lf 786467)) (node (lf 48932092846103) (lf 12175256454401242972170) (lf 136905641238745) (lf 133055269191766)) (node (lf 19193348110) (lf 14295916693) (lf 3326245) (lf 19193348110)) (node (lf 62126769446959) (lf 999919527894007962) (lf 3457393) (lf 62126769446959))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf631a82010d2d 0x1a3a39fc4430905 0x18b2347c201040a 0x1a3e347862703fe) (w 0xb323a0c3410665 0x18842b4474385e2 0x5f43a3c5a30e8b 0x1c54227871a8e93)) (q (w 0x1d361e3864e8e97 0xac23a7c6210b45 0xf1c32847518e8e 0x5f23a9c7330e2e) (w 0x1c3c36687558272 0x16ae29e85aa8eaf 0x1d3438a47598566 0x14ec2d4474d8e5a))) (q (q (w 0x9ea3adc5710566 0x4e4361475d8242 0xf461e882cc8ebf 0x17823b0c6210b0d) (w 0x1d960c087638e8a 0x17843b3c6210b29 0x1ca41a486368ed3 0x1d3e3a785868ed7)) (q (w 0x17ea3b6c31d0e85 0x14f42b9476f8c42 0x16cc30685f48ee3 0x153a241c2c50906) (w 0x72c0fb454f8bd2 0x1dd60df827c8ee7 0x1dde0bf81e90242 0x1de629f85690b0e)))) (q (q (q (w 0x1dee07681af049d 0x17ea3bec4b508e5 0x7fc159477f8ec2 0x1c2c204866c8f03) (w 0x162c300856e8f07 0x1e1e069824c8f0b 0x1bea3c4c3490879 0x1c023c5c4dd09be)) (q (w 0x1e363c5872d09d2 0x1ada3c7c13902fd 0x1aa23c8c4df09da 0x1e4e3c8870109c2) (w 0x1e5626e84e10d61 0x1e5435b84eb0e59 0x10f427e849e8f2f 0x168c2f085fb0566))) (q (q (w 0x1e66113800c89fb 0x16423cdc4dd0e11 0x67c10f85750c26 0xbac17883ae843f) (w 0x1e7617582da8b23 0x1e7e0f9806108ed 0x1d723d0c78502fd 0xabc0bf875d8502)) (q (w 0x14fc29c85a30ade 0x60229fc5870b16 0x61c36b458781b2 0x1e9624284a28f47) (w 0x13023d3c3d30a0d 0x121423947a9899a 0xac43a381808f57 0x1b8c14c86ce8f5b))))) (q (q (q (q (w 0xa7c14e86ba8f5f 0x186c2f147af8f5e 0x1ece21d87b18c32 0x179a3dac4550a01) (w 0x1ee62d487b78bd2 0x18042e447bb8876 0x172e2f485ca8b93 0x1d8c21d47bd8b1a)) (q (w 0x16920bdc17b0f7f 0x323e0c6190c36 0x17523e1c13f0286 0x1f1e2f087c58c42) (w 0x15ac2cbc61b0b2d 0x4f40a0800c8f93 0xb1429b85b88f97 0xf341e847cd8afe))) (q (q (w 0xf461b083a8879b 0x162a3e7c7b90561 0x169c0f587d18a72 0x544005814e8fa7) (w 0x54610d826a829f 0x18122b4c76f0ad1 0x3e23b7c49f0a7a 0x13b435240f9816e)) (q (w 0x1f5e29e858e8fab 0x1b4c35482570e01 0x1f6e27686b88fb3 0x18623eec41d0599) (w 0x14ec2b847df8c36 0x15c61e985048a77 0x1ab436b82570e35 0x164c30a85768fc3)))) (q (q (q (w 0x137c38d4577833e 0x16bc16245938dee 0x1afc26f86cc8fc7 0x67c29b857e8fcb) (w 0xb1411a85b90a6f 0x1f9e26685048aff 0x141a3f4c14904f9 0x18c13c47eb836a)) (q (w 0x1d842f047ed84f6 0x11da3f8c1eb0fdf 0x136c36f47f38396 0x1a9427086e08feb) (w 0x1b4c27286de8fef 0x1fee10782b68ff3 0x17842e2c6210b89 0x10ec3ffc3370ffb))) (q (q (w 0x200e30d85d69003 0x15ba402c4cd0a01 0x202619b88078b92 0x342405c48b094d) (w 0x6020b7c38902de 0x15bc0c043899012 0x162e2c58539101b 0x19ca058c0b102dd)) (q (w 0x19aa0b7c289050e 0x1b2a407c6c7050e 0x602408c66f050e 0x15dc130475b8eb6) (w 0x5c22bbc72504c3 0x4a43824813883e 0x162c0f548158cce 0x205e27186fe8b17)))))) (q (q (q (q (q (w 0x49c335481989d2 0x884126481b8d8e 0xbd4254481d81d2 0x14e42ff481f85e2) (w 0x11da411c49f1043 0x102c382482580ca 0x1232413c6670e3a 0x7f41594829864e)) (q (w 0x20b63bf849a9057 0x20be02c805f0129 0x1c22418c7c1055d 0x14a2419c6ab0346) (w 0x142ba88358c26 0x7e42534837833e 0x7a43a782b09073 0x20ee0fe82890e9f))) (q (q (w 0x14a629585290009 0x14ae12a82570ca9 0x166a41ec2a5056d 0x19423d453d8a7a) (w 0x18423d459b80c6 0x121423a483f80be 0x14e629c85a69083 0x17fa421c3870851)) (q (w 0x121428d45398a72 0x211603c81e88bff 0xfdc20cc4190fb9 0x20b641681e88fbb) (w 0xdaa423c38309a9 0x11f4290484986fa 0x1dfe3bf81e89097 0x1b722dfc6130b7d)))) (q (q (q (w 0x7f431c484d8952 0x78c0ff884f8d36 0x213e347884e90a3 0xffa12cc2590dc1) (w 0xbc1d8485386c2 0xe0416648558056 0x128c0dc84a690af 0x20e623e883890b3)) (q (w 0x140242dc47d08ed 0x141a42ec44d098a 0x6e4283485f889a 0x1dfe3bf849c90c3) (w 0x16ba2c7c76f0b1d 0x16be1628005106a 0x140a3b7c22304a1 0x88c13f4835889a))) (q (q (w 0x1f363e6819e90c7 0x9aa432c3830a35 0x10416648678a7a 0x1f3e3e784388083) (w 0x10ae21582cb0859 0x932216c5e90c05 0xd841d548698446 0x107418083fa90d7)) (q (w 0x21be1c384bc90db 0x21c622d83cf0a01 0x21ce1d882ed0755 0x21d607980f50019) (w 0xddc18d81e10f99 0x56c287851104ba 0x158430b82af02b2 0x1d8c21c431b8b46))))) (q (q (q (q (w 0x484200887782fa 0xd84218885307ee 0xffc18f83f890f3 0x2f4139814a90f7) (w 0x21fe11184c290fb 0x16ba440c61b0ad5 0xc6a441c2fb05fa 0x9b218dc2950252)) (q (w 0xa5415748858f92 0x222625c84d4910f 0xae2445c2150949 0xa2435c488d830e) (w 0x220644085d6911f 0x224609c83e50eaa 0x5fc449c7630879 0x225e03e8343112b))) (q (q (w 0x10e244cc12702f9 0x11ca44dc3e30f8e 0x10b42f3489d8912 0x179e11184be885b) (w 0x10f444fc7fd0665 0x1a2c27586989143 0x2296449817c9147 0x229e26783cb0a09)) (q (w 0x1a2a454c3410931 0x73c43148ab89d6 0x1a7c26e8698915b 0x10f2458c8a7115f) (w 0x84c15e48b3867e 0x22de2748692916b 0x1a62458c6991162 0x137434f48b9916e)))) (q (q (q (w 0x22f62f184389177 0x93a45fc2db0759 0xa6444648c1835a 0x16e62dc82c49187) (w 0x1e623e0c7c10a21 0xb6c1d448c5839e 0x23263b1817c918f 0x232e2f585ab110d)) (q (w 0x23361d4802d0755 0x10da465c8cb0871 0x141a467c499085a 0x10dc468c44d0766) (w 0x231a469c3410932 0x4e445248c7919a 0xea41d883b301a6 0x20d446748d58d1a))) (q (q (w 0xd0424e48358766 0x178c2fe88d2919f 0x136428586190c36 0x234e35084bd098a) (w 0x22ec41ac8350a09 0x11f446984b70682 0x101c24386990d36 0x22c416684890d42)) (q (w 0x113c283869e91a7 0x10dc24c83b3089a 0x186c2f185fd0682 0x1304262850b0c32) (w 0x1a6c23e840711a6 0x122435084870d32 0x113e34b88b1059a 0xfdc469c431116d))))))) (q (q (q (q (q (q (w 0xcac190844f0d2a 0x113e45882cd0d32 0x10da41ac4b91069 0x92c3f585e30766) (w 0x131428586190c36 0x117c1a08835097e 0x186634d844f08fa 0x149a41ac7c70875)) (q (w 0x1a8420388a30c32 0xd7445b46198912 0x113c30c88a3859a 0x1a5c34c88bb0d32) (w 0x186424388a28c33 0x5f230cc699089e 0xd8445b48a381ca 0x1a6422786190d2a))) (q (q (w 0x141425c824c8c33 0x1a7c34583a50732 0x13a426e84eb0d26 0x113e30c8699089e) (w 0xb1230cc0bb0499 0xb412745b38b66 0x88c46a82db005e 0xd0426186991156)) (q (w 0x484452402d8d36 0x23541d888ad01a6 0x231c1d982db001a 0x22ae34c84eb0d16) (w 0x2154458c0f5049d 0x13ac34588ab11ab 0x22ae34d83410d32 0x229446bc1390d19)))) (q (q (q (w 0x34c05c80b704fe 0x22ac00482db0762 0x11b446383410766 0x146a016c02d0d36) (w 0xbe423b48ab899a 0xb6016852691b3 0xb6c1d880d310f1 0x1a2c46a88c70766)) (q (w 0x1a54180869909d6 0xb634b82cd005a 0x9bc43cc21b0499 0x1a54434868d0272) (w 0x1a64275868b0862 0xbc12748d5837e 0x10dc1d983ad05b6 0x23542ca86210bc2))) (q (q (w 0x101c34c84eb0d16 0x165621886950d2e 0x12dc46ac7eb0495 0x11dc2ca83a10a0a) (w 0xd04292844f08e6 0x13ac345869b0d2e 0xb3c1d648db8d32 0x171c21b87410766)) (q (w 0x175c310861b0bc2 0x1a3409c83e50baa 0xbe4182887510d2 0x10c434a840711b6) (w 0x1a2c34d86970682 0x9a22e3c69909d6 0x1a3421b81bf0ed2 0x86c11183b308ee))))) (q (q (q (q (w 0x1414200831f0502 0x1334455851d0982 0x13ac34585c70d42 0xd042928699089e) (w 0xb34016869b0d2e 0x93a016c699116e 0x4e41f245c7836a 0x16de2db82c48bab)) (q (w 0x12f22ebc30107ed 0xb445d462189b2 0xd2c253402d8d32 0x236e24785268ed3) (w 0x115c25148dd805a 0x22ac470c32511bf 0x15cc0c048e3891e 0x10ea2b9c5ad01a6))) (q (q (w 0x1f4472c3350ffa 0x123c46f48e78686 0x5ec0e788d691d3 0x165403e80d310ea) (w 0xc741a584770c4e 0x13ac34588e90676 0x238c3508407091e 0x1a6422782cd005a)) (q (w 0xf7434b843311ba 0x5ee34c88bb11ba 0x1a5424788d30a4d 0xb634c802d02f6) (w 0x231a0bdc7ff0879 0xf5428245958796 0x176e2f485da8c4f 0x165601685951171)))) (q (q (q (w 0xb23ffc14907fd 0x10cc2ca402d914e 0x1a52016c02d07ba 0x1a642ca802d11a6) (w 0x16562478858805b 0x11d423980670611 0x1a6401688ba91a7 0x22ee2e58336805b)) (q (w 0x1a2a46ec07d02fd 0x1374275869f11aa 0xac12548d58d32 0x20240bf48e3849a) (w 0x342476c07d11d7 0x10c442940b5816a 0x213e154884e90a7 0xb5a0e2c1970389))) (q (q (w 0xb0417f42d7857e 0x71e0cb81c685ff 0x132a229c44108a5 0x110c24044cb888a) (w 0x69e0ca81a68903 0x87a460c0ed1181 0x1a1c2bb41998332 0x15de1608882843f)) (q (w 0x12299c5330009 0x14b400245358a6a 0x14be29780048a5b 0x2ba002c5310009) (w 0x15d40cf40af8aa6 0x154e2bc819e8a63 0x67a2bac57b033d 0x16c4162419f8afa)))))) (q (q (q (q (q (w 0xb162da82c48af3 0x158a277c60f09dd 0x18442ad45638c36 0x2be30880ae8ab7) (w 0x15922a6c6010a99 0x16b42a845658bd2 0x15762d6855c8aa3 0x16ea2b3c5ad0acd)) (q (w 0x184c2aa457b8c26 0x15f630985808aab 0x14b22c0c6130b05 0x18542bc452d8c2a) (w 0x150e30685428af3 0x154a297c60d0a5d 0x18342d945538c1a 0x15162fc85448b07))) (q (q (w 0x15d2002c5f90009 0x17e416245758bf2 0x151e2ef8546858b 0x14ca2a5c5df0a95) (w 0x177c2db45338bbe 0x167e2d0859e8b5b 0x222229ac5a10a69 0x165c13545a186fa)) (q (w 0x16ce19584a68b63 0x16d6287875d07c5 0x21ba2dbc1a1049d 0xdf426145bb86f6) (w 0x201c0bf45df897e 0x14da2fcc3390bd3 0x208424e46018526 0x183e05d83688c1b)))) (q (q (q (w 0x1302308c0c106d1 0x185610d861386ae 0x14822f4c5e90669 0x6c4125461b8536) (w 0x21be3ef850e8ebb 0x15aa441c35b0aed 0x22041f1486f90de 0x144423e84a69113)) (q (w 0x23c63a382ae91df 0xeba479c47d08e5 0x9c00648f581a6 0x23e624288d291ef) (w 0x17de24085ad0bed 0x4840be48fb83be 0x23fe262850491fb 0x24061598539093d))) (q (q (w 0x240e094840b07c5 0xec230cc0c10c31 0x135428d40298052 0x108c21282cc920b) (w 0x21961c08864920f 0xf8a484c5f50901 0xbac251490b86ae 0xbcc252490d85de)) (q (w 0x864254490f894e 0x13441ae84bc9223 0x160c2ee84169227 0x121c1808472882f) (w 0xccc02682fe8bbb 0x123c3d2404d866e 0x17c629b85f08f4b 0x143c3d8c7b10871))))) (q (q (q (q (w 0xabc3dc8438922b 0x52418383fa922f 0x52418383fc9233 0x247605a811a9237) (w 0x9f248fc2f90669 0xa1c3e749218536 0x12143be85fe9247 0x24341d4477d891e)) (q (w 0x249e3df817c924b 0x24a617882f50f49 0x24962478485124a 0x1472495c30710a5) (w 0x50413e492d896a 0x234a498c1cf125f 0x4840a8492d925a 0xc6a499c3f90982))) (q (q (w 0x2c408f431b8816 0x92a058c2b9023a 0x22240be49358446 0x24de29b860a9113) (w 0x24e620f841b0599 0x123249dc2190579 0x24fe239893d8656 0x7124a0c4c50a05)) (q (w 0x1f8a4a1c5530b0a 0xeba4a2c04d0b7e 0x122c28d494785b2 0x252e1d985049293) (w 0xb324a6c3010599 0xb324a7c3cf0796 0x1a624a8c3d707aa 0xc943a1495389c6)))) (q (q (q (w 0x115428347438702 0x255e24482cc92ab 0x3f604980fd0301 0xac24acc289055d) (w 0xc0444e495b8512 0x148413a8478913b 0x9d6180886d0912 0x9e413e80bd0455)) (q (w 0x2274292827490db 0x227617c88f284eb 0x2084285885d0931 0x21762f187df0bca) (w 0x472479c4570a0d 0xd64441495d807a 0x220e14487ce86b3 0x171a4a9c9530d39))) (q (q (w 0x13ac349868b073a 0xbd4016869909d2 0x93425c850292bf 0x1a2c1e7802d073a) (w 0x1a64274869309d6 0x25864a988af12be 0x258e1d2845b0059 0x259601682ef0759)) (q (w 0x258c4b284bb0499 0x22b443a49638a4e 0x48409c89650d1a 0x20d41f083e506ae) (w 0xb417783a887c3 0xf861a083e0805b 0xf8417c896308e5 0xf8422b869a87c3)))))))) (q (q (q (q (q (q (q (w 0xd0442e843a87c3 0x11f422784550d36 0x1a2c350840707c2 0x23521f0c69909d6) (w 0x1a64275868b0446 0xd5c41a83e311ae 0x123c34d8341005a 0x101c4b083e10a4a)) (q (w 0x22dc45789530d42 0x20c428743e18d32 0x22bc1f085068d1b 0x10c401643e192c2) (w 0x130a016c8b906c2 0xb4283469986ce 0x22bc4b083e10d2a 0x140a016c9530d2e))) (q (q (w 0x133428284cd12be 0x1a5e20c88aa87c3 0x22bc4a983e10059 0xcac19083f6805b) (w 0x1a6e20e88aa87c3 0x253a350c0d30761 0xf861b0843107c2 0x9ea418c3250599)) (q (w 0xf8434d485d8446 0x122c45543e1929e 0x184425f469b859a 0x121c1664611897a) (w 0x22de2698504915f 0x143a45cc37d0599 0xb2421448d5898e 0x254e101853691af)))) (q (q (q (w 0x6024afc12102fd 0x8bc0cc496181ca 0x25960c482b892c7 0x18262d686090995) (w 0xae24b3c31f10ad 0x24dc26549698536 0x8ec1b98608926f 0x25ae0a488ac8477)) (q (w 0x25b61b280f30755 0x25be1ae84cf0979 0x8ee288823b0a15 0x25c61b3814707fd) (w 0x121449488650599 0x1d663ac85ea90cb 0x10f24b9c22704fd 0x25de24c8975885a))) (q (q (w 0xdb24bcc3b90879 0x122c482497b86f2 0x10b424f49058596 0x25fe1a4878912fb) (w 0x140c4c0c38309ad 0x261609783e29307 0x220a4c3c44d093d 0xdd42bf4883880e)) (q (w 0x56c0ac81d9062a 0x15fe0df81e883b3 0x1f3a465c4151195 0x1ada4c4c295082a) (w 0x17ac21d498b84be 0x263e0e5827e931b 0x264620387bb12b5 0x7ca4c9c28b0a21))))) (q (q (q (q (w 0x1f044ad4995837e 0x265e0e681f28f83 0x97c48b4999810e 0xefc3e6499b878e) (w 0xabc11b850e933b 0x7ec298499f851e 0x4cc09b85329343 0x248e20489229347)) (q (w 0x2696141825b055d 0x67a405c34b1015 0x51413e49a783f6 0xe0c1bc84bc9353) (w 0x26b604481f49357 0x9f24d7c1cd00d1 0x2fc1fb49b18396 0xde430749b387f6))) (q (q (w 0x11d419083088c1f 0x1ff419a430988f6 0xa7409e81728ffb 0x25c0db809a936b) (w 0x5d40598178936f 0x26ee0dd809e9373 0x1a624dec2f50599 0x9e24dfc00d0f32)) (q (w 0x10e24e0c27d017a 0x4a40bf49c38bc2 0x1f841e9864c938b 0xa0415849c784aa) (w 0x1f5c0d081ea9393 0x273623e849c9397 0xd422c7c58f03d5 0x2e400649cf863a)))) (q (q (q (w 0xfec1bd883093a3 0x8a4261483187fe 0xeac17682da93a7 0x275e1b189d58762) (w 0x20da4ecc3610985 0xd844e949db83aa 0x271e4e386ac93bb 0x147c28e832b0851)) (q (w 0x216e17c885a93bf 0x14022c0c5810a61 0x145c26b49e18766 0x278e19584788a2f) (w 0x1d3a4f2c30107f6 0x7f44ad49e783fe 0x27ae0d1871493d3 0x128a4f6c81f115d))) (q (q (w 0x26f428149ef88aa 0x11e41388228937b 0x122428d851d063e 0x12fc25e80c1137a) (w 0x133428289ab099a 0x11d4190847a937b 0x149c1cc86108643 0x26ac25e846f0602)) (q (w 0x20b60ff882c88df 0x1b4c4f8c4e90db5 0x1ca2416c82d13e7 0x27de37e89f589d2) (w 0x113c4fb80851059 0x149c239839908fa 0x27e617a84bd089a 0x27ee36d84eb0d49)))))) (q (q (q (q (q (w 0x1c7438289030ccd 0x200c2fd849f0682 0x7fc0f485890ec2 0x161c35249fd93f6) (w 0x1dc40f481ff0c8e 0x27fe21c85eb0fae 0x1ab4500c4eb0e29 0xcc420089ff1407)) (q (w 0xf4c42989fd00e6 0xa544f349ff8766 0x279e38e86670dae 0x1b6c169c2d3066d) (w 0x7a40ff84970da6 0x17ac2f087d70b8a 0x107c41689e70872 0x27fc30883fb0802))) (q (q (w 0x21422683b306ae 0x12f44d582f5059a 0x20b61a0849e892f 0x18d44f3c345093d) (w 0x7a43b085fb105a 0x21422684970d1e 0x13ac3944497805a 0x118c24b882d8d66)) (q (w 0xadc23789f90a4a 0x6fc0e5827704e2 0x6e44d582cd137a 0x12f406082f50452) (w 0xd044bb446f897e 0x25de4168a03092f 0x27e60b882bd054d 0x10f24ffc47d12ed)))) (q (q (q (w 0x280c3fec3410ffa 0x340188079105a 0x27fc23c82f9060a 0x2794308839d0736) (w 0x6ec0da844d0766 0xc8429284bf0182 0x12f44d582f5059a 0x3640ff875a93cb)) (q (w 0x1ab432686d7138e 0x11f423c82f90ffa 0x1e4016882d12ee 0x24c40c749ff8766) (w 0xe6c4ff8031001a 0x26ac30883d3073a 0x12f4060822904e6 0x3943d649ff897e))) (q (q (w 0x1b5c37b829503fe 0x1c5c356871d0cce 0x281424b882c940b 0x64404c8079140b) (w 0x11e423e832f089e 0x27fc1808361028a 0x30411483b3137a 0xc8424984bf097a)) (q (w 0x113c0428a0493ff 0xc040a2847908fa 0x124c1d989bd0c22 0x8a413982b70642) (w 0x11bc4f284bf0182 0x12f44d582cd0372 0x532227c44d05ea 0xc7c191830502f2))))) (q (q (q (q (w 0x33c4bb847d08f2 0x27fc22783d306c2 0x6ec0da844d0766 0x8a44f28273056e) (w 0x11bc0dc84bf0182 0x12f44d582f5059a 0x13a427586a8889f 0x1bec27686b088df)) (q (w 0x113c281446f88de 0x1b24093866c889f 0x279620a843892ef 0xfc42398327069d) (w 0x12f429283990c22 0x8a21f8c2f11356 0xc9c418847904ee 0xbc4060834f0602))) (q (q (w 0x113c1f884bf097a 0x27fe06c875a9063 0xadc03c89fd1059 0x11340da81b90062) (w 0x33c0bb80390a06 0x26f4462827104ee 0xf4c25f80c106ae 0xd5425e839b073a)) (q (w 0x11e40df8329064a 0x18441a78327063a 0x113c17889ab1062 0x149c2498229005a) (w 0x12f4060844f07e2 0x116c281439b897e 0xe6430885dd059a 0x26ac1cd88db091e)))) (q (q (q (w 0x13b437a439b897a 0xe6c28243f18d56 0x1cbc27586b88737 0x17761a08334889f) (w 0x1846190848d08e9 0x7cc0f8805d11ed 0x23de13e89c11063 0xfb61f6837b06d9)) (q (w 0x148428e838709a9 0x6bc076825093fb 0x101c2048672940b 0x19c41e38640940f) (w 0x1c3c1e3864a9413 0x1b0c204865c9417 0x283e24284a4941b 0x942508c36513a9))) (q (q (w 0xd0c21e4a13835e 0x285e2498308942b 0x281c33284150e21 0x286e266851c9433) (w 0x25404e832900ed 0x285e0e58a16943b 0x184a3b9c4930ee5 0x28644134613898a)) (q (w 0x6ae0d589ac904f 0xc9c17984a1069d 0x9401581f4864f 0x93c12589d10a4a) (w 0xc9420c8428869f 0x140a250c387120e 0xe0c3f549ad836a 0xfea50fc9ad09ae))))))) (q (q (q (q (q (q (w 0xd2510c3070286 0xd52009c2e90026 0xd421a9c353058e 0xd0421d43558596) (w 0x289625b843e9447 0xada4d4c29d1351 0x5401a4a278536 0x24c21e833705d2)) (q (w 0x128429040158686 0x123c25340358a3a 0x28a6247890e8943 0x52a46cc8d90669) (w 0xe841274a2b80ca 0x28be1a682cc945b 0x1482518c14507f1 0x1940a94a338802))) (q (q (w 0x1ece3d9850e946b 0xef61dc83bd0c99 0xef432a83bb0e35 0x1bdc1e38648877b) (w 0x28e610382bc946f 0x28ee25c80c10459 0xef61de8a370e01 0x28de1d482ef118d)) (q (w 0x7c251ec4930a4d 0x2e41164a3f80be 0x1e7a520c24f0496 0x28fc0fa479f839a) (w 0x140c1c189ec947f 0x6d40fa49ed8a0e 0xbbc2834a438372 0x141c1de4a458752)))) (q (q (q (w 0x212c24e4a478766 0x292624485209097 0x1ac2525c3410d65 0x16c03b4a4d89d2) (w 0x2141a08894949f 0x294e1a0843c94a3 0x183a52ac0850ff9 0xe1c28b460f873a)) (q (w 0xfb605f83ec8a2f 0x1fca1e8c43107a1 0x123c50747f38926 0x284e07a8a12941f) (w 0x1e7a4e3c2a9138d 0xf3c522479f8926 0x18262228608948b 0x22e04580070119))) (q (q (w 0x12fa046c41d04e9 0xa213ac5df09b2 0x240a54029804a 0x12143594a57800e) (w 0x296e3db843894b3 0x189252ec3430c7d 0xb6c1d74a5f8686 0x298e012824e94c3)) (q (w 0x1c52532c9ad049d 0x19c0e84a678682 0x114a534c47508e6 0x6bc00645f18be2) (w 0x29b61a2863494d7 0x9ea537c32f00ed 0x3c41264a71816e 0x29d6218852694e7))))) (q (q (q (q (w 0x135a53bc1b11269 0x15d42ce4a7986fa 0x167610382b68aeb 0x270413e80650299) (w 0x72c24988f69383 0x29ee1b088cc91ef 0x29f609281230a69 0x11d253fc0d70a69)) (q (w 0xc1c3ff4a81887e 0x124410881f29507 0x2a1e04481f6950b 0x9e2544c43f08f1) (w 0x2dc13f4a8b8446 0xac1264a8d849a 0x16e2015c223126a 0xfb428f4a8f92a6))) (q (q (w 0xbb442b43ed8b42 0xf6a42bc3ab0762 0xfbc4e04a9185da 0x2a4e1c085049383) (w 0x298a54ac32b1511 0xbc42834027804e 0x88c26b42f385e6 0x2a361108a8c94c7)) (q (w 0x2a5e3b98493107d 0x3da54cc0f30499 0x141c127810f0742 0xadc15c81b90362) (w 0xf8c309850e9537 0x260e4c185068c27 0x13240cf4a9d88ae 0x18c03388528993)))) (q (q (q (w 0xab63e982ac80cf 0x1f3254fc3970301 0xc640ee82e9076a 0x24c158843d0876) (w 0x15342d185e10122 0x93a0eec56f0e8a 0x111c4f342e98352 0x4e42b788ed1042)) (q (w 0x2a8603e83450f1e 0x1294254848b06a1 0x2a9622b8a0e9547 0x49c3324aa7842a) (w 0x2aae0bf878f1553 0x21024a0c44d1281 0x13342814841891e 0x2aa609c8aa8955b))) (q (q (w 0x1caa557c29b0a39 0x15c03a4ab189d6 0x1972559c17902e6 0x1e143c74ab58252) (w 0x1fbc0f44ab783d2 0x1ec0d1858a9573 0x191431586c701b2 0x7a43de83349577)) (q (w 0x2afe03d8ab6957b 0x2b0635b81a30e59 0xd8443d885707f1 0xbd41e84ac38862) (w 0xbc41e84ac585de 0x259c51b4ac785d6 0x10c41fc8853158a 0x2143b24ac586c2)))))) (q (q (q (q (q (w 0x21419c4ac99446 0x79c02589da9597 0x7fc1584acd83d6 0x2b4612a82ae959f) (w 0x13a435680f50ded 0x13c0e24ad389d6 0x12320e2c26904d6 0x11242294ad5865e)) (q (w 0x3ac077800c95af 0x2b66042858a81df 0x15fa56dc8811205 0x13144a5457f8fa2) (w 0x1b724a5c50f0872 0x8a2347c8510d1e 0x83415d48518016 0x2b7e11184c095bb))) (q (q (w 0x2b8609c807b02fd 0x16b2571c47f0a61 0x97c1574ae5881a 0x1806147860095cf) (w 0x28fc0fa80890f31 0x182e4a9860a95d3 0x16e2025c04b038d 0x18220e3c411081a)) (q (w 0x182c265495386e6 0x10ec286840d046e 0x180c2fe87b70fbe 0xc1c23d44998932) (w 0x79c02581ea8bfb 0x180e1e188b28097 0xdaa305c41115c9 0x52400648b3819a)))) (q (q (q (w 0x7a400c81a695cb 0xefc2d6401983ce 0x2bae17c85dc834f 0x66298857d0031) (w 0x5f22bec35f0599 0x73c3f44aed81a6 0x2bbe27586fa8fd3 0x10ea241c3170905)) (q (w 0x22742ee4af1880e 0x1054331489d9152 0x2bd6042817e95e7 0x1a3430e84fb14b5) (w 0x180c2fb461d8a1e 0x16a43ef87b70a1a 0x13cc48b4a5b8b4a 0x1aa227ac61d09ea))) (q (q (w 0x154c484461d95de 0x245e09386629213 0x20e628888390561 0x7162a985850389) (w 0x184e3ef88030c25 0x5fc13680791329 0x2bbe0c482bc932b 0x1d1457bc5e11445)) (q (w 0x1dc429e899495f3 0x9b43e48182932b 0x2bc61a48af08307 0x16ba57dc0e10a51) (w 0xddc051801705ca 0x10ec2878315008e 0x5640bf817d0872 0x14ec3db861702b6))))) (q (q (q (q (w 0x9ac2cc87670aca 0x5e1458127082a 0x11e09c8407124d 0x28ca051c7bb0565) (w 0x1edc24e843b08fa 0xc562d385a91042 0x1596282848912a1 0x10623ddc3bf0b71)) (q (w 0xfa42604a33921e 0x2bf63a2817e87d3 0x48409c83fb0de9 0x2616204898495ff) (w 0x2c0622b89510a0d 0x49c1354b038916 0x219e43385ea960b 0x9aa583c4cd0a3d))) (q (q (w 0xb32584c2af047e 0x2c2e253881f0656 0x2bea586c2410301 0x101c2874afb81ba) (w 0x2c460608228961f 0x2c2a589c4850941 0x1ec1564b0b8702 0x1e140f442ad83fa)) (q (w 0x101c09c8612962b 0x2c6626d86fe962f 0x2c6e37f84db0e01 0x2c5e09c8151162d) (w 0x10f4262844d13c1 0x20843db850d1152 0x16942d385a90fbe 0x84425349e18682)))) (q (q (q (w 0xcec1a1847d0c62 0x288c21d85110dfa 0x16a43db85a50fbe 0x2c7e22b84a8963b) (w 0xecc4794b218676 0x82c590843d1647 0x2512590c5a90f6e 0xd3a4a2c451088e)) (q (w 0x13ba592c79f0fd6 0x127c1738945058a 0x11f41d98b2503f2 0x1bf41a089e1087a) (w 0x8f437c86e51642 0x17141ee84ad09e2 0x1edc2d388210b46 0x2c7420684110b52))) (q (q (w 0xa2415784ef8a4a 0x18743c686bf0e06 0x18724a2ca3d0dee 0x6640e244ef89de) (w 0xa24288899f03b6 0x16fc02641c592b6 0x17dc2f982d1163b 0x181a240c1db0902)) (q (w 0x182426582d1163a 0x1034240850d046e 0x1f7c09881c50822 0x178c29e89950b8a) (w 0xecc21e85eb0bc2 0x1b9458f833b11e6 0x13c411e867b0df2 0x149430e81e3095a))))))))) (q (q (q (q (q (q (q (q (w 0x251424a86fb07ba 0x28f4277895b03f2 0x1afc37b87030512 0x17441e441c58f1a) (w 0x11f459242378af2 0xecc283844d0932 0x13c433d86f9087a 0x7e44a2861d095a)) (q (w 0x1e3451e84ef12b6 0xd0435f87030512 0x120637b81c50dfa 0x1e7c24cc1a9069d) (w 0x22a44a0850c8997 0x20843ef84cb08fa 0x7e424085e50bc6 0xa2451e84ef12b6))) (q (q (w 0x1bf435f86f70e06 0x10cc30e878d038a 0xd2c51741c5947a 0x288c2008afe8903) (w 0x17143db817f15d6 0xac42d185a90e8a 0x21446d86fd03fe 0x1c0c14481c50d26)) (q (w 0x7aa265c6bf0dee 0x34c3b084ef8b6e 0x143615887ad0b46 0x714349808503f2) (w 0x1afc30e87030512 0x4c406b85328b6f 0x5fc0c0819f026a 0x17ac2d58771134a)))) (q (q (q (w 0xecc1ea843d0c92 0xd2c16684cf0a0a 0x14340fe81fb0c62 0x1b9458f833b05e6) (w 0x1a4c042867b0df2 0x1c0c144878d038a 0x149435f861d0dee 0x11da1eac5b70996)) (q (w 0x6fc2e2847d15d6 0xac43a785a313c2 0x14941ea86fd03fe 0x71434980850996) (w 0x1afc38182890dee 0x2ac4b141c58f1a 0x254a055c26d04d2 0x267c287833f067a))) (q (q (w 0x1bea1eac43b0872 0x34c3aa44cb9032 0x1b4c0e284ca8b6f 0xd3e51f834e838b) (w 0x20642fbc1b91559 0xbd448346078df6 0x18263f38aad160e 0x12624a0c1a903e9)) (q (w 0x12664a08527107e 0x10fc26689ad069d 0x187429386070932 0x12660e286930f1a) (w 0x1f9a303c0d30235 0xa0420087cf0766 0x20642428a1b1156 0x22dc16649458df6))))) (q (q (q (q (w 0x243c318834b10ca 0x25140fc81fd1626 0x22aa45bc6f7090a 0x1f3c24d840108fa) (w 0x1f9c55683b3089a 0x1bec27189458dfe 0xac42d388210dfa 0x1bf40ff86f70502)) (q (w 0x1b4c0e28499116e 0x20844a249538f1a 0x251615885a709c6 0xa1c3318609102d) (w 0x1bdc35f8945102f 0x22dc37e81ff0df6 0x1b4c0e2878d12a6 0xa0440b44998932))) (q (q (w 0x1bec0ff878d128a 0x124c24786930dfa 0x71436986f70d7e 0x2143c741c58932) (w 0x1a4e0d48a408933 0x6040d080d3049d 0x22de4f684a4902f 0x131e33784c70ce5)) (q (w 0x1b8c35c8257055d 0x137c2728736928b 0x1cec203870e92a7 0x27861c68432932b) (w 0x67a4f6c7650879 0x34c1744a1b9346 0x792575c181145f 0x9f412781bf0342)))) (q (q (q (w 0x604140812101a6 0x1f5c3b882b102fe 0x178450a41e58b56 0x792575caeb0e8a) (w 0x17ac0168aff83fa 0xd0c03e843d15d6 0x24ba575c4df0dc2 0x1e43d6492f8392)) (q (w 0x6c417481f701a6 0x24be0e4892f0502 0xd3a58ec4df0dc1 0xe4419b4b218352) (w 0x7942e68343164b 0x2c8401681fd00f6 0x1dec497800c9643 0x1cb2497c1f9103a))) (q (q (w 0x7942e6834305a6 0x7e4497802d00f6 0x2bac1dc86e11642 0x18f2497c1910f22) (w 0x24be4978aeb89be 0x9ea590c3430875 0x157c09d4b27854e 0x73c006413b8a5e)) (q (w 0x88c015827f0a5f 0x6043c281ec8abf 0x34c594c1bf0f0b 0x92c126827f0342) (w 0x2cb629989a69657 0x2cbe0e782a704f9 0x157e40e855f12a5 0x5f438786130ad5)))))) (q (q (q (q (q (w 0x93400680d30292 0x254c09082230056 0x19c420a82950abe 0x20740c284df0e76) (w 0x157e4978791163a 0x24be460881d0a5d 0x184c38c4b1d84fe 0x1f7c413870511aa)) (q (w 0x5f4006856b0292 0x1c7412680d301da 0x164a598c81d0242 0x1aca2afc38d0abe) (w 0xd0c3144b3388ae 0x15ac3ef894a966b 0xb24a5c7450bc2 0x270a59bc0850396))) (q (q (w 0xe5446449c38766 0x222259cc89b0872 0xe3e59c838f0726 0x1dc42e28a9f066d) (w 0xe22444c5eb0bc2 0x222421e83930722 0x18a459a807d0713 0x2cd60c2839189da)) (q (w 0xb22bac575052d 0x2cee0698b3985d2 0x13a459ec4e50e55 0x325a0c223167f) (w 0x2d041268b4381da 0x171a5a2c81d0282 0x2d1e2828503021e 0x2d2613e805902ed)))) (q (q (q (w 0xb442780850f59 0x115c12780d303e2 0xa0413881b50372 0x141c460800d1692) (w 0x2d1c5318981019a 0x2d2640e81850446 0x934125810f0fd5 0x157c5a28b491697)) (q (w 0xac59f4b35966a 0x1ec3d64b45801a 0x2d3e25b847a969b 0x2d4627684e50d69) (w 0x7fc3598b33116d 0x115c45b4b5383f2 0x2a1a5abc21716ab 0x12ec1cd4a878396))) (q (q (w 0x13b45264b598972 0x2d6e4a88504949b 0x10cc0a4881d1689 0x88c5934b45871a) (w 0x1054272866e96bb 0x2d145ae8b3e96bf 0x2d862728738968b 0x2cd659a8b451499)) (q (w 0x88c3fc47d58faa 0x1f542af8b4b071a 0x7f45a647d5966a 0x2cd627686ac8ff3) (w 0x5045a14b458faa 0x2c7640e8b1d049a 0x2d3611184e50e31 0x6445a287d5163a))))) (q (q (q (q (w 0x1f7c413850e963b 0x342b584c50292 0x3b4090817d0a0a 0x93459380d3021e) (w 0x199c14a881d169a 0x2c7438e86d7030a 0x157e5a2855f0faa 0x1f5613e82b503e5)) (q (w 0x18f258ec18b0721 0x2c8659084390772 0x2d163388a5f12f1 0x105439d8a5d12f1) (w 0x2d524bccb21168a 0xd0431c4b21842a 0x1f540164b458686 0x1e40428b370242))) (q (q (w 0x2d123eac9611146 0x228e21d84391646 0xa0428784c5168d 0x1f7c40e88c11536) (w 0x2d7c0c588a30bc6 0x88c5b08223030e 0x228e2af8b1d1696 0x324b0c22312a5)) (q (w 0x484016827f0392 0x1dc40c0817d010a 0x93406989790bd6 0x2a6e094887692f3) (w 0x258412680ed12f1 0x20740c581871146 0x2cd4451c55f163a 0x2cc40e7827e9647)))) (q (q (q (w 0x3b400687ed0502 0x1fac38d881d049a 0x2d34126824b021e 0x157c0c388a31646) (w 0x5ac0af827a8abf 0x2d1c1c38a629147 0x25864b0855f149a 0xfac5934a63949a)) (q (w 0x157c53188a30856 0x298c4b08b1c94c7 0x3b43f5897892c3 0x2584126824b021e) (w 0x61c0c58b1d103a 0x2d34356496194c6 0x24bc59a497989da 0x10ac1f5897904fe))) (q (q (w 0x157c4b08a63030e 0xe0417a83d88abf 0xb32497c5050a06 0x85c254496188b6) (w 0x190a531c45712f3 0x191a4c5c52b1316 0x4ea12cc52b04b2 0x2140c0452b8cfa)) (q (w 0x2502591c0db163b 0x122403a49418412 0x8ac00580cb02ee 0x46a03acb070a42) (w 0x134c11580b50172 0x2c9e01e85050fce 0x7aa598c03d0235 0x155a59bc82b0486))))))) (q (q (q (q (q (q (w 0x1cca2abc0e70a5a 0x121431c4b47890a 0x2a6e2048a9a8c73 0x1c5a5a5c2171625) (w 0x1d413d4b4d83fe 0x108414e814500eb 0x25445934b5f8322 0x157c0c2848916c3)) (q (w 0x10745b04b638a4a 0xc041fe4b619156 0xf5c4a8841916cb 0x8ac0a380c1164e) (w 0x2d7c0c28b6316c2 0x14942af838d0866 0xc9c0dc80988457 0x2cc428380f9004a))) (q (q (w 0x134c0688951007a 0xfac0a38a6f0a3e 0xe34219827b0fda 0x14545ad4b618912) (w 0x2d7c0c2848916c2 0x14942af838d0866 0xfa44554b5b8456 0x85c25243e9899a)) (q (w 0x2d425b0c52508ae 0x10cc1158b5b07d2 0x8ae292855f071a 0x6fc55ccab90875) (w 0x2d6e290827d0802 0x2d825b1c33b1625 0xf5c20c4b039606 0x11a623483fc96c3)))) (q (q (q (w 0x147c13d85210b42 0x26a4210829d028a 0x2da6306856e96cf 0x7fc1a083150f01) (w 0x2db622c84a896d7 0x11a2115c22b0f21 0x147c58385211092 0x26a4210829d028a)) (q (w 0x1e460ff88ce88d3 0x20740a488c10019 0x1e440f286049093 0x14ba467c08503fe) (w 0x2074424827d1182 0x26a618384769093 0x1edc24f88d10879 0xac42d385a91042))) (q (q (w 0x32468c1ff0682 0x5241398b6f91c6 0x2dce29289a896e3 0x2cac13888c1001a) (w 0x2dd640e808516e2 0x2caa3f4c7e90019 0x2dde1118b2b810a 0x254a5bcc43f0bf9)) (q (w 0x2de40064b7b96ee 0x2cac5bb88c104e2 0x1494016884916e2 0x8ae115881d13c2) (w 0x10b63c8842d1445 0x25f61a0897d1445 0x127c39a84070e15 0x1d843db85fb0876))))) (q (q (q (q (w 0x2d1434781e90b1a 0x101c31949e1805a 0x7fc4be4b718c7e 0x2df614a894a96f3) (w 0x19b404289c50e6a 0x2d25bfcb790e16 0x15cc2f54b818716 0x1b7457c89c48ae7)) (q (w 0x2dfc36a80850cbe 0x21be43789c495f3 0xb45a2868f1571 0x2dfe20081769573) (w 0x168c3b0824703d5 0x19b4094870a9707 0x288c3dc8780970b 0x18a427586368f73))) (q (q (w 0x178421d8343170f 0x9143594b898e8a 0x6042268b7908ae 0x28a5bcc02d1712) (w 0x115c0168b450d1e 0x28e016808516f2 0xf2400a85450ba5 0xb842a685c90bc2)) (q (w 0x23b42b7874506e2 0xd0c090817f112e 0x6ec30387f8802b 0x5413e828102ce) (w 0x278200ac1fd01f6 0x2dc400a81bf08ae 0xf4c04284f10146 0x5601687a7089a)))) (q (q (q (w 0x27ea051c4eb0db5 0x561158433002a 0x1dc44158b0d03d5 0x59e0fe85ab0fae) (w 0x10342a2c2e1046d 0xcdc21d843d061e 0x59c2e685eb066a 0x1aa438186310686)) (q (w 0x1b9437c86d30c0f 0x8ac07d80150862 0x280c016808509e2 0x115c57c40158322) (w 0x10cc41387a7089a 0x2784218861c93c3 0x540c28a0313c3 0x257a00ac02d0456))) (q (q (w 0x6fc2f5827d0ee2 0x257e5a28ab90876 0xd0c55cc4e10c79 0x17ac0b38ab895f3) (w 0x1aaa57ccaf90876 0x2de63878b0d89c2 0x494070833d0b5d 0x5fc0c0843b0246)) (q (w 0xefc1e187450f6e 0x232c091c5a30b52 0x198c0428887082a 0x1aa438187010fb2) (w 0x1b9437c867b0da6 0x232c09188868787 0x19f4373866504ae 0xf52091c70f0e0e)))))) (q (q (q (q (q (w 0x1d143ef85a30bc2 0xa544e284e70ad6 0x138404286f10ce2 0x13d2091c0850246) (w 0x48c32d86b7052a 0xa3419e899c8247 0x10ec21c81fb0b5f 0x178415989450c06)) (q (w 0x95c4e287450b46 0x1cec38886b90ce6 0x48c37987270d12 0x10c441387f7010a) (w 0x543cb41238786 0x545af8432802b 0xd0c0b3898c8787 0x15d60ea85748d13))) (q (q (w 0x20ac15881e90466 0x10ec2f585ab0fae 0x19d4314834303fa 0x23cc4af46f38d5e) (w 0x1c8a393c02d010a 0xf242e982c509ce 0xb04187837105c2 0x17ac19a8337087a)) (q (w 0x221e1a181670b9a 0x1e9a03ac29d00e9 0x1484269848912c2 0xa7439384010a3e) (w 0x541e183d30322 0x98c57c86f28787 0xb43fb81550a12 0x105a379c02d010a)))) (q (q (q (w 0x13845a344178e0e 0x11f40b386050f22 0x95c5b586388e4f 0x100429087270c7a) (w 0x18143c88a588e4f 0x9742ba48cb88fa 0x1f5c41582b103d2 0x7f446585758b56)) (q (w 0x1abc33a86290d6e 0x100429085090e4e 0x55414e86f30fee 0xb41318191010a) (w 0xf0e50180150786 0x2b32379c7790b45 0x37407082410fae 0xd0421d8ac90bd6))) (q (q (w 0x5fc23e8b688483 0x90420081570a42 0x2dac18a82530562 0x9060ff8341010a) (w 0x1d840f581a30df5 0x90414082b10b46 0x21458186fd03fe 0x19ec36986a90cc6)) (q (w 0x126a18ac6e50df2 0x2cc598472790be 0x1fb413d814d01d6 0x2ce1e98431164e) (w 0x20840a6c85f093d 0xd040ff82b10b4e 0x1acc27387308ef3 0x1a9427386de8fef))))) (q (q (q (q (w 0x1e9c22b87f70ef2 0xf4c05982810fce 0x2d323bcc185062a 0x2cc14082b11606) (w 0x20540bf87450b46 0x1bdc36b80850862 0xaca059c1850ef2 0xcf43dd46f38de6)) (q (w 0x10ec21c8a7d0ef3 0x1d143db817f0c06 0x14823ddc5a30b52 0x7e424285251466) (w 0x1b9412086fd0de6 0x214354867b0df2 0x103c2dc47f7805a 0x1de421c482b8826))) (q (q (w 0x29f441587798876 0x6040bf860301c2 0x168c2d487450f6e 0x2143fb8281055e) (w 0x1c043ec84330cc6 0x19ec37b86d30d52 0x1f6601686e50df2 0x1c9434382410ce1)) (q (w 0x9065b582570de2 0x1adc4e2874509f9 0x7fc12086ab0cb6 0x10e2120c0850682) (w 0xabc301843b0b5e 0x1bcc2d185e103f6 0x5fc20482570e8a 0x1c2c34187210e66)))) (q (q (q (w 0x19b435986ed170a 0xd2c42144fd810a 0x121458985210a3a 0x14722d7c1f90a3b) (w 0x90427e851d842e 0x1b72120c02d0862 0x1d142f08a230a3a 0x21436a8409138a)) (q (w 0xb421882410cbe 0x177442d87908483 0x169c0df85c51042 0x7fc158874f0b46) (w 0x23c227ec0850a4a 0x2e14399817f04ae 0xcf43e642578d66 0xdd40fd833f0a3b))) (q (q (w 0xac421d8439046a 0x168c2f08159055e 0x27142b587450ac6 0x19c438784090252) (w 0x21437887250d0e 0xdd40fd851c8fef 0x180c21d8439046a 0x17840ac82af0562)) (q (w 0x15ac3a285630b46 0x196c20489c50252 0x1abc33a86a70d56 0x8d604287f709c2) (w 0x10ec36e833b1695 0x10243a285e11446 0x197c04286d5138a 0x10c41208281046a)))))))) (q (q (q (q (q (q (q (w 0x16bc38b4235805a 0xabc3c082b30502 0x2140bf87450b46 0x199c3f087050252) (w 0x1f6421882350dae 0x541e181850166 0x171a00ac22b005a 0x10ea059c7a701e2)) (q (w 0x2d242f582358802 0x10cc0a28aff1656 0x1fc37b83430a4a 0x2cc36986310322) (w 0x1fe01680150456 0x20740c884690865 0xdd62e387a68483 0x5403f80b30481))) (q (q (w 0x9060158ae480ff 0x207437d881916ba 0xfac5ad43c3830a 0x7fc140847d0a42) (w 0x1bf41a088d1119e 0x10cc04283c31606 0x8ac01686f70da6 0x54059807f002a)) (q (w 0xf0e4e5824e80ff 0x88c40e82411655 0xb438084db0dfe 0x17ac30187788483) (w 0xa3414881e50a6e 0x6c0f5451d810a 0x1eb42d187bb0ec2 0x1476042851d0562)))) (q (q (q (w 0x14dc2f086031055 0xa440ab817f0e8a 0x20aa0abc085051a 0x29c092801b0a6a) (w 0x1edc0bf81eb0c06 0x168c2d487450ec2 0x2140ab82b10f5a 0x541208432824b)) (q (w 0x26320abc07f0456 0x1c3c1a18aff080e 0x10e2120c73b0c7a 0x1de60f285eb09f6) (w 0x1edc21d84f514b9 0x1bcc15982810b52 0x7b23bcc0850ef2 0x14fc0df87bb8342))) (q (q (w 0x14fe1118a8b0ede 0x14fc3ecc4db0c75 0x18fc27a82810556 0x214078877903fa) (w 0xf7c29542ab805a 0x1d14029817f014e 0xa042d1801d0e9e 0x13ec37982b30eb6)) (q (w 0xcdc19a843d057e 0x7f457f85cd0bd6 0x98c1558b710686 0x90401680850862) (w 0x90601680850862 0x1c6c155c4dd0e29 0x9060aa82410a57 0x8da29fc22314e5))))) (q (q (q (q (w 0x10f4170830f0806 0x17ac19b83350876 0x1c3c1a18aff0b9a 0x1bc4392871b0c7a) (w 0x27f41a18638846f 0x29cc2f582230876 0x7f43ec41e583ca 0x14fc4af849503ca)) (q (w 0xb6a0f2c02d010a 0x13541d682c9005e 0x29cc12785a1108e 0x794200851f01e2) (w 0x15d20f2c29d0a7e 0x136c38c44d583fa 0x8dc0f2853f0aeb 0x1fc00a80fb0482))) (q (q (w 0x55c04281910862 0x22ea0f2c22b005a 0x88c3fa422b859e 0x79411bc6e1049a) (w 0x540ab80f100fe 0x143c25783d483cb 0x1f7c2d185e11206 0x27142b587451006)) (q (w 0x1cec3878671052a 0x90641386f10e36 0xf562d1812115f9 0xa542d0c4db0cdd) (w 0x136c39c463989ea 0x90429f85750c72 0x9062188827010a 0x1ccc5a38217094d)))) (q (q (q (w 0x178421d8a230676 0x19c420489c50e8a 0x214292871b0e1e 0x6d45074639805a) (w 0x7e40ff870b049e 0x19f437386650a3a 0x16bc28e47798e0e 0x1a1437787230e62)) (q (w 0x1d142f084db1446 0x147604285a1138a 0x6c426d8a0f0e61 0xa0427e824f036a) (w 0xeb228ec7790a3a 0x46c16682db06fe 0x6d425483cd069a 0x241401e88c1049e))) (q (q (w 0x4940fc81ff0e16 0x1c1c33e86e70cca 0x14fc28e84010a4a 0x1682092c43101e2) (w 0x3c428e81250812 0x14fc2ba84310a7e 0x90401684310c72 0x540ab807f005a)) (q (w 0x3c411b81e5030a 0x5600a807f02ae 0x1b0c14480e50ff1 0x1fe38e86ad0c6a) (w 0x1fa072c139071d 0x71203fc1c50722 0x55e00a8125949a 0x1f9c0f2c1b51481)))))) (q (q (q (q (q (w 0xa4413042378a0e 0x16a415882b3051a 0xa3627486c68483 0x1cba148c015038a) (w 0x1434144837f89d2 0x13a431b438f810a 0xe3e1c781fd0a3b 0x1cba2d0c94b0e5d)) (q (w 0x5bc2d0866b082a 0x18e6444843c8b5f 0x13a42d7881b02fd 0xe3c0c285af810a) (w 0xe4c31c438f805a 0x7761a181dd0302 0x18ec34286ef0e46 0x13941408283160e))) (q (q (w 0x2a8a1c9c0850a1a 0x213c47983d708ae 0x644210839303f2 0xe3c01684330a4a) (w 0x540e281570522 0x2c1c5b087e68727 0x143427282811022 0x2a944fa43d7810a)) (q (w 0xf5e1eb81f903fe 0x10cc1c78393030a 0x55c00a81c5005a 0x8bc13042918522) (w 0x165c2d1826b055e 0x49c0bf856b0e8a 0x7f431a81850cce 0x3ec144850d03f6)))) (q (q (q (w 0xe3e33f8713047a 0x139414086090e31 0x18d40c881fd0a1a 0x7fc55287168727) (w 0x199c143850d03f2 0xe3c38e8393030a 0x13c40e2802d010a 0x5414886c302ae)) (q (w 0x1dc440b81ea8523 0x10f42f5838f8fae 0x19740c2862b0686 0x17aa1c9c0851312) (w 0xd0c0aa843d09aa 0x1b1433b862b0322 0x77431e4639810a 0xa0c37887250d0e))) (q (q (w 0x214286808509be 0x7740fe8aea83bb 0x55c14887e5038a 0x19c20eec015005a) (w 0x1de6143867f89be 0x1d140bf81270cfd 0x1de404282b10b46 0x87c117826a8cff)) (q (w 0x165c2d187d9855e 0x49c0bf856b0e8a 0x1de404284df0ce2 0x7740c2867f03f6) (w 0x71401680fb0fca 0xa440ab823d002a 0xe220abc2910b26 0x27c40e241dd8686))))) (q (q (q (q (w 0x273a0abc01502ae 0x121423b8b13121e 0x1f9c36742918a4a 0x3ec3448407110e) (w 0x16322c9c4f10d82 0x28ec0f583ad0456 0x93c12685050342 0xf4c2c986a301e2)) (q (w 0xd0c0fe8431071a 0x10ec27d87588457 0x1b221c9c4070726 0xeb427b877d093e) (w 0x1b2c16782f90802 0x136c19b83350876 0xecc2e685eb0c0a 0xe4c367863909aa))) (q (q (w 0x1b3427086a301e2 0x18ac0fe83430456 0x10c433b86c50d82 0x8ae0c88155010a) (w 0xe4e3e885a3166d 0x1c44385828909f9 0x91412382ac89ab 0x1aac38882890ff2)) (q (w 0x1d141c986b8848f 0x91c24c89910ade 0x221a123c34303fa 0xab627886890fce) (w 0x6fc2e488cb11b1 0x126455b856f0ee2 0xd0c12382ad0d56 0x2e1c07d852503fa)))) (q (q (q (w 0xf4c0428431071a 0x105a156c02d0166 0x10f41878393877e 0x17342f583350c06) (w 0x1aac373868902ce 0x152220bc3430e1e 0xc6403680130a86 0x24c04881eb0876)) (q (w 0x7042a687d10bc2 0x225c2b787450386 0x105c09c8499156e 0x7f41a182470a12) (w 0x1b655c86288027 0x4e04284310026 0x91e2b787d109dd 0x1edc52d84f30879))) (q (q (w 0x16a40e0840d0822 0x27a441d849509ea 0xd0c38884d50512 0xe4a20bc6e70e0e) (w 0x180c21d843d0632 0x15342f080918122 0x1b9c1a1856f0e8a 0x153c3db80908633)) (q (w 0x7a2048c6e70686 0x16a42c682b104ca 0x142418c817f0122 0x2460fe870f082e) (w 0x7f404882470931 0x165c1448b168123 0x18f426e863684cb 0x4c07880910633))))))) (q (q (q (q (q (q (w 0x10c407d822b055a 0x55400a802d010a 0x1ab2009c1570322 0x3c4127409193d6) (w 0x1f440f581a10122 0x18d424c81fd0ade 0x21400986c30e0a 0x55c2188015005a)) (q (w 0x24627586c68027 0x7e45be8b130d9d 0x3ec27880910482 0xcec29d86c50cee) (w 0x27143a285e10876 0x75411985368123 0x7e40f482b30562 0xc6c2dc86cf1626))) (q (q (w 0x1b2404886cd077e 0x288c19d833d067e 0x168c2f0843b0872 0x27142b787450fa2) (w 0x1b0432e8085141a 0x24633b86bd0d8a 0x1c2c0c8c4570f4d 0x10c4332828709fa)) (q (w 0x196c275866a8457 0x8fc35781988483 0x2b40fd82310966 0xac4157826b02b2) (w 0x9041438409130a 0x15ac40185970ac6 0xb6a056c7450b46 0x46c1d6803f006e)))) (q (q (q (w 0x29cc2828b811476 0x8ac09c80ad01e2 0xb40428aab07a6 0xcf403540378862) (w 0x99c21d815b0386 0x14dc10d854b1056 0x7ec12e8a73134e 0x138415882af0d56)) (q (w 0x19943018287024e 0x1c3c383867d0dce 0x168c2b585970ac6 0x21455587450bc2) (w 0x1384338403f8862 0x7e45b1406b8cb6 0x13f4158843b04ae 0x48c03582870812))) (q (q (w 0x2aac3a285e10b46 0x10e417d81a6815b 0x16b2091c6030baa 0x180c09184050806) (w 0x97414182ae8247 0x19643388123134e 0x29ca0d3c6610cd2 0xa1c0e1c26b0436)) (q (w 0x2b407884ef034e 0x178401b803f0272 0x165c40187d10b46 0x2aac2b5856f0e8a) (w 0x540168091010a 0x23c0ab8431071a 0x1ab201bc013030a 0x86c157823f14e6))))) (q (q (q (q (w 0x1d142cb85a304d6 0x205424c82870ad6 0xdc36187050cce 0x540168013030a) (w 0x1b6a009c1570862 0x174c1e4803789ba 0xb84201803f858a 0x1b4436c88970876)) (q (w 0xcd417d834311da 0xe3407d862d0686 0x23e21886d50dae 0x10e419f836f007d) (w 0x102436886d90876 0x10244c285d505f6 0x178404781850cbe 0x15bc3a288030b92))) (q (q (w 0x1b543c781390ad6 0x4c36b86bb010a 0xb40ab838d0862 0x982009c0fb002a) (w 0x7f428640158d5e 0x6fc0f6403f80f6 0x143c18988fa811f 0x10d40a640918a16)) (q (w 0xe1405a40ad8766 0x10f205ac11d022a 0x181a0a6c3370a8a 0xe4404286e50df2) (w 0x1e4c07d802d09e2 0x2d9c210807482af 0x1d62198157028a 0x68c0de84570e51)))) (q (q (q (w 0x14945a941578342 0x8cc14980148347 0x9f40df86f30e9e 0x13c09d41a78cea) (w 0x4ee2d1874502fe 0x68c0d340df81be 0x37a0d3c6b909e2 0x1d3c3d682b101c6)) (q (w 0x1a9c0d382810346 0x98c07d84ed0cea 0x5140aa83dd010a 0x14ec122818081bf) (w 0x21437981e90b1a 0x7fc5aa86fc81c7 0x38a0d1c52503f2 0x38e016827d037e))) (q (q (w 0x1eb415880dd0275 0x3c07182810e9e 0x3e016808504c6 0x114071c0cb0019) (w 0x6040698afb022a 0xa4c2c685310a76 0x6fc129874f03d2 0x1be4372827d0de6)) (q (w 0x38409d41a78cf6 0x1d3c3d682b101ba 0x68c00781a70502 0x19ec3548703007a) (w 0x21413180df0dca 0x5140aa83dd005a 0x11a406589b4801f 0x1d43c9800f0842)))))) (q (q (q (q (w 0x2caa007c4330026 0x1d601681451682 0x10f40cf82e10c15 0x17ac14783370876) (w 0x2bfc01f82930b9a 0x19ec31887030686 0x21403a86e50df2 0xfe40e8469005a)) (q (w 0xff203ac0850a19 0xbcc49c89f91166 0x1bc04a809f00c2 0xa0403a81f9001a) (w 0x2cac111881d08d2 0x18601e81451182 0x5d404b82f31271 0x9f4006806f00be))) (q (q (w 0xfc460803d00c2 0xfe0a2802d103a 0x51402fcb7b0059 0x2cac1118b1880c3) (w 0x3c01f80610e02 0x10cc0168013028a 0x104c207814c801f 0x59c34485cd0bd6)) (q (w 0x18c435486630686 0x3ec1c886e50df2 0x13c4007802d010a 0x1863d48b50807f) (w 0xfc526831513c1 0xfe3c9800f005a 0x238c12780210169 0x2074572402181da)))) (q (q (w 0x37e0dc8982816b 0x2d440e8b2f0019 0x1592076c4330042 0x21245ba813b8a2a) (w 0x10cc016801301da 0x2d2076c03f001e 0x3b402f80130042 0x17e01f800f0866)) (q (w 0x52459582230995 0x17c40e8021001a 0x4c219800f007e 0x134c4b0400f805a) (w 0x2544010c5070a0a 0x7f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(7,552185942137020978368422355009),(9,1004408281698148505),(10,450646444177638906311544684568),(11,309515236545801054768156917789),(12,50180425894264476946820393908281098274),(16,139104932790476),(19,12282093703),(20,999917328870269063),(21,133603213631623),(22,1425454),(26,1139540462124204220),(27,12885893184),(31,139104932692121),(32,116561923940489),(35,4612122917624391098390),(37,91284893901607603404111910),(38,12323911278598405324870),(48,9335174013065184559191),(51,1094495120404078731),(53,136351656935452),(54,136351656837136),(58,824194469963628591),(63,623986464415568535110386458671),(69,11678122127),(70,1139534965237194939),(71,1360181098864492558),(72,63140865388219903148654454255768895554),(81,12885426231),(85,6368958896100940945220406138470442),(86,111230362392054681878339632),(87,127242468005662085500534803),(88,8154433764212744593544),(89,136903627563161),(111,138555177189553),(113,707149264137044102),(114,436899747497435195),(119,118207768879242),(124,963870386218524806),(126,708183912710852071506625830926),(145,8215247503843131388556722236309563),(146,117660630597814),(157,1139547610828742809),(167,119859250954395),(168,1414228693312036890),(171,75262126137475737552543783),(183,1134992872366907451),(189,436897547735842830),(193,2213875024314650247182),(200,136905372655769),(204,34458075451054643992690706),(207,1819509228529090594),(213,1071953480082661511),(225,94908609763942933796970522),(226,117660630597718),(227,123315045737123898500644930),(236,25942769225122153660684405521167855167062856146970),(238,53332152557582),(242,133056544850103),(271,74957828291419568188260376),(282,193528878342224),(283,1139547609419432119),(285,517249969341432039186687935647780430217282),(288,12215091228),(291,10589255339507685122062),(300,1116998270905163831),(306,126039482375448200147902523),(314,1135043461848514738),(326,12482961466),(328,9335137991414588457104),(341,991328),(354,14794739153262386675778),(361,1504258906229702670),(363,12027736550504451858438),(372,12282355862),(383,1486237360156401674),(388,1071980970759241866),(396,16644177936),(400,130857051988138),(403,15906709713),(423,8781654582419776725158),(425,16107839632),(426,117112015749264),(428,284756435538809090376894529542),(442,1121514516997415062),(447,16912449623),(452,53332153073678),(455,1950159247186976782),(456,100065222598743),(461,1121530463943147702),(478,136353804386393),(481,15975704609030874193934),(486,119311441690777),(488,1094495120471548102),(490,21543215118),(491,42041886228963232756338078447420579887),(496,9335174031209609765079),(500,76473745663678469447049394),(502,76473708765672976156090523),(504,119861130215514),(524,139103053766856),(533,138553297944732),(534,4169450602750603173935),(551,16912924796),(553,1621361843598311496),(567,1753270),(576,132505379938449),(577,307042076661126502511570075692),(587,508966138500882520),(588,157236270161967),(592,132506990543024),(611,9298248970029465772060),(612,122106120012095857086529570),(634,4612231007314788229180),(651,134706416558269),(654,9664389136),(660,14351864145614343323654),(661,2031712),(662,14499438098204019736582),(663,102815814008966),(665,14942159955973048975366),(666,15089733908562725388294),(667,1842027226665943074),(668,3023169),(669,3514655),(670,3547451),(671,1094492919501873305),(675,3318025),(678,3481873),(680,3547409),(681,1787984031137497122),(682,3186967),(683,1744450650320982378149293051691014),(685,3449113),(686,3547417),(687,76171108290306255799656535),(689,3416349),(691,3547421),(692,3023135),(696,136905573982361),(697,23690665998),(698,16241336416),(699,247615514018863101733507317766),(700,14499591248083033849922),(701,3187015),(702,1094495120135913672),(703,1914123853098246158),(704,1346631267655188514),(705,14647165200672710262850),(707,157233853964302),(709,216198623187353614),(711,34155991687194967395319822),(712,999917328803635350),(714,16175169744),(715,3416379),(717,130857051578507),(718,12953551023),(719,3350845),(720,86749725837815181717766204),(725,3547457),(726,14942313105852063088706),(727,5111783770480591499339858065186863),(728,1878034033922162714),(729,8892402621749313249456),(730,7708172360418669915138071471022162),(731,157240296955963),(732,15052993570294320398402),(733,133605831188693),(735,3187019),(738,3383631),(739,15637864598),(740,3481935),(741,3514703),(746,1558296054712582203),(747,999920078253867213),(749,3514715),(750,1504264404458881038),(751,133605831123122),(755,1099011914909311159),(756,43985431379982),(760,297137347494842340577020051490),(763,139104933011633),(764,40686628061198),(766,1071980970826350731),(767,139104597450972),(768,15089999657227778498594),(772,1139547611231387805),(774,1914091971287842864),(775,119861331779735),(776,1135039063466459306),(777,1032515441575152628765896966170),(778,134156726722611),(780,14161469587),(781,1139540462862344379),(782,14362787926),(784,9298276039463033012434),(787,136905573965977),(838,4612208486566060326968),(839,8855301942176215605295),(841,133053390708911),(843,9335174031210750632136),(844,1094498968963268755),(845,76473745663681218024734920),(848,999917328870719511),(889,56826412896935903909765134),(915,13577925153312285229104),(926,783705507583754289),(927,1639378441399271468),(928,1504264404458881094),(929,14832836817),(930,3383583),(931,2629919),(932,21542158358),(933,136347026006112),(934,136349643227225),(935,2398346971951317467150),(936,157784281153584),(937,1117024659184681049),(938,157236270161942),(939,10552654622728702066710),(941,292764765326065678),(942,12282380465),(943,102261024579611),(944,3383599),(945,2892063),(946,23689609230),(947,3383611),(948,8892402629995448893585),(949,1080943082252017745),(950,119311240405195),(951,1094477526070509718),(952,3547423),(953,102816082608270),(954,103366643630123),(955,91284451765294202058301454),(957,100617059246215),(959,34156139261147557071765518),(960,1441214007528063023),(961,8855419025868775497821),(962,211692274780913678),(963,12282380311),(964,1585329197751664657),(965,1753209),(966,2031830),(967,157236270161934),(968,13577312604388260847663),(969,16644751542),(970,1491065),(971,2031798),(972,1094477525801844870),(973,14630723674),(974,14027382918),(975,129754184671371),(976,20334198798),(977,725165861937872960),(978,139104396050640),(979,136904768675993),(980,1139547611231568050),(981,1139543212849643722),(982,292766964349321230),(983,851266649557827642),(984,209463475404888),(985,4612208489316651499580),(986,1121530463808848073),(987,3514721),(988,4169401060404111015983),(989,1360178899841269774),(990,2744623),(991,157786428899408),(992,37782916774043986845720624),(993,120407060603014),(994,3383643),(995,2892123),(996,2580767),(997,102814874558598),(998,247613398103517356856889933858),(999,3579082729848245289008),(1000,3481903),(1001,1445681871819423758),(1002,86446977621922614963003447),(1003,3547439),(1004,435613606887970498143432172113310439915544),(1005,138550679928919),(1006,9335052420824927125704),(1007,3416445),(1009,14315123807345938333762),(1011,139104933011672),(1012,986391685037703302),(1013,16711876775),(1014,103366643826827),(1015,2892079),(1016,1589797059895279630),(1017,129755929600175),(1020,292766964282212369),(1021,132504104698031),(1022,508960090112999438),(1023,8191340772507713495179),(1024,436899746759098382),(1025,3416411),(1026,1139547611231748312),(1027,2744607),(1028,157785287868430),(1029,9335137999662871871633),(1030,28454338574),(1031,837755299443515453),(1033,66196252509633430609363084),(1034,119857237196827),(1036,16242098279),(1037,102265051201563),(1038,102816619372691),(1039,1085498366644265136),(1040,3481969),(1041,1914091971019407408),(1042,1071986465096032395),(1043,138553096110173),(1044,138554573168849),(1046,16107618416),(1047,6494024117452704669832),(1048,8781442908838840983698),(1049,981884780365078567),(1050,190771777732688),(1051,247607957051759257103510880262),(1052,7708108003859339623253832595152956),(1054,1135013221453136028),(1055,130857051480203),(1056,139104396001450),(1058,1360165705768886314),(1061,111230510447942460804562992),(1062,71939646493174924548374592),(1064,102266796662923),(1065,1094495120404332698),(1066,999917328870465671),(1067,8191349782456284315798),(1068,132507124990160),(1070,1094478076094898330),(1071,16711876713),(1072,16711876785),(1073,1094477526070542490),(1074,139104395927756),(1075,1589803657770450970),(1076,133603213631638),(1077,8966117539351138853014),(1078,1089974476467519658),(1079,37783211921963459849461774),(1080,136905573982409),(1081,999917328870744214),(1082,118209782145162),(1083,436899747295608854),(1084,12282150963),(1085,999919527894032538),(1086,851278746333962378),(1087,1094498968359362743),(1088,2842911),(1089,37782510941183410327478320),(1090,1292566082363932698),(1093,1085498367919587521),(1094,106115489833113),(1095,9297978704020017471542),(1096,414381198463688726),(1097,157786428866640),(1098,436897547735482382),(1099,53332219740177),(1100,157234122432534),(1101,3579082731499056414746),(1102,911224823001645758592762781710),(1103,194069171617862),(1104,436897547735875654),(1105,995398333932773533),(1106,436897547735482390),(1107,136905506873557),(1108,1657386792527921249),(1109,1139547611231781084),(1110,1094477526070411403),(1111,132507057684680),(1112,118209782268039),(1114,12953321617),(1115,1121528814340210864),(1116,134704336044232),(1118,228704928890968),(1119,7969961829224554872966),(1120,12282175623),(1121,106115422724249),(1122,1094477525802115206),(1123,999917878962176200),(1124,23689642006),(1126,999917878962176135),(1129,1071986468854644940),(1130,14020088512500852293692),(1131,995415378108162204),(1133,1974494),(1134,19193348113),(1135,1121528814340243664),(1136,9187564047075276202189),(1137,12282380423),(1138,436899746759131150),(1139,53332488568849),(1140,136905372827856),(1141,43985162944526),(1143,940907276419107814904762695740),(1144,157784281153592),(1145,16712081624),(1146,999917878962077719),(1147,103366643810479),(1148,9335137999664281501900),(1150,19194404886),(1151,16711876725),(1152,4169432579004432842800),(1153,1558314196654506013),(1154,9335169527061703000269),(1155,139103053611165),(1156,33853944789819433242951714),(1157,1558361475721682970),(1158,1085498367919333575),(1159,1085498367919333552),(1160,8892402627796627103889),(1161,1139544311555875029),(1162,4612208489316651565116),(1163,963856087936098331),(1164,999920078253678731),(1165,990912328639144075),(1166,65289816484907333759189128),(1167,183632065593358),(1168,1139516821147566234),(1169,29319808829428677921341469),(1170,9335137990867450216649),(1171,436899746758737942),(1172,139104395927753),(1173,1094495120403939467),(1174,626471110903657156280055333052),(1175,1121530462466654360),(1176,103366643654795),(1177,6369280803736230665563365718851643),(1178,133603213631654),(1179,297140974715023048830643175458),(1180,121510733349021),(1181,132504104468625),(1182,138554573168861),(1183,9298240007917235052746),(1184,1071957328373358734),(1185,30225064158939170161836042),(1187,8191327264457543041159),(1188,1139544862318362829),(1189,10589552563342484930620),(1190,120410751983816),(1191,136903762043084),(1192,136903761952921),(1193,16644980823),(1194,136905372664009),(1195,139104127451336),(1196,1441220604597854264),(1197,1441220604597854256),(1198,972865490711134353),(1200,136904835760332),(1201,34458075464566542386429970),(1202,106115489833105),(1203,121510599155912),(1204,139101174456480),(1205,1094495118525128843),(1206,8966117537701804040339),(1207,1121529913046393045),(1208,8966117539350199099539),(1209,1094477525197996179),(1210,202866405605456),(1211,1080966175620202523),(1212,1085498367650955409),(1213,1089990971155439762),(1214,508963939007823920),(1215,4169432588351825117201),(1216,138554908754137),(1217,138555177189608),(1219,1657452763560935472),(1221,1116992773347090489),(1223,102816284008602),(1224,37782510941179012280967216),(1225,14020088505352482938909),(1226,9298276025712023183453),(1227,1071953480082636939),(1228,1071953480082661515),(1229,4464548965583463874585),(1231,14020966716625669070901),(1232,117269494144196338226946082),(1233,14942272563556993163270),(1234,1441187618846318617),(1235,122105197422654854925770786),(1236,1071986468384489611),(1237,133605831155925),(1238,16712106151),(1239,7453272820385374634123),(1240,103366643802266),(1241,999920078253801619),(1243,936836693155233932),(1244,8117414157133615882380),(1245,8597119583838905966732),(1246,1139547611231699126),(1247,8966135553747701547142),(1248,66800641758581733673107611),(1249,226513958740060),(1250,157236269916174),(1251,8006855301971831169081),(1252,175934544551984),(1254,1657454962584191024),(1255,114912589840528),(1256,98416425255046),(1257,8966135548799832473746),(1258,999917328870326406),(1259,8191340775253002576006),(1260,1094498968963571890),(1261,2028404386888390116771249403281414),(1262,73450582456316567458594962),(1263,9335151499467107565724),(1265,1017935025579573418),(1266,1585335794821431325),(1267,1657386792259026961),(1270,436897547735449614),(1271,9187564047075276095689),(1272,12885614656),(1273,14362869824),(1275,16107880560),(1277,12886392896),(1278,1139547061408858300),(1279,2398328961401165651982),(1280,786487),(1281,1491040),(1282,824256600088977543),(1283,1134992874514653275),(1284,9150287705671201398812),(1285,9150566928848098377817),(1286,837755298839748666),(1287,139104396050608),(1288,8966117537147685855366),(1289,968374537145409671),(1290,193520556769297),(1291,1017933375103950986),(1292,1135026963334570077),(1293,247615513354676716895371223046),(1294,53198639723788536736989320),(1295,138555177189543),(1296,999920078253432971),(1297,193521630584924),(1298,16443531443),(1299,139101174456496),(1300,132506990485680),(1301,914332989407846546),(1302,1004422028345139366),(1303,12282355735),(1304,8191345281055680061597),(1306,981896331680506002),(1307,1049460773465284818),(1308,12953444512),(1309,134704335896755),(1310,1818799),(1311,1071953480082833547),(1312,133053390708902),(1313,130857521504398),(1314,1121518367436062921),(1315,127557711364185),(1316,139102986543292),(1317,1080963972637270070),(1318,1491031),(1319,112163810410637),(1320,508960090112778266),(1321,193521630584920),(1322,508960090112999471),(1323,102265051635847),(1326,1134986279256858705),(1327,702640713217220636),(1328,8191327264457475932294),(1329,1121528814340014225),(1330,136905573720214),(1331,7584137297),(1332,1071986468854382766),(1333,824254950284607626),(1334,79172421288017),(1335,130302598029450),(1336,846779546229465235),(1337,118209782366361),(1338,15973703895),(1339,133603213631665),(1340,138554908754131),(1341,8966117539351138852999),(1343,123615100178949695544115210),(1344,133056880804010),(1345,999919527893885067),(1346,1085463728873414798),(1347,8781492448434473541767),(1348,133056746307754),(1349,1094478076094898346),(1350,102816619511955),(1351,18777373889419200718953653516160606242),(1352,1117012018828206232),(1353,136905574031573),(1354,1089992619617501354),(1355,1017916331868340363),(1356,118209782366355),(1357,436899197539819542),(1358,138555177189617),(1359,157236001824782),(1360,4169428081451716706321),(1363,139104932995265),(1364,119857236893723),(1365,1288149350664855566),(1366,139104933011688),(1367,1139544861982597307),(1368,16241279031),(1369,66498447197151379519078544),(1370,837755298705260571),(1373,56220659070828900197466159),(1374,2951812344557387202574),(1375,3357573160184586780689),(1376,1116992771199459367),(1377,1094495120403939478),(1378,1094502817254269082),(1379,1094495120404390089),(1380,508960090381213718),(1381,183623408468015),(1383,1441214007528095791),(1384,1441187618913443865),(1385,83022188437600),(1386,138554573168781),(1387,1621361843598065703),(1388,26391433494550),(1389,1292601818639646749),(1390,869298093920878737),(1391,1099011913835569335),(1392,1288079525166833681),(1393,117270416697604145322295330),(1395,1441218405574606873),(1396,601710797078850408706309669009),(1398,19194372122),(1399,106114684526737),(1400,12987070839973862924305),(1401,7895909093815544946774),(1402,19193520154),(1403,226506979418204),(1405,14351864157160289263626),(1408,136905372565657),(1409,9335174030110366048401),(1410,1414163272303001629),(1411,1139547611231649980),(1412,96725650417215588662698010),(1413,8892402621749917253808),(1414,119858982232154),(1415,14020088509750865256508),(1416,116010960470195),(1417,139104395854000),(1418,1292559484488859662),(1419,1032536902406527520764768780347),(1421,136355683942486),(1422,19193520150),(1423,1121528814340014256),(1424,136905372844225),(1425,157236001628185),(1426,1504251209648308238),(1428,770141377353924622),(1430,16616688747293212372292601787174699014),(1433,1121524412534620214),(1434,12214599767),(1436,12282150958),(1437,12281298967),(1438,16241180759),(1439,1982551),(1441,824242854582960266),(1442,131951059804241),(1445,139104395853969),(1447,9039999101682572484778),(1450,136905372844208),(1451,136905372844177),(1452,1121529912039489715),(1453,42041622480886404010206984958741176334),(1458,990912328639291546),(1462,1085498366040285360),(1463,100617260515466),(1464,9298140877039728304144),(1465,1062972122304168075),(1467,1094477526070411311),(1468,136354073067610),(1471,6936682921528617173085),(1472,134702188167317),(1473,11843057419692470886414),(1474,1080983767806246939),(1475,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570227,get4 s2570227 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570227 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46408f801f01f1 0x7e039816112a2 0x17e2768a4b0711 0x3c0168085038a) (w 0x25444aa82cc816b 0x3b4243833081db 0x3e61518179019a 0x2d407c834b1601)) (q (w 0x10cc1f583f5003e 0x4c016800f00fe 0x2d61518174803f 0x33402fc0ed00bd) (w 0x2d403982a302e6 0x106c02f40ed810a 0x7c04280ed083e 0x10cc016801300fe))) (q (q (w 0x18200fc00f038a 0x17e09f83f30452 0xc9c08881b9013d 0x18655687e707d2) (w 0x204c030836b16c9 0x8a401f82cb00e6 0x47a030c4330842 0x5c401e807312a2)) (q (w 0x10cc21080610196 0x10cc00f839100be 0x7e00781c50026 0x5ca02fc52510b1) (w 0x116c16680cd070e 0x254415185070a0a 0x1fe0da8aac80c3 0x42c126824f045a)))) (q (q (q (w 0x2304006807102e2 0x452076c425046e 0x32c074824f0366 0x2d141c440ed81da) (w 0x3e601680851602 0x1d414080e302e5 0xcbc194805f0d1e 0x3e420f80b500e2)) (q (w 0x1d646087c3005a 0x184039841f0169 0x18646087c300ea 0xfc46087c301d9) (w 0x4c00f843300c2 0x49200fc00f038a 0x16bc146403f801e 0xf5c2194061805a))) (q (q (w 0xb400f803f00c2 0x392007c00f038a 0x3c3c6401f880e 0x90c1228ad8801f) (w 0x1865c1875a807f 0x1d6042803f0566 0xa3c14980150de5 0x1d433a80fb0502)) (q (w 0x15dc19c40b5810a 0x6940998373067e 0x7ac287843b0896 0x1f7c3db86b102fe) (w 0x16a43a287610b8a 0xac43e785a30b4a 0x19d43558407016a 0xb404280750d5e))))) (q (q (q (q (w 0x38e27186b0816b 0x1ae4076c7e70d6a 0x10c405a83d300ea 0x13ac38440b5805a) (w 0x42e21880f98d56 0x1bac5964111801e 0x242411d41198e3e 0x10e421d833d067e)) (q (w 0x15ac3a287df0bc2 0x4dc57d4125880e 0x2684092818102fe 0x21439086830dda) (w 0x53614781fb03fe 0x11f438f86eb0475 0xcec19e833f094e 0x1f7c2f084390876))) (q (q (w 0x556292856b0e8a 0x38409b86810231 0x5540c0817f01ba 0x7e427584e7029a) (w 0x3761478085080e 0x19d435780e30249 0x2ccc25440e18d4e 0x16342e583370676)) (q (w 0x6c00e81bf03da 0x5fc09089a304fa 0x1acc4d380e10302 0x37435786750d4e) (w 0x7e42928281051e 0x37604281fb03fe 0x60412288ff0d19 0x142404284eb0b42)))) (q (q (q (w 0x38459987a681c3 0x7fc1e9840701ba 0xcec589872e81bb 0x3863a285e10876) (w 0x46627581910e51 0x1ae43598b030c51 0x7fc08880dd0232 0xb400780b503fa)) (q (w 0x1e5c05ac00f0166 0x1cdc271872c81bb 0x3c06e853f0223 0x6c2ab40b5816a) (w 0x4662188b0c81bb 0x372092c7950169 0x5fc0f581370266 0x1eb42d187450ec2))) (q (q (w 0x101c27a40dd8562 0x136c26e872a829b 0x7b20b0c53f02ab 0x4920b3c197032a) (w 0x2d600780b502c2 0x10c438780b30215 0x165c2d18b088217 0x1cba092c56b0e8a)) (q (w 0x58627586c70512 0x5860b0888f0d45 0x2c1c20080e10e51 0x1b1c24c872b0a12) (w 0x13ac27381f903fe 0x584140802d00ea 0x42c1e9816101da 0x3863cb800f016a)))))) (q (q (q (q (q (w 0x1b1c09c81250931 0x52076c02d09d6 0x168c13582af045e 0x7ec2b587450b2e) (w 0x1a8c06e81390932 0x3b404286750d4e 0x42c1c680fb01c2 0x56016800f016a)) (q (w 0xf34245834b10b1 0x1494144873b12ba 0x1ccc31e87d901e2 0x168c0ff81fb03fa) (w 0x15ac3a282470b2e 0x1b3409c8499010a 0x5411e80f10166 0xb400980fb0216))) (q (q (w 0x1a8a009c0b5001e 0x48c0cf401589c2 0x138435786750d4e 0x15ac3a288030bc2) (w 0x5424c82850506 0x8bc4d340158232 0x178413582af0246 0x1d142cb88030b46)) (q (w 0x37409c84990ad6 0x1abc33a86a70d46 0x46400a808509c2 0x5601680fb071a) (w 0x1b1a06ec4310f35 0x48c4d340e189ba 0x1d142f0856b1006 0xb042fc40ed8932)))) (q (q (q (w 0x59c076410b857e 0x1f4426e871f0216 0x21424c856f048e 0x3c407081390506) (w 0x2d4009801501ba 0x202a076c02d001e 0x165c0e141198a4a 0x38409c84990ad6)) (q (w 0x5401680dd01da 0x3e00780b50026 0x3c009c4e90e29 0x1bda00ac00f0dee) (w 0x1fb45b740b5966a 0x38600986f681bb 0xc1c23d84bb07f9 0x1494127824b13a2))) (q (q (w 0x48e271871481db 0x21e413541258e32 0x1ab4059852a82c3 0x3e00780151402) (w 0x2c6a00ac5250611 0xd641f1417192a6 0x121c3b4417587ca 0x101c39741798a4a)) (q (w 0x68e2fd89868323 0x29ba0d2c7db0e05 0x129c04f809d00aa 0x206459e86fa80ab) (w 0x69e2928b56813b 0x12fa0e1c52514d1 0x70a114c4bd1622 0x1f9c09d822b887e))))) (q (q (q (q (w 0x3c4fd413b87a6 0x1b4c21886d4845b 0x1b6c27186de8463 0x91625b85028477) (w 0x3c27480b30da5 0x137437040b3845a 0x3e00786db0166 0x1f8a059c0370dc1)) (q (w 0x139c071422d8aaa 0x38c55886b481c7 0x94e21886f6848f 0x2aaa12bc12702fd) (w 0xeb212ec6c1010a 0x1efc4e2426186ca 0x1dc40bf42678812 0x972147c5eb051b))) (q (q (w 0x1e3c3674293938a 0x3c448e8a72855b 0x198c20a8ac885e7 0x34c07886fd0e06) (w 0xc4e21887088613 0x61c333812711b9 0xc6e1c8861c862b 0xecc1dc85071581)) (q (w 0x1f442f081eb087a 0x99a194c56f0e8a 0x1e9c3cb434b8682 0xaf423781b906b3) (w 0x12d41fe436b801e 0x7442ff890500c6 0x243c238841906a2 0x2a9c29282911626)))) (q (q (q (w 0x1e5a148c4850386 0x62c18d436f954e 0x1b21c2c00f06e7 0x29741a1828b1296) (w 0x1d142f0843b14be 0xd0c13343919556 0xe44315865d0d82 0x2141c28431104e)) (q (w 0x61c0c5836f005a 0x279a1b7c00f06d6 0xdcc1b543918402 0x8040564373801e) (w 0x2de2056c62500d6 0x1e0c05682670276 0x20842f0843b087a 0x10c4016856f0e8a))) (q (q (w 0x4ee149865c815b 0x61c05682939556 0x62c5a2802d010a 0xdcc218800f06d6) (w 0x2b600782b706de 0x10ec200884b0f05 0x15bc3a288210bc2 0xe14218829306e7)) (q (w 0x2d140168085030e 0x3c15a81f90316 0x2140dc8328856b 0x7e40c58b45005a) (w 0xdbc15a80ac8653 0x1dc414940ad86d6 0x10c4413843b0bd6 0x2b45a280850636))))))) (q (q (q (q (q (q (w 0xdac0c5818706de 0x2b6501800f005a 0x2c8215ac18b1169 0xdae3cb831b8a4a) (w 0x2de4133834300d9 0xdac007406b80d6 0xdbe5a2880080db 0xb3c068826109ad)) (q (w 0x6ec08d836f0716 0x1ac2b887a707a6 0x17ac3b8818101a6 0x2144618b450876) (w 0x209c501829b056a 0xb4461806d0866 0x1ae056800f0536 0x6fc30884b704fd))) (q (q (w 0xa3c3eb812103d2 0xecc4c0843d0bd6 0x7e40dc85070a06 0xad45a280850a4a) (w 0x44c0d081bc84c3 0x11343eb850703d6 0x80421d897d0bd6 0x198c3818631082a)) (q (w 0x98415e855f0dfa 0x230c5a280850a4a 0x10545114113856a 0x44e089879284c3) (w 0x1ac21880b50536 0x3c056806d005a 0x6fc23e877e80d7 0x4845c2892116b6)))) (q (q (q (w 0x1dda05ac37302fe 0x10ec2f587d70ee2 0x2145a280b5104e 0x20843a589e6816b) (w 0x18d438289c50ade 0x1e9c05a87170cce 0x7e404288c30866 0xca43ea40b5856e)) (q (w 0xca629286b30dfa 0xfac1fa8b4f0a3d 0x1494490886d04f2 0x48423e8b5a86df) (w 0xae4194817f093a 0x163429d8b450862 0x6fc0f487610bf6 0x7e4016808506de))) (q (q (w 0x2d42188113056e 0xad403582b70372 0x3c01680ad00da 0xdbc2bf856e8227) (w 0x1ab437b855f0faa 0x6e405a84310226 0x1ac15c82b703f2 0x2b403682b5010a)) (q (w 0x1ae0078525005a 0x80431581270c49 0x245c35f406d92ee 0x2d65a28334815b) (w 0x44e31282670c65 0xca633682670e15 0x9745558a0d0875 0x7ac2c6853b0f6e))))) (q (q (q (q (w 0x2d1408983290402 0x1cf45504113810a 0x18d438287150653 0x283c08986c30e2e) (w 0x6d415e8187054a 0x3c412781a10362 0x1ac01682b50866 0x58c0764113801e)) (q (w 0x6fc20083b3023e 0x17840f4843b087a 0x6042b787450fa2 0x290406980e1168a) (w 0x8540db81b1049e 0x23040c382bd03f2 0x38621882b5010a 0x1454244857d0981))) (q (q (w 0x149423d8477087e 0xdbe183800c81db 0xbdc1b78b2901d9 0x4340d081b505ba) (w 0x92c06980e9021e 0x3b621888c1049a 0x160c22188a90e41 0xcd418782ff0b82)) (q (w 0x21403683738216 0x25dc1b94385968a 0x10f41b88385093e 0x20842e485e10876) (w 0x1140c0856f0e8a 0x113422e82df13a2 0x43c0868237037a 0x214460824f01a6)))) (q (q (q (w 0x11042c1410d968a 0xb8417f83850b82 0x42c19a8337061e 0xdc40368b45010a) (w 0xcd4029843b087a 0x173430287d103da 0x5fc146828f0ade 0x14e5a2808500da)) (q (w 0x5fc05682d31035 0x7ac2c6853b0b96 0x3b408681a100a6 0x10c41ee8085168a) (w 0x16c2029c353054a 0x49c076856b0436 0x1b0c31a8667062a 0xaf4148835300a6))) (q (q (w 0xa9414082b5010a 0x1ac016811301c2 0x2ab43c64053801e 0x14c0dc81b11482) (w 0x44c21880e1054a 0x14e007806b005a 0x3c408785070f19 0xadc0dc81b1049e)) (q (w 0x3c03580530572 0x273c16482f280a7 0x11ec19084a9079a 0x289c15b82710c22) (w 0x6c40da81b3087e 0x3c4539824f0446 0x38646182b50a4a 0x3b6070831b0f19)))))) (q (q (q (q (q (w 0x73c5b98ad500d1 0xa6c076800d0292 0x2074070843306de 0x1fa421940ed9182) (w 0x14c40e80e101da 0x1ac46082b50116 0x43c127400f801e 0x192c24c864480a7)) (q (w 0x190c275864e80d7 0x2b4274881a81c3 0x1dc04c833b114a 0x3dc1658007004a) (w 0xf640c6822501a6 0x6ec15e824b049e 0x2ab42fb89ad05ea 0x8dc1d9809d099a))) (q (q (w 0x84c0c640ed8536 0x3b4085c2b70572 0x1c3c54d867081db 0x2c8c1a08892821b) (w 0x44c26f87328227 0xd0409388948523 0x19043288645010a 0x3c1de829105c3)) (q (w 0x2b4528429183c6 0x3c1de82910dfa 0x854589429183c6 0x10fc26885fe85e7) (w 0x12140e18419059a 0x63408c82f3069a 0x10cc1488215057a 0x42c14d81e3001e)))) (q (q (q (w 0x3c07681e3001e 0x2141a540ed83c6 0x78c007810a8233 0xd0417987828523) (w 0x178421c843d0676 0xa6c04282930e8a 0xa4607684310522 0xcec1a082f30ea5)) (q (w 0x2824505808504ce 0x10c40f1800f0522 0x28940e1429181da 0x93412789ad0a2a) (w 0x42c14d82370742 0x78c00780ed0522 0x12641e386cc81db 0x188a148ca0b00d6))) (q (q (w 0x10ec1a1863d078e 0x27343a942938872 0xecc20085070a42 0x6e45a2843d0876) (w 0xe3c2f58605042a 0xadc0c481f9010a 0xa7c0f1800f0572 0x154407e40ed81da)) (q (w 0xd0442640fd8ee2 0x1b4a179c5250676 0x1ebc3ba43158862 0x6843c781ed0d76) (w 0x484218824f0daa 0x6040bf86d301a6 0xc6e3eb87711646 0xd0c36e8b4b0c59))))) (q (q (q (q (w 0xd2e21e833b0682 0xf1c37087e70475 0xc6c2f5834b0766 0x3b404286470a12) (w 0xc5218dc1e3001e 0xc5621e86d50776 0x8c659189c50461 0x85c17981bb00a9)) (q (w 0xd041a186dd0c5a 0xc5202ac5250676 0x1d142f0805504ce 0xc6c32f818f0462) (w 0x3c0768647010a 0xf1c39d405583c6 0x21409d40ed8cae 0x8c659186568277))) (q (q (w 0xbce1de84311415 0x209c2188af30e05 0x10545918640862b 0xc6e0f1800f0462) (w 0xd2e2f58085071d 0x10f421c840714b9 0xa4a1b9c34b06e3 0xdcc076834b080e)) (q (w 0x19b21b9c1e3001e 0x2b621c2c735082a 0x92c12681a101a6 0x141c1b982f2871f) (w 0xe4e0f1800f0766 0xd2c1dfcb450879 0x84c10a81b90726 0x3b21a5c2b703f2)))) (q (q (q (w 0x1c0a1c9c293080e 0xdc21ebc6570776 0x98432843938726 0xc5451142618c82) (w 0xf5c13083bb0dfa 0xf5e10a8b1e84c3 0x84c57743e98a4a 0xefc19d83d687d7)) (q (w 0xff21dfc525087a 0x6fc19043d786de 0x10cc3608269129e 0x12dc112816b07ae) (w 0x140c4c182bd1476 0x6b40d8821b0a0e 0x34c127824d036a 0x149457a81810242))) (q (q (w 0x14f404282990502 0xd2c1df85eb0ee2 0x247c1fe432187d6 0x18cc1c8870a877f) (w 0x2d1441085c9077e 0x5740698a3b101a 0xaf4127824b02d6 0x11340dc81b508ae)) (q (w 0xc841d985050a0e 0xfac042834b0532 0x140c1d085c68643 0x2c3c15643918a0a) (w 0x17ac2f187710fbe 0x1cbc1008aa0877f 0x101c5b886cf0e6a 0x141c22b8b450876)))))))) (q (q (q (q (q (q (q (w 0x13141df83710766 0xc841ee84330722 0xa6414083eb010a 0x10c43c643218696) (w 0x1c3a1ebc32106e3 0xc841eb83f38f36 0x1b344d184c887af 0x1e3c06b86770d7a)) (q (w 0x76c222818102fe 0xab403584070a22 0x178c1df87710fbe 0xf741b983930bd6) (w 0x3c190808507ae 0xd2c14c828103c6 0x24d44c1406b87d6 0xe12190c1b10372))) (q (q (w 0x10f41a0833b07d2 0xc6c18a43738872 0x26b449a809c862b 0x8c611887028637) (w 0x8c428784c50635 0x178c3b887df062a 0x78c00783730bd6 0xd2c03582a50502)) (q (w 0x15cc12742318862 0x6d422b8261010a 0x3c2188231148e 0x287a118c06b03c6) (w 0x34c127824d0446 0x209c590870b1592 0x1ac15285250462 0x289430842318696)))) (q (q (q (w 0xfa40da824b04e2 0x10ec1d9833b0a0e 0xd2c15285250872 0x10cc1c8806b140e) (w 0x2712130c23107ba 0xc6e3398315810a 0x178c3b887df0a1e 0xe4426282610bd6)) (q (w 0x8c41ee8a070866 0x8c61a5806b0502 0xdc2081c0330205 0xcec47742618462) (w 0x178421c843b01da 0x14942b587450fbe 0x4845bb870c86e3 0x1c3c3888af511aa))) (q (q (w 0x43454d84c686e7 0x6d4127893501a6 0x143c288847d1116 0x209c21c85e30fbe) (w 0x178c3ef83730636 0xdc415285250872 0x1ac1308827042a 0x3c1a582810462)) (q (w 0xc54504410d83c6 0x8541b8810d05e6 0xd2c14081e3001e 0x1ac13088270462) (w 0xc561a08752821b 0x131a1b8c4390876 0x34c338824d0446 0x143c0428181138a))))) (q (q (q (q (w 0x1dc43ef83730636 0x4341b885eb0bc6 0x78c0078261104e 0xd2c03582a50502) (w 0x13a4384406b8462 0xdfc381410d8dea 0x9861dd864e8463 0xc6e02a806b13e1)) (q (w 0x1b7437081a70c59 0x10ec51183c70686 0x12643a285e10872 0x1b4c21886d5080e) (w 0x3c32386e30636 0x15403586bb03c6 0x934111823a834f 0x17ac3b8818101a6))) (q (q (w 0x1b8c36a84070872 0x1b740698ac88477 0x141c0da8457049e 0x8ec1d983c70dc2) (w 0x10c436a8085080e 0x191c371831b0da6 0x78c007805500d6 0x62449d4055834e)) (q (w 0x2140ee863680d7 0x85415b82a500d6 0x2d144f6406b89d2 0xfac41e41a7810a) (w 0x69c11dc21303bb 0xeec28480db00d6 0xc6e14f896480d7 0xeec55381130e51)))) (q (q (q (w 0xdfc1c6878d09d2 0x116c1ec406b80d6 0x2ab43f389ab0227 0x25cc236887e8697) (w 0x3dc1b9c619016e 0x88c0158527049a 0x154035809d06ff 0x1ae1c680fb0552)) (q (w 0xe16154805511b5 0x18641dfc0b707fd 0x92c12681ad01ee 0x6b41b380f687af) (w 0xd9e125824d0986 0x1ff419a80fd0b99 0xbc4ea40fd85f2 0xdc21f4c24f0762))) (q (q (w 0x484200817d0ec6 0xf5a1fac3ff07ee 0x140a1b3c36708d6 0xd7c51d85050226) (w 0x1004147843a8227 0xf5e1ff83f70242 0x18c4100811301fa 0x3ec154805507d6)) (q (w 0x1e340358341010a 0xd9c10d80170cc6 0x1be4372867b0e06 0x3ec46d86fd0d7e) (w 0xaa402a806b0a4e 0x1d144e183d081fb 0x1004522817d05b6 0x214c1fb83f50242)))))) (q (q (q (q (q (w 0x34c07a80f306de 0x3f4089c36107d2 0x3ec154805511b6 0x42e152810a81fb) (w 0x178451188db0df9 0x1afc20384990e8a 0x9721b3c6f50e06 0x17ac3b8813b0eaa)) (q (w 0x9762038ac88277 0x4ee413813b06e1 0xe4c5b88a0b1429 0xab438842938526) (w 0x2143b28292855b 0x1b1c26e86cc8727 0xecc24781a687eb 0x154293824b0fd6))) (q (q (w 0x1412209c0d30552 0x6f220bca3b0c1e 0xecc0d3821508ae 0x291416d80430752) (w 0x3d42098249082e 0x10e154805501a6 0xfa40da8a3b0a05 0x10c0dec24d049e)) (q (w 0xaa402a810b07d6 0x236c577813a8087 0xe4c10982a900aa 0x84c577810a8277) (w 0x10c069813a8727 0xbe446d80b48277 0x17140f681bf00d2 0xa4c2f585e10fae)))) (q (q (q (w 0x5a40ae80850116 0x42c15e82b70726 0x6b40d8800d03c6 0x93412782250342) (w 0x10c15480550276 0x3ec154805506ce 0x1c42021c0fd00d6 0x1cca05ac6cf0272)) (q (w 0x10f43c4876b09ba 0x42e192842681fb 0x11b43b888fd10c5 0xe7421c887f0bd6) (w 0x4ee29380d30766 0x17ac456877111f9 0x4ec2838371001a 0x6d40798299104e))) (q (q (w 0x29dc1bf8113056e 0x34c015893511b6 0x10c09dc223049a 0x10e07d82a900aa) (w 0x1dac0aec4dd0c79 0x1d142f0843d01fa 0x5a61a1863a81fb 0x1c9439d80170ce1)) (q (w 0xd9e36686f10d0e 0x4421bfc08503d5 0x290450f811182aa 0xd044f643938086) (w 0x105e37e8413810a 0x1cc420dc4e30e51 0x93c069841308b7 0x10c0888385143e))))) (q (q (q (q (w 0x1bd412e86fc88bb 0xfe41d98a370e06 0x145c139837d01a6 0xadc26b824f0496) (w 0xc842838505143e 0x4441d982a900aa 0x10c1c9845d070a 0xd841f4404380d6)) (q (w 0x9ce1a0878284bb 0x178421c843d0226 0x69c18d8b1d0e8a 0x34c1548055082e) (w 0x1f9c30784bc8727 0x2a6c3844417899a 0x3ec1c9445d8cd6 0xe4e021838500d6))) (q (q (w 0xadc147829f0159 0x2141a081b1087a 0xaa402a825d0dfa 0x4e452840ad849e) (w 0x97637e86bf0dea 0x1ccc38781190ce1 0x1e0c44d870a8233 0x1264384428f92ee)) (q (w 0x17ac26e87710d8e 0x4641478341087a 0x26b40d882b7053e 0x9741f483571476) (w 0x1541c2806b015a 0x93412780430552 0x2a441d8406b8726 0x7e424f40ad8756)))) (q (q (q (w 0xcdc14f8447056e 0x44c41085c90232 0x2141a081810ade 0x1f9c3a983bd0e5a) (w 0x34c1d982a900aa 0x92c0d882b68227 0xb3c404829084bb 0xebc042834106c2)) (q (w 0x1f9c3a983bd07d2 0x1ac1e381130766 0x10c07d82a900aa 0x9cc21e406b870a) (w 0xc6c3a285e10872 0x141a089c1a7163a 0x29041fb81b5073a 0x178421c840106de))) (q (q (w 0x3cc0898b1d0e8a 0xaa402a80d301ea 0x4441548055037a 0x7942834113813a) (w 0x44c1d98111037b 0x1ae03583850086 0x21fc30c802b0019 0x88c13d806308da)) (q (w 0x44e293829b1516 0x10c03582a900aa 0x9ce0d8824e83cb 0x9cc0698213034d) (w 0x218415b428f944e 0x9cc51342918536 0xecc14881108727 0x10c0358385051e))))))) (q (q (q (q (q (q (w 0x111c19b404383ca 0x4e4135406b893e 0x1e2410087f083cb 0x4a4360428f80f6) (w 0x136c32a42918cba 0x1ccc147863c88d3 0xa3c224897e88e3 0x112c19b44958402)) (q (w 0x17ec3eb85c503d6 0x8044f384b38c0a 0x12541d98507089a 0x1ec46d86510692) (w 0xaa402a86230c9e 0x34c0d344958086 0x61c15e81b1049e 0x684036837e898f))) (q (q (w 0x1f5c3b8824f02fe 0x10f40d385eb01a6 0x1b65a28085098e 0x69e0c381b90579) (w 0x141c0d381b91079 0x125446d806d0766 0x1b611d82a900aa 0x69e32a84dd0c9d)) (q (w 0x3c43c6423b8086 0x1ca4147863686ff 0x93c0d0847109ba 0x8ec1c2878d01e2) (w 0x118c034447180da 0xbdc16683050662 0x3340b6816305ba 0x2c408f80f113a2)))) (q (q (q (w 0x6c40db824f0496 0xd4c04588c10372 0x61c293888d057a 0xaa402a84710766) (w 0x1b40f183850476 0x86c1dc836680d3 0x6c4127824b0612 0x1b411d82a5056e)) (q (w 0x1a62388069070a 0x8ea058c08503d1 0xad4034406d80da 0x18240d3406980da) (w 0x1a414f888d0086 0x1d840d1850680db 0x68414781eb0766 0x11a41a4807b1482))) (q (q (w 0x7e4311806d0ca6 0xe1432882b70636 0x10c034829f111a 0x1f9c1d982e080db) (w 0xe14036804300d2 0x193a066c043034e 0x58e329811f89c6 0xaf2066c043019a)) (q (w 0x1f9c2fb807f00a6 0x1c041d983d080a7 0xcdc169843d059e 0x15bc3a285c90bc2) (w 0x464042834102fe 0x49c0b6c7330e5a 0x236c02986cd0ce2 0xaa402a80cd00da))))) (q (q (q (q (w 0xd84384405380d2 0x2141a083e904ce 0x1e2c335872901e2 0x1b426e82a900aa) (w 0x14e0298385019a 0x1992034c20112fd 0x6f2036c8990eaa 0x14c088809d07a6)) (q (w 0x138c3294053819a 0xaa402a864f0276 0x462066c0530086 0x3424788ad0292) (w 0x6d415e810f0a0e 0x29dc293881d049a 0x15411189350056 0x14c06688c30552))) (q (q (w 0x93c078809c8233 0x33408c8111143e 0x4ee3d081e88233 0x4441118a730f15) (w 0x4642788053019a 0x6c449a8162819b 0x14c0668a270086 0x15bc30687828087)) (q (w 0xfb4493817f07ae 0x24845a280850242 0x27f423e846308c2 0x92c069810f0a0e) (w 0xae40fc85270726 0x24d40dc88c30536 0xaa402a80430362 0x3340298a27042a)))) (q (q (q (w 0x3340298a270426 0x19ac27486628087 0x3362188a7a80a7 0x29c208cc1e30d1d) (w 0x14941a741638172 0x69e22085f08347 0x120a0dec4431211 0x270413e423b8886)) (q (w 0xb4e2498a86851f 0x226216ec2c906a9 0x15d438d42e181b6 0x88400643098086) (w 0xb410782bc8637 0xd26249802c8663 0x14aa1a7ca3d0059 0xd5601683538086))) (q (q (w 0x23d20f7c08703dd 0x11443e64385859e 0xd9e1b3871a87af 0xaaa1f4c043069d) (w 0xfb651e802d0086 0x1c6a230c4dd0e51 0x149c249802d0086 0xd841fb43ed87da)) (q (w 0x11c61458b0488d3 0x2712241c7710b6d 0x1b0432e862b00f6 0x131e1108a98892b) (w 0x1262264c3090059 0x50c49544cb8f92 0x135e1128a9889ab 0x2b20b8c0f502e1)))))) (q (q (q (q (q (w 0x89407984c10706 0x7b2270c36512da 0x286443b44ef810a 0x22b409081490282) (w 0x13743a644fd801a 0x93406984fd0a1b 0x1e34088822309c2 0x16a43db8a5289fb)) (q (w 0x1ca4327828915ce 0xfd426e872f0db6 0x13f628684fd07da 0x13f4088837f10d1) (w 0x101c3d88b0e86ff 0x1c241b089d48a1b 0x1374078872f1106 0xdc0ff878b07ea))) (q (q (w 0xdfc088802d07da 0x147e2308a3d09fa 0xa2438484070d19 0xfd426e84fb09e6) (w 0x13cc26e872e89e7 0x3c41d58361006e 0x147c1d983b9038a 0xfb427e837f0222)) (q (w 0x13ce0d4893486ff 0x148a062c0c516fd 0x131c3c644fd88fa 0x6fc140874e8a3f) (w 0x1e02291c27f04f6 0x25d424f45318b56 0x17ac27c85308a7f 0x14c60ff843d0a7e)))) (q (q (q (w 0x1e0229fc02d0682 0x13dc27d849f0a72 0x150e1a0853983fe 0xb41f680370a7e) (w 0x32c0c281148a7f 0xee41d581c4822b 0x14fc23045458766 0x10fc0d48a968a7f)) (q (w 0x15260e4827f0446 0x41421c82810189 0x168c2f0806f055e 0x1d1407e825f0ab6) (w 0x11740be864f0ada 0x252062c0d301e2 0x18dc0378185007a 0xba204ac1f9040a))) (q (q (w 0x1e2c3848139018a 0x203c4cd40c589ba 0x3c420084210c9e 0x3f61b08ac307f2) (w 0x4e41f187c515ed 0x254043863688bb 0x10243358901040a 0x15141ab845d086a)) (q (w 0x13dc27d874d01e2 0x137407e8709018a 0xdc3c5815507ea 0x17f204ac54907da) (w 0xdfa062c493039a 0x44204ac53f012a 0x13e424f40fd89e6 0x124c418437f8566))))) (q (q (q (q (w 0x16ac410837f03f2 0x13e621e85eb0bca 0x61416d85910135 0x53c0fc82050c6e) (w 0x13dc27d83611202 0x3c41d583af02aa 0xecc1dc874d038a 0xdc26e834109f2)) (q (w 0x2c29f83ed01fa 0x254031805d00ae 0x2561ae84c0806f 0x343c684d702a9) (w 0x27543c64037806e 0xfe207ec0bf016e 0xdc230414f8842 0x5564568110806f))) (q (q (w 0x5541dcc51f0019 0x20842e4806a82ab 0xd0424c80850ade 0x1cb434f86cd03fe) (w 0xfb437081550e1e 0x44449580370e66 0x32c270406b8f1a 0x30c38789230ce2)) (q (w 0x8941b28ac30766 0x1e3408880f312da 0x554366806b001a 0x1b84399869f03fe) (w 0x442035c3ed006e 0xee403581c910c6 0xa1414183d68187 0x55641082b1093e)))) (q (q (q (w 0x34c3e2890b13a9 0xd0451189270bc2 0xf9c17c89ae8507 0x1f144ea806f06ae) (w 0x225c2f080d30c7a 0x15ba1dcc43d114a 0x5563a285a302aa 0xf5e1e289a5151d)) (q (w 0x6141d7879d0135 0x1bc1eb865501e2 0x5540fc82050c7a 0x1bc434387450b46) (w 0xecc1a0872d0e4a 0x14d406a83c880df 0xb7c2bc85b90ba2 0x34c04183af05b6))) (q (q (w 0xecc03787570f1e 0x1c9437886870772 0x13a402283ed0dc2 0x100c20283410e5a) (w 0x4e414184090ce2 0x30c366878d00d6 0x1be01b870f0e66 0x1e3c31e820502a9)) (q (w 0x100c0378079010e 0xd0409c8283080a 0x1c9437886870e1e 0xfb4370872d0e66) (w 0x1ac3c680c30d9a 0x1e34088892b006e 0x1be112869880d7 0x343c684d70221))))))))) (q (q (q (q (q (q (q (q (w 0x124c4cc406b80d6 0x1024141878c8187 0x5040a486710e1e 0x1ac09080370e66) (w 0x1e3409082828773 0xdc387873300d6 0xd040aa849887af 0x1c94378868703fe)) (q (w 0x7da0aac70f0d9a 0x55434f84930352 0x1c3c1eb8403080a 0xee4031805d0e5a) (w 0x1ccc1f686e100d6 0x5b40884155806e 0x5b451e869e82db 0x48401b81550286))) (q (q (w 0x3f4006403780d6 0x298201bc06b006e 0x27541b682c906f2 0x3f614484f480d7) (w 0x7c20aac8db006d 0x3f4397416d8352 0x3f61fa84dd0db6 0xde622c804105ed)) (q (w 0x1c221dcc1931565 0x64626e80fd0322 0xf5e05e80bf0985 0x17e227bc381118d) (w 0x112c23b84f985f2 0x2140f481eb037e 0x14fe0798ac28a3f 0x9fa0b0c59902c1)))) (q (q (q (w 0x134404a41c98392 0x13460678176812b 0x8942a2c3650985 0x152e07989d68a93) (w 0x1f4a177c2ef05b5 0x14a22a7c78103fe 0xbda095c12b025a 0xea2096c4a9036e)) (q (w 0x96435242eb85d6 0xbde09c83e284b3 0x15463aa83a99102 0x582085c2dd0215) (w 0x83404d45578bb6 0x157e03e85868137 0x159656880d90e91 0x109a2b8c1510c25))) (q (q (w 0x20e22b9c2c70592 0x17ac2f185ab0fbe 0x18cc14483430876 0x322bac7050daa) (w 0x1302044c089044a 0xdec1c3853d02a2 0xcac28884270c3e 0x15c20a8c40108fa)) (q (w 0x15c62d185a50ece 0x54425381f912b6 0xa24200810b0272 0x15fe1c385048afb) (w 0x236c0bc8583884e 0xc942c145918422 0x168c3a284988b27 0x7e4108895b005a))))) (q (q (q (q (w 0xb4265826a8b43 0x231c26081a30436 0x6d4213837b070e 0x168425384a5064a) (w 0x4e414485730f2e 0x16842c984a68997 0x15f409c81510996 0x23720a8c289091e)) (q (w 0xbda265c3430f7e 0x231c2b583571006 0x164401680550932 0x137427586e10d4a) (w 0x15cc20084cb0c5a 0x54409c86db0dae 0x1004085857482a3 0x16ca085c151091e))) (q (q (w 0x85c2c18575864a 0xa2427a870f0216 0x10040a887050daa 0xea424c410b891e) (w 0xc94195859482a3 0xcc40b587fa8753 0x1e5c2158043005a 0x42e479810b0a56)) (q (w 0xcc624782150ae9 0x13d600480b9117d 0x1cbc26e88f30e75 0x64438a410b8216) (w 0x288a0c8c26309ba 0x1ccc37082650bc6 0x42c20081910e36 0x62426586368323)))) (q (q (q (w 0x10c0168a390afb 0x132c31e45918e2a 0x10c0168a390312 0x4e42c884dd0e36) (w 0x10040c8842b0f2e 0xd5c17b419187e6 0x4e413645938802 0x231c2928477037e)) (q (w 0xc7c29e87c50b26 0x109c30f86170656 0x15cc26283870a1e 0x164e0c885050802) (w 0x10042d0c35708b9 0xb6c43a83ac8b5f 0xb425b8a13039a 0x149402a847708e6))) (q (q (w 0xcac18f85af118e 0x1b742b98387084e 0x1a9428286d70216 0x164c14486db09d6) (w 0x165c58b45938322 0x36456445af8ad6 0x124c0a8802c8b63 0x231c1ab84b508e6)) (q (w 0x218415e41518a0a 0x132c27586288b67 0x62409c8a030afa 0x10040b5825d0afb) (w 0x149423984b70b66 0xb34195831f02a2 0x10ac2b985050afe 0x5460c885930802)))))) (q (q (q (q (q (w 0xd0428284c50f65 0x100436a82890e0a 0x42c0a8870b0322 0x1aac3c3818082d7) (w 0x17ac275807d0ee2 0x164e0c4843b0c66 0x10044638a3b0b66 0x1c2c38283410856)) (q (w 0x42c28281510e12 0x98c0c8816b0ae6 0x164c512893e8b6f 0x1c2438583410802) (w 0xc7c2db85250b66 0x1c142bf8505084e 0x6440a8816b0856 0x20d42ea41518216))) (q (q (w 0x1c742d088c682d7 0x1cd438884010ae6 0x22fa0c8c10b02a2 0x12dc01683571426) (w 0x24fc24c82f70a0a 0x1dc43e2873b0d72 0x178426e84eb01a6 0x10ec49382f90bd6)) (q (w 0x1c741a0813902d6 0x1cbc0c885250ae6 0x42c39a87110802 0x99445e410b82a2) (w 0x3f20a8c6e10e36 0x3f60a882ab04c6 0x2aa0a8c48f1615 0xd22055c269047e)))) (q (q (q (w 0x6fc0de847703fe 0x14440ed80ab032e 0x14f43ef8959133e 0x17ac2f184450b56) (w 0xa2421c87cf122a 0x1c5c0ff834e8157 0x15c44ad81f902a2 0x1c1436b82890272)) (q (w 0xe0421383250802 0xcac18580aa82d7 0x2ae20083b3063e 0x2ac36a8499069d) (w 0x5ac21c85eb0ee2 0x109c1d984ad0802 0x1c2a0b5c10b0702 0xfb43cb41918682))) (q (q (w 0x6241948634837b 0xfac5508634847f 0x28f411f82bd03f2 0x1c1438a88db0e2e) (w 0x18a2132c16b0856 0xd5c01480d9136e 0x225c44d8283008e 0x38409c857d0682)) (q (w 0xcb419288db105a 0x3e420083b307a6 0x109c0de826507d2 0x5ac08583810856) (w 0x9960c38a3882d7 0x3c13280fd07e5 0x10ac1d9840107b6 0x42c1c0816b0ae6))))) (q (q (q (q (w 0x9345128a6481fb 0x4e42b286ad04d3 0x1c1436b864d0512 0x9bc43c86a48507) (w 0x1b6c29e813909d6 0x10e405585eb0daa 0xecc25684010506 0x11cc07e83d30742)) (q (w 0x15cc4b38477037e 0x5ac213832b0a4a 0x1c12055c10b0702 0x1edc21c826f8932) (w 0x2140f4858d0a76 0x5440fc820f005a 0x18a20a8c3b30802 0x36401680790136))) (q (q (w 0x11c24c878f112e 0x17ac3b8857d0272 0x3841a080f9086e 0x5441348a03105a) (w 0x11cc23b81bf0156 0xcac19680fd07a6 0x15cc213874312ce 0x5ac29283a10856)) (q (w 0x42c1c083b30802 0xb424989408137 0x237424c80790c7e 0x1dc438882ad0272) (w 0x13ac35c84390bd6 0x1cbc1d9840104c6 0x26e04d810b0e3a 0x19c2055c4991671)))) (q (q (q (w 0x3f6407828709ba 0x42e3cb826302c2 0x15442ed815181a6 0x8440fa416187c6) (w 0x17ac24183ac82d7 0x4e444d843906ae 0xab623087328507 0x32e06580eb022d)) (q (w 0x28a207ec26301f9 0xb1c46b4117890a 0x4e40b080b28653 0xca4463835707e6) (w 0x3d44a341618802 0x1e5c48381550693 0x586295809b02c2 0x10ec140821b10cd))) (q (q (w 0x10a419d8035012a 0x100424283a90b2a 0x1edc085434f8652 0x1ca43278a2301e2) (w 0x3f43cb84dd1336 0x249c3db815081fb 0x3f439983411446 0x10040598aa9069e)) (q (w 0x73401640fd8136 0xbe43e884770a3e 0x1d54448874d0ade 0x1e5c06980f110ea) (w 0xa042ab410b8272 0xeb41ab892d05ee 0x24340fc82830216 0x4e43cb8485022e))))))) (q (q (q (q (q (q (w 0x249c18a82828217 0x4e406983a701e2 0x17ac3b880aa82a3 0x42c0a882ad1446) (w 0x108c16684010f2e 0x58407e84250a4a 0x3f61f9809b0a56 0x1b5c38b8a6d1201)) (q (w 0x26c3f380fc8217 0x58606c878481fb 0x45a0dec1bd01f9 0x14ec0364117842a) (w 0x79402187048507 0x34c01682830b32 0x283c0da824f0346 0x25410c82810436))) (q (q (w 0x165421482dd006a 0xca404d83a9090a 0xa0e07882e8812b 0xb6c017820703e9) (w 0xf8c03c8357075a 0x17843b887c51556 0x14ac1b881510bd6 0xca429284010506)) (q (w 0x4e407e8797012a 0x154295402f837a 0x1e5c154802f005a 0xbe1f981bd01fa) (w 0x3f404d8117120d 0x62456e4095805e 0x4e426e8590822f 0xb7620081518e36)))) (q (q (q (w 0x4e42c884cb02b9 0xa7c200811705ba 0x1540a8415d8136 0xaa4200815d005a) (w 0x6f407e8797005e 0x16f426e82d682a3 0x4d409880d70a5a 0x1f446e8181066e)) (q (w 0x45c3b885c50c66 0xb7c01685eb0bc2 0x241c0218341086e 0x1c1438582f30c96) (w 0x544373867d0e1e 0xbc14f888d012a 0x10041c681bd0f2e 0x26c3f3809b01fa))) (q (q (w 0xe041d48428805f 0x10944324095805e 0x256017809b012a 0x14ac3cb88c1006d) (w 0xe0419483db012a 0x1f1417b40fd805e 0x10dc42b85e106ae 0xab401b834101ea)) (q (w 0x14ac1d984010f2e 0x3f42128095005e 0x1e5a04ac3f30136 0x10e42f587710156) (w 0xe841d984010a56 0x2561f9802f012a 0x4e40f2861507c5 0x1f142f5853d0157))))) (q (q (q (q (w 0x2aa07ec4390bc2 0x9bc2b585971006 0x3640c140ab805a 0x290c35681bf00f2) (w 0x28f424981a308ee 0x2ab42fb807f0156 0x13343268667025e 0xf4c26683b301fa)) (q (w 0x98c15040ab8502 0x26c266838113be 0x56207ec02f012a 0x13406482d50256) (w 0x17cc2fa85bf0aa6 0x22a44be81db0e7e 0x159c2e28821089a 0x17ac2f085e5155a))) (q (q (w 0x2a9c38583411446 0x192c332870901fa 0x1b9c383867d0e0a 0xcac18f82810156) (w 0x100421489df0616 0x26c26683810a12 0x241c017809507a6 0x26c0178095079e)) (q (w 0x13626c85e6805f 0x1b3c32e8adb0929 0x55c0b040958d82 0x90204dc6510d66) (w 0x3d43b740ab90de 0x18c09e800c8193 0x93207eca8b10ba 0x271c08541178c1e)))) (q (q (q (w 0x2144ff410b8dae 0x1c5c4e3864d03fe 0x62095c6d70d5a 0x110411981df0486) (w 0x25f43dc842d159e 0x21fa00cc19503fe 0x1412097c223022e 0xfd2098c8c70972)) (q (w 0xc7c3f9413d805e 0xdec27b41518656 0x9fc236827482af 0x1acc51186ac82bb) (w 0x73c43a886882c3 0x59454541bd88ee 0xc7c0de815d08da 0x55c213804d0656))) (q (q (w 0x13611185730856 0x5761bd838715bd 0x2b7c02683a510d1 0x372026c15d09b2) (w 0x1343cb40dd8532 0x13ac351404d827a 0x90601781db8d8e 0x90e40187df0b69)) (q (w 0x13ac27780190e29 0x16242f18161105a 0x27ec22782430b4a 0x131425a8479037e) (w 0x231c282813106ae 0x10b44cf8ae28033 0x1a942d587df0a52 0xb0417e86750d5e)))))) (q (q (q (q (q (w 0x17ac2f180d701aa 0x10e45648a550b62 0x4ac227882d01c2 0x100400c83b307a6) (w 0x12d42824019805a 0x236c00c4243918e 0x54418f832b009a 0x15cc0ab84270482)) (q (w 0x9ec0af85b28033 0x9f2098c2990262 0xcdc090844b011e 0x1f5c3b885c502fe) (w 0x16c42f585e10d62 0xd040708437010a 0x23e14c882d1406 0x236c01681310766))) (q (q (w 0x6451e82411186 0x15cc026842b0802 0x109c4a7857e8033 0x109c19588e08263) (w 0xcac02f415f8afe 0x14940af894f0e86 0x25f20afc04d0032 0x20b450181ff10be)) (q (w 0x19d450d427b93f6 0x110c23f813b0582 0x29542d8825b01ae 0x2b2421687b9010a) (w 0x113c41681ff01c2 0x27ec13d83b30256 0x11dc007802d037e 0x4c4195831f02a2)))) (q (q (q (w 0xbc20081db02be 0x4ae00c8525009a 0x2c2a0afc3310b05 0x14940af8743042a) (w 0x289445185b282bf 0xb404783b30a0a 0xcac18f815108e6 0x904461815f0262)) (q (w 0x100400c85250256 0x237a00cc04d0856 0x23cc4a787430656 0x288a047c04d091e) (w 0x2140df81e90fde 0x7fc200824308f2 0x4ae3648a3d005a 0x96c22485810095))) (q (q (w 0x1ee44be87d708fe 0x10dc32285eb085a 0x7fc09583b307a6 0x19dc2008a3d005a) (w 0xd0435d86c70d8a 0x7fc058412b8d92 0x135c535824e82bf 0x57c01681cd10ea)) (q (w 0x6fc51185eb0fae 0xc7c095852508ee 0x23c36481310656 0x100436786bb0d86) (w 0x642b9804d005e 0x123c53b8574811f 0x3d429784788257 0x57e434824312da))))) (q (q (q (q (w 0x11b4545816510c5 0x10ac293815f025e 0x109c18f832b0ae6 0x4be026801902ba) (w 0xc7c09785250379 0x23c0ae84270656 0x73443a408f8032 0xc7c239847704d2)) (q (w 0xb424981310656 0x372097c6c30086 0x23c26b812f0446 0x10ac017804d0032) (w 0x23dc0fc897c8033 0x6407c404d8532 0x6842c2804a811f 0x11fc49a85530fae))) (q (q (w 0x288c216825b0bd6 0x1c2a025c1ff0f72 0x29cc325804b0256 0x19f438384010daa) (w 0x1a5438282230e22 0x23c0ae842702a2 0x10c00c802f0d82 0x1c1421381510d2a)) (q (w 0x64360808f02ba 0x8143ad4019805e 0xd42ca404b80fa 0x25f436e4035890a) (w 0xecc08c810b0f9e 0x17dc556844d1376 0x14141e9818f11d2 0xa0428c8325065a)))) (q (q (q (w 0xca40ab89df0852 0x13342008a3d005a 0x1ea2047c0190f2e 0x11dc13885050732) (w 0x277c2148519063e 0x23c5498525099a 0x643cb84cd0482 0xcac4a787e6811f)) (q (w 0x1334120808f155e 0x1822047c0190f2e 0x9043cb808f053a 0x18c545408f8032) (w 0xa043d6406390ba 0x18c0ff808501bb 0xdc00686d70e2e 0x138443480d301ea))) (q (q (w 0x10a40a88a73005a 0x4f446d815d0446 0xac07e410b811e 0x4f4085812b853a) (w 0x6f2085c019011e 0x574214832b063e 0x4ac097c525011e 0x23c00c813d0216)) (q (w 0x3f407a83928217 0x4f414d8113025e 0x3f604780190216 0x42e2668871120d) (w 0x14141c082a113bd 0x6407e84cd0216 0x2b7c08b87e68217 0x21d2089c4cd0446)))))))) (q (q (q (q (q (w 0xb453282070f3e 0x253c361832b0086 0x1334089810b0a0a 0xbc00c808f01fa) (w 0x3401281f68033 0x1a8a012c2210492 0x133c282402f9576 0x19ac14586c6811f)) (q (w 0x5f43aa8ab481fb 0x44e03e81808217 0x127c24e81df034d 0x4ae0d0858a822f) (w 0xfc0ff80610f01 0x91a030c08503fe 0xa54287412f847a 0x4f61c283368263))) (q (q (w 0x54603e82050f59 0x55e1e083c50b71 0x1dc412780d30225 0x279c2c786050342) (w 0x1ef419b415d810a 0x171409e818082bf 0xdf4282413d8e8a 0x10c0ff86de82cb)) (q (w 0x6f638c812f0d6a 0x17ec21d83170939 0x39a120c3470bc2 0x7ac0bf801b014e) (w 0x1d8404282438302 0x155416282410e8a 0x3ec1e485cf0ba6 0x4bc59f86ef0e46)))) (q (q (q (w 0x1c9a07dc4f10e32 0x16b412d819f03be 0x17ec1208781159e 0x1a1437787230b46) (w 0x4bc35a80430dbe 0xd1c41142418e32 0x17b43f185a715ae 0x3fc02785290566)) (q (w 0x5fc0f480d501ae 0x1d84042818103d6 0x3ec32982410e8a 0x1a14377872309e2) (w 0x1ad402186df0766 0x1cda07dc719025e 0x10c36f80fb0a86 0x3ee38c812f0d6a))) (q (q (w 0x90c09e830d0459 0x171416780850672 0x168c1d787450ec2 0x194c15980f1001e) (w 0x1c8c39b83c709f6 0x2cfc37f83b30dde 0x1ad402186df03c6 0x22e209ec719025e)) (q (w 0x8b6283850508aa 0x10ea120c085066d 0x4f2121c33d080a 0xecc07d873111e6) (w 0xb4513869281f7 0x1c6409786b50086 0x29e40d18a36827b 0xb4103813d143e))))) (q (q (q (q (w 0x141c28287190086 0x27436f812f0d6a 0x9c40f7818c827b 0x43c14c80f513a2) (w 0x167404e824f0496 0x6a410382bd0d26 0x1b7c021802d027a 0x44438c812f0d6a)) (q (w 0x4bc0d486b4827b 0x9c079800c83df 0x7bc0fa8a3f049e 0x4bc35a809d0922) (w 0x24c080843c804f 0x814025854d0bc2 0x18ec0b4856f0e8a 0x1c6403c80870302))) (q (q (w 0x3cc0068997027a 0x274078865301ea 0x1cc4069812f0d6a 0x1772013c493004e) (w 0x9c174404b900e 0x272013c12f0d6a 0x21e09786b510ea 0x14cc2a380a50205)) (q (w 0x20c0ef8451033e 0x44c24e849f0466 0x208415882b30302 0x17942d587710aba) (w 0xd04452843d0bd6 0x24c1d988608127 0x7e434286ef0e46 0x11438c813d004e)))) (q (q (q (w 0x21c04e80f10ca6 0x1cac09786b501a6 0x1141058730808b 0x4bc35a82e9004e) (w 0x11606a8534804f 0x442043c4310a95 0x34c3ad4027804e 0x2c540c04093827a)) (q (w 0x9c042869c81e7 0x1c00580f68203 0x5a659f86fe8207 0x1c641e283c101f5) (w 0x269a07dc0270d3a 0x1cc20f7c1050472 0xe741818413045a 0x10c40a1814f07f6))) (q (q (w 0x1034386866f0e72 0x9c34e8403081e 0x4bc35a816910ea 0x178421c84010222) (w 0x34c08081810e8a 0x754079422d8e32 0x96c4d3819f0f5a 0x24c0f782ae81e7)) (q (w 0x4f4342872301e6 0x3c432980270d3a 0x156c09786b502d2 0x6043a285a30ada) (w 0x49c0d30202 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(7,14966702233),(9,786519),(10,1017936125963354250),(11,309515236545801054768156917789),(12,133605495619799),(15,563003285842878523),(16,139104932790476),(18,589315982734222566295573029002),(19,16241778802),(20,999917328870269063),(21,133603213631623),(22,1425454),(23,56221765911549398990848047),(26,139104395788476),(27,9150666046528579223649),(31,31339772772399),(32,116561923940489),(33,106115153797167),(34,123615100178949695544049670),(35,4612122917624391098390),(37,1292595221972467726),(38,477901378903291323094206783580),(41,14362574876),(42,1004403328727646255),(47,132506990665936),(48,62126769496111),(49,1094478076094898315),(51,1094495120404078731),(52,4169432588351825109009),(53,73148203422956718444920966),(54,1288149350664855574),(55,1094498968963309715),(58,35737819283503),(63,139104933011623),(67,986406528176251014),(68,73448995856160250357997706),(69,11678122127),(70,1139534965237194939),(71,136905506881749),(72,63140865388219903148654454255768895554),(73,1819587300499013720),(74,623987673119892091971343695919),(77,41377089597773755589396955371334352910),(78,1982678),(81,12885426231),(85,450657327019051877168899915790),(86,74961592138866218084008086),(87,127242468005662085500534803),(88,166029477404714),(89,16644571200),(90,1135026965348057115),(97,96768768483467),(98,124259512213643),(100,8966085996559346221191),(101,65289927079803932852248712),(102,1094495120471548039),(110,851216066922332174),(111,138555177189553),(112,12215058456),(113,1491059),(114,436899747497435195),(118,9298275989428407902297),(119,118207768879242),(124,14631223386),(125,1089933787959525401),(126,837755300987322429),(128,16241278991),(129,117657945956491),(133,1288131758479073302),(134,14631485530),(136,2031858),(137,19193315345),(138,5792966772361025167496),(139,61146921975063847792725458119500890146),(140,1080969473349263407),(143,10201489432),(145,942176),(146,1982560),(149,752127529204236302),(150,72846562326914368288661702),(151,1982519),(152,14020088509750529499165),(157,216198623455821838),(158,16241279040),(166,4612231007314721120316),(167,9335052420824926757018),(168,508942496047480849),(170,1117014765660586081),(171,123314123386405014953541657),(174,55312525679948288034725905),(175,166581380890638),(176,1585399022444314678),(177,103366643605651),(178,136903694917843),(179,166029410197518),(180,16242098290),(181,8892402596457726746766),(182,1071957328440713386),(183,1134992872366907451),(184,1117025760777003143),(186,7017998479299053705291418459914246),(188,1085490119501545617),(189,436897547735842830),(193,2213875024314650247182),(200,1080983763846643793),(204,34458075451054643992690706),(209,1004403334030155942),(210,138552827887740),(211,36271648864101102147436578),(213,1071953480082661511),(222,1089933789570146351),(225,1062973771840176302),(226,117660630597718),(227,123315045737123898500644930),(228,842270998598467723),(236,25942769225122153660684405521167855167062856146970),(237,12483739706),(238,1135013221453136017),(242,1414180314800414770),(271,74957828291419568188260376),(276,1099011914909302966),(277,1090000867162538158),(278,1089954130602688597),(280,16913186940),(282,193528878342224),(283,1139547609419432119),(285,37480722217142522764345388),(287,3914935905303500730248842659455035),(288,183623811121199),(289,193520556793933),(290,1121529913449144499),(297,122610244124758),(299,157234122432526),(300,9150449851754151936057),(302,106115490046130),(304,684603224963620951),(306,106114617417881),(307,436899197002948622),(311,1288149346638323759),(313,12282372246),(314,1135043461848514738),(321,118209782341785),(326,29058351118),(327,8154375214670621786268),(328,981886983817609243),(329,106394770402113081545195617),(341,991328),(342,16644964464),(346,12953264273),(361,842269348726972551),(363,12027736550504451858438),(368,1288077326143430681),(372,12282355862),(373,8191327264458147504329),(375,15637995654),(377,9150589446846235230297),(383,1486237360156401674),(388,1117025761448353839),(393,122609975738458),(396,16644177936),(397,842273747645841542),(400,1135044007845879985),(403,15906709713),(420,8191327264457543311495),(421,9335174031210079502488),(425,136352395354159),(426,136352395354286),(428,127557778718873),(435,9298276008122253246514),(437,132506118004918),(439,120410147537030),(440,12987624852550708895836),(441,8966194082950402990227),(442,1121514516997415062),(444,596752388752168830615831494801),(447,111232981865750740874043440),(452,53332153073678),(455,100617259712559),(456,1121530462600880311),(457,1139516821147672726),(461,1121530463943147702),(476,544755279586764154399802687632),(478,136353804386393),(479,8191340772507713200275),(481,15975704609030874193934),(486,119311441690777),(488,1094495120471548102),(490,21543215118),(491,133605830647955),(496,9335174031209609765079),(500,122058744193121),(501,12953297041),(502,136354341593271),(504,119861130215514),(505,16644784218),(506,16644522042),(521,508960090112778262),(523,9335174031210079535255),(524,139103053766856),(525,16107069552),(534,4169450602750603173935),(551,16912924796),(553,1621361843598311496),(557,16242311280),(558,4169401060405856059451),(564,8966117539901095993546),(567,1753270),(568,1414199006430904349),(576,132505379938449),(587,508966138500882520),(588,157236270161967),(592,132506990543024),(601,13614161041142954975246),(611,118210050842771),(612,1117025761448353966),(613,53332488175633),(616,544757697290689817830759743628),(618,1094495120403964043),(619,133605092679827),(633,133603213631663),(634,7969961829224555110547),(636,111605128052750),(638,1139544860908814445),(646,4612208489316584456252),(651,134706416558269),(654,9664389136),(657,56523849801464234482458638),(660,14351864145614343323654),(661,2031712),(664,36574175444400738629328943),(666,15089733908562725388294),(667,1842027226665943074),(668,4464621021529241034799),(670,3547451),(671,8966104026351018393747),(674,1094498968694833299),(676,1094498968694874259),(679,4169256925423617753102),(686,3547417),(687,157233853964305),(689,3416349),(692,3023135),(699,247615514018863101733507317766),(700,14499591248083033849922),(701,3187015),(707,157233853964302),(709,216198623187353614),(715,3416379),(717,130857051578507),(718,12953551023),(719,3350845),(725,3547457),(726,14942313105852063088706),(727,86749393237972751969910843),(728,4169401060403439853593),(732,15052993570294320398402),(733,133605831188693),(738,3383631),(740,3481935),(746,1558296054712582203),(747,999920078253867213),(750,1504264404458881038),(751,133605831123122),(755,1099011914909311159),(756,43985431379982),(763,139104933011633),(764,40686628061198),(767,139104597450972),(768,15089999657227778498594),(775,119861331779735),(776,1135039063466459306),(777,1032515441575152628765896966170),(780,14161469587),(781,1139540462862344379),(782,14362787926),(784,9298276039463033012434),(787,136905573965977),(843,9335174031210750632136),(845,76473745663681218024734920),(848,999917328870719511),(926,783705507583754289),(928,1504264404458881094),(929,14832836817),(930,3383583),(931,2629919),(934,136349643227225),(936,157784281153584),(938,157236270161942),(939,10552654622728702066710),(941,292764765326065678),(942,12282380465),(943,102261024579611),(944,3383599),(950,119311240405195),(951,1094477526070509718),(952,3547423),(953,102816082608270),(957,100617059246215),(960,1441214007528063023),(962,211692274780913678),(965,1753209),(966,2031830),(967,157236270161934),(968,13577312604388260847663),(969,16644751542),(971,2031798),(972,1094477525801844870),(973,14630723674),(977,725165861937872960),(978,139104396050640),(979,136904768675993),(980,1139547611231568050),(981,1139543212849643722),(982,292766964349321230),(986,1121530463808848073),(987,3514721),(989,1360178899841269774),(991,157786428899408),(992,37782916774043986845720624),(994,3383643),(995,2892123),(996,2580767),(997,102814874558598),(999,3579082729848245289008),(1000,3481903),(1003,3547439),(1006,9335052420824927125704),(1007,3416445),(1009,14315123807345938333762),(1011,139104933011672),(1013,16711876775),(1014,103366643826827),(1020,292766964282212369),(1023,8191340772507713495179),(1025,3416411),(1026,1139547611231748312),(1027,2744607),(1034,119857237196827),(1037,102265051201563),(1039,1085498366644265136),(1040,3481969),(1042,1071986465096032395),(1043,138553096110173),(1044,138554573168849),(1046,16107618416),(1047,6494024117452704669832),(1049,981884780365078567),(1051,247607957051759257103510880262),(1055,130857051480203),(1056,139104396001450),(1058,1360165705768886314),(1064,102266796662923),(1065,1094495120404332698),(1066,999917328870465671),(1067,8191349782456284315798),(1068,132507124990160),(1073,1094477526070542490),(1076,133603213631638),(1077,8966117539351138853014),(1080,136905573982409),(1081,999917328870744214),(1082,118209782145162),(1085,999919527894032538),(1086,851278746333962378),(1087,1094498968359362743),(1089,37782510941183410327478320),(1090,1292566082363932698),(1098,436897547735482382),(1099,53332219740177),(1100,157234122432534),(1101,3579082731499056414746),(1102,911224823001645758592762781710),(1103,194069171617862),(1104,436897547735875654),(1106,436897547735482390),(1107,136905506873557),(1108,1657386792527921249),(1109,1139547611231781084),(1110,1094477526070411403),(1111,132507057684680),(1112,118209782268039),(1114,12953321617),(1115,1121528814340210864),(1121,106115422724249),(1122,1094477525802115206),(1123,999917878962176200),(1124,23689642006),(1126,999917878962176135),(1129,1071986468854644940),(1133,1974494),(1134,19193348113),(1137,12282380423),(1138,436899746759131150),(1139,53332488568849),(1140,136905372827856),(1141,43985162944526),(1144,157784281153592),(1145,16712081624),(1147,103366643810479),(1148,9335137999664281501900),(1152,4169432579004432842800),(1153,1558314196654506013),(1160,8892402627796627103889),(1161,1139544311555875029),(1162,4612208489316651565116),(1164,999920078253678731),(1165,990912328639144075),(1168,1139516821147566234),(1170,9335137990867450216649),(1171,436899746758737942),(1172,139104395927753),(1175,1121530462466654360),(1176,103366643654795),(1177,6369280803736230665563365718851643),(1178,133603213631654),(1179,297140974715023048830643175458),(1180,121510733349021),(1182,138554573168861),(1184,1071957328373358734),(1185,30225064158939170161836042),(1188,1139544862318362829),(1190,120410751983816),(1191,136903762043084),(1192,136903761952921),(1195,139104127451336),(1196,1441220604597854264),(1197,1441220604597854256),(1200,136904835760332),(1201,34458075464566542386429970),(1203,121510599155912),(1204,139101174456480),(1205,1094495118525128843),(1207,1121529913046393045),(1208,8966117539350199099539),(1209,1094477525197996179),(1211,1080966175620202523),(1212,1085498367650955409),(1213,1089990971155439762),(1214,508963939007823920),(1216,138554908754137),(1217,138555177189608),(1221,1116992773347090489),(1223,102816284008602),(1224,37782510941179012280967216),(1225,14020088505352482938909),(1226,9298276025712023183453),(1231,14020966716625669070901),(1232,117269494144196338226946082),(1234,1441187618846318617),(1236,1071986468384489611),(1237,133605831155925),(1238,16712106151),(1240,103366643802266),(1241,999920078253801619),(1243,936836693155233932),(1244,8117414157133615882380),(1245,8597119583838905966732),(1246,1139547611231699126),(1247,8966135553747701547142),(1252,175934544551984),(1255,114912589840528),(1256,98416425255046),(1257,8966135548799832473746),(1258,999917328870326406),(1260,1094498968963571890),(1261,2028404386888390116771249403281414),(1262,73450582456316567458594962),(1265,1017935025579573418),(1266,1585335794821431325),(1271,9187564047075276095689),(1273,14362869824),(1275,16107880560),(1277,12886392896),(1279,2398328961401165651982),(1281,1491040),(1282,824256600088977543),(1287,139104396050608),(1288,8966117537147685855366),(1291,1017933375103950986),(1294,53198639723788536736989320),(1295,138555177189543),(1296,999920078253432971),(1297,193521630584924),(1298,16443531443),(1299,139101174456496),(1301,914332989407846546),(1302,1004422028345139366),(1303,12282355735),(1304,8191345281055680061597),(1306,981896331680506002),(1307,1049460773465284818),(1310,1818799),(1311,1071953480082833547),(1312,133053390708902),(1313,130857521504398),(1314,1121518367436062921),(1316,139102986543292),(1317,1080963972637270070),(1318,1491031),(1319,112163810410637),(1321,193521630584920),(1322,508960090112999471),(1323,102265051635847),(1326,1134986279256858705),(1329,1121528814340014225),(1331,7584137297),(1332,1071986468854382766),(1334,79172421288017),(1337,118209782366361),(1338,15973703895),(1339,133603213631665),(1343,123615100178949695544115210),(1344,133056880804010),(1345,999919527893885067),(1346,1085463728873414798),(1348,133056746307754),(1349,1094478076094898346),(1350,102816619511955),(1351,18777373889419200718953653516160606242),(1354,1089992619617501354),(1355,1017916331868340363),(1357,436899197539819542),(1358,138555177189617),(1359,157236001824782),(1360,4169428081451716706321),(1364,119857236893723),(1365,1288149350664855566),(1366,139104933011688),(1374,2951812344557387202574),(1375,3357573160184586780689),(1377,1094495120403939478),(1378,1094502817254269082),(1379,1094495120404390089),(1380,508960090381213718),(1381,183623408468015),(1383,1441214007528095791),(1385,83022188437600),(1386,138554573168781),(1392,1288079525166833681),(1396,601710797078850408706309669009),(1398,19194372122),(1400,12987070839973862924305),(1415,14020088509750865256508),(1417,139104395854000),(1422,19193520150),(1424,136905372844225),(1425,157236001628185),(1426,1504251209648308238),(1436,12282150958),(1437,12281298967),(1439,1982551),(1441,824242854582960266),(1442,131951059804241),(1450,136905372844208),(1452,1121529912039489715),(1462,1085498366040285360),(1464,9298140877039728304144),(1472,134702188167317),(1475,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570227 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b4049833f0b59 0x1c8c21e84390622 0x1d142f087190dde 0x24e06981010302) (w 0x3ec0de88f30e61 0x194c08880930766 0x4bc35a816901e2 0x276a049c0270d3a)) (q (w 0x7a4053804f0036 0x1f5c0c0817f03d6 0x214079c2330ee2 0x1bbc39182b30562) (w 0x9c34e813d0d0a 0x1c6421e85eb0b56 0x42417180328203 0x39c12d82af0472))) (q (q (w 0x142a089a10ab2 0x2a7c00e80510a52 0x90419a817f014e 0x4040fe8085163a) (w 0x16ac3b8855d0b8a 0x1c8c21e85eb0bc2 0x1c6409786850dde 0x16013869d027a)) (q (w 0x140c4a7848b1301 0x27422b84ab11e6 0x1419d811103f2 0xce4a788f2803b) (w 0x29c00d804f0a69 0x2c740bf81eb03d2 0x6e04287450ec2 0x6c2d186010561)))) (q (q (q (w 0x1c8c2428739038e 0x1a7409e86850dde 0x1c64002833f004e 0x1c8c300404f803a) (w 0x71c09e82b10d0a 0xac414085210e72 0x4f438c86ef0e46 0x10fc42040518802)) (q (w 0x71c0df8739014f 0x168c3b0801b03d2 0x1bbc391804f00a2 0x9c34e80850d0a) (w 0x7438c8005067e 0x16ac07982b2800b 0x1421c87cf0bd6 0x1bbc3918085003a))) (q (q (w 0x1a7409e87190d0a 0x23cc0884005804e 0x14c2002c0050766 0x3cc158401d8a72) (w 0x5f2027c5ab0566 0x14606a8105014a 0x21402785eb0879 0x1a14377872301f6)) (q (w 0xd0434e81bd027a 0xdd432987310e32 0x24c002809d0222 0x1609786b5004e) (w 0x5ea013c0850bf1 0xa0427e40938682 0x16ac41082b10f22 0x7fc21e85eb0bca))))) (q (q (q (q (w 0xa3c54440a58682 0x15602a86d681cf 0x3ce20b83e10fcd 0x140207dc98b04b1) (w 0x42c3604101946e 0xc74469406d80da 0x6a40d1410988e6 0x4be20586128217)) (q (w 0x10e209ec39502f9 0x11f424b4169880e 0xed41db85b882f7 0x75c11c8836833f) (w 0xacc02881050022 0xfe2008c181020e 0x2a5a028c3f71456 0x441574105887e))) (q (q (w 0x41e0d4824a8023 0x7e410387ad0db9 0x124c0fb81f100f2 0x34c14081070492) (w 0x174012410785d2 0x9f4249824903ee 0x72c174810704f2 0x41e24981f2804b)) (q (w 0x68e33285d50cb9 0xaf20dec1ff03cd 0x1f2423841d58642 0x79e271800483af) (w 0xb3402082f10131 0x7a62d18ace8083 0x7be58981b90f49 0x27fa01cc039013d)))) (q (q (q (w 0x6c43b9409f84aa 0x7ce0e5849303e6 0x7de102875111b9 0x8b601680430249) (w 0x41612482230209 0x3d411cc2230139 0x46405842418636 0x149441481088163)) (q (w 0x9261918a4e848f 0x90411181cf014d 0x253c4a880f6814f 0x18dc14a87f884b3) (w 0x9a636d872f0cd6 0x29e11180a71539 0x90213dc37d06d9 0x2a22082c02d020a))) (q (q (w 0x292418f832b039e 0x2582147c00704b2 0x134c28385210912 0x884120828f0a0a) (w 0x73c07342a18446 0xa3c28282a10a26 0x90411082231262 0x2640f3826881cf)) (q (w 0xc9c0dc81bb056e 0x17403280571512 0x260c0e7893104fa 0x904069822301ce) (w 0x7fc3714057820a 0xc7c54a40e78e6a 0x1c28b850504b2 0x3c21880f684d3)))))) (q (q (q (q (q (w 0x141213ec0071232 0x8e213dc97b04f6 0x9a413e827b146e 0x4140f1805704e2) (w 0x141c11182210482 0xa3e28a8a808473 0x1494147843f0c21 0x15c13885050472)) (q (w 0x1c2a11cc223014e 0xa3e38b866d1536 0x78c11682a700ad 0x1b5a116c223020a) (w 0x2c74209874503d2 0xecc116829b051e 0x9f414080d30472 0x78c02b827104d2))) (q (q (w 0x88412080a7020a 0x2b3c36d41e98446 0x2c743a281e70b46 0x7a414c845b0443) (w 0x41402b828101a6 0x2b2a02bc223014e 0x1c5a053cb1d100e 0x209a082cb4514da)) (q (w 0x18420a0c1490282 0x93a0f4c525039e 0x287c127422d80ae 0x274211cc0570446) (w 0x15c0c6893102e2 0xae415b83930426 0x88c14d859d001e 0x906111830882e3)))) (q (q (q (w 0x906120859d0059 0x1324292820702d9 0x8e4111824104e2 0x1e43c2416d82e2) (w 0x2a3403b81bf0082 0x3dc081818d058e 0xe84267829907b2 0x260c283850304ba)) (q (w 0x75401681b50362 0x93406981a111c6 0x5b412581a9001e 0x58e0b1800c8083) (w 0x238c020829b0fda 0xd52020c16d049a 0x5b412580410352 0x149453a80188083))) (q (q (w 0x5c6103810a82db 0x63624b84470125 0x1e2a120c4070995 0x1cd212ec4dd0626) (w 0x94a134c43b0682 0x94e550870509d2 0x18d438b87150402 0x149459080430d86)) (q (w 0x10415283eb005a 0x184213ec2b702e2 0x140c08184b703a2 0x37c10a824b049e) (w 0x149413e81b10372 0x37e0b8800f0082 0xfac39e82530c69 0xa9436187170e2a))))) (q (q (q (q (w 0x23cc0dc82b70086 0x5c401683a10a0e 0x2afa10ac04101be 0x1c1431a81bf0e7a) (w 0x10c30886c30e2e 0x1040b8802d0a4a 0x12dc15283eb16aa 0x6c42818983056e)) (q (w 0x854126824f036a 0x10429280df0862 0x6c42fb8a4081bf 0xb843e481e4842b) (w 0x193437b86670e0a 0x11941fe80430d86 0x24bc43e84bb1156 0xe8426681030696))) (q (q (w 0x92c1278a410436 0x8dc0b8800f005a 0x85415b829f0502 0x8aa081c0df0082) (w 0x40c4d6807f0a2a 0x5c406f8215056e 0xb41a980df8082 0x4f4481410382e2)) (q (w 0x4f63e287450252 0xddc49b41e58b46 0x4c44cf851103c2 0x158430b815b02b2) (w 0x1a0438f8129027a 0x137c27484e5052a 0x13a40f286db0816 0x9e013802c8263)))) (q (q (q (w 0x1f2a09ec345066d 0x1dcc4c78053035e 0x56659f8223071a 0x5640adc0850059) (w 0x1f2c029415980f2 0x14e59f838d0056 0x72c06987850059 0x6fc49a81a1049a)) (q (w 0x88c0ac805310c6 0x14e0988b3f149a 0x1c52098c4e90d8e 0x7520acc4e9003e) (w 0x1cba0d7c2b90536 0x436274810d02b2 0x56638b873d0b15 0x1c420eac1d71131))) (q (q (w 0x9ac1f281a30516 0x2aac2b585971006 0xc8415b41a39552 0x786116824a83af) (w 0xd220f2c37310d1 0x782115c2cd129e 0x10c4234422d835a 0x9f626684bc84a7)) (q (w 0x58a043c009010d 0x65c4a1406380c6 0x30606084f482c7 0x41a147c2c906f1) (w 0x13c40aa41078396 0xa5624788f882ab 0x5fa147c34d051d 0x1ee03d81fd0ea2))))))) (q (q (q (q (q (q (w 0x72214dc3d30199 0x12c0c041c98292 0xa7e08183ec8097 0x93412580d30255) (w 0xaf410a829e8257 0x3ce079834a842b 0x22ac34b8019125d 0x149c17a80f308be)) (q (w 0x290426687e7155a 0x1f9c087829f049e 0x78410a824f1482 0x75439740f3853e) (w 0x794293410f8cd6 0x10c03f8124842b 0xa7c06f802d01e6 0x3ce14f80df147a))) (q (q (w 0xa92092c1711479 0x3410a86c3047e 0x287c06f82b7057a 0x1c5c14f81b1035a) (w 0x3cc01680430e2a 0x93423583be81bf 0x89430c806f0a4e 0x40c0d68a1f001a)) (q (w 0x37c382829f01e6 0x2742037c02d0086 0x1bc125824f15a6 0x49401680430e2a) (w 0x253c51289e280df 0xc1c129812b00ce 0x113438285030a0e 0xb439e815d1542)))) (q (q (q (w 0x1c54037829f147a 0x18d403e871714da 0x1c5427486f703ce 0x37e08183e90d86) (w 0x287c0ac80d310d1 0x3cc0168043010a 0xa7c06f81e10342 0x10606f8041147a)) (q (w 0x5242b5812f0e09 0x34c4568b1d0242 0x199c50f823910d2 0x75c02182810e3a) (w 0x78403780f3005a 0x10414f81af0312 0x1be14f81e10352 0x104079820d03b9))) (q (q (w 0x75433340df80de 0x22d410d80d30312 0x496361824b049e 0x1c7409281b103b9) (w 0x1bc06f802d0086 0x40c46d80f30082 0x285c41f81f28083 0xa242d7878e8087)) (q (w 0x37e0f48a1680df 0x2162079c48d11a5 0x1232081c4870212 0xb2c21888d31226) (w 0x43c1fa41098a4a 0xd9c1d680d309ba 0x1c087c17705b6 0x11ec00a805b146a))))) (q (q (q (q (w 0x43a092c4310a4a 0x744003859b00b2 0x43e0f18525024a 0xb4092c20b0215) (w 0x10411182a3021e 0x86c4b7891302da 0x3041ae84bd0716 0x4244d582c90bbe)) (q (w 0x192c06c86aa8183 0x25bc06087968213 0x43e15181728183 0x4be322825f0d99) (w 0x56604a80850345 0x57655488851555 0x4ec04d897d1029 0x11ca0b8c119010a))) (q (q (w 0x20bc1248077065e 0x11340c781711376 0x1de0dc81bb037e 0x2ae33280ab0ce5) (w 0x205409481091591 0x184c511871c82e3 0x1f442f081ed1066 0x5fc2b5856f0e8a)) (q (w 0x1e404d80ab02e2 0xd941d1800d0062 0x7a413884c3074a 0x1dc15b8281054a) (w 0x91c016800f104e 0x18440df84ff0fd6 0xe6c0dc81bb0a4a 0x208444e40778862)))) (q (q (q (w 0x288c2f085e50b8a 0x280c04d80ab8a4a 0x1cc56a88d282e3 0x2dc41008abc82e7) (w 0x101c07341a3968a 0xfac0258abd0212 0x20ca073c3410346 0x1dc40f6817f07be)) (q (w 0x11f445486050fae 0x5c407382f908e6 0x1dc50180850136 0x18440df81bb0372) (w 0x10c4292800f005a 0xf7c0844077889a 0x18143b8817f0302 0xbe4239847d1152))) (q (q (w 0x42420380b48137 0xd0404d804b0bd2 0x20b2025c82d1406 0x14940258a030156) (w 0x12e21880df0862 0x26e5c0854501a1 0x18d4144813903ed 0x1c7438b87a30d86)) (q (w 0x2a82073c1850e0a 0x1b3c3718109840a 0x2dc407c84070e5e 0x1bc36e40ab8156) (w 0x5c639a870b0d92 0x6140c380e70156 0x3bc08d811d0136 0x37c1cd80c10096)))))) (q (q (q (q (q (w 0x290c51f80790862 0x1dc0dc81b50376 0xe6c292844d09fe 0x26e03e8b8680ef) (w 0x1494197832308e5 0x1e404c809a8157 0x39c104809a81cf 0x141c4a782470156)) (q (w 0x6dc0fa409b8862 0x149403c809b0366 0x161c22386b08137 0x38441687710126) (w 0x20b2073c43d0bd6 0x280c073811d8682 0x141c3d383b30096 0x21440e8404b8136))) (q (q (w 0x1f5c01c80b08137 0xadc0c784390bd6 0xc43eb88448073 0x7e40d881b70bd6) (w 0x5dc41380390872 0x9c44628277019e 0xe7c261809b044e 0x141c1d983990742)) (q (w 0x3cc0df80ab1406 0x10c42928611048e 0xb400780c102da 0x253c28340398096) (w 0x1e5c03b80388097 0x3411684d88073 0x26e0f480778bce 0x4ec3ef850b0169)))) (q (q (q (w 0x21405881190b12 0x5dc413818f136e 0x2ac23e859b107e 0x3cc53481d10546) (w 0xb40b68525048e 0x26c00780cf0082 0x10c406080390a92 0x26e2928611037e)) (q (w 0x178428582690e39 0x2d62b587450fbe 0x39e555829102fd 0x22c208cc25d0e1d) (w 0x68e00681878352 0x2d423e8475039a 0x28bc03640b58a4a 0x37c01c8549016a))) (q (q (w 0x54a036c4310136 0x209c03640b58b36 0x5cc0bb406d8862 0x1b40a9c10f0326) (w 0x2d4060816d019e 0x37c15185250a92 0xe4020809b0862 0xe601c809b0506)) (q (w 0x1b606f82e90451 0xe94036409b801e 0xe426284bd0862 0x744111879680db) (w 0x17ac3eb80b0816b 0x209c0c78371136e 0x104151852b02a6 0x7a42cd883f0452))))) (q (q (q (q (w 0x6fc28280ab016a 0x1494308824701e6 0x26c0678399097e 0xd940608431074a) (w 0x1314036802d097a 0x1da01cc16d0072 0x40c019406d8a92 0xce21880390a4a)) (q (w 0x1de1b282270985 0x17ac01887d70f75 0xa3c149808b010a 0xb641cc83a51406) (w 0xcc16686210076 0x6fc0368077001a 0x40c060801503a2 0xb400784310a4a))) (q (q (w 0x5bc0ae40158072 0x27ec018c085012a 0x2c8414782a30772 0x13641ab83990746) (w 0xb40b6822913a6 0x149401c8103059a 0x3c060800b019e 0x10c400a81cf037e)) (q (w 0xe8c14780308067 0xc621883570732 0xc401dc04b0c41 0x10402a82a302ee) (w 0x6fc0e780590066 0x33c2cd802d02da 0xb3422c800f0016 0x149408180c1002a)))) (q (q (q (w 0x562018c0390862 0xd5c1cc83a3051e 0x12c13a86210436 0x22b41518177104e) (w 0x166c016816d0082 0x1164007800b019e 0x10c408180c1059a 0x11ec02d82f90072)) (q (w 0xce00a85250062 0x43c04a8aa90bd1 0x2c845ac819304fe 0x214096833b0f2e) (w 0xd5c1cc83a3051e 0x33c2cd802d02da 0xb3422c800f0016 0xe421881030182))) (q (q (w 0x1494018847b05f2 0x116401d80150066 0x149408180c1059a 0x141a00ac4310072) (w 0xb3426c8459103e 0x10c10580c10452 0x10c401c8103002a 0x54105810b0a4a)) (q (w 0x6c451640158072 0x5c438b403191e6 0xe609c81188067 0x1494166848116d9) (w 0x10e141800e8077 0xa5202cc399046d 0x2cec452405b8206 0xd0409c874d003a)))))))) (q (q (q (q (q (q (q (w 0x2cc1fa825d09ba 0x1b6020852b055a 0x229403bc0851675 0x1e42045c341031a) (w 0x2a3a04ac4990ad2 0x178424e89a50486 0x15bc3a288210b46 0x28bc3ab409b8682)) (q (w 0xf0404a802d0136 0xb3409c82df0116 0x1c3c37087330caa 0x1b3439686f10e4a) (w 0x10c295806d0d0e 0x10c402d88d308fa 0x68a02dc0410a4a 0x122423981c3060a))) (q (q (w 0x3043cb854900b6 0x26f202dc525002a 0x5402d827d00b2 0x9f41cc850480b3) (w 0x1e5a00ac015099a 0x16e02c80150bce 0x12e412680150f2d 0x2ba202dc3a500b6)) (q (w 0x21fc3cb406d8a4a 0x5602d801500b2 0x4e42278241170d 0xbe501802f01f2) (w 0x11a02cc09f0c99 0x224128405b81b2 0x14940d4894110ea 0x82429281aa8113)))) (q (q (q (w 0x119c45587968117 0x2240b6852503e2 0x26e10480c3002a 0x1e5a055c0eb0229) (w 0x22404d81b5155a 0x280a04dc2090186 0x39c3a285e11446 0x2c641382a711ee)) (q (w 0x2d60e587cb12e5 0x11c060c0d90d49 0x113c07c80e100de 0x33e218811d03b6) (w 0x26e406580730799 0x280c067803d030a 0x10c405880b50546 0x22c006808902da))) (q (q (w 0xf604d82090186 0x143402382890181 0x113c07c81db01c2 0x131403980990676) (w 0xecc3cb89ad129e 0x1cc3f5879680e7 0x6cc21880ab1406 0x28741ac818e80e7)) (q (w 0x41c0fa81b300e6 0x149401e80791486 0x30c045800d0112 0x224416809b0412) (w 0x1e5a01ec2090186 0xf40bc803b114e 0xee10480c30112 0x22ac453887112ad))))) (q (q (q (q (w 0x1e5c01ec16d099a 0x16ac4e489b080e7 0x132c2f581db0242 0x1f42038af100de) (w 0x20b45c38a03040a 0x1cc4fd844f01f2 0x1b0a044c03b0862 0x1c5431a87170212)) (q (w 0x1d32045c7050dae 0x2a8444b872f007a 0x26e10289910272 0x42c12581b90489) (w 0x26c18c40ab8352 0x414156843107e6 0x22c05580b307ea 0x10c4044804309e6))) (q (q (w 0x1e5a01dc03b002a 0x2d52044c03b024a 0xec044820b0a4a 0xa8c25b85fe8077) (w 0x2260da89350496 0x218c3e581ad0191 0x129415382a308ce 0x5b42928089141e)) (q (w 0x1bc0764089802a 0xe444a408b85e6 0x14ac1fa80850116 0x283c25284671516) (w 0x10f201cc0550a4a 0x1d1404285e10116 0x14ac04dcb1d07ea 0x93c49a803501a6)))) (q (q (q (w 0x22401c81b508b2 0x54218879700aa 0xd601d800f005a 0x14ac25b85ff0135) (w 0x9cc53b875d01a6 0x1e5c007802d00aa 0xec00a816d006a 0x11dc0df813a806b)) (q (w 0x128c291876d0242 0x12dc4a78487005e 0x85c2818507010a 0x54218852503f2) (w 0x22dc01e88a708ae 0x3c016852513f6 0xbe01a84570076 0xd4017803116a9))) (q (q (w 0x121c025402f8a4a 0x4ba018c45711d2 0x1d6c3d68a5d0512 0x29dc04280d30a56) (w 0x3c0fc821704e6 0x1e6c037872e806b 0x22c21c899509ba 0x1d142f083f5010a)) (q (w 0x93c29580d3163a 0x12a404481b51516 0x10c42928467006a 0xb402a81ef001e) (w 0xbc19d80310076 0x115c3cb4031802a 0xbc19d805f0062 0xd40258796806b)))))) (q (q (q (q (q (w 0xcec02f84870062 0x7fc416402f805e 0x101c07c403193f6 0x195a01ac82d085a) (w 0x1ab201cc6b9013e 0x17ac0b0404b80b2 0x1a9c33a8407009e 0xd422180750d56)) (q (w 0x27ec01880390096 0xb403980850862 0xc6017803b001e 0x153c00e84490e59) (w 0xd040ff80851202 0x4bc23e8094806b 0x4ac25b82230a36 0xab40ff83f3006a))) (q (q (w 0x1540b68431010a 0xbc00780150a56 0xf401d802d0062 0x92c1d087ea806b) (w 0x541c884b7049a 0x26c1a082ac802b 0x209201cc0550a56 0x123401c88ad039e)) (q (w 0x21d426084d90596 0xd429280d3074a 0x5401d802d001e 0xc4126802f0062) (w 0x744ca843a807b 0x7fc1a083c30bd6 0xe406980850066 0x5401e82230a56)))) (q (q (q (w 0xbc0188055006a 0x10c401d800f005a 0x54020836a802b 0x7c40da8358803b) (w 0xa9402085250396 0x3c10382b704ca 0x540208073002a 0x540208072805f)) (q (w 0x11dc17c8a548063 0x13040368271005a 0x14144d683b30732 0x2c3c28884c508fa) (w 0xfac15b8281054a 0x178c3ef85250426 0xc43cb882d1446 0x101c00a8041003a))) (q (q (w 0x1a4026802c8067 0x111c32d86a30782 0x4cc16a82d10aee 0x1abc35882670f1e) (w 0x237409e88e70cea 0xcc5c3855f00fa 0x17ac2f087710b8a 0x20b407083411446)) (q (w 0x104017801d080e 0x10407c401d802a 0xbc00e844e805f 0xc400a80410862) (w 0x5600a80411406 0x2e1c0ed8ae10059 0x1f0200ec219041e 0x10430e402f8512))))) (q (q (q (q (w 0xd0436e4031838a 0xd61a086c88067 0x3201cc22f0a6d 0xc1c1d583f9016e) (w 0x541298361119a 0x10f419f81c68077 0x21d43cb403d8872 0xf344a78383015a)) (q (w 0x24cc032803b0602 0xd84218825307f2 0x1e5c4a780cc8097 0xc1c05c8875001a) (w 0x4844298ac310f6 0x1314260821b04d6 0xd8402584010a1e 0x12e3ef85970862))) (q (q (w 0xe0cc800302c5 0x10ec21c82e503b1 0x168c2f082b1055e 0xa1c2b587450ac6) (w 0x1564298018809b 0x2600480151421 0xa621883610051 0x289a02cc799131d)) (q (w 0xc941fb405f8bee 0x2b1c1b08351139e 0x1b609c83e680d3 0x1ce4ac87470ea9) (w 0x236a03ac0150a4d 0x291449c4089802a 0x10ba045c361002a 0x231c16382c9124a)))) (q (q (q (w 0x2560458361002a 0x12e07e804b0bc5 0xf8438a872f0872 0x98c04580950766) (w 0x1874200879709d6 0x139c002823d09da 0x14276861d0032 0x1e5a045c23d09ce)) (q (w 0x7204ac23d11e6 0x220c2f586db0ee2 0xecc38a826302d2 0x141e5869b0e5e) (w 0x18741e7808b09ce 0x13ac11e879709da 0x175c07c401d83f2 0x5424384a7003a))) (q (q (w 0x123c4a784e7000a 0x1e5c04584ed0c3a 0x4e444d401d847a 0x3e420383570766) (w 0x1a6c397801d06c2 0xf3c27380050796 0x13b430e8715012a 0x13ac11e87970116)) (q (w 0x101c3f3844e803b 0x4e444b84cb0766 0x229c2408b870e2a 0x187427380050f2e) (w 0x8f4275801d09da 0x25617588c68117 0x1204045806901f1 0x543cb801d114e))))))) (q (q (q (q (q (q (w 0x1411e84ed0c3a 0x12c21b401d89ce 0x1cbc1298401083e 0xecc4a783e10602) (w 0x7441684eb0682 0x139c00282630f2e 0x12e11e84ed0c3a 0x15451182f9113d)) (q (w 0x10bc26a800d027e 0xb3c20082c7100a 0x33401d88c7146e 0x541a0804b07a2) (w 0xd843cb801d105a 0x1411e84ed0c3a 0x229c275871509ce 0x8f4276861d0f2e))) (q (q (w 0x1172025c4e7000a 0x744168715080e 0x12c3f3872f01f2 0x1e5c273800509d6) (w 0x34c0234069847a 0x5403483570756 0x12c3f3872f01f2 0x139c00284ed0c3a)) (q (w 0x20b438a83410f2e 0x11e275823d003a 0x3e41e9805b01c1 0x7441683410096) (w 0x18743cb80470e2a 0x76275823d09da 0x7422784891155 0x187400c8047129e)))) (q (q (q (w 0x1e5c273800509da 0x1c5200ec04b047a 0x1004472404784c2 0x12e1ff83f905f2) (w 0xbe42f0823507ed 0x4840bf85e90e8a 0x1140ab404b8096 0x100c20287e2808b)) (q (w 0x253c04782cc80b7 0x22e4ec800480d3 0x18f2047c07d0c51 0x2cfc30e409b80fa) (w 0x1043c9805f0082 0x27e3d4800480bf 0x82044c0890009 0x240024021929e))) (q (q (w 0x4e4144826a8013 0x2b61b080048157 0x12058c4c10009 0xd7c00240b5899a) (w 0x32611180048183 0x12065c4cf0009 0x214c00240cf844e 0x39e256843e81bf)) (q (w 0x12076c6210009 0x1dbc00240f39156 0x40e2dd800481fb 0x12083c3d10009) (w 0x25c4002410987c2 0x4564d58004821f 0x1208cc9dd0009 0x334002411d937e))))) (q (q (q (q (w 0xae0158004819b 0x12095c9350009 0x19c002412d955a 0x4be34b800480cf) (w 0x1209dcac50009 0x12b4544413d9586 0x5663f3800482a7 0x44204ec4ad0139)) (q (w 0x1fc0024111895a 0x576434800480ff 0x1aa0b1c4d70009 0x14fc002406b895a) (w 0x5b61eb800482d3 0x1200cc0190009 0x218c002416f84a6 0x5ce13e800482e3))) (q (q (w 0x9ea0bbc4ad1305 0x18c0024179895a 0x61614d800480c7 0x8820c6c1e50009) (w 0xec0024193895a 0x15602a80048077 0x1200ac0150009 0x1bc002419989aa)) (q (w 0x1d603a800480df 0x1202cc0590009 0x21ac00241a392d6 0x6b645380048357) (w 0x12014c0290009 0x543c6400580d2 0xd0445040698222 0x6ce26e86b0835f)))) (q (q (q (w 0x420dbc21b0161 0x2562008c6a501f6 0xba07dc6a501f6 0x1ada017c1f908fa) (w 0x2e409e41b38366 0x2e608c808b02da 0x1acc31482170131 0x1e5a08cc3410686)) (q (w 0x27920b6c0ad02e6 0x4840b686b91192 0x34c51883f90cb6 0xecc05680150762) (w 0x5b605c81070d5a 0x253c0668a830019 0x33c056801510f6 0x63a045c0b90116))) (q (q (w 0x23c04b80990426 0x34c03c83b10046 0x17843a2817d02fe 0x3340c283b30872) (w 0x10bc08e8325065a 0x22c09081450292 0x2e4056801501da 0x2bb203cc1030802)) (q (w 0x10742f588570ee2 0xecc35680790872 0x540a4811d019a 0x1e620080b9015a) (w 0x1e2045c08b0365 0x228203cc08b0242 0xb3435683230232 0x8c1d981150eda)))))) (q (q (q (q (q (w 0x47401480cd05b2 0x5b417c8149059e 0x2e403c816f07f2 0x1e5a011c0ad002a) (w 0x3340b78301129e 0xbb41c1894c80f3 0x2f41d881ab0162 0x19403c800d016e)) (q (w 0x2b400a816f07f2 0x9ac26281b680cb 0x1ae4351828b122a 0x23c169868a80f3) (w 0x1a841678093010a 0x5240068855124e 0x1540908079021e 0x24e420c89670cb6))) (q (q (w 0xd0420080ad002a 0x1ab452985eb0a7a 0x1e5a045c3b300ca 0x22e359808b079e) (w 0x107c20e80790cb5 0x4840be80d310ae 0x14f43b880ad002a 0xecc35684390bd6)) (q (w 0x1ae203cc0650802 0x18a4210891101f6 0x100444c88e70cb6 0x34c17c894f079a) (w 0x4ec09e80df10f6 0x2b400a86a300f2 0x17ac3b885ab0e86 0x10041d986ad0872)))) (q (q (q (w 0x1e6045848f00ca 0x12431489110021 0x190c0be88e70302 0x4f44a783cd01a6) (w 0xbe41f7831f0276 0x1d0c35386750d5e 0x17ac2ae87710b56 0x10041d986ad0872)) (q (w 0x46045848f00ca 0x18a4042816b0d15 0x132c0bf802910aa 0x43c3ff8121001a) (w 0x123c03c801100aa 0x1dc405680150116 0xecc35684390bd6 0x582008c0650802))) (q (q (w 0x17844c986b90f4a 0x11f42b587450fbe 0x1a8c32d84771132 0x34541819900ce) (w 0x19420083ef016e 0x28dc0d580d3019a 0x2b400a8011012a 0x20429a81568053)) (q (w 0xce421c833d0106 0x1d142e485e10666 0xf0404840498ade 0x185c21d84391446) (w 0x27bc35940558bc2 0x1542e287410f2e 0x226432d84210d72 0x2c7434580590d46))))) (q (q (q (q (w 0x1a9c33a86af0092 0x34c16780650802 0x41c16d82df012a 0x190c050846505f2) (w 0x1314011800d01d6 0x37c18389d10162 0x33400a81ab0052 0x8e35680ad0022)) (q (w 0x1acc3458ac90d59 0x34c011848f0926 0x19420080110356 0x24a43da4011802a) (w 0x8e242812f016a 0xda200ec01d03b5 0xa605d860f02ca 0x1b2024c04101c5))) (q (q (w 0x1baa02ac2c30582 0x1d04374405989d6 0x13a437540658b92 0x2264330406d8dca) (w 0x34c0d181990d7a 0x2b400a89d5001a 0x1e602c86a7010e 0xafc06683b3035d)) (q (w 0x1bb403686e90582 0x1dc403c806c8117 0xb0437487410b9a 0x1e604582bf0dda) (w 0x17e40428a850d21 0x48402e84cb0c5e 0x1ba403c82c1057e 0x17418380de80bb)))) (q (q (q (w 0x246c028405d80ce 0x2c02e84011442 0x1bc202ec0ad002a 0xc04375894f09ba) (w 0x52a01dc16f0076 0x4f407e8857083e 0x1a9c006885501ea 0x174056801500b2)) (q (w 0x16435380870076 0x25244a7403b80da 0x17600c80b502b2 0xe3a033c08900d9) (w 0x124c34881ff0192 0x16435380410da2 0x1d402cc0670dda 0x16602c852680db))) (q (q (w 0x16401d806d0865 0x15403285d880b3 0xec37382c1057e 0x19c37680590d7a) (w 0xec27186ea8077 0x15627186da8077 0x5fa02cc9f3002a 0x29fa032c081026e)) (q (w 0x129a033c03b01aa 0x54219406d8902 0x1e6478817c80eb 0x52a044c02b0f95) (w 0x5f2045c3fb1366 0x11c37d408f910a 0x1734592843c808f 0x256274864e8127))))))))) (q (q (q (q (q (q (q (q (w 0x25e28381b503c1 0x109414e807109a1 0x141c0bb894f0796 0x784263800d036a) (w 0x1b1c3358043045a 0x10c438481390252 0x48404e811101c6 0x5620d80148087)) (q (w 0x245426284b10161 0x100439a80170516 0x253c180808b0fba 0xab41d588730766) (w 0x1c84341800b0862 0x1b2405f80bd016e 0x4fc3368717028e 0x5a2005c9f70076))) (q (q (w 0x2c4fb882d0836 0x5e0c685268017 0x10400580530e15 0x1c607583aa80a7) (w 0x1f8a045c03b0a69 0xec2bc40998076 0x2c601d85288143 0x24205bc03b0475)) (q (w 0xec02740918076 0x2ee01d8156809f 0x67a00dc03b0035 0xec01e40bd8076) (w 0x13601d804c807b 0x11202dc03b00b5 0x2240b8403b8076 0x1e1415381bf008b)))) (q (q (q (w 0x68403f80d300c6 0xac095815d0e66 0x1b74012802d04be 0xa04478407f8082) (w 0x34c07a8063163a 0xb4042807f049a 0x10401280c90dba 0x3245394025905a)) (q (w 0x960128651105a 0x7203fc2630061 0x10c40d5401d847a 0x1fe086807e8113) (w 0x1ee36b807b0c69 0x2e607180b908dd 0x8c205fc4e90061 0x2b41fc40cd8862))) (q (q (w 0x111c0af81ea819f 0x356259849f0892 0x32401580630499 0x18e0e989628057) (w 0x1e3a076c3410095 0x26a207dc4070f7e 0xb9c0d340fd839a 0xac41598a530466)) (q (w 0x372081c5a30bc2 0x4cc05840dd81a6 0x4442928a62821b 0x5431b843100ea) (w 0x56218807509c6 0x43e0bf808302e9 0x10a00ac33b0029 0x456218807509c6))))) (q (q (q (q (w 0x1de44a807702f9 0x10f42f58771022a 0x10c03b4015802a 0x294c1a085eb0ee2) (w 0x10c403a84e3002a 0x540218896802b 0x56218807509c6 0xec2cf819d052d)) (q (w 0x35c20384050176 0xbec2bd809880ef 0x171419b833505ae 0x80c03b843b0bc2) (w 0x35c07f82b3055e 0x1dc4032878f0302 0x99c1e283c10b56 0x2dc45440778682))) (q (q (w 0x40a08ac20308a6 0xac424f849d03be 0x1d1400085a3022a 0x15ec2f7817f05ae) (w 0x264050840707be 0xcdc19a82430876 0x1dc2e685eb0c0a 0x61a083c50782)) (q (w 0x1de30280b70939 0x96c07f8755052d 0x16ac3b882b10566 0x15a40be407780ee) (w 0x22c2298133093e 0x17bc03b819b00ce 0x101405d80a10b3e 0xf141e084070812)))) (q (q (q (w 0x404180810682 0x141c343811680ef 0x208415882b304b6 0x17ac2f2844d0b56) (w 0xecc03b843b12fa 0x5d203bc341078a 0x15b2045c43b0f8e 0xd6c10e80c7015e)) (q (w 0xec058853702fa 0x22c202805b0176 0x1dc10186810086 0xd0400080810106) (w 0x61e284db09c6 0x39c39487ab0e5d 0xf9c045c2f900ef 0x5f41ad856b1006))) (q (q (w 0x101c040803b0162 0x23ac1e2805b080a 0xec09b810c8077 0xf1402d857b05ae) (w 0x172404583348077 0x20c06b81810ade 0x427185250076 0x10c403a804100b2)) (q (w 0x1a0400a8407071a 0xee218807509c6 0x1f143408043021d 0x10ec2f585e10ee2) (w 0x10c403a84e30076 0x5f201dc015078a 0x1da02dc06500ce 0xf9425782f90122)))))) (q (q (q (q (q (w 0x15ac40187df07c6 0x138c292804300b6 0x1d402080590002 0xf0421a838d0862) (w 0xec19e80bb078a 0x1d42718681002a 0x10c403a80e30862 0x10c403a84e30e12)) (q (w 0x10c403a84e30e3e 0xeb430c81788003 0x1dec3d383d305de 0x1d408f800f01e2) (w 0x38c03480010862 0x1d2000c43100ea 0x600084310246 0x3ca004c0eb0011))) (q (q (w 0x421940158912 0x10e27480468077 0x272023c0010c92 0x25c018405b8002) (w 0xef41d983bb0c3a 0x1bda023c0470002 0x10e02380010086 0xf2023c2850561)) (q (w 0x168c2f089a50a6e 0x2c8c3d6874503f6 0x19614480db010a 0x72c01680850f09) (w 0x68407b8a8d037e 0x1a411681e1049a 0x430e80310192 0x19c069815c80cf)))) (q (q (q (w 0x16c000861d0062 0x3cc0bd89f680cf 0x4b44978023089a 0x2d402180010e2a) (w 0x54428e407580d2 0x49408589f70412 0x1a041448065005a 0x438a86c70e3e)) (q (w 0x16427480db0086 0x19c2748075019a 0x14a02cc03b00b6 0x6d401688b70826) (w 0x78407b81a90362 0x1494116824d0e2a 0x33403480430002 0x16406484e900ea))) (q (q (w 0x19c06d805b0076 0x11ba021c00108de 0x10e00080430082 0x10c00080950c91) (w 0x14e3af87048087 0x24a02cc00b0019 0x1f43a287710bc2 0xc428e83430226)) (q (w 0x82408540658002 0x3a033c043001e 0x4a034c04305d2 0x19c03480d300ca) (w 0x423780010062 0x34074815c8027 0x16c06481c9140a 0x11bc01d8043001e))))) (q (q (q (q (w 0x236c000c0010026 0x4e0008a3c801f 0xee370806f0e75 0x10e1a08103093d) (w 0x16e19e84110875 0x14dc032c0bb0079 0x87c033c05b04b6 0x10e2fd804280d3)) (q (w 0x149a03ac0130059 0x11c02140778002 0x2f401e40438b46 0x95c200804c807b) (w 0x2c336897700a2 0x12c1a086830e42 0x1a0a005c001010a 0xfca023c195037a))) (q (q (w 0x1e3203ec3f50272 0x1cec3388421019e 0x20600081270242 0x2b4397814f1035) (w 0x4090878b09ba 0x44403e83f50102 0x407a815480fb 0x352041c13d0103)) (q (w 0x1ccc045c1ff010a 0x2440c3802c8123 0x1ccc39680370682 0x3c01bc71b0002) (w 0x552048c7970f1a 0x24e0008715030e 0x13740ff8a6706fd 0x24c0164095855a)))) (q (q (q (w 0x168c26e80950127 0x2562b787451042 0x5fc26e80850125 0x1f4048800f012a) (w 0x3b203ec7970f1a 0x13e40b740918002 0x21cc1d88939059e 0x554041808114ae)) (q (w 0x32040c001015a 0x8440c381630186 0xec042809b005a 0xee38785090e36) (w 0x2b3c11782030005 0x165c2d180ab12b6 0x1d54047856b0e8a 0xe09c828900e6))) (q (q (w 0x1b3403e803b006d 0x2a403140378222 0x2ac136895912b6 0x15ac3a285970b46) (w 0x1e5a01dc1390512 0x1424366807f006e 0x534155403780fa 0xdc1fa879b0512)) (q (w 0x3d41b7403780fa 0x4840b4813d01be 0x18e01b81110f1a 0x256c11781d300d1) (w 0x165c2d185e104d6 0x1e4047856b0e8a 0x1a1c392828902fa 0x61c17c802680d3))))))) (q (q (q (q (q (q (w 0x295c49c82cf02de 0x4f44ea88730762 0x2b411e806901a6 0x56a013c71b0002) (w 0x40aa8081030e 0x1e3401384dd0e2a 0x1f408883f500c6 0x5fa013c797006e)) (q (w 0x9c0594037809a 0x1f5c0b3804e804f 0x56400a894e809b 0x13e27186c6802b) (w 0x12031c4e30e11 0x1284254848708aa 0x7fc0214005891e 0x1d14271841b0d02))) (q (q (w 0x13c27880750932 0x18e031800f004e 0x1b22034c1ff01a9 0x1b1c01a80750116) (w 0x1ce00a8734806b 0xd040ff80d50085 0x1bc3e8816700e6 0x1264042856f0e8a)) (q (w 0x64009802d09e2 0x7e00f823080df 0xb41d980a513ed 0x7c05a801302b2) (w 0x1bc01880e50802 0x18c0078027006a 0x1c2c0458074803f 0x3c00f87090322)))) (q (q (q (w 0x7e42408004803f 0x1c74144895b00f6 0x168c01881ad00ba 0xb4137874509d2) (w 0x1b0c0138123147a 0x400f80530e2a 0xec1378b38806b 0x5438e800301a6)) (q (w 0x138c27480310032 0x8f401380350e2e 0x1c1438987150d86 0x7c5014003803e) (w 0x206c01b40038006 0x7e38f86810cd6 0x7e00f84150cd5 0xd638f803d0e5d))) (q (q (w 0x39c0c380c50019 0xbfa01bc003010e 0x170c5118135061e 0x6c2f5817f0bba) (w 0x10c02687450b8a 0xdc016808503fe 0x138c20d871f0d02 0x13c1ee802709e2)) (q (w 0xde04e8003001e 0xd0c31582170009 0x24402586c90676 0x1b1c05f8001015a) (w 0xb3c0834005810a 0x34c07a8259014e 0xffc09e887b05f2 0x2b2a01dc001015a))))) (q (q (q (q (w 0x107c167816f05f2 0x16443a822b0762 0x1724007800b0286 0xec090817f0ade) (w 0x2b40b181ad0122 0x2e0008005010a 0x24e422a848f12f1 0xe401a403d8676)) (q (w 0x165c2f081c104d6 0x15ac3a2818300f2 0x4842fc817f072e 0xf41fb83f905f2) (w 0x18dc19e86810e3e 0x13a404283890686 0x12a201ec0010512 0x24e422a89ef005e))) (q (q (w 0x11544bc402f8802 0xbc1fd8301059a 0xcec0908001091e 0x2141c483430c6e) (w 0x70401c402f89d2 0x9ac13682af006a 0x1d142cb85a30bc2 0x304017817f0ad6)) (q (w 0x8c4144801f007a 0xd0419e89f70046 0x13a41c4871f0d02 0x2c0188005010a) (w 0xdc0138013005a 0x42408040058006 0x2e00080ad016a 0x14200fc0050245)))) (q (q (q (w 0x340cc80fd127a 0x405681870926 0x2b3a011c00b02c6 0xb4042803b07aa) (w 0x2c38e82890046 0x2fc38b86c302c6 0x1400f8715001e 0x2e2002c003004e)) (q (w 0x7e002800301ce 0x175a011c01108dd 0x32c313402f8002 0x3ec00a844e806b) (w 0x1aac52580850032 0x12423780110f2e 0xb4020801d0d5a 0x4e00088db0026))) (q (q (w 0x76a016c455115d 0x1c2009c0130082 0x246201bc00106c6 0x454140398002) (w 0xf6000806a8077 0x1cf2000c001002d 0x2c00c401783c6 0xb4254400b802a)) (q (w 0x126a00ac48100da 0xf4c01b402d83fe 0x4c00f86a4806f 0x8c001401f803a) (w 0xe00e80130d4a 0x4c002801300a9 0x2b4048401d803e 0x2c37180fb0daa)))))) (q (q (q (q (q (w 0x21401383890062 0x1aec36e86d70066 0x1400e80750026 0x3c009801d0006) (w 0x1602d80648007 0xa009c2630005 0xa64001401d839e 0x8e13c8002803f)) (q (w 0xa013c27f0005 0xe400140318192 0xe604680028067 0xa021c61b0005) (w 0x289c00140499242 0xee01d80028097 0xa027c8c30005 0x57400140518256))) (q (q (w 0x156263800280a7 0xa009c0130261 0x15c0014059845a 0x16e0a0800280af) (w 0xa02ec1a30005 0x25a4001405f80be 0x116022800280c7 0xa000c0010005)) (q (w 0xac0014025804a 0x69400983f08007 0x62c03140138c3a 0x65c02386788057) (w 0xc1c00e8152808f 0x82019c033127a 0x32010c0e70072 0x18e02a803980b2)))) (q (q (q (w 0x15c01182810325 0x1c00e803d01a6 0x154020802100c6 0x1e071841b00ea) (w 0x8602a80330071 0x9c02d8ac90245 0x340698057003a 0x1540108059007a)) (q (w 0x106c03a80e3000e 0xaba003c09d0222 0x140fd80670c02 0x862d185e1003b) (w 0x1c82003c00f000d 0x8e2208443005a 0x9e003800b08dd 0x2c02c80f700a5))) (q (q (w 0xb601380070002 0x21406e40338f2e 0x1d40ff80530006 0xe605982ad000e) (w 0x1d458e80d300a5 0x3c01c403d800e 0x12016c02d0066 0x280c070801b8036)) (q (w 0x1edc2d181ff089e 0x11c01187810b52 0x168c2d387611042 0x1d401689fb0f02) (w 0x352011c007004a 0xfc50186b11496 0x1c01281ff010a 0x8e01189fb00ea))))) (q (q (q (q (w 0x1ab4321801d0d71 0x1c7c010401d8d5e 0x13ac2278a0301c2 0x168c2f08167003a) (w 0x2c742b787450fa2 0x18a200ec0850eb6 0x1d40fc81fd002a 0x17ac00d4015891e)) (q (w 0x54159804d0b46 0x6b406c86750d5e 0x1e5c2278a0301c2 0x1d40038085003a) (w 0x3fc30087ac8037 0x101c2f58439000a 0x4400a80f9009a 0x38412a86750d5e))) (q (q (w 0x1d4042844f1406 0x262c0d6898b000e 0x27ec00380230036 0x112002c46f005a) (w 0x68415381ed037e 0x1d400380510006 0x21401e856f0fa2 0xb4002800380ea)) (q (w 0x1c540428090800b 0x2c3cb401580ea 0x14003805f0082 0x9427580148017) (w 0x5600380ad001e 0x3e450184070b61 0x2c0208075089e 0x1c002800f004a)))) (q (q (q (w 0x1402080e1002a 0xaec0c48b868017 0x196c0fc8201003e 0x1aac525826701aa) (w 0x21435880110d5a 0x9403a80410016 0x11bc0038005001e 0x2d0a002c0050082)) (q (w 0xc4126805d0002 0x2e0038001800a 0x2b401b803b0019 0x11bc0038005030a) (w 0x3bc044400b8016 0x1c056803b000a 0x40058796801b 0x10740174001800e))) (q (q (w 0x1c056800d079a 0x184051400b800a 0x36003802500ea 0x2143588a4b00d1) (w 0x94501800d0d4a 0x40098075000e 0x27a006c797004e 0x141268a730052)) (q (w 0x401c80070062 0x3c0068003001a 0x127414686048007 0x124025812103f2) (w 0x64021847d08c6 0x3c08280250016 0x21402f800700ee 0x14001802b00ea)))))))) (q (q (w 0x1415a80028017 0x127c21d8016801b 0x15bc3a288210bc2 0x6ec08d80d30302) (w 0x943d380d1089a 0x41403a83d30012 0xc0028035009e 0x13c413846f000e)) (q (w 0x2c0018041000a 0x1e5c03a80850002 0x3c00680030082 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h39 h59 h79 h84 h92 h95 h97 h103 h112 h115 h117 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570227 := ⟨⟨⟨⟨⟨(R u1 Z10 1),Z1192,Z2329,Z3830⟩,⟨(R u39 (R u15 Z315 15) 39),Z1500,(R Z2776 u53 53),(R Z4005 u115 115)⟩,⟨Z585,(R u117 Z1886 117),(R (R Z3118 u123 123) u128 128),Z4122⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z2154 98),Z3498,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩⟩,⟨⟨(R u65 Z117 65),Z1273,Z2365,Z3881⟩,⟨Z406,(R (R Z1547 u86 86) u90 90),Z2897,Z4033⟩,⟨Z618,(R u98 Z1937 98),(R (R Z3227 u125 125) u128 128),Z4145⟩,⟨Z917,Z2203,Z3613,Z917⟩⟩,⟨⟨(R u84 Z186 84),Z1349,(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2961 u123 123) u125 125),Z4055⟩,⟨Z652,(R u39 Z2019 39),Z3351,Z652⟩,⟨Z1025,Z2236,Z3665,Z1025⟩⟩,⟨⟨(R u65 Z233 65),(R Z1418 u20 20),(R u117 Z2729 117),Z3947⟩,⟨(R u15 Z529 15),(R u34 Z1801 34),(R u63 (R u59 Z3025 59) 63),Z4077⟩,⟨Z702,Z2102,Z3451,Z702⟩,⟨(R u18 Z1095 18),(R (R Z2297 u47 47) u61 61),Z3758,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u84 Z1214 84),Z2333,Z3848⟩,⟨Z332,Z1504,(R u117 Z2787 117),Z4015⟩,⟨(R Z591 u16 16),(R (R Z1900 u97 97) u103 103),Z3177,(R Z4127 u115 115)⟩,⟨Z817,(R u98 Z2161 98),Z3538,Z817⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1282 u81 81) u90 90),(R Z2377 u112 112),Z3901⟩,⟨(R u1 Z420 1),Z1606,(R Z2910 u128 128),Z4039⟩,⟨(R u15 Z622 15),(R u98 Z1944 98),Z3317,(R Z4154 u115 115)⟩,⟨(R u84 Z948 84),(R Z2217 u123 123),Z3618,(R u84 Z948 84)⟩⟩,⟨⟨(R u1 Z205 1),Z1381,(R u59 Z2603 59),Z3929⟩,⟨Z471,(R u98 Z1736 98),Z2978,Z4061⟩,⟨Z664,Z2031,Z3375,Z664⟩,⟨Z1063,Z2247,Z3684,Z1063⟩⟩,⟨⟨Z244,(R (R Z1469 u31 31) u61 61),(R u117 Z2736 117),Z3953⟩,⟨Z541,(R u34 Z1814 34),(R u63 (R u59 Z3035 59) 63),(R Z4085 u112 112)⟩,⟨Z711,(R Z2112 u97 97),Z3460,Z711⟩,⟨(R (R Z1153 u31 31) u55 55),Z2303,Z3763,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1218,Z2343,Z3861⟩,⟨(R Z377 u16 16),Z1514,(R u127 Z2841 127),Z4020⟩,⟨Z606,(R u34 Z1916 34),(R (R Z3201 u61 61) u64 64),Z4132⟩,⟨(R (R Z827 u79 79) u112 112),(R u59 Z2178 59),Z3553,(R (R Z827 u79 79) u112 112)⟩⟩,⟨⟨Z139,(R u18 Z1296 18),(R u127 Z2420 127),Z3907⟩,⟨(R u65 Z434 65),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u59 Z2916 59),(R Z4044 u115 115)⟩,⟨(R u15 Z630 15),Z1955,Z3323,Z4162⟩,⟨(R u84 (R u82 Z997 82) 84),(R Z2222 u123 123),Z3633,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1393 u95 95) u123 123),Z2653,Z3936⟩,⟨(R (R Z510 u66 66) u90 90),(R u39 Z1752 39),Z2997,Z4065⟩,⟨(R Z668 u79 79),(R (R Z2059 u103 103) u112 112),Z3399,(R Z668 u79 79)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2258,Z3726,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z282,Z1478,(R u117 Z2745 117),Z3959⟩,⟨Z548,(R u98 Z1836 98),Z3071,Z4099⟩,⟨Z719,(R u34 Z2128 34),Z3465,Z719⟩,⟨(R Z1177 u95 95),Z2313,Z3800,(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1228,Z2361,Z3874⟩,⟨Z402,Z1529,(R (R Z2880 u55 55) u64 64),(R Z4028 u115 115)⟩,⟨(R Z614 u92 92),(R u34 Z1923 34),Z3223,(R Z4138 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2197,Z3595,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u84 Z173 84),(R u18 Z1305 18),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3914⟩,⟨(R u65 Z446 65),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2948,Z4049⟩,⟨(R u15 Z634 15),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3335,Z4166⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2229,Z3641,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u65 Z226 65),Z1404,(R u84 Z2692 84),Z3941⟩,⟨(R u15 Z518 15),Z1781,(R (R Z3017 u90 90) u114 114),Z4071⟩,⟨(R Z694 u16 16),Z2070,Z3427,(R Z694 u16 16)⟩,⟨(R u18 Z1088 18),(R Z2271 u112 112),Z3738,(R u18 Z1088 18)⟩⟩,⟨⟨Z300,(R (R Z1495 u95 95) u125 125),(R (R u117 Z2751 117) u125 125),Z3987⟩,⟨(R Z564 u79 79),Z1852,(R u59 Z3080 59),Z4116⟩,⟨Z723,(R u98 Z2145 98),Z3491,Z723⟩,⟨Z1182,(R Z2325 u125 125),Z3823,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1197,Z2330,Z3831⟩,⟨(R u39 (R u15 Z318 15) 39),Z1501,(R Z2778 u53 53),Z4009⟩,⟨(R Z587 u16 16),Z1887,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4123⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z2157 98),Z3517,(R (R (R u15 Z750 15) u31 31) u47 47)⟩⟩,⟨⟨(R u65 Z118 65),Z1274,Z2374,Z3895⟩,⟨(R u1 Z408 1),(R (R Z1548 u86 86) u90 90),(R Z2906 u128 128),Z4034⟩,⟨(R u15 Z619 15),(R u98 Z1938 98),(R Z3228 u125 125),Z4147⟩,⟨Z935,Z2207,Z3614,Z935⟩⟩,⟨⟨(R Z189 u66 66),(R u59 Z1350 59),(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨Z455,(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125),(R Z4056 u112 112)⟩,⟨Z653,(R u39 Z2020 39),Z3353,Z653⟩,⟨Z1037,Z2240,Z3670,Z1037⟩⟩,⟨⟨(R u65 Z237 65),Z1447,(R u117 Z2730 117),Z3950⟩,⟨(R u15 Z530 15),(R u34 Z1803 34),(R u63 (R u59 Z3029 59) 63),Z4078⟩,⟨Z703,Z2103,Z3452,Z703⟩,⟨Z1129,(R (R Z2299 u47 47) u61 61),Z3759,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u84 Z1215 84),Z2339,Z3849⟩,⟨(R (R Z350 u79 79) u103 103),Z1510,Z2793,Z4017⟩,⟨Z595,Z1905,(R (R Z3198 u61 61) u64 64),Z4129⟩,⟨Z820,(R u98 Z2163 98),Z3540,Z820⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1285 u81 81) u90 90),(R Z2378 u112 112),Z3902⟩,⟨(R u1 Z423 1),Z1617,(R Z2911 u128 128),Z4040⟩,⟨Z624,(R u98 Z1948 98),Z3318,(R Z4155 u115 115)⟩,⟨(R u84 Z949 84),(R Z2219 u123 123),Z3619,(R u84 Z949 84)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u59 Z2614 59),Z3930⟩,⟨Z486,(R u98 Z1739 98),Z2989,Z4062⟩,⟨(R Z665 u79 79),Z2053,Z3378,(R Z665 u79 79)⟩,⟨(R u117 Z1064 117),Z2252,Z3686,(R u117 Z1064 117)⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1470 u31 31) u61 61),(R u117 Z2738 117),(R Z3955 u115 115)⟩,⟨Z542,(R u98 Z1826 98),(R u63 (R u59 Z3036 59) 63),(R Z4091 u115 115)⟩,⟨Z713,(R Z2114 u97 97),Z3462,Z713⟩,⟨(R (R Z1154 u31 31) u55 55),Z2306,Z3764,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u84 Z1225 84),Z2344,Z3866⟩,⟨(R Z378 u16 16),Z1515,(R u127 (R u117 Z2847 117) 127),Z4023⟩,⟨Z609,(R u34 Z1917 34),Z3220,(R Z4133 u112 112)⟩,⟨(R (R Z828 u79 79) u112 112),(R u59 Z2180 59),Z3582,(R (R Z828 u79 79) u112 112)⟩⟩,⟨⟨(R (R Z164 u2 2) u20 20),(R u18 Z1299 18),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3908⟩,⟨(R u65 Z437 65),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u59 Z2928 59),Z4046⟩,⟨(R u15 Z631 15),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3325,Z4163⟩,⟨(R u84 (R u82 Z999 82) 84),Z2223,Z3635,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u1 Z213 1),Z1395,(R Z2671 u20 20),Z3937⟩,⟨Z512,(R u39 Z1763 39),Z3003,Z4068⟩,⟨(R Z670 u79 79),(R (R Z2061 u103 103) u112 112),Z3405,(R Z670 u79 79)⟩,⟨(R u18 Z1077 18),Z2259,Z3729,(R u18 Z1077 18)⟩⟩,⟨⟨Z288,Z1479,(R (R u117 Z2747 117) u125 125),Z3960⟩,⟨Z554,(R u98 Z1837 98),(R u59 Z3074 59),Z4101⟩,⟨Z720,(R u34 Z2131 34),Z3467,Z720⟩,⟨(R Z1179 u95 95),Z2315,Z3810,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,Z2362,Z3875⟩,⟨Z403,Z1530,(R (R Z2881 u55 55) u64 64),Z4030⟩,⟨(R Z615 u92 92),(R u34 Z1924 34),(R (R Z3224 u125 125) u128 128),(R Z4139 u112 112)⟩,⟨(R u18 Z886 18),Z2198,Z3596,(R u18 Z886 18)⟩⟩,⟨⟨(R u84 Z177 84),(R u18 Z1306 18),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3915⟩,⟨(R u65 Z447 65),(R (R Z1656 u95 95) u128 128),Z2958,Z4050⟩,⟨Z643,Z2011,Z3337,Z4167⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2230,Z3642,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u65 Z227 65),Z1406,(R u84 Z2693 84),Z3944⟩,⟨(R u15 Z519 15),(R (R (R Z1795 u97 97) u103 103) u115 115),(R u63 (R u59 Z3019 59) 63),(R Z4073 u115 115)⟩,⟨(R Z695 u16 16),Z2083,Z3434,(R Z695 u16 16)⟩,⟨(R u18 Z1089 18),(R Z2275 u112 112),Z3739,(R u18 Z1089 18)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1496 u95 95) u125 125),(R (R u117 Z2752 117) u125 125),Z3995⟩,⟨Z565,(R u39 Z1854 39),(R u59 Z3081 59),(R Z4118 u115 115)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u98 Z2148 98),Z3493,(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨Z1184,(R Z2326 u125 125),Z3826,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1202,Z2331,Z3832⟩,⟨(R u39 (R u15 Z320 15) 39),Z1502,(R u117 Z2781 117),Z4011⟩,⟨(R Z588 u16 16),(R u117 Z1888 117),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4124 u112 112)⟩,⟨Z814,(R u98 Z2158 98),Z3521,Z814⟩⟩,⟨⟨(R u65 Z125 65),Z1277,Z2375,Z3896⟩,⟨(R u1 Z411 1),(R (R Z1551 u86 86) u90 90),(R Z2907 u128 128),Z4035⟩,⟨(R u15 Z620 15),(R u98 Z1942 98),(R u127 Z3260 127),Z4149⟩,⟨Z936,Z2209,Z3615,Z936⟩⟩,⟨⟨Z194,(R u59 Z1351 59),(R u34 (R u18 Z2561 18) 34),Z3924⟩,⟨Z459,(R u34 (R Z1729 u2 2) 34),Z2965,Z4057⟩,⟨Z654,(R u39 Z2021 39),Z3355,Z654⟩,⟨(R Z1046 u53 53),Z2241,Z3680,(R Z1046 u53 53)⟩⟩,⟨⟨(R u65 Z238 65),Z1455,(R u117 Z2732 117),Z3951⟩,⟨(R u15 Z531 15),(R u34 Z1810 34),(R u63 (R u59 Z3030 59) 63),Z4081⟩,⟨Z707,Z2106,Z3456,Z707⟩,⟨(R Z1150 u31 31),(R (R Z2300 u47 47) u61 61),Z3761,(R Z1150 u31 31)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1216,Z2341,Z3854⟩,⟨(R (R Z351 u79 79) u103 103),Z1512,(R (R Z2805 u86 86) u114 114),Z4018⟩,⟨Z596,(R u34 Z1906 34),(R (R Z3199 u61 61) u64 64),Z4130⟩,⟨(R (R Z825 u79 79) u112 112),Z2170,Z3542,(R (R Z825 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1286 u81 81) u90 90),(R Z2379 u112 112),Z3903⟩,⟨(R u1 Z426 1),(R (R Z1628 u31 31) u64 64),Z2912,(R Z4041 u112 112)⟩,⟨Z626,(R u98 Z1949 98),Z3319,(R Z4156 u115 115)⟩,⟨(R u84 Z951 84),(R Z2220 u123 123),Z3620,(R u84 Z951 84)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2647,(R Z3931 u112 112)⟩,⟨Z498,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2992,Z4063⟩,⟨(R Z666 u79 79),Z2056,Z3395,(R Z666 u79 79)⟩,⟨(R u117 Z1065 117),Z2253,Z3688,(R u117 Z1065 117)⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1471 u31 31) u61 61),(R u117 Z2739 117),Z3957⟩,⟨Z546,(R u98 Z1827 98),(R u63 (R u59 Z3037 59) 63),Z4095⟩,⟨Z714,(R Z2115 u97 97),Z3463,Z714⟩,⟨(R (R Z1155 u31 31) u55 55),Z2309,Z3793,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u84 Z1226 84),Z2345,Z3868⟩,⟨Z400,Z1516,Z2859,Z4024⟩,⟨(R Z612 u92 92),(R u34 Z1918 34),Z3221,(R (R Z4135 u112 112) u115 115)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u59 Z2186 59),Z3589,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R u18 Z1302 18),Z2446,(R Z3909 u112 112)⟩,⟨(R u65 Z440 65),Z1646,Z2946,Z4047⟩,⟨(R u15 Z632 15),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3327,Z4164⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2224,Z3637,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R u65 Z221 65),Z1400,Z2690,Z3938⟩,⟨(R u15 Z513 15),(R u39 Z1765 39),(R (R Z3015 u90 90) u114 114),Z4069⟩,⟨Z671,(R (R Z2062 u103 103) u112 112),Z3422,Z671⟩,⟨(R u18 Z1081 18),Z2265,Z3733,(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1481,(R (R u117 Z2748 117) u125 125),Z3983⟩,⟨Z558,(R u98 Z1839 98),(R u59 Z3075 59),Z4114⟩,⟨Z721,(R u34 Z2132 34),Z3488,Z721⟩,⟨(R Z1180 u95 95),Z2317,Z3813,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1245,Z2363,Z3878⟩,⟨Z404,Z1536,(R (R Z2883 u55 55) u64 64),Z4031⟩,⟨(R Z616 u92 92),(R u98 Z1932 98),(R (R Z3225 u125 125) u128 128),(R Z4140 u112 112)⟩,⟨(R u18 Z887 18),Z2200,Z3602,(R u18 Z887 18)⟩⟩,⟨⟨(R u84 Z184 84),Z1341,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3916⟩,⟨(R u65 Z449 65),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2959 u123 123) u125 125),Z4051⟩,⟨Z650,(R u39 Z2013 39),Z3339,Z650⟩,⟨(R (R u84 Z1021 84) u92 92),Z2233,Z3644,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u65 Z231 65),Z1407,(R (R Z2694 u114 114) u115 115),Z3945⟩,⟨(R u15 Z524 15),(R (R (R Z1798 u97 97) u103 103) u115 115),(R u63 (R u59 Z3023 59) 63),Z4075⟩,⟨Z700,Z2093,Z3439,Z700⟩,⟨(R u18 Z1093 18),Z2276,Z3745,(R u18 Z1093 18)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z1497 u95 95) u125 125),Z2753,Z3997⟩,⟨Z574,(R u39 Z1867 39),Z3091,Z4120⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z2151 98),Z3495,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1190,(R Z2327 u125 125),Z3827,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u84 Z1213 84),Z2332,Z3842⟩,⟨Z329,Z1503,(R u117 Z2782 117),Z4013⟩,⟨(R Z590 u16 16),(R u117 Z1898 117),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4125⟩,⟨Z815,(R u98 Z2160 98),Z3536,Z815⟩⟩,⟨⟨(R u65 Z126 65),Z1280,(R Z2376 u112 112),Z3900⟩,⟨(R u1 Z417 1),(R (R Z1552 u86 86) u90 90),(R Z2909 u128 128),Z4036⟩,⟨(R u15 Z621 15),(R u98 Z1943 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4151⟩,⟨(R Z941 u20 20),Z2214,Z3617,(R Z941 u20 20)⟩⟩,⟨⟨(R u1 Z195 1),(R u59 Z1361 59),(R u59 Z2602 59),Z3925⟩,⟨Z462,(R u98 Z1735 98),Z2966,(R Z4059 u115 115)⟩,⟨Z663,Z2025,Z3357,Z663⟩,⟨(R Z1048 u53 53),Z2242,Z3682,(R Z1048 u53 53)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1468 u31 31),(R u117 Z2733 117),(R Z3952 u112 112)⟩,⟨Z536,(R u34 Z1813 34),(R u63 (R u59 Z3031 59) 63),Z4083⟩,⟨Z709,Z2109,Z3458,Z709⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2302 u47 47) u61 61),Z3762,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,Z1217,Z2342,Z3855⟩,⟨Z353,Z1513,(R u127 (R u117 Z2834 117) 127),Z4019⟩,⟨Z598,(R u34 Z1910 34),(R (R Z3200 u61 61) u64 64),Z4131⟩,⟨(R (R Z826 u79 79) u112 112),(R u59 Z2173 59),Z3543,(R (R Z826 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1290 18),(R Z2381 u112 112),Z3904⟩,⟨Z429,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u59 Z2915 59),Z4042⟩,⟨Z628,(R u98 Z1950 98),Z3321,(R Z4157 u115 115)⟩,⟨Z960,(R Z2221 u123 123),Z3632,Z960⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2652,(R Z3934 u115 115)⟩,⟨(R (R Z509 u66 66) u90 90),Z1746,Z2994,Z4064⟩,⟨(R Z667 u79 79),(R (R Z2058 u103 103) u112 112),Z3397,(R Z667 u79 79)⟩,⟨(R u117 Z1069 117),Z2257,Z3725,(R u117 Z1069 117)⟩⟩,⟨⟨Z275,(R (R Z1473 u31 31) u61 61),(R u117 Z2742 117),Z3958⟩,⟨Z547,(R u98 Z1828 98),(R u59 Z3042 59),Z4097⟩,⟨Z716,(R u34 Z2119 34),Z3464,Z716⟩,⟨(R Z1176 u95 95),Z2311,Z3794,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u84 Z1227 84),Z2354,Z3873⟩,⟨Z401,Z1525,Z2875,(R Z4025 u112 112)⟩,⟨Z613,(R u34 Z1922 34),Z3222,(R Z4137 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u59 Z2190 59),Z3591,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z172,(R u18 Z1303 18),(R (R Z2456 u47 47) u64 64),(R Z3912 u115 115)⟩,⟨(R u65 Z443 65),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2947,Z4048⟩,⟨(R u15 Z633 15),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3328,Z4165⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2228,Z3639,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨(R u65 Z225 65),Z1401,(R u84 Z2691 84),Z3939⟩,⟨(R u15 Z517 15),Z1770,(R (R Z3016 u90 90) u114 114),(R Z4070 u112 112)⟩,⟨Z681,Z2064,Z3424,Z681⟩,⟨(R u18 Z1087 18),Z2269,Z3735,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1490,(R (R u117 Z2750 117) u125 125),Z3985⟩,⟨(R Z560 u79 79),Z1850,(R u59 Z3079 59),(R Z4115 u112 112)⟩,⟨Z722,(R u34 Z2137 34),Z3489,Z722⟩,⟨(R Z1181 u95 95),(R Z2323 u125 125),Z3816,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1259,Z2364,Z3879⟩,⟨Z405,Z1542,(R (R Z2884 u55 55) u64 64),Z4032⟩,⟨(R Z617 u92 92),(R u98 Z1936 98),(R (R Z3226 u125 125) u128 128),(R Z4141 u115 115)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2201,Z3604,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩⟩,⟨⟨Z185,(R u59 Z1345 59),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115),Z3917⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2960 u123 123) u125 125),Z4054⟩,⟨Z651,(R u39 Z2016 39),Z3341,Z651⟩,⟨Z1023,Z2235,Z3661,Z1023⟩⟩,⟨⟨(R u65 Z232 65),Z1413,(R u117 Z2727 117),Z3946⟩,⟨(R u15 Z525 15),Z1799,(R u63 (R u59 Z3024 59) 63),Z4076⟩,⟨Z701,Z2096,Z3445,Z701⟩,⟨(R u18 Z1094 18),Z2285,Z3756,(R u18 Z1094 18)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1499 u95 95) u125 125),Z2768,(R Z3999 u112 112)⟩,⟨Z575,(R Z1877 u53 53),Z3111,Z4121⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z2152 98),Z3496,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1191,(R Z2328 u125 125),Z3829,Z1191⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
