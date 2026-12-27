import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443154581) (lf 123709890978005) (lf 3457359)) (node (lf 7674638247921714299016) (lf 106115557105825) (lf 1908841) (lf 3539325)) (node (lf 18144022470681) (lf 14027432139) (lf 132507057856721) (lf 15704809578)) (node (lf 1053936882281627786) (lf 1540279456911474710) (lf 16846315739) (lf 1053936882281627786))) (node (node (lf 11208351879) (lf 66524279021593) (lf 15101321431) (lf 3408225)) (node (lf 954848893111279762) (lf 1679555) (lf 9150666052578913616040) (lf 138548129792016)) (node (lf 123708011454609) (lf 6510223377) (lf 134706483716275) (lf 15033172026)) (node (lf 131403519221927) (lf 66526963769431) (lf 1139548161054572732) (lf 131403519221927))) (node (node (lf 11476770955) (lf 4094124083) (lf 1013431976714764448) (lf 3539307)) (node (lf 31337759301641) (lf 56630687883271) (lf 1941613) (lf 13087506460)) (node (lf 1876141) (lf 1728595) (lf 112434676543674628493180980) (lf 119861129461846)) (node (lf 106114751783085) (lf 136903762043033) (lf 3522841) (lf 106114751783085))) (node (node (lf 95118293082253) (lf 1135011022027194524) (lf 1908965) (lf 3252619)) (node (lf 50029859659787) (lf 14564270217) (lf 8855504637150434525356) (lf 15033171998)) (node (lf 3825606697) (lf 8043744303020015894674) (lf 1693419988130267192) (lf 131956428636256)) (node (lf 133602945163411) (lf 138003407855771) (lf 3522869) (lf 133602945163411)))) (node (node (node (lf 1597575) (lf 101717107957927) (lf 139103322218709) (lf 3359063)) (node (lf 5570453523) (lf 106115490054304) (lf 66527500755017) (lf 9663922192)) (node (lf 53328528793625) (lf 15906513101) (lf 1085498367919587504) (lf 11677417518)) (node (lf 12684992683) (lf 119311441748119) (lf 1711436585663037532) (lf 12684992683))) (node (node (lf 13356032135) (lf 136901614297269) (lf 1585320401323098192) (lf 3514795)) (node (lf 47830433718291) (lf 1876169) (lf 1630361895557480490) (lf 10201022488)) (node (lf 352291) (lf 62128917192721) (lf 133605898215603) (lf 15704342586)) (node (lf 792729753094504590) (lf 53332287332377) (lf 2056415) (lf 792729753094504590))) (node (node (lf 13624270987) (lf 1548349) (lf 1859683) (lf 3408241)) (node (lf 84628054252200188107210760) (lf 1035937878814244998) (lf 68727060930605) (lf 136349911810076)) (node (lf 88858040197222780681601030) (lf 63228026216531) (lf 139104664576213) (lf 131955757547606)) (node (lf 106114751783057) (lf 136904298930329) (lf 3473695) (lf 106114751783057))) (node (node (lf 2080514063) (lf 532511) (lf 57731273482311) (lf 3449251)) (node (lf 119857237680274) (lf 58829979623499) (lf 16175194343) (lf 15704342558)) (node (lf 11342766217) (lf 5704933397) (lf 136905641238713) (lf 16108003440)) (node (lf 4094074931) (lf 9224371956933029609626) (lf 3547567) (lf 4094074931)))) (node (node (node (lf 1335443) (lf 828762948696850582) (lf 139103053717661) (lf 3490135)) (node (lf 12013723795) (lf 680003) (lf 136905372803303) (lf 13087408144)) (node (lf 53328528777233) (lf 8707854109071898132620) (lf 1990771) (lf 15369355310)) (node (lf 15906250925) (lf 118211661586583) (lf 139105067245789) (lf 15906250925))) (node (node (lf 900812294115631238) (lf 101717107875993) (lf 12986944727638820388896) (lf 3424615)) (node (lf 47832447000599) (lf 1026937276964864194) (lf 138004481728715) (lf 123155503644696)) (node (lf 1466531) (lf 132506252353737) (lf 1099011914909499570) (lf 16912449594)) (node (lf 1071952929991475342) (lf 66526426767385) (lf 3293443) (lf 1071952929991475342))) (node (node (lf 7453250302387237781643) (lf 68723839311901) (lf 8634112179769926238370) (lf 3506545)) (node (lf 6789122479188201341064) (lf 14027399367) (lf 139104396091627) (lf 11677319198)) (node (lf 127005875364007) (lf 102157552558725185994768402) (lf 136905641074869) (lf 123159932829786)) (node (lf 132503030833297) (lf 1558296054712647754) (lf 3227941) (lf 132503030833297))) (node (node (lf 96216999387271) (lf 450607) (lf 1612345298024710182) (lf 3187075)) (node (lf 103914654638235) (lf 120410282221707) (lf 16040911023) (lf 16912449566)) (node (lf 15637881001) (lf 14295916693) (lf 136905573990584) (lf 133057014022256)) (node (lf 12416622771) (lf 68725987057755) (lf 3260741) (lf 12416622771)))) (node (node (node (lf 4765048839) (lf 101167352037526) (lf 9298167940976811344028) (lf 3490139)) (node (lf 14161436819) (lf 1728707) (lf 136905372803241) (lf 15369109520)) (node (lf 123705863938193) (lf 183623408467982) (lf 1666395090623021106) (lf 548922)) (node (lf 1433647) (lf 972895731106496662) (lf 139104664527037) (lf 1433647))) (node (node (lf 2885902347) (lf 136902151184565) (lf 123709890961569) (lf 3391851)) (node (lf 118209782145171) (lf 56630687899719) (lf 8781713157805590528170) (lf 138548666662936)) (node (lf 1482915) (lf 1008921229187940496) (lf 66528306159701) (lf 1876163)) (node (lf 62126769446953) (lf 123709622509769) (lf 3514795) (lf 62126769446953))) (node (node (lf 42333143965709) (lf 139101174472885) (lf 860261) (lf 3424627)) (node (lf 17044376608787) (lf 14564335817) (lf 139104396091565) (lf 548894)) (node (lf 8486322021408760414342) (lf 133605361377491) (lf 9298276040562678857908) (lf 136354072559706)) (node (lf 1466419) (lf 121510733439179) (lf 3309863) (lf 1466419))) (node (node (lf 82209907429036952849072140) (lf 4362575921) (lf 1071984270166999206) (lf 3416479)) (node (lf 8117414155484147122316) (lf 1053954476615417994) (lf 1657386792527921200) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 16443416725) (lf 16980599027) (lf 90067113590792198824411146)) (node (lf 12685090997) (lf 68725718605853) (lf 3490125) (lf 12685090997))))) (node (node (node (node (lf 1138823) (lf 9002857885867424759956) (lf 123709890977997) (lf 3490127)) (node (lf 7674638256168252850316) (lf 106115288670369) (lf 66528037642343) (lf 3383707)) (node (lf 18144022470673) (lf 14832738507) (lf 132507057660081) (lf 16107462768)) (node (lf 1417261) (lf 12617969311018801217558) (lf 16846250203) (lf 1417261))) (node (node (lf 13355835527) (lf 94298575369917379513745432) (lf 14967070935) (lf 3440993)) (node (lf 954862087519248530) (lf 1745091) (lf 1630362445917470794) (lf 85772107743256)) (node (lf 864779649611399312) (lf 7583965201) (lf 134706483585203) (lf 827450)) (node (lf 131403384971431) (lf 53332287348761) (lf 1139548160517701820) (lf 131403384971431))) (node (node (lf 13624254603) (lf 3959840811) (lf 1013431976714698912) (lf 3244397)) (node (lf 48932092846101) (lf 127008023060679) (lf 68727060930667) (lf 117658213859356)) (node (lf 1876149) (lf 50033618231379) (lf 139104933028083) (lf 123159664394326)) (node (lf 97318524526737) (lf 136904298930389) (lf 3522845) (lf 97318524526737))) (node (node (lf 918828891648401546) (lf 532539) (lf 1941733) (lf 3375481)) (node (lf 120407060603027) (lf 15638012041) (lf 9298226494919463764140) (lf 827422)) (node (lf 7046897705) (lf 8929188018558074372242) (lf 1693419988130136120) (lf 133055940280416)) (node (lf 819754100241744018) (lf 9224371956933029675210) (lf 3211577) (lf 819754100241744018)))) (node (node (node (lf 1204363) (lf 101717107957911) (lf 123709890928797) (lf 3408215)) (node (lf 10134659219) (lf 106115489988768) (lf 66527500754985) (lf 10939924496)) (node (lf 53328528793617) (lf 15906611405) (lf 1085498367919390896) (lf 105564793733166)) (node (lf 11611234445) (lf 122610110881943) (lf 1711436585663037500) (lf 11611234445))) (node (node (lf 22541666230281) (lf 106115288719529) (lf 1585320401323098144) (lf 3342691)) (node (lf 17044108140551) (lf 1745101) (lf 138004616012003) (lf 13087473688)) (node (lf 811043) (lf 132506252353741) (lf 1126034063570518226) (lf 16107044922)) (node (lf 1071953480082866342) (lf 66526426865689) (lf 1958111) (lf 1071953480082866342))) (node (node (lf 11476885643) (lf 68723570860061) (lf 63229100089443) (lf 3441009)) (node (lf 88520954929301) (lf 5973286983) (lf 62129722466349) (lf 138548935098396)) (node (lf 100617059377319) (lf 50033618214931) (lf 139104664576181) (lf 133055269191766)) (node (lf 132504104607919) (lf 136903761928345) (lf 3522847) (lf 132504104607919))) (node (node (lf 3154255887) (lf 483383) (lf 1612345848116297798) (lf 3473785)) (node (lf 119857237680266) (lf 7181393995) (lf 16175194287) (lf 16107044894)) (node (lf 15637749927) (lf 14564368595) (lf 136904835801273) (lf 16644874360)) (node (lf 7852204085) (lf 9224362949183415074970) (lf 3178821) (lf 7852204085)))) (node (node (node (lf 1597587) (lf 101167352135846) (lf 139103053652125) (lf 3359067)) (node (lf 14161207443) (lf 811075) (lf 136904835915977) (lf 117657408552976)) (node (lf 53328528744465) (lf 183623811153990) (lf 1666395641519816786) (lf 12214288438)) (node (lf 12684992653) (lf 122609976533143) (lf 139105067245757) (lf 12684992653))) (node (node (lf 900812294652502150) (lf 136901614297257) (lf 123710025212065) (lf 3457383)) (node (lf 100615582834835) (lf 1630279) (lf 138004481728683) (lf 15369175064)) (node (lf 1859747) (lf 123709085524113) (lf 1126033512673722546) (lf 119859653066816)) (node (lf 1450033) (lf 123709622509781) (lf 3350935) (lf 1450033))) (node (node (lf 1155085) (lf 68723570810909) (lf 8929260084949279064226) (lf 3539313)) (node (lf 7969822190145161576596) (lf 14564270279) (lf 132507057873101) (lf 12214255646)) (node (lf 127005338427527) (lf 102158438002440724053245970) (lf 139104664330421) (lf 15369715802)) (node (lf 106114751733905) (lf 1558296054712647706) (lf 3309861) (lf 106114751733905))) (node (node (lf 79174434898054) (lf 450591) (lf 128108608643271) (lf 3219847)) (node (lf 121506840682645) (lf 129206375243915) (lf 1080995317913796782) (lf 11678277678)) (node (lf 15637749897) (lf 14832836821) (lf 1121530463204868280) (lf 136355548954736)) (node (lf 12685058227) (lf 53332555816989) (lf 3293509) (lf 12685058227)))) (node (node (node (lf 9597689991) (lf 100617260679318) (lf 9298167940976811278492) (lf 3539291)) (node (lf 15944596496403) (lf 1859779) (lf 9150666052579048063144) (lf 131951059927056)) (node (lf 123708011454621) (lf 1712209) (lf 138005152948435) (lf 1597498)) (node (lf 97318524510375) (lf 999917878962077846) (lf 139104664395965) (lf 97318524510375))) (node (node (lf 5033517067) (lf 106115288604825) (lf 123709890896033) (lf 3441003)) (node (lf 118209782145159) (lf 6912925767) (lf 9224444023324234301610) (lf 10469228572)) (node (lf 1417385) (lf 1080978823225868432) (lf 66528306159669) (lf 15705071722)) (node (lf 62125695639569) (lf 136904298930391) (lf 3547567) (lf 62125695639569))) (node (node (lf 42334217707533) (lf 106115557073053) (lf 893029) (lf 3473779)) (node (lf 50029859676187) (lf 15638077641) (lf 132507057627309) (lf 1597470)) (node (lf 3288670247) (lf 120410953375891) (lf 2039929) (lf 138553095848026)) (node (lf 63225878454323) (lf 138003542139091) (lf 3162411) (lf 63225878454323))) (node (node (lf 82209907429036952849072136) (lf 35738221944865) (lf 1044962122311188646) (lf 3441021)) (node (lf 2080563215) (lf 7315497035) (lf 1657386792527724592) (lf 14631067738)) (node (lf 96218878664843) (lf 9003002018649834406036) (lf 16980599019) (lf 96218878664843)) (node (lf 16443187381) (lf 68725987057693) (lf 3359055) (lf 16443187381))))) (node (node (node (node (lf 1204359) (lf 1499191) (lf 139103322218715) (lf 3162451)) (node (lf 7674638256168252833928) (lf 869298094524989600) (lf 62129454243913) (lf 83572547584016)) (node (lf 53328528793629) (lf 15906480331) (lf 132506789224625) (lf 16912769148)) (node (lf 4094009387) (lf 1540279456911376406) (lf 2072701) (lf 4094009387))) (node (node (lf 11208417415) (lf 106115288719541) (lf 123160269373654) (lf 3473761)) (node (lf 1237015) (lf 1679561) (lf 1630362445917470762) (lf 10200793112)) (node (lf 1008894837687255184) (lf 62127843418129) (lf 138005018599603) (lf 1876026)) (node (lf 131403384971407) (lf 48934106505241) (lf 1139544861982818492) (lf 131403384971407))) (node (node (lf 10403045515) (lf 3959775259) (lf 1013431976446263456) (lf 3285391)) (node (lf 48932092846089) (lf 127008023044231) (lf 62129722712109) (lf 119857237147676)) (node (lf 1026919682631073954) (lf 63227757764691) (lf 136905641320661) (lf 126458199326806)) (node (lf 132503030849709) (lf 136903762026649) (lf 3408159) (lf 132503030849709))) (node (node (lf 1171471) (lf 532535) (lf 2007269) (lf 3408249)) (node (lf 120407060603019) (lf 1663051) (lf 9298240007367613317292) (lf 1875998)) (node (lf 11879653543) (lf 8929206032956583854226) (lf 1693419987324829752) (lf 136354475212896)) (node (lf 1089970077883973778) (lf 8191345281055680184474) (lf 3522875) (lf 1089970077883973778)))) (node (node (node (lf 1335435) (lf 101717107859607) (lf 139103322218701) (lf 3424599)) (node (lf 12013707411) (lf 106115221553312) (lf 66528037642313) (lf 95667175669776)) (node (lf 18143888220177) (lf 14832738445) (lf 1085498367650955440) (lf 13087653934)) (node (lf 15906218155) (lf 119311441649815) (lf 1711436585662906428) (lf 15906218155))) (node (node (lf 40133852274697) (lf 106115288719513) (lf 1585320401323032608) (lf 3359079)) (node (lf 47830836387863) (lf 1876173) (lf 130307900334251) (lf 117657945423896)) (node (lf 1368227) (lf 123709085556881) (lf 1126034063570518194) (lf 16241279034)) (node (lf 1071953480082866318) (lf 53332287234073) (lf 16779165918) (lf 1071953480082866318))) (node (node (lf 13624369291) (lf 68723839311925) (lf 106994141352965631956762658) (lf 3457393)) (node (lf 88520954929289) (lf 4899528713) (lf 110016382146554406048989228) (lf 286750)) (node (lf 127005875314855) (lf 63227757748243) (lf 139104933028053) (lf 136353804124246)) (node (lf 106114751766673) (lf 8265118743802991411352) (lf 3178789) (lf 106114751766673))) (node (node (lf 3154370575) (lf 483375) (lf 1612345848116297766) (lf 3506553)) (node (lf 85837127663781805736280084) (lf 6107521035) (lf 16040943847) (lf 16241279006)) (node (lf 12416589993) (lf 14832804051) (lf 136905574121688) (lf 128658296356966)) (node (lf 7852171285) (lf 9224371956382669815962) (lf 3195205) (lf 7852171285)))) (node (node (node (lf 873787397950750854) (lf 101167352135830) (lf 9298167940976811344076) (lf 3391835)) (node (lf 12013756563) (lf 1630403) (lf 136904835915945) (lf 119856431841296)) (node (lf 106113677893785) (lf 183623811153934) (lf 1666395641519816754) (lf 105565330604086)) (node (lf 15906349229) (lf 999917878962176198) (lf 139105067180221) (lf 15906349229))) (node (node (lf 1138699) (lf 136901614297241) (lf 123710025179297) (lf 3506535)) (node (lf 100615582834823) (lf 5839069255) (lf 9224444023324234498250) (lf 128653061865496)) (node (lf 10773348927599370633250) (lf 132505178546321) (lf 2007157) (lf 14631329882)) (node (lf 62126769446957) (lf 136903762043093) (lf 3449251) (lf 62126769446957))) (node (node (lf 15944059559947) (lf 68723570745373) (lf 8929278099347788546210) (lf 3359091)) (node (lf 7969822186296669536392) (lf 15638012103) (lf 132507057873069) (lf 475166)) (node (lf 6715398561535624495238) (lf 120410953392339) (lf 9150688575524852891828) (lf 126458467762266)) (node (lf 132504104607913) (lf 1558296054712582170) (lf 3326245) (lf 132504104607913))) (node (node (lf 1187857) (lf 385055) (lf 128108608413863) (lf 3375485)) (node (lf 121508719763613) (lf 129207314768011) (lf 1974385) (lf 475171)) (node (lf 8560118009301034123400) (lf 16443449557) (lf 136904768684216) (lf 138554572243056)) (node (lf 12148170901) (lf 51133398294557) (lf 3342661) (lf 12148170901)))) (node (node (node (lf 11208302727) (lf 1515577) (lf 9298154428528259072156) (lf 3318163)) (node (lf 29139004497941) (lf 11953940565911115726914) (lf 8855486620552901755048) (lf 133050571571216)) (node (lf 106113677861009) (lf 5436416017) (lf 138005152948403) (lf 14362001466)) (node (lf 97318524510351) (lf 999917328870719638) (lf 1139548161054703836) (lf 97318524510351))) (node (node (lf 9597722763) (lf 136902151184553) (lf 123709622460577) (lf 3457387)) (node (lf 963853893275631750) (lf 5839052807) (lf 9224435015574619766954) (lf 10940022812)) (node (lf 1482921) (lf 1080987069898653840) (lf 68727597867093) (lf 16107724912)) (node (lf 62126769446929) (lf 136903762043081) (lf 3383707) (lf 62126769446929))) (node (node (lf 95117487743115) (lf 139101174472877) (lf 958565) (lf 3506547)) (node (lf 50029725442067) (lf 14027399305) (lf 139104127393965) (lf 14362001438)) (node (lf 3825541159) (lf 133605092909203) (lf 66528306077785) (lf 126458870415456)) (node (lf 100617462112403) (lf 121510733439131) (lf 3326251) (lf 100617462112403))) (node (node (lf 82209907429036952849055752) (lf 106115557171377) (lf 1071984270166769830) (lf 3473789)) (node (lf 10551681742394114621454) (lf 7315628109) (lf 1657386792259289136) (lf 15033720928)) (node (lf 129204361732267) (lf 1761367) (lf 16980599003) (lf 129204361732267)) (node (lf 12685058197) (lf 68725718556701) (lf 3408207) (lf 12685058197))))) (node (node (node (node (lf 1335431) (lf 30239992635415) (lf 139103053766861) (lf 3277139)) (node (lf 1204243) (lf 106115490054320) (lf 62129454243881) (lf 85771570872336)) (node (lf 18144022437905) (lf 14832771277) (lf 1085498367919587536) (lf 100067235512366)) (node (lf 11879686315) (lf 1540278906820018198) (lf 68727329235005) (lf 11879686315))) (node (node (lf 13355901063) (lf 101717107974297) (lf 1843297) (lf 3490145)) (node (lf 17044108140563) (lf 1745097) (lf 1630362445917274154) (lf 10939990040)) (node (lf 319523) (lf 62127843385361) (lf 138005018468531) (lf 15435874362)) (node (lf 131403384938639) (lf 66526426882073) (lf 2056431) (lf 131403384938639))) (node (node (lf 11476787339) (lf 11584825526706189451290) (lf 1013430876934635680) (lf 3375473)) (node (lf 84628054252200188107210772) (lf 963880284776317062) (lf 68727060930637) (lf 123155772080156)) (node (lf 1368103) (lf 63228026200147) (lf 136905641320629) (lf 128657222615126)) (node (lf 106114751783081) (lf 136904298930377) (lf 3440927) (lf 106114751783081))) (node (node (lf 1140973575) (lf 532527) (lf 1892455) (lf 3424633)) (node (lf 85772310036618) (lf 6107537483) (lf 16175194347) (lf 15435874334)) (node (lf 12416524455) (lf 5973385299) (lf 136905641238745) (lf 138553498501216)) (node (lf 1482805) (lf 9224371956933029675162) (lf 3350935) (lf 1482805)))) (node (node (node (lf 1597579) (lf 100617327796375) (lf 123709890863261) (lf 3473751)) (node (lf 10403111059) (lf 614467) (lf 66528037642281) (lf 9664151568)) (node (lf 53328528777241) (lf 15906480269) (lf 1085497268139327664) (lf 123156980039726)) (node (lf 12685025453) (lf 122609976631447) (lf 1711436585126035516) (lf 12685025453))) (node (node (lf 110512261243017) (lf 136902151184567) (lf 1585320401054597152) (lf 3408231)) (node (lf 47830433718279) (lf 1876181) (lf 138004616011947) (lf 119856968712216)) (node (lf 1400995) (lf 132505178579089) (lf 1126034063570387122) (lf 16643981370)) (node (lf 1071953480082833550) (lf 66526963769369) (lf 3162371) (lf 1071953480082833550))) (node (node (lf 13624500363) (lf 68723839311917) (lf 133606435250403) (lf 3482023)) (node (lf 119307817394327) (lf 99135754527527676485877768) (lf 110016824868412175078228012) (lf 1335326)) (node (lf 100617059360903) (lf 63228026183699) (lf 139104933028021) (lf 138552827412566)) (node (lf 132504104607917) (lf 1794139) (lf 3195173) (lf 132504104607917))) (node (node (lf 96216999387275) (lf 483359) (lf 1612345848116068390) (lf 3539321)) (node (lf 85837127663781805736280076) (lf 129207314784459) (lf 16040943791) (lf 16643981342)) (node (lf 15637815465) (lf 16443416787) (lf 136905574121656) (lf 136355146301546)) (node (lf 93091568025198314593337364) (lf 1810525) (lf 3227973) (lf 93091568025198314593337364)))) (node (node (node (lf 4764803079) (lf 828762948696850582) (lf 8265136760400524181660) (lf 3473755)) (node (lf 14161240211) (lf 1663171) (lf 136905372803273) (lf 123154966773776)) (node (lf 106113677893777) (lf 183623811121166) (lf 1666395641519685682) (lf 12885426234)) (node (lf 8707709976289488486540) (lf 999917878962176150) (lf 139104664527069) (lf 8707709976289488486540))) (node (node (lf 5033287691) (lf 106115288703129) (lf 123710025113761) (lf 3359083)) (node (lf 118209782161559) (lf 6912811079) (lf 9224444023324234498218) (lf 136349643374616)) (node (lf 1417379) (lf 132506252353681) (lf 68727597867123) (lf 15033983072)) (node (lf 62125695672337) (lf 119311441764505) (lf 3482023) (lf 62125695672337))) (node (node (lf 24740957921293) (lf 106115557138589) (lf 827491) (lf 3391859)) (node (lf 7969822190145161560200) (lf 13490512009) (lf 139104127639757) (lf 12885426206)) (node (lf 8486285992611741450374) (lf 133605092925651) (lf 9298262528114529304756) (lf 133055537627226)) (node (lf 132504104607889) (lf 1558295504352788506) (lf 3211559) (lf 132504104607889))) (node (node (lf 26939175854093) (lf 1581121) (lf 1071984270166999238) (lf 3391869)) (node (lf 8117414157133615939732) (lf 981896882577490058) (lf 1657386792527921232) (lf 1335354)) (node (lf 1400875) (lf 16443482325) (lf 1121530463204868280) (lf 138555109113976)) (node (lf 16443154611) (lf 51133398229021) (lf 3375433) (lf 16443154611)))) (node (node (node (lf 10134610055) (lf 66524279119897) (lf 15101321435) (lf 3375457)) (node (lf 99516339658901) (lf 1646787) (lf 9150634525732254580904) (lf 136349106503696)) (node (lf 123708011454617) (lf 7584096337) (lf 134706483716307) (lf 14630469690)) (node (lf 97318524477583) (lf 1777753) (lf 1139548161054703804) (lf 97318524477583))) (node (node (lf 10403029131) (lf 136902151184537) (lf 1013431976714764496) (lf 3506539)) (node (lf 1253401) (lf 6912794631) (lf 9224444022773874507946) (lf 10469457948)) (node (lf 1482925) (lf 1080987069898621072) (lf 68727597867061) (lf 16913031292)) (node (lf 91880723694654925561987088) (lf 119311441666201) (lf 3522833) (lf 91880723694654925561987088))) (node (node (lf 112711552835723) (lf 139101174472861) (lf 1876195) (lf 3309941)) (node (lf 50031738724379) (lf 15638143177) (lf 9298240007368016167084) (lf 14630469662)) (node (lf 2751782921) (lf 133605361344659) (lf 1693419988130267224) (lf 128657893703776)) (node (lf 133602945179827) (lf 138003542139035) (lf 3211569) (lf 133602945179827))) (node (node (lf 114909770817679) (lf 106115557171361) (lf 1071983720075411622) (lf 3506557)) (node (lf 1318945) (lf 100344827939109294114947084) (lf 132507192074449) (lf 1876131)) (node (lf 129204361715851) (lf 1540279456911474758) (lf 16846315755) (lf 129204361715851)) (node (lf 16443220149) (lf 68725718491165) (lf 3440975) (lf 16443220149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac23bcc3590729 0x1a0c316477b85b2 0x1dfe33486668efb 0x1e0633386690c95) (w 0x188a1dfc3bf0561 0x10bc3c1c6670cd2 0x157a3c3c5630f0b 0x1df433147898906)) (q (w 0x18ce2db86328f17 0x191a180c3010ef5 0xc44158478d8d06 0x172e2dd85ca8f1f) (w 0x133c2f786610c85 0x53c10c44cf853a 0xa6c25a45ef816a 0x44c2174791852e))) (q (q (w 0x9cc36b47938652 0x99438947158e2a 0x11d424f426584c6 0x7ec2ac447585aa) (w 0x143418485088f2b 0xb641cd47978b4e 0x1e34316479985a2 0x11bc3cdc4f70c5b)) (q (w 0x13e23cec4c30906 0x130c24185650f02 0x6b402484ba8f3f 0x19dc33c86208f43) (w 0x19d23d2c42d0f47 0x97c37847a78b7a 0x18a431347a98dae 0x180632786008f57)))) (q (q (q (w 0x1dac11f83c90aed 0xa3211fc46108ca 0xcc4222457783aa 0x180e31486028f5b) (w 0x523d7c26b0da9 0x184a071c0e301ca 0x1ece30f87b18d06 0x1c6c37b80e30e3d)) (q (w 0x1cd437d801481c7 0x1ed63d886748df7 0x1c16382873f0029 0x1bf637e87370029) (w 0x1bde38d86f70029 0xa24146818f04c1 0xa742d985f48e7f 0x102415847b78baa))) (q (q (w 0xedc1df440d881a 0xefe0a881aa876f 0x3a6075800b01d1 0x3ae15886ff0029) (w 0x1bfe14b829907c5 0x1822306c6690c19 0x1eee33187b98d06 0x1ef6131826f0dad)) (q (w 0xe143dfc60d0bfd 0x5ec0d647c1862e 0x1f160e0828a8f87 0x1ee430f47c784ba) (w 0x1f2e33c86768f93 0x16e62dc86270859 0x1b423e6c1c10289 0x1c1e38387cf84e6))))) (q (q (q (q (w 0x1c1c13a82710da5 0x4d42d985d48e0f 0x175630483848b67 0x16b2304c5430ae1) (w 0x71c3e647d18842 0xa5414c839c8f9b 0x1f560e582868fa7 0x17ea3ebc5430a59)) (q (w 0x113c25b47d98f4e 0x1f762be85ac8fb7 0x187c3efc6830bf5 0x18523f1c3170fc3) (w 0x1f9630586158cf2 0x183a3f3c6010b91 0x1fa61c2846f0c66 0x15d40ff816f0289))) (q (q (w 0xa2a3f5c18f0ae2 0x4c410947ed839e 0x8fc3f587ef825a 0xa24146855b0792) (w 0x84a11fc22d023e 0x1f340d087eb83e6 0x3a402847f18fde 0x1b4413787088fe7)) (q (w 0x9d413686d48e13 0x17fa3fbc7090feb 0x1fac3e647f98cd2 0x11f23e6c7ef02a2) (w 0x6c23f7c15109e2 0x99c36847fb82a2 0x9d438542678dae 0x11fa133c26704d2)))) (q (q (q (w 0x11ba13ac2950536 0x1b9c375870b8906 0x1ff431684fc8ffb 0x1ff637386eb0906) (w 0x1bce379870d0029 0x1c36376844b0dd1 0x1bba051c1f50145 0x119429547fd8ffa)) (q (w 0x4b40ab47ff88be 0x142416d849e82af 0x14740f248018a16 0x71c0d7480383ee) (w 0x11942b748058296 0xb7c286480788c2 0x16dc326480985b2 0x1d9c1fc87508b6f))) (q (q (w 0x65425d464d8d8e 0xc2427247518312 0x1a0c31b480b88c6 0x19663348658901b) (w 0x1952407c78d0c6d 0x204e32388118d06 0x9823d3c7a70ca9 0x198c2b2481583f2)) (q (w 0x13ec40784a6902f 0x16342da867a901f 0x118c27145b58cce 0x20663e586648ccf) (w 0x17342d7c6710b5d 0x1bba40dc1350002 0x19e432b481d8a6e 0x14544088662903f)))))) (q (q (q (q (q (w 0x16f432a85149043 0x195c33c862e8cab 0x208e17080308caf 0x129240ec81d0de1) (w 0x192231bc5bd0c6e 0x61c0c048258f96 0x16ee2dd85e4830f 0x114e099845f08a5)) (q (w 0x1796025804d097d 0x209e0238049097d 0x10c621887830ac9 0x16722fdc78d0bf5) (w 0xdd42aa478d8a6a 0x20ae0e586ea9053 0x1e3628984c10f19 0x6b231ec64f0c79))) (q (q (w 0x1552327c189031e 0x20b62d1859d03fe 0x167a31cc6790c71 0x1382417c4c10a6a) (w 0x19c430245038a06 0xb540ba46058bd6 0x130c2c7417585ae 0x16041ac83ec9063)) (q (w 0x20d626184fa9067 0xac2334c6690c61 0x100421f48378806 0xdcc15848398766) (w 0x20f621c83e29077 0x20fe1d983b90561 0x86a1e3c3c70561 0xdb4158484183b2)))) (q (q (q (w 0x15d40fd85569087 0x100441b48458ada 0x211e1d38562906f 0x128a424c1890351) (w 0x14d42b6478d8f1a 0x5c424e484b8902 0x15d2426c56d0ae2 0x5fc0d8484f82de)) (q (w 0x1aac353801490a3 0xa340fc828a8d4f 0x16f433a858e8d57 0x42d785ea8b7b) (w 0x13bc22845af853a 0xcc415845eb89e2 0x1114183844090a7 0x1ede3db813490ab))) (q (q (w 0x114242bc3f90b1d 0xb4c163445188be 0x1064155841a90b3 0x106e194842e8833) (w 0x14aa42dc6290ca1 0x10142d0485d86ee 0x1f6e27687da90bf 0x21861f6830307cd)) (q (w 0x322431c1dd0429 0x16ba015c02b0442 0x11f2432c2e705da 0xbe2433c2db05a2) (w 0x21a61f383e3009a 0x10fc22081190675 0x138a435c2ab054e 0x16f430944e38616))))) (q (q (q (q (w 0xe341bd45bd87a2 0x1f8421446138722 0x128a436c31f062a 0x1f24217486f8986) (w 0x4541444871870a 0x20b62d3882c90e7 0xd0e1a583430b5d 0x214a1a5c3c3078d)) (q (w 0x36c1ea43c78656 0x644271485385d6 0x12e243ac50d0a0e 0xb6418082b10612) (w 0x160c2bf836490ef 0xebc3c2856490f3 0x1a8a43dc4830f0b 0x167243ec6850206))) (q (q (w 0x6c019487f8af2 0x189a00dc0850106 0x6e427c462790b6 0xc7c216485b891e) (w 0x220e0b281569103 0xa722eac6830ba9 0x1e2c2b245f58bea 0x16b2341c48308d6)) (q (w 0x18b423548858afe 0x1842443c4f70c5b 0xb241ca46118c52 0xe5401383969113) (w 0x13dc31384289117 0x223e10e828c911b 0x19de33c86770b1d 0x222233cc11f0511)))) (q (q (q (w 0x8cc2ba48899116 0x224e1dd884c9123 0x55a44ac3bb087d 0x225e1098215004a) (w 0x10fa3d9c7b30859 0x16b244cc30b0612 0x120c235489b89ce 0x227e0498214913b)) (q (w 0x22862a381df0a59 0x228e27b88250b11 0x15b2452c0ff085d 0x8bc10c48a78922) (w 0x22ae2a1887e9153 0x2222456c61f0859 0x5ac24e48af8776 0x14ba459c5751163))) (q (q (w 0x162245ac54703be 0x1f2421448b78a6a 0x17cc14e48b9870a 0x14cc0fb85588be7) (w 0x1e0c2af48bb8a56 0xc543f0842c917b 0x181414e48bf80d2 0x1f8e3f1842e8c0b)) (q (w 0x222230cc6290c31 0x13c17b48c18766 0x18c2461c4b7096a 0x103443f46318ff2) (w 0x231615d83128ff3 0x11b2463c41f0b59 0x9410948c9828e 0x8bc2b848cb842a))))))) (q (q (q (q (q (q (w 0x114e14d8452919b 0x1142046c08d0145 0x4c40f240a38266 0x556096815483cb) (w 0x15521b0c29906c1 0x11942ab445188ca 0x115609984548aab 0xd92163c295058d)) (q (w 0x4bc0c043658532 0xbde14b82f68303 0x5621b1c29906c5 0x118423a4159825a) (w 0xb2614a82c888eb 0x1e520f1c13103c5 0x11942ac455788ca 0x138623184e08ab3))) (q (q (w 0xc0217cc29705f1 0x118424d4301852e 0x1276230849c8937 0x1392250c4610941) (w 0x118c26f44e588c6 0x127e230849e89bf 0x20ca3cac1311005 0x119441448038846)) (q (w 0x61e09781869053 0x21622f5c1330bd5 0x15fc3ed4833852a 0x216614c88788fb7) (w 0x2252138c2710f9d 0x11742a047cf8842 0x49e09381488a83 0xd420a4c45b0999)))) (q (q (q (w 0xa441a943518522 0x5e6094817886a7 0x140a226c12b0899 0x15f442f44cd88c6) (w 0x20e621088388a07 0x21aa3e6c27d0f99 0xa3c432485f8816 0xd0e1488342851f)) (q (w 0x4d2000c5b10001 0x173c09a45b18b9a 0x173e2e881348b9b 0x7ba09ac5d30269) (w 0x17b414e41ef8bc2 0xa762f8829c8ba3 0xbfa167c5f7059d 0x16fa17fc6290bf2))) (q (q (w 0x17a42e045bf8bd2 0x170e2f485c28b83 0x176a0f7c5e903dd 0x19cc2e645d38ce2) (w 0x174633985d08b9b 0xa722e7c6610b9d 0x1874000429d8c8a 0x176e30e85f28003)) (q (w 0x522eec5e70bb9 0x4e400a412d825a 0x4ce09980148273 0x52097c12f0029) (w 0x4dc00a41318262 0x17863678014826f 0x522f3c7030029 0x1c0400a45e98d7a))))) (q (q (q (q (w 0x5634580148bdb 0x512003c0070289 0x440a2400d801a 0x51637c81448023) (w 0xa4e22b82930899 0x1152226c29b0145 0x5ac23a445588be 0x11d622f85ea88af)) (q (w 0x512099c29b0265 0xc2426641458e72 0x178636d85e0899b 0x17a22f3c73d0bcd) (w 0x1cec2f645e98d82 0x5634880148bd7 0x23122f6c27d0fe1 0x18542fe45f185d6))) (q (q (w 0x17de2bc85ac8be7 0x17e600680070261 0x1eda30ec30b0a15 0x2172314c4890916) (w 0xdbc299464586da 0x13a42d646618a5a 0x14340c886668ce3 0x1ed41ea46738a0e)) (q (w 0xfe406f858f0d17 0x151445346918496 0x1b0612d828a8d7b 0xd82367c3f910a5) (w 0x20942c546f98126 0x1c379470189f6 0x14ba379c00d0022 0xad41a147038682)))) (q (q (q (w 0x1fc624888748e73 0xa2a412c2eb0d21 0x17fa42ec1b30492 0xafc18b48658cb2) (w 0xd3c147486b80ce 0x21e62f983d0869f 0xf4a44ac7cb0c5d 0x1f941c048a78f6a)) (q (w 0xd241d380ad07a6 0x233e27685ac918b 0x16f626182eb0b79 0x1632457c421115d) (w 0x229e12580df114e 0xf42468c6010631 0x36c46248d385d6 0x235624787b6918b))) (q (q (w 0xa1a46bc18d09c9 0x236e0d988d9843a 0x13da46ec61507ad 0x8409648df8982) (w 0x16d62da856291c3 0x110a462c3f91189 0xfe445348e38636 0x132426387b6914f)) (q (w 0x132626184f6898f 0x1ede06d83f907a5 0xe72472c1ff08a1 0x23942d148e78566) (w 0x1c44379459d8b3a 0x181630283528de7 0xac2388c34111a5 0xe52208c4110826)))))) (q (q (q (q (q (w 0xf44469c2b30682 0xe54049836491cb 0x190c0a448e98736 0x190e16184768293) (w 0x14221a9c60706a5 0x1432475c50b05b6 0x113c25a48ed83ae 0x15940f5854091df)) (q (w 0x15241ab852a8a83 0x15042af45498af2 0x23c62a5852c8a83 0x1454289808906a1) (w 0xd4612b800c8113 0x23ce08b81d70519 0x16b247ac2b30735 0xb0c1ca48f78b06))) (q (q (w 0x16343d1842a91f3 0x23f604680d491f7 0x23fe23f82d508f1 0x113c47783031185) (w 0x2406162839a91df 0x240e15382d111d1 0x241615382c311d1 0x235a3f3c7e70629)) (q (w 0x235e25a84bf0616 0x241e18a85fb09f5 0x163a484c22f050d 0x92c216890b8f46) (w 0xb943c6490d87f6 0x15f41f383e90682 0x8640f881e48f1b 0x13a43f8490f8436)))) (q (q (q (w 0x125e24b82b08fe3 0x24461de83b50561 0x2402321c4930c85 0xf1415849018176) (w 0xc1c3bd43cb8796 0x8340aa477b86e6 0xe6c23d802502ce 0x153c114856e82ab)) (q (w 0x176600085d882cf 0x244e2d885d302f1 0x13da23bc48108ed 0x18942db85891096) (w 0x15c2425c6210f96 0x7fc2aa49158452 0x233e2bd88ce922f 0x246624e813d0aa9))) (q (q (w 0x246e33f831b0b71 0x16b21a7c347069d 0x151c48a491d8af6 0x247e313842c922b) (w 0x2486185830507c5 0x2442203c4071155 0x16041ac84231242 0x132618f84c89157)) (q (w 0x101e48888ab080d 0x1272455c5b711bd 0x189c27d48df82de 0x1672491c42d1243) (w 0x16762bd82b109ae 0x10aa492c5370b19 0xd041ce47838f06 0x6d40dc85b2924f))))) (q (q (q (q (w 0x12040d984f8836b 0xa220dcc56f050e 0xc0c41d4929845e 0xd7405c83969077) (w 0x82e10585309257 0x210a496c7cb116d 0x176c32f48438606 0x13dc313842e8cbf)) (q (w 0x24c61b58364925f 0x197245ec8bd085d 0x16dc27b465d8c22 0x24d631384fc9267) (w 0xe0249bc3290836 0x1f941c349398692 0x764109493b87a2 0x24fe2a78570927b))) (q (q (w 0x242e1fd890b0855 0x25062b783750aa9 0x106e19489210835 0x13f247dc3fb11f5) (w 0x16d2490c5b7063e 0x14f426345b58a6e 0x8842b249438a7e 0x37c1e94945891e)) (q (w 0x22044908624928f 0x2526129858c9243 0x252e33f87ab1101 0x253601280930259) (w 0xf524a7c7df062d 0x123c263495185d6 0x102c158448d891a 0x112423b448f881e)))) (q (q (q (w 0xdd41b5852a88ef 0x255603881ae92a7 0x16824abc36b06c1 0x61c0d8495983e6) (w 0x12bc2d64187835e 0x1be24aec50b12b7 0x1ee440b436b86d6 0xf5c3f2837e8df3)) (q (w 0x1f863f083148fcb 0xa222a0c65f0a81 0x197e12b8237846e 0xa22360c1cd0d81) (w 0x1e2c237481784ae 0xb8c00d478b8aca 0x562042c08502e6 0x15742c4415982d6))) (q (q (w 0x15763d8895082d7 0x1aea4afc36f08a1 0x92c35d49618222 0x18e440f878c92c7) (w 0x211448c884c8f1b 0x195e32b8512908b 0x24661ca894d0735 0x2536048801f0261)) (q (w 0x259609d81c51001 0xb224b3c0910261 0xb4e1ce839705a6 0x14ca4b4c3590a65) (w 0x25ae1ac852b03ee 0x8624b6c4eb0359 0x4b40d8496f82a2 0x8940f24971825e)))))))) (q (q (q (q (q (q (q (w 0x1daa4b9c21b0432 0x174c2d8476b900e 0x174e17284a88b63 0x25d616f82d50735) (w 0x12f22cdc59b122d 0x160c17783e90616 0x84011847e922f 0x206640c858a92ef)) (q (w 0x162a420c1471081 0x15c40d49798986 0x26c076405580aa 0xc1425f40dd81ba) (w 0x1b4344497b896e 0xaec18b497d80d6 0x260619184fc92ff 0x10ba497c31f125d))) (q (q (w 0xfa23f0c31f0fc2 0xbbe20f82ef0806 0x1b724c1c31f0629 0xb6c2b949858576) (w 0x13bc428457385b2 0xfcc3d983d490a3 0x1c8411f872e8f67 0x8fe35487130e2e)) (q (w 0x261e0e381c1000d 0x26260e381c10bf1 0x6ac4c5c1890301 0x263e3728010931b) (w 0x1c9400680070ded 0x3400385e09323 0x1b4a4c7c98f0dca 0x17cc18a47af8f5e)))) (q (q (q (w 0xbac191899387aa 0x13ac394872b132b 0x4b40d5499789de 0x5140068007025e) (w 0x6ac02288e09333 0x9bc38948e1835a 0x444c8499b84e6 0x26764cd87ae9323)) (q (w 0x1944ca499f845a 0x268617587b2932b 0x1c524ccc0111331 0xdb41b2426584ca) (w 0x17ec18a471587ba 0x20c24d1c8350bf7 0x1582345c2eb0d16 0x20642b048219042))) (q (q (w 0x269e29686ec934b 0x1b524d4c3230d11 0x23824d5c99f0f7a 0x86a0e2c4eb038a) (w 0x2692470c14f016a 0x25924d2c4c30906 0x19842ab49ad89d6 0x9a438b46618a5a)) (q (w 0x267e4cf87bd1356 0x199a4d5c4eb0355 0x26be284850d0612 0x37c17583210f65) (w 0x1e0e3c185629363 0x11e2163c8ff058d 0xd2445349b3889e 0x26de26c89ac936b))))) (q (q (q (q (w 0x1b2e1f883f30d95 0x20024dcc91f09f9 0x10ba4ddc14109aa 0x43c35f49bd863e) (w 0x11d429649bf8d52 0xaac19c49c18b4e 0x1d641d786ae9387 0x1d66191887a8d5f)) (q (w 0x1f8a4bac975093d 0x44c3ac49c58642 0x1e3e19f878e8eb3 0xb4a31bc6370c3d) (w 0x1f7c18a49c789e2 0x17ee17585fa9393 0x272e2d9862b0525 0x26824e6c2eb0625))) (q (q (w 0x234430b49a1863e 0x273e190842e91a3 0xc624e8c4ed08f9 0x894006431990f2) (w 0xfec3ad48798456 0x1a72362c6cb0d8a 0x107234ec6a10a6e 0x167a365c44110aa)) (q (w 0x1ac3e049d38a86 0x1752035c2bb0646 0xaec43845d58576 0xc5c3ef82ce93ab) (w 0xb618e802d0912 0x1392167c8d107a9 0x245c41384bd09ce 0x138218ec049008e)))) (q (q (q (w 0x71c0a248d18616 0x27663ec831493af 0x203a381c5350e05 0x1072407c2eb0646) (w 0x19324edc2a5054e 0x8f4146464d8d8a 0x277e4d286e893bb 0x16824f0c4c30dd1)) (q (w 0x1b3a468c59f11a2 0x1b824f1c6750f62 0x44c20d49e58842 0xccc15849e7875e) (w 0x940d7432d865a 0x259c2d58333803e 0x114a4f4c2190426 0x27ae25d84b90afe))) (q (q (w 0x15bc2b882df1161 0xdd415388b293db 0x1bb21bac9ed0aaa 0x107c29786df136a) (w 0xa9c4e145558b52 0xcf4152833e9167 0x6340c881aa867b 0x11c0c0433f8b56)) (q (w 0x120c27c49b5835e 0x27be29084529387 0x1b724f8c1210889 0xb943a849f38692) (w 0x27de02680e693eb 0x142c28784e9093d 0x27e61e3843e89d3 0x1eba4fdc3950db9)))))) (q (q (q (q (q (w 0x1ef24fec4991122 0x263c2a785710472 0x1f524fec6d513fa 0x27fe3fb87bd04b2) (w 0x1b5424c856b131e 0x8944ff456b93fa 0xac24fec6d50f5e 0x163c3784335866a)) (q (w 0x165626082490b2a 0x1ecc2b8843d0dc1 0x142c2c6831b0a6a 0x130c3d886eb0cea) (w 0xbac34883d50982 0x1ef4117828d01fe 0xfe406f824b0b4e 0x280e1e388449403))) (q (q (w 0x1b741a488a70da9 0xdbc3768535115e 0x1b6c37285671406 0x221a502c58505b6) (w 0x230c374870d0986 0x202c42f85a90b56 0x1274502813b0d76 0xaac1e7831b0dd6)) (q (w 0x114c2a686f10786 0x1b7415d84810a8a 0xa9c1b786db115e 0x18c423543c38dce) (w 0xaec374870d0be2 0x18c632b846a8a9b 0x263c25c817d0da1 0x126428084ff12fa)))) (q (q (q (w 0xcde2a883c3066e 0x15ec36884ef0969 0xac4501897d0612 0xc5c1728337065a) (w 0xc6c37286db0626 0xcb6229856705b6 0x29410382170da5 0xd2428b838703b2)) (q (w 0x141644207828e 0xdbc10bc36511d2 0x11ba19bc8af0842 0x207c3068669040e) (w 0x1532103c5fd0bfe 0x1b7415d8207065a 0xc6c36d86ed066e 0x15a424083cf0a6a))) (q (q (w 0x81e373856705b6 0x1aec11d810f0d49 0x7e43d4825d131e 0x1b5c2c2828d0516) (w 0xcde0c7898e865b 0x1b4a1e1c0f912c5 0x124c15844ff842a 0x24c10a81588a03)) (q (w 0x209c0d64159800a 0x259a28bc14f0bc2 0x6bc10c821300e2 0xe842ba86ee8a9b) (w 0x1e942c64657873e 0x27c43de46d187f6 0x132419186e10d12 0x1ba426184f70636))))) (q (q (q (q (w 0x19f42db84810dd6 0x92437584c30b16 0x15fc37486d50b52 0x16343ec85f08da7) (w 0x1b8444483f10dba 0x142c373831b078e 0x1ba436988eb0922 0x15fc2a2851b0dbe)) (q (w 0x92437286db0b02 0x16a40c781950a6a 0x159c2c986f10b4e 0x1b4e2bc87d68b27) (w 0x34a3d2c22f0425 0xe9c35447d7933e 0xa448c47d98e5e 0x202e16d84a08053))) (q (q (w 0x209e146820d0351 0x1ff44c781470fd5 0x6cc0e5818f0f9a 0x1fae3728289051a) (w 0x2e42f0817b104d 0x26ac19d48278382 0x4dc0c4882700de 0xa2c1cb80b9041a)) (q (w 0x1fac112898f0382 0x1b741ca888b0566 0xdb446686ef074e 0x1b9435282b106ee) (w 0x21544ce826f0db6 0xe7c222831b0882 0x12f429b89de8fd7 0xf641ed84530dda)))) (q (q (q (w 0x1bc44ed83950ef2 0x9740c481950dba 0x1bbc4c783a704b6 0x87411782250492) (w 0x1b9c1cf828d0516 0xe9c1ed89fa87b3 0x96437785ad13b6 0xa242ba85ed04ae)) (q (w 0xf640e0898f044a 0xaa41cf86a50dd6 0x8bc2ba43d98fde 0xb6c16883d8897b) (w 0x111422087eb0662 0xf664ce826f073e 0xa2414681ff066d 0x1bbc19bc22f0ae2))) (q (q (w 0x108435286dd074e 0x2674137839f07b2 0xe841d386b087b3 0x1adc1d187648883) (w 0xebc35644418882 0xebc35246ad8e86 0xf6419b86ef0dc2 0xcde4ce826f073e)) (q (w 0x71c1ecc22b0519 0x1ef44ce83370d63 0x148c04c81e4866f 0xb6c45846b783ee) (w 0x11ba3a1c43f13f2 0x14144b647eb8576 0xb3a282c2db093a 0xaac19d482785ca))))))) (q (q (q (q (q (q (w 0x1ab43a6433b854e 0x8bc37746ad8882 0x3c43708287075e 0x3c635280e90236) (w 0x1bc427e83f1123d 0x233425e854f0902 0x1b841d783290dde 0x3a44c786eb0236)) (q (w 0x6cc07f839f0d4a 0x3c40e081cb038e 0x1ef4137899d066e 0x3a40e4868881d3) (w 0xcdc4ce826f01e2 0xc8c18940e98f7a 0x21560fb821281e3 0x217e1cb86b70429))) (q (q (w 0x3a613780e90dbd 0x22c428282e30101 0x6a427584f10296 0x11409281c9035a) (w 0x1784072804b007e 0x119442f80bb0172 0x8bc25e88cd0846 0xebc1d186ef0dba)) (q (w 0xfe35286e1073e 0xc8c461c4c31145 0x1bac37886e907de 0x7142a184ef07c6) (w 0x7942d6804b009a 0x1e5435b85e10bf2 0x52c0a7809503ee 0x1b9436d8219042a)))) (q (q (q (w 0xc07340958a6a 0x120404a808f017a 0x1bbc11788cd097a 0x1a941cf86dd074e) (w 0xe5416a82b0812b 0x10fc41c83dd0806 0x13c43fd41c5883e 0x52c0e381a887bb)) (q (w 0x7141ee85050ff7 0x2e42f0804b008a 0x233425e885f0176 0x1b9436d841f045e) (w 0x191c40e8654838b 0x13f4376870d0a06 0x120c0ec896b03ee 0x1bac109898f0646))) (q (q (w 0x6cc14182810382 0x6a422685a709d6 0x48434488510362 0x1fec1ee86e70dde) (w 0xacc18d88868cab 0x1ba41ca843f0986 0xf841ef86f10e1a 0x1f7424185810b06)) (q (w 0x72c0d086eb0b5a 0x1c3423643df883e 0xacc32387790efa 0x1ba4261879d09ee) (w 0x13043cd43e18906 0xd54386882d08da 0x1bc420283e306b2 0x1bac191848307c2))))) (q (q (q (q (w 0x6b42d384ef09d6 0x1b9c32a814707be 0x12c026804507ba 0x48434486e5083e) (w 0x25c1cb404d8dde 0x71402680e70172 0x46c20f8689012a 0xe7c074803f0242)) (q (w 0x1ef419b899d04de 0x222c05c85e0807f 0x2ec4b9404d872e 0xd641ad85e1029e) (w 0x10143784095809a 0xc8c16883e1087e 0x13bc27582c90dd6 0x1baa074c6e70842))) (q (q (w 0x1c344fc86310906 0x1f742c183db103a 0x54437380e90b5a 0xe6c4b982b3028e) (w 0xc37786e50db6 0xd0421080950016 0x7161ac86ed06aa 0x27e418d83e10dd5)) (q (w 0x160c1ed86f1087e 0x1b9436d85ad0fba 0x1e321efc3550842 0x11b4378862f080a) (w 0x1bac191848307c2 0x13bc27586e90e1a 0x51c0a886e707be 0xf7e1ac86ed0842)))) (q (q (q (w 0x13c02481c10351 0x20b41f4830509c2 0x13ac27785a7080a 0xf863d3858a860b) (w 0x207412584c30a26 0x1c3437583050de2 0x1b9427784eb0dd2 0x24ca182c26f0dda)) (q (w 0x1bac32d84830986 0x10fc4fc85130636 0x1bc440e86e90e1a 0x16b43ee858307b6) (w 0x1bbc37286db060a 0xc1613786ed0682 0x11fc2d6858308a9 0xf7c18286e709e2))) (q (q (w 0xd641aa81c50722 0x108404a86ef0db6 0xbc41f241c584de 0xc8c44342f18806) (w 0x1bac38684830986 0xb0c16a86730dce 0x1ba437882b305a2 0x13c02481b0860b)) (q (w 0xc14158840107ca 0x16b43ee85810b06 0x108417886e50db6 0x13c02486548723) (w 0x1bbc1c885a707da 0xe4609086890842 0x16042c183051111 0x54407485ad0fba)))))) (q (q (q (q (q (w 0xe541788391028e 0x1aec04a8003038a 0x1084090811b0d12 0xe9c1d786dd0dc2) (w 0xcdc4ce839f0dde 0x1a9436d803f0f7a 0xf7445740e984de 0x10041f2804f0092)) (q (w 0xe5417882d50562 0xa1a0e2c41f097a 0xf6c2cd85ad0342 0x1adc10981510e86) (w 0x2540e2835906aa 0x233411786e50db6 0x2f204ac41f097a 0x84c0e2c093029e))) (q (q (w 0xf92178c6b7042a 0x14541f782430ba6 0x1ba4386824b0b1a 0x16042c186f10dda) (w 0xc1613785ad0fba 0x1bac17282bb01e1 0xc142d384eb07da 0x180c31c881f0f96)) (q (w 0x1b9c3f586350c5e 0x3c6137814702a2 0x218400184ef05f1 0x1e5405e85ad07da) (w 0x3c410c82130122 0x1aec04a86dd05e2 0x48408d841f0d12 0x233429a822f04de)))) (q (q (q (w 0x2222078c4bd0902 0x11b2182c39505aa 0x51c1c8c65b0c66 0x1bb438682130a26) (w 0xc141a083590d6e 0x1b6c27784f10dce 0xf7e21184810a6a 0x12942c682fd0539)) (q (w 0x22412182410c0e 0x18e440f87cb0a2a 0x1b9c386846d0c5e 0x1ba4109814702a2) (w 0x160c3ca86f10dda 0xf7c2d687dd0b02 0x1b74211885f0172 0x1b841d683a30752))) (q (q (w 0x12f429a848101e2 0x1a94074822f119a 0x9bc1cf86d90dc6 0xfc3de8337133a) (w 0x2254236403f879e 0x1d7c1d186b48113 0xa04424826081d3 0x7040a289888483)) (q (w 0x150c1208287038e 0x90e10781f703ca 0x13ac3ea864f1331 0xea640383750396) (w 0xeb60e0825d050d 0x7dc2a181e50022 0x1a2419489b887bf 0xa1c37581b30392))))) (q (q (q (q (w 0x6544cc44018faa 0x220437584990a16 0x19fc3d5842d0636 0x92414081ff0b1a) (w 0x1b9407f83f10802 0x6aa201c4810a6a 0x20142a68047808e 0x974092898f0296)) (q (w 0x1bc436d82810f52 0x71c0e0898e8a9b 0x1bc42a7854d050e 0x100e11786e10806) (w 0x1b4c37883f11185 0x1adc1b7831f06ca 0xc1437486eb0172 0x13ac278847510be))) (q (q (w 0x120420185ab09de 0x8bc46684bd0a6a 0xebc1d186ef0dba 0x1a9436d839f0dc2) (w 0x1a2c37544038dbe 0x153627784eb0dd2 0x1dc26382cb062d 0xc8c4c088a30376)) (q (w 0x19f42db86750fbe 0x151410340778b1a 0x9840ca850b078e 0x72c3ea849103fe) (w 0xda42a680770dd6 0x3bc0768947013a 0x1a0433a85c30f62 0x16141fc824b0b1a)))) (q (q (q (w 0x1b6436686e50db6 0x9bc35d80df0dc6 0x1f5203bc4810a6a 0x792165c56b04ba) (w 0xda610c82130122 0xda40a583ad131d 0x1dc37885430a9e 0x3fc1cf88cd097a)) (q (w 0x1a2408d86df0d4a 0x267401f84030242 0x9bc19b87bd04c6 0xda40a5898e80ef) (w 0x164418d843e8ad7 0x51c0a885ad0ffa 0x84c0d981a10566 0x154c0fb828711d2))) (q (q (w 0x9bc2b589ff03fe 0x22222a9c3ad0842 0x84c35b839502ea 0x263c278814b038e) (w 0x1b6c2a9854b0bee 0x5d61d6842104de 0xc540bb80650351 0x185c2dd8601048e)) (q (w 0xbac1a083d70c36 0x1ba4375852b0646 0x13ac23a81d90492 0x15e4109828709de) (w 0x15ac0a581c70bee 0xeb413786db131e 0x77c4e085f6848f 0x102427085a48aa7))))))))) (q (q (q (q (q (q (q (q (w 0x13342d244098556 0x18b44c04591887e 0xb0c37384830e1a 0x23a41598591081a) (w 0x108437286db0812 0x2472204c1b30dd6 0x154c204840d89de 0x91c4ff8259050e)) (q (w 0x1b7c36d83ad02ea 0x5d6210826f0dde 0x16402b88d50ac1 0x1dfc07680ef0186) (w 0x2494340867b0b86 0x1b8c36c86cd103a 0x1bc437783ab0762 0x11341ab85308813))) (q (q (w 0x84c10181510142 0x1bb449581df0afe 0xe7c3ea86eb0812 0x1bbc1d386dd0d76) (w 0x1ba2050c1e70d4a 0x1bb42bf85538d16 0x1bc41fc824b0812 0x15822cdc26f01be)) (q (w 0x30c02c80570c52 0x1bb407680ef103a 0x19ec2bf85c30efe 0x22642ca86670d02) (w 0x1b9c2cd86eb1002 0xa040f9821302a2 0x1b3437280ff0142 0x16b41d586e30db2)))) (q (q (q (w 0x1bc41fc824b0a9a 0xe7c090868902ea 0x1b7c08d86bb01be 0x1bbc1d386dd0842) (w 0xfc20186a500ee 0x9bc4ce83370f7a 0x79c09f813d04c6 0x251c02c860480af)) (q (w 0x1ec420480dd01de 0x1a0433a86eb0b86 0x14d40ff858d0faa 0x1b6407f81e700ae) (w 0xfe41d583b10dc6 0x1b740ba86f10496 0x1dc35286ef074e 0x48434486df01be))) (q (q (w 0x100c08d86bb073e 0xcdc131899d007e 0x251a02bc26f0f7a 0x1ec414e80dd06a6) (w 0x1a0433a82e90b86 0x1ba426188310d22 0x1b8c36c86ed0afe 0x16612583f904de)) (q (w 0x87c04e81db03dd 0x207449284090d02 0xec41d380df00b2 0x92c1fc86ef0756) (w 0x200202cc26f0de2 0x6240ca81ab02a2 0x72c3ea82610276 0x16b402b80590dd6))))) (q (q (q (q (w 0x1bc41fc824b0a9a 0xe9c36e842102ea 0x3fc1cf80770dde 0x48434486a50dca) (w 0x100c08d86bb01be 0x1ef419b8263133a 0x15e01f826f0dbe 0x6bc0d5817b00e5)) (q (w 0x1de210890102a2 0x26ec26088250dd1 0x164375807712ca 0xfe4125854d0b5a) (w 0x1b9407f839f0de2 0x1aec06f81210d12 0x263c14186df0236 0x1b7421082250456))) (q (q (w 0x15c11786ef074e 0x1ef401f84030d4a 0x98c137899d066e 0x13ac03b89b680b3) (w 0xd0430c894680ef 0x83423683970c6a 0x257c2d2409d828e 0x1360bd818d009a)) (q (w 0x834050c2c90735 0x1340d681ab0042 0x10842fb843f1206 0x2744ca81ae809b) (w 0x120c386804d07de 0x1bbc36f80df0dce 0x16b42bd86e90bee 0x11e2026c26f0842)))) (q (q (q (w 0x1340a889050942 0x16b42fb857b08aa 0x1bac210898f0db6 0x234c1eb404d84de) (w 0x2763ef87b10626 0x198c27b882f0ac1 0xbac241809d0c8e 0x13c437486e70646)) (q (w 0x1bac02685a709de 0x1b74210805900ee 0x8ac377898f074e 0x8bc141827f044a) (w 0x1aec06f8057043a 0x100c090811b0d12 0xfc37286a50dbe 0x98c1cf83370f7a))) (q (q (w 0xfe3fb899d04de 0x1072026c2dd0061 0xb742228447083e 0x2d401882a5054e) (w 0x9640fe87d701ae 0x7040e4898f04ae 0x47c144828d038e 0x12f43774057933e)) (q (w 0xc436e82e30742 0x1f5c06b80b5016e 0x7040e4898f03fa 0x267c144828d038e) (w 0x1661cf80570dc2 0x263c4c4817d0a2d 0x26c40ef85290dd2 0x108c04c86df06ca)))))) (q (q (q (q (q (w 0x85410c85a90b56 0xe8436e839b0732 0xbc16b84bd0dde 0x1b6c4cf82a705c6) (w 0xe7c02b86e10dca 0x1aec08e868901fe 0x1fdc02c80cd022a 0x9bc3d782630dae)) (q (w 0x53c018402f807e 0x33401782190296 0x1fdc02c811d133e 0x1ebc01f82630dae) (w 0xb241cc402f84de 0x1bbc1d086dd00ef 0xa9c1b88379119a 0x3540a8814f011a))) (q (q (w 0x2361cf8219042a 0x6542c6891b0a15 0x7fc378826107f6 0x13ac3ea82cb0492) (w 0x33629a86bb0396 0x263c1d686d10de1 0x35629a824903fe 0xfec4c7854f0de1)) (q (w 0x35414384010382 0xa1c2a1826081bb 0x4f409d81c70ad6 0x334375832901ba) (w 0x195c3778481119a 0x23405b86dd0742 0x45434486bb005e 0x1b8402c80ff023a)))) (q (q (q (w 0xfc4cf839f00ae 0x98c13786d70f5e 0x95c4c7402f8fee 0x5fc3d0403f84b6) (w 0x11e02381ae80b3 0x263a031c30f00c5 0x1f92046c23d0472 0x1b7c1a080df05d6)) (q (w 0x13fa06ec5810a62 0x18441c280a50162 0x374386846b0c6a 0x1aec24085670576) (w 0x2340e5811b0f2e 0x1a94372834b073e 0x28c1dd86dd0792 0x1ef437386e90db6))) (q (q (w 0x28e1b4899c811b 0xd2449c865d0a31 0xe5416a85748163 0x3be2bc89d281bb) (w 0xabc23083cd0ad9 0x16b20edc2a908ca 0xa6c22a41ef89e2 0xaa614d8474853b)) (q (w 0xdaa0c8c1910999 0x25c38a42d78712 0xb7623184e2812f 0x197a187c4611161) (w 0x160c1774337822a 0xd4e14b883a85df 0x25a21b8c2991085 0x442fc43798b02))))) (q (q (q (q (w 0x10060a089b68733 0x271a201c2d91205 0x13bc02c44098b56 0x3761de80dc80b3) (w 0x22ea1dec6ff10d1 0xa4430244478ffe 0x115640389ec8523 0x131a23ac57f11dd)) (q (w 0x139c4ae44c788b6 0x123622c848c899b 0xc72271c45b1285 0xadc016431d808a) (w 0x13fe2778516805b 0xbda066c5690199 0xbde25a84b7009e 0xe6228bc58112d5))) (q (q (w 0x5044d64399828a 0x11d627684748a9b 0xb218ec5830639 0x1c944c8402d8762) (w 0x26740a7890e8acf 0xc00280e68ad3 0x16564c581a881cf 0x19e03382bd062d)) (q (w 0x11840ca89990de5 0x1c3a15ec50d0a16 0xb7c34684450642 0x65428784e9010a) (w 0x16ac27586f30326 0x267c115822f057a 0x9b4146828b0d56 0x10aa042c31b133a)))) (q (q (q (w 0x13a633683fb0f56 0x143e1128259050d 0x242a2cdc3210d41 0x6340c045bb8496) (w 0x16ee01785ba8ba7 0x174e0d580470ba5 0xfc429685810dbd 0x1eac236842b0e1a)) (q (w 0x1564331866d0efa 0x127c37782a70aca 0x87411782250412 0x1b9c226803f050e) (w 0x174c0a381510296 0x12043fb899d005e 0x130437885bb0d76 0x89414345f984de))) (q (q (w 0x1b9401f89990c0b 0x45c19086888c0f 0x21407f85bb0d76 0x1fdc275850b0982) (w 0x184613786f10636 0x7cc108801f00e5 0x266230cc28704c2 0x186230dc22b044a)) (q (w 0x233230cc1af008e 0x20742aa46298696 0x14b40ac86dd0dda 0x12b425784cd0842) (w 0x4c3148073035a 0x134c37886bb0bc2 0xa1c13081f303fe 0x186c30c8151029e))))))) (q (q (q (q (q (q (w 0x143428584d50dca 0x9bc3fb899d09d6 0x108405e821482b3 0x27e447b89da899b) (w 0x127c15382df099a 0x564007800b0c52 0x4f430c8151029e 0xa1c13081ff03e6)) (q (w 0x267426a84d30c36 0x142c286826f0dca 0x199a0acc7f709d6 0x23424f44d3854a) (w 0x7cc33382a51132 0x19da046c19504c2 0x15944fc866507de 0x127c37782a705be))) (q (q (w 0x234143821d045e 0x1204372802f0b5a 0x46c35d824b0982 0x5440a5826f0de2) (w 0x26743fb84eb0ba6 0x18b641286de8aab 0x1782317c26f083e 0x18bc2aa800f0026)) (q (w 0x56437485d3029e 0x47c090811b0d76 0x9bc37886110dc2 0x13042868085133a) (w 0xc6c3fb84eb0a16 0x174c0a58998810b 0x21426c84d113fa 0x1fdc37284eb0a16)))) (q (q (q (w 0x1ef418d899d04de 0xa1c0f98214810b 0xbda2aac61b1332 0x2424400461188c6) (w 0x6b40a0818d0c9e 0x13ac0d78151100a 0x79400281568c5f 0x1184231850882af)) (q (w 0x14d41a085308c63 0x11c42b1837f0e1a 0x8243bf860d0cd2 0x174c2ff844d028e) (w 0xaec400831709aa 0x1bbc042802f08ce 0x18bc032822b043a 0x9bc37284eb0c36))) (q (q (w 0xdfe4ce87bd0fee 0x1cc145807f0a15 0x6ac0238189031a 0x1b9c32ac1510c73) (w 0x13ac30d862f06fe 0x1ef43fb826f0dca 0xdfe13786dd133a 0x23b409085f90dc1)) (q (w 0x13ac3de826f00fe 0x279232bc0ff0fee 0x1b9440089750bf2 0x1ef43fb84eb04de) (w 0x20fc19880a08bf3 0x16a44d340a18842 0x1e1c3cc8535103a 0x143405086e10672))))) (q (q (q (q (w 0x195c039800f0bf2 0x174c145820901fe 0x13540ca84db089a 0x21401788010802) (w 0x18bc1bf821d0dde 0x8ac37284eb0c36 0x9bc4ce87bd0fee 0x13ac30d862f0caa)) (q (w 0x1ef43fb826f0dca 0x10bc3704339933a 0x19b42d687ab086e 0x12044bb85650a4a) (w 0x1424285854d01fe 0x86c0c4818d0516 0x140a785690356 0x1bbc042802f0672))) (q (q (w 0x13ac30d862f043a 0x1ef43fb826f0dca 0x83431c4339933a 0x186c3178339003e) (w 0x13ac37287bd133a 0x153219cc26f0fee 0x13ac0ca8189077e 0x5440a5880086ff)) (q (w 0x1cc0d743bf89d6 0x7c10c45f9808e 0x6bc03f85f90c73 0x13ac372850b077e) (w 0x4c4f485ac8bf3 0x174c25786390bc2 0x13ac0d781ab008e 0x1fdc19c828d0bf2)))) (q (q (q (w 0x12be137899d0f7a 0x11a436f834f0a25 0xc5418b886b063a 0x14344d7843700e6) (w 0x1dfc2af84810912 0x19d433d87df1022 0x1bb4229881d0b16 0x1bbc37186cd005e)) (q (w 0x544373814f0492 0x243437081210d12 0x1b944cc89fd0de2 0x1aec2fc84c101fe) (w 0xdfc257814b0c0e 0x26743fb84eb050e 0x1ef419c828d010a 0x199a18ec06504de))) (q (q (w 0x12261848437110a 0x14340ac84d3093d 0x1b84090811f02a2 0x26644fe86f1121a) (w 0x17e426080ff0dca 0x12bc0a586070d76 0x1fdc275828706fe 0xa341378085133a)) (q (w 0x6b2269c7bd0672 0x199c244831d12b6 0x1b842698309086e 0x1aec4fe86f1121a) (w 0x12bc0a586071332 0x3fc1bf85f90982 0x267419c828d050e 0x9bc37287bd010a)))))) (q (q (q (q (q (w 0x3c2184c7f709d6 0x1b7c0a78073008a 0x7fc10380a30752 0x15c424c84910596) (w 0x47c090843d0aea 0xa1c14687f704de 0x1ef44ce8309045e 0x1c3418084b88147)) (q (w 0x1204466846d078a 0x1424373845301aa 0x54403f86bb024a 0x96c0ca8189028e) (w 0x15ac1b4813b0c5e 0xa1c3fb84eb0dca 0x1b84217861f0efa 0x214017826f0146))) (q (q (w 0xc24117828d01fe 0x1b7206ac7bd133a 0x5fc15d85e10172 0x11bc23681ad0e1a) (w 0x51c09286e700fe 0x9406784810922 0x1554466856f0426 0x4fc0ff81f304ae)) (q (w 0x187c3be80d5027a 0xbc05186e1085e 0x13ac13786e5010a 0xa3407f82870fee) (w 0x1ef44ce8309045e 0x16b40ac808c804b 0x1b8421a83c90242 0x1aec0ff85bb119a)))) (q (q (q (w 0x65430382bd0de2 0x126424882cb0982 0x9b4137850d0a16 0x3fc14387f709d6) (w 0x2674184822f051a 0x164c130408d8f7a 0x15c448a85ad0596 0x46c21e84370aea)) (q (w 0x11ba051c22f09d6 0x4940a383c1130a 0x624466807f0356 0x263c37380cd0c5e) (w 0x120424c8491007e 0x10bc30f877d09d6 0x23401280a30dc2 0xbc13787f7050e))) (q (q (w 0x8bc14680ff010a 0x3363de899d0612 0x14d42a1858b0de1 0x356284856f0982) (w 0x14b4298858105ad 0x84c0a3846d0892 0x7fc0f989150aaa 0x124406686e7027e)) (q (w 0x1f2c06a84810932 0x10bc30f86210efa 0x23401280a30dc2 0xa3414380ff0492) (w 0x1b942758309045e 0x9bc04287bd0fee 0xc3a012c99d005e 0x15bc2b9821302a2))))) (q (q (q (q (w 0x1782042c1ff03e6 0x86410986390122 0x28e0d78047011b 0x16406f83f90aa5) (w 0x48420f80730dbe 0x9437587bd0fee 0x1b840a785ad04de 0x52c01f86bb11f6)) (q (w 0x28c0a884550a6a 0xa1c12480250fee 0x2674117828d01fe 0x336137802f0f7a) (w 0x16043748a010dbd 0x193c0ca80cd0afe 0x1aec37881ff04c2 0x52c22a803f0a86))) (q (q (w 0x8bc14380a302a2 0x9413787f70f7a 0x54422a40cd933a 0xdd412e898e81ab) (w 0x3540a8814b03fe 0x24243b587f70146 0x9bc06687bd045e 0x3364ce855b004a)) (q (w 0x1b7c2c582eb13b1 0x1adc37883ed0986 0x3c613785350a86 0x33c0acc3890179) (w 0xc8c07888cd0a56 0x1bc02280490d12 0x1bac37481e50bc2 0x84c31c809103e6)))) (q (q (q (w 0x13bc15481a70432 0x8bc2d385ab04de 0x1fdc0328249133a 0x26f4190869a81e3) (w 0x5642954207885e 0x6240c081e50006 0x84c0d4809103e6 0x242446680d5019e)) (q (w 0x1e3a0acc22f051a 0x45c07a80dd09be 0x13c2a185450236 0x90c35b81890082) (w 0xa3410981a906d2 0x7fc2ad822f0ed6 0xb2e00780b91212 0xdd426183790c59))) (q (q (w 0x263c35d83ad0de2 0xb2c0a5820f007e 0x16ac05c80bb0bc2 0x13c4375855b0ed6) (w 0x5640ff826f0dd2 0x3c43fb84ef0552 0x3342d3822f051a 0xb2e4ce8909004a)) (q (w 0x12f429980cf05e1 0x11bc23884810e1a 0x26741178147041e 0xe1430786330fee) (w 0xbc13786dd014a 0x90c4bc87a885e3 0x1f2c17882130122 0x1b7415d83850c16)))))))) (q (q (q (q (q (q (q (w 0x2940ac85350596 0x1dac2d38263005e 0x1bac07882490ab6 0x1ba427886e70552) (w 0xa3413787f709de 0x3344ce8909045e 0xb9441e40f1804a 0x17c418984bd0dbe)) (q (w 0x1a2423783230902 0x19d409087df0efa 0x23ec15d858b0dc2 0x1aec37886dd0986) (w 0x14d401f83df0812 0x3540a5814f0d6e 0x3c410c8215028e 0x13c427786e70dd2))) (q (q (w 0x92407f87f70dd6 0x8bc484828d0ed6 0x156c012802f04de 0x3342d385ab133a) (w 0x3c606a8218819b 0x1fa2066c0cd0f79 0x12cc14e41598576 0x11e447f84a08487)) (q (w 0x1b8446386de8597 0x1eac18a879305d6 0x1594331866d0fbe 0x1a9437484810646) (w 0x1fbc34486eb0dde 0x1494097802300e2 0x186c0be829d03c2 0x267c11582cb08be)))) (q (q (q (w 0x9bc10c821b043a 0x1ef40668025005e 0x11c0d5899d04ea 0xbc627881af00ca) (w 0x10cc07f87830dc1 0x168c2d6828b07de 0x203425284c30de2 0x14bc29a85630cc6)) (q (w 0x9437587bd005e 0xc26066826f0dde 0xc7624082b30fdd 0x1dfc3068565070a) (w 0x1bc426184a50c76 0xa7437483090af2 0x5f40c4818d0892 0x1bbc4c786dd0596))) (q (q (w 0x87411582250dd6 0x4bc10980b90126 0xbc4052801f12ce 0x6bc0d5804702ee) (w 0xbc13784f104ea 0x1ef40668025133a 0x8644a68212825f 0x117c226817d0c36)) (q (w 0x11c0d581af0536 0x894115898e85e3 0x1b7440186de8613 0x39c15d82e505d6) (w 0x1f7c08d8317062a 0x1b842b286630516 0x1ba43ac84830646 0x1bac37786a50dce))))) (q (q (q (q (w 0xbc13780710d12 0x1943de80cd004a 0xc240be81890bc2 0x8743de899d04de) (w 0xddc1e14309933e 0x1ba43788559134a 0x6240c585790a6a 0x1b9c299853102fa)) (q (w 0x22c37586ef131e 0x78410d808f0126 0x87411582250612 0x334012826f0146) (w 0xbc402381ab035e 0x28e4ce87bd025e 0x175c1c083450ba1 0xb3405c81270dba))) (q (q (w 0x7c06485e102be 0x9ac017826d014a 0x9bc37186d9133a 0x27cc36f415f8032) (w 0x167c2d4857d073a 0x26428a85190a6a 0x57c10d890f03b2 0x130c378828b01fe)) (q (w 0x11b425484a505f6 0x1ee43be880d1022 0xacc33786630b82 0x1ba424186830aca) (w 0x1a9437386ed0e1a 0xbc13786eb0dde 0x1ef40668025133a 0x6240c6899f043a)))) (q (q (q (w 0x6bc023812f02fa 0x263c05181ab02ee 0x2674137822b044a 0x2674137808d0f7a) (w 0xe12046c047035e 0x28e15d84830df2 0x1b820afc31f13a9 0xc05e811f137a)) (q (w 0x187c04881890302 0x8743dc8213050e 0x1b7415d80a3070a 0x1bac3de899d005e) (w 0x9bc06686ef004a 0x1ea2166c0a501fe 0x1b84092892f0986 0x166418842f181fe))) (q (q (w 0x91c21c843d107e 0x1aec12080df02ea 0xbc34482f10236 0x1ba437285ab04c6) (w 0x334377848309de 0x4bc37380250dd6 0xa1c4ce821303e6 0x9bc36f808d0f7a)) (q (w 0xc7c06f87b282eb 0x48408b86e10d76 0x200c36f82eb02ea 0x84c14381f303ca) (w 0x9437587bd133a 0x23413784ef0dd2 0x104027887901fe 0x1784007804b02f6)))))) (q (q (q (q (q (w 0xb3405b80b90176 0x13bc3de899d0352 0x4bc37386e5011a 0x22ac335404b84de) (w 0x9fc2b2898f032e 0xbc10e822b044a 0x9437587bd133a 0x13e066826f0dde)) (q (w 0xfd41fc877f0a81 0xc544c985ff07ee 0x1b7c35d82eb01be 0xbc428888030236) (w 0x84c14381f303ca 0x1a24191802d009e 0x114024803d00de 0x2dc05c86a50bc2))) (q (q (w 0x1ef44ce8263005e 0x13bc37486e30db2 0x1bac06686ef0906 0x9bc09786e7004a) (w 0x7c04681a500ca 0x484344404f8096 0x5d618f83230dc2 0x16dc2ef81bf09f9)) (q (w 0x87c26286250b9a 0x21ec497842f0442 0x48408e86e10d4a 0x98c017826d0d12) (w 0x3fc24186e30d9a 0x88a0d2c26f02ea 0x7ac05f85cd0bc6 0x26042b282f10376)))) (q (q (q (w 0x16dc3bf86f10b3e 0x130426284c30a6a 0x24bc45e86250c46 0x98c01786e1040e) (w 0x1bac37186cd04d6 0x1d603a80ff04de 0x13c048801f0179 0x267410c82130096)) (q (w 0x5d40d28075023e 0x4bc37386eb0906 0x9bc37784ef0dd2 0x9404685a7019a) (w 0x37c1ea404b8f7a 0xfbc20286df05d6 0x130426186f10b46 0x19ac3d885b709ee))) (q (q (w 0x87413f85650cc6 0x1d408d86bb0096 0x1ef40178175034a 0x23427786e90b4e) (w 0x1bac06686ef0906 0x9bc09786e7004a 0x13e1f788e28097 0x132441884f70dc2)) (q (w 0x1f2c2db86f10986 0x263c332866b04ba 0x87411582490aca 0x12c146828b0d56) (w 0x1bbc37386e90906 0x2342d584ef0dd6 0x2674017826f025e 0x12e3de80cd004a))))) (q (q (q (q (w 0xe6c0c983b90035 0x1b8434484210516 0x6e18d831f0646 0x21dc25c83530885) (w 0x1bc426186e909de 0x62412e83b90766 0x108414587d30736 0x65a03ac4c10dca)) (q (w 0xfc03086e902fa 0x43c37886bb0986 0x1e4c2178689065a 0x13dc26080750dc2) (w 0xbc15d86dd0036 0x1eac33585b704c6 0xacc23684490cda 0x51c331877d08de))) (q (q (w 0x1bac06686ef0906 0x8340a886e7004a 0x8944c7899f0d4a 0x2674025814b0f7a) (w 0x120c017856504de 0x9437580cd0dde 0x267402581510dce 0x223c3de828d04de)) (q (w 0x16042d6401b8f7a 0x1a9446c887a80c3 0xfc08d81150dc2 0x33437780ff0296) (w 0x267402581510dce 0x94375801b02ea 0x263a03ac26f0f7a 0xeb4143808d84b2)))) (q (q (q (w 0x58410e84e30de2 0x1c2c27e8565056e 0x188c3be85b70efe 0x22f4497861f0c4a) (w 0x52c0a3802f085e 0x120c36686d901fe 0x54437380cd0dde 0x6c0ba899d0096)) (q (w 0x9bc3de80250dd6 0x1bc427f89e0825f 0x7941d6817b0a4e 0x85414381f3131e) (w 0x65a0b0c00b0296 0x9fc4c7817b00be 0x14a4229405f844a 0x5860a8821502c2))) (q (q (w 0x17c3c5883f11e9 0xbc2608161043a 0x1b9400d814b028e 0x1b9c06686ef0906) (w 0x94375804b02a2 0x10844ce87bd04de 0x215c36f405f801e 0x7941d683590de2)) (q (w 0xa1c12481f3131e 0x1dfc2b2821d042a 0x13dc324864b0f96 0x52c01782d300be) (w 0x3343778483029e 0x5d402581510dce 0x1aec01286eb0036 0x10844ce87bd00ea))))))) (q (q (w 0x2c137812f0dc2 0x27417586e880bf 0x14b436f885901be 0x586137835906ae) (w 0x1bb4386840d1039 0x14c416b81608327 0x112429a819306f2 0x1df43bf846d0f12)) (q (w 0x51c01786470c96 0x1b9c06686ef0906 0x1bac00d817502a2 0x1d435d87bd004a) (w 0x9bc09786e10842 0x586025899d041e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,96768768606267),(18,16174678075),(20,67103352950432345443352711),(21,693282995252667918627511648273),(22,4464575976733182926862),(23,729147),(31,869298643206905886),(35,1071953480082833547),(37,96768768655419),(38,941344690761965702),(39,1013431972687224913),(42,16616688715103144019930474951534026758),(43,68010047216058078745272350),(44,9224435015571264102539),(47,7932892681446859300923),(48,133606636503259),(49,1067447679351627914),(51,1504250109666402311),(53,34155954829757057471791121),(58,96768768581691),(59,69521204589670402100478086),(66,616566682824886558957763993775),(68,1715928639545819174),(70,9334921799940508549150),(74,41376785453249355304201380304264577054),(75,133055739748507),(78,1022605575802674482781432135706),(80,40047658891798098479952739984253042822),(81,36574175471422336863240214),(88,34760233285634986286137366),(102,16711548987),(106,75264635363083714307678375),(110,9187478466036227449016),(113,707150362641645626),(115,10470252679),(116,8634085116382599127127),(117,64080595611984007657504902),(119,1139547611231781052),(120,75264635363083714307678358),(147,10846928735012546469894),(150,873790146729820294),(151,96768768090171),(152,873796743799586950),(153,124804368777350),(154,14905419600110310195234),(155,873793445264703622),(156,873797843311214726),(162,107214464712872),(164,14610325769466728251436),(170,4706091024657837519533771406647470),(171,73148498399705322359160999),(172,3837386686477556301846),(175,34155954870290006558375958),(176,111531339752130988293111867),(179,1139547610493149365),(181,114852565094403134571905113),(186,869283246352506910),(188,10994520702001000833034),(192,128654404575370),(195,8781704117616959930506),(200,130307833077937),(201,614091407688777864405209341982),(218,123616834470152191827386402),(220,911199133549191299056666550380),(226,64685316699636716562219159),(237,1121522216330772632),(241,100067639189650),(242,133052988022930),(247,137454457438383),(261,73753441132041179422449815),(267,4908912643605202259445476209877192),(283,869298094323531929),(287,4427650958442784800792),(289,138004951490731),(306,1573046),(307,1573038),(312,1425463),(314,130857387450534),(327,247615514018863101733507317766),(328,282280555275775397087943393298),(329,194621209362531),(334,16242262243),(340,16040878255),(350,596759037696517176897878425646),(355,71939609680763666593792134),(356,126457260597382),(357,74962256325246109491724454),(359,3394610777815276273678),(361,8486502191235264069766),(363,119861331779735),(366,1135037413930541228),(375,1058469622188712090),(379,75566645439072129009795276),(380,128656552321162),(383,129661279064764051601571852),(384,1026940026280878283),(386,70428415494743934782554306),(391,1080992019110232231),(396,3394610782213591580686),(398,1040432130981437511),(409,1071953480082710663),(410,72846193301957052991029393),(411,106115020071065),(413,131955691233424),(414,131956429430928),(415,1067475718978773158),(417,2028466291749516060052333485178886),(421,9187505493132019597506),(423,284756435538809090376894529542),(424,68915893012521213693763723),(432,981902380739747986),(433,1089988771796639890),(434,1089990970819895442),(436,1089972277175812262),(437,981904030141407383),(440,1026942225236975816),(442,5111783787408652626005323712725159),(447,74962292998031483535220909),(456,1670892643272114214),(460,1026919683100868776),(470,1139516820946280621),(475,8412692696941886718105),(478,75566497802060897743159500),(479,614091105974070521880817033383),(483,8892357587952331268290),(485,9187505488733100589209),(492,869295345208991904),(494,1040432130981970062),(496,1670904189016703036),(512,9335169526511208620205),(513,8929224050653896777929),(515,626472924476817990714052501698),(518,139103993315503),(520,9335079443521531822237),(524,1135030266232520860),(525,34156139337730741036646417),(536,299612925157454736733382311968),(544,1117015863091470423),(547,76171551124784806201295058),(550,15705358563),(552,1117027414004367540),(553,16242229475),(554,9187577558973266985127),(555,136355079839911),(570,73450951463264434129682626),(571,1071983718195601507),(582,2535600816102142132265419658395682),(583,8412728729037172129949),(587,75264524651118265860980930),(589,1117024664621465768),(590,1080992019110232232),(591,1117020816129196200),(592,1117024664621220008),(606,1121523865061171383),(611,2535581007851665260734022372622370),(612,13577366650333239771233),(614,557140422082090715004756181126),(615,2515288693821595292415957181939756),(624,1080994218401956012),(625,2535600817311215543840439949131810),(626,1135039063399170220),(628,13909408034862643019805),(640,75264229494205887253414082),(641,1139544861244612796),(642,70428415436174596618125454),(647,1139516820879220912),(651,1094498968963571893),(672,511805285337479959051515661745160391819330),(676,1139544311555875029),(678,9150670557827942441133),(682,4827778044664434791771388410921110),(683,1135043461982617785),(686,1860045476150861850),(691,98967590600762),(692,1089967327158616199),(699,1085473625417785504),(712,42041784854065204142422912359483187372),(714,70729134109445421756694666),(717,1134986279256858705),(718,5132063721132041249216388648206530),(727,2028448957264014187361744988487686),(728,11031603344631304355874),(729,15089887040847405711394),(730,37783396492987540009615416),(731,3481969),(732,1932097572630560800),(734,37783101309053563839332412),(735,3547409),(736,3547417),(737,3547421),(741,3547423),(742,14499591230488700059682),(743,14647165183078376472610),(744,14499591248083033849922),(745,8781717660852106420390),(746,1860043276859138070),(748,10883876259756947619846),(749,14942313105852063088706),(750,3350827),(752,80273610948638),(754,9224444022773874122891),(755,1080944184179867760),(756,702641815480746012),(757,1053922586415644778),(758,72241730306570348957933743),(759,828762948495417479),(761,2842959),(762,15052993570294320398402),(763,139104530317534),(765,1661887092479361038),(768,3481935),(769,3514703),(770,869298094457921712),(772,1139547611231617208),(774,3449175),(776,75566645434565230847541452),(777,73752592532275843088703636),(778,3416411),(780,343044174304141243172380193821982509465744),(781,589328374592835523715018383532),(782,8892402621749313249456),(787,3023201),(788,616567892451844588970341572791),(791,72844901899249360240484494),(792,132507124932784),(795,1589830049271136298),(796,828762947891355783),(798,3481963),(801,9187550532427432255689),(802,1126033512673812693),(806,1135030266030686301),(807,1071960626908471438),(812,3449203),(816,76171551124784806201073842),(819,1135037413930401964),(824,137455128600798),(828,1013416031648415897),(837,37783101309053563839152154),(846,9298248963432396005392),(851,684627416971264024),(853,106115020226720),(854,1117015867252736089),(855,9150566928848098377817),(856,869295345141883040),(862,9187573055923462799573),(864,869289846577012881),(866,1135026963334570077),(869,623989790068521253647527706780),(871,12765709907790410276893),(891,80273610948666),(893,981864992377716826),(894,1008886590141939808),(896,37783212016548399215509552),(897,1126033509451735123),(898,1134987379708313724),(899,1491118),(900,1425454),(901,13208413754460270542886),(902,1089999759597133854),(904,1558361476728324187),(924,2028466291749516060051783729364998),(927,9298028309044847181980),(936,9224444022772263788717),(940,36574175471427282584936465),(949,15369437304),(957,1026942225639678146),(958,3383655),(959,3449209),(960,3088753),(961,36574286124867380446691360),(962,36573843403003012200005657),(963,36574286124865180886564896),(964,13872496542763753201752),(965,36573843430029008950460454),(968,1126030764565946563),(969,12987016787981636935697),(970,138005152424082),(975,309521583996834513706558095408),(977,3121505),(978,1121502422369714342),(981,3514721),(982,8892344075504450085024),(984,3383643),(986,3121499),(987,12765709898993713274909),(988,3383639),(989,3088727),(990,1572923),(991,2810191),(992,3247018814125625229326),(993,8781442908839042203787),(994,869298093920985248),(995,1139516820342284448),(996,2892119),(997,3416445),(998,69823878667341090608521391),(999,1121520017039089872),(1000,137454927225047),(1002,1085473625686343855),(1003,972865490711134356),(1004,1116976276444995642),(1005,1094504467595583658),(1006,139104194642139),(1007,3383631),(1008,4169401058205691543566),(1009,3579064711052024610830),(1011,157785287901198),(1012,31435871735624143372337174),(1014,1085473625686253728),(1015,1044962120432017583),(1016,623997044324487282064988283088),(1017,65893910419300776770896011),(1018,47),(1019,174),(1020,626471413319579506172942155970),(1022,614090803520588094463159877662),(1023,137455262802130),(1024,614091106047893552814687125672),(1026,8781519474430888452238),(1027,16711983288),(1028,1085498366644265136),(1029,1117024664621293736),(1030,3383659),(1031,34156139382768386577874961),(1032,3383667),(1033,3039601),(1034,1135011022362738844),(1035,869295895300276381),(1036,1697925786780926012),(1037,2028404384168011861222355525255174),(1038,1135043453391888414),(1040,36574286205938771480215602),(1041,977373487780929670),(1043,7489792475124272939022),(1044,1117027414004408500),(1045,869292046606532638),(1046,626472622208519147851827871956),(1048,14020088508102268911676),(1049,119311374540934),(1050,13577366650333239574576),(1051,8412728729038447247554),(1055,8412728726839155589314),(1056,100615380688935),(1058,5111783787408652626005325860470984),(1059,13872496542762007986201),(1061,874060931337305936670510252112),(1062,75264635363109006095352008),(1063,1121515066820534441),(1064,1058442130840731787),(1065,12765628834750780399645),(1066,1103483076057931942),(1068,1130532713315066002),(1069,13577348635934797078569),(1070,106113609998385),(1073,828762948898046099),(1074,3039567),(1075,1071983718934585510),(1077,1504258905759424519),(1078,4169401060405654667278),(1079,13356005721448725102666),(1080,29319698144468883111936022),(1081,869298094524833945),(1082,623994626362167588914137374928),(1085,299615645461932312132019552281),(1086,5756068777307792465944),(1087,1139544862452711644),(1088,1585329197751697440),(1089,1035925232752582790),(1090,133606636609758),(1091,34156139369264188121284678),(1092,69521425955105635693035714),(1094,34156139369260889183813712),(1096,1121523865061089449),(1097,616567892894588977933727752392),(1099,8486331036855090659496),(1100,1067476821644869837),(1101,137455128633566),(1102,13208413754460270772294),(1103,950360688727310483),(1104,9224493566767821938869),(1105,37783212016548400826384464),(1106,1585355586030731344),(1107,4612208486017445355549),(1108,1121502422369616022),(1110,1855536378965262368),(1111,75264118786712700272050370),(1113,123159598211216),(1114,9224493566766748197045),(1115,1711502556964683868),(1116,29319845722928921377816598),(1118,36574286156395326617550880),(1119,29319845686892974311727121),(1120,569520428339951009103682797762),(1122,309521584070549423607439925273),(1124,1612380482799722594),(1125,101167352135815),(1126,1121530462130938039),(1127,139103993389278),(1128,76473782561672416254722220),(1131,623997346519066714172261376202),(1133,106115489013809),(1134,1878051077896093722),(1135,1080992019110232241),(1136,824256600088977543),(1138,856721610538433526495443501127),(1139,999917328870326343),(1140,73148203422957272563351750),(1141,1085498367919333552),(1144,9335178534809706602674),(1145,1085473625417687185),(1147,130857656107227),(1148,8523395679932775022793),(1149,37783211944479808718897181),(1150,534854176828931903333271257224),(1155,4169450593403546238990),(1156,1121502422705299632),(1157,37782916796574629366071325),(1158,37782916796570231252451357),(1160,9187505488733838868674),(1161,2028384577127457100133599765872650),(1162,1121529912375042229),(1163,71032730830600308289519770),(1168,4169432588352093552672),(1169,34156139337732942207516704),(1170,14020088512500852293692),(1171,999917328065019987),(1172,1121502422705299616),(1173,8966117537701804040339),(1174,1878135743177392220),(1175,4169450606599229603872),(1176,1089990971155439762),(1178,1589832797848731696),(1179,34155991763778151360233489),(1180,12618090910408166268950),(1181,27808651550416138681237526),(1182,101167352037427),(1183,1139547609419415733),(1184,76171514204269013099806900),(1186,13872496541112807530521),(1187,12765561280206010277917),(1188,14020088509750529400861),(1189,1715933586945441824),(1191,227054520418318),(1192,1558304301117038618),(1193,1126033512673779925),(1194,8781442908838572466311),(1195,981904030141407378),(1196,9335178535359059763379),(1200,702614870398582801),(1203,873796744135131270),(1207,1040432681274695830),(1208,71938244391981243870298246),(1210,74961998034795331998515350),(1211,1071983720074961031),(1213,9224444022773874532522),(1215,1504258906229702670),(1216,1657386792259026961),(1217,1504264404458881038),(1219,8412584591307564245127),(1220,564559297937638673671957897362),(1222,71939720194574030306853002),(1223,98967590600734),(1225,3394610781114079592462),(1227,591788232677630680444405161998),(1228,71939498793112749145948328),(1229,1490975),(1230,182),(1231,1515673),(1232,34156102444244241811218458),(1233,37783101309046965628436494),(1234,309521584107542001946609549368),(1236,79172421165086),(1237,1085464278964977830),(1239,76171219038350535755694252),(1241,8966189605742343676070),(1242,71939720136026685193937062),(1247,702645111263543329),(1249,13577348635934797389872),(1250,3579064705551916212238),(1252,227054520451086),(1253,282281160255261575416230772770),(1254,1504261105521393734),(1255,1585320401054203921),(1256,1058473471284658342),(1258,31133418919791602235080726),(1259,7195099482442733838508),(1261,1135028616763613340),(1262,1121502421899878560),(1265,14056981992950078890013),(1267,36574175493945280184918033),(1268,552179897212756986745675104394),(1269,8781713157805858963626),(1271,134705611301043),(1274,9224444022771391242315),(1275,111610900471954)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b2046c3ad0119 0x13bc0bf89eb0092 0x23437884c30dd2 0xa1c0b084f70982) (w 0x52c005805f041a 0x1b9c06686ef0906 0x5d44ce804b02a2 0x9bc01286eb0036)) (q (w 0xfd4147405f8f7a 0xafc3d883d7128e 0x15943c58663056e 0x85436f821d01be) (w 0xb4c1a0809906b6 0x17c2f080870172 0x53c0a3802f0842 0x1bbc24186e30d9a))) (q (q (w 0x12c0a886e7019a 0x1aec01286eb133a 0x9bc09786e100ea 0xc5c01b800080bf) (w 0x87c30181350626 0x6ec31a80a9015e 0x1c2c3f4878b036e 0x17c36e82bb0ffa)) (q (w 0x47c09086a50d12 0xbc0ba812f0dc2 0x1b6400d81470f7a 0x1bbc24186e30d9a) (w 0x12c0a886e7019a 0x9bc01286eb133a 0x6e02a807c8003 0x26a2000c0010fed)))) (q (q (q (w 0x413787bd0392 0x11543fe40258fee 0x86410a814703ee 0x25bc01284f50366) (w 0x71c0e0898f044a 0x1fdc3de826f0002 0xfc1444037933a 0x10bc1f980ff0d76)) (q (w 0x263c112802f0852 0x43fb81c70382 0x12e3de899d04de 0xacc15d87ef0dcd) (w 0xe14052803680bf 0x120403ec05f00eb 0x18943dc85b709fa 0xbc137804b0c3e))) (q (q (w 0x1fdc00081b3133a 0x2294144408d804a 0xaec01b40a98f56 0x263c112896f0dce) (w 0x43fb81c70382 0xde3de899d04de 0x2cc05a80e50bc1 0x1a9401f809f01ee)) (q (w 0x44408983ef0d76 0xbc43888b901fe 0x263c0e48689133a 0x1fdc3de81c70382) (w 0xfe052826f0002 0x1f3427e80a90ca1 0xaec02f86e70902 0x23436f8037007e))))) (q (q (q (q (w 0x1b9401281b3005e 0x71c0e0898f044a 0x267413780010fee 0xbcc25c40378f7a) (w 0x84c374819b0342 0x7dc48884c308a6 0x15bc25e86f10a8e 0x1b9c24186ef02ce)) (q (w 0x130427e84810fde 0x44c312841b0b6e 0x1784352800f0f26 0xbc05d80b9016e) (w 0x1a2437280250366 0x7044c782250392 0x9bc00087f7038e 0x1bba01fc99d0f7a))) (q (q (w 0x17e24084830ade 0xedc21180e5122d 0x1a9436f86bb0fae 0x12c38680ff0222) (w 0x1eac236842f0f26 0x13f432386510efa 0x114c2f0800f00be 0x7d40a3814f0336)) (q (w 0x1b9c0ef81f703ba 0xbc4b782150432 0x1a2437280250366 0x7044c782250392) (w 0x9bc00087f7038e 0xa72025c99d0f7a 0x11e4109885103be 0x120c37384f102a2)))) (q (q (q (w 0x13f424084bd0dde 0x18944e285b700ca 0xacc1c687930226 0x2dc01f85e10d4a) (w 0x1b7402580bb0172 0x940d9802f006e 0x263c11281c90d12 0x43fb81c70382)) (q (w 0xde3de899d04de 0x1bc43e5824b1249 0xc5c2bd83ef0bfa 0xe3403285ad087e) (w 0x1aec42886ef0842 0x1bb414e856f017a 0x77408f811b0bc2 0xacc01381df03ee))) (q (q (w 0x25bc3f782130512 0x13c40a887cd08f2 0x7044c782250dca 0x9bc00087f7038e) (w 0x1b7a025c7bd133a 0x1ba41a28583114e 0x1b3436c84c3098e 0x71c0e0898f03ce)) (q (w 0x9bc00087f70f7a 0x1b7435d824b0e02 0xeec0d0811b0b5a 0x84c14486f1086a) (w 0x7fc0b384bd0dda 0x1bbc29a854703ee 0x120c243848500be 0x940d9804b0dce)))))) (q (q (q (q (q (w 0x71c0e0898f044a 0x1b844ce80010fee 0x12043de826f006e 0x2674017807c8097) (w 0x191c3dc826f0fee 0x40d9804b09fa 0x77c109405f804a 0x11bc23581470326)) (q (w 0x71c0e0898f044a 0x267413780010fee 0x9141eb407d8f7a 0x138c1a082eb101e) (w 0x1bc429886df0dd2 0x251422485810afe 0x1a9423685ad0bee 0x84c05b81470342))) (q (q (w 0x1b3436c81df042a 0x263c11281c90d12 0x14d43d8899d0382 0x1b74210807d056e) (w 0x71c27a849b00be 0x1e2423387f70f7a 0xbc325877f0dde 0x6cc27e86470efa)) (q (w 0x1b8402580250002 0xbfa046c26f006e 0xd3c02d83f70996 0x1aec28c85cd0ba2) (w 0x49c08d81d90bae 0x57414486df0426 0x11b412c8503028e 0x1bb40c98539103a)))) (q (q (q (w 0x108403e82b7011a 0x159429a805f0dba 0x9b4377849b0f12 0x1b6427a826b005e) (w 0x8940f386e30d9a 0x26740e381c1131e 0x1df432880370dc2 0x119c325877f1022)) (q (w 0x13f432387df10d6 0x72434481b30096 0x9bc3fb80010f7a 0x25c04a405b804a) (w 0x154406e82d511d2 0x12f44668915093a 0x89421087cf0776 0x1b7415d807480bf))) (q (q (w 0xbc233805b00be 0x7044c784f5133a 0x1b843fb87bd038e 0x191c3dc826f006e) (w 0x40d9804b09fa 0xbbc0c3405b804a 0xc00f80e70dbe 0xeec36e80bd1272)) (q (w 0x2943728629119a 0x16b421985a080bf 0x157c14e881d0af6 0x1bb402f86ef0596) (w 0x7dc0ee811f0236 0x25bc109828903be 0x13c40a887cd04ea 0x1ee43bf805b0dce))))) (q (q (q (q (w 0x12c27e86470c96 0x6cc01780370dc2 0x894372802509ea 0x1fdc0e381c1131e) (w 0x1ef44ce826f0002 0x14544328316806f 0x1674428881d00ca 0x259c376829d0c26)) (q (w 0x7d408f843b017a 0x7640ef81f703ba 0xa2422482b3004e 0xb2c3f788670426) (w 0x5443e6827512de 0x894372802509e2 0x267413781c1131e 0x71c01b84f51016))) (q (q (w 0x12e3de80010fee 0x10dc2c8857b0b41 0x964144843d0876 0x203c122809c80b7) (w 0x24c02b80bd05d6 0x1a2401281b305ae 0x77c109814f0392 0x71c0e0898f044a)) (q (w 0x1fdc4ce87bd0002 0x130c10a826f0dbe 0x16a42c0857f0dd2 0x11b4224852d0a62) (w 0x1bb40ef8213028e 0x14d402d86f1103a 0x192c3be877f0abe 0x1b9c24184fd0c8e)))) (q (q (q (w 0x940d9802f0096 0x71c0e0898f044a 0x1ef44ce80010fee 0x9613786ef006e) (w 0x72427a833d006d 0xbe3fb80010f7a 0x13d401b80250679 0x1fdc00087bd0392)) (q (w 0xf341c6803e804b 0x10f416c80cf0dc2 0x3542828551097a 0x84c0cf81510336) (w 0xdc0428289042a 0x263c11284f5004a 0x43fb81c70382 0xfe3de899d04de))) (q (q (w 0x7dc466843d005d 0x940428289007e 0x7044c7822509ea 0x9bc00087f7038e) (w 0x9601b87bd133a 0xbe25b897b09c9 0x261c006801112e1 0xde0e081c7028a)) (q (w 0x1d3a01fc2c708fd 0x23c2025c74b0a6e 0x20ac3de40578af2 0x9bc00087f7004a) (w 0x96260890a8003 0x1b5202dc36f072d 0x52c2b3405f8002 0x9fc12b825b0426))))))) (q (q (q (q (q (q (w 0xfbc21840758002 0x142c07c84810636 0x26ac2e9818b0a12 0x1cbc10e861b041a) (w 0x18c403a89090faa 0x24404784eb0396 0x1c741d180ff0116 0x405986a90172)) (q (w 0x8340be89aa80eb 0x13ac0e586310c36 0x159c039880480fb 0x1f43ea825704b6) (w 0x13ac199811700ea 0x1d6000800b0396 0x1304268890b0e61 0x275439340858002))) (q (q (w 0xc6c03f81af02a2 0x23607f84eb0002 0xaf448582590e61 0x52c10687d50492) (w 0x142c26081990002 0x1f5204ac4eb0396 0x174c03e80850492 0x494046850b012a)) (q (w 0x1c841d180750d7e 0x1c7407f84eb0396 0x2cc05280b90d52 0x134430c40758002) (w 0x26ac2e9817d00fa 0x1f627581cb0a16 0x51c0a881590e4d 0x294286848100fa)))) (q (q (q (w 0x438e81cb09d6 0x159c0ff87d4810b 0xdec31788050c36 0x10ec21e83c700e6) (w 0x13ac0e586310002 0x7fc15e408d8242 0xe7c3ec87d50ae2 0x1f4042814b041a)) (q (w 0x1d408d8121011a 0x405c80b30e3a 0x72c27583330332 0x22c049800b0026) (w 0x3f417587e680eb 0x1d603a899c80fb 0x266c30d822f06fd 0x72c318828d0516))) (q (q (w 0x11c37b408589d6 0xccc000808d841a 0x253a049c1cb09d6 0x10b438e861f0576) (w 0x1c8409283fb016e 0x25600086bf01fe 0x2f4314836f0609 0x1334195843d078e)) (q (w 0x83c3938095023e 0xc6c03f800f02a2 0x19439889ab0a12 0x65412d82bd0dee) (w 0x18bc1d6837f0312 0x664000813f0276 0x72c27583330c62 0x21403a80930faa))))) (q (q (q (q (w 0x1ed42c6409580be 0x1c7c29b83f90f6e 0xd041ab83550e5a 0xb2431483950e5e) (w 0xcc4195843d078e 0x21641ca40978002 0xa9415388090cce 0x233204ec457093e)) (q (w 0x1434285809d0776 0x133405e85ad012e 0x3c1248631023e 0x1afc0ff820f02a2) (w 0x159c12c873104ae 0xccc37b80470296 0x1f5404a81cb09d6 0x17c04280750126))) (q (q (w 0xb8c01940978002 0xac41da88cc813b 0x20416d832f093e 0x5fc02089af013a) (w 0x2f4092806f035a 0x52c00783330c62 0x72c275804702a2 0xefc1d080248083)) (q (w 0x33c38e85710e5e 0x25c3908041016e 0x95c12c86bf0e62 0x11c0a5856703fe) (w 0x3fc31880010dee 0x9240e584eb0666 0x21403a80930faa 0x964ce809500be)))) (q (q (q (w 0x18da020c3210f09 0xc844e2842f08d2 0x72c318855480eb 0x26740a5802509d6) (w 0xf0415d871c8127 0x11bc2c68535119a 0x187c310877d0f96 0x2fc11f83fb085a)) (q (w 0x544393814704ee 0x25618d855b0002 0x16b42b8800b0f29 0x49421b843d00e6) (w 0x1fc10a8481012a 0xaf439885090d7e 0xeb41bf819504b6 0x924049813f0c5e))) (q (q (w 0x72c0cc80010faa 0x21407f827309d6 0x53c0a5802500be 0x2b43f44093933a) (w 0x435482bb0fb2 0x1c742118974812b 0x43938481012a 0xc5c3df8382812b)) (q (w 0xd0415d87d9015a 0x12405083e50e3a 0x10dc21d800f008a 0xc6c03f812500e6) (w 0x1c9c31880950a1a 0x25600080650d52 0x112c2d486610e59 0x143438e84a312ea)))))) (q (q (q (q (q (w 0x185c18d82bb0c7a 0xbac3678993059e 0x25438f80db07f2 0x1c9c0a384eb0d7e) (w 0x1ca43988065133e 0x16c204ac44d0002 0x1d43c381790a7e 0x10419080350916)) (q (w 0x19439186f500e6 0x1c841d780010d1e 0x1ca404a81170236 0x1cc426084d509b6) (w 0x18bc200854d0e5e 0x8bc10486a90306 0x24c10e899f0c36 0x52c0a781510e4e))) (q (q (w 0x72c31881990002 0x17c04280ff09d6 0x86403ac99d004a 0x19c2049c025133a) (w 0x25dc3908525086e 0x1cc02080050ad2 0x2004240807f0d1e 0x63410d85090a16)) (q (w 0x267c30d822b0d52 0x43978093043a 0x17c04280ff0c62 0x6bc4d5899d004a) (w 0x72c2758075008e 0x944ce80751152 0x10605b8214804b 0x1d61d783fb0f05)))) (q (q (q (w 0x20fa012c0250fed 0x2242c5407f881e 0x562042c4c30896 0xc8c27b4089874e) (w 0x186a049c67d0b6e 0x4ca04ac45f0552 0x117c003800d0022 0x1dd429b8770812f)) (q (w 0x145440984f8813f 0xbe2050c44b0906 0x13bc2d640a98556 0x3360e38286815f) (w 0x120c2b040dd847a 0x3de1ac852a81cf 0x24e2088c6271069 0x12fc270412f874e))) (q (q (w 0x86010863882b3 0x57616d82d90ae9 0x12fa0b0c14f0361 0x120c042417589de) (w 0x2e410a40858a6e 0x6360a882128317 0x159429d80c10035 0x192c2df877f0abe)) (q (w 0x163200dc4fd0ca6 0x2492060c3d30e06 0x12f20c9c42b0f46 0x14d446641979282) (w 0x6b61f08514834b 0x1acc00680110d4d 0x8620d8c6b3000e 0x84a0dfc2310296))))) (q (q (q (q (w 0x439441eb83ba 0x82600086f6840f 0x171a111c0010acd 0x150c2b742318cb2) (w 0x91631889988483 0x1cba123c2250445 0x24014424b8002 0x1c82014c5a90006)) (q (w 0x2b438e42638002 0x52135c6a90daa 0x964144426d801a 0x9a6134805e84e7) (w 0xa3e23284610ad9 0xc5415d82eb0ed9 0x72414542a9862e 0x111a15ec121056f))) (q (q (w 0xa8e14d82990546 0x206a0e6c1cd0515 0x54419f4017802e 0xb1e2db84c8857f) (w 0x272a166c2f5097d 0x10a2167c5370a7e 0xbf4267416b82d6 0x78444f853285a7)) (q (w 0xb8e1f8842c85ab 0x1b0a177c31d062d 0x43c48542f187f6 0xbd6261892e85e7) (w 0x52217cc3c90ae1 0x438e41498b9e 0x1f2c30a80c085fb 0xbfe27585ac8183)))) (q (q (q (w 0x15c2184c11b0511 0xb8a189c5470472 0x7c43ea42e38652 0x7441141f183e6) (w 0x7e40fe80d301a2 0x34618f887a803b 0x110c222840f0695 0x274414e847a81a7)) (q (w 0x143426d8496863b 0xcbc19a432b8a16 0xccc4b3432b8656 0x5444b78213008e) (w 0x11540fb8374865b 0xcc60fc859e865f 0xcc219ac3bf1355 0x11c4f441fb83f6))) (q (q (w 0x90416f88de8663 0xb7c2b843398c12 0x59e0b3854f093a 0x84a02bc1df00ad) (w 0xda219fc1f303f2 0x74108434b8296 0x3e200ec1f3027a 0x53c198406380c6)) (q (w 0xd8c1f540098012 0xc8418f869a8423 0xca41d08772869f 0xf321a9c42d0856) (w 0x15c42b7837305be 0xd6e096821286ab 0x1a521b1c007001a 0xda21bcc6a107e2)))))))) (q (q (q (q (q (q (q (w 0x11642af437b829a 0x44136437f88ba 0xc406b426d800e 0xd8e1cc83628063) (w 0x1021adc13106b5 0x1c9a1c1c22703be 0x442f343898576 0x11521cec00d000e)) (q (w 0x65425b43a993de 0xed62a3856e8767 0x1cba1dbc3f310a5 0x39e393872b01ce) (w 0xee6082810b0d0d 0x9be398826f0de1 0xd8a11bc259046d 0x1020a2c1450022))) (q (q (w 0x1a221b1c0b711fa 0x1b521dcc3b912c2 0x2604395406d80da 0xf0e08186c68783) (w 0x84c46580b30259 0xd542d043c5842a 0x3400386fa86ab 0x41435143c98022)) (q (w 0x43c35d41058212 0xe72082c1050d4a 0x1d4c1e4410f8ed2 0xf261d7872e873b) (w 0xc8434f83af0d09 0x24fa1ebc42b085a 0x1a6413643df8452 0x1ae41d7877684db)))) (q (q (q (w 0xf261e486a887c3 0x109c35684230d5d 0x108c178874e87cb 0x1b22178c4270c9a) (w 0xfc42cd43ed87f6 0xf821f9c42f0856 0x1dda1f0c3d707e2 0xf841f943ed87da)) (q (w 0x74c08b89dc87c3 0x1026115857687e7 0xe62214c33f06d1 0x1abc4e744318ed6) (w 0xde61eb83e106f2 0x1b021ebc3070829 0x2ec09943e1822e 0x96c1a841338172))) (q (q (w 0xdee09e837a86a3 0x2722219c2b3124d 0x14aa21bc61f0642 0x15e42a1860905ae) (w 0x1cac3ac868e85af 0xef221ec72f0e4e 0x168c22884dd06de 0x11421dec57d0b42)) (q (w 0x6e202dc82900b6 0x162441885350492 0x189431085b70f96 0x9c1c688328373) (w 0x4541a88284871b 0xd460598862850b 0x4ec0b782611211 0x201c1ba83688887))))) (q (q (q (q (w 0xd5c0b4836288a3 0x5a605b83970432 0x55e44b815706d1 0x1c72074c0e90e8d) (w 0x1aa21b1c6a90746 0x14dc03a443d887a 0x1cc4396872f0d7e 0x1fb203ac0010d52)) (q (w 0x26fc03a445784b6 0x5cc04e40758002 0x3de2c080f6813b 0xcb2004c5ab0011) (w 0x16ac198417389e2 0xcc63188800865b 0x244a22cc0050ad1 0x4ac16741298252))) (q (q (w 0x52622d81488257 0xb4a00ec1f90039 0x50419541f988b6 0x65e1178196859f) (w 0x265a169c80706e9 0x201c197432b8002 0xdd61bf8540865f 0x4aa1bfc4590fed)) (q (w 0x744167412b88ba 0x1cac20d868e83a3 0x11662418936859f 0x44e34781130d51) (w 0x9ca0e9c1d307b1 0x7844fb4273844a 0xf6629983e707c6 0x1c721f3c2990a55)))) (q (q (q (w 0x42da845b8fb2 0x11962db89c288bb 0xfe638f83f90d7d 0x1a1a22ec45d0002) (w 0x8ac1114107820e 0x11ae43e86a488d3 0x41e2358101020d 0x65e09e816f032d)) (q (w 0x1caa23cc32312fd 0xd2c3fb44858002 0x6b2243c22b027a 0x130c2258147127a) (w 0x1e22042c0850a6e 0x1e220d6c9c30f02 0xca408844899032 0x1dcc3b7869f06a6))) (q (q (w 0x4463b2874d0eee 0x1d7426185370359 0x1d9c3b187610ebe 0x1cc4261872a835b) (w 0x4167c2cf0e52 0x6cc07f86ad035a 0x6cc16741ad8392 0x228a167c2870392)) (q (w 0x130c24183fb0652 0x1d1c3a286c30d26 0xe84025874f0e92 0x21cc14381c9059e) (w 0x6b400087f70e42 0x12e3fb828701fe 0xfb420d81150881 0x1dbc34f81110986)))))) (q (q (q (q (q (w 0x1d943a687770ee6 0xa1c0d981c90096 0x10f2025c7f701fe 0x1d2088c21d0002) (w 0x44408b822d043a 0x12c088c263045a 0x54427882ca8097 0x121c14e804b035b)) (q (w 0x1164390404b8fee 0x439587270d1e 0x1c741d08720859f 0xfb600082cf06a7) (w 0xa1c220c1b301fe 0x44414381c90496 0xe8405841118fee 0x1c7439687210e3e))) (q (q (w 0x2940ec824b0002 0x6ac141896f0426 0xb2c2c184490966 0x13bc08881510b5a) (w 0x12e24387f70096 0x1c9c13587d90145 0x198a051c71d0e56 0xe9c29b87890baa)) (q (w 0x1cb4395872704d6 0x1cbc354871d0e62 0x12c08f80b18002 0xa740d687088223) (w 0x8404880bc874f 0x6ac141896f0426 0x5440d684b307ba 0xe9c27687090b5a)))) (q (q (q (w 0x1fd4025811f0222 0x130c485404b890e 0x1cac39086bf0742 0x4394871d0e62) (w 0xe8429b88fa8223 0x1cc439687210d7e 0x3fc12480010e3a 0xe8408a80b08743)) (q (w 0x54421443a18496 0x12c13f87f70742 0x1f6429b84888743 0x1cb439587270986) (w 0xe9e394871d0e62 0x5ca243c3b1098d 0x12260a884f104ea 0xe8408f80b10e12))) (q (q (w 0x1fd4025827f0502 0x1d4390404b804a 0xbcc35440758002 0x439887210d7e) (w 0x7040e3824685e7 0x1f341128288848f 0x71c0d6845f012e 0xf0c37043a18382)) (q (w 0x92c1f683b90d2e 0xf0e0d981c90742 0xa3410e822d00e9 0x95c11140758786) (w 0x1d412382890787 0x11a2123c1c1038e 0x1aac145828d04b6 0x12c3fb8075048e))))) (q (q (q (q (w 0x1c241d080b080eb 0x16ba058c04b0fea 0xd3416082b907fe 0xe041c28925068a) (w 0x198c33287b90f96 0x1bdc29b80350f12 0x1c8c38c86f50d7e 0x1c74398872d0e56)) (q (w 0x13406b42478002 0x4393404d888a 0x1341cf824701af 0x7405280b3016a) (w 0x7240e3826103fa 0x8b414482490382 0x7040e380750786 0xa243fa87090742))) (q (q (w 0x7602580b1045a 0x2fc00e8001047d 0x109c13b82050162 0x160c25b401d80ea) (w 0x1cb41d3845d09de 0x62422980010e62 0x92c1308249032a 0x1fd4384846904b6)) (q (w 0x8b410e828b0d56 0x136025801d051a 0x13c42d682430355 0x8ac02681ad02a2) (w 0x1fd4384801d051a 0x1aac122401d8096 0x102438481cb09d6 0x6540c48334809b)))) (q (q (q (w 0x5040e7828b0e12 0x1fd4025801d009a 0x84c0a38088803b 0x1aa413581df0906) (w 0x1c7439585670e4e 0xa0c125804b8002 0x7438481c1038e 0x72422040758fea)) (q (w 0x1d408f87f50e12 0x149410940758496 0x1d40f781ad02a2 0x743848283038e) (w 0x13a435f40758fea 0x10f424181170aca 0x1cc439587210e4e 0x1cba044c72f01fe))) (q (q (w 0x2212051c0010146 0x8b405140b189de 0x2ce03a8287043a 0x1cc4261892f0e41) (w 0x2d600087290e56 0xc9c192853d0be9 0x191c33184f70f12 0x1c8c0c185b30baa)) (q (w 0x1ca426186f50e32 0x14c205fc4830162 0x77c19f8215038a 0x88405f826103fe) (w 0x9ac051868f043e 0x120c05a811b0242 0x1cac39386a908b6 0x4397871d0e62))))))) (q (q (q (q (q (q (w 0x1c24058844d01fe 0x2cc13f801d0fea 0x2d619385da8147 0x47c00081110e5d) (w 0x2cc12480a3022a 0x743fa87090162 0x7b400b40a381fe 0x2514423838501c2)) (q (w 0x183407e80c70192 0x18ec2e585c10efe 0x1c7c26184a50c82 0x1bd4354845b0e52) (w 0x1cc439587230e32 0x402f872f0e3a 0x29419980bd010e 0x6b422485250436))) (q (q (w 0x874116822b0306 0x1940b981770302 0x6bc13a81ab008e 0x7bc0a884f10b02) (w 0x2c407f80750146 0x5e00e87f50e12 0x1d605882f50e51 0x924418804f09ed)) (q (w 0x19ac14587cb0b6e 0x1e7c2b281b30cca 0x12a027c4830986 0x87414681c70382) (w 0x1cac398872f009e 0x1c9c058872908b6 0x42402f404b8002 0x120c025872100ea)))) (q (q (q (w 0x1cbc00b87090e4e 0x116c354872b0e62 0x12e3fa801d0002 0x6ac11581890acd) (w 0x13c40b986ab0516 0x1c6c02583a102a2 0x5c3fa87090002 0x13e12d87c48097)) (q (w 0x13c414580471319 0xc203ac3a102a2 0x1841b08957054e 0xd442f688e10a62) (w 0x50c0ff81df03fa 0xa340e481c70512 0x71c0e08223045a 0x1134025822d051a))) (q (q (w 0x1c24058801700ea 0x5e012801d0fea 0x7643be88c90425 0x130c27c80a10c8e) (w 0x7624185370896 0x1ec2b080c50abd 0x194c32585bf0efe 0x19f2018c3231302)) (q (w 0x36402a404b88ca 0x1f7c07e807910d6 0x191c29d85cb0b7e 0xc8c27e80310ca6) (w 0x36c03e403180d2 0xda40b2815680ab 0x1ee0e3822280c3 0x74393407d8382))))) (q (q (q (q (w 0x1cc4396872b0e52 0x7612581b30002 0x1cac39480850e4d 0x11ba042c0010e5a) (w 0x51c107809911ce 0x21e0f9836903ca 0x9bc12582490109 0x1fda00ec01d050e)) (q (w 0x4a2042c22500fa 0x12944e1815b0076 0x20342db846d0946 0x198c33581e90efa) (w 0x26940c180e71042 0x14dc24184c30896 0x1c8c39487270ace 0x4398872d0e56))) (q (q (w 0x89410e87f70332 0x76125801d0456 0x46c39083c9125d 0xee07f813b04c2) (w 0x1aa417983af0e41 0x3dc1fc40998002 0x2862c5858f0a6a 0x264090868f0126)) (q (w 0x92401d856704b6 0x113403e828d050e 0x1ca42618483003a 0x5c3fb80010e62) (w 0x1c7c36786be8077 0x24c12b83088127 0x191c4f387b10e42 0x6cc0e489c30d1e)))) (q (q (q (w 0x1ec43db40938986 0x28429886750682 0x92412b81ff0d7e 0x1c7c02f8093050e) (w 0x1aa401d81df0a2e 0x1ca4261801d089a 0x5c3fb80010e62 0xfec19485b88077)) (q (w 0x28434787210cfe 0x47408f82490d7e 0xa34143828501fe 0x1f40a7814b0262) (w 0x1041c1821903c2 0x130c3fb803b016e 0x1c94398871b0e52 0x7422680170002))) (q (q (w 0x21401dc48501ae 0x1c841e4808880fb 0xd041058396810b 0x14d407b871f0f6e) (w 0x192c3d8877f0ac2 0x1e7c4e1839f0c8e 0x2262618483043a 0x24e29e83fd0b11)) (q (w 0xf5204cc3250169 0x17d438f80db05d2 0x14d42c383b101ee 0x1ec43bf85610aca) (w 0x26427b86470c96 0x130c12981350b66 0x6ec37a87190e46 0x24c05086d50112)))))) (q (q (q (q (q (w 0x48408d868f0d7e 0x130c241821d010a 0x159c0c1822d0d52 0x282042c22b044a) (w 0x214145824904b6 0x1f400e844d002e 0x8ac11285670986 0x26409a401d8076)) (q (w 0x1114090868f0376 0x14fc1cf83af0e42 0x15842b2831b0a7a 0x16dc3bf84f909ee) (w 0x60c00e867d0cf6 0x1c6437a85670d52 0x8b4112821d0e46 0x130c241803b0456))) (q (q (w 0x35c13782070002 0xb8a00ec24b090a 0x7243478329126a 0x21c020403b8366) (w 0x23ec33a83c90efa 0xec1438249124a 0x13bc2d685830e3e 0x5c3fa83fb0e12)) (q (w 0xee241872d0a6e 0x121a03ec1b31301 0x39c3c483470442 0x192c3d8877f0f6e) (w 0x1bd438c807d0c8e 0x1cac39384830a6e 0x13bc2d685830e3e 0x1f4025858880fb)))) (q (q (q (w 0x7040e3856703ce 0x14dc393872b0366 0x39c06187888097 0x19ec2e1877f01da) (w 0xa1c12489250d02 0x1c7c1fc80db0096 0x1fdc27785ad0b06 0x48435486d50d1e)) (q (w 0x3fc01d8721023e 0x1cb429b86bf003a 0x12a01dc7270e56 0x16b4347858307f2) (w 0x225c35484ef0392 0x59413081f30082 0xa3436a8429031e 0x1cb435f803b0512))) (q (q (w 0xee000801d002e 0xec025c0b10fed 0x1eda01dc26f003a 0x83438f846f0866) (w 0x16b40d58583028e 0x1df43fb84ef02fa 0x39c36a86630f62 0x1afc2b385370906)) (q (w 0x7400b872d0e4e 0xa0c1158225043a 0x1f624280010076 0x160c12483f91249) (w 0x13bc0e085ad0516 0x39c33287cb0fee 0x87439685670a6e 0x8ac112801d0002))))) (q (q (q (q (w 0x12c137807d0076 0xca445e403b803a 0x1a3c29b8483075e 0x1cb439386a90e42) (w 0x21609e834a80fb 0x21e12d81c1050d 0x45c08a800100f9 0x18203ec0ff0236)) (q (w 0xa3412d825700f6 0x18601d807d0512 0x42b3804f0fed 0x8ac112803b00fa) (w 0x12c137848500c2 0x13bc47b401d803a 0x7600e824a8077 0x3f2030c22b06f5))) (q (q (w 0x14dc06d85150462 0x1cc439686bf0e3e 0x2940ec800100be 0x194141896f0426) (w 0x12cc2c183dd0356 0x13c40d68449053a 0x3fc3fb815103de 0xf8a03dc01d00c2)) (q (w 0xb2a03ec3590b02 0x84c0b98525038e 0x226278815104ea 0x11c29281330435) (w 0x2241158283035a 0x1fdc0f7815109e2 0x1ee00e801700f6 0x1aa438f810100a9)))) (q (q (q (w 0x2052049c6bf0e52 0xa3414581ab0312 0x1fdc0a884f10742 0xac203dc01d00f6) (w 0x71c0b9409991f2 0x1f7c17740a18456 0xde41a7861f1242 0x3e41f7848504c6)) (q (w 0x4cc0fa8045007a 0x4544b7821306d2 0xa040e480ff0236 0x1940d983a10506) (w 0x12cc2c183dd0356 0x6b40f7807b053a 0x13c40a882750142 0x1ee3fb801d002e))) (q (q (w 0x1d414180470265 0x113c29280890436 0x9d405081ad00f6 0x1fdc0a881ef09e2) (w 0x94125801d002e 0x761128816802f 0x21203ac645088d 0x120c497407b8456)) (q (w 0xd6420283d88113 0x43434440a38af2 0x2ce083846b0d76 0x1cbc39584590e4d) (w 0x2fe4da81aa816b 0x169c0d0885511a1 0x316000845a8187 0x3ec08e89c50d1d))))))))) (q (q (q (q (q (q (q (q (w 0x1c8415d815f04d6 0x402f871d0e4e 0x1cba064c48501fe 0x32400080d986a6) (w 0xc8c03487c08193 0x1c9c135868f0576 0x121417e800100be 0x3140648121023e)) (q (w 0xa32062c0c9023e 0x1ac411140c9838e 0x39e13987c701c3 0x3163fb8017018a) (w 0x3b60d981c9059d 0x159c1d6821d01a1 0x1aa439787270e42 0x34411683ac81a3))) (q (q (w 0x1cbc076850f0ace 0x1fdc03d80170002 0x1c42068c48501fe 0x21fc295871f07de) (w 0x187c29a87b101ee 0x24bc21788bd0982 0x1ca43908483063e 0x1134000872f0e4e)) (q (w 0x103407f80d10af2 0x121400b80c50fee 0x34600b87f701ce 0xd040a383910a31) (w 0x1041cb821903b2 0x112c24180b7045a 0x1cb439387290d52 0x3441cf83af0002)))) (q (q (q (w 0x5c3fb80c5081a 0x210423840f784c6 0xe6c1a082b30a32 0x3dc1254101872e) (w 0x5a41d6856681ef 0x4354822d022a 0x98c00b839f075e 0x4361d68398820f)) (q (w 0x2682083c1070495 0x15c08340df81be 0x314206844d01ee 0x39c06880170fee) (w 0x15e00b87f7090a 0x49c04d80350bb1 0x2e401580c70dee 0x40400c80a50176))) (q (q (w 0x1df4408889d08da 0x159433786630b82 0x1bd438c8483040a 0x29c055801a8033) (w 0x143c0d983230062 0x87411083ad0ace 0x120c03d81990032 0x112c37a87190e46)) (q (w 0x6620687290e5a 0x20a412e84dd0b49 0x17ec4c0401b8ace 0x1c7c015c32300d2) (w 0x143c0d980c30fba 0x6c09f8259044a 0x1a3c00c8439107e 0x1ca435486d50d7e))))) (q (q (q (q (w 0x46c07f87250e36 0x103403d8121023e 0x35c0008483002e 0x92c3fb80c500ae) (w 0x17fc3bf83748033 0xcac18a83f707ea 0xc8c03482eb005a 0x1afc347871f01b6)) (q (w 0x1c6439486a90daa 0x14442c280010906 0x17dc05180d70496 0x314206844d0032) (w 0x47c08d80170fee 0x23200cc0570242 0x221a00dc0bb0172 0xe6c2d282b30982))) (q (q (w 0xeb40e0801b00b6 0x112c03d856704ba 0x6e20687290e5a 0xfbc1648403087d) (w 0x294195837f0736 0x1afc38f809301b6 0xef2016c6d500d2 0x226428784e104ba)) (q (w 0x10fc19d882d0322 0x1c94206802d080a 0x143c00d402d8d1e 0xac4c981b307de) (w 0x1f7438f80db05d6 0x1034394811f005a 0x1b54034811b0d7e 0x31400c839f0646)))) (q (q (q (w 0x48434780170fee 0x92c241800100ae 0xa4446e401b81ae 0x24c1fb85fd014e) (w 0x1a4191832b062a 0xeac1d880db05d6 0x1b5435f868f0e3e 0x439187290d52)) (q (w 0x92c00b840d06fa 0x6c28885f70146 0x46c08f81210032 0x1fdc062840d089a) (w 0x1fdc0738057002e 0x266200cc485002e 0x18c428785f700f6 0x1fdc0e584eb0802))) (q (q (w 0x73200cc0170032 0x1ec0d6401b84ba 0x1fdc27885f7053a 0x9400b8019119e) (w 0xf2408980b48033 0x164394402b8d1e 0xc60f0818a805b 0x15e00082690e2d)) (q (w 0x5fc166405b8032 0x24e2bd8174811b 0x1cca04dc5f31399 0x438f40a384d2) (w 0x2ae26a854c814f 0x2562046c5830119 0xbfc13340b583ee 0x3161b988888187)))))) (q (q (q (q (q (w 0x1fe2063c6450829 0xc3a068c2a509ae 0x46c25e87a513b6 0xdc3e1800c81cf) (w 0x4062a2889281ef 0x41e14c82950729 0x44623084630a0d 0x142093c2dd0a15)) (q (w 0xdc446b4051833e 0x4a62bf8645088e 0x1cac39882511061 0x22ba098c6bf0e52) (w 0x4d61dd86bd06ae 0x4ee1b683770a61 0x1c7c394809b12a1 0x15b428d83948137))) (q (q (w 0x56e2d482db05a2 0x48a014c0290435 0xe6c0e888cd016e 0x2224164800d0a36) (w 0x4d43f889150932 0x44443a80030b52 0x10ec2bf85790b4e 0x48e2d480188223)) (q (w 0xa202dc5a900b5 0x222437b85270176 0x15e402d87f10222 0x16a4495843b0afe) (w 0x69409140298e4a 0x4c426187170b12 0x1ec433a80290e56 0x1ca439886bf10a6)))) (q (q (q (w 0x267400086d50e3e 0x15e44ed857f07de 0x1afc06d809a8053 0xc6c00086d50e3e) (w 0xdb41ca82b30afe 0xfbc01484450d96 0x15a014c5790b52 0x1c9424787ad0236)) (q (w 0x1a419189a28137 0x46438b868f037a 0x56c02d41118236 0x26c3958111088a) (w 0x1ca4398848f05d6 0x439286d50e3e 0x15e42d48029133a 0x22cc1eb40298afe))) (q (q (w 0x115c0eb812680b7 0x1ec447289cc8137 0x44617585a90fbe 0xe64183813b01d5) (w 0x1c04b800d11d6 0x26bc0b8809b0022 0x45c31886ab05ba 0x169c0eb83e111e6)) (q (w 0x22b2003c57f0af2 0x2174418400d8222 0x130c323867509f6 0x159c0ea850a8023) (w 0x44c22b833705ba 0x16c190800d01fe 0xfbc02b80070d1e 0x1ca438f84190b4e))))) (q (q (q (q (w 0x401487210afe 0x9ec38b40078af2 0x19d400888351062 0x3408880ff0c8e) (w 0x1cc4003872b063e 0x4390871f0e52 0x15fc2bc83ef0052 0x72408b8082800f)) (q (w 0x1afc4f18130801b 0x15a008c7310e52 0x48c4ce4029804a 0x34347405b8776) (w 0x19403680690e12 0x1054390830d10da 0xa4395805b0832 0x1dec17580570daa))) (q (q (w 0x4392871f0e52 0xfbc003839f06e6 0x1c6a003c57f0af2 0x1072003c0070002) (w 0x11d4227830b0c8a 0x16e22f8610801b 0x1b615282a70829 0x31a041c4370859)) (q (w 0x26e23a844f0616 0x1d2063c3070c39 0x1fd402640758892 0x191404a87d481d7) (w 0x31c026841501ea 0x1fd438481cb0156 0x1da088c4e70832 0x262002c0050122)))) (q (q (q (w 0x14042b640778ffe 0x266205840f051e 0x128c26482b308ed 0x1f7c40685b7139a) (w 0x130c18f86750cfa 0x2132089c2eb1062 0x11cc2954119851e 0x46c06941238ada)) (q (w 0x224c2b689db05b6 0x2772093c421051e 0xe52098c23d109e 0x10841b683770246) (w 0x55427886428247 0x8ec06441358aea 0x45419b804f012e 0x4ee175886e8193))) (q (q (w 0x8bc10c83a90429 0x134427388ea82ab 0xc2c2a4841682b7 0x25a0b4c475089e) (w 0x140f140978a96 0x7540e78096800b 0x13440ad82f70b3e 0x6fc0868214812f)) (q (w 0x43605b822d0706 0x104c02d80970821 0x45c15b405b84be 0x113c05081ac812f) (w 0x10841b688c082b7 0x15c00b899c82e3 0x30a00bc4190842 0x9420c80070842))))))) (q (q (q (q (q (q (w 0x1c5c00886d48187 0x30c00083ef0146 0xa3c09181008023 0x7bc3fb40a38776) (w 0x39c4ce41018842 0x40408c88af0a46 0x30c05186cb0022 0xeec21089db000e)) (q (w 0x226c008c419002e 0x28e20c8421000e 0x147c25a84ef0fed 0x107418580a30232) (w 0x34457817106e2 0x5c1dd828f0022 0x3600389db0832 0x2552008c321117d))) (q (q (w 0xf1c222401782a6 0x28e21083bb0236 0x4ec2c4885b0255 0x1ec42db863d0cea) (w 0x16f41e8824f0c2e 0x1da061c4c305d6 0x1084205840f00fe 0x19d40b584c881cf)) (q (w 0x18fc40687ab0c8e 0x4ea080c31f0986 0x39c390810100ea 0x1cac39780c30682) (w 0x1c9439487310e2e 0x34014846707de 0x4d203ac0070002 0x147c24784930586)))) (q (q (q (w 0xeec04c8077051e 0x1de210840b081e 0x191c440827b1069 0xc7c31f880d0f56) (w 0xe42ae86468133 0x17740da8179106a 0x21bc25382930c56 0xc7c127824d0132)) (q (w 0x1c8417581130986 0x1c8c39887170e56 0x66423386f50e52 0x54c23f403989e2) (w 0xe204cc4f1058a 0xa4000851107de 0x1c006807500ee 0xe6000871f04ce))) (q (q (w 0x108400c81ef0e0d 0x1bdc01a817880eb 0x264315835d0bba 0xa4c0c28645088e) (w 0x40443784a70892 0x1c8417584c30226 0x1ca4398872b0e5e 0x664233851107de)) (q (w 0xa43fb807509e2 0x1c7c01c80070002 0x42c00840358002 0x1b5404b868f0023) (w 0xbac27881130492 0x1cc439587210fee 0x1c7c03b83ef0e52 0x40038039006a))))) (q (q (q (q (w 0x111201ac029001a 0x1c5c210811b00fe 0x13dc13c87210636 0x185c2db89c30992) (w 0x130c2de848307a2 0x1cac397872705d6 0xfbc39287290e62 0xd04014800d0002)) (q (w 0x11340038645088e 0xa6000871f006a 0x159c06e80f50d61 0x22843fa8709010e) (w 0x113402b899d045e 0x1c01a800d0002 0x7c400240298052 0xddc1b981110a5e))) (q (q (w 0x1054036809b06da 0xbfc0e580c70842 0xa4277800700ae 0xc4004835a800b) (w 0x3b443d8059043a 0x1aa444681090982 0x6436a80c90792 0x1c9c18f8483133a)) (q (w 0x1b404d87210252 0x1439580570fa2 0x3400383ef09de 0x439787250052) (w 0xdb406240058fee 0xab415784148063 0x159c0278270806b 0x49c0ae8547047a)))) (q (q (q (w 0x99408d80a301a6 0x102c21080010e26 0xa3c247800700ee 0xe6002800d0776) (w 0x46c25e82db01a5 0xa3c247803900ae 0x1400684210776 0x24441bb81188073)) (q (w 0xd601a806d082a 0x1d63ea80f501d5 0x27ac0aa817f0265 0xd41858303096a) (w 0x1c24277808700ea 0x267402b822f0fea 0x1c00280390136 0x2482002c029001a))) (q (q (w 0xc2c25a400d8906 0xa62a484170606 0xce201ac2eb0021 0x97c04b403982da) (w 0x187c3d883b70d7e 0x1aa41e481090856 0x44384868f021a 0x108439086d50fea)) (q (w 0x1c941f782eb0032 0xefc04a832c8023 0x1d626881cb0802 0x8740d981470659) (w 0x120c43d84fd08da 0x1c9c03a872b063e 0x16ac01481690892 0x18942db861f0efa)))))) (q (q (q (q (q (w 0x1aa408483c90856 0x1cbc3fa8709021a 0x108439086d50e4a 0x1c7c00887290032) (w 0x267402b8007000a 0x10f2014c3ef0002 0x56c04b802b11b6 0x434014805b04be)) (q (w 0x108439087f50e12 0x4439480190b56 0x400387250e3e 0x464ce8057000a) (w 0xb5c09980590899 0x159c07880a1038e 0x1fd412c825d0e12 0x2334488830b01de))) (q (q (w 0x1c9402b822f004a 0x144ce80110a86 0x438d8001000e 0x22240188216800b) (w 0x7c0b04005800a 0x1641b8004800f 0x10c2008c29b07cd 0x10d42b8401f83be)) (q (w 0xbac15487468053 0x1d544bf87408057 0x8a442a85708063 0xfc0be829c80b3) (w 0x13c40e180170356 0xfe14e847e802f 0x2f202dc0410249 0xca03ac0030016)))) (q (q (q (w 0xc7c3f1403385c2 0x1fe116867880ef 0x25618c80fb1275 0x211a04bc0070179) (w 0x26609785370f76 0x1822041c3210105 0x189204dc2d7080e 0xe7c240842b058e)) (q (w 0x6ba051c5710ade 0xc52061c5ab006e 0x264397402b8056 0x267c11786a904d6) (w 0x1ac204cc001043a 0x3160a282610236 0x16a40ff81f30a5d 0x16a40be83b2818f))) (q (q (w 0x8ac06240c98b56 0x209a062c7250ace 0x19406d87270576 0x193c35f83f90fb6) (w 0x5f412d81950ea2 0xd2439680c7018a 0x17c2d585a90682 0x108438e899d0fee)) (q (w 0x4398841f0e3e 0xb941c4809481a7 0x6543a883f90fb6 0x438f817d04b6) (w 0xaec3058386812b 0x1c9c05280db0182 0x63410a86bf07f2 0x31411281f304ae))))) (q (q (q (q (w 0x17c2d585a9012a 0x108438e899d0fee 0x4398841f0e3e 0x1cba04ac0d30492) (w 0x35435f86a9118a 0x7fc0f98257078a 0x32401780c502fe 0x264214815108a6)) (q (w 0x16ac2d480950e5a 0x26743fb802500be 0x1c7c38d84210e3a 0x2560008731083e) (w 0x1edc18b80670e71 0x17142e486150c02 0x264c07e82e705da 0x1bd435f83f901b6))) (q (q (w 0x1a4000871f0e46 0x1ac400e85668133 0x262060c11b009e 0x1a2c39440998646) (w 0x943958249012a 0x17c38f86bf01b6 0x1fdc4ce80c107f2 0x25620f80010e62)) (q (w 0x2cc347826b0131 0x1cc404a807f057a 0x94395805f083e 0x267406084210e3a) (w 0x7e203fc0010fee 0x260427b83f5036e 0x1fbc1a1848107a6 0xacc15a82e705da)))) (q (q (q (w 0xc5c03383150e4e 0x18542db860108f2 0x15407e85c50b92 0x439186f50e32) (w 0x40c034832301b6 0x6fc3e3856680ab 0x294135811f046e 0x9cc2b340678842)) (q (w 0x1a3c09081d30036 0x1fc2c2806700aa 0x1c7438f80c10d7e 0x107c3fb899d0e56) (w 0x9402f80010842 0x15611580cc8037 0x20140a5804700e5 0x1fe1f8803480cf))) (q (q (w 0x1c6c39a80df0bd1 0x4c39e87370e76 0x2661cf884a812b 0x187a059c2390769) (w 0x24e2060c42b0baa 0x3161d1842f0f92 0x10843e783bb0009 0x130c0dc842a800b)) (q (w 0x33616f849c8193 0x34e228856f027a 0x27604e85050101 0x3761dd82f90179) (w 0x37e48883cb0179 0x24c42b8836f06c9 0x37606e857081cf 0x3ae403823503b5)))))))) (q (q (q (q (q (w 0x8b407f83c90f05 0x41d687c7043a 0xf2402080d881df 0x3d6000818d01da) (w 0x143c07f87d503ee 0x3bc2b3827303f6 0x167c29a80550002 0x3be2d485a307de)) (q (w 0x71c0a5822b0659 0xcb43c8818081f7 0x52c11580470356 0x3f62d585a9038e) (w 0x16ac4cc827d0289 0x97412c82228203 0x3be077825d01fa 0x8ac04280110659))) (q (q (w 0x96408081c70296 0x118c2d4825d0b32 0x9b44f381b08203 0x72c0e4822d021e) (w 0x16ac4cc81450366 0x42e1a789228207 0x7240d980ff0982 0x4043ea82730a1e)) (q (w 0x84c05a83ef01de 0x1f5424285a9044a 0x43611280ef0202 0xa6c14b82a102b1) (w 0x18a087c5ab0b52 0x23c04582030b2e 0x7741a88215024a 0x2d407a406386b6)))) (q (q (q (w 0x9cc07f85a90616 0x40c11287d50a1e 0x40423184c100aa 0x3e402d408b81de) (w 0x24c2f284250086 0x152c1008453011a 0x10e2d585a90b42 0x80c07980cb0249)) (q (w 0x10e10a80430b2e 0x10c05a83ef0215 0x3fc2d4808b09c2 0x43c03181510366) (w 0x4340a787d50336 0x9cc112850f0392 0x118c26080550206 0x1f5424280ef0202))) (q (q (w 0x13042318103044a 0x10e077810100aa 0x1c9c39583c90111 0x8b407f800100b7) (w 0xeb43e384d9057e 0x92c07784c10086 0xa340e483b88087 0x18e08280ff045a)) (q (w 0x22600e804f0445 0x1c2407f86b100c6 0x1c2435880888117 0x214151832c8113) (w 0x16a40e3814b0456 0xc72049c223011b 0x1c9c15981511366 0x1a4240848300ee))))) (q (q (q (w 0x20d439485ab1302 0x1a3c0d9872b0652 0x95c08b82870faa 0x16dc04982250112) (w 0x1cc41f8842b0c4a 0x10c125808b0002 0x1f5407640898e12 0x77c063818d050e)) (q (w 0x25440a440b5844a 0x9540b182fb091a 0xd1c3c1855f0b12 0x2d439685370326) (w 0x1edc06d834107aa 0x24c0f380890d7e 0x187c3d886f50e32 0x188c3bf86210f96))) (w 0x439883f10856 0x1c24021824b0116 0x44c0010daa 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,59),(2,616563661211475943816483635394),(3,8781474434036232544391),(4,8228076619823022727303),(6,36574175471427285001044000),(8,137455330025667),(10,657604719695413264),(11,73148535446313658018480273),(12,136354341593271),(13,15101321409),(14,869295345544462493),(15,73449032767664997121982584),(16,101167351849095),(18,1974465),(20,9187577550726460014753),(21,100953940049993600305070094),(22,75566571381846865341136954),(23,623997346519066714172260974762),(24,100953792421997815033102350),(25,977373488317800582),(26,3948040131521341022225),(27,71939498851661743459262606),(28,76473745663680668939722921),(29,129207516225711),(31,8929296117045101379750),(32,968375087236792473),(33,626472621544364279961725821025),(35,1071953480082833547),(37,16309379294),(38,8892199938872944361518),(39,869290946961080477),(40,500181277295937707954779816075),(42,869298094457872553),(43,192),(44,1121515066753458342),(45,5030631862443314230705390197620768),(47,30),(48,1089998116370178217),(49,7121267467401432932385),(51,589317796122938477440385810566),(53,34155954829757057471791121),(54,1135030266232520905),(58,117657945956491),(59,4169401058205423108110),(61,1089977224978096297),(62,8966117539901095993546),(63,4612167956919937654801),(65,3579082722149448949774),(66,1089972277175771305),(67,869295894897729693),(68,41210611681263204978551994961692917806),(69,869295339906383905),(70,76171477225191030002147497),(73,623996741428764917777927889068),(74,4868357728522676016839062753165344),(75,589324142983486947894005784722),(76,874060927979944469309990576208),(77,5132066197314093011453614564507799),(78,317181384845330884921201120547695771091078),(79,9298249016208954138736),(80,8523269566496677159081),(81,5050924161663637098393974042492960),(83,1785946),(84,128657156300938),(85,9150670557278186627245),(87,137454725873839),(88,133606435176623),(89,1121529913448865973),(95,8781704118167319969958),(96,31133418937806550970138646),(97,68916999835184433292689550),(98,284755528844462396549617623062),(99,1094497319091937461),(100,41376136329458728874851814046287200288),(102,1080992019110371496),(104,626471413319575002573314826434),(105,5111783788013189367826031138242743),(106,75264635363083714307678375),(107,1884262),(108,1117015867252219962),(110,75264635295529717749399686),(111,616563056342643179739413627014),(112,7121267470151487684768),(113,707150362641645626),(115,9187568539678109270162),(116,8634085150470546735193),(117,1121522216330772663),(118,4868347825001439315538829009158176),(120,75264635363083714307678358),(123,589328374592813001318297878667),(125,8228121661317324333225),(126,71334851474415340909592745),(128,76473302851725066088407215),(131,122060287959235),(150,873790146729820294),(152,1121515067424448672),(155,873793445264703622),(156,873797843311214726),(162,8412544060560386654376),(171,73148498417721920294600872),(175,34155954870290006558375958),(179,626472924366146514227314466984),(185,8523269561548874842287),(192,128654404575370),(195,8781704117616959930506),(197,968375087236792467),(198,1040432681274720431),(201,309521584070576447957808676896),(203,76171514204247570341306537),(214,74962256293718160435437736),(233,869295344739156113),(245,828762948898177171),(248,1085473625216540847),(260,9799024774),(264,5071201630390932446635635437158546),(287,4427650958442784800792),(288,1139547611231748280),(293,2031736),(305,1835104),(309,117657945194519),(311,2064508),(314,130857387450534),(327,16711983320),(334,16242262243),(351,8744797145060078903469),(361,623997044361407791257462669479),(362,9224466535821390307475),(369,106390084321065885076029457),(376,9298163401634934923350),(384,1026940026280878283),(386,70428415494743934782554306),(391,1080992019110232231),(393,1121529912375124149),(406,67404772608979124358602918),(407,623997044361407791257462661287),(408,74962293218737005958398120),(409,1071953480082710663),(411,106115020071065),(412,76473745663680668939780273),(413,131955691233424),(414,131956429430928),(415,103916131229862),(423,131951059804241),(424,828762948898070675),(426,5132068675008150598438717417259160),(429,7158165463545855164550),(433,963853889651286074),(436,1089972277175812262),(437,981904030141407383),(454,14564253847),(462,981883686357368922),(470,1139516820946280621),(475,12765628837499559469085),(480,13577884559339296260113),(484,1116976276981882938),(495,1139547609419407541),(496,106114483200145),(498,9150589446846235230297),(505,1121502421430018193),(518,139103993315503),(525,34156139337730741036646417),(545,623997044029154702909412548764),(550,15705358563),(552,623997044361407791257462694068),(553,16242229475),(554,9187577558973266985127),(572,12322934004626560786446),(578,1966192),(580,1040432681274704047),(590,1080992019110232232),(592,1117024664621220008),(606,1121523865061171383),(611,2535581007851665260734022372622370),(612,13577366650333239771233),(626,1135039063399170220),(647,1139516820879220912),(683,1135043461982617785),(714,70729134109445421756694666),(731,3481969),(735,3547409),(755,1080944184179867760),(756,702641815480746012),(757,1053922586415644778),(759,828762948495417479),(763,139104530317534),(770,869298094457921712),(772,1139547611231617208),(774,3449175),(788,616567892451844588970341572791),(806,1135030266030686301),(807,1071960626908471438),(846,9298248963432396005392),(854,1117015867252736089),(856,869295345141883040),(866,1135026963334570077),(891,80273610948666),(894,1008886590141939808),(898,1134987379708313724),(900,1425454),(927,9298028309044847181980),(949,15369437304),(957,1026942225639678146),(959,3449209),(970,138005152424082),(978,1121502422369714342),(984,3383643),(987,12765709898993713274909),(997,3416445),(998,69823878667341090608521391),(999,1121520017039089872),(1007,3383631),(1008,4169401058205691543566),(1015,1044962120432017583),(1017,65893910419300776770896011),(1019,174),(1030,3383659),(1050,13577366650333239574576),(1058,5111783787408652626005325860470984),(1064,1058442130840731787),(1085,299615645461932312132019552281),(1088,1585329197751697440),(1089,1035925232752582790),(1090,133606636609758),(1096,1121523865061089449),(1105,37783212016548400826384464),(1114,9224493566766748197045),(1115,1711502556964683868),(1118,36574286156395326617550880),(1126,1121530462130938039),(1155,4169450593403546238990),(1156,1121502422705299632),(1158,37782916796570231252451357),(1162,1121529912375042229),(1168,4169432588352093552672),(1172,1121502422705299616),(1174,1878135743177392220),(1179,34155991763778151360233489),(1183,1139547609419415733),(1188,14020088509750529400861),(1189,1715933586945441824),(1193,1126033512673779925),(1203,873796744135131270),(1207,1040432681274695830),(1215,1504258906229702670),(1216,1657386792259026961),(1217,1504264404458881038),(1219,8412584591307564245127),(1220,564559297937638673671957897362),(1228,71939498793112749145948328),(1230,182),(1258,31133418919791602235080726),(1259,7195099482442733838508),(1261,1135028616763613340),(1269,8781713157805858963626),(1274,9224444022771391242315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xa1c39381b30019 0x940f9896f0e56 0xf2406c8041016e 0x439883f10112) (w 0x92c0458093044a 0xb2006c7090086 0x193c3478073006a 0xa1c36a811d032a)) (q (w 0xf2411685ef051a 0xfc40e085ab0b52 0x1ca020c0430e62 0x65432783b7005a) (w 0xa3414386bf023a 0x16a411685ef010e 0xb636a81c10b56 0xedc1ea89f50e51))) (q (q (w 0x21c14386bf01b6 0x1b540e085ab0b52 0xafc26a805a8113 0xb940be84bb0982) (w 0x36c1db83d50e52 0x1caa02dc5ab0b52 0x54439380ab10f6 0xd4394817d0356)) (q (w 0x1afc1f0868f0642 0x1aa4044821d00b6 0x7042d586d5005a 0x104215861f0f62) (w 0x22c006873107e2 0x438480430496 0x1cac15d8076801b 0x4393871d01b2)))) (q (q (q (w 0x654327833100ca 0x16ac043828700c6 0x108c0e08043011a 0x9ac08480c0805b) (w 0x1c9c38e86d50d52 0x3fc02780628083 0x104116802c809f 0x29c211800101b2)) (q (w 0xacc03b8484805b 0x1594240847d0a12 0xf9421586230efe 0xcb4032821d045a) (w 0xafc0a882750186 0x4fc12585ab005a 0xb602781c10282 0x23c2ab80a907d5))) (q (q (w 0xd7c0f0821b0a5e 0x142c1a7405b8b52 0x1dfc311842f0636 0x8c3f784810aca) (w 0x9d4196821d00e2 0x5a011c1510b56 0xf84362842300b6 0xfbc011813700e6)) (q (w 0x9d41968047057e 0x7042d581ab02fa 0x4fc0a081510186 0xcb411683e5009e) (w 0x5442d582750382 0xd3c43d86a8802f 0xf84395821d045a 0x1afc3938025010e))))) (q (q (q (q (w 0x1cc401683fb002e 0x10c125800d009e 0x163200bc0010332 0x35439585351296) (w 0x1cc435f802507f6 0x21c1968249009e 0x5c1178909075a 0x98c0e080010e36)) (q (w 0x77c14e81ac802f 0x5440c6805910a2 0x108c06c4023844a 0xb600080ed0e3e) (w 0x3c4302824b001a 0x25bc0f881f703e6 0x8941318199042a 0x340e5802c808f))) (q (q (w 0xb613181990496 0x4395815f0e39 0x16e0008362809f 0x1cc435f83fb1241) (w 0xcdc24080010e56 0x13c1cf805b097a 0x72c0d982630846 0x3fc02380a5005a)) (q (w 0xcdc3db86be809f 0x31430f86a90f62 0x1c741a4832905c6 0x1cc438f868f0daa) (w 0x16e000872b0e5a 0x16c45a836b1229 0x72c05282630b52 0x16e07f80470392)))) (q (q (q (w 0x1a3c36a807f0e51 0xbc00087310e3e 0x22d402c84530336 0x13c02d838f0716) (w 0x98c00b85ab0b52 0x11c01681c90396 0x33c1aa402f81fe 0x16a41ef854f0716)) (q (w 0x13c01780d6809f 0x11c1128281005a 0x941a7402f81fe 0xfec02089d5023a) (w 0x1cc438e80d90d7e 0x35c13180ff0002 0xbc287828704ae 0x89407f8047014a))) (q (q (w 0x10401284548083 0xbc14381ff067e 0xf940c94041844a 0x92c006875b0eae) (w 0x2dc17880c7119a 0xdf4211838f0716 0x92412b81ff0082 0x664017850f050e)) (q (w 0x3fc023822504c6 0xaac1858210805f 0xa7421284bb09ca 0x10c0d6819d0092) (w 0x4e402c8023008a 0x16a42f780b7019e 0x11c09e8263002e 0x5cc0e581eb01fe)))))) (q (q (q (q (q (w 0x77c0a885ab04ea 0x106112802f031a 0x22f434e8937013d 0x98c12586ad069e) (w 0xf0434740498902 0x10bc31285b70002 0x124466839f069e 0x11fc24084ad0b3e)) (q (w 0x8401381870fde 0x16a405e8075012e 0x7ac0a187cd04c6 0x77c0fb81cb0366) (w 0x3fc0238041031a 0x16ac13a81730392 0x126112802f02a2 0x114036803d01f1))) (q (q (w 0x4e402184a10046 0xe2c05d87ef00b2 0x49402484230726 0x72c0e481f50082) (w 0x5cc0c687cd03d6 0x11c017815104ea 0x4f413185ab01fe 0xb2011c2250286)) (q (w 0xcfc0ff87cd08aa 0x134146828900c6 0x50c1128023003a 0x7613180170332) (w 0x5c11780eb0289 0x740704023803a 0x1dac0a2402d802e 0x19a017c55b045e)))) (q (q (q (w 0x404130800907e6 0x51402a81c701fa 0x16ac2ad822f0ed6 0x34046839c8083) (w 0x66421180410086 0x3600e8263002e 0x98c00b80430125 0x45405e4041803a)) (q (w 0x98400482190026 0x52c07e80fb0202 0x8bc0118055038e 0x74016800d0082) (w 0x363fb8009802e 0x4e0b2803906d1 0x5e4cc814b017d 0x2cc3d282df061d))) (q (q (w 0xa2200ec1df0626 0x1f2011c225067e 0x89c1a8402d8846 0x10615680d08073) (w 0x2112021c1070609 0xe344484045851e 0x534119821908f6 0xa840204047892a)) (q (w 0x12611481668083 0x1363b680e913a9 0x62027c00d0031 0xc200cc04f0036) (w 0x8bc009402b8056 0x182009c13d0032 0x6411784950482 0xbe01780188063))))) (q (q (q (q (w 0x13ca009c0310025 0x17dc02081810352 0xa431480030042 0x15e42a1801101ba) (w 0x1e9410c83690122 0xc4117855b0ed6 0x242412e850f005e 0x26c1e640298032)) (q (w 0x254c10c80cf05be 0x11342bc86090482 0xbc018807b0296 0x156c3b583ad081a) (w 0xfa018c019045e 0x1240ef838d09e2 0x8643d2813d127e 0x4201fc019045e))) (q (q (w 0x4601885790a86 0x8c0ff80d50fed 0x8bc146818f005e 0x1c72018c0191252) (w 0x4347872700d6 0x2942908047090a 0xeec3d282190ade 0x65c0b78709073e)) (q (w 0x74c358813102ca 0x64117828d0062 0x127400e84428063 0x15d419d82db008a) (w 0x131a020c019045e 0x13dc1f781bb1292 0x14d4240843f1302 0xd9c46685750082)))) (q (q (q (w 0xe1c1c2839f074a 0x1f7c3e5860d0c8e 0xaec23c85fd0bfe 0x1cc400d822f015a) (w 0x81411f811b0d7e 0x642ad8277084e 0xc8c39387190dea 0x484000868f00d2)) (q (w 0x1ca2023c03100be 0x228c1ed84c3015e 0x1f3c00283ef13b6 0x10429a84810086) (w 0x1c741dd88cd0aea 0x1c6c3478323008e 0x43fb801b0e62 0x64117855b0ed6))) (q (q (w 0x1214018811b0242 0x11fc2598186800b 0xc0108007800e 0x1e5402c80dd071a) (w 0x13c42d680911312 0x5440c6896f0912 0x43fb801b0e36 0x64117855b0ed6)) (q (w 0x1fda002c0050037 0x242412e802f0296 0x1414680290a1e 0x55a014c019045e) (w 0x4c024802f075a 0xc600c822f0672 0x1600d80050052 0xbc3fb80110109))))))) (q (q (q (q (q (q (w 0xa34287825d001a 0x1400c822f1212 0x103401f802e8023 0x8bc1d681510012) (w 0xc400980050032 0x1a008c7f70022 0x16b44b38021004e 0x13c40c6896f04ea)) (q (w 0x1e00c822f02a2 0xdc3ca80d300b1 0x13bc44280af0666 0x1c008855b0ed6) (w 0x2443fb80050012 0x8bc01087a50432 0x3342b740138032 0x114403d81f700b2))) (q (q (w 0x240038011045e 0x643d287f7000a 0x9e2ca89088037 0x1dac0108013130e) (w 0x6c00e822f0ab6 0x1fdc0028009000e 0x9c00c40138032 0x9e0e089d68043)) (q (w 0x243403981170bd1 0x9c146802101fe 0x179c2f5831f0986 0xd6c37e87050dee) (w 0x6c00e80130162 0x8bc3d282190122 0x2400380110032 0xaa009c7f7000a)))) (q (q (q (w 0x220418f861f0fbe 0xd6c24280b904c6 0x16043268215012a 0x5c16980870a3a) (w 0x242414681ff01fe 0x1940d3819f0b5a 0x53c008855b0ed6 0x1c117801308aa)) (q (w 0x643fb80050012 0x6411782d4802f 0xc7c261890c8037 0x179c2f586f70bd2) (w 0x169c00d86fd0e0a 0x1cfc48480ff0c9e 0x7401780870382 0x52c0088019045e))) (q (q (w 0x1c2268013029e 0x5c3fb80050012 0x106c1cf8044802f 0x17ac00a829f0986) (w 0x4b437e87050bce 0x1a3c1b1841a802b 0x1d1a00dc4c30002 0x6c137401d809a)) (q (w 0x1214131834f003a 0x72400a818b0072 0xa1c05280ff0366 0x7fc2a882151252) (w 0x4400b82d3065e 0x24003822f08aa 0x4c0a78019000a 0x31438f40158fee))))) (q (q (q (q (w 0x4354872d0e3a 0x3fc052818b0072 0x8544948263069e 0x7240578583065e) (w 0x4422881ff050e 0x115400a84ef110a 0x1400480070026 0x8243fb8019045e)) (q (w 0x1e3fb8013029e 0x34a009c00504c5 0x27ac1ca84c1116e 0x5fc38e82b301ce) (w 0x25fc18b804b09de 0x1f7c3e582e50e52 0x187c3108083006a 0x8bc38f82e307e2))) (q (q (w 0x1fdc003800b0032 0x1c9c00887310e56 0x32200ac6d500d2 0x5e261842d0132) (w 0x164029817700a1 0xe7c03c84a505ca 0x191c2df880d120e 0x6cc41a841b0ca6)) (q (w 0x1afc0728257050e 0x1cb4225801707f6 0x64117858108a2 0x130c39387f7000e) (w 0x5e39580110e62 0x15d432384810991 0x1f844c1839f0fbe 0x1afa00dc019045e)))) (q (q (q (w 0xfbc1fd83e901c6 0x24b4310401d879e 0xb9400e842d0146 0x1ca426180170036) (w 0x1b5403480150076 0x439587310d1e 0x8bc009834f0fee 0x1c00180110032)) (q (w 0x1fca000c005001a 0x1dec18083cd005a 0x12f4019808105b2 0x15140d1805d013a) (w 0x7fc22880f7005e 0x156c3b584550296 0x3c0018011000a 0x45c484800700de))) (q (q (w 0x8bc0e4828d023a 0x982006c0010032 0x3419f81a902f6 0x1bc484828d022e) (w 0x4400c822f0392 0x63fb8001000e 0x67c0b281ff01ed 0x1dac22a88830342)) (q (w 0x1fda006c0030ab6 0x343d280231312 0x407f8929051a 0x64117855b0ed6) (w 0x6003800b001e 0xfbc13189210909 0x214406f803d0622 0x11fc14e84ab0962)))))) (q (q (w 0x15bc07f838d0902 0x7c494833d00b2 0x1f340e489890f2a 0x2842d681b30382) (w 0x1fdc004848909e2 0x156c3b587a50432 0xc0028019045e 0x4003800b001e)) (w 0xc0a887f68007 0x15c4ce80250002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h39 h55 h59 h61 h79 h93 h95 h123 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1334 82),Z2356,Z3684⟩,⟨Z402,Z1646,Z2647,Z3879⟩,⟨Z778,(R u98 Z1932 98),Z2897,Z4008⟩,⟨(R Z1074 u93 93),(R (R Z2193 u47 47) u59 59),(R u127 Z3162 127),(R Z1074 u93 93)⟩⟩,⟨⟨(R u65 Z126 65),Z1414,(R u127 Z2414 127),Z3759⟩,⟨(R Z507 u66 66),(R u98 Z1731 98),Z2699,Z3917⟩,⟨Z823,(R u39 Z2020 39),Z2947,(R Z4056 u93 93)⟩,⟨Z1162,Z2229,(R Z3226 u128 128),Z1162⟩⟩,⟨⟨(R u65 Z226 65),(R u31 Z1448 31),(R Z2484 u128 128),Z3809⟩,⟨Z573,Z1766,Z2753,Z3948⟩,⟨(R u82 Z912 82),Z2064,Z2990,Z4114⟩,⟨Z1210,Z2259,Z3439,Z1210⟩⟩,⟨⟨Z287,(R Z1551 u93 93),(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨Z633,(R u98 Z1840 98),Z2802,(R Z3972 u79 79)⟩,⟨(R u18 Z981 18),Z2112,(R (R Z3093 u59 59) u64 64),Z4137⟩,⟨Z1277,Z2321,Z3570,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1369,Z2367,Z3716⟩,⟨(R u1 Z426 1),(R (R Z1655 u95 95) u128 128),Z2655,(R Z3897 u79 79)⟩,⟨Z784,(R u98 Z1943 98),(R Z2907 u128 128),(R Z4018 u93 93)⟩,⟨(R u82 Z1107 82),Z2200,(R (R Z3198 u61 61) u64 64),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1424,(R (R Z2456 u47 47) u64 64),Z3763⟩,⟨Z516,(R u98 Z1737 98),(R (R Z2726 u55 55) u61 61),(R Z3924 u93 93)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2031,Z2958,(R Z4060 u93 93)⟩,⟨(R Z1176 u95 95),Z2236,(R u127 Z3255 127),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),Z1500,Z2488,Z3827⟩,⟨Z590,(R Z1795 u103 103),Z2768,Z3959⟩,⟨Z938,Z2076,Z2997,Z4120⟩,⟨Z1216,Z2268,Z3464,Z1216⟩⟩,⟨⟨(R u39 Z309 39),(R u63 (R u31 Z1563 31) 63),Z2597,Z3861⟩,⟨(R (R Z667 u79 79) u93 93),Z1860,(R u127 Z2837 127),(R Z3976 u79 79)⟩,⟨(R u82 Z999 82),(R u34 Z2126 34),Z3112,Z4146⟩,⟨(R u18 Z1293 18),Z2326,Z3620,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1388 u95 95),Z2374,Z3722⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1668 1) 34),Z2678,Z3905⟩,⟨Z792,Z1955,Z2912,Z4027⟩,⟨(R u82 Z1115 82),Z2211,Z3209,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1428,(R Z2461 u64 64),Z3787⟩,⟨Z522,(R u98 (R Z1745 u66 66) 98),Z2743,Z3931⟩,⟨(R u82 (R u65 Z864 65) 82),Z2054,(R Z2962 u123 123),(R Z4064 u93 93)⟩,⟨(R Z1181 u95 95),Z2243,Z3325,(R Z1181 u95 95)⟩⟩,⟨⟨Z244,Z1516,Z2537,Z3831⟩,⟨Z612,(R u98 Z1826 98),Z2781,(R Z3963 u79 79)⟩,⟨Z961,Z2086,Z3007,Z4124⟩,⟨Z1224,(R (R Z2297 u47 47) u61 61),Z3491,Z1224⟩⟩,⟨⟨Z332,(R u63 (R u31 Z1571 31) 63),(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨Z700,Z1887,(R u127 Z2850 127),(R Z3980 u79 79)⟩,⟨(R u82 Z1011 82),(R u98 Z2152 98),(R (R Z3120 u123 123) u128 128),Z4162⟩,⟨(R u82 Z1316 82),Z2332,Z3637,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1392 u95 95) u123 123),Z2378,Z3739⟩,⟨(R u65 Z452 65),(R u98 (R u65 Z1694 65) 98),Z2691,Z3911⟩,⟨Z818,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2938 u59 59) u61 61),(R Z4051 u93 93)⟩,⟨Z1129,(R Z2220 u123 123),Z3221,Z1129⟩⟩,⟨⟨(R u1 Z211 1),Z1433,Z2474,Z3803⟩,⟨Z554,Z1754,Z2749,Z3939⟩,⟨(R u82 Z903 82),(R Z2059 u103 103),Z2968,Z4090⟩,⟨Z1200,Z2254,Z3337,Z1200⟩⟩,⟨⟨Z262,Z1539,(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨Z619,(R u98 Z1836 98),Z2794,(R Z3967 u79 79)⟩,⟨Z967,Z2102,Z3017,Z4131⟩,⟨Z1235,Z2307,Z3505,Z1235⟩⟩,⟨⟨Z377,(R u31 Z1608 31),(R Z2642 u123 123),Z3875⟩,⟨Z722,(R Z1901 u103 103),(R (R Z2881 u55 55) u64 64),Z3992⟩,⟨Z1044,(R u98 Z2163 98),(R u127 Z3151 127),Z1044⟩,⟨(R u82 Z1325 82),Z2339,Z3677,(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1337,Z2357,Z3686⟩,⟨Z403,Z1649,Z2652,Z3881⟩,⟨Z779,(R u98 Z1936 98),Z2901,Z4010⟩,⟨Z1076,(R Z2194 u59 59),(R u127 Z3164 127),Z1076⟩⟩,⟨⟨(R u65 Z127 65),Z1415,(R u127 Z2420 127),Z3760⟩,⟨(R Z510 u66 66),(R u98 Z1732 98),(R (R Z2721 u55 55) u61 61),Z3918⟩,⟨(R Z824 u79 79),(R u39 Z2021 39),Z2948,(R Z4057 u93 93)⟩,⟨Z1168,Z2230,(R Z3227 u128 128),Z1168⟩⟩,⟨⟨(R u65 Z227 65),(R u31 Z1458 31),(R Z2485 u128 128),Z3813⟩,⟨Z581,Z1780,Z2755,Z3950⟩,⟨(R u82 Z914 82),Z2065,Z2992,Z4115⟩,⟨Z1211,Z2261,Z3458,Z1211⟩⟩,⟨⟨(R Z296 u66 66),(R u63 (R u31 Z1557 31) 63),(R u98 (R u82 Z2586 82) 98),Z3858⟩,⟨Z651,(R u98 Z1841 98),Z2804,(R Z3973 u79 79)⟩,⟨(R u18 Z985 18),Z2114,(R (R Z3094 u59 59) u64 64),Z4138⟩,⟨(R Z1282 u93 93),Z2323,Z3582,(R Z1282 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1370,Z2368,Z3718⟩,⟨(R u65 Z434 65),(R (R Z1656 u95 95) u128 128),Z2656,Z3899⟩,⟨Z786,(R u98 Z1948 98),(R Z2909 u128 128),Z4019⟩,⟨(R u82 Z1108 82),Z2203,(R (R Z3199 u61 61) u64 64),(R u82 Z1108 82)⟩⟩,⟨⟨Z158,Z1425,(R (R Z2458 u47 47) u64 64),Z3774⟩,⟨Z517,(R u98 Z1739 98),Z2731,Z3927⟩,⟨(R u18 (R u1 Z840 1) 18),Z2051,(R Z2959 u123 123),(R Z4061 u93 93)⟩,⟨(R Z1177 u95 95),Z2239,(R u127 Z3260 127),(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z237 65),Z1510,Z2499,Z3828⟩,⟨Z592,(R u34 Z1801 34),Z2769,Z3960⟩,⟨Z948,Z2077,Z2998,Z4121⟩,⟨Z1217,Z2269,Z3467,Z1217⟩⟩,⟨⟨(R u39 Z310 39),(R u63 (R u31 Z1566 31) 63),(R (R Z2615 u55 55) u59 59),Z3862⟩,⟨(R (R Z668 u79 79) u93 93),(R u39 Z1866 39),(R u127 Z2841 127),(R Z3977 u79 79)⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),Z3117,Z4150⟩,⟨(R u18 Z1303 18),Z2327,Z3632,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1389 u95 95) u123 123),Z2375,Z3733⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1669 1) 34),Z2681,Z3907⟩,⟨Z795,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z2933 u59 59) u61 61),(R Z4034 u93 93)⟩,⟨(R u82 Z1119 82),Z2214,Z3210,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1429,Z2465,Z3789⟩,⟨Z541,Z1746,Z2744,Z3933⟩,⟨(R u82 (R u65 Z866 65) 82),Z2055,(R Z2964 u123 123),Z4069⟩,⟨Z1182,Z2250,Z3328,Z1182⟩⟩,⟨⟨Z247,Z1519,Z2538,Z3832⟩,⟨Z614,(R u98 Z1827 98),Z2782,(R Z3964 u79 79)⟩,⟨Z962,Z2088,Z3010,Z4126⟩,⟨Z1225,(R (R Z2299 u47 47) u61 61),Z3495,Z1225⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u63 (R u31 Z1572 31) 63),Z2623,Z3868⟩,⟨Z710,Z1888,(R Z2855 u103 103),Z3982⟩,⟨(R u82 Z1012 82),(R u98 Z2154 98),(R Z3121 u123 123),Z4163⟩,⟨(R u82 Z1319 82),Z2333,Z3639,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1393 u95 95) u123 123),Z2379,Z3741⟩,⟨Z460,(R u98 (R u65 Z1695 65) 98),Z2695,Z3914⟩,⟨Z819,Z2011,Z2944,(R Z4052 u93 93)⟩,⟨Z1156,(R Z2221 u123 123),Z3222,Z1156⟩⟩,⟨⟨(R u1 Z213 1),Z1437,Z2476,Z3805⟩,⟨Z558,(R u39 Z1763 39),Z2750,(R Z3940 u79 79)⟩,⟨(R u82 Z906 82),(R Z2060 u103 103),Z2969,Z4094⟩,⟨Z1201,Z2255,Z3339,Z1201⟩⟩,⟨⟨Z263,Z1540,(R u34 (R u18 Z2560 18) 34),Z3839⟩,⟨Z622,(R u98 Z1837 98),Z2795,(R Z3968 u79 79)⟩,⟨(R u18 Z971 18),Z2103,Z3071,Z4132⟩,⟨Z1242,Z2308,Z3517,Z1242⟩⟩,⟨⟨Z378,Z1620,(R Z2644 u123 123),Z3876⟩,⟨(R u31 Z741 31),(R u34 Z1911 34),(R (R Z2883 u55 55) u64 64),Z3998⟩,⟨Z1052,Z2166,(R u127 Z3152 127),Z1052⟩,⟨(R u82 Z1329 82),Z2345,Z3680,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1341,Z2358,Z3697⟩,⟨Z405,(R Z1653 u95 95),Z2653,Z3895⟩,⟨Z781,(R u98 Z1937 98),Z2904,Z4016⟩,⟨(R u18 Z1081 18),(R (R Z2195 u47 47) u59 59),Z3177,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1421,(R (R Z2430 u79 79) u103 103),Z3761⟩,⟨Z512,(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),(R Z3919 u79 79)⟩,⟨(R Z825 u79 79),Z2027,Z2956,(R Z4058 u93 93)⟩,⟨Z1171,Z2232,(R Z3229 u128 128),Z1171⟩⟩,⟨⟨(R u65 Z231 65),(R u31 Z1461 31),(R Z2486 u128 128),Z3823⟩,⟨Z585,Z1792,Z2757,Z3951⟩,⟨(R u82 (R Z916 u66 66) 82),Z2067,Z2994,Z4118⟩,⟨Z1212,Z2265,Z3462,Z1212⟩⟩,⟨⟨Z300,(R u63 (R u31 Z1560 31) 63),(R u98 (R u82 Z2587 82) 98),Z3859⟩,⟨Z653,Z1852,Z2805,(R Z3974 u79 79)⟩,⟨(R u82 Z997 82),Z2115,(R (R Z3096 u59 59) u64 64),Z4139⟩,⟨(R Z1286 u93 93),Z2324,Z3596,(R Z1286 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1375,Z2369,Z3719⟩,⟨(R u65 Z440 65),(R (R Z1657 u95 95) u128 128),Z2664,Z3900⟩,⟨Z788,(R u98 Z1949 98),(R Z2910 u128 128),Z4021⟩,⟨(R u82 Z1109 82),Z2205,(R (R Z3200 u61 61) u64 64),(R u82 Z1109 82)⟩⟩,⟨⟨Z159,Z1426,(R (R Z2459 u47 47) u64 64),Z3784⟩,⟨Z519,(R u98 Z1740 98),Z2733,Z3929⟩,⟨(R u82 (R u65 Z859 65) 82),Z2052,(R Z2960 u123 123),(R Z4062 u93 93)⟩,⟨(R Z1179 u95 95),Z2241,(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z238 65),Z1513,Z2512,Z3829⟩,⟨Z596,(R u34 Z1803 34),Z2776,(R Z3961 u79 79)⟩,⟨Z952,Z2080,Z3003,Z4122⟩,⟨Z1222,Z2271,Z3488,Z1222⟩⟩,⟨⟨(R u39 Z320 39),(R u63 (R u31 Z1568 31) 63),(R (R Z2616 u55 55) u59 59),Z3863⟩,⟨Z694,(R u39 Z1867 39),(R u127 Z2843 127),(R Z3978 u79 79)⟩,⟨(R u82 Z1007 82),(R u98 Z2148 98),(R (R Z3118 u123 123) u128 128),Z4153⟩,⟨(R u18 Z1308 18),Z2328,Z3633,(R u18 Z1308 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1390 u95 95) u123 123),Z2376,Z3735⟩,⟨(R u65 Z449 65),(R u98 (R u65 Z1689 65) 98),Z2682,Z3908⟩,⟨Z815,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z2934 u59 59) u61 61),Z4035⟩,⟨(R u82 Z1120 82),(R Z2217 u123 123),Z3212,(R u82 Z1120 82)⟩⟩,⟨⟨Z194,Z1430,Z2468,Z3791⟩,⟨Z546,(R u39 Z1751 39),Z2747,Z3935⟩,⟨(R u18 (R Z900 u2 2) 18),Z2056,Z2965,Z4084⟩,⟨Z1197,Z2252,Z3333,Z1197⟩⟩,⟨⟨Z249,Z1520,Z2539,Z3833⟩,⟨Z615,(R u98 Z1828 98),Z2783,(R (R Z3965 u79 79) u93 93)⟩,⟨Z964,Z2091,Z3015,Z4127⟩,⟨Z1226,(R (R Z2300 u47 47) u61 61),Z3496,Z1226⟩⟩,⟨⟨Z353,(R u63 (R u31 Z1573 31) 63),Z2630,Z3873⟩,⟨Z713,Z1898,Z2859,(R Z3985 u93 93)⟩,⟨Z1021,(R u98 Z2157 98),(R (R Z3122 u123 123) u128 128),Z4164⟩,⟨(R u82 Z1322 82),Z2336,Z3641,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1394,Z2380,Z3756⟩,⟨Z471,(R u34 (R Z1729 u2 2) 34),Z2696,Z3915⟩,⟨Z820,(R u39 Z2018 39),Z2945,(R Z4054 u93 93)⟩,⟨Z1158,(R Z2222 u123 123),(R Z3224 u128 128),Z1158⟩⟩,⟨⟨(R u65 Z221 65),Z1438,Z2479,Z3806⟩,⟨(R Z560 u79 79),(R u39 Z1764 39),Z2751,Z3942⟩,⟨(R u82 Z907 82),(R Z2061 u103 103),Z2977,Z4096⟩,⟨Z1202,Z2257,Z3341,Z1202⟩⟩,⟨⟨Z276,Z1541,(R u34 (R u18 Z2561 18) 34),Z3840⟩,⟨Z625,(R u98 Z1838 98),Z2799,(R Z3970 u79 79)⟩,⟨(R u18 Z972 18),Z2106,Z3085,Z4135⟩,⟨Z1264,Z2309,Z3525,Z1264⟩⟩,⟨⟨Z379,Z1643,(R Z2645 u123 123),Z3877⟩,⟨(R Z746 u47 47),(R u34 Z1922 34),(R (R Z2884 u55 55) u64 64),Z4000⟩,⟨Z1053,Z2170,(R u127 Z3153 127),Z1053⟩,⟨(R u82 Z1331 82),Z2348,Z3682,(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1355,Z2363,Z3703⟩,⟨Z406,(R (R Z1654 u95 95) u128 128),Z2654,Z3896⟩,⟨Z782,(R u98 Z1942 98),(R Z2906 u128 128),Z4017⟩,⟨(R u82 Z1103 82),(R (R Z2196 u47 47) u59 59),Z3196,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1423,Z2435,Z3762⟩,⟨Z513,(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3921⟩,⟨(R u18 (R u1 Z833 1) 18),Z2030,Z2957,(R Z4059 u93 93)⟩,⟨Z1174,Z2233,(R u127 Z3254 127),Z1174⟩⟩,⟨⟨(R u65 Z232 65),(R Z1472 u61 61),(R Z2487 u128 128),Z3826⟩,⟨Z588,(R Z1794 u103 103),Z2767,Z3952⟩,⟨Z917,Z2070,Z2995,Z4119⟩,⟨Z1213,Z2266,Z3463,Z1213⟩⟩,⟨⟨(R u39 Z307 39),(R u63 (R u31 Z1562 31) 63),Z2594,Z3860⟩,⟨(R (R Z665 u79 79) u93 93),(R u39 Z1854 39),(R u127 Z2834 127),(R Z3975 u79 79)⟩,⟨(R u82 Z998 82),(R u34 Z2119 34),Z3111,Z4140⟩,⟨Z1288,Z2325,Z3613,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1381,Z2370,Z3721⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1666 1) 34),Z2665,(R Z3902 u93 93)⟩,⟨Z790,(R u98 Z1950 98),(R Z2911 u128 128),Z4025⟩,⟨(R u82 Z1113 82),Z2209,(R (R Z3201 u61 61) u64 64),(R u82 Z1113 82)⟩⟩,⟨⟨Z187,Z1427,(R (R Z2460 u47 47) u64 64),Z3786⟩,⟨Z521,(R u98 Z1742 98),Z2735,Z3930⟩,⟨(R u82 (R u65 Z862 65) 82),Z2053,(R Z2961 u123 123),(R Z4063 u93 93)⟩,⟨(R Z1180 u95 95),Z2242,Z3317,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),Z1515,Z2525,Z3830⟩,⟨Z598,Z1824,Z2778,(R Z3962 u79 79)⟩,⟨Z960,Z2083,Z3004,Z4123⟩,⟨Z1223,Z2276,Z3489,Z1223⟩⟩,⟨⟨Z329,(R u63 (R u31 Z1569 31) 63),(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨Z695,Z1886,(R u127 Z2847 127),(R Z3979 u79 79)⟩,⟨(R u82 Z1009 82),(R u98 Z2151 98),(R (R Z3119 u123 123) u128 128),Z4160⟩,⟨Z1311,Z2329,Z3635,Z1311⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1391 u123 123),Z2377,Z3738⟩,⟨(R u65 Z450 65),(R u98 (R u65 Z1692 65) 98),Z2690,Z3909⟩,⟨Z817,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2935 u59 59) u61 61),(R Z4050 u93 93)⟩,⟨Z1126,(R Z2219 u123 123),Z3220,Z1126⟩⟩,⟨⟨(R u1 Z207 1),Z1432,Z2470,Z3801⟩,⟨Z548,(R u39 Z1752 39),Z2748,Z3938⟩,⟨(R u82 Z902 82),Z2057,Z2966,Z4086⟩,⟨Z1198,Z2253,Z3335,Z1198⟩⟩,⟨⟨Z261,Z1538,(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨Z617,(R u98 Z1829 98),Z2787,(R Z3966 u79 79)⟩,⟨Z966,Z2093,Z3016,Z4130⟩,⟨Z1228,(R (R Z2302 u47 47) u61 61),Z3500,Z1228⟩⟩,⟨⟨Z356,Z1606,(R Z2641 u123 123),Z3874⟩,⟨Z720,(R Z1900 u103 103),(R (R Z2880 u55 55) u64 64),(R Z3986 u93 93)⟩,⟨Z1023,(R u98 Z2160 98),(R Z3123 u128 128),Z4167⟩,⟨(R u82 Z1323 82),Z2338,Z3652,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1410,(R u127 Z2411 127),Z3758⟩,⟨Z497,(R u98 Z1730 98),Z2697,Z3916⟩,⟨Z822,(R u39 Z2019 39),Z2946,(R Z4055 u93 93)⟩,⟨Z1161,Z2223,(R Z3225 u128 128),Z1161⟩⟩,⟨⟨(R u65 Z225 65),Z1439,(R Z2482 u128 128),Z3808⟩,⟨Z565,(R u39 Z1765 39),Z2752,(R Z3945 u93 93)⟩,⟨(R u82 Z910 82),(R Z2062 u103 103),Z2978,Z4102⟩,⟨Z1203,Z2258,Z3399,Z1203⟩⟩,⟨⟨Z283,Z1542,(R u98 (R u82 Z2577 82) 98),Z3848⟩,⟨Z628,(R u98 Z1839 98),Z2801,(R Z3971 u79 79)⟩,⟨(R u18 Z973 18),Z2109,(R (R Z3092 u59 59) u64 64),Z4136⟩,⟨Z1265,Z2312,Z3546,Z1265⟩⟩,⟨⟨Z388,Z1644,(R Z2646 u123 123),Z3878⟩,⟨Z777,Z1929,Z2891,Z4004⟩,⟨Z1065,(R (R Z2191 u47 47) u59 59),(R u127 Z3161 127),Z1065⟩,⟨(R u82 Z1332 82),Z2349,Z3683,(R u82 Z1332 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
