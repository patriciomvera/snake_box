import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2561561 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16107044931) (lf 90119) (lf 90119)) (lf 7583703081) (lf 16443416725) (lf 3211543)) (node (lf 3422773267) (lf 12416639127) (lf 1089997568963535010) (lf 3490127)) (node (lf 102814874558603) (lf 139100905971869) (lf 68726792478797) (lf 3539325)) (node (lf 88859811120682653817520134) (lf 15772246155) (lf 139104664576181) (lf 16107044894))) (node (node (node (lf 11208351879) (lf 131955757547606) (lf 11208351879) (lf 11208351879)) (lf 63225878454323) (lf 5973401673) (lf 3326245)) (node (lf 954862087519248530) (lf 35737953443865) (lf 1612345298024710182) (lf 3473761)) (node (lf 1288081172622204950) (lf 811075) (lf 9298226494919463764140) (lf 126453501706256)) (node (lf 11342766217) (lf 44535523139655) (lf 13872528070709319761976) (lf 15704342563))) (node (node (node (lf 2885902347) (lf 128658296356966) (lf 2885902347) (lf 2885902347)) (lf 8929043885775664726162) (lf 1117012018962530504) (lf 3326259)) (node (lf 84022336846697872777953286) (lf 33539064487963) (lf 108807751488355205353373736) (lf 3342697)) (node (lf 35736342700049) (lf 56630151012359) (lf 1990771) (lf 126454038577176)) (node (lf 102815948431499) (lf 101553901283135817486237712) (lf 139104664527037) (lf 126456051843126))) (node (node (lf 1187857) (lf 16443187381) (lf 778271) (lf 3440961)) (node (lf 119309428007061) (lf 35738222026781) (lf 1630362445917470794) (lf 3391859)) (node (lf 1482915) (lf 14564270279) (lf 2007157) (lf 131951865233436)) (node (lf 11611234445) (lf 133605092909203) (lf 3187075) (lf 136351925076026)))) (node (node (node (node (lf 1204359) (lf 827470) (lf 1204359) (lf 1204359)) (lf 35737416605713) (lf 12617996333166656897046) (lf 3490077)) (node (lf 12013723795) (lf 12282290327) (lf 893029) (lf 3277139)) (node (lf 12550627467) (lf 1523894) (lf 110016382146554406048989228) (lf 3441023)) (node (lf 127005875298439) (lf 7315497035) (lf 136905641074869) (lf 12214255651))) (node (node (node (lf 13356032135) (lf 15435874405) (lf 13356032135) (lf 13356032135)) (lf 92484965266054652776169490) (lf 5973385241) (lf 3162411)) (node (lf 17044108140551) (lf 94300641405253634983526424) (lf 1044962122311188646) (lf 3162467)) (node (lf 18144022470673) (lf 11953940565911115726914) (lf 13577380161132188991568) (lf 138548129792016)) (node (lf 15637815465) (lf 1504253957890457670) (lf 136905574121656) (lf 16241680498))) (node (node (node (lf 11476787339) (lf 138553901154406) (lf 11476787339) (lf 11476787339)) (lf 4094074931) (lf 1663131) (lf 3473719)) (node (lf 100615582834823) (lf 1414163272303001626) (lf 136904835915977) (lf 3539307)) (node (lf 10805805200) (lf 127007083520135) (lf 1666395641519816786) (lf 138548666662936)) (node (lf 837764100167843978) (lf 1728595) (lf 25636634718) (lf 136351656640566))) (node (node (lf 114910844559501) (lf 1499191) (lf 5973352481) (lf 3547567)) (node (lf 7969822186296669536392) (lf 68723570860061) (lf 1630361895557480490) (lf 3309941)) (node (lf 1482925) (lf 15638077641) (lf 68727329415253) (lf 286750)) (node (lf 15906349229) (lf 5973385299) (lf 3285391) (lf 14362001472)))) (node (node (node (node (lf 1335443) (lf 16107044942) (lf 1335443) (lf 1335443)) (lf 62126769446929) (lf 119311441748119) (lf 3473695)) (node (lf 14161436819) (lf 66524279136309) (lf 1941733) (lf 3424599)) (node (lf 10478020867438799962124) (lf 35737953509409) (lf 132507057873069) (lf 85771570872336)) (node (lf 3288670247) (lf 14027432139) (lf 9298276040562678857908) (lf 524323))) (node (node (node (lf 92919001325703) (lf 16107044965) (lf 92919001325703) (lf 92919001325703)) (lf 133602945179827) (lf 8120901657) (lf 3440943)) (node (lf 47832447000599) (lf 136901614297257) (lf 66528037642343) (lf 3359079)) (node (lf 2214846489) (lf 1745101) (lf 132507057856721) (lf 10939990040)) (node (lf 1400875) (lf 7583965263) (lf 1121530463204868280) (lf 16912769148))) (node (node (node (lf 13624500363) (lf 138554169589866) (lf 13624500363) (lf 13624500363)) (lf 7852204085) (lf 2072781) (lf 3359035)) (node (lf 118209782145159) (lf 12685107371) (lf 132506789159081) (lf 3342701)) (node (lf 811043) (lf 1646665) (lf 134706483716307) (lf 102265050841116)) (node (lf 4094009387) (lf 12470512450370236071954) (lf 8658067521) (lf 12482887738))) (node (node (lf 7674638247921714299016) (lf 30239992635415) (lf 12987084340326780502048) (lf 3260741)) (node (lf 17044376608787) (lf 68723839311901) (lf 129758144512202) (lf 3424633)) (node (lf 1368103) (lf 8560262142083443769480) (lf 66528305913909) (lf 524318)) (node (lf 166029477363750) (lf 14564368595) (lf 3449251) (lf 15704342592)))) (node (node (node (node (lf 4764917767) (lf 14362124374) (lf 4764917767) (lf 4764917767)) (lf 97318323159184) (lf 118761685827734) (lf 3195173)) (node (lf 86321931657363) (lf 66524279136297) (lf 56631493189671) (lf 3318163)) (node (lf 6936696433977169445004) (lf 11806492703664302850080) (lf 139104396091597) (lf 9664200720)) (node (lf 7046832169) (lf 14027432077) (lf 66527500640313) (lf 14362001443))) (node (node (node (lf 900812294115631238) (lf 16643981413) (lf 900812294115631238) (lf 900812294115631238)) (lf 133602945163411) (lf 119311441666201) (lf 3244337)) (node (lf 30238650327047) (lf 833265998702641304) (lf 66528037642313) (lf 3539303)) (node (lf 35736342732825) (lf 47834058006599) (lf 1085497268139327664) (lf 10201096216)) (node (lf 7181131819) (lf 5436448785) (lf 14020102025498824900668) (lf 12214452278))) (node (node (node (lf 95118293082253) (lf 136355683172466) (lf 95118293082253) (lf 95118293082253)) (lf 12148170901) (lf 16980222109) (lf 3277117)) (node (lf 1253401) (lf 846779546229620890) (lf 9150666052578913616040) (lf 3482023)) (node (lf 1859747) (lf 5973352521) (lf 134156727894194) (lf 10469810204)) (node (lf 7315267629) (lf 16309199059) (lf 1056881) (lf 126456320278586))) (node (node (lf 1204243) (lf 1396146124410372118) (lf 106994141352965631956762658) (lf 3293515)) (node (lf 32437673615371) (lf 139100906021045) (lf 1062978719843958954) (lf 3219847)) (node (lf 3691307015) (lf 12175328511995280900106) (lf 139104933028083) (lf 827422)) (node (lf 1450033) (lf 16443449557) (lf 3383707) (lf 16912449600))))) (node (node (node (node (node (lf 155655) (lf 16241279043) (lf 155655) (lf 155655)) (lf 4362477585) (lf 1761367) (lf 3277079)) (node (lf 5570453523) (lf 101717107859607) (lf 1089999767986790562) (lf 3539279)) (node (lf 10537361547) (lf 139100905906333) (lf 68726792478765) (lf 3359103)) (node (lf 100616656707719) (lf 128656552321162) (lf 134706483601589) (lf 16241279006))) (node (node (node (lf 13355835527) (lf 133055269191766) (lf 13355835527) (lf 13355835527)) (lf 63225878470707) (lf 8120901719) (lf 3162407)) (node (lf 1237015) (lf 66524816023593) (lf 128108608643271) (lf 3490145)) (node (lf 1288081172555055126) (lf 630857) (lf 9298240007367613317292) (lf 131951059927056)) (node (lf 15637749927) (lf 12322848423588720623686) (lf 136905641238745) (lf 16107044899))) (node (node (node (lf 5033385995) (lf 131956831289446) (lf 5033385995) (lf 5033385995)) (lf 8929061900174174208146) (lf 977398781112287384) (lf 3359031)) (node (lf 84023517546404981246148614) (lf 33539064422427) (lf 136905372803303) (lf 3359083)) (node (lf 4362346521) (lf 56630687883271) (lf 64329148555347) (lf 131951596797976)) (node (lf 129205167038635) (lf 132505178579089) (lf 16980549821) (lf 128655075131446))) (node (node (lf 10035389090458612408332) (lf 12685058197) (lf 6376054863) (lf 3473729)) (node (lf 6789122479188201341064) (lf 68723839311931) (lf 1630362445917470762) (lf 3424627)) (node (lf 1417385) (lf 15638012103) (lf 68727597867123) (lf 133051376877596)) (node (lf 15906218155) (lf 16309182611) (lf 3195139) (lf 138550948364346)))) (node (node (node (node (lf 1335431) (lf 1876046) (lf 1335431) (lf 1335431)) (lf 62126769446957) (lf 12617996333166656798742) (lf 3359007)) (node (lf 14161207443) (lf 828762948696850582) (lf 958565) (lf 3293523)) (node (lf 837755303000948874) (lf 35738222010417) (lf 110016824881924623227781164) (lf 3473791)) (node (lf 819747502366670982) (lf 7315529805) (lf 139104664330421) (lf 12215148598))) (node (node (node (lf 7305658333200028598407) (lf 15436914790) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 92487031301390908245950482) (lf 66526426865689) (lf 3309867)) (node (lf 30238650343447) (lf 101717107974297) (lf 127558852591782) (lf 3260771)) (node (lf 35736342749213) (lf 1679561) (lf 13577380161132188991536) (lf 85772107743256)) (node (lf 15637881001) (lf 1712209) (lf 136905573990584) (lf 16643981347))) (node (node (node (lf 13624270987) (lf 131957099724906) (lf 13624270987) (lf 13624270987)) (lf 7852171315) (lf 14094516378) (lf 3506487)) (node (lf 118207768879239) (lf 1414163272302936090) (lf 136904835915945) (lf 3178861)) (node (lf 319523) (lf 127008023044231) (lf 1666395641519816754) (lf 10469228572)) (node (lf 1053936882281627786) (lf 63227757764691) (lf 8658067577) (lf 138550679928886))) (node (node (lf 114910844690577) (lf 31339772796967) (lf 1585337443887546448) (lf 3178821)) (node (lf 7969822190145161576584) (lf 35738221977629) (lf 130307900334251) (lf 3342709)) (node (lf 1876141) (lf 15638143177) (lf 68727329415221) (lf 1335326)) (node (lf 15906218125) (lf 7852433491) (lf 3293443) (lf 827456)))) (node (node (node (node (lf 89070240874630) (lf 16241279054) (lf 89070240874630) (lf 89070240874630)) (lf 91882494649641645356941328) (lf 118761685926086) (lf 3490079)) (node (lf 7748434236364146507923) (lf 35737953558569) (lf 2007269) (lf 3473751)) (node (lf 10478020867438799912972) (lf 11806492703664571351088) (lf 139104127639757) (lf 9663922192)) (node (lf 3825541159) (lf 1679563) (lf 2039929) (lf 1335360))) (node (node (node (lf 92919001391241) (lf 16108003440) (lf 92919001391241) (lf 92919001391241)) (lf 102816485367955) (lf 136903762043093) (lf 3457327)) (node (lf 30238650327059) (lf 136901614297241) (lf 62129454243881) (lf 3424615)) (node (lf 35736342749201) (lf 1876181) (lf 132507057856689) (lf 100065759117336)) (node (lf 7181017131) (lf 5436465169) (lf 2072701) (lf 102266795671606))) (node (node (node (lf 7453250302387237781643) (lf 133057014022256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852236853) (lf 1679517) (lf 3391803)) (node (lf 819738705199775878) (lf 103916399648939) (lf 136904835670185) (lf 3285391)) (node (lf 1368227) (lf 5436416071) (lf 134706483585203) (lf 10469507100)) (node (lf 7315234859) (lf 14430150867) (lf 8658034801) (lf 117660227125306))) (node (node (lf 7674638256168252850316) (lf 1396146674501828646) (lf 1859683) (lf 3293509)) (node (lf 17044376608779) (lf 68723570810909) (lf 129758144512170) (lf 3449251)) (node (lf 3691323431) (lf 1663051) (lf 112434528969722038816768052) (lf 548894)) (node (lf 20267270186) (lf 1745107) (lf 3482023) (lf 16107044928)))) (node (node (node (node (lf 11208302727) (lf 15369683030) (lf 11208302727) (lf 11208302727)) (lf 1466419) (lf 118211594469526) (lf 3227941)) (node (lf 117108257235091) (lf 66524279136281) (lf 1612345848116297798) (lf 3375457)) (node (lf 18144022454295) (lf 581699) (lf 139104396091565) (lf 9664315408)) (node (lf 7046897705) (lf 1941709) (lf 13872528070710125199448) (lf 14362632278))) (node (node (node (lf 900812294652502150) (lf 16644874360) (lf 900812294652502150) (lf 900812294652502150)) (lf 133603213598867) (lf 136903762043033) (lf 3162419)) (node (lf 47830836371463) (lf 1116994424628740264) (lf 66528037642281) (lf 3178857)) (node (lf 35736342732817) (lf 56630151028807) (lf 132506990543024) (lf 10201186328)) (node (lf 7181000715) (lf 7583965257) (lf 1711438235534524476) (lf 117659958689846))) (node (node (node (lf 112710479126669) (lf 138554706460786) (lf 112710479126669) (lf 112710479126669)) (lf 16443154611) (lf 138552693850268) (lf 3350935)) (node (lf 84122774184073) (lf 1548349) (lf 1925227) (lf 3506545)) (node (lf 10773348927599370633250) (lf 7047094345) (lf 134156727763122) (lf 15369207836)) (node (lf 7315365933) (lf 14295916691) (lf 8657969217) (lf 128655343566906))) (node (node (lf 1812127763) (lf 12416639155) (lf 106994141370980030466244642) (lf 3359055)) (node (lf 10404224881745549475850) (lf 103916399599773) (lf 129207784521898) (lf 3375485)) (node (lf 6912663591) (lf 15772262603) (lf 136905641320661) (lf 1875998)) (node (lf 4362477613) (lf 14564368533) (lf 3178765) (lf 639043))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449603) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7583834161) (lf 48934106488855) (lf 3244315)) (node (lf 12013707411) (lf 12282388631) (lf 827491) (lf 3260753)) (node (lf 12550643867) (lf 851282596235411612) (lf 68727060930637) (lf 3383707)) (node (lf 127005875314855) (lf 1679437) (lf 139104933028053) (lf 16643981342))) (node (node (node (lf 11208417415) (lf 136353804124246) (lf 11208417415) (lf 11208417415)) (lf 63225610002451) (lf 5973401625) (lf 3211559)) (node (lf 17044108140563) (lf 66524816023577) (lf 127558852821190) (lf 3514795)) (node (lf 1318945) (lf 696397) (lf 1974385) (lf 133050571571216)) (node (lf 12416589993) (lf 1504253957957607498) (lf 136904835801273) (lf 16107462768))) (node (node (node (lf 11476770955) (lf 133056342933606) (lf 11476770955) (lf 11476770955)) (lf 1482805) (lf 1728715) (lf 3408183)) (node (lf 100615582834835) (lf 32439015923739) (lf 132506789404873) (lf 3391851)) (node (lf 4362346513) (lf 127008023060679) (lf 64329148555315) (lf 133051108442136)) (node (lf 129204227498123) (lf 132505178546321) (lf 16980484285) (lf 131953610063926))) (node (node (lf 79724190736521) (lf 16443220149) (lf 6376054815) (lf 3506497)) (node (lf 7969714099905612644488) (lf 68723570860085) (lf 13355929156955920744490) (lf 3506547)) (node (lf 1482921) (lf 13490512009) (lf 66528306159701) (lf 136349911810076)) (node (lf 12685025453) (lf 1089988771796639890) (lf 3227907) (lf 548928)))) (node (node (node (node (lf 1204363) (lf 15435874382) (lf 1204363) (lf 1204363)) (lf 35737416572945) (lf 12617996332616565440534) (lf 3408159)) (node (lf 12013756563) (lf 1515577) (lf 1876195) (lf 3342675)) (node (lf 1286173) (lf 35738222010401) (lf 139104396091627) (lf 3506559)) (node (lf 1035920284480454790) (lf 5436448781) (lf 9150688575524852891828) (lf 12482723875))) (node (node (node (lf 84122371432583) (lf 15704342629) (lf 84122371432583) (lf 84122371432583)) (lf 92487031319405306755432466) (lf 8120901705) (lf 3359023)) (node (lf 47830836387863) (lf 136901614297269) (lf 127008761233574) (lf 3309923)) (node (lf 2214846493) (lf 1745097) (lf 13577380161132188794928) (lf 10200793112)) (node (lf 15637749897) (lf 5436465229) (lf 1121530463204868280) (lf 16644333688))) (node (node (node (lf 11476885643) (lf 133056611369066) (lf 11476885643) (lf 11476885643)) (lf 4094107701) (lf 2072789) (lf 3522871)) (node (lf 118209782161559) (lf 1414162721943142426) (lf 136905372803273) (lf 3244397)) (node (lf 352291) (lf 117661167575174) (lf 1666395641519685682) (lf 10469269532)) (node (lf 1417261) (lf 63227757748243) (lf 8658067569) (lf 12482773050))) (node (node (lf 6493974569610265067656) (lf 31339772796951) (lf 1585337443887546400) (lf 3195205)) (node (lf 7969822190145161560200) (lf 68723839311925) (lf 130307900137643) (lf 3252619)) (node (lf 1876149) (lf 14564270217) (lf 68727597867093) (lf 12214255646)) (node (lf 8707709976289488486540) (lf 7852466261) (lf 3326211) (lf 1876032)))) (node (node (node (node (lf 1105927) (lf 16643981390) (lf 1105927) (lf 1105927)) (lf 132503030833297) (lf 118761685926038) (lf 3522847)) (node (lf 46732801187861) (lf 35737953558553) (lf 1892455) (lf 3490135)) (node (lf 103914654638221) (lf 11806492703664571351072) (lf 139104127639725) (lf 100065222246416)) (node (lf 7046766631) (lf 1712333) (lf 66528306077785) (lf 639011))) (node (node (node (lf 110511187435657) (lf 16241279077) (lf 110511187435657) (lf 110511187435657)) (lf 133603213615283) (lf 119311441764505) (lf 3506479)) (node (lf 47830836371475) (lf 136901614280857) (lf 66527500755017) (lf 3457383)) (node (lf 2214846481) (lf 125358554317000) (lf 132506990739664) (lf 102264782405656)) (node (lf 58827831877675) (lf 62127843434513) (lf 68727329366077) (lf 12214337590))) (node (node (node (lf 9887797121270329483274) (lf 136355548954736) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12416622771) (lf 2072733) (lf 3506491)) (node (lf 963853893275631750) (lf 12550824107) (lf 8855486620552901755048) (lf 3375473)) (node (lf 1400995) (lf 5973286983) (lf 133605898215603) (lf 10469621788)) (node (lf 4094042157) (lf 133605092925651) (lf 1056889) (lf 12483076154))) (node (node (lf 7674638256168252850312) (lf 1396146674501828630) (lf 63229100089443) (lf 3342661)) (node (lf 32437673631771) (lf 95509714816837451367415836) (lf 1062978719843958954) (lf 3539321)) (node (lf 6912548903) (lf 58829174317131) (lf 112434676543674628493180980) (lf 639006)) (node (lf 20267270182) (lf 16443416787) (lf 3514795) (lf 16241279040)))) (node (node (node (node (lf 13355786375) (lf 126458199326806) (lf 13355786375) (lf 13355786375)) (lf 32439284441139) (lf 1777753) (lf 3260709)) (node (lf 99516339658901) (lf 35737953542169) (lf 1612345848116297766) (lf 3408225)) (node (lf 10551960966121102983190) (lf 614467) (lf 132507057627309) (lf 117657408552976)) (node (lf 11879653543) (lf 1679501) (lf 13872528070710125199416) (lf 15435874339))) (node (node (node (lf 1138699) (lf 16912449637) (lf 1138699) (lf 1138699)) (lf 6863008549520194945170) (lf 136903762026649) (lf 3277107)) (node (lf 47832447049751) (lf 1531963) (lf 108807456308923179341512744) (lf 3211625)) (node (lf 2214830097) (lf 56630687948871) (lf 132506722107568) (lf 117657945423896)) (node (lf 58827831861259) (lf 5436416017) (lf 1711438235534458940) (lf 12214640694))) (node (node (node (lf 112711552966797) (lf 138555109113976) (lf 112711552966797) (lf 112711552966797)) (lf 12685090997) (lf 778327) (lf 3375425)) (node (lf 101715094462613) (lf 35738222026805) (lf 59930565173291) (lf 3539313)) (node (lf 1384611) (lf 7047159881) (lf 1099011914909499570) (lf 126454307012636)) (node (lf 11879686315) (lf 16309215443) (lf 1056833) (lf 131953878499386))) (node (node (lf 3422740499) (lf 101717107957911) (lf 133606435250403) (lf 3440975)) (node (lf 102814874558611) (lf 139100906021037) (lf 1941613) (lf 3391869)) (node (lf 6912532487) (lf 13758980235) (lf 136905641320629) (lf 15435874334)) (node (lf 7583703085) (lf 2007253) (lf 3457297) (lf 14362001475))))) (node (node (node (node (node (lf 1138823) (lf 14362001486) (lf 1138823) (lf 1138823)) (lf 7583703057) (lf 12617996333166656897094) (lf 3391773)) (node (lf 10403111059) (lf 100617327796375) (lf 860261) (lf 3162451)) (node (lf 12550627475) (lf 1532087) (lf 68727060930605) (lf 3408255)) (node (lf 127004935774343) (lf 5436448843) (lf 139104933028021) (lf 16912449566))) (node (node (node (lf 13355901063) (lf 138552827412566) (lf 13355901063) (lf 13355901063)) (lf 63225878437907) (lf 8120901717) (lf 3309863)) (node (lf 30238247673875) (lf 94298575369917379513745432) (lf 127558852821158) (lf 3539297)) (node (lf 18144022470681) (lf 827477) (lf 62129454063665) (lf 136349106503696)) (node (lf 11879653513) (lf 1504253957957607494) (lf 136905574121688) (lf 16241279011))) (node (node (node (lf 13624254603) (lf 136354877866086) (lf 13624254603) (lf 13624254603)) (lf 3825639475) (lf 1728667) (lf 3424567)) (node (lf 118207768879251) (lf 1414163272303001642) (lf 132506789404841) (lf 3457387)) (node (lf 88521223381137) (lf 118210990497927) (lf 63228563054643) (lf 136349643374616)) (node (lf 129205167022219) (lf 114912656949392) (lf 139104597409980) (lf 133053121708086))) (node (node (lf 97316511015049) (lf 9002857885867424759956) (lf 6375989279) (lf 3522881)) (node (lf 7969822190145161576596) (lf 68723570860077) (lf 1630362445917274154) (lf 3277173)) (node (lf 1876137) (lf 14564335817) (lf 66528306159669) (lf 138548935098396)) (node (lf 15906250925) (lf 1744981) (lf 3260675) (lf 639040)))) (node (node (node (node (lf 1335435) (lf 15704342606) (lf 1335435) (lf 1335435)) (lf 62126769446953) (lf 119311441748167) (lf 3440927)) (node (lf 14161240211) (lf 35737953558581) (lf 1908965) (lf 3359063)) (node (lf 10478020867438799962132) (lf 35738221944865) (lf 132507057873101) (lf 3539327)) (node (lf 1384489) (lf 7315496973) (lf 9298262528114529304756) (lf 12483584058))) (node (node (node (lf 92918464454791) (lf 15705350250) (lf 92918464454791) (lf 92918464454791)) (lf 100617462112403) (lf 5973286937) (lf 3408175)) (node (lf 30238247673863) (lf 101717107875993) (lf 1908841) (lf 3342691)) (node (lf 35736342749209) (lf 1876169) (lf 13577380161131920359472) (lf 10200834072)) (node (lf 8560118009301034123400) (lf 5436465225) (lf 136904768684216) (lf 16912449571))) (node (node (node (lf 13624369291) (lf 136355146301546) (lf 13624369291) (lf 13624369291)) (lf 3825639445) (lf 1745053) (lf 3211577)) (node (lf 118209782145171) (lf 12685107379) (lf 136905372803241) (lf 3309933)) (node (lf 417827) (lf 126457260597382) (lf 1666395090623021106) (lf 100066027552796)) (node (lf 3288703019) (lf 12470386349580669698066) (lf 1056893) (lf 12482797626))) (node (node (lf 7674566190327676371080) (lf 31339772698647) (lf 1585337443887480864) (lf 3227973)) (node (lf 1269787) (lf 68723839311917) (lf 129207851638955) (lf 3375481)) (node (lf 1026919682631073954) (lf 15638012041) (lf 68727597867061) (lf 12482723870)) (node (lf 3288686631) (lf 5973385237) (lf 3350935) (lf 15435874368)))) (node (node (node (node (lf 2617434119) (lf 16912449614) (lf 2617434119) (lf 2617434119)) (lf 132503030800529) (lf 972895731106496662) (lf 3178789)) (node (lf 10182981059645284720658) (lf 66524816023607) (lf 57731273482279) (lf 3539287)) (node (lf 12684861589) (lf 11806492703664571285536) (lf 130307900154029) (lf 102264245534736)) (node (lf 3825606697) (lf 15906513101) (lf 66528305946681) (lf 1335374))) (node (node (node (lf 110512261177481) (lf 16242221170) (lf 110512261177481) (lf 110512261177481)) (lf 133603213631667) (lf 136903762043081) (lf 3522863)) (node (lf 47832446984211) (lf 136901614182553) (lf 66527500754985) (lf 3506535)) (node (lf 4362346527) (lf 1630279) (lf 132506990739632) (lf 10201071640)) (node (lf 3959775243) (lf 7583965261) (lf 1711438235534524524) (lf 12214362166))) (node (node (node (lf 86321394720907) (lf 138554572243056) (lf 86321394720907) (lf 86321394720907)) (lf 12685058227) (lf 16980287645) (lf 3522875)) (node (lf 963870385950048390) (lf 12550758555) (lf 9150634525732254580904) (lf 3457393)) (node (lf 1466531) (lf 7047028807) (lf 134156727894226) (lf 117658213859356)) (node (lf 3288702989) (lf 118211795902611) (lf 8658034753) (lf 15369453626))) (node (node (lf 7674638256168252833928) (lf 1396146674501730326) (lf 106993846205060452603936802) (lf 3244363)) (node (lf 32437673615379) (lf 103916399665309) (lf 129758144315562) (lf 3187075)) (node (lf 56628540153895) (lf 58829174300683) (lf 112434676557187076642734132) (lf 14362001438)) (node (lf 20267221030) (lf 1777877) (lf 3547567) (lf 16643981376)))) (node (node (node (node (lf 10134610055) (lf 128657222615126) (lf 10134610055) (lf 10134610055)) (lf 63225610018867) (lf 5973401685) (lf 3309861)) (node (lf 117108525703317) (lf 66524816023605) (lf 1612345848116068390) (lf 3440993)) (node (lf 1288081172622204954) (lf 680003) (lf 8855504637150434525356) (lf 9664503824)) (node (lf 12416524455) (lf 15906480269) (lf 13872528070710125068344) (lf 15436374118))) (node (node (node (lf 1812045835) (lf 16913309820) (lf 1812045835) (lf 1812045835)) (lf 8929061901273753084066) (lf 136903761928345) (lf 3309875)) (node (lf 47832446984199) (lf 33539064487979) (lf 108807751456828358694338600) (lf 3309929)) (node (lf 4362346525) (lf 47834057990151) (lf 1085497268139327664) (lf 10201374744)) (node (lf 90068884532266470469812234) (lf 7583965201) (lf 16980549869) (lf 15369420854))) (node (node (lf 9597698182) (lf 12416622741) (lf 778319) (lf 3408193)) (node (lf 101715094462601) (lf 35738222026797) (lf 58830516477995) (lf 3359091)) (node (lf 1417379) (lf 14027399367) (lf 133605831098546) (lf 128653330300956)) (node (lf 12684992683) (lf 14430134419) (lf 3162371) (lf 133053390143546))) (node (node (lf 5570224147) (lf 12416639143) (lf 1053968771944571042) (lf 3457359)) (node (lf 10537361555) (lf 139100906021021) (lf 68727060930667) (lf 3416479)) (node (lf 56628540137479) (lf 129206375243915) (lf 139104664576213) (lf 15704342558)) (node (lf 4362477609) (lf 1745045) (lf 3277077) (lf 15435874371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x217e10382050e31 0xec41d1c45f0745 0xc6c190849a90c3 0x52c0a8849c90c7) (w 0x219e1b3833490cb 0x1974358c7050d61 0x21ae382860a90d3 0x1bcc318486d8cba)) (q (w 0x21be382865c8c63 0x21c642a84310e85 0xc64333c5f70ccd 0x1acc379860e90e7) (w 0xc642fa866490eb 0x1bcc37848778c26 0x167443dc66110f3 0x129243fc31910fb))) (q (q (w 0x10e419a488188fa 0x2216382862c9107 0x1bc637886f30d3d 0x11c2443c59f08e2) (w 0x166a444c13708c2 0x21ac34d488b8962 0x1722447c121111b 0x1a6a448c5f90e06)) (q (w 0x1c1438148938e0a 0x225e2e4869b112b 0x1c14328489988e2 0x1ad62f986b48ca3) (w 0x2254377489b8942 0x2276377859c912b 0x1362316c86f0c59 0xe44433489f8346)))) (q (q (q (w 0x228e38286d49143 0x17dc30a48a58e06 0x22a60bd81f0914f 0xc62455c8850da9) (w 0x1c342e448ad840a 0x17242fb870e915f 0x1b6430846158c2a 0xb843b048b18c66)) (q (w 0x22d606584189167 0x1dbc45bc1b903e5 0x22ee2cc852e9173 0x1a6c36a831908e2) (w 0x8ec00948bd8cba 0x1bdc31d48bf82ae 0x56c11586170c77 0x230614b82728457))) (q (q (w 0x230e10084bb0a55 0x23161af83670831 0x482463c35f069d 0x8f2464c1310156) (w 0x78c2e348cb84aa 0x194432e48cd83be 0x233e18a82c70ca3 0x16ba468c50d0a69)) (q (w 0x15e42ad48d38876 0xc5c436812091ab 0x236626685a691af 0x1bea46dc79b0025) (w 0xabc07145f98bf2 0x237e35286a291bb 0x238e23788e18cca 0x1dc233fc6d90cfd))))) (q (q (q (q (w 0x177439b48e58bba 0x1a06352868091cf 0x17c432348e98c6a 0x17e62fc860a8be3) (w 0x182e37e86ff0cbd 0x197e07f81030025 0x1834329c6ff0ca5 0x23b62ee87cc91d7)) (q (w 0x197e082878f0cbd 0x4a477c8e3062d 0x1e4c00948f18f62 0x1e3e3c780128f27) (w 0x188419485ef0ce9 0x1c2638485c891e7 0x104a441c4351105 0x238418b48f587ba))) (q (q (w 0x23e62f9863291ef 0x201a47dc66303ea 0x23f622f877508ca 0x1974321c7050c85) (w 0x24062fa864a91ff 0x1a42481c61304ee 0x241630786918de6 0x1c1434749078816)) (q (w 0x24262f8860e8d1f 0x242e29785f70db9 0x2406309890104f1 0x1c2a3c5c78b0025) (w 0x7d42e486330db2 0x24362fb86368c67 0x1fa43dd82971049 0x24462288334921f)))) (q (q (q (w 0x244e3dd84230f91 0x1bf248ac68f0d35 0x17d430949178dfe 0x193c37c86188c27) (w 0x1a8c237491982b6 0x17a431e45f58bea 0x5ba2f4c61d045a 0xca23cdc81b0f36)) (q (w 0x124c2e3466b8cd6 0x1ec40b7491b8922 0x17bc31047b1907e 0x93c33a85ef82b6) (w 0x15e42d5424f8652 0x123424985588c43 0x24761ef8414907f 0x13ca48fc5790ab1))) (q (q (w 0x23ec18b492188fa 0x248e382867a91f7 0x130c42b49258d36 0x15e42d349279092) (w 0x24ae33f86109253 0x24b641084c31039 0x1fda497c5190a75 0x191a498c5dd0baa)) (q (w 0x45c05046318c62 0x1d9a323c26307fe 0x1c0a499c2e305c2 0x21be2e4831710de) (w 0xb843ef493585e2 0x12c424f49378ec6 0x21de43b81209273 0xaa641c89190551)))))) (q (q (q (q (q (w 0x1dfa3cbc7970025 0x24ee3c1891988ea 0x155a49ec2590141 0x48249fc48d0926) (w 0x6324a0c1f51162 0x68c29e418d82a6 0xda426b4943833a 0x1d724a2c53b0a6e)) (q (w 0x251e3ec877d01ea 0x482386c6a50e19 0x124c2d446158c2a 0xdac29e4949891e) (w 0x17cc36b494b86ce 0x77c0f484f6929b 0x12441cb8522929f 0x1b0e38286c292a3))) (q (q (w 0x254e17481b90595 0x14aa4aac2030631 0x1bcc37149579156 0x114024806c8dc7) (w 0x1b7e38286de92b3 0x1dd2382c1ab1289 0xaea4adc46108be 0x86215dc16302d2)) (q (w 0x182c18a495d834a 0x25861e9833492bf 0x14824b1c6ef0b41 0x18c40fb49658922) (w 0x185c37b85de8c63 0x6ec4b3c15b000a 0x12bc2ce49698366 0x25b6218859e92d7)))) (q (q (q (w 0x1b824b7c5630f09 0x6e40fb46e18dfe 0xe61b6803892e3 0x25ce42782970fe1) (w 0xc5a4b7c96f0f0d 0x12316c1f30c5a 0x18ba2efc5e10bbe 0xfcc22d45e18dfe)) (q (w 0xa5414b87468c5f 0x194632882ca92eb 0x195a4bbc1b90fc1 0xa6c4b645f78bee) (w 0x25b60bd84a08caf 0x12060ac848d0901 0x13e026804f09f5 0x25e6024804b09f5))) (q (q (w 0x16824bdc2970631 0x1434279497d8962 0x19ee451867a92ff 0x17ce36b85f30cc5) (w 0x244236bc2970ee1 0x12bc1b848a3889a 0x1a1c37b86169223 0x1b64363498182b6)) (q (w 0x260e37f86c48d8f 0x11d427449858c8a 0x26262fb82c6930f 0x7ca4c5c4c50a69) (w 0x178436248ab9156 0x1a1e37b86868bc3 0x205a362c4af0935 0x80c391498d8ac6))))) (q (q (q (q (w 0x13fc2de498f840a 0x264e14d87f69323 0x14b24cac3dd0895 0x1bcc359499789fe) (w 0x1bce4ab81f48d67 0x106a4abc2e90ea5 0xcd24ccc0250052 0x9842c7499b87ee)) (q (w 0x1fc24cec5a70b5e 0xae24cfc7ef08ea 0x6ac26a49a184aa 0x112a4d1c5a70b56) (w 0x22ac29649a58702 0x18de48586369157 0x1642398c7310025 0x4a485c5c304ca))) (q (q (w 0x124c4ce415d82ba 0xda419a49a78b4e 0x26ae23985589353 0x11fa479c8f302b5) (w 0xdc19a447f891a 0x17743fc403782ce 0x23dc23649ad8b9e 0x1b6e35286da91ef)) (q (w 0x22d24d7c3dd0829 0xff42ab49b19106 0x6ac2d549b387b2 0xd8420a49b58b4e) (w 0x17a40ad49b78836 0x26e61c9844a8bd3 0x22562e488950b3d 0x225c23649bb8ac6)))) (q (q (q (w 0xda41af84aa912f 0x26fe23e8556937b 0x242613a89090241 0x27062e882f10629) (w 0x1382290c39b0a41 0xd9401d49c389fe 0x130c29e403b803a 0x102c48a8470938b)) (q (w 0x271e257853c922b 0x14f429a81e70a41 0x272607a811c8a43 0x1a8a4e5c51309e1) (w 0x8dc2ac46a38db6 0x27361c084fa8db7 0x241e05e89070239 0x6144e7c4c7094d))) (q (q (w 0x274e1d7847093a3 0x1a524eac19d0319 0x102c386c5c90e1a 0x276638385c893af) (w 0x172437e86ff0e0d 0xca2383c5b70dfb 0x1bec2dc46758cea 0x148c0c389ce93b7)) (q (w 0x182c2de418782de 0x1c0c449846a939f 0x1a5635286948e07 0x22fa449c0bd13ad) (w 0x17dc38749d7838e 0x277e2e482cd13bb 0x27024f0c34f0825 0x19324f1c6a70cce))))))) (q (q (q (q (q (q (w 0x9d4387864d8cd2 0x9c20a46698b92 0x50c44b49e58826 0x218433d852893cf) (w 0x27944f0467b8762 0x27a61d8852c93c3 0xcd2452c8a50b91 0x12c424d49eb87b2)) (q (w 0x1a7c348840893db 0x129c0cf85ae93df 0x61425349f18996 0x8c42ac49f38996) (w 0x19bc19449f58afa 0x129c014834c8cdf 0x12b24fcc4a513ef 0x169a44fc4a5113e))) (q (q (w 0x68c26a49fb8986 0x27fe2b085ba93fb 0x28062be82310ab5 0x1642339c6730651) (w 0x280e2ab855f04b6 0x1302502c6f10b35 0x65624d84a1032a 0x11ba381c7030b91)) (q (w 0x16aa503c3a5124a 0x4242254a09887a 0x283621989e09417 0x9d24eec9dd0b91) (w 0x278c2364a0f817a 0x27764ee82c893c7 0xcd2430c33d10c1 0x130c29a4a1186f6)))) (q (q (q (w 0x285614a83189427 0x11fa49ec0851279 0x55c121447f82b2 0x62e0a9818a8487) (w 0x163a2c6c4930b19 0x564241458f8926 0x9060ab82408907 0x72a0e4c1550391)) (q (w 0x55c11f41cb82aa 0x8f60ab823c847f 0x147a2c8c4930b21 0x123c26a451f8922) (w 0x136624784d889ab 0x135a291c4910a45 0x55c46544d7891e 0x242e1fe890a9197))) (q (q (w 0x12f2445c5d31115 0x122c2ba44bd890e 0x22262ee88888aeb 0x6fa1bcc31d06f1) (w 0x121c25f41bf829a 0x130624384c0897f 0x15ca2bbc48b0aed 0x53c11645738916)) (q (w 0x8a60a78228845b 0x1422285c4890a15 0xc7c1e845098912 0xc7e18f83ce87a3) (w 0x11e20c0c14b0301 0x54423b43cf82a2 0x11e60a8847a88ef 0x195a23dc4611191))))) (q (q (q (q (w 0x174c46146578baa 0x8ae0a7822a9187 0x19ea154c7ab0551 0x5344b4467b8bb2) (w 0x245622e89149193 0x24d247bc5dd11ed 0x175c45e49358ba2 0x61e0058186917b)) (q (w 0x122f5c5eb0009 0x178c00245ed8bda 0x17962f280048bc7 0x56a002c5e70009) (w 0x18640ad45e78c2e 0x186630d815a8c2f 0x56a30dc61d02b5 0x19b4194415b8c3e))) (q (q (w 0xca633883288c3b 0x172230fc70f0b91 0x1bfc30345c98e16 0x17f636c85fc8c0f) (w 0x1aa2304c6a50c11 0x1bdc311466d8dee 0x18a637b86288c47 0x185a2f1c6f90bc5)) (q (w 0x1be430e46178df2 0x179637685e48c3b 0x19ba30cc6ed0c31 0x1b4c355466f8dda) (w 0x1a1636986848ce3 0x186a002c6d30009 0x1b4c194461b8da6 0x19e634c86788653)))) (q (q (q (w 0x17aa345c6990d15 0x1a6433945eb8d32 0x190632d86408ce7 0x4a2f6c65b0bd9) (w 0x584009415382a6 0x5660ac801282c3 0x4a0aac1550025 0x57c009415782ae)) (q (w 0x196e3b5801282bf 0x4a34cc79f0025 0x1e9400946a58f52 0x4e3d680128d53) (w 0x5ba005c00b02dd 0x440b7400f801e 0x5be19083ce8023 0x11e21e7c32108ed))) (q (q (w 0x12140b744778642 0xf3e24283ce82df 0x120a23bc48508ed 0x124c4854479891a) (w 0x1aae23288928907 0x8f20c3c491030d 0x9f446546d38312 0x1b6600d818c84fb)) (q (w 0x1bb6007800b02ad 0x14ea37bc2e10629 0x12dc47946f98736 0x224432e46ff896a) (w 0x1c3e452852c8e17 0x1dae2ac83f50abd 0x14d429e81e712c9 0x2ec05a85ec8f3f)))))) (q (q (q (q (q (w 0xbbc2f747a58242 0x1eb62bd89fa8f53 0x224e17185f3062d 0xc62485c9cf062d) (w 0x21ec2d049698e16 0x7e425789cf8632 0x12aa50bc53b0a6a 0x86c4d54a1982e2)) (q (w 0x13f40fc890a9357 0x242e26185350a7a 0x106a387c4ff0e1d 0x184c08e4a1b8696) (w 0x199c18a4a1d915e 0x28863858314943f 0x148a511c21b0a99 0x289e27d8a2583c6))) (q (q (w 0x1afa514c0a30831 0x19cc36746bf8ce6 0x12f2367c1db0a12 0x23ca515c6170d7a) (w 0x27e2283c5070a0a 0x17cc2974a2d8986 0xec438145f38632 0x28be0cd84bc8e07)) (q (w 0x115e22b84590669 0xc52518c5ef0da1 0x13fc2db4a338286 0x14263668508946b) (w 0xd1451bc4c50949 0x28ee1a284a49473 0x14d251ec47d1471 0x14da51fc36306be)))) (q (q (q (w 0x1ab2520c53b06d2 0xd2c45a4a438d16 0x291623e8a02916b 0x155a523c47d09e1) (w 0x1062524c57f07aa 0xd142554a4b819a 0x293e2c08558949b 0xf42528c3370949)) (q (w 0x294e203840b00fe 0x28be2cd8a2f0b3d 0xc7a52ac26d0451 0x295e2a585490106) (w 0x143c52cc37b09e1 0x286e0688a1a94b7 0x14d252ec5ef0d81 0x23842364a5f8b7e))) (q (q (w 0xa242554a61862a 0x298e1a284c5136e 0x265251ac5631469 0x3344d74a658206) (w 0x29a601981ae94cf 0x29ae2568363094d 0x10624f7c9ef08d9 0xd1c20c4a6d8696)) (q (w 0x29c651f841294df 0x29ce1b3836b11a1 0xc62538c50d14e2 0x2640494a758cba) (w 0x29e6171886e94ef 0xc4a53dc5970b75 0x15b428382a3041e 0x29f62de85bb0ade))))) (q (q (q (q (w 0xcd253fc28d0629 0x2892540c453089e 0x289627884fb0736 0x16ec14685610b51) (w 0x1a743338917062a 0x242c1d5846f0d4e 0x17d4457469d8986 0x242e35f84be8beb)) (q (w 0x129c25280290315 0xd1421b84189507 0xa3420e85aa950b 0x2a0a543c315112e) (w 0x129c4f885af04fe 0x143c1e185349513 0xf3405a840c9517 0x2a362668334879b))) (q (q (w 0x2a3e21b84330669 0x11aa51dc4c91475 0xd844fc4a91883e 0x10f419a4a93894a) (w 0xff44ce4a95887e 0x219a54bc4c313f6 0x2672433c3f7072a 0xcd24cec32d099a)) (q (w 0xb8c18a4a998a26 0x2a7617183169537 0x2a7e146821b0515 0x2a862c382ad0b51) (w 0xe9a4e5c37b1395 0x1b8c2a44aa3867a 0xab42d54aa58e12 0x2aa615885ae954f)))) (q (q (q (w 0x133c29b81a50b5d 0xcc0754aab8a1a 0x2abe0ee8218955b 0x13ca449c8930a5d) (w 0x1b8c3844ab188e6 0x2a9e2be8aa69567 0x2a0a4afc95f0b75 0xf8c2af4ab593e2)) (q (w 0x2a2623e8a88956f 0x1a7255cc2150a7d 0x2ac08e469d85c6 0x2af61ca83349577) (w 0x2a3a55fc2b30b55 0x1c342034ac188a2 0x2b0e02c806c8e1b 0x28ea562c51b0b8d))) (q (q (w 0x19b42f34ac788fa 0x2b2e28783349593 0x268a566c1e30391 0x152a4d1c32d0b0a) (w 0x1102567c56b043e 0x24a568ca7307ee 0x158c2dd409b8136 0x1bc6378846c95a7)) (q (w 0x82e105820f0bdd 0x83e25b81770939 0x8aa56ac0bd0241 0xcdc24d4ad7848e) (w 0x19cc374857295b3 0x1ba61c9899a8ae7 0x2b6e12983ed0ae5 0x16da56ec57b0aad)))))))) (q (q (q (q (q (q (q (w 0x2a2256dc5bd15b6 0xf642ab4a898986 0x2b86539899a95bf 0x14f2571c8730d4d) (w 0xcc42204ae5834a 0x13f429c4ae78656 0x2ba61b584408a73 0x8a2575c2570479)) (q (w 0x6f42744aed8c7a 0x2bbe0c484aa837b 0x227e252836b113d 0x1b92502ca0508e1) (w 0xadc2d746e58d2a 0x6740c54af18996 0x132c15885a895e7 0x1684293831895eb))) (q (q (w 0x237c43c865d08e2 0x2bde45787091122 0x169a57cc5870b55 0x17dc1654afb90ce) (w 0xcd41cd853495fb 0x2c061fc858e95ff 0x2c0e2b7856d0a0d 0x2c16012808b02a5)) (q (w 0x75c1c683ef049d 0x43e088810f032e 0x23da127c1370ed9 0xa943e4438d85e2) (w 0x2c1e17485bc87df 0x298621882a514c1 0x2c2607b80f90bd9 0x2c2e14f82ed0629)))) (q (q (q (w 0xbb418a82510b75 0x7ec0ff85e684a3 0xb7414e8314961b 0x24be1e1892e961f) (w 0x2c460fd81ff02b5 0x1efc008800f0f15 0x2c5615185ee9627 0x2c4a579c02115e5)) (q (w 0xfc42ab4b138016 0x2c6623e8b1787f2 0x22ba589c7bf1625 0x12c44e74b1b8bba) (w 0xec43dc49cf840a 0x291c23e8a26963b 0x2c7e1b58334944f 0x2c8623e8b191526))) (q (q (w 0x2c8e3c588bf156d 0x2c9611a857d0ab1 0x902593c1e50a75 0x18dc0fa4b2984b6) (w 0x194632883168c6f 0x2af2595c08902ad 0x8f255ec44b07e6 0x157c2ab8b2d84b6)) (q (w 0x10541b0834e965f 0xf742af4b318836 0x155c12d855e9667 0x7444b34b3587ba) (w 0x2cd411e855e966f 0x26e44cd4b3987ba 0x12b40d1818a9677 0xe6c2914b3d894a))))) (q (q (q (q (w 0x13ec56684f0967f 0x10544db8b3a959b 0x2d0e22a87569683 0xd1419a4b4585c2) (w 0x2d260b889bc968f 0x2d2e0be817512cd 0x20ea5a6c4750a91 0x1b842a64b4f9292)) (q (w 0x2d4e48681f096a3 0x259a50ac2051429 0x1062190c321090a 0x13e24b3c36b06c6) (w 0x12b25aac37b0736 0x2cea010c0210046 0x2cee20d8415068a 0xf925abc3450831))) (q (q (w 0x130c25343e587e6 0x271e1d589c696b3 0x87610e82e5058d 0x169a565c94b1595) (w 0x133429a4b5b8d8a 0x13cc28a86ec96bb 0x232c12a848f05aa 0x2d7e2d589b50b4e)) (q (w 0x156416a844509f5 0x16a25b0c5790aae 0x8f4465816d163e 0x2445af8b61163f) (w 0x2d7e2bc85590aae 0x95c27c82d30479 0xb4e28985c70726 0x1bb428a82fd0b8d)))) (q (q (q (w 0x169c4658255091e 0x2d7a27cc5ab136a 0x24416984f9162e 0xb4e2bc85590aae) (w 0x58c0d2853d0a45 0x22841b585a90572 0x13ec2488a95066a 0x2c7c16a8b2509e6)) (q (w 0x15642ab809105a6 0x103c1a644f9962e 0x13540e48007167a 0x5a40b2832b0a1e) (w 0x2445aa82d5047a 0xb5446585a914b2 0x155c04884f916aa 0xed4297440f8ab2))) (q (q (w 0x228605e840889f3 0x29663b881350e31 0x1f443ba80f50ea9 0x1e0407a8760963f) (w 0x14442794b5f8fba 0x70c5aa89ea96c3 0x16ac12a86ed1196 0x103c2d3848f136a)) (q (w 0x27ae2ac85570122 0x1dd433dc33d0cf5 0x2d8e3bb87810efa 0x49403b813714b1) (w 0x1f1456a882096cb 0x198c435894d0a56 0x24225b3c3190cba 0x8143e28821017a)))))) (q (q (q (q (q (w 0x23f414689ad16ce 0x19ec3f44b6596ca 0x2d943f987ef0fce 0xdcc2ac821b16c6) (w 0xdbc1b483dd09fa 0x7ac0f389eb0992 0x12bc16984fb09e6 0x1bb446581c316c2)) (q (w 0x123c4da85ab04aa 0x155c048840f0b4e 0xf742ab440f8ab2 0x27ae1d883a48cf7) (w 0x1f9a5b1c33d0751 0x14ac1d88b65840a 0x262430f4b678a52 0x1a925b4c2e31313))) (q (q (w 0x2dae41b800f0016 0x1f5c007800b0f1d 0x2dbe3bd800e96db 0x196a5b8c77b0015) (w 0x2db25b7cb7116de 0x445b74b6d8022 0xff42c64b6f8ef6 0x1e4a5b8c5c70b1b)) (q (w 0x1fb4005800f0022 0x25961cb896496e7 0x167a5bac5370a7a 0x29ac1a646f18de2) (w 0x2de623e84ac96ef 0x2dee3f7833d0fd1 0x2dc25bec47d094d 0x12725bfc2fd0a2a)))) (q (q (q (w 0x14542794b818d62 0xecc1df88109707 0x1d94218872a970b 0x135e4b384d6970f) (w 0x5ba5c4c50d0a6d 0x2cc20b7c5ef0d5e 0x26e41c14b8b87c2 0x263440943838896)) (q (w 0x2e362bc85c6931b 0x1f025c7c33d0f71 0xe6c28f4b9188ea 0xcbc24789f88a3f) (w 0x2e5627f877e9727 0x2dba28fc51f0b8d 0xdac4fe4b9783c6 0x16ba5ccc5a90b56))) (q (q (w 0x163c1fc832d13fa 0x17342db4b999732 0xcb419883c69737 0x2e760d28536878f) (w 0x14aa5cfc3b108dd 0x2e8e1028ba18962 0x129c252835f1285 0x85c5b74ba589a2)) (q (w 0xd40724ba7842a 0x91c03e8a549753 0x2eae261853694ab 0x17d2593c51b164d) (w 0x1d2c09e87710bba 0x1c4c4ad83ab08aa 0x4f63bd88a3078a 0x2eb62c382f90b8d))))) (q (q (q (q (w 0x14f45d7c4cd1145 0x14c457d4bb18ef6 0x17744f345318ef6 0x2b8c23649e792b6) (w 0x1cb43b885dd0286 0x16a420e8a95051a 0x161c3bd895b0b4e 0x2ec40fc85331767)) (q (w 0x161c5d6839b0a62 0x16bc2df8b9c8a63 0x2b92299c4cf136a 0x2e763bd8867099e) (w 0x219c5ce8a5f0b51 0x14ce267877b0a66 0x2dba52fcab30a95 0x14c629885338a66))) (q (q (w 0x1df4111893b14bd 0x67c15884a70eda 0x133c55585af08f2 0x1dbc2bc87830ac2) (w 0x26d44ad88e50a62 0x24ee2c385a68a63 0x297e266877b1145 0x24ea559c50d0b8d)) (q (w 0x14c62988b6f14be 0x146429e81f91765 0x219c29a877b10ce 0x297c29885330ef6) (w 0x14ce1e283348a63 0x7ca439c1f910e5 0xc4c32e893b910a 0x6e42714a5f8372)))) (q (q (q (w 0xdac1b08880973b 0x8f40068acc9763 0x275c5b78bb3830a 0x11f42ab855f0afa) (w 0x131c5d984a6976b 0x289c0f189d716de 0x2ece23e8a4709f6 0x72259dcb3b0699)) (q (w 0xd8c59d4bb780a2 0x2245db81631506 0x240488239011a 0xcd25dcc47d0ef6) (w 0x196c1a4837b1366 0x14423e877b1772 0xf8432d42d585aa 0xf8c32d43e18696))) (q (q (w 0x157c3b58a110692 0x11f43bd805105aa 0xf8c1c0865a85ab 0x2eee47481f49773) (w 0x2ef62ab85bf1405 0x1dec19683491772 0x2efe23e82d509e6 0x2404680891675)) (q (w 0x58c5b084d89677 0x196c1a5818713f2 0x155c2c1857f1676 0x1dac279838107b2) (w 0xb545aa8bbf066a 0x2eca16ac47d0ef6 0xf5452485570b06 0x2cee23e83310ed6))))))) (q (q (q (q (q (q (w 0xf8459d8a991405 0x291c23e877b0696 0x15fc0c34a9985aa 0xcc41ec85570b06) (w 0x1b5449183a6830f 0x1c438983b50a52 0x1e0426c85d30352 0xcd452d839f072e)) (q (w 0x12bc010801d030e 0x1dec47e89f9069a 0x13f43c28775066e 0xb5427d8a4703c6) (w 0x13454c401d88fa 0xb5427d801d132a 0xecc1d3401d88fa 0xe7e0388713030f))) (q (q (w 0x16043c385cb0b91 0x2dbc54182310ab2 0x23e4340839f033a 0x25e402281f70c6a) (w 0x78c3c28775066e 0xb5427d81b1148e 0x23f41b2836306be 0x745358171068a)) (q (w 0xf8c5de43b588fa 0xcb41a483b50cb6 0x1dec16a8a47003a 0x27c45b7401d88fa) (w 0x291c27d81e305ab 0x11f41b083491772 0x2e5a1dac01d0afa 0x27e45aa8a470996)))) (q (q (q (w 0xf841da83351422 0x15f42bd847d0ef6 0xa45da43b5803a 0x78c5b784cb094e) (w 0xf8600e847d148e 0x2a0c01482390cb5 0xdec1f04529894e 0x15ec3bd833516aa)) (q (w 0xf8623e801d0afa 0xb5423e81630a51 0x157c1f083610992 0x7423e857d076a) (w 0x1564118840e85ab 0x28421f0c47d076b 0x9ec2d58acd1632 0x155c2ac8091047a))) (q (q (w 0x8dc207452988fa 0x196c1a483e10a52 0xb542ab85590122 0xb5600e847d0ef6) (w 0x2dbc28a88cd1241 0xb4c2ac823113e6 0x27321f0c47d0af2 0x2dbc23e82d5038a)) (q (w 0x11f400e823113e6 0xd842648ab48a53 0x8f44eb8b55066a 0x11f43bd857b0afa) (w 0x7416a800d000e 0x11f4294840f0a52 0x23a40fb4529803a 0x25440ce81a1073e))))) (q (q (q (q (w 0x6c40f1804516de 0x13ea1cfc1710eea 0x157c16a80071772 0xe7a31ac47d0a52) (w 0x291c4bc833712b6 0x2dbc26584a700a2 0xf8416a8635038a 0x7429485590afa)) (q (w 0x252c4f8439f88fa 0x6741cf850f066a 0x291c5b784cb094e 0x15f431a8051038a) (w 0xb5429485590ed6 0x7623e877b003a 0xb5628784c50669 0xb5426c832b144d))) (q (q (w 0x1dac2be839f8b02 0x2cf45b782310ab2 0x1c02881c5148e 0x11f425681a30ef6) (w 0x7220e2c01d1102 0x8d40e44529964a 0x160c1cf46358ab2 0x13b45b785290c6a)) (q (w 0x12b40d1877b03c6 0x71400e888108fa 0x13b618381c8873f 0x8b431d8b0d03e1) (w 0x193413b827300fa 0xa5c2ce86f5121a 0xaf43bc87690ee2 0x220425785410392)))) (q (q (q (w 0x158412281b102e2 0x1db43c287870b96 0x14a431a858109da 0x7425681c502d2) (w 0x1b4c32d44ed88fa 0x284231ac0910a53 0x15643b585910992 0x291c0e2877b0c6a)) (q (w 0x2dbc2d981c3073e 0x11f425681a309da 0x2cf231ac01d1102 0x12b429480090472) (w 0x70c0e28ab70a53 0x12b40d184ed16de 0x1b4e00e888108fa 0x1dd2466c13d0a75))) (q (q (w 0x7c444286d509f2 0x840388713040e 0x174c1b4836f0cb6 0x23343c084d90da6) (w 0x18d43c385790f0a 0x70c29485590abe 0x13b45b781dd03c2 0x12bc0d881c5073e)) (q (w 0x11f425681a302e2 0x15d20e2c01d1102 0x7f42f7842b0dd6 0x14ac46185a10b3a) (w 0x1924321894d0dde 0x3a4396829b04e6 0x1de43b48b3d004a 0x1db42e984ad02e2)))))) (q (q (q (q (q (w 0x86c118825504b2 0xdbc12285810ab2 0x1e0426c889f16de 0xf8428685150f0a) (w 0x12bc2a0877b0b66 0x7444084ad0346 0x11f40e284f309fa 0x1c4c10386f283c3)) (q (w 0x14a44bc81fd80e2 0x12b40b88881095e 0x71427984fd003a 0x840fe420788fa) (w 0x15641038237167a 0xcb41b4836f0b22 0x68c0b884af09b2 0x13f400e8881095a))) (q (q (w 0x5a43c387810b9a 0x2d5429181eb03ce 0x11f40e284f303c2 0xcd42bd8ade8043) (w 0x22043bd80210992 0x11f40e28b55003a 0x2dbc2c18ade8043 0x1dec0108b6105aa)) (q (w 0x7444084ad0346 0x7623e81c509e6 0x1e12010c2890831 0xa544b441c58b5e) (w 0x17220f0c1430bba 0x1cf20f5c4751136 0x10c439641fd8862 0x154c0488242840f)))) (q (q (q (w 0xd8c4f0423784b6 0x3343bb425b8826 0x2241428b2c8513 0x2c5c1ea84150aae) (w 0x743c142858ed6 0x16a41fc8aca873f 0x2dd21f0c5af16ea 0x49c55d442b899e)) (q (w 0x104c1b185ae89db 0xc6c19c890a89f3 0x5143894529890e 0x22443774583826e) (w 0xdec27b46359116 0x2c743e246d38a1e 0x226e04e80ec8de7 0x227e170813f11dd))) (q (q (w 0x230e54a82b51135 0x2962466c48f13f9 0x108c0fe45838b06 0x23a62e88a9c83fb) (w 0x1bb2477c5cd132d 0x172c56946ed8022 0x242e2e6899091fb 0x2a42450c4651141)) (q (w 0xcbc4ce495188ba 0xf3623283cc9323 0x2b524cbc5cb1615 0x118458d499d88ca) (w 0xc860a88320939b 0x2dfa4ebc5d9173d 0x124416a49fd82d2 0x28462e98ba285ab))))) (q (q (q (q (w 0x13e2519c5dd1465 0x24fc50144f9886e 0x268e19989a2927f 0xe322b9c48b0ae5) (w 0x5ac22b438d827e 0x10ae0b1842a9407 0x18d2294c33d0a51 0x5b446146358ba6)) (q (w 0x26ee2e589ba9187 0x257a381c5d90e05 0x1734449495f8ba2 0x141e24485069127) (w 0x94252cc5d514c1 0x122458142518ba2 0x2a462ec8b6694c3 0x1bfa54cc14b1695))) (q (q (w 0x175450246ff890e 0x1e9623287a4940b 0x2a8a50bc5d7142d 0x173c4a84a9d88ce) (w 0x27ae22f89ea92a3 0x28d24ebc45f13ad 0x176c50a4a358ba6 0x1c0e22f8702942b)) (q (w 0x29e252cc14314b1 0x17445b44a798ba2 0x273e2ed89ce956b 0x21ba34ec5dd0d39) (w 0xcf40c34abb85c2 0x1f5c5b6418788ba 0x1dac2c8855888bb 0x1c004810a8ed7)))) (q (q (q (w 0x257e178895e8217 0x27de440847d13ed 0x1272565c1db11e5 0xecc3944ad388ea) (w 0xcf424f4ad5902e 0x123c248853695bf 0x2c2e19e87749607 0x2c6e2538a6b09b1)) (q (w 0x1dd258ec3b1074d 0x12c442e4b2d8762 0x2edc2784b3b9092 0x7225b3c4f31697) (w 0x2484523805103ba 0x12fe52e84be96d3 0x148e2798b550a45 0x216642284b110b1))) (q (q (w 0x2db642084b1109d 0x2c00780110025 0x2ddc2564b759076 0x208c2b1882696ef) (w 0xa26144872c96ff 0x5625cbc58d1589 0x1234005800f0022 0x2e8e0088152973f)) (q (w 0x19621fac3f50b1d 0x158c3e446598c36 0x2ed6258859c9767 0x17b24f2c3dd13c9) (w 0x302078c0f301e2 0x282a5dbc5e30c02 0x27fc2d54bb98702 0x15602a8112977b))))))))) (q (q (q (q (q (q (q (q (w 0x266a105c20b0ce9 0x2efe20a841b06c2 0x2f062c283f70b55 0x2f0e1b483670b5d) (w 0x1cb2372c6e50a99 0x1bf447e4bc5819a 0x743bf46fd8b96 0x2c042d7401d8f06)) (q (w 0x2e7a5e4c5a9178f 0x26525e5c2ad0562 0x552026c04d00a2 0x1e5a5e6c0110016) (w 0x202c008800f0016 0x20340bd87b8979f 0x7c42f08b9c97a3 0x2f4e2618a828bc3))) (q (q (w 0x13025eac5790b51 0x26141394bd78d7e 0x88c23a817b173a 0xe241f586be930b) (w 0x152c1ab81990982 0x127425084e90a9e 0x11d40dc898503e2 0x192436386b511f2)) (q (w 0x88c13986450dc2 0x2ac39e464582f6 0x17542fa46bf817a 0x2f662ea8898930b) (w 0x1cd43b780ad0fa5 0x1ccc05687ba97b7 0x2ac3a046bf8d7e 0x2c34c4bdd82f6)))) (q (q (q (w 0x1a66415800f0022 0x187a415c01116d5 0x5ec4234b5396a6 0xf745a04b6b8f92) (w 0xd8c1b588f497bf 0xd7c1b388f497c3 0x23d4251825a86cf 0x2f8419a86e91366)) (q (w 0x1ba61ee89b9132a 0x9da5f1c88f13ad 0x3d42764be5817a 0x12742b089aa97cf) (w 0x17c4359859d1182 0x8d452749ab90f2 0x2e0e0e18b8297d3 0xc525f5c205062d))) (q (q (w 0x12f25f6c295025e 0x80c43b4bef86ba 0x263c42f87f297e3 0x2fce14b896890bf) (w 0x2fd615a82b7179d 0x199c22b88e9104d 0x11bc44f86a70eae 0x22425fbc5dd1036)) (q (w 0xec44034bf992b6 0x2ff632688c097f7 0x1ea25ffc1370eed 0x10b44e947a985da) (w 0x158c2b7816e93a7 0xb7c16e8b1482df 0x2c561028317115a 0x300614c82910bdd))))) (q (q (q (q (w 0x462601c0fd11b5 0x24340f94c0580ae 0x6e4604c61f180f 0x303636384e29817) (w 0x2a0a4c0c981063d 0x29ec44b4c0f833a 0x197418a88910df6 0x3e42ef4c119122)) (q (w 0x305626185a89827 0x187a284c6190a11 0x4dc5104afd95fa 0x256c55a4c1788c2) (w 0x27741368a1c956b 0x306e05c85de9833 0x47a60ec0351501 0x3d416486550c26))) (q (q (w 0x1e6a230c46105d2 0x2e2232ac3010606 0x290422b4c1f898e 0x26406b4c218a36) (w 0x82e1db820a9847 0x228a612c4270ce9 0x30a62e28c279482 0x15da615c5dd10dd)) (q (w 0x3d4164457787d6 0x30be2df85a6985b 0x3e42ef80b90241 0x3064586861301ee) (w 0x4dc60b886f139a 0x30c61d58a129833 0x306660c828f182d 0x3062619c20514f1)))) (q (q (q (w 0x1e6440c87fd12b6 0x1fa417185d10f76 0x30d63e98777104e 0x2a1e30f8667150d) (w 0x127425083570981 0x252c1cd8334986f 0x21e44b54c398a76 0xa640b9827292d7)) (q (w 0x304e07b8c129877 0x5e40b98c3d8bce 0xb1c10e81f705ce 0x187c2fb890d13be) (w 0xb9e0598c1a843b 0x1abc3608477186d 0x26260dc89888d5f 0x1ff43bb85dd1831))) (q (q (w 0x1fa44ad87991032 0xcd260cc7d30f76 0x15dc2a74c1b8a32 0x11f416945778a96) (w 0x310610288b6987f 0x1f4c3f48b451831 0x3d43bb4c19986a 0x26f44c54c358eae)) (q (w 0xf3c2b3854a9887 0x2602356c6ad02b6 0x24340fb498187d6 0x7d2623c61f188b) (w 0x65c0fa4c4982f6 0x3136286853a9897 0x30e2627c6bf0eed 0x22c40f94c3987ee)))))) (q (q (q (q (q (w 0x305e2ee8c1698a3 0x256c17185dd1821 0x1f4c4128777026e 0xac43cd4c11904e) (w 0x79c27b4c53855a 0x14745464c5583ba 0x14ca28ec53b0a7a 0x2a3628e85338786)) (q (w 0x315e33288df13ad 0x1e6a62cc1b9058d 0x2b5a62dc217042a 0x2b5e16582c70102) (w 0x1bec2ee89ff150d 0xb8c2ee895b1122 0x1fa460887d3104e 0x29e64ad8a7893ff))) (q (q (w 0x27fe3f48bff13fd 0x2a1e130825d0b8d 0x206c310894b1145 0x2f541b584569823) (w 0x7e44b44c5d8c42 0x2e224b4c28d0bba 0x143440d89690e0a 0x1e6c0f28b968e0b)) (q (w 0x2a1c0d28b6912d3 0x14343828c270a1a 0x1c2c45647059036 0x256c14687051042) (w 0xd407447058bba 0x272445180a318bf 0x1d5c39e865d10d6 0x98c3bb8a59062e)))) (q (q (q (w 0x16042e382db0caa 0x5942ee87d31036 0x12045a5897e84c7 0x251410c81f904c6) (w 0x256c40d816502d2 0x14343f48705104a 0x2d0a131c9ff15a2 0x6a446883ab113e)) (q (w 0x17744ad87d30f36 0x16060fc89ff0fd2 0x1d5c40383b3113d 0x160410a871d08aa) (w 0x17744ad87d303f2 0x206c61389ff0fd2 0x98e13189ff0a1a 0x11f42c0c231149d))) (q (q (w 0x1c1640d88a28cab 0x1c1444fc3c51315 0x5a4613850d0432 0x27fc286881b02ca) (w 0x206c5b48c26949f 0x26f45fb4a598a1a 0x131c0ce88d10756 0x25a40fc895b0fa6)) (q (w 0x98c5278c2714b2 0x1fa44ff881b0a1a 0x238e5fd88e284c7 0x25a617084570ead) (w 0x2c541db83bb1849 0x197434d88bd08da 0x98c41082051122 0x1f4c3cc88190ffa))))) (q (q (q (q (w 0x20943f485dd12b6 0x293e2ee8c0a84c7 0x2b5c18a4a598fa6 0x16841f6857495a3) (w 0xeac4c245758b3a 0x1bac2ba84af0a7a 0x2b4416e830b0bde 0x63c52c81f903f6)) (q (w 0x9a43cc88190f36 0x19740dc85b31832 0x187c2fb88910dde 0x29662a087d30bba) (w 0x146c4a281f9116d 0x187c486881b02c6 0x160452c4b158fa6 0x28c428545819832))) (q (q (w 0xb7c16e82a31463 0x224432e886f0632 0xf9c19d866e94b3 0xcd4366849b100e) (w 0x1c7428584af0786 0x7ec29b853b1482 0xe2452c81f90406 0x11d45ce84e909fa)) (q (w 0x149458a85811046 0x1e6440d88190ffa 0x20740dc88250b66 0x1c2435989d91306) (w 0xcee2ee87d312b6 0xcec41082051815 0x1f4c2ee895b08fe 0xe24285433b903e)))) (q (q (q (w 0x260c5ce84e90b03 0x17744ad8c088cdf 0x29fa366c7d30372 0xbc36481af0cce) (w 0x26f41a68473173a 0x14f425384ab09fa 0xbe26381850a6e 0x1b2626283c50a79)) (q (w 0xb2c22b8c350fa5 0x1b243e981b91036 0x1b2430f85f712d2 0x1b340fc82030e3a) (w 0x207c2ee895b1036 0x293a19dc33b0fa6 0x207c19d8821040a 0x256c3f487d304c6))) (q (q (w 0x794626426393fe 0x18842378c530756 0x23dc332841d11be 0x30645c682db062e) (w 0x308219dc50d0bba 0xb840e4875703ba 0x25fc278886f00a2 0x1f4c40d833b0902)) (q (w 0x309a028c50d0bba 0x206c286805103f2 0x31745628c5280a3 0x28c20e4c81b0af2) (w 0x13a40f8838902ea 0x17244c188f9173a 0x724411847513b2 0xb7c17082dd0eae))))))) (q (q (q (q (q (q (w 0x1e6440c886f05b6 0x6e429285b31832 0xa34467433b8fa6 0x1f4c48f8c110436) (w 0xe24368850a8d9b 0x233e5ce84e90bde 0x27644c489830442 0x2064366882308ea)) (q (w 0x6e429285b30f32 0x7ec0ff81f90fa6 0x19bc4ec46cd8676 0x724368882308ea) (w 0xb8416e87570bde 0x7fc0fd86cd05b6 0x207c23f81b90676 0x1e6440c881d00a2))) (q (q (w 0x16cc2ee8c190fa6 0xa3457140518a4a 0x7e44518bc308de 0x206c4688b890756) (w 0x72602884c30bba 0x1c7428d802f0f35 0x21bc0fc82031756 0x30642618aa10fa6)) (q (w 0x1440e48b45103e 0xbe2ee895b0fa6 0xc5c028cbf90cb9 0xcee47c81f28393) (w 0x8142ee88e3062d 0x20844ad87d3168a 0x1fa44ff8263005e 0x98e1028c2a805f)))) (q (q (q (w 0x16ba337c89f08ad 0x1b3615984c9087e 0x11d44ec898309d1 0x1fa45ff802e90df) (w 0x238e3608c36805f 0x8e455b49698bde 0xf861f0853693ff 0x25ea527c2970e9d)) (q (w 0x223c2384a598406 0x29fe19b84aa911f 0x3ee2f2860501f5 0x2c44339838b0b79) (w 0x22c40fb4605851e 0x133c3e248b18242 0xe2c2db4ab79626 0x836106831895c7))) (q (q (w 0x13da17ac65905e9 0xbc43aa45178a2e 0x2c5619e896c8cb3 0x154e2a98555081d) (w 0x2d0e19a84d30b5d 0x2d160f481e51755 0xce421083af1229 0x145e0e185168673)) (q (w 0x235a5a5c6150ee1 0xec439148d78406 0xcd25b4cb850e36 0xfbc3994b8580b6) (w 0x264c39b43ef92ea 0x5c453f473392ea 0x1afc058872c9327 0x70c5b040b18806))))) (q (q (q (q (w 0x2fde056812094ff 0x16aa5e6c00f1799 0x302e2c38c09856a 0x14ba608c0bd0f89) (w 0x5ec31948a5914a 0x85410b86ec8c67 0x5ec19e81ea9843 0x20ae41b882a984b)) (q (w 0x1c52613c2030c59 0x27a2615c727052e 0x1a8c4eb49e9840a 0xbc442b46a393d2) (w 0x23844564c358ec2 0x109c3354c5393ae 0x318e2ee87e898c3 0x2eee0bd8bbb1545))) (q (q (w 0x319624584870b35 0x1e143b682971441 0x319e26185ae9443 0x16dc2dd838b0d9d) (w 0x23fe47f8be48d9f 0x1da601c1011805 0x10407d4c698756 0x27c4a5844098d7)) (q (w 0x31be04e80e298db 0x14f24bbc977109d 0xabc5564c71898e 0x30e30080c2955b) (w 0x2fca300c09d01cd 0x9e2639c5d7040a 0x15c03746318c62 0x70c28881ec98eb)))) (q (q (q (w 0x275c3e24c7780b2 0xad42be85aa98f3 0x2b7e0bd8ade98f7 0x2c3263ec33d0941) (w 0xbdc3cd4c7f8cda 0x293e52787649903 0x320e3dc82971029 0x3216589829716e9)) (q (w 0x321e21e809f01cd 0x3c00580110d51 0x322e09f87549913 0x2aee2ee813f1575) (w 0x2d0a36cc1a10db1 0x1fc5db49a39346 0x1d4a5a1c40b080e 0xdd42944bb7825a))) (q (q (w 0x32360ee8bcc8a53 0x254a647c17b15a5 0x21743b2878501ea 0x6e442549538fc2) (w 0x4b44e44c918fba 0x6c427e88aa9927 0x4dc09887369157 0x4dc0a1872c992b)) (q (w 0x32264198c88992f 0x205264cc33d1085 0x1f8264dc73b0862 0xab457c4c9d8862) (w 0x1d24218885c993f 0x327664e87349943 0x11bc64d83b110e1 0x1bb448f4ca388da)))))) (q (q (q (q (q (w 0x2c5c2698442994b 0x2d9a269cbd50c42 0x15545124b178a1a 0xec444c45558896) (w 0x32746498b86994f 0x254e4a9884e970f 0x324e42b89bb10a5 0x32a63f181b910a1)) (q (w 0x2152447c3b1111d 0x71c27d4c939926 0x3c0058ba29957 0x258e44889629747) (w 0x2cb43c04cad8962 0xa6014818c965b 0x1c1a452c4b11149 0xdec5124caf89fe))) (q (q (w 0x1cd421287d29963 0x32ce2b18634884b 0x2c2374c48f0dd1 0x118c55140b184d2) (w 0x2d8e2318b629547 0x22b265ac4671281 0x117c4e948ad8bb6 0x2e862e98ba093a7)) (q (w 0x251263bc21518ed 0x121c25f49459606 0x2e5e0b48b96897f 0x14220b7c15102dd) (w 0x118c5fb45098912 0x1196232890697ef 0x2fc246bc13311ad 0x122451849078266)))) (q (q (q (w 0x221e2ea88869463 0x118222fc45f17c5 0x5ac28e4461825a 0x2a360b58a8c8a3b) (w 0x278a5f1c5dd18a5 0x119c30a49e38b9e 0x118e2318c2488cf 0x225a5ccc9491731)) (q (w 0x2c0c1f04bf18b9e 0x29f62ed8a7c87c3 0x31da4e9c5d513a5 0x122c0b74c2585f6) (w 0x27a62ed89e882df 0x2fca52cc5d714b1 0x17343874bf38bae 0x30e65818c388e1f))) (q (q (w 0x1a8a546c2151519 0x4fc4f146a38bb6 0x314e52d8cb093c7 0x2f32302c5d10c09) (w 0x5b445141e383c6 0x32de585877c98ef 0x32e64b189bb1675 0x2dda0f4c1e90a45)) (q (w 0x2c007801102a6 0x32ee04583828017 0x2bb23e9c4230fa5 0x32e442c4aed800a) (w 0x209a649cc9312c6 0xcdc5144cb98846 0x2e6e2838b9a9453 0x60265ec2e91859))))) (q (q (q (q (w 0x185c11586250006 0x108c5ba4003829e 0x108c41046178f36 0x1f4c3f04cbf90aa) (w 0x1f6465987de8fa7 0x148a660c7e30fba 0x33c48e4cc382aa 0x331e1d88aa2998b)) (q (w 0x325e64a8c970ee1 0x33263fc8cb30fe9 0x45603a811500e1 0x33263f78cc90fe5) (w 0x29f2665cc97112d 0xb8c448865d0df6 0x1cfc39787390e6e 0x10b464e8ca110e2))) (q (q (w 0x1cbe1838ccb0862 0x23ca39ccb7b0fcd 0x32cc3c3473f900a 0x29f609b877d0f06) (w 0x225c5bdc1370f01 0x1cfe3d7873e9967 0x1e743ff87a90ce9 0x2cec25d85050dfa)) (q (w 0x14b424388590962 0x11a623482050a5e 0x56c31a85650ce5 0x216c1db83bb05be) (w 0x98c3d788051092 0x32cc53e8c3317b2 0x324c63282a3053e 0x22443778cc11992)))) (q (q (q (w 0x5c454f4505860e 0x24e42b1854d0b3a 0x1fbc3fc87f50962 0x1f3c3c685068fff) (w 0x12240ed873f05c6 0xa7c45e852b076e 0x22b413185990546 0x109c44886d50cba)) (q (w 0x1ffc2348205085a 0x1b8444886ef0daa 0x109c38486b313b2 0xb8c47e4469885a) (w 0x215c3ee88530a0f 0xcdc1e484690fe6 0xbc0668419082a 0x1bec282841d0846))) (q (q (w 0x11a6183872f1122 0x158c18a82e30fbd 0x1c0c3f345058b2e 0x14bc1dd8a608e7f) (w 0x218c43286351742 0x1acc44886d50962 0xa8c1d888170e12 0x224436a8cad0a5e)) (q (w 0x225c09b877d0962 0x1fca39fc73f040a 0xba39fc73f1966 0x1cfc20e842314ce) (w 0x11a6397830708d2 0x1f9a397c3b10fcd 0x21ac090473f994e 0x1f3e10283b1117a)))))))) (q (q (q (q (q (q (q (w 0x273c152872d0e76 0x1f3c40647ff8146 0x326a3ffc7ff0efa 0x28c218872d0f9e) (w 0x42408386a88f9f 0x10c444787e6900b 0x216605187370ee2 0x28c42c87cf0ffd)) (q (w 0x112c1e489ee8f9f 0xbc21188968fff 0x1f3e18387cf019a 0xa8c14f84891595) (w 0x28441db886310ca 0x1b5445e86b3115a 0x224438482630cba 0x22f242cc4b1040a))) (q (q (w 0x2c72431c2051122 0xcdc45787e70d02 0x1074211802f0832 0x10b442c473f8e7e) (w 0x218a42cc897084e 0x1cfc42c880d0762 0x1d4a39fc3070f9e 0x1f3e3b8812d08aa)) (q (w 0x1df43ba83b11149 0x1cfc3e78205026e 0x33448e473f88d2 0x108c218802f0e6e) (w 0x51c07147cf883a 0x105401748598132 0x1dc2431c41d0846 0x2d7c08f4865976e)))) (q (q (q (w 0x22bc309878108aa 0x2dec39f830708d2 0x1cb2234c73f0fe6 0x1cfe05180cd170e) (w 0x22bc309888f88aa 0x28c50e828891fb 0x273e0a381188513 0x219409f81370e95)) (q (w 0x27be09b865a90cb 0x9640928c0510c9 0x1dd2508c24304ae 0x1df2530c7e7026e) (w 0x1e4a533c7ef026e 0xe407149ef93de 0x3fc4f7403981ce 0xd40374a7d8206))) (q (q (w 0x30cc42e4a9f828e 0x2c7622a87649597 0x1fdc42a82051576 0x1f8442a8acb0fc2) (w 0x2aee23487f7060e 0x1e12565c0cf17bd 0x1fdc55d8b87826e 0x1c2c4aa446988d2)) (q (w 0x1fd40f587f08e17 0xa8c1064abb8fde 0x25fc0ef8b96841b 0x25fc3b541df962e) (w 0x5640aa816102ae 0x1dae17186fc82c3 0x19741718a7b0629 0x14e25d0c8910df6))))) (q (q (q (q (w 0x13f42db4539895e 0x11d43f8838109e2 0x33443183c9154a 0x1f3c01787370f26) (w 0x120444b84230862 0x224437d87f90ac6 0x1f6a5dbc7ef0fea 0xb8c3ec87df169a)) (q (w 0x2b625a6c5050b76 0x33455284190b2a 0x216c428874908ea 0x112c1e48b4d1092) (w 0x224437d865d083a 0x2b6638486e30d66 0x2d325d0cba10fbd 0x1b8c44886fb0cba))) (q (q (w 0x261c4284b4d8e12 0x261e424885b1952 0x33437e82e31939 0x2e845a683c910c6) (w 0x260c56c8373130e 0x108c017843113b2 0x3341c08730930f 0x331421888630896)) (q (w 0x1cc620e8423005e 0x1bec32e85050b6d 0x1d2454f8ad48a0b 0xcd42fa83ab0a0a) (w 0x11424884fd08b6 0x2b3427d84f112f2 0x1164488a5b0862 0x1e3c478876b0d49)))) (q (q (q (w 0x14141c080448a0b 0x33144c3873107a6 0x225c20e8423005e 0x11a41838bb70902) (w 0x14161d98716808b 0x28fa3c7c9430319 0x10645ce834f09fa 0x1fd43f888fd08ea)) (q (w 0x27644c187ef0f9a 0x1074234848103be 0x225c2188423005e 0x218a1a7c307008a) (w 0x108c0178431111e 0x165c511828a90c7 0x259c4514597851a 0x24da447cb030a7a))) (q (q (w 0x7e418b83190b2e 0x1cfc1d5878f111e 0x218c1e484550bea 0x108c218802f069e) (w 0x197430986e3112e 0x11a444888af0e12 0x3a2022c045060e 0x24fa1a7c36106ca)) (q (w 0x1cc439f847f089e 0x184c01783dd082a 0x22bc20e84230862 0x165e0228307112e) (w 0x218a398c1f911d1 0x184c211802f07ba 0x165c18388af112e 0xdc1b84045808a)))))) (q (q (q (q (q (w 0x21cc353403789a2 0xa2422384148b2f 0x10742118431005e 0xc1c02280ef112e) (w 0x234047855e808b 0xa261fb89e0811f 0x160c5d3813716e5 0x218e21c8a808e7f)) (q (w 0x66c15382e50df9 0x1bbc2b189bb0b36 0x11543fc42a79122 0x2ec2f1864f054e) (w 0x108c39c840b079a 0x1e443f2803d005e 0x1f343fa87090d22 0xaac10a873e854f))) (q (q (w 0x63426b828b0a7a 0x218c20c8aad118e 0x1fb43b882a7019a 0x325c06c846904d2) (w 0xc1c5088865024a 0xa9e022858313de 0x128418885430b3d 0x101c5a1817d03ea)) (q (w 0x1dcc01e84231616 0x2e9a1e6c1370ed2 0x135c145853d0556 0x106455688c7031a) (w 0xf3401780cd10c6 0x1bbc34886b3121a 0x1e0c44887090c3e 0x284415381370ef6)))) (q (q (q (w 0x11a413489ef060e 0x3644328583024a 0x6360228a67192e 0x26ec1468c1d10b1) (w 0x1fd43e784550ff2 0x325c06285830fda 0x1140c6830710ca 0x1dbc3b58786831b)) (q (w 0x63409b878308aa 0x6360228865060e 0x11541c0847f127d 0x1ce420342a78896) (w 0xf3601787090d22 0xf3409b8b0b0e19 0xf241ee802f0846 0x299c432844f054e))) (q (q (w 0x8e40628a76854f 0xc1c15389ef07c6 0x1144328c97031a 0x116022886514fa) (w 0x6363bd81370fd9 0xa9e24784910a69 0x313a010c0210955 0x6c0c543cd8162)) (q (w 0x131425583711286 0x57e0af8cc28037 0x135e0a9815d1635 0x23d20afc15902bd) (w 0x26842ac4543968e 0x2522327c5ab136a 0x1c360b681670572 0x10aa39fc4c31525))))) (q (q (q (q (w 0x2f4c26184a7033a 0x1dce1af84128ed7 0x1c423bdc7330f69 0x1fc2388c1330256) (w 0x51438d47cf826e 0x1f3c3bf41458fce 0x1cdc09387708f9f 0x4bc39541278ea6)) (q (w 0x21ce4c981f48fdb 0x29ea447c57d13f5 0x276444b8c17122e 0x5ec623489192b6) (w 0x14445b748fd92b6 0x261e29e853b099e 0x1be24c9c28d1779 0xe4c62a86f9872a))) (q (q (w 0x28462678aa89343 0x155a13ec08904f9 0x1e02251c5a70946 0x4ac3f64a23972a) (w 0xd1e1a389b08fdb 0x29de04c80c701c9 0x179a53dc50d1481 0x3445374a7d853e)) (q (w 0x17642ee87f294df 0x8f4465889a953f 0x2b6664587e69553 0x1d2a459c8b30fe5) (w 0x49c3f6872d0272 0x4e632c8816824f 0x1c52305c60b17d5 0x1ed232cc72102f6)))) (q (q (q (w 0x281a3f6c7ef11fa 0x1172503c95b0766 0x3ea585c215042e 0x242a58dc0b30172) (w 0x4d4503460b8c16 0x26ae14b89aa940f 0x1df2144c3f30511 0x1f125a1c17b17ba)) (q (w 0x1f125a6c84302f6 0x4825cac84311fa 0x1c4a481c95b1206 0x26aa09dc74b0276) (w 0x4fc3b049ab82f6 0x2ede48d88a29743 0x14d25decb9f1949 0x1c4409d4bdd899e))) (q (q (w 0x1c464c688148277 0x472378c95b0de1 0x256c090411d92b6 0x101e4ad84068243) (w 0x11b2238c95b08e1 0x256c08f446d92b6 0x48e4ad8122823f 0x11aa237c95b08dd)) (q (w 0x256c205446b92b6 0x10364ad840c8817 0x22f2204c95b0811 0x256c1d248bd92b6) (w 0xe9e4ad83a6874b 0x18521d4c95b0751 0x256c4a0461592b6 0x21de4ad88769283))))))) (q (q (q (q (q (q (w 0x242249ac95b1269 0x256c44b490992b6 0x23de4ad88f6912f 0x27224c6c95b1375) (w 0x256c33449bb92b6 0x22564ad88948cd3 0x1c2230fc95b0c3d 0x256c4ec470992b6)) (q (w 0x22be4ad88ae9393 0x277a2e4c95b0b91 0x256c52949d992b6 0x28764ad8a1c93bf) (w 0x226234ec95b0d39 0x256c1c6489992b6 0x7ae4ad81ea871b 0x2812529c95b1549))) (q (q (w 0x256c4434a0592b6 0x7864ad81e0910f 0x18d22fac95b0be9 0x256c276463592b6) (w 0x1c1e4ad870689db 0x277237ec95b0df9 0x256c5f349dd92b6 0x2f9e4ad8bf2954b)) (q (w 0x26125ecc95b17b1 0x256c4c4498592b6 0x1c3e4ad870e9313 0x8725f9c95b1865) (w 0x256c437421d92b6 0x2fc64ad8bf090df 0x28825a9c95b16a5 0x256c3194a2192b6)))) (q (q (q (w 0x2eee4ad8bba8c67 0x2d2a4f1c95b13c5 0x256c57e4b4b92b6 0x235e4ad88d695fb) (w 0x328a483c95b120d 0x256c6394c0592b6 0x98e4ad8262983b 0x22c2619c95b195d)) (q (w 0x256c4b148b192b6 0x1164ad804492c7 0x2aea385c95b0e15 0x256c2344abb92b6) (w 0x311e4ad8ca688d3 0x229257bc95b15ed 0x256c3ff48a592b6 0x130c28d8bc68fff))) (q (q (w 0x102a4adcbab182a 0xf343b64bc78d2a 0x9ec46543cd8d7e 0x232e482840c84f7) (w 0x11ea627c6f90669 0x28a41d3488d911a 0x319c13083f49453 0x10bc33a4c5593f6)) (q (w 0x21b408f442f8852 0x28a6514812098e7 0x8da645c69b08dd 0x8de2d5828b060e) (w 0x1352649c92b074d 0x3d408f4c9b92ce 0x329605285ec9947 0x482653c1370f05))))) (q (q (q (q (w 0x1a6c2384c5198a2 0x32b609083b110d6 0x10400b8193166d 0x47c0fa81f300f6) (w 0x934453890d0242 0x32be266853c966f 0x61426382af14d1 0x32ce2c289fa94d3)) (q (w 0x2712660c92508dd 0x2eaa0f3ca1303ce 0x66c25f4cc38a22 0xc6459b8316897f) (w 0x233411b4b378cce 0x106420a85af06c6 0x1ba1b1c43b0566 0x233606d809f0a66))) (q (q (w 0x108c45788df08d5 0x329c3fa4cc58baa 0x33264338076994f 0x229c30f4ccb81ca) (w 0xe5c27b4ccd8246 0x334648b89c8999f 0x2762669c8a70241 0x24941d349d98372)) (q (w 0x33561d88471124b 0x2f9266bc2f117d5 0x32ea66cc60f0be2 0x1143fb4cbb820e) (w 0x30a60f28c2899b7 0x213a66ec5310f09 0x324c0904cdf88ea 0x33862ee8b729927)))) (q (q (q (w 0x1fc43fa86450f69 0x17743f587e50fde 0x59c0b58ce08c8b 0xbf467047e582da) (w 0x133c4d68bad0b8e 0x33962ee87ee99c7 0x339e15b82b51799 0x3382674c5dd0fe1)) (q (w 0x9764d68b2704ba 0xc22593c5dd0f69 0x17743f34ceb85b2 0x33be365850a99db) (w 0x24413d836b0b51 0x15e448f85571146 0x3384550864484f7 0x16a428d828d034a))) (q (q (w 0x14942c985350a7a 0x1f9415e847f04f6 0x16fc4d68931153e 0x26b4451836b16ba) (w 0x9ee3f28a9f1262 0x9ec322ca731145 0x9ee3f28a9f135a 0x24c429a85a319c5)) (q (w 0x49c090491f953e 0x102c34b8455114e 0x26b418388e5079a 0x2a3c631833d18c6) (w 0x23b448f8519152a 0x10744d68ce504f6 0x33b43f28a9f1262 0x23b40dc85e0824f)))))) (q (q (q (q (q (w 0x1c0e5844705b2 0xd8425581710316 0x9541fb855b066a 0x6945e5825d19c2) (w 0x11cc23c857917aa 0x14646748a8f1526 0x79c46881f909fa 0x49c26189c51426)) (q (w 0x1f9454f8931135a 0x49c3f28866824f 0x76c0e982ca824f 0x76e1f7877a83a7) (w 0x324a12ec12f17ed 0x96c2d3427b815a 0x228a2f0c9fb06c3 0x30bc5ae477b947e))) (q (q (w 0x11442268335099a 0x24c40938a9f0fca 0x231463148ed935a 0x5ec48180a3017a) (w 0x24c45e1828d11ca 0x9ee19e827a923f 0x24c454f84cd0a6d 0x111c5948cea97ef)) (q (w 0x1064209808b0502 0x22e4d685c3024e 0x2f46728b491969 0x339248fc8e5123e) (w 0x9fc47384ab04f6 0x318c48f8b270566 0x7e40d28aaf0116 0x2f0c2d385bf17ee)))) (q (q (q (w 0x23b41d583c506be 0x219419a84cd1252 0x115422687e511ca 0x24c454f812708a2) (w 0x3bc08f408b935a 0x3ac0128c22824f 0xcc46981af01da 0x133c5088217056e)) (q (w 0x27c4555847884f7 0x33b23f2c4cf1252 0x237c237408b8116 0x2554473c66511cb) (w 0x2a341d5871b028a 0x22c3f38bcf03ce 0x27ec2c387e51966 0x29d20a2cc67051a))) (q (q (w 0x23ac16548ed97f2 0x5060a0870a923f 0x24c64058baf0b4d 0x50654681410e35) (w 0x28c40ff817516a5 0x6e45ce84e90712 0x152c11089c91306 0x24c42c2814082eb)) (q (w 0x5065088c9f179e 0x17bc3fd842f13cd 0x202414e87950542 0x284464f8bcf039a) (w 0x202c2c28335070a 0x50414685af099a 0x50604587e71262 0x1f4438486e302e9))))) (q (q (q (q (w 0x5d640984750f2a 0x26b62a586e30e11 0x2684407830702e9 0xacc2d784cd066a) (w 0x14942d981410e76 0x2f3c0e6880d1016 0x16142b08a11193e 0x5143f389310af2)) (q (w 0xeac2fa41418116 0x11545ae8ad902eb 0x22c40588a31343 0x2f4424e49e78b7e) (w 0x20344f385a7095e 0x5140a087090d66 0xbf411e49e78116 0x302c5fa8091158a))) (q (q (w 0x15e432785570ab2 0x279a0a0c1410c42 0x11fc0a0881308ea 0x5060a2880d09b6) (w 0x22c1c989a10669 0x13c449885851016 0x8f60a0880f0a1a 0xc545cf8a0315b1)) (q (w 0xa3454384cd05b6 0x2aac3108929171a 0x203c286823d0902 0x1f9c5fc865d0282) (w 0x17ca0a0c08b028a 0xd7c2524145840a 0x25342e4423d93f2 0x17ce64187e6894b)))) (q (q (q (w 0x1724476894d1175 0x22ee34a840c8c9f 0x2fba498cb511391 0x1ea44c6859d0d82) (w 0x1e6440c882716fe 0x268641187e90116 0x2af24f3ca1f0c3d 0x47c1d280ef06e6)) (q (w 0x1a9c34d88a71246 0x206c3bb813708de 0x25524fcc5dd0756 0x47c3bb49558116) (w 0x287e5ff87e89407 0xc601880c911b9 0x1da46ec105005d 0x320253ac82118b6))) (q (q (w 0x41460c4a8785f6 0x158c5718674953f 0x11bc116842d084e 0x179c2f7863b08da) (w 0xc5412481d505ea 0x1e448b865d0d36 0x21dc06b860d10d6 0x7c41281211212)) (q (w 0x39414682b70146 0x1ff43cc881901da 0x43415e87bb143e 0x30643f4808b031e) (w 0x2f8c4104ad98eee 0x69403b88070a66 0x5740758057051a 0x1fa450f881b01ae)))))))))) (q (q (q (q (q (w 0xcc56c8099013e 0xdc45c24ae3828e 0x2cc6354b2780ee 0x7cc4358121023e) (w 0x208410288bd110a 0x209459383ab0a66 0x3ac15b81a50356 0x2b8c00a801f0046)) (q (w 0x1ff43cc8ad9013e 0xaf43dd8a1f1036 0x1fa40198147021a 0x11b256cc7771832) (w 0x1e6440c8b370d4e 0x1fa40458a1f0ffa 0x27c2204ae3883a 0x11060d5836b01c6))) (q (q (w 0x2c9e02d83c300ed 0x16840518cd30de9 0x219c29e84af0882 0x2c9c54a8825121e) (w 0xcc0a38a1f1036 0x1ddc56c841d0116 0x243c50f8af68883 0x206c02d8a95104a)) (q (w 0x2b6420e87e90116 0x206c66484411042 0x110656c8033028e 0x2b6422081f915c5) (w 0x2fec23844418eee 0x1a9a56cc08b143e 0x1e6440c8ad9166e 0x1fa40458a1f0ffa)))) (q (q (q (w 0x243a56cc1f90eee 0x1fa450f88ad0b5e 0x14bc14684af15c7 0x22c50f8205115a) (w 0x253435386670fd2 0x1fa41d588890d42 0x206c56c807510ce 0x11043bb8033028e)) (q (w 0x2b6640d88668d43 0x394594c0a30241 0x27c35388a715b2 0x1d41d585331112) (w 0x206c350882118b6 0xcc0b28147143e 0x1a8622087770fd2 0x11bc56cccd30d4d))) (q (q (w 0x197443581209693 0x1d41d58b4896a3 0x3b407281a50146 0x22c0198147143e) (w 0x1a8420e84410eee 0xcd41af802a970b 0x1b402b805b02ba 0x51c06e81a5033e)) (q (w 0xae04c809f0066 0x1b40d7805b1351 0x6a45a88ae281bb 0x28c06b802501ba) (w 0x14cc410802b01d6 0xcc0a38a1f1036 0x1a8420e84410eee 0xae5c28099013e))))) (q (q (q (q (w 0x57419a802706e1 0x6a402b805b01d6 0xac03a806f034a 0x10745c2809f0132) (w 0x51c40d84410d42 0xa345f1402b8066 0x208440380eb01bb 0xd4037853310ce)) (q (w 0x14c3f48393066a 0x26446d80d70382 0x206c02c8119013e 0x30640158a87143e) (w 0x1d2029c14711ba 0x1074433846d0b2e 0xf144fc880682bb 0x7e410280751042))) (q (q (w 0x57407280a310ee 0x287c40d88c3121e 0x1fa4045839d0eee 0x23743cd809d0232) (w 0x30640158a87028e 0x37c04941a980a6 0xcd41fe83f304ce 0x236c11981a9006a)) (q (w 0x27408c839d00ae 0x2a1c40d80530f36 0x51c46e8c190056 0x1d40fc887680a7) (w 0xa343f48b490756 0x17540518777143e 0x1643cd88c3104a 0x4641ce8053005a)))) (q (q (q (w 0xac543814711ba 0x243c0ae40df9832 0x175406f889b0fd2 0x1643cd88c3104a) (w 0x287c40d8119073a 0x237460c802b150e 0x37e029802d028e 0x2334410845f100d)) (q (w 0x37c04e879b00b2 0x1ddc50f881b0146 0x1fa206fc1470056 0x3ac410880701ba) (w 0x16403788670a66 0x206c04f809d0f36 0x1fa20d4c147143e 0x2a5441285d502ba))) (q (w 0x38c072839d051a 0xb406f81a90232 0x2a1c50f881b00a6 0x51c46e8c190056) (w 0xa7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2312447264809442618846977190068263),(2,14794586003383372562438),(5,69823878815973622005727400),(7,1026919682631073931),(8,1026919682631073939),(9,1116972981198831736),(13,72846304000435343800713398),(14,127001244287006),(16,8560329700476840362167),(20,126457193234599),(21,64684246725420150080806998),(23,14362820694),(24,6752269527285920596103),(27,4888595568657767060404891605606545),(28,455612715245090992391564951686),(29,109412682498185),(34,9150620989088540393593),(38,133605092581515),(39,129207784136843),(40,2629760),(41,64684246671374754992210006),(42,47193029724323313617888399344361668618),(69,129),(71,133605830647955),(77,64383048328715367900954771),(88,83568722632727),(97,118477903405421912725274630),(110,833228058772643872),(120,123615100178952994481725446),(125,163425615864559321056148537350),(133,102265051635847),(135,25942769221037435847080815516898551768567796441114),(138,62871116281940435107168392),(142,1288047087694594070),(143,157232310509594),(144,157232310509590),(145,157232243359766),(147,157240564908063),(156,1134992873239355453),(157,85771571175457),(158,139104395862046),(160,1139547611097399374),(162,38689795660247138023440416),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,124804368777350),(173,14905419600110310195234),(175,9298240006262598221958),(176,74962367019223544285446278),(183,37783396502000237560561704),(186,14026801184),(192,10847144912192706764806),(195,1504258906229694481),(197,100066833784966),(198,1876001),(202,7302553858654636807934968194465862),(222,13355924648406880313355),(223,10994736881380184383498),(226,1044953873154768926),(228,576496490458251296),(229,128654404575370),(233,1414190210337841178),(237,136351656902713),(239,76473708765689471985008826),(240,35737819283481),(241,1067478468093370536),(243,1121528813870252205),(244,76171182140359338062487722),(245,4722884455657577693222),(254,117657945710681),(259,83571004612638),(261,18777373889420711876228171802628988962),(262,96718788480624495413166097),(263,13208413748962376736809),(270,21270183481367067735327128899945775135),(276,11289668611578937106450),(277,282280554095039643588122443794),(278,11289920815357093109778),(283,75263602214811197378969750),(286,1044962122311319761),(287,1089973376620331187),(288,1089971177462849682),(289,1089973376486105234),(295,100059920646177),(296,14020966716623857033248),(301,1049465171511795922),(302,10551929466764516384793),(305,62126769537056),(317,616566985314505794458559389841),(318,102266997989527),(322,1094498968695120058),(324,126458267345096),(339,16175112400),(340,614054529363309102598229131288),(349,136351858475181),(361,9335174031210683580598),(362,8892398125847945208020),(371,117570471175457090184601610),(378,2515266397298923014271456770277404),(399,1522263958689046546),(400,29922832695026112912244742),(404,14794739153262386675778),(412,4722758339472834953238),(413,28521660458),(419,8412683683695116361863),(423,7416487435122425118868),(432,9187577553474769576146),(433,75264487744112170787610774),(435,133605092892873),(444,1486246156249423882),(449,128656954572938),(454,562998336295403549),(463,129208119345182),(465,1504246261309063238),(466,183623811194954),(467,183623811194950),(468,183623744045126),(474,9187577560622870315189),(483,14295900304),(486,117659959230487),(487,194620672491619),(488,1522279351851835410),(496,76171514199765411257778348),(498,133055269986450),(503,1116992773347090489),(506,1135041812513841332),(515,1540279456911474758),(516,1540279456911474710),(517,1540279456911376406),(518,1540278906820018198),(519,9187577560622870315190),(530,963872585039945786),(533,9298280541963685331113),(535,15052993573043099418649),(555,139103523373213),(558,837768498281513018),(559,508950190749900822),(560,562982392370028573),(561,38689869460746877604061239),(562,26599578080272879938953242),(563,576504185160458262),(564,1117024664419754112),(565,193522637144144),(566,193522637144096),(567,193522637078560),(568,1585337443484827680),(571,194621209395299),(572,16242262243),(573,157233854013465),(575,15705358563),(576,16242229475),(577,16645005501),(593,75264635376620353927921863),(594,3022976),(606,13282160193960348811304),(607,297137347494716231541116469282),(608,13282196226605859799080),(617,626472924476808980763803721880),(618,1080992019110232232),(619,74962256293718157952106630),(620,1117024664621220008),(630,10551785325185745502233),(636,1121514518809747640),(642,837748700964577338),(643,14020088512500852072507),(644,277331515939561726010775109666),(645,13429788193594314162220),(651,1058458625931436205),(654,9187564032779745624237),(655,9335151511563211866284),(656,9298244509318241878224),(657,9298240006267967209642),(660,2434154103344120398951144307089448),(664,1139547611097038878),(665,1085492868750647441),(668,1085481871217631337),(673,73450766964290252902662348),(681,9187573052623585460403),(682,76171292834334577591214234),(697,297140974714950986839901093940),(698,7627107077052457967525339045756980),(699,921139219441970303187357696050),(704,13429788193594314154028),(705,1179681),(710,136355885498548),(711,1135041812513849524),(712,1135043461982617780),(740,3473536),(751,14351864145614343323654),(752,9187577559522083528914),(753,14499438098204019736582),(754,14647012050793696149510),(755,14315123789751604543522),(756,2312442300355490579888528234397714),(757,14942159955973048975366),(758,15089733908562725388294),(759,15089887040847405711394),(760,3449143),(761,136351656296505),(762,8590589984),(763,3547451),(764,3121439),(766,3481873),(768,65288783476248604570755222),(770,34712057819310757776668448972535864903856617300002),(771,3416349),(772,3514653),(773,38690238422652147106021408),(777,3514655),(778,70370891915286),(779,9150548929847785488473),(780,14647165183078376472610),(781,14794739135668052885538),(782,14499591248083033849922),(783,3539072),(784,1139547611231617208),(785,3186983),(788,3186987),(790,4722659249833994698784),(791,138552626741404),(792,247725470114955286),(793,70375656841264),(794,544999334170386520),(795,4722875446807511826470),(797,3186995),(800,3350835),(801,3383607),(802,1139543212648333529),(803,12684796050),(806,3547447),(807,316949224232465717916732882976),(808,316932297315501115712523730970),(809,3416379),(810,9335147005214604058805),(811,1693419988129865753),(812,1035927979517337616),(813,80273610948638),(815,86322065752122),(819,3547457),(820,576491542320398358),(821,14315123807345938333762),(822,3187043),(823,76473450484245344258597009),(824,3285347),(825,14942313105852063088706),(826,15052993570294320398402),(828,3318091),(829,134156727894231),(831,3481935),(832,3514703),(834,3285329),(835,3187027),(837,3318099),(839,3383639),(840,3449175),(842,3514711),(844,1035926881885814886),(846,75264524642054431891218464),(849,508966136822898720),(850,1089951383434608754),(852,1080944184179867760),(853,4722762847470307696671),(854,549957784193497929607120731413282958934050),(855,8276109519629990815796426610901030),(856,3383655),(857,3449191),(858,3481959),(863,963870386016215063),(865,3383659),(866,1612416766616289350),(867,3481963),(868,1085494517279621265),(870,1121523314298642585),(871,517250467903347459517702984785826153037890),(873,132506923409578),(875,66524279136286),(876,15436406921),(877,1099011914909311159),(879,3383667),(880,3416435),(881,3449203),(882,1544798451580682290),(884,133606300901530),(886,1026919683100868776),(888,4722911482202137493536),(889,131953609809974),(891,96718788228419618752167965),(892,16174915760),(894,68727597850684),(895,2454431560583041301546289728946210),(897,7584022607),(898,139102583849046),(899,70377133736044),(900,3440768),(901,576496490189684753),(902,136904567079064),(903,563012083009585200),(904,1135043461780512846),(919,7583965248),(920,11806713413031996907552),(921,136349642858551),(924,126458199072832),(927,9187564043226314383574),(949,76171514199766513923932342),(953,972895731106586825),(957,1139543212715442375),(965,819735405792378934),(967,1085493967993495686),(969,80273610948672),(971,80273610948686),(973,963869287847886934),(975,9298244509318241714380),(978,1012721393541574235948188950538),(980,123617277192009961460531234),(982,9187573055923462799573),(984,1135006073687965820),(999,15704342561),(1001,1117010367815032890),(1010,9335174030110903435433),(1014,1035927978443800618),(1023,61056436064222612518338582),(1026,1080966725309087856),(1045,1089970077414260850),(1055,16309330098),(1068,55616380669045303061651592),(1071,16107307057),(1072,12322934004626561294410),(1073,1026940026481778841),(1074,1277985),(1075,15302598865),(1076,2941249),(1077,3383583),(1078,2629919),(1079,4722884455657577725994),(1080,1117024659184681049),(1081,1360214646317441072),(1082,2941215),(1083,38688024556625685391859734),(1084,3449209),(1085,3088705),(1086,11843386222602074521656),(1087,316949224343213728106459562016),(1088,1094503917638443206),(1089,1026940026482163865),(1090,3383599),(1091,4464634531778367258656),(1092,1585315452715278367),(1093,13872496542763753201752),(1094,194067493543961),(1095,9187573055923462799541),(1096,38690238458657854045028383),(1097,309519165813032273038830600224),(1098,576527280542253112),(1099,8590655520),(1100,70374650413088),(1102,15200693644017212915768),(1103,1085497268072161425),(1104,12617969311018801094687),(1105,16980410568),(1106,4722911480553876881456),(1107,3547423),(1108,1360143716006101034),(1109,8744526876850935955504),(1110,1441214007528063008),(1111,3506304),(1112,189172077218226198),(1113,1080949679992578107),(1114,1040450275608043655),(1115,166033436926000),(1116,1360189349228314654),(1117,1932092074401251350),(1118,124523824041323385426673696),(1119,1094477525801844870),(1120,11437526296992653131814),(1121,75263159357832243644145800),(1122,118211527385238),(1123,126457864577158),(1124,264949393987766173110248816646),(1125,1292580927314640918),(1127,4036603679599397980529884507149926254457978914),(1128,1139543212648366288),(1129,1121523864993988761),(1130,1139547611231568050),(1131,4722659249832853684241),(1132,1121530463808848073),(1133,963850593868234838),(1135,3514721),(1136,2892097),(1137,1010267275345448851108805279782),(1138,235853834747936),(1139,176480206848032),(1140,11806479192865622065184),(1141,2580767),(1142,576496490189815840),(1143,13577366650333239574576),(1144,1134987379708313724),(1145,2028448957264014187371642338213922),(1146,133605160050886),(1147,396352505363431456),(1148,3481903),(1149,4722659249833994666016),(1150,70375656841258),(1151,11843201539279130247199),(1152,1292563332980850710),(1153,2066283055127843823638),(1154,2810143),(1155,4722659247633830428689),(1156,2066283061724913590294),(1157,1711436585461702716),(1158,3547439),(1159,1117010367546572857),(1160,7969930299079226622057),(1161,1117010367546597430),(1162,38688873246482259215908886),(1163,3416445),(1164,1053905541636317214),(1165,16980418748),(1166,118761685434515),(1167,1292566082363932698),(1168,1094504467595583658),(1169,3383631),(1170,194069171658822),(1171,9298280537558256320614),(1172,1139547611231748312),(1173,2744607),(1174,9187528005075795230806),(1175,1139543210634641553),(1176,576524531696025650),(1177,1134992872366907451),(1178,562985690770702365),(1179,8929061886975671803965),(1180,13208413754460270542886),(1181,27716354090),(1182,116560246309013),(1183,9298276039463033012434),(1184,216193674982449174),(1185,132505111175335),(1186,9150670557827942449320),(1187,1035930179346415643),(1188,16711983288),(1189,132505715417264),(1190,3481969),(1191,129206173802669),(1192,1585335794150318160),(1193,94909975115782902760308856),(1194,1441187618644819985),(1195,702630265642000443),(1196,6494024117452704669832),(1197,616567288468577138173910843565),(1198,101716705247376),(1199,4612208471722049142813),(1200,1026938926702100680),(1201,576527279736946744),(1202,1135037413930442924),(1203,128107534688406),(1204,487304290122605574901487157182466651111458),(1205,15533207919153485086776),(1206,1612345298024710199),(1207,1135043453391888414),(1208,166033436925990),(1209,1117021357562339383),(1210,1116976274834137143),(1211,1117021362931564587),(1212,129207784038539),(1213,96718788480624496352821280),(1214,113643749955255696299327544),(1215,1139543212648317098),(1216,2373289537630070031098943830769682),(1217,3416427),(1218,8120827936),(1219,75264524660114467851730974),(1220,576519580202524722),(1221,1085497268072218825),(1222,563016481593032760),(1223,131951059542065),(1224,9298280542513911234761),(1225,114857140314786375599095865),(1226,133605092835482),(1227,11806479223652350337056),(1228,118211594215559),(1229,125358889861320),(1230,1288077325875019807),(1231,1053968764360220736),(1232,511826555439831672893568838282158417575976),(1233,5132066196407472442726687203328169),(1234,129206710386827),(1235,9298280542513307254996),(1237,1042418960044743255793500430391),(1238,576524531696156722),(1239,133605160050838),(1240,8412683683694915035271),(1241,16309305557),(1242,136905573990569),(1243,118211594494102),(1244,14094540954),(1245,10551803340134145040406),(1246,127007620407462),(1247,1099011915513651410),(1248,11806479192865420607517),(1249,13356005721448725102666),(1250,1121528813870252208),(1251,132502963167313),(1252,3408000),(1253,139103993348301),(1254,28723126303),(1255,56825306493165181198278796),(1256,1085494518957400233),(1257,1585333594590093344),(1258,126455716831366),(1259,193521630437408),(1260,576519580135342106),(1261,15200693646216236204092),(1262,576493741612089370),(1263,103375628089503363965288518),(1264,1035946675981140168),(1265,562998336295469085),(1266,133605160050823),(1267,576496490458316832),(1268,1657386792527716417),(1269,183626025787466),(1270,13208413754460270772294),(1271,80273610948641),(1272,1121523315976634537),(1273,1121523315976364201),(1274,1121529913046130869),(1275,8966176093294126874824),(1277,1121530463808970968),(1278,9335169527061300076717),(1279,133605830877331),(1280,1121529911972389045),(1281,1288147146943758362),(1282,4464634540574997348384),(1283,576504187979030545),(1284,1121530461929537689),(1285,115462278439051),(1286,9187514494833447813320),(1287,11437373169657520209951),(1288,1121528812863414441),(1289,1121528814205984976),(1290,11806425149669825052697),(1291,596758433233301074223644999712),(1292,127558852591655),(1293,1040449725516931207),(1294,576478346570055702),(1295,14362001441),(1296,74960116007446329566691358),(1297,1080992561818869790),(1298,1135039063265132746),(1299,76171292834334579537576138),(1300,827030392408698227366784401439),(1301,2271889873848535090615370251567138),(1302,9187564043226314358984),(1303,7627077366491404415415201427030088),(1304,307042983687456028022492430370),(1305,1441187618913452057),(1306,14020088512500852465771),(1307,1085494518957547718),(1308,1085494518957662409),(1309,1121523315976626377),(1310,8966203116541158547657),(1311,132506990485703),(1312,132506990485680),(1313,2908499),(1314,623996742166823858302160109778),(1315,1094504467595583690),(1316,1139544311555875029),(1317,972895730301067417),(1318,1044962121573015718),(1319,9150404801458388541468),(1320,127558852821063),(1321,576524531696156754),(1322,1378133375638200343),(1323,111838108835827811588161620),(1324,11806461178466844016657),(1325,132506923581645),(1326,13318999609771288756258),(1327,38689574123666872522440752),(1328,639009),(1329,8892371093253520957623),(1330,1094492920508293259),(1331,15435874337),(1332,72846303851798961763590289),(1333,127008761258150),(1334,1040450275608019079),(1335,972895730502393991),(1336,9335137998014275797193),(1337,1139543212648243401),(1338,4340950692645365682779890639568982),(1339,65289927079803932852248712),(1340,562985691509030944),(1341,1139543212648112304),(1342,960678044181140015910979174434),(1343,1085496717980688557),(1344,15302459549),(1345,1044962122311057576),(1346,1121523315238314134),(1347,7896057746692873887830),(1348,9187573055923731357912),(1349,1085496718383489169),(1350,1121528812594897041),(1351,1121521666105204940),(1352,202317723697256),(1353,1044962122311344342),(1354,1121521666105114777),(1355,76171514204273961842016472),(1356,255045873673483131460744527882),(1357,96718788498638895130804256),(1358,12322888959833724805151),(1359,963870386352775254),(1360,1139547610493149365),(1361,1504258906229702735),(1362,10551803352778528759833),(1363,1121529912375042229),(1364,4381461043096104420541146531512456),(1365,9335174030111171870889),(1366,65288746528717261354746001),(1367,97318256050320),(1368,129758144053347),(1369,1139544862318485692),(1370,562985691509047338),(1371,75264229273503114548084790),(1372,8892393620597372199057),(1373,73148646198809848877416486),(1374,1026935627563204762),(1375,1121530462130856089),(1376,1139547610224992471),(1377,53199119357155448965939336),(1378,1139544862318100653),(1379,9187573052624927908041),(1380,13097638680886774136866),(1381,8966144558747664728211),(1382,1058470170803519626),(1383,13651153627726985224245),(1384,29233534137857743062769256812869539510718724112416),(1385,13208386729564038815782),(1386,138548129792081),(1387,52174511276858908223245567086349860904),(1388,194065950040086),(1389,517250467903357363642553964614383215116354),(1390,1121529913046376658),(1391,13208337187767973437495),(1392,9335137998015148269772),(1394,1085495067505270953),(1395,136354006221005),(1396,1117020815256895700),(1397,851282596369686674),(1398,1338782651207984607975840436797446),(1399,1044962120432017543),(1400,1121523315305160857),(1401,100067437764751),(1402,1121530463137489065),(1403,38690090848689112069111840),(1404,1139547609419415733),(1405,1121530463204966609),(1406,576493741612023834),(1407,8892375604000108183752),(1408,1135041812513890484),(1409,16175112368),(1410,116009685147786),(1411,14020102025498287628317),(1412,123615100291544634567647238),(1413,8892168412026620747834),(1414,14315123796898967068706),(1415,96718788228419618550841369),(1416,14905419607257672720418),(1417,819754099772031030),(1418,13208332681419566997559),(1419,9335137998015013798060),(1420,1094503917571219669),(1421,1338782651509551890017553708408842),(1422,139104864895004),(1423,102265051004955),(1424,73450914551760238665187532),(1425,73450582312183234219262006),(1426,1121529913046163637),(1427,72845344589573134576918664),(1428,157240296472607),(1429,98416425255046),(1430,16106790942),(1431,8966135548799832473746),(1432,1035946125889290374),(1433,133605831139506),(1434,133605831139509),(1435,8782600301256811104263359351226399),(1436,8966135551548611543186),(1437,9298276032309361516649),(1438,1040455772025569414),(1439,138554573168812),(1440,1026938926634582166),(1441,1035911480870232087),(1442,1121528813870096557),(1443,8523422700980582056135),(1444,576504734916272150),(1445,70373039407126),(1446,1080990366620844071),(1447,15369437304),(1449,70371965747238),(1450,129207784546474),(1451,1040450275608436886),(1452,1121528813870399654),(1453,108208048433055081740124230),(1454,1121528814205796553),(1455,1080966175620202523),(1456,1085496717980573866),(1457,1504258906229694538),(1458,7583940657),(1459,1062978719843827884),(1460,16107307089),(1461,1117019163639873575),(1462,9150639029324163661929),(1463,98967590600734),(1464,9335169527061367193780),(1465,98967590600768),(1466,1116991675178483832),(1467,1040455773099180166),(1468,1094503917571063974),(1469,131948912058401),(1470,1094503917638443174),(1471,9298249001915302977622),(1472,1860043827621675046),(1473,1139539913509134509),(1475,136347495440417),(1476,1139543212648366256),(1477,8966153565944704819334),(1478,1139547611231781052),(1479,819711762869313590),(1480,8486321992267675230262),(1481,127008962789590),(1482,8855473083359028969514),(1483,9335169527061702738093),(1484,623997044361407791257462669479),(1485,63140865388220204789723465664258441250),(1486,1630362445917470779),(1487,124806650757288),(1488,1080949679992610849),(1489,1026919682631073959),(1490,1085494518957547689),(1491,1085466478122246174),(1492,65289410570967669760229521),(1493,1121528814205984944),(1494,1139547610761617589),(1496,1094503917571219657),(1497,9150404784419448447030),(1498,113643749955257346237980728),(1499,16980181180),(1500,129206710657163),(1501,3800421136337516027952),(1502,76473745663674068514472104),(1503,1026938926634991766),(1504,139104932765880),(1505,136903225057464),(1506,968374535332282392),(1507,1932092624492609558),(1508,9298280542513306992820),(1509,1121521114201645228),(1510,1026919682631098536),(1511,98967590600782),(1512,126456051646503),(1513,9187564043226314096808),(1514,1139547611231748280),(1515,2434166482744992868098160277864488),(1516,66526359715872),(1517,963872585039691799),(1518,1121528814205796521),(1519,1094500068206264470),(1520,133606300901577),(1522,11437373169657520111647),(1523,544971292731113504),(1524,1139544311555645621),(1525,11806492730053185994784),(1526,96718788228420168440864793),(1528,8389328928),(1529,563012080190840864),(1532,3383424),(1534,15975425339125202829350),(1536,123617129618052973334986786),(1537,7896048723000072126550),(1538,12987624852550709149728),(1539,29058531370),(1540,1121530462130839705),(1541,1139547609419391129),(1542,1914089222441812010),(1543,8560329705972183736487),(1544,8855256872091256086551),(1545,117570471193471488694116358),(1546,1121530463808970936),(1547,35738154893343),(1548,117660227911766),(1549,9335137999114659856584),(1550,544997681681326112),(1551,9335137998015349260457),(1552,8892357563211104788625),(1554,8892389092256384262289),(1555,4722659249833591963665),(1556,1139543212178251949),(1557,9150404794861318774800),(1558,11584825526706189361181),(1560,1121528814205984849),(1561,576529479565713515),(1562,9298239962829606625341),(1563,891425031574052344718489354278),(1564,132505715474608),(1565,1396182408629731369),(1566,16616688732437931716369072554770653190),(1567,9335174031210683621558),(1568,1360149217054040123),(1569,1085497268072161446),(1570,29058482214),(1571,576522880616620064),(1572,166033168457776),(1573,166030081335334),(1574,1139543212648169648),(1575,1085492868750573744),(1576,216195874005704726),(1577,138554237534413),(1578,76171514204273961841918163),(1579,176479200206880),(1580,1414189110893436978),(1581,8892294512816187121750),(1582,9335174031210213474461),(1583,65289410679054060817121425),(1584,117270269065093763763339330),(1586,1693423836756484184),(1587,1121528813870317752),(1588,6493974569610130817105),(1590,614091105273031192835504939157),(1591,55617266144289887205113992),(1592,1085494517749383337),(1593,176473763995674),(1594,62870046285209169762017416),(1595,16980181173),(1596,12987588791862953426976),(1597,1121529912375025817),(1598,13208332681419566997542),(1599,13097638688034136662050),(1602,74960116241692341310070841),(1603,75263491412736369298186390),(1604,1080962878159519856),(1605,226507985911840),(1606,1026919682966642856),(1607,13208386729564038815799),(1608,1080992565912535083),(1610,10200817695),(1611,1245217),(1612,8855473044873370263623),(1613,8855486620552029077654),(1614,1116994972370542650),(1616,1135043455740772441),(1617,1288061931168718877),(1618,1012654900665982928595003195398),(1619,16241279009),(1620,1135035761441079339),(1621,1058470170803527819),(1622,38689795588188992014901270),(1623,1121528812326690992),(1624,1135039063265132749),(1625,9335174030110903435477),(1626,2914801757321091604502),(1627,126449676247070),(1628,1135024762164027481),(1629,1053945127276535946),(1630,11585118260681968443421),(1631,1117024663345430617),(1632,184176788242464),(1633,9187564045425672847533),(1634,8120885328),(1635,1504264404861640783),(1637,4624825192889087474409777593942152),(1638,70370824765462),(1639,1058460825156141226),(1640,3121280),(1641,238046415151126),(1642,4722875438011351875616),(1643,96718788498665283812327453),(1644,10588822942266880737311),(1645,9150620989088540393536),(1646,1139543208419590174),(1647,9150638968851158327395),(1651,9187505471138766872729),(1655,14315231909132372639788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561561,get4 s2561561 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561561 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b42a0817b1341 0x19cc31d85b3076e 0x6440ad85e705ea 0xc5413a827703aa) (w 0x11bc21684270632 0x1fa4412890f08da 0x1e6c12288c30116 0x4641ce805900ca)) (q (w 0x21e42f8865d0d36 0x183c43580790132 0x7c0908c0301ae 0x1ff43cc88190146) (w 0x43415e87bb143e 0xac5438777028e 0x22ba00fc0531832 0x22c44b40d791be))) (q (q (w 0x3940aec41d01bf 0x51c50f811900ca 0x14c60c802b150e 0xec453a401f803e) (w 0x14cc41040658756 0x2cdc0fc820500ee 0x201c032846f0d4e 0x1ff43cc8819005a)) (q (w 0x47a0d4ca1f1036 0x1a9c45381211636 0x287c3fe879908de 0x99e60c82bd0f76) (w 0x20840338035189d 0x201c13383b100ca 0x1fa40d488db007a 0x2743cd80590116)))) (q (q (q (w 0x2a7c00f809f0132 0x51c015877700a6 0x1cf400fc81b021a 0x1cf444684708057) (w 0x14cc3d6843d083a 0x80c4e2871d0756 0x14e40d8a1f03f2 0x1722032ca9313e1)) (q (w 0x2fe44ed40678d8e 0x18820d4c4ff0b9a 0xa540154267952a 0x287c49a88ed0eae) (w 0xa5443b402b8f76 0x1eec50f873d079a 0x24412043718eee 0x81459b861e873b))) (q (q (w 0x1ddc04587e90883 0x287c3fe87991032 0x188603e85e88b2f 0x11c2350c2490bd1) (w 0x161c28f488d8762 0x664515451f82d2 0x16c654a85b09137 0x1fa4487887d1381)) (q (w 0x21f62e58593143e 0x164c4878bf91139 0x230e1358c36913b 0xcd2466c681115d) (w 0x234462d89bd078e 0x1e6c2638c1f033a 0x171c1c982f905fa 0x3a21e3c50d1036))))) (q (q (q (q (w 0xdc4200834d004e 0x12ac1c8833515c2 0x69446881f9137a 0x131c60f819d034e) (w 0x165c41083c71036 0x281c38e40e99832 0x27f44518141113e 0x11e428684811036)) (q (w 0x86453d434d8116 0x162c200c8a30a66 0xe44570834d0f36 0xd361b984791036) (w 0x162e0fc84af10fd 0x14ec29a8825121e 0x1584074834d1426 0x1ddc04587e9078e))) (q (q (w 0x30642408a1f09ee 0x165c41084790a1a 0x14ec2c5853481d3 0x20944878401069b) (w 0x206c50f879b0b0e 0xff42b087e90116 0x165c410850d0b8e 0x6743bd84aa878f)) (q (w 0xb441e384c7183e 0x165c410850d1036 0x1f921e3cc190386 0x5942868b7110ce) (w 0x11e424084c711a2 0x11e41e380e88803 0x3bc50140e98902 0x162e66885bc878f)))) (q (q (q (w 0xb6c045882709fa 0x30545808c668ef7 0x2d1462d895d10ff 0x279a46dc8251756) (w 0x1dec46d88dd852e 0x22c2408a1f05b6 0xfc07d477b8fd2 0x2e40598a0300c6)) (q (w 0x198c483886b0bfa 0x80c52c87770cba 0x221c0fe801f0e3a 0xaf450f87fd0f32) (w 0x1eec14b808b1832 0x1d5c0748b7f0fd2 0x209c50f83ab12be 0x2dfc3f487bb052e))) (q (q (w 0x7e45f3403f81d2 0xd34288879b18e2 0x287c14b8b7f007e 0x1fa404584790902) (w 0x1eec2cb882101d2 0x30641e382d880c7 0x25745d541fd943e 0x86c0fe81c309d6)) (q (w 0x197443586df0a96 0x208c50f871d12aa 0x1dec3f4847908e6 0x209443f8c190f76) (w 0x208424080e900c6 0x13f438341fd8b2e 0x12040fe8c5b1756 0x2084074808b104e)))))) (q (q (q (q (q (w 0x7f603188250b2e 0x316c4e283ab1131 0x1c2c38e43c7943e 0x15844fd841d078e) (w 0x209443f828d03fa 0x165c4108a1f00c6 0x1fa404580e90902 0xf8415a837080c7)) (q (w 0x12042cb88210986 0x59410c808b01d2 0x1c74101806302d2 0x25ac33041fd8fd2) (w 0x2dfc01f8a590a7a 0x8640fe8825121e 0x20843dd8a1f0e3a 0x1fa404580e90b2e))) (q (q (w 0x7f6031816902ca 0xf1e04584af1139 0xf1c29e81f90055 0x20844128b7f007e) (w 0x22c07488270b2e 0x209a01fc1fd0fd2 0x1fa404580e90056 0x107444c402b83fa)) (q (w 0xf841d5826113f6 0x130c01581f90a7a 0x22c0318169007e 0x208450f848101d2) (w 0x287c2fa402b8b2e 0x7e40f9403f8756 0x3134074c1b100c7 0xac2cb882112fe)))) (q (q (q (w 0xf1e5bf889c83fb 0xf1c41288fd1259 0x17f62cb87bb095e 0x6c42fe80630a79) (w 0x24340fe85971042 0x9ca2fec03f0c3e 0x1c1c2de85450616 0x187c3268bf90df6)) (q (w 0x24b40bd849d0c66 0x1eec25783c7104a 0x172435a88230b2e 0x1dda331c7e9104e) (w 0x1b7e29e81f9166e 0x1e6440c87e90cc6 0x24340fe8a1f0ffa 0x165c410803f0c3e))) (q (q (w 0xac2fe84f309fa 0x207449684a683fb 0x20940fa863302e2 0x243450f81f917ce) (w 0x31dc3cd45fd8c3e 0x323c40e8c71098a 0x14f429d84af0a36 0x165c41087bb0bfa)) (q (w 0x207c01f802b1046 0x1fa40fe85c90d6a 0x323c49688248057 0x165c3dd84af078e) (w 0x1b7c2e486b51046 0x207c30f87e90056 0x1ff43cc881903fa 0xfc2cb8821143e))))) (q (q (q (q (w 0xeac472402b8116 0x170418a834d0cca 0xfe2b08a1f05b6 0x14cc38e88e714b1) (w 0x206c50f834d0756 0x7e4299853c83fb 0x287c52c83190e3a 0x133c5ea43c79036)) (q (w 0x165c410828d121e 0x243c0fe45fd8056 0x2e342b0857f104a 0x1eec17e851b158a) (w 0x22c01585971042 0x7f2331cc190fd2 0x15fc412890f0b7e 0x20843dd85610af2))) (q (q (w 0x1fa4045802b0b2e 0xb9c1ba8c6083fb 0x237c09084e508da 0x1974332886b0d86) (w 0x1ff43cc8819078e 0x14c1b844e5943e 0x206c3dd8bd519ce 0x22c01585971042)) (q (w 0x14e33187770fd2 0x14c412890f09c9 0x6c40e5803d100e 0xd44262844705b2) (w 0x11cc23f83f3066a 0x206c3dd85590ab6 0x198c3bb87e90116 0x207c27e802b0736)))) (q (q (q (w 0x30640fe85c70a1a 0xd3a029c5971042 0x12ac49e8c71034a 0xf3440e8455137a) (w 0x9d40b8817b0146 0xf1c32e864304e6 0x1fa404587bb065a 0x17f410d85971042)) (q (w 0x306402982350f36 0x1c1426886630056 0x8d43cd85971042 0x198c0158c1900a6) (w 0x7f64338c388397 0x133c5ea8929034a 0x8d43cd81cb104a 0x165c410881b00a6))) (q (q (w 0x14e3318c190056 0xfc429b894b1835 0x2f54494855b034a 0x228a0e5c579099e) (w 0x2e2429e847f137a 0x8d640d819f034a 0x38a13ac5c50a6d 0xf8c1ec80a10292)) (q (w 0x1c7448383710146 0x9d40fc8c5b034e 0x20842ac855b046a 0xb3c3bb802b0b2e) (w 0xbe43cd85fd05fe 0x14c04586631832 0x26ac40e40a18fd2 0xfc05084af098e))))))) (q (q (q (q (q (q (w 0xc5433081cb104a 0xbe4167879b0bfa 0x1fa4331805305b6 0x206c3dd8a1f0116) (w 0x306401585971042 0x133c48789e6807f 0xfc41385cf143e 0x14e3f485971042)) (q (w 0x8b423b86710c79 0x9cc13b849d00fa 0x1444e040a182f6 0x52641385cf143e) (w 0x69e54387570fd2 0x16ac0e5c41d112d 0x14c0d3828d121e 0xfc41385cf143e))) (q (q (w 0x282029c2db1832 0x17c4359859d0ade 0x107423641a790f2 0x173c50f890f0b56) (w 0x23f211ac03f104e 0x1ad40bd849d09ba 0x227441242758b92 0x1bec2dc8275125a)) (q (w 0x209c2e787bb17f2 0xb6c2578597007e 0x1d5a13ac0530ac2 0x131c4128a8710fa) (w 0x208460c881d125a 0x12bc01f88270b2e 0x19821a7c0530ac2 0x1fa44878315034e)))) (q (q (q (w 0x150415e87bb143e 0xfc41385cf0056 0xb6c25788251832 0xe4428e41a7869e) (w 0x1e6c19a81e5129e 0x69c26784cd0af6 0x165c410881b103e 0x9d402982650056)) (q (w 0x1fa401f814880a7 0x1c740288a588293 0x287c0a48757003e 0xfc41385cf0f76) (w 0xf3430a401f8fd2 0x173c50f8777003e 0x243c412803f104e 0x199c5868318803f))) (q (q (w 0x28411686b90c76 0x5ec13b827300fa 0x19742398b8080a3 0x1e6c18a81c316c2) (w 0x173c50f824505da 0xc6463f84768143 0x190c35a865d093a 0x206405080510c92)) (q (w 0x173c15e8a1f0f32 0x2a52028c4db02f6 0x208440d85ab0df2 0xa3414a873d0b2e) (w 0x7c267892d00a2 0x150401f8827095e 0x1eec2cb88210056 0xe640f640519832))))) (q (q (q (q (w 0xcd40e185110a3a 0x206c2be857b0f36 0x28402887e88143 0x133c0298c190056) (w 0x165c00f8821099a 0x9cc146823480a3 0xac3dd85590436 0x80c546871c80a7)) (q (w 0x133c3cd87bb0c66 0x208401f88270b9e 0x15ec3f48597125a 0x187c34d864d00a6) (w 0x14423f8bf9164a 0x173c01587bb02f6 0x130c60c803f104e 0x165c00f892d1042))) (q (q (w 0x1eec319892c8057 0x7e401f88270b9e 0x7e00f85970056 0x209414681cb0b5d) (w 0x1eec50f8be711da 0x209c2e781f9003e 0x2cda015c7e9007e 0x5d429e40518406)) (q (w 0xfc41385cf143e 0xac00f85971042 0x22bc309811e803f 0x107c21086748057) (w 0x174c4be87c0807f 0x173c2fa40538f92 0xcf45e388ae8143 0x5d6171858a8293)))) (q (q (q (w 0x1bda0d3c5630e0d 0xbf4644412b8256 0xabc64441cb85f2 0x34435442358556) (w 0x22c4e44265819e 0x19e03384e884eb 0xd3e3f082970f99 0xdc60b1851b1289)) (q (w 0x32f20f8c20503e1 0x2b840a0439991d6 0xb8c22a885a878f 0x329c0e487df126e) (w 0x2b421f8c2050116 0x5c6098b0d05ba 0x7dc08f81fb03fe 0x19740dc88b70c2a))) (q (q (w 0x17dc453890d17f2 0xfce134808b0c3e 0xa4c16f8c3d023d 0x72445380b9051e) (w 0x22c30f861511da 0x216c27e817489a3 0x2a040458a7b1482 0x47c0fc80f50ec6)) (q (w 0x200c30f88a7166e 0x329c41b87a7106a 0x5d6429808b0f06 0x5d442683f30611) (w 0x1e9c41a880307e2 0x1fd43ef8783194e 0xfc6639831682eb 0xfce45380a30239)))))) (q (q (q (q (q (w 0xd1a26ec1471751 0xdb44cd43478656 0x307a073c0e301ce 0x3f408c436d83f2) (w 0x161c28985b089cb 0x2672288c2b5175a 0x112a28ec0bd1196 0x11d44d645378c5e)) (q (w 0x162e1d8870e8ab3 0x23ba2cbc6e50811 0xe4466745b1840a 0x2a3c54a80d48723) (w 0x16fe04588ae81ab 0x17163f98c35062d 0x17f642b82050ff1 0x13da317cb651021))) (q (q (w 0x24ac1d4437f86fe 0x1b42c146618242 0x328c3c3406d824a 0x1f42331c7e30ece) (w 0x10f415c467193ae 0x2a342bd87ad182a 0x12fa0b1c16302d2 0x15f460a42b986b6)) (q (w 0x252c22146c3855a 0xfe660a8c6707f2 0x26ea046c08d02a9 0x15643fa41558732) (w 0xe6604587f10fde 0x228a221c4231115 0x108c2364559865a 0x1b961d6880e8dbf)))) (q (q (q (w 0x1bde19a8a8f14dd 0x156a0f1c49103c5 0x21922bfc57f07b2 0x4a438c470588aa) (w 0x4a609d87530ee2 0x325a09dc5790aad 0x173c236470781b2 0x17462e88a9a8e3b)) (q (w 0x29a239ec5db17d5 0xccc2ac4757842e 0x1dee2ec888c8ab3 0x335a022c5d50089) (w 0x3465d47998bb6 0x8362eb820c8f37 0x14820fecb0303f9 0x272c62942a7854e))) (q (q (w 0x1bc62ea86f08a43 0x182a144c32d0511 0x22c66d460b8b9a 0x1f7e243889a8f77) (w 0x30ca288c16d0a21 0x174c45245cd8b9a 0xde19680368ba7 0x32b213dc14704f5)) (q (w 0x123420047e98bb2 0x171604585c48803 0x5123fec5dd15ed 0x177444841458bb6) (w 0xd362eb834c8bb7 0x11ba2ebc30b0c09 0x22c18b45cf8b9e 0x484435865d0bbb))))) (q (q (q (q (w 0x1162c980448c0b 0x2aea197c32f068d 0x5a44ad43478116 0x20662ec8cd4900f) (w 0x311a0d3c5cb034d 0xf1401b45cb8bb2 0x17660458b4a806f 0xd8a3f6c08b0fd9)) (q (w 0x80c1f84363819a 0x206e21d89e487e3 0x2eac4e2816312c9 0x2076265847e82c7) (w 0x2e7a411c4230de1 0x1db2412c2fd05f2 0x7ec3ef46d78dae 0x21f62a88412904f))) (q (q (w 0x84e30c86390425 0x186665180f5123d 0x128a31cc27d0ab5 0xecc2fa44a38af6) (w 0x2e1c3fb4135826a 0x221e36b878490ff 0x21521a7c34f0f65 0x22363e287f3052e)) (q (w 0x22463be8bb50f09 0x174244dc5cb10a9 0x31c42c489d852e 0x232e4418a76914b) (w 0x24a06bc08b01ad 0xbc43f148db818e 0x156a472c9330ea2 0x101a473c3e30476)))) (q (q (q (w 0xf9422548eb867a 0x13c40f184fa87cb 0x1c40a3803a83c7 0x3264408403b80e6) (w 0x1f0405e877c91df 0xfdc4338afe921f 0xc1622a83049257 0x2992397c72f0fe5)) (q (w 0x143c5ee492d8702 0x78c2be83b49267 0x22845c7890e876b 0x101c65b8409080e) (w 0x9440ec85e6926b 0xc5c18a81970b7a 0x1cb41528784926f 0x43e1ac810e927b))) (q (q (w 0x17bc04b81d70225 0x25e19486750bfe 0x107421189e5005d 0x75e19b84068227) (w 0x13920b7c16f09c5 0x24ac54b43298132 0x25ec42744e58986 0x3922ffc7f10f86)) (q (w 0x26d2072c0eb04be 0xb843f3425f8af2 0x6e457e49458eaa 0x119647784649297) (w 0x253e2558337074d 0x2cda4aac25f1779 0x22c42f87230266 0x1fcc3d188311002)))))))) (q (q (q (q (q (q (q (w 0x200644d88148267 0xc54237810f08d9 0x181c32e869b062e 0xc5e170860d10d6) (w 0x264244dc0091715 0xe2c270495b8a82 0x64c24e438b870e 0xe5c4e244e18336)) (q (w 0x10d420a495f9756 0x1ccc519496587aa 0x62a399c7470fee 0x250c1ee899914c6) (w 0xcd41a284c50956 0x62e48d886708a2 0x250e3ed84750fb1 0x22624b5cb910f85))) (q (q (w 0x2344397497b8846 0x16842b184af0ff2 0x10c404586f50cae 0x229c23d46578756) (w 0x10c404584710cae 0x1fdc39b80d70e0e 0x1e4a06bc1db0f6a 0x130223dc0c70196)) (q (w 0x1acc58a46578d82 0xea447e870909be 0x6fa37ac33d119a 0xd5423547078c56) (w 0x22bc33f88df074e 0x2f4a235c3af0b92 0x6765ac8bab033a 0x13ea466c4b1191d)))) (q (q (q (w 0xcd2278c4f11156 0x14ba455cb191762 0xbc43ae44a5894a 0x25bc448497d9092) (w 0x8142e98a669123 0x2d4a2e9cb7b170e 0x4624c8c1b103f2 0x187a034c06b00d2)) (q (w 0xaac637406b80a2 0x1741cd81ec9337 0xa6014841880bb 0x23b20f6c9d70ea9) (w 0x193c5ec49a1840a 0x6b426c464f840a 0x15b42db41ad86de 0x197418987a90cea))) (q (q (w 0x14ac25c8bf90df6 0x2e6a1b7cbf90daa 0x1dea25cc29f0546 0x13ca4d4c8ad11c2) (w 0x120c2ad41e983d2 0x21f451c448395d6 0x2b1c3cf833506be 0x1eb44fd8929066a)) (q (w 0x130c581895f151e 0x2e8c5cf8b5890fb 0x26b660784a69357 0x15ec20a86390b55) (w 0x2b942d7463987aa 0xf544f049bd899e 0x27824edc32d0866 0x248c1d147738ee6))))) (q (q (q (q (w 0x128c20949f18d36 0x30f24fcca8f066a 0x2ac23349fd961e 0x28ae05581209407) (w 0x1e0c3e38a031025 0x50c0458175060e 0x5d20a1c7450fea 0xa844764175860e)) (q (w 0x1e9c220474583fe 0x329c04588351006 0xdc41544418fea 0x1dc19a802300b2) (w 0x20dc0168b2700ea 0x237c2364037828e 0x280e04588af194e 0xcd4415811700b9))) (q (q (w 0x1dc02480350066 0xdc352805700e6 0x26404f809d0a66 0x2a0201bc147106e) (w 0x280c20e803709ba 0x11044298143106e 0x2cdc0fc84670146 0x20d43d3861f1006)) (q (w 0x22c3fa8ca71026 0x2541758054806f 0x177c33a8b110bf6 0x641d680f10bd6) (w 0x7ec1d483a506a6 0x25a02ac0f300f6 0x94417885bb07da 0x7dc26f84a080bb)))) (q (q (q (w 0x5ec0ba87c680e7 0x1b24426884500e6 0x17442d88a314f6 0x17d423583ad0742) (w 0xdc3b18055112e 0x47c0fc81ff00f6 0x19744098467166e 0x1a0435988f9122e)) (q (w 0x2fe430f86090c26 0x22bc38485c91392 0x20dc41a88030f4e 0x1fd465380d90116) (w 0x110442980610286 0xcf4211840a806f 0xdcc66083a480ab 0x21ac645405d8896))) (q (q (w 0x1ce02e80ef023e 0x20d440187a700d5 0x1c943fa8ca70116 0x16645eb4037806e) (w 0x1e0a04ac19b06ba 0xec40504037806e 0x3c653d88a2812f 0xe9a08bca41176d)) (q (w 0x50e2e583b1080a 0x8f20bac23d0a79 0x10ba0cdc1e70986 0x1ea446e4353994a) (w 0x109c12988f28883 0x258c2ce81d506b2 0x19743848879062a 0x109c44b446b97f2)))))) (q (q (q (q (q (w 0xef41dc815b0ce6 0x19744cb820d0412 0xb04334420997f2 0x8360458a1d13ce) (w 0x1bf21dccc450c3d 0x158c0d443bd85d2 0xb8c4c985d08353 0x9f613e85ae8b33)) (q (w 0x17ee23e8a5b1641 0xcd2352cb79006d 0xda31cca8f0c72 0x2a3c2a142d385a6) (w 0xda392c453089e 0x2f643c247639666 0x11c62ea84708f07 0x17c40b98c4b17c9))) (q (q (w 0x175630888f90c1e 0x1f2440a8bbb108d 0x157e2af80368f4f 0x151e1e484730a8e) (w 0x268a3e3c8d5006d 0x2be23fac949151e 0x226c01b4803951e 0x79c44789aa9027)) (q (w 0x13640d580ec9057 0x22c01541ab835a 0x129604584a48057 0x18c226cc1d90a11) (w 0x18c60a6814f0296 0x2d2241acb6d1095 0xda41bc08b0766 0x81c3c248459242)))) (q (q (q (w 0xf761ee8036840f 0xda121c5410485 0x15f401b42318462 0x155e2ab80368afb) (w 0xda2adc55b006d 0x11f401b455d8aba 0x163e2a0858e88fb 0x11e2426c8bf006d)) (q (w 0x154401b44798a82 0xc6604583188aa3 0x902189c08b0625 0x22c23642418a82) (w 0x15e62bc803688db 0x16822cfc08b0b3d 0x22c2cd45a18116 0x1676045859c8b37))) (q (q (w 0xda1eac3d5006d 0xf8c01b43d987b2 0x14b6045852c87c7 0x16f22dbc08b0b6d) (w 0x22c29545bd8116 0x16e604585b88a57 0x16ea237c08b08dd 0x150411f45bb8116)) (q (w 0x15ee2bd8036847f 0xda11dc23b006d 0x22c18a42398472 0x14be045852e862b) (w 0x21da30ac08b0c29 0x265401b48538116 0x12062a0848090b7 0x269a43bc08b1229))))) (q (q (q (q (w 0x26cc01b48978a82 0x22be49f80369137 0xda334c08b0cd1 0x22c35548bf9402) (w 0x235652280368d57 0xda3d6c7ad006d 0x28f401b48dd9492 0x2206440803691e7)) (q (w 0x225248ac08b17f1 0x22c51748958116 0x187e045861e9243 0x1722384c08b0e11) (w 0x22c50e45c98116 0x264e2a08a96927f 0xda4caca89006d 0x22c56d49a3948e))) (q (q (w 0x23d647a8036934f 0x2c3a4d9caa7006d 0x22c31649c98116 0x280659c80368c5b) (w 0xda501cb35006d 0x22c44c440f881e 0x287651380369133 0xda513cb25006d)) (q (w 0x15042c64a2f9646 0x7ae04581ea8b1b 0x294a519c5411731 0x22c52f4a3d8116) (w 0x27de4fb8036948b 0xda4f2c9e5006d 0x22c2fa467b8cf6 0x291e2a08b968beb)))) (q (q (q (w 0xda36dc6db006d 0xa1401b4a49971a 0x294e2a08b70850b 0xda52fcbd5006d) (w 0x13401b4a65965e 0x277604589dc809b 0xda534c08b17d9 0xd9c01b46e98dd2)) (q (w 0x29be5ef803686cf 0xda53acbe9006d 0x22c4c44a7797c2 0x72604581c89313) (w 0xda543cc5d006d 0x27d401b46558caa 0x2a2661f803693eb 0x8722bac08b0ae9))) (q (q (w 0x22c437421d8116 0x2a5e0458b5290df 0x3192510c08b1441 0x22c3194a9b8116) (w 0x1b3e04586ce8c67 0x2bf2233c08b08cd 0x22c6134a9f8116 0xce60458338954f)) (q (w 0x241a46bc08b11ad 0x22c23149078116 0x2aee0458c0488c7 0xda47dc08b11f5) (w 0x155401b49bf937e 0x134e26980368aab 0x2c1a4b1c08b12c5 0x22c3854ac58116))))))) (q (q (q (q (q (q (w 0xd1e2a083468e17 0xda234c08b08d1 0x15040ef49ff93fe 0x1ffe04587fe83bf) (w 0xda0b0c161006d 0x23c01b4ac79596 0x23f604588fc811f 0xda447c88f006d)) (q (w 0x22c50345438a86 0x2b2e0458b94940f 0x1c422a9c553006d 0x22c31b47118a82) (w 0x2b462a08c548c6f 0x2cda403c541100d 0x22c4764adb8116 0x4ee09d803691db))) (q (q (w 0xfd2494c929006d 0x22c09543f58a82 0x99e13380368257 0x522570cb7d006d) (w 0x22c03341498116 0x10062a0840080cf 0x333236fc08b0dbd 0x1b0c01b4ae38116)) (q (w 0x58e0b180368d87 0xe62572c5411791 0x206c01b43998a82 0x24c604589309037) (w 0xfc22bfc57f006d 0x20fc01b43f18116 0x128e2518036907f 0xf9256ecadd006d)))) (q (q (q (w 0x2ef401b43e58a82 0x25564aa803695d7 0x27624f3c08b13cd 0x97c01b49d98116) (w 0x44e089803684bf 0xda496c92d006d 0x22c18b48e791ce 0x24de0458936862f)) (q (w 0xda2ffc08b0bfd 0x62c01b43b5876a 0x1d1604587448317 0x1392035c08b00d5) (w 0x22c4a544e58a82 0x22ae45580369297 0x2682241c483006d 0x22c09a49a18116))) (q (q (w 0x27e64fc8036826b 0x193a37ac08b0de9 0x22c4c8464f8116 0x224604588909323) (w 0xda4d7c9af006d 0x22c278496592ca 0x146045805089e3 0x27f21b7c08b06dd)) (q (w 0x22c02e49fd8116 0xe762a0839c80bb 0xda2a0c87d006d 0x22c039487d93b6) (w 0x1946045865080e7 0x11aa220c08b0881 0x22c104446b8116 0x25ee045897a8413))))) (q (q (q (q (w 0x16621dcc08b0771 0x17ec01b408b8116 0x17ee31c80368b33 0xda31cc725006d) (w 0x31ec01b47259056 0x20ae6158718806f 0x317a459c8b30fb9 0xf741c149db887e)) (q (w 0x2be62b1859c95ef 0x303257ec29513cd 0x187a57fc5c908ea 0x24645ce4b0197fa) (w 0x14aa583c77d0efe 0x82a15cc52d0572 0x323c3da420b8776 0x1ed2296c7ef0fe2))) (q (q (w 0x5763b6815d026e 0x156a127c24f0f69 0xa344764b0f8436 0x2c6e6148a489633) (w 0x14d2590c51b02d6 0x20aa53bca7706ce 0x208c50285f30766 0x208e29a84af0846)) (q (w 0x1c9c40a83b30f4d 0x29040fc898b1046 0x208e48a865c8f4f 0x7c3d383ab0be9) (w 0x4a42e3856114ee 0x9a4520821503ca 0x5ac45184550a36 0x14fe1d5853e83cb)))) (q (q (q (w 0x2c6c0f243a38746 0x2d720f2c51b02d6 0x5ac45185f50756 0xf1455c47a78a36) (w 0x20ac09487a69057 0x146c0b588a3099a 0xbf4184412988aa 0x7941348129148e)) (q (w 0x796266882a8253 0x1e9e28d816b08ae 0x15da415ca3f146d 0x17bc37386c11186) (w 0x186e14782930c36 0xc52373c1ff12d1 0x21ee14b859d10f6 0x230e33288df08dd))) (q (q (w 0x85610a805900ed 0x28160038b471679 0x222c23985610cf5 0x150c19b87c113da) (w 0x14a445c7bf11ea 0x222c455888303b6 0x11441ee8a710f8a 0x1ac43df88a3089a)) (q (w 0x11b434f88790d36 0x29ba029c7c9049e 0x28043b1808f0112 0x1f240ed86f0811f) (w 0x93c20e8883151e 0x11fc3df867b0ac2 0x1c2358c3dd1372 0xecc3e287151842)))))) (q (q (q (q (q (w 0x11ba038c7bf0762 0x11c127807113e2 0xcdc1b287b90096 0x1ac44f288f50f16) (w 0x26e419a837306ce 0x280c1ee889b10b6 0x11fc04787630476 0x1e2c5dc80718f7e)) (q (w 0x26e454789e50a86 0x23c3b1823b07ba 0x93c08f43658f7e 0x11b434d886b0eda) (w 0x42451789e5083a 0x93c457836501de 0x226c3df808f07ba 0x1a9c1f98bbe8d63))) (q (q (w 0x1074358846d08a2 0x424517876d13ca 0x1efc04783dd049e 0x12a4029807087e7) (w 0x27944cc8027083a 0x22bc3df8a6f0dd2 0x9e1ee889b06ca 0x1e2c5dc8a0500e1)) (q (w 0x8ec1ee89b9004e 0x226c3df808f0ec6 0x9c07783f2804f 0x14e2b08b0e804f) (w 0x229c2248b2914dd 0x93c3df846d0d4e 0x216a038c76d083a 0x229c3b68071024e)))) (q (q (q (w 0x1074127846d0d4e 0x1f2c4688c7880e3 0x21ac48b869b158a 0x13dc4dd84fd0c1a) (w 0x1343d9876d0e9e 0x21c3c58bb9125a 0x28c4f2824f0892 0x1dcc12d87b9135e)) (q (w 0xf74038802708fa 0x275c21486ce810f 0x1a6c37d846f08da 0xcdc1278660824f) (w 0xdcc47a87b90146 0x26bc043885b0eda 0x26ec3b6408780e2 0x93c2dd8701114e))) (q (q (w 0x1d3c17489af0146 0xd1445187cb1502 0x1c447a802708fe 0x11843b6423b8f7e) (w 0x8ec2b0855b0436 0x2a043a783dd0f66 0x11fc1a288a30f96 0x1efc03888f5004e)) (q (w 0xdcc3304027810e 0x1e6c3b6878b1416 0xf741278087004e 0x28c47a833713ca) (w 0x9e3dc8071135e 0x1c62df8681074d 0x19fc2e440878762 0x319c0cf8b128477))))) (q (q (q (q (w 0x96e4478b590336 0x1a1c4ef8905023d 0x2ec33a866b1612 0x7c12786de85d3) (w 0x20ac19a4365804e 0x11f452d850d089a 0x12bc19689f687e7 0x15841f9859b115e)) (q (w 0x21e420383c9137e 0xd9434d869f0d1e 0x166412d87c91226 0x9c00f87bf08fa) (w 0x274c1d682e884b7 0x1ef43e4891312f6 0x7c12787b70f12 0xba62df88df004e))) (q (q (w 0x15ec1b2c47316b5 0xf64174843d15ba 0x1acc01383cd07ce 0xeac1d342e98e12) (w 0x11cc24d84af0a6a 0x1f221f3ca5b0a1e 0x9c00f824f0dbe 0x1742214c5bf11be)) (q (w 0x93c2d787b5051a 0x10a426687bf152a 0x1acc17483e7066a 0x187c38486810cce) (w 0xf343df87cb0b7e 0x21c3e2825b0f82 0x236212dc7b3004e 0xba6451857914e6)))) (q (q (q (w 0x21c3e2825b0852 0x93c2e5425b8f7e 0x9c00f84050f8a 0x2459e43e784b6) (w 0x131419a83d914ca 0x11f444083e714b6 0x96c19b833d0f82 0x96e013801f0f7e)) (q (w 0x248c1f3c873074d 0x10f62468b928853 0xac41568bcb0015 0xa5c18a400b887a) (w 0x187c3338312855b 0x28b439f895a887b 0x23944ab87f88893 0x118648b8274889b))) (q (q (w 0x238436f44a99216 0x13fc57f468f855a 0x1ac625b859c8d3f 0x2a0c34c817b1601) (w 0x59c5b9848f091a 0x1c063df816b02da 0x1c040fc8b19169d 0x59c5b98b03031a)) (q (w 0x20fc10d816b02da 0x124e24684930db6 0x26441b983a31015 0x7ac41784f303c6) (w 0x9dc0518419066e 0x17c433f841d0c2e 0x1c242e4898d02f6 0x20ec6428a830d32))))))))) (q (q (q (q (q (q (q (q (w 0x2dcc248848f091a 0x1ec424983070f7e 0xe8e0b6816b02ce 0x86403482db0879) (w 0x5ac0b6816716e6 0x278c3ad810503f2 0x2c0c20e80e1051a 0x225c38689490a6a)) (q (w 0xccc24983070746 0x1ec45b98491091e 0x1a60b6816b02ce 0x1ec45b9818d14f1) (w 0x7e40b6816b02ce 0x1a603487d71606 0x5b415e83051235 0x14fa070c06902d6))) (q (q (w 0x123c0e485f503f2 0x1d6c09f82db0922 0x3843eb891b05fe 0x5b40b38b7300d2) (w 0x108c3fe406982d6 0x82c2fa40e1852e 0x82e15988d2827f 0x273446f89d71015)) (q (w 0x5b40b38b7316de 0x634034883302d6 0x59e45d85be80d3 0x1fda0b5ccb910b9) (w 0x23943e6416d92f6 0x221c4d0418d889a 0x1dc2182c7810ee2 0x2aa42ad43339442)))) (q (q (q (w 0xffc06d809d0b22 0x1a443140db8232 0xffe26788d28747 0x16742d0856302d5) (w 0xcd60348334889b 0x228a246c0691105 0x1a44d8448f80d2 0x124e03489608923)) (q (w 0x4229ac06911a9 0x1a4007401180d2 0x14fe0348992801f 0x2b0230bc069151d) (w 0x1a443346db80d2 0x1c360348a808e03 0x2a523adc06915f5 0x1a45a0477380d2))) (q (q (w 0x115e03484568f37 0x1bb23dbc0691579 0x1a45df46ed80d2 0x1f5e0348a6e8f7f) (w 0x19ba405c069150d 0x1a45e6466f80d2 0x20be0348ac69057 0x339a2a1c0690a85)) (q (w 0x1a4299483380d2 0x20ee0348cca8a67 0x3232133c06904cd 0x1a4073483f80d2) (w 0xf1e03483c681cf 0x352431c0691745 0x1a437b40d580d2 0x219e0348aea8def))))) (q (q (q (q (w 0x24aa439c06912a9 0x1a4272488380d2 0x222e03488aa89cb 0x27e2078c06901e1) (w 0x1a44d5488f80d2 0x19160348644912f 0x18e22fdc0690bf5 0x1a4392463980d2)) (q (w 0x166603485988e4b 0x232a401c0691005 0x1a404748a380d2 0xfce03483f2811f) (w 0xa9a034c06905d1 0xf7400f42e9872a 0x22ae13788ec872b 0xc6445dc1f901e1))) (q (q (w 0x8ec1d448cb852e 0xc7418d87fb0477 0x19ec1fe83348637 0xc7623e88f314b6) (w 0x2b723fdc6b50b91 0x16644ca48d387b2 0x23561708c2c8b33 0xc5246cc5330a75)) (q (w 0x2eda472c11d10da 0x17740b882db1886 0x159c3ef48f383ea 0xcd22d0c5a10b3e) (w 0x107420a45898b12 0x246e1d6846e920b 0x248e09782951205 0x24ae0fd81ff0bdd)))) (q (q (q (w 0x29a24a4c37b0669 0x4be0978a2b10da 0x26a436c4450f7d 0x10c406f409b87ae) (w 0x10c624987be87af 0x297a249c91f0239 0x4fa269c4d3103a 0x28c209fc31b061e)) (q (w 0x20760ec820503fe 0x247e19a888b16ad 0x106e1a583dd0835 0x1f1442a889d0fb9) (w 0x10524aac8570fe6 0xf56445891f07aa 0x1343eb808d0ec5 0x11f420d83d516aa))) (q (q (w 0x1cf444689e6811b 0x26821eac9150cba 0x2b6a48fc8110be6 0x7d40a588ab0f7a) (w 0x172447c861f08ce 0x81444389578636 0xb9a4b0c91f1342 0x264618d802b0082)) (q (w 0x92458681f70f02 0x223413b827317ce 0x1e8c3e28b4d10aa 0x1c242f889611062) (w 0xf561ea85c911f2 0x166a4c9c0bd0c29 0xd5625a849b06aa 0x52c0a88c7d0f39)))))) (q (q (q (q (q (w 0x12d63fd849c82a3 0x2472238c42308e1 0x293248ec0c70876 0xd2c352496792ce) (w 0x248e05589229333 0x9620d80251331 0x30d408f85f90b79 0x106e42b87811742)) (q (w 0x444128838f0a11 0x181c61a87a30836 0x27040cb860d122e 0x19742e2876110ae) (w 0x7643c0811f10d6 0x21ac32e85c50836 0x1e02088c781023e 0x328a096c761025a))) (q (q (w 0x1e040ecc5bf0c26 0x2e843b0838f8fba 0x41c1c7441b8fe6 0x3fe07f812d0ec2) (w 0x2b5a083c2650f35 0x17dc2ee8315032e 0x2dec3f942658cce 0x215443886f0871f)) (q (w 0x16f63a188550536 0x215a098c1310f01 0x16f43e38915024e 0x20441c184db0262) (w 0x15841fe833506a2 0x31c04487430ab6 0x26e4418800d0fae 0x22618d83e301fe)))) (q (q (q (w 0x1e0405e86150f01 0x1f1404488210263 0x16f609b87f28113 0x22ca044c38f0111) (w 0x1fcc4aa868f08aa 0x1b7c35386670f8a 0x11842dd45f990aa 0x1fcc2ad82e30ac2)) (q (w 0x1f7442b83e30472 0x1a3e65f80de8c0f 0x3fc41786070f8e 0x2dec1f180890472) (w 0xeac08a40898fe6 0x263c01a845b00e6 0x1d0c1c788fb03f2 0xb6c2e187f3025e))) (q (q (w 0x1e045a682d9066a 0x13bc408805f07fa 0x1f144dc88e708fa 0x24426855f060e) (w 0x3fc1f1844b0112 0x3fc0068383001a 0x1b0425e408987c6 0x4be02d89ce822b)) (q (w 0x20843a180ad0c29 0xacc42a4239826e 0xb8c22980e70dfa 0x1d8422a814710ae) (w 0x187c329813311aa 0x21410d878104ea 0x1f74004800d1656 0x20da073c7f30112))))) (q (q (q (q (w 0xe40928781017a 0x1f1440880090e46 0x51c0aa87608073 0x4b40aa4383824a) (w 0x38c01a870d0ec2 0x2cac042821b0706 0x38e3c08009001a 0x11544ed812d0bf1)) (q (w 0x2f40718857091e 0x2cac04280390f02 0x1f143ee8009001a 0x22411f825502ca) (w 0x1e0201cc82101ce 0x1fcc2df861304ba 0x204441080390e86 0x3459580ff0f36))) (q (q (w 0x25c201cc0910012 0x442042c5c911f2 0x31c3df409196be 0x1f145bd813081c7) (w 0x39e41087f3060e 0x1e6c5bd80a308cd 0x1e043f980e707be 0xe4073c81101fe)) (q (w 0x44623a884a8073 0x4c63c082390fe5 0x2f440885bd08cd 0x8d20aac7811042) (w 0xd442c81f91586 0x17c0998adb028e 0x20c43d1800d0012 0xc6c3f980c50f02)))) (q (q (q (w 0x17c229833480bf 0x106c04c809307b6 0x3143f981370c3e 0x3fc09881550f8a) (w 0x17e01c878101ce 0xf7c07f800d020d 0x13e4386409380be 0x1d84146829b10aa)) (q (w 0x1d0c0558aa50cd2 0x88c2df86130f02 0x2d7c01541078f8a 0x41c46d8099025a) (w 0x39c3ee80ff0126 0xf7c01c87810112 0x31c20a403980be 0x22618d88c880bf))) (q (q (w 0x12049c31b0bc9 0xc6c2f540058636 0x3fe18d85ec81cf 0x19ca083c31b0f49) (w 0xc6c335412d8636 0x4ce18d86748263 0x177a0aac31b0c39 0xc6c2f142358636)) (q (w 0x8fe18d89a68473 0x2c2212ac31b0ae5 0xc6c54c425d8636 0xe0e18d86fe8537) (w 0xb9a10ec31b0439 0xc6c60942e78636 0xff618d85d687b7 0x1b3a07dc31b01f5))))))) (q (q (q (q (q (q (w 0xc6c56d441b8636 0x10be18d842e89df 0xfa268c31b09a1 0xc6c087403f8636) (w 0xc5e18d8316821f 0x12e2035c31b00d5 0xc6c04a44b98636 0x14618d8050812b)) (q (w 0x27f21b7c31b06dd 0xc6c57644f98636 0x11ae18d846a8ae7 0xd4a104c31b0411) (w 0xc6c09343538636 0x187c3268276824f 0x16f63e28b4d0637 0x116a2ebc0390d51))) (q (q (w 0x20143eb45df8512 0x179656c846c8bc7 0x279420e87d70146 0x1a6c23645eb826e) (w 0x13b609b84ed10d6 0x22344f1845110ad 0x13b43a1881b091a 0x17ac07781050ec2)) (q (w 0x1f144f2841d0fe6 0x1982276c781060e 0x34c2468413066e 0xc1c408878116f6) (w 0x112c4dc80a306e6 0x1fcc27688050bc6 0x19a2069c03907ba 0x252029c89500a6)))) (q (q (q (w 0xb0c0f94095890e 0x243408f82c38bba 0x16fc30f86130cce 0x1f340ec875289db) (w 0x1e1c3cc874a83b3 0x7543ef45e38ee2 0x305c47683af04a6 0x4dc4bd889512c6)) (q (w 0x1e1c09b87f884a7 0x14435388888bd7 0x1ebc41e872915aa 0x249c1a58aee80a3) (w 0xba437b45ed9092 0x14942f6849510fa 0x10542d1855685d3 0x11fc17480d107ba))) (q (q (w 0xba629285ed092a 0xf0c54689330f61 0x105445f841d00a2 0x1fe43c385eb07ba) (w 0x125443e86f701a2 0x14617485250bda 0x179a174c7fb15a5 0x72447682ef0546)) (q (w 0xf0e48a865d132e 0x15d20dec3770379 0x1bac57f84e3092e 0xb7418585ef103a) (w 0xc2e2e486c705c6 0x125c5ce85bb0a15 0x4c414f85710b3a 0x20411a829b0d96))))) (q (q (q (q (w 0x245437d89891296 0x24fa2abc5c90d8e 0x179a136c9dd04da 0x4dc3b74571846a) (w 0x1dcc07645758f9a 0xec403945a3856e 0x17e605182788bdb 0x1e1a11dc33d0475)) (q (w 0x12bc0e24607931a 0x129445e828d083a 0x71648a88ed0b96 0x1dec126835d097d) (w 0x197434d85dd0632 0x257c30b89fa8633 0x130c40383e0897f 0x257c30b8c6687c3))) (q (q (w 0x187413084be8c3b 0x724304810e84c3 0x273406f85f5182e 0x133e2678bce821f) (w 0x31c2304c3ad0be9 0x92418a461d842e 0x3fa335c229053a 0x8e406146738086)) (q (w 0x19d628783348187 0xd2e0c4834b0959 0xcd2256c0ab08cd 0x5ec13b409f813e) (w 0x1bc623e8a828d9f 0x123a197c32f0e19 0x10e424746ff868a 0x1dee21d8c0a8e47)))) (q (q (q (w 0x22ba3ccc3450669 0xcbc432479b88fe 0x1314526432f992e 0x7e4579863314ce) (w 0x494299806f00ee 0x219419789ef00ae 0x9a42c18c97006a 0x14bc19b89108f4b)) (q (w 0x1de03b81f9074e 0x18cc0fa8a1914cd 0x17e23dfc61f121a 0x1fac10e841903de) (w 0x1efc10287710f22 0xda41af861f0c9a 0x1e941c783b100ee 0x24542df86d50d02))) (q (q (w 0x15c2ba81250446 0xd4432832f13de 0x1de5308583192e 0xd14159821508d1) (w 0x106407588c5001e 0x93c066899b155a 0x1234227812500ee 0x325c386803508a6)) (q (w 0x27bc081885b0b06 0x137203bc865065e 0x31c04c870d091a 0x219464b845300ee) (w 0x11542f540778b06 0x1de4328077043b 0x1bc1af84450825 0x113c2468335006a)))))) (q (q (q (q (q (w 0x49402b804b06fa 0xd7e2c18865192e 0x114c38680351145 0xcbc092835f13de) (w 0x1dc2c18865192e 0xd7e4db833480ef 0x204a1b4c5ef0265 0x158c2cd437d818e)) (q (w 0xd9c0258c748827 0x38c38689ef006a 0x4141ee885b1372 0x219464b832f024a) (w 0x462025c0770b06 0xb622fcc09d05ee 0x7043d2c3070482 0xbec19489ef0202))) (q (q (w 0xcbc092816900b2 0x160c4328c9700ee 0x17e43d240598096 0x2c9a0e0c12500ee) (w 0xe8c64b4329842e 0x11842dc43a390ca 0x6a43e7837f09fa 0x26d443f41a98ac6)) (q (w 0xca41c7804b0352 0x1640078c970066 0x163c09288650b06 0x6a602585eb0662) (w 0x4942d186fd10fd 0x191c2c18c970066 0xbfc2f583a30352 0x3402581c105b6)))) (q (q (q (w 0x219408085f9001e 0x1640928077192e 0x2194387821c801b 0x7e410b838f0756) (w 0x1244ac87cf00de 0x3c019800d038e 0x1dc09281010bf2 0x1642c18865192e)) (q (w 0x22940d2883a801b 0x2642fc80110066 0x344f780fd018e 0x325c03b832f024a) (w 0x3602c858310ca 0xcd400882330135 0x31c04c84dd0066 0x27bc24688a301fa))) (q (q (w 0x164006805700b6 0x49464b88650b06 0x462006c077065e 0x13bc30f400f84ae) (w 0x1ca024c2050023 0x19dc1bc404b87ba 0x107c2cb40598126 0x9e202dc3cb0ad2)) (q (w 0x271c4b1406f8436 0xb6c15640779132 0x149c29e884a8127 0xeac0fc859d095e) (w 0x146451c84308137 0x28c24e85c71082 0x11e446082770a8a 0x1c24359861f0c9a))))) (q (q (q (q (w 0x1584211881f0fe2 0x3f62b188510b2a 0x3f40c886e508d5 0x16542b3813f1096) (w 0x279c16d85f50136 0x1e8421387f10bfe 0x1bbc32e8269105a 0x19a04dc593122a)) (q (w 0x123a07ec0410086 0x46649481018992 0x151a09fc4730d89 0x5ec58a82790436) (w 0x35e06b8770834b 0x17720d4c3ab142d 0x2cb443b41c185be 0x209c2cd421d996e))) (q (q (w 0x95e1b583348467 0x2a3417fc3f70f59 0xcbe07386268653 0x2a72198c2b50c01) (w 0x108c65f88470762 0xdae2df868101be 0x1aea1d1c7d301bd 0x52c0fb4431846a)) (q (w 0xb8c2544461829a 0x11bc01a8c6888d7 0x1ee226ec1470e1a 0x205212dc0bd04b6) (w 0x37a293c9d70dbe 0x10fc24745478846 0x163e66c899c8ad3 0x20e22cac1fb04c9)))) (q (q (q (w 0x59410c45979536 0x3c4559866f0b1a 0x2dd22c6c50d148e 0xc0418185dd06da) (w 0x6021b6c58d05b6 0x12f42b282dd10f6 0x1b040998b0d0c4a 0x5c07f82350472)) (q (w 0x641d4401783fe 0x1ab433c80e706f2 0x205a162c1f7058a 0x1f4440a87b9113a) (w 0x26343f143798fce 0x29e22b2c7e1069e 0x179a2cdc61f0b2a 0xefc45e45a385ce))) (q (q (w 0xc6429742118422 0x39c31f43198762 0x121c244852a877f 0x29ac04f81aa8b8f) (w 0x27e445847d15c2 0x218c0d885151089 0x19540b8818503e2 0x1f4409a8716830b)) (q (w 0x3dc00b82c4826b 0x18542df868101f2 0x7fc30f890d08c2 0x274c304802b03f6) (w 0x1c6c393871f002f 0x1b8409a84ed0406 0x125448a82750d36 0x11b209ac52509b6)))))))) (q (q (q (q (q (q (q (w 0xa742f781ab885e 0x2c4447d42c59236 0xa76150829d0302 0x237c48d835308d9) (w 0x189414e85d10cca 0xb8c054823901ce 0xa7616282a88473 0xa863f1818d0df9)) (q (w 0x1f8c4cb8509034d 0x7e40ff81fb01e2 0x1f443f084ef0c12 0x149426d87d50f1a) (w 0xaa2217c61f0cce 0x174411c825184a2 0x13b442e81ff03f6 0x3dc3b2836d08ce))) (q (q (w 0x205401580f501f2 0x9a424a88390f56 0x245437d861f0cce 0x143444f848e8553) (w 0x205c41e801686db 0x1bf200bc9150d36 0x199c161801705c6 0x47c00bc61f121a)) (q (w 0x1b8421782a906da 0x4d430f8275114e 0xc2429284db092a 0x29e45f387ca826b) (w 0xdb6073862a8553 0x229c340841d1451 0x10be30f85bf1132 0xac13a86e1002d)))) (q (q (q (w 0xec432787e0802f 0x4d42fcc7dd0fa2 0xc6636a83188c03 0x1eac24a82df122a) (w 0x315c39e462590aa 0x81442a86250c4f 0x11545af462590aa 0x193a315c1350056)) (q (w 0x1894315863f8762 0x122312c601026a 0x2044315c8090f2a 0x189609a86250c8f) (w 0x12bc3418171129d 0xb8c44984ef11f6 0x215442e83b1040a 0x5a32ac8390f56))) (q (q (w 0x136c24a86550c7e 0x191c3128601026a 0xc741d14017826a 0x1a0c4f54135802e) (w 0x81427884ef06e6 0xec43c687d509e3 0x5c23e81350fba 0x14dc02b803a826b)) (q (w 0x80c1c089790e4e 0x62447d816103f2 0x29ac440823d02e2 0x296c44d8335098a) (w 0xc7423e89d113fe 0x3bc015403b87e6 0x2174171803b0a6f 0xf6c53e403b87e6))))) (q (q (q (q (w 0x24342cb846104a6 0x2ec0ff81fb0dde 0xac27689150c3e 0xec129c4230c2a) (w 0xbc2928135092a 0x185201dc017063a 0xc74017803b04b6 0xec4278403b802e)) (q (w 0x96e41c87ab10aa 0x94a278c8dd0a85 0xbc129c4230b96 0x272c44584f10b2f) (w 0x14d2278c47d092a 0x165c23e83dd050a 0x11f424a825b09e2 0xee01d8135002e))) (q (q (w 0x4d632e81c10631 0x205c0e0c2e30bb5 0x1f441f9881504b7 0x2b8402786e8850b) (w 0x943b182871656 0x27a046c47d011a 0x272c39d8147030a 0x205c1528945121a)) (q (w 0x70447681c90c3e 0x205423e864f16d2 0xa143e88811040a 0xba04fc0170076) (w 0x27c3dc808f01c2 0xec40a82851022 0x106a00bc01708fa 0x26143fc84270ac6)))) (q (q (q (w 0x1bec4e9845501be 0x136c0ec89150d36 0x14943f387f70fd6 0x151c017403b802e) (w 0x1fdc01d831d013f 0x26143fb403b802e 0x5e00b803b0e5e 0x5a01dc47d1135)) (q (w 0xf2c20440e1826e 0x1bec34a841b0146 0x24542df8cc51336 0x1c0c3f5875716e6) (w 0x106a0c2c5630846 0x158c48a8cc50df6 0x2f4111805b03b3 0xf1410a8185049e))) (q (q (w 0xd4401a87f9071e 0x49438684550e06 0x108c2c18c970fd6 0x16e3f3800d143e) (w 0x616191832503b1 0x21943e684db00b5 0x16e00b80e10fee 0xb5434a81d71101)) (q (w 0x11144d18a1d0b7e 0x115422985350792 0x3450f8423089e 0x38400b88650fee) (w 0x28e43e9401780b6 0x1f8415080df091e 0x7e4276405b88f2 0x28e4262823d0a7a)))))) (q (q (q (q (q (w 0x198a070c479091e 0x184c2fb89530dfa 0x3840c685bf0c3e 0x261202dc01700b6) (w 0x1f443f087dd0762 0xac4eb8b5e81c3 0x2c7c4a2810e83af 0x75c40487950eaa)) (q (w 0x16c07089150d36 0x38636f87e080b7 0x38436f8971109d 0x245430f869b121a) (w 0x28e4535802f02e2 0x292a070c01708f2 0x43e1a28abb0872 0xbc36f852710a9))) (q (q (w 0x43e48a869b021e 0x1a6c1bc89d712a9 0x38408789150cba 0x4dc02d84550e1a) (w 0x1a6c16285d080b7 0xcbc0c040e18cba 0x75e01f846c821f 0x246c07c81d9820e)) (q (w 0x20e43d588150056 0x16fc30989150d36 0x1d9411188d4850b 0x10ba143c7e10f92) (w 0x24ec09a42a18766 0x1f8442a8977040a 0x1fe209ac7ab102a 0x1c342478753077a)))) (q (q (q (w 0x1f3436f802f1472 0x4cc213846c85ab 0xb52191c91b13a6 0x1fdc48a869b08f2) (w 0x275c3f942d5802e 0x245434d87e705aa 0x29ac38642d580b6 0x11e44b88171064b)) (q (w 0x187c48687f10f9a 0x5c02d82d510ca 0xf74531848e80b7 0xcbe1d9807285ab) (w 0x187a1dec8150e4e 0x25dc31681fb04ca 0xbc16a885d05c6 0xfce13487e11072))) (q (q (w 0x1f82204c0f51639 0x16c43f83f3050a 0x21fc24a8135002e 0x9b40954135802e) (w 0x245432e80f505c2 0x2bdc02384dc850b 0x9b439980ef10b6 0x115442e82e30ba2)) (q (w 0x1a6c32e83dd077a 0x1eac26881f9122a 0xef614287651072 0xef401780bd08cd) (w 0x1f243f0887f00b6 0x4d600b8815026a 0xef63f1818d0bb5 0x16c1de82d50745))))) (q (q (q (q (w 0x32742f243bd826a 0x197c3eb80a3019a 0xef41d183dd1436 0x12c3e843bd80b6) (w 0x1a9c10284ee8097 0xec4025802f08e2 0x1e343e883bd0fba 0xef609a805b0faa)) (q (w 0x150c051841d0bc9 0x1c342278453136e 0x33439543f387ba 0x3bc07a82a50fae) (w 0xb540c6802b13ce 0xa961de813500b6 0x203c58f89451295 0x16c1f982a4885f))) (q (q (w 0x10bc24a8252854b 0xa940178455002e 0x96a217c135077a 0xef424a842f04a6) (w 0x96e09a82a5005e 0x1d845af83171945 0xec43d18831054b 0x814328431780e6)) (q (w 0x2c7c4a288110372 0x1d8a217c317101e 0x7ca0abc15702b2 0x24346204439840a) (w 0x94c30f880f1022 0x33456c8aba84a7 0x10bc38689b70146 0x1254129802f07ba)))) (q (q (q (w 0xef409a805b002e 0x3bc3eb40cd84b6 0x4dc06641358146 0xd9c0c5801a819b) (w 0x334184401b868a 0x52c0f887a2819b 0x63430c875284a7 0x6e402d82d507e6)) (q (w 0x33400b87f10f9a 0x27e06687f7013e 0x5b403983dd005d 0x1f9c02d809f0e5e) (w 0xcfc087409f819a 0x48c20580f901ee 0x7541248002821f 0x43c08d894b13b2))) (q (q (w 0x24340f981f70322 0x16fc30f86130d2a 0x27c0068a1f0846 0x1e4402d84950fce) (w 0x6e413487f70fd6 0x5c06687f10f9a 0x2e405980fe8007 0xc18440178c2a)) (q (w 0x1eac02488548007 0x1243ee405b9072 0x2c3204fc7d50f1a 0x47c161846107b6) (w 0x43e5f98816819b 0x324453c82e30b29 0x187c3ee883110ae 0xc24081de8237))))))) (q (q (q (q (q (w 0x1ec1eb80c28247 0x100c233802b01fa 0x250c02283a3002a 0x1f443f087db0f66) (w 0x5f42ab416d8f1a 0x6e44b889d30616 0x1d943ac81fb03fe 0x182423084ed0ebe)) (q (w 0xac4a380f501f2 0x2454377869b0006 0xaa0c6c61f121a 0x14940c681df963e) (w 0x1154001812302da 0x63641188ca82db 0xbac0ad891b0259 0x159c124854a825b))) (q (q (w 0x754213812d05ea 0xab44e980df041e 0x1f843ec894317ce 0x16cc3ea878d0fa2) (w 0x1acc48a869b0cba 0x15c2096c7090dc6 0x5dc0bf81bd0166 0x11d410682dd05be)) (q (w 0x1d6452782ad1182 0xa1c3ae875f0e9a 0x17c448a865d04d2 0x88c30f85f70e12) (w 0xa1422a8755050a 0x48c13a8983025a 0xba091c00302da 0x2724061412d86d6)))) (q (q (q (w 0x33407c80f702db 0x11400a84670056 0x184c48a865d04d2 0x204430f890d0b7e) (w 0x5de20188310f46 0xc408812d07aa 0x193c1d8862a825b 0x836113829a82ff)) (q (w 0x16c2fc81770d1d 0x48c001805b02fe 0x48e001812307aa 0x1c068886d1599) (w 0x11020bbc481008a 0x5dc3d9834f0d62 0x1f441d185630646 0x1e343f087e30fb2))) (q (q (w 0x2454377869b0faa 0x9420bbc0030246 0x29e40cb81fb058a 0x1eac42e88150ba2) (w 0x1bec34d865d1072 0x17ba0bfc269122a 0x16e412e82a303a6 0xc8c17185d1132e)) (q (w 0x20a43ce88490ac6 0x33411d816c844f 0xac1b980f901ee 0x20f43d78acd0c2a) (w 0x24342df86130902 0x54113800704d2 0x1bec30f85f7008a 0x1e48a865d0d36))))) (q (q (q (w 0x1a0b6c2e30b75 0x1e48a86fb0a0e 0x1c40b871102d9 0x1e48a86fb02fe) (w 0x2ad423389911619 0x174453c8223051e 0x20e43d5885d0f92 0x23020b6c9150cba)) (q (w 0x21243e5822302f6 0x1e2415184d882ff 0xb8c2e889970b72 0x5fc2b1889d1236) (w 0x1c1bc816d0552 0x1a6c32e852502ee 0x1c242f889150df6 0x120426d8a5b0246))) (q (w 0x12e42ce40078006 0x1bbc37d8427085a 0x12c42b189150c6a 0x1f843ee87e30fb2) (w 0x16d8f1a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,136354945515551),(2,1805962143481282566),(3,614091105936987845158202769439),(5,9187518997881440100524),(6,1761313),(7,54710497992602620552970380),(8,3689641575108250435615),(9,1116972981198831736),(11,15089684368967764008970),(13,5132046386646207308121320438808690),(14,127001244287006),(15,14362787926),(16,8560329700476840362167),(18,1058472920454586482),(19,118209714733110),(20,8486475169634681413782),(21,2147737626),(23,14362820694),(24,6752269527285920596103),(27,1121515066619011186),(28,16107331696),(29,129208120156274),(31,1837523629521952844),(34,126456119214201),(36,4169414556357505581087),(37,64986625506536079971581983),(38,118208976740466),(39,129207784136843),(40,623997044324401687277547257970),(41,63473070155292609173970966),(42,12618117938602933084182),(44,32039338462675541940060166),(45,9150665990445566525471),(46,945840589512499232),(47,972895731106128019),(49,20268326954),(50,9187523510829668024489),(51,58830449360938),(52,1139547611097555058),(53,3689641567411534815249),(54,792711609139134497),(55,1396214294466838550),(56,5369356358),(57,945799907514777631),(59,8892123343588780605472),(66,7181131814),(67,7583948870),(68,32342455257716895141478406),(69,940931153109909574208018931744),(70,1058472920454979698),(71,1017931725769457778),(72,623994322211899954841229205536),(73,11806767454028502065184),(74,4132543599405718667321),(75,68727060684832),(77,579392512634829878631049125920),(79,8855274860649296166943),(80,8389263392),(88,83568722632727),(97,212942008510136900825406062598),(102,53175245827228865735690668002475499526),(105,1080982120619196528),(106,9187455941986816770182),(107,9150643506538129285184),(109,1544941100557331636090438912874897083627605042037095759986),(110,833228058772643872),(111,720928),(112,560806111901577301636751090229828017979417),(113,968389382297034899),(114,7969808679346279465096),(115,1823976541990764550),(116,20268327083),(120,139104396075184),(125,17530678889124769464139782),(126,58830448975883),(127,1841990940500246534),(128,139104932929767),(131,123623216985037856403873802),(133,102265051635847),(135,9297667962792822923296),(136,8855491060922825105507),(137,837743755846893657),(138,15053047625036465766440),(139,1139543212715114672),(140,1139547610426310770),(141,5111761502068101079089820111126560),(142,1288047087694594070),(143,157232310509594),(144,157232310509590),(145,76473708513418612209614879),(147,8356662276777069488706263080763417),(148,139104395567159),(149,11806208973589243486237),(150,5030631849143986476255860586971167),(151,61964384938171274156474513),(152,1747451636638908488),(153,1837523629186318408),(154,118205150617623),(156,1134992873239355453),(157,1139547610090717298),(158,139104395862046),(159,1612416774937829446),(160,1139547611097399374),(161,12322933995829931016215),(162,4169432579004432842784),(164,463919145969901590),(168,1612415116274950179),(169,91819019944070),(170,1769969634775760968),(171,968354193495605362),(172,124804368777350),(173,14905419600110310195234),(174,14564114486),(175,9298240006262598221958),(176,74962293205176722878677106),(177,5111783787106199814651092227203186),(179,47834259308566),(181,1135043459901522009),(182,623996742056120851115169816634),(183,60150102410084754279964678472482504744),(186,8892375605650315198640),(192,10847144912192706764806),(194,309521584070644009649606156365),(195,1504258906229694481),(197,626470506182407361891413753970),(198,76473450479681260552118304),(202,7302553858654636807934968194465862),(205,9187564043226314358957),(206,9187564045975429071030),(210,886458763679773548575596142614),(211,68727597850732),(212,596758430023418982762189094944),(213,15054128486196510457881),(214,136355549880457),(222,13355924648407215857675),(223,10994736881380184383498),(224,4612230989720387321887),(226,34155106238985175625367582),(228,35738154827808),(229,9335133469124001595504),(233,1414190210337841178),(235,15054128486197249015840),(236,7140116312414214792873495106936842),(237,136351656902713),(239,837755297832632351),(240,35737819283481),(241,1058470170803470504),(242,9187564045973415370897),(243,1121528813870252205),(244,9298240006267967348906),(245,517972787932479526),(246,1585352838324944924),(248,1360149214235279398),(254,16175014064),(259,136349643120670),(260,2535600812172100020686518409756689),(261,1121523864993980569),(262,2332732150293357327472211335110666),(263,13208413748962376736809),(264,15200662114418351669265),(265,2271877482961575959455378239143952),(266,72845455256526777952116872),(270,72544035075516254988255254),(276,11289668611578937106450),(277,282280554095039643588122443794),(278,11289920815357093109778),(280,100617462112370),(281,511804786775564539324742125443552307978274),(282,1751918947952836614),(283,75263602214811197378969750),(284,93545422977260571226791813042749228488081844367147018),(285,56630687948874),(286,1044962122311319761),(287,7707625170669437038700102599409736),(288,819754100241612915),(289,837768498751094899),(295,12214255649),(297,1360219033223643171),(298,36272091640008665385730100),(299,128107668996300),(302,15089702383366206349318),(303,1139547609419292786),(304,9187564043225575891120),(305,62126769537056),(306,71946777714161043026866710741162213408),(307,9335174009766783688818),(310,18136064266755552825303066),(314,416),(317,75264524574524632911257745),(318,9187523502580646174871),(322,2398342472198974070813),(324,15436800213),(333,31133529438102815655477258),(334,32155801477036635072219698782429618992128175915040),(336,968317352741691409),(338,39880612788004901267442502538132455455),(339,1135039612953886928),(342,11806461178467179749408),(348,61146921975065661993044060364001869858),(349,136351858475181),(354,58488060251110836929595731314622070809),(361,9335174026812032729202),(371,14351814606019314769930),(372,517972787999858726),(378,2515266397298923014271456770277404),(383,1121528813870293106),(386,1117024661197291550),(393,1441187618913452080),(394,1441187618913452064),(395,4868298295913707113514160594616351),(396,68457675951880885056771376458869522464),(397,30790016876566),(398,1085496718316462194),(399,1522263958689046546),(400,29922832695026112912244742),(401,15054128497742993547296),(402,127008760971421),(404,9187564043222757023858),(407,945799354604838929),(408,75263602079690012673384598),(409,1116992767172804638),(410,14228750536),(412,391856603189739542),(413,28521660458),(419,8634112117636982112294),(421,1040455773166428295),(422,596758433233301089616807788576),(423,1116994974383554617),(425,2028461336663004930983957629059078),(426,113652235457531251960594505),(431,968390482211733654),(432,9187577553474769576146),(433,9187559539076192723097),(434,108208048433061136637419590),(436,247613398103517349159771635746),(438,1346594981489491974),(439,170161290326085189071339062072786997805090),(440,9335169526511208628397),(446,1035946122064060530),(447,1062978718434410635),(449,299613227610234533879222730786),(453,1630361895557537869),(454,562998336295403549),(455,16107044897),(456,129206643695786),(458,116010691477590),(460,8634112118189757825074),(462,950359589014364275),(463,129208119345182),(465,1117010367814778912),(466,183623811194954),(467,183623811194950),(468,183623744045126),(474,9187537018878160076914),(476,344102),(479,1382623778508455942),(481,960679253881880512021227913248),(483,9335174030111171772494),(486,117659959230487),(487,194620672491619),(488,1522279351851835410),(490,9150666050926558060576),(492,14295916658),(493,14351832620417824284678),(494,14430134386),(496,76171514199764861501964403),(497,14161174642),(498,963881381267652723),(499,100956448816204169169461296),(503,1116992773347090489),(504,2398346963154150572049),(506,1135041810433212531),(508,75264524642103368145567896),(510,517249968935709562550014982670683258363938),(511,9187564034427402395801),(512,9335137993614417010803),(515,1540279456911474758),(516,9335169459979278344219),(517,1540279456911376406),(518,1540278906820018198),(519,9187577556224219463794),(521,13872514559911175979096),(525,7707625169460437423101978996252744),(530,963872585039945786),(532,124832733753593095369908272),(533,9298280541963685331113),(535,4868357724290254880876724681441311),(536,1625818158386462726),(540,166033839628330),(542,35738154893360),(545,13872496542763753201751),(548,76171514199764864320847987),(550,931007081019790585770514645048),(555,16980181149),(558,837768498281513018),(559,508950190749900822),(560,2474019),(561,4243233078744013463607),(562,4868347791147642144683789977378842),(563,43432857034774),(564,136355549855927),(565,563012083009462331),(566,23623041056),(567,23622975520),(568,1585333595127021600),(571,194621209395299),(572,15705333875),(573,968358042658750528),(574,129208120270962),(575,15705358563),(576,15436898419),(577,74961149299900563212877938),(582,119311441690777),(583,2072776),(584,968386083359498375),(585,18136064199188913963876374),(593,75264155639667351533183090),(594,62129386946608),(596,68727060914236),(598,355814609279770649),(602,57181517660198),(606,13282160193960348811304),(607,9187577559523090161840),(608,13282196226605859799080),(615,9187564044322738634830),(617,626472924144713527747822157938),(618,1080992019110232232),(619,74962256293718157952106630),(624,1612345298024603689),(626,9298280541963484201075),(630,292766414593589279),(631,130869909614858716412379167),(636,3568255355512842314900971159197495528282857478),(642,837748700964577338),(643,14020088512500852072507),(644,277331515939561726010775109666),(645,13429788193594314162220),(648,76473745627647470988599449),(651,1058458625931436205),(654,3210102802481504583711),(655,9335174029561348718773),(656,15772434637),(657,9298240006267967209642),(660,2434154103344120398951144307089448),(661,1657386792527921200),(662,108207494967663784778072128),(663,1657386792259289136),(664,1139547611097038878),(665,132505379938449),(666,76171477279255118197964914),(667,10402136095),(668,1085481871217631337),(671,9298280541963484332147),(672,9187564043225575850098),(673,8523368657785053610098),(675,8120885280),(680,134705409843314),(681,9187537010630480781426),(682,76171182131333993711485042),(684,2072789),(685,134154512908402),(686,1099002567986659442),(687,124258908258418),(690,76171477058551791911370810),(692,139104932798617),(697,143617366974359995321851920390),(698,12482723873),(699,921139219441970303187357696050),(700,139104933027954),(701,136905641074802),(702,136905640812658),(703,139102516559986),(704,13429788193594314154028),(705,1179681),(708,1121531011081502901),(709,563012083009577008),(710,626472622171607642554435346547),(711,3209985700643714891807),(712,1135043461982617780),(716,9187564045425673158770),(717,2535583481010959707039811879911456),(718,1693419988130267192),(719,1693419988130136120),(720,511804786755282129721090455014657052999714),(721,2028377149487147582856308617043978),(728,13577366650333239574593),(731,208915598835820),(732,1711436585663037500),(734,8855473083357954768918),(735,428),(738,96723363809133163582980128),(739,202317723639856),(740,424),(741,62128313196576),(742,68727262290027),(743,193522435751968),(744,11806479192865622130720),(745,9150666050919712956449),(746,1292580925502464031),(747,131950657454192),(748,4295229462),(749,4612230989720454430751),(750,1441187618913386528),(751,1135033564364636316),(752,9187577559522083528914),(753,11807051200049700929566),(755,14315123789751604543522),(756,2312442300355490579888528234397714),(757,16912449569),(758,945818049456635935),(759,15089887040847405711394),(760,3449143),(761,136351656296505),(762,655392),(763,3547451),(765,9187446934790850691186),(766,138554572242993),(767,96723216208173269390852128),(770,2398346971950310744086),(771,9297704011932350480414),(772,5302231072),(773,4612194984013515423776),(777,3514655),(778,2147737622),(779,136903762043084),(781,276899572657911084732245871725231149004965029429477410),(782,1085494517749325969),(783,432),(784,2312442300355490579888528234397719),(785,3186983),(787,508950192964730912),(788,3186987),(790,292766964349485088),(791,16106766385),(792,3691274262),(793,6912663600),(795,508963937866612774),(796,1121523315237953650),(797,3186995),(800,3350835),(801,3383607),(802,139104396075225),(803,1080906795884740639),(806,3547447),(809,3416379),(811,15053083657681976754216),(812,1035927979517337616),(813,80273610948638),(815,86322065752122),(816,2914918868503589281814),(819,3547457),(820,30790016974870),(821,6491128712119761822664052644716562),(822,3187043),(824,1585369330999574560),(825,15089774440959975768070),(826,1085497818096500936),(829,134155586953330),(831,3481935),(832,3514703),(834,3285329),(835,3187027),(837,3318099),(840,3449175),(842,3514711),(844,1035926881885814886),(846,75264524642054431891218464),(847,4612203994514123972650),(848,2312442301262406305528384630046738),(849,508966136822898720),(850,1058472919313989746),(852,1080944184179867760),(853,396364600662482975),(855,8276109519629990815796426610901030),(857,3449191),(858,3481959),(863,963870386016215063),(865,9187564043223428407410),(867,3481963),(868,1085494517279621265),(870,1121523314298642585),(871,1396172513092231190),(873,132506923409578),(875,100063678767134),(876,15436406921),(877,139104932798679),(879,193522167373856),(880,3416435),(881,3449203),(883,3991996744684384869592983271290146467577380898),(884,128107534303346),(886,98968060395688),(888,8671014676762847412338),(889,131953609809974),(890,481941790816591927),(891,9187446939189165613191),(892,16174915760),(894,68727597850684),(895,139103724822727),(896,1777873),(898,2072609),(899,14905446625006609326090),(900,420),(901,35737886261265),(902,1638557),(903,563012083009585200),(904,1135043453391888462),(910,193522435817504),(913,139102785298585),(914,75264524642104469267742834),(919,16106790976),(920,11806713413031996907552),(924,126458199072832),(926,1441214007528095776),(927,9187564043226314383574),(930,35736879628313),(939,8892371075658583056529),(941,136905574121681),(945,124259243802738),(949,76171514199766513923932342),(953,136903761952921),(957,1139547609352282265),(961,1116941091468476446),(965,819735405792378934),(967,1085493967993495686),(969,80273610948672),(971,80273610948686),(972,1040449725651321031),(973,76171477274750968814780530),(975,9298244509318241714380),(979,9335174030107010637969),(980,123617277192009961460531234),(984,1135006073687965820),(987,114912522731674),(989,1117019163707097152),(999,15704342561),(1001,1117010367815032890),(1003,118207835979890),(1007,277330306866150144393750085666),(1010,9335174030110903435433),(1012,4169360520858424303638),(1014,126456051531818),(1018,626472924366146531271154008233),(1022,4464621020978478514208),(1023,7453178208505624264726),(1024,1117024657037000736),(1025,9335174015815440072885),(1029,1139547607271710834),(1033,1035946121862733938),(1036,508955141706661920),(1037,1121514514984001650),(1038,37480722140570882396266530),(1042,1139535512979595432),(1045,98967590625448),(1047,968374535534567538),(1049,1121498023584948377),(1050,9150666053128802877545),(1055,98967926169768),(1062,842271545871089778),(1065,2398328957551801262102),(1068,55616380669045303061651592),(1069,118211057238130),(1071,16107307057),(1072,12322934004626561294410),(1073,98967590600871),(1074,1277985),(1075,9335173996571838972018),(1076,2941249),(1077,3383583),(1079,517972787932512298),(1081,9335174016363585175666),(1082,2941215),(1084,3449209),(1086,1121522765482598514),(1087,16643981345),(1088,1058473471284658290),(1089,132506722181320),(1090,3383599),(1091,136351656124446),(1092,1585315452715278367),(1093,1058472920589369458),(1094,1117024661197946937),(1095,75264155635162102235725938),(1096,931007081019862640065883078686),(1097,309519165813032273038830600224),(1098,66528238829624),(1099,9187564043223227007144),(1100,5906235424),(1101,15168348274),(1102,96718677800160054364004384),(1104,12617969311018801094687),(1107,3547423),(1108,1360143716006101034),(1109,2398324453952643661847),(1110,1441214007528063008),(1111,9298276030116244635762),(1112,189172077218226198),(1114,1040450275608043655),(1115,166033436926000),(1116,1360189349228314654),(1117,139104396075057),(1119,1121511768218574962),(1120,11437526296992653131814),(1121,21542600736),(1123,126457864577158),(1125,792358098593123057195991621664),(1126,108203325485551235583762487),(1127,4036603679599397980529884507149926254457978914),(1128,1139543212648366288),(1129,136904366006386),(1131,292766963208470545),(1132,1085497266796888209),(1135,3514721),(1136,2892097),(1137,1010267275345448851108805279782),(1138,19647258430245742634549270),(1140,11806479192865622065184),(1141,12618036865563303231567),(1142,35737886392352),(1143,1080990361923018823),(1144,1134987379708313724),(1145,6491118865425713389594492801515552),(1146,118761685827698),(1147,396352505363431456),(1148,3481903),(1149,292766964349452320),(1150,6912663594),(1151,11843201539279130247199),(1152,1292563332980850710),(1153,2066283055127843823638),(1154,118211594076249),(1155,292764764185214993),(1156,2066283061724913590294),(1157,1711436585461702716),(1158,3547439),(1159,1035927976699158551),(1161,1117010367546597430),(1162,413),(1163,3416445),(1164,1053905541636317214),(1165,193519348719648),(1166,136903627317395),(1167,9150666024531299672096),(1168,931039717331005828323848421448),(1169,292764214899236889),(1170,194069171658822),(1172,1139547610493419634),(1173,15089887047994768236578),(1174,1058464120469282930),(1175,1139543210634641553),(1176,63779392602162),(1177,9187564045424129581225),(1178,12618608874393092939858),(1179,7870515857365382719084919089545248),(1180,13208413754460270542886),(1182,1116976274834137118),(1183,17594266632214),(1184,216193674982449174),(1185,8634112156672665083962),(1186,85767141957691),(1188,129206845006024),(1189,58827899101210),(1190,3481969),(1192,1585335794150318160),(1195,6714970662938188447775),(1197,9298280541962477576307),(1198,101716705247376),(1199,1121528813870227632),(1200,9150666024533648482336),(1201,66527433523256),(1202,968391028141899890),(1203,1040449724912812182),(1204,487304290122605574901487157182466651111458),(1205,8634112154473641828406),(1206,1612345298024710199),(1207,1135043453391888414),(1208,166033436925990),(1209,1117021357562339383),(1210,1116976274834137143),(1212,129207784038539),(1213,66526292607008),(1214,9298194926832661831741),(1215,1139543212648317098),(1216,2373289537630070031098943830769682),(1217,3416427),(1219,75264524660114467851730974),(1220,58827899101234),(1221,1085497268072218825),(1222,563016481593032760),(1225,47832447057951),(1226,9187564045425673175154),(1227,11806479223652350337056),(1229,55315034689386229911437448),(1230,1288077325875019807),(1231,1053968764360220736),(1232,62126769504288),(1234,129206710386827),(1236,4169360520860639100960),(1238,1044962122311057585),(1239,118761685434482),(1241,1121515066753458290),(1242,136905573990569),(1243,118211594494102),(1244,14094540954),(1246,1121528812863619241),(1248,11806479192865420607517),(1249,13356005721448725102666),(1250,1121528813870252208),(1257,1585333594590093344),(1258,126455716831366),(1259,193521630437408),(1261,75263048690874751508447377),(1262,32989308665882),(1263,103375628089503363965288518),(1264,1035946675981140168),(1265,562998336295469085),(1266,118761685311602),(1267,35738154893344),(1268,1657386792527716417),(1269,183626025787466),(1270,13208413754460270772294),(1271,80273610948641),(1273,1121523315976364201),(1274,1121520564311597170),(1277,1121530463808970968),(1279,124257096065138),(1281,124259243827314),(1283,43435675607057),(1284,1121530461929537689),(1285,115462278439051),(1286,9187514494833447813320),(1287,11437373169657520209951),(1288,1121528812863414441),(1289,1121528814205984976),(1290,11806425149669825052697),(1295,14362001441),(1297,1080992561818869790),(1298,1135039063265132746),(1299,1121520564580032626),(1304,307042983687456028022492430370),(1305,623997044287575753677314777203),(1306,14020088512500852465771),(1308,1085494518957662409),(1309,1121523315976626377),(1310,63779392733266),(1313,2908499),(1314,3947895998738931843120),(1315,9335169526508390031475),(1316,1139547610761625714),(1317,972895730301067417),(1319,9150404801458388541468),(1320,127558852821063),(1321,9335169523759611019379),(1322,1378133375638200343),(1323,111838108835827811588161620),(1324,11806461178466844016657),(1325,132506923581645),(1326,13318999609771288756258),(1327,1139547610493157490),(1328,639009),(1329,8892371093253520957623),(1331,15435874337),(1333,127008761258150),(1334,1040450275608019079),(1338,1139534963089514610),(1340,562985691509030944),(1341,1139543212648112304),(1343,1085496717980688557),(1345,1044962122311057576),(1346,1121523315238314134),(1348,9335174026812368273522),(1349,1085496718383489169),(1350,1121528812594897041),(1352,202317723697256),(1353,1044962122311344342),(1355,3221569574),(1358,12322888959833724805151),(1359,32989308600346),(1360,1139547610493149365),(1361,1504258906229702735),(1363,292766963946749969),(1365,9335174030111171870889),(1366,65288746528717261354746001),(1367,97318256050320),(1368,129758144053347),(1369,1139544862318485692),(1370,562985691509047338),(1371,75264229273503114548084790),(1375,1121530462130856089),(1380,13097638680886774136866),(1381,1080990366620844074),(1383,13651153627726985224245),(1384,76171514199764863649734771),(1386,138548129792081),(1391,13208337187767973437495),(1392,1058473471284396146),(1393,2080587798),(1394,9298280537012527595635),(1395,136354006221005),(1396,1117020815256895700),(1400,1121523315305160857),(1402,1121530463137489065),(1404,13872514559911175979064),(1406,292766964819165209),(1407,517973337956999210),(1410,116009685147786),(1411,109416420787241579843117086),(1413,8892168412026620747834),(1414,14315123796898967068706),(1416,14905419607257672720418),(1417,819754099772031030),(1418,13208332681419566997559),(1419,9335137998015013798060),(1423,102265051004955),(1424,1139547611097047154),(1427,72845344589573134576918664),(1430,16106790942),(1432,1035946125889290374),(1437,9298276032309361516649),(1439,138554573168812),(1441,1035911480870232087),(1446,1080990366620844071),(1450,129207784546474),(1452,1121528813870399654),(1456,1085496717980573866),(1457,1504258906229694538),(1459,1062978719843827884),(1460,16107307089),(1461,1117019163639873575),(1463,98967590600734),(1465,98967590600768),(1466,1116991675178483832),(1467,1040455773099180166),(1473,1139539913509134509),(1476,1139543212648366256),(1486,1630362445917470779),(1487,124806650757288),(1490,1085494518957547689),(1491,1085466478122246174),(1493,1121528814205984944),(1494,1139547610761617589),(1497,9150404784419448447030),(1499,16980181180),(1500,129206710657163),(1501,3800421136337516027952),(1504,139104932765880),(1505,136903225057464),(1506,968374535332282392),(1512,126456051646503),(1513,9187564043226314096808),(1517,963872585039691799),(1522,11437373169657520111647),(1523,544971292731113504),(1528,8389328928),(1529,563012080190840864),(1536,123617129618052973334986786),(1539,29058531370),(1540,1121530462130839705),(1544,8855256872091256086551),(1550,544997681681326112),(1554,8892389092256384262289),(1560,1121528814205984849),(1563,891425031574052344718489354278),(1565,1396182408629731369),(1572,166033168457776),(1576,216195874005704726),(1580,1414189110893436978),(1587,1121528813870317752),(1590,614091105273031192835504939157),(1595,16980181173),(1599,13097638688034136662050),(1603,75263491412736369298186390),(1604,1080962878159519856),(1607,13208386729564038815799),(1608,1080992565912535083),(1610,10200817695),(1611,1245217),(1613,8855486620552029077654),(1616,1135043455740772441),(1620,1135035761441079339),(1621,1058470170803527819),(1623,1121528812326690992),(1624,1135039063265132749),(1625,9335174030110903435477),(1626,2914801757321091604502),(1627,126449676247070),(1633,9187564045425672847533),(1634,8120885328),(1635,1504264404861640783),(1641,238046415151126),(1646,1139543208419590174),(1647,9150638968851158327395),(1655,14315231909132372639788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561561 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245434d89d7102d 0x2fcc096417790ae 0xc0b6817700b6 0xf02003c123000e) (w 0x69c2fa85010412 0x18ec34283230786 0x17d202dc63d0c82 0xbbc21383830716)) (q (w 0xa5c15685650b3a 0x20c02d822904d2 0x260c4cb83550a96 0x237c37786b30dc6) (w 0x1c2413a85250cce 0x158c2df8a3d122a 0x1f644a1816d0c3e 0x1e343f087db0fc6))) (q (q (w 0x7ec285405b8faa 0xac1ed84ed0d96 0x32a45ce80670712 0x1ebc2928045002a) (w 0x260c424885108ea 0x2cc4c0412d84ea 0x153c2a582dd05be 0xab41078669141e)) (q (w 0x4b43e58223052e 0x199c32686b30dc6 0x214430f84750e12 0x212442e883d0f5e) (w 0xc091800700b6 0x6d428184e2825b 0x88414d808482db 0x252c4c480f901ee)))) (q (q (q (w 0x260c0b6884f1072 0x211c427847504ea 0x1c02d812d05c6 0x4b40e080030246) (w 0xc091800700b6 0x5ac5258ca0810b 0x172c40b412d883a 0x107420b412d825a)) (q (w 0x1ff422680a30792 0x88c14b86690a9e 0x27b419b812d0f96 0x214442b84751676) (w 0x2454377884910ba 0x4b638486e30d66 0x1bec427890b10a9 0x4b417185db122a))) (q (q (w 0x48c001805b010a 0x16040334007800e 0x1bac2bb82bf09c6 0xb7416f85ef0da2) (w 0xba202dc7090dc6 0x23b402d81990322 0x233a042c47513ce 0x1d343ac84750372)) (q (w 0x1f9a091c75f0eba 0x245434d87f313ae 0x152c16086fc825b 0x5b638486e30ac6) (w 0x5c00a87bb0f69 0x3dc3f3832301fe 0x1f343f5879101f2 0x1c48a869b0fee))))) (q (q (q (q (w 0x16fc309811f0006 0x114089846c800f 0x1f4a0bbc9150d36 0x232c06f847f011e) (w 0x1f8400381770f66 0x5fe00189150cba 0x1a6c0bf86710fb9 0x1f220bfc7e3122a)) (q (w 0x102442e41919326 0x23c465847e834f 0x1b7c01741b5804e 0x19740bb81b50413) (w 0x1c00189150d36 0x38c496816082ef 0x22bc650811308fe 0xf744dc844f01be))) (q (q (w 0x245434d80ef0412 0x69c07a81770ece 0x38e001800702fe 0x1a6c22a81ed0ec1) (w 0x38c0bf80f5122a 0x120c02380da82ef 0x31c23488f1028e 0x1ca41ee87d710b6)) (q (w 0x10740b58ca10226 0x1d9c42b80df0422 0x69c48a80e302ee 0x1c001817f01ea) (w 0x344022404781de 0x38e211881881b7 0x11c206dc0db0fad 0x11c01541138de6)))) (q (q (q (w 0x15605e8054808f 0x114191801501fd 0x5de06d87e082d7 0x8d407d82f1126d) (w 0x1854021807b0176 0x245437d865d0476 0x3bc0bb83a282ff 0x184c08f8003000e)) (q (w 0x10c02c41778b7e 0x16655183a9070e 0x4c22783810f35 0x216c06880db0eca) (w 0x3bc1ee882f0fae 0xcf405d805881b7 0x16fc34088150c2a 0x3dc26d88470f56))) (q (q (w 0x23ac083803e80b3 0x245434d88151236 0x20e42df86950c26 0x22bc1e488470f56) (w 0x3e402c847f1136 0x16cc07a80db005e 0x12242dc40598382 0xc02c40db8916)) (q (w 0x1660238177000e 0x91c0cb81cf0539 0x197434d82c911d2 0x124c306886b0ca6) (w 0x20e4171811d11ca 0x1c34085411d8f56 0x28c3eb8b31136e 0x20541ee8269023a)))))) (q (q (q (q (q (w 0x73c06d822a8217 0x1bec14f807d01b7 0x24fc4ee8a9f032e 0x42c53c891513ce) (w 0x36a085c2e304d2 0x65c37d80b5048e 0x279c49f89dd153e 0x42c0178a79122a)) (q (w 0x9a40bb82e300b2 0x16602380070006 0x1c3eb80a30c29 0x264c01740db81de) (w 0x1643d980db0217 0x114c3a840db927e 0x1cd420e848d13c6 0x36c05180ab135e))) (q (q (w 0xd3c3d98047000e 0x1643d9810b00b2 0x32c063801281b7 0x293c077892d0fae) (w 0xa1444e826d08fe 0xb8c4f38027011e 0xba009c9150cba 0x279c0ed80130322)) (q (w 0x11c02c80db05c6 0x1a6c36f80070006 0x76c009802f122a 0x16406d82e313ce) (w 0x1e0018007008e 0x13449686d30bbd 0x5ac00b87b48027 0x1e4407c80f70646)))) (q (q (q (w 0x245434d87cd0fd6 0xc00387f70056 0x4dc003c0070fce 0xfec57481ae802f) (w 0x85c1578183155a 0x8544cd8b730062 0x1eec1d5872f005a 0x1a04051824f1546)) (q (w 0x4942df81490d56 0x108c2c18c970fde 0x1ce43f38a1f0fee 0x5c0018865001a) (w 0x25746334003800e 0xb6c5e18bb6800f 0x7e447681c9051a 0x14ca00bc8d11712))) (q (q (w 0x11e468875b0b0a 0x66c39f80071389 0x2f4a003c4c3047a 0x79c30e88971542) (w 0x10cc659404d8986 0x130c0268533047a 0x1664de8724809b 0x23e2be82b50b51)) (q (w 0x13ba063c5850669 0x117206dc90d08c2 0x1ec2085ca111366 0xa2a08eca111366) (w 0x169445f82310822 0x185c4998a8b0f62 0x2a34028878f023a 0x14643e83ab15aa))))) (q (q (q (q (w 0x14f428784cd0bf5 0x3dc14d411d8a76 0x33c40940f781f2 0x5ae353846e819f) (w 0x23440fc83ab09de 0x130c3c687d51712 0x139421b853e82ef 0xf820c8c0030307)) (q (w 0x36c5ed81f90566 0x1f540c8861f08ce 0x16620bbc00302ee 0xc3e88177011a) (w 0x64651d848e82ef 0x12fc30b83f50829 0x6440c1419b92be 0x13400341a788f2))) (q (q (w 0x11e40d38449000f 0x14120d3c1770006 0x1f442a0804b1616 0x2bd444b404b8d86) (w 0x6be36185791642 0x1c04039855113f5 0x130c15383ab047a 0x69c02581b5835e)) (q (w 0x27c3e8800302ee 0xcdc20e80208097 0x1a0c35383a71112 0x199c48688f28043) (w 0x23440fc83ab0042 0x642010c50d1712 0x60c261802108f2 0x5c23c80068043)))) (q (q (q (w 0x330c00540078986 0x11e427681f907c2 0x12c01080070892 0x1b6c0a0400b8006) (w 0x8634e8816802f 0xa341f04017802e 0x23a42e8817783f2 0x1c32e88170323)) (q (w 0xc0058017122a 0x259c24740078096 0x1b6c2d7827f0502 0x2e00181010006) (w 0x20c43d184550549 0x136c3868090802f 0x36c36e41018992 0x814449852f107a))) (q (q (w 0x4040e0c3b1034f 0x49a080c003095e 0x4842d6886b0ac2 0x2a1425580a30506) (w 0x136c3868437068a 0x82c3a18091024f 0xec41d7883110ae 0xd4409341db89b6)) (q (w 0x82c3a180910e1a 0xc26d883110ae 0x121c06d816a8123 0x244093c205034e) (w 0x12c001810103b6 0xa92048c00b000e 0x40641887a30e1a 0x8e20b5c34b0bad))))))) (q (q (q (q (q (q (w 0x132408040a5814a 0x70402580070006 0x406005804b095e 0x7ec090886b01c1) (w 0xf431680a503fe 0x215c0b5874305c6 0x9a43d188311922 0xe9a052c479092a)) (q (w 0x121c06d868314a2 0x2941d88205034e 0x24408084790416 0x1c02580030016) (w 0x2ec12e81d68017 0x1e8c41886151236 0xac48a869b13ae 0x1c025800b005e))) (q (q (w 0x251422a88168017 0x245432e873d05c6 0x12c003800b1022 0xe6c6188072800f) (w 0x2e1ee8a630bf6 0x2341ee8639085d 0x10dc2a1408d8006 0x232048c32b065a)) (q (w 0x128a046c0030016 0x1a94535833507b2 0x4644ca815f0312 0x78c1bd83811116) (w 0x11f44f989ff13ea 0x5a070c1b5014b 0x123c2648a5f01ba 0xec409340178006)))) (q (q (q (w 0x5c05282690236 0x1c046800301c2 0x6bc01040178096 0x11544a288f68043) (w 0x23608c841d040a 0x2044046846b102d 0x29400b880f0042 0x1e001804b000e)) (q (w 0xa242998caf091d 0x2ec339803e802f 0x5c01780df16c6 0x182403d871703f2) (w 0xac233806b09de 0x1a0430f878d0faa 0xcd200bc7d90b7e 0x11b420e895b0df2))) (q (q (w 0x256c19a40218512 0x296c025c2890c2e 0x7e4010408d8902 0x187c3c687d509de) (w 0x2a72010c9150d36 0x15840ca84750836 0x10840aa8abf0d7a 0xcf420e841f084a)) (q (w 0x246c010802f01be 0x1a0435980170fc6 0x16fc384869b0df6 0x164c3ea87d9122a) (w 0x3c200bc0030a4a 0x864bf8b1703ba 0x7fc0fd82dd0245 0x13b44f3812b1306))))) (q (q (q (q (w 0xa3448a865d04ea 0x123c21b84cd0b5e 0x842d9852508aa 0x29600b80030902) (w 0x115406f8759007d 0x3e40a881070203 0x182430986b301ea 0xbc2df87090056)) (q (w 0x2832052c017014a 0x10dc4ad411b87a6 0x13b40fc86f88247 0xc091811b066a) (w 0x46e00380a5002e 0x107401f808b1079 0x245437d865d01be 0xfe01f80de824f))) (q (q (w 0x182407c8107024d 0x184c35981510056 0x46c01785bf0e12 0x1c0018017014a) (w 0x1d0c05484f8802f 0x8140ff81fb1062 0xac233846109da 0x187c32e890d06c6)) (q (w 0x5c04f8003122a 0x50c30a40a5800e 0xfa08dc5bf0d02 0x46c05d825d1062) (w 0x184c3048615023e 0x1c2435981510b7e 0x5c04f80a5005e 0x24bc30b4017800e)))) (q (q (q (w 0x88407b409f8282 0xb8c407898912e2 0x7ec04f8817011a 0x1f44276811f03f2) (w 0x187c48685bf0c26 0x2024406806b0e36 0x14f2046c7950006 0x6c42998b61099e)) (q (w 0x31641638c87101e 0x88416e82b3028e 0x2c7c066873b048a 0x28c05d80ad03f2) (w 0x1f4430a84ed023e 0x17dc48685bf0c26 0x2024035871b0c3e 0x23401787950006))) (q (q (w 0x191c48a865d0902 0x9f200bc007002e 0x1ba44dc80d101aa 0x2782046c3dd0fae) (w 0x107427e810b03ca 0x245c34d846d0b6e 0x3bc08f860d10d6 0x157c2b087e3011a)) (q (w 0x47423f867b0276 0xeac1d987171616 0x22fc2f680730fba 0x99a04fc3dd019e) (w 0x5fc15987e308a2 0xbc30a802b17b6 0x1f543c687d9013e 0x15e436d85e0813f)))))) (q (q (q (q (q (w 0xcdc47a40a587ba 0x28c06880d50cc2 0x112c3eb89b906e6 0x1cc402840ad87ba) (w 0x32a2028c3ab023a 0x86c16482cd05c6 0x294028847f0abe 0x114c37b405187ba)) (q (w 0x14418b81030bae 0x183443586530cba 0x1cc05680ef023e 0xf74067887d0bda) (w 0x18240804051813e 0x2ec0a8825d024e 0x119c30486b301ea 0x14401787090056))) (q (q (w 0x5c0038003013e 0x1e5c009847e80a3 0x1f5c04680d10ec6 0x203a009c0a5019e) (w 0x17740dc81f9023a 0x21ac329865d0596 0x14cc08f87d10c1a 0x4c07783f10e36)) (q (w 0x1f44052881705c6 0x1b6c1b0401390fa 0x1f42046c3dd0af2 0x2044046881717e6) (w 0x134a009c0030026 0x123c433843f0562 0x11fc0ef89f50f4e 0x1a600180690282)))) (q (q (q (w 0x6dc0f781070d5d 0x7fc0fd82650372 0x1a440b82e314f2 0x164c292806b0e36) (w 0x1e543e8880904d2 0x1acc2df86130c3e 0x5c009802f0e12 0xc0038051101a)) (q (w 0xa344058944800f 0x1f4400189a104c6 0x1c408810f1022 0x1e00b80510fa2) (w 0x130c02384790099 0x5e00383088027 0x11e37f87230831 0x105420c83d30f31))) (q (q (w 0x2822028c48d009b 0x2e9437840698af6 0xec52d8335098a 0x2b9c445403b88fa) (w 0x27e21f8882811b 0xc7a056c8b70f9d 0x3362a7854b07d6 0x1ee2067c43b0831)) (q (w 0x1f1448a869b13ae 0x884172898881a3 0xbc083803e81ab 0x3de266867481eb) (w 0x406112821f0111 0x1040e780e70e0d 0x2cc05c88fd0c66 0x244c1d58058820f))))) (q (q (q (q (w 0x16606f85f5083a 0x1e0202fc3df00bd 0x1dd42df88df13ae 0x43e2f783228217) (w 0x135a08ec2f304a9 0x3450f412782b2 0x50e26683348257 0x31e26480c70b55)) (q (w 0x54621181a908e1 0x12bc46883ab1989 0xf420afc42312c6 0x11dc05b83eb1486) (w 0x2c5420584070b3e 0x190c35a86950dde 0x152a0b5c6490c96 0x18ca0cac48b090a))) (q (q (w 0x5c3b741a7840a 0x26bc00f41a98f9a 0x6d61b2840e835f 0x1dcc03481430b5d) (w 0x1a428788d88287 0x70639d871b0286 0x14cc46c80f70a79 0x546470815081ef)) (q (w 0x232a0ebc30116dd 0x57c303415182a2 0xff4237415f8846 0x197434d86fb0bba) (w 0x2b840d08a8283b7 0x218a0d0c47d035a 0x3ac07282bb033e 0x31e06385ae81cb)))) (q (q (q (w 0x132c03241ad8ee6 0x776102852a80cb 0x30220d4c5750351 0xad444b41df8ee6) (w 0x78e3b98c6715e2 0x6420f6cad10829 0x210a0c8c9150cba 0xc4b741118222)) (q (w 0x82e0a682528413 0x84627f82ef0571 0xb6c52484fd0d45 0x1b5415c42218c4e) (w 0x98c48a828f05de 0x88e60e82051342 0xedc37d823f17e1 0x89e38789150776))) (q (q (w 0x8c627f8c1d040a 0x1dd211cc3b706dd 0x8f63b887810442 0xbd211fc6c908ad) (w 0x29742604251843e 0x7540ff825084a7 0x19344f388ed04e6 0x7ec45441d58c3e)) (q (w 0x185c1fc42518366 0x14643f2819f035a 0x129c0ce8bd3135a 0xbb4373419d8986) (w 0x245432e831511da 0x25a20cfc7090d66 0x7fc31042558526 0x23b4139827705da)))))))) (q (q (q (q (q (q (q (w 0x193448a865d062a 0x66454b425b8c3e 0x97614c817312c6 0x1f7c345835713bd) (w 0x452132c1fb1622 0x9a418441158f52 0x5640a98b5884d3 0x566126821082a7)) (q (w 0x166a108c2370829 0x5c454b423785c6 0x1ed400b876c849b 0x1064017426d84d2) (w 0x46c051841d066e 0x1dc42ec85cb00e2 0x46e3f9872f0fce 0x1dd41d882050389))) (q (q (w 0x9b408d80070f02 0x1c59685d2800f 0xf9a08dc0030ee2 0x19fc10284a5095e) (w 0x7163b885c911f2 0x46c0018b2d0eea 0x1b208dc0030f02 0x2692036c6d913aa)) (q (w 0x4ac19e81670792 0x90c12c800e84db 0x1b413680a30516 0x2984092804f12f2) (w 0x325c1598a6710ca 0x27bc2408269049e 0xdcc08183e4801f 0x3c3e781b910de)))) (q (q (q (w 0x219400689ef00ae 0x28ca007ca670aea 0x90c21f828b08ae 0x324016899b01d6) (w 0xacc4328125001e 0x9a4003824f192e 0x8bc572400f8236 0xcd414584d508b2)) (q (w 0x21644ed86d90066 0x3c0628099190e 0x325c1598865024a 0x46c1348007049e) (w 0x29843978070801f 0x13f44f44033800e 0x6e423987cf09ea 0x15d40fb84a10362))) (q (q (w 0x13e0958a61067a 0x155202bc45904cd 0xdcc10d89dd01de 0xb8c2e4867f10c2) (w 0x16bc09f855e80db 0x5240b3841d0792 0x1ad419e828b0146 0x1b42f540998b92)) (q (w 0x219464b812b00ae 0x2ad440585ea80af 0x86c02b87cf0372 0xdcc02781710132) (w 0x1ad4007803310c2 0x17244a688f90cfe 0x15d453382b3067a 0x4ac5308c9710ca))))) (q (q (q (q (w 0x46c1348007049e 0xce2c18006801f 0x9a412786cd0e19 0x325c08d838f001e) (w 0x1e019800710ca 0xb4145899b0485 0x49400481890192 0x2362004c269049e)) (q (w 0x2dbc27e8aad07ee 0x1e1c0108371160e 0x1dc43b784810a0e 0xb4064899b174e) (w 0x260c134876d008a 0x1e140038275122e 0x2594017400f8006 0x1c1d5853312f6))) (q (q (w 0xc42488c6c8067 0x1d45b78023155a 0x2c9c0078033042a 0xb4064899b174e) (w 0x1db43c28007008a 0x3b2007c2690006 0x131451c80351526 0x2dbc22b82ab013a)) (q (w 0x1d5c2c68a4708f2 0xc00382690eda 0x8c18181d68047 0x245437d85070f0e) (w 0x1d5c3b8876f0f0a 0x9a4001876d001e 0x8dc3c34023800e 0x1dc43bc876f04d2)))) (q (q (q (w 0x18c11f402d8006 0x6e400385c911f2 0x6e4016876f003a 0x3c3b78023003a) (w 0x81c03b400f8006 0x24f43c288ed03f2 0x1dc4003800f0047 0x51c011400f8006)) (q (w 0xc3b88007001e 0x10b42138368801f 0x1e0c14f82a305be 0x1e1438586090392) (w 0xecc10187790ed2 0x1dc43b787130eea 0x43a007c00f0006 0x237c14f82a303f6))) (q (q (w 0x1e142df89e70392 0x1dc417087790ed2 0x1d2c00187750ede 0x2a7a007c003001e) (w 0x7cc11d830f0086 0x3043018005036e 0x1a5448688eb00fe 0x9a42df861f0292)) (q (w 0x11421180150256 0x1dbc134876d0f0a 0x4ac3ba87710ed2 0x364001877d001e) (w 0x5d200ac00f192e 0xc4c257847903f2 0x1c3b8896302be 0x1e1421189150cba)))))) (q (q (q (q (q (w 0x9345bb40238006 0x343e784790372 0x2d9c239816c805b 0x142427e81cd03a6) (w 0x17ac10481850b72 0x2401684db0e0a 0xa34188829f0546 0x1dbc3c285250046)) (q (w 0x4ac3b887790ed2 0x187c2fb89150df6 0xc2c18865001a 0x6242534009800e) (w 0x57c2578479005a 0x24187830d12c6 0x1db43b8876f000e 0x1e14095842304d2))) (q (q (w 0x7fc11540098006 0x2914125808103f6 0x7ca011c9891296 0x243444a8023061e) (w 0x22e2011c1b90c3e 0x2400e80230622 0x1dbc3c282690846 0x243409587710ef2)) (q (w 0x5400780030c3e 0x842001c00f192e 0xacc21d83ff0052 0x229c07c80f50013) (w 0x187c01586090146 0x1f9c3da800708ce 0x5c3e687910fd6 0x37a007c00304d2)))) (q (q (q (w 0x182405480f906a6 0x1e443e685d90056 0x3c39b87e70fd6 0x91c518400f802e) (w 0x13a402d83751312 0x2c1c0dc808509c2 0x840e6877f1232 0x1c29285b30a62)) (q (w 0x1de43b4876f0b26 0x260c3be87750ee2 0x12042e486b504ea 0x1cb45e28008802b) (w 0x17440fd82c48013 0x54052402394f2 0x237c32e80230f0e 0x1dbc2df89150e8a))) (q (q (w 0x1dd43b887790ed2 0x3c134876d0012 0x22a004c0070006 0x832011c5210ee6) (w 0x3544c481eb037a 0x1cb4011877f1232 0x17440fd81ff058a 0x543c382e314f2)) (q (w 0x1de43b4876f0902 0x1bec34d865d0ee2 0x32dc13a8983122a 0xbc3be87750006) (w 0x123a00ac00f0012 0x1c298851b03ca 0x25424f40238006 0x174448d81ef083e))))) (q (q (q (q (w 0x1e1c53c823701be 0x61c38980150046 0x1dbc003852504d2 0x1df43ba87710ef2) (w 0x1a6c32e802f196e 0x172435a867f122a 0xba004c00f0012 0xa8444c8071080a)) (q (w 0x1c643f383b30bb2 0xc00480070026 0x60c0ec802e801f 0x182407c861311be) (w 0x1e44003802b0b7e 0x6aa00ac7e70fd6 0x3c00a40239236 0x5c00180090352))) (q (q (w 0x1ed400580e0801f 0x9a400780170fce 0x2e0048003000e 0x1c298813d03cd) (w 0x3c0c88786801f 0x1dbc0018009000e 0x79a007c00b0ee2 0x130c29889290e02)) (q (w 0x271417f8532802b 0xb8c5538713174e 0x1b0c0dc80150f0e 0x1dbc3b8800f003a) (w 0x9a4004800b0eda 0x126a004c003000e 0x11d45ce81f90a72 0x15d400387cf015a)))) (q (q (q (w 0x1dcc4ad870c8017 0x1c010800314b6 0xcf455183ab0016 0x120464b886514ce) (w 0x9d44c185bf0d02 0x187c48685c90d6a 0x2e0048a610256 0x93c64b86cd09c9)) (q (w 0x2c00982690012 0x1c32005c003000e 0x325c15981430656 0x2c134824f10ca) (w 0xc0048583000e 0x1e14f881c8007 0x2be2004c2bd0005 0x213c428883512e6))) (q (q (w 0x2e48a86ef0f86 0xa007c2f90005 0x70c001401785ee 0x860e38002803b) (w 0xa014c84d0005 0x414001402d8212 0xc616c8002805f 0x8b2019c009037d)) (q (w 0x2411440358012 0x13e1838002808b 0xa02bc2d70005 0xb44001405b859e) (w 0x1b617e800280c7 0x197a03ac2fb0005 0x282c00140818012 0x22e5138002810b))))))) (q (q (q (q (q (q (w 0xa04ac00914a9 0x2ee40014099975a 0x2a653a8002814b 0xa056c00905e9) (w 0x2407d40c18a2e 0x3266128002818b 0xa06accab0005 0x2e0c00140e1904a)) (q (w 0x3b600485e881d7 0xa07aca7f0005 0x242b940f98a22 0x40e0e5800281f7) (w 0x19aa001c0d30005 0x240bf40d38012 0x41e0048106820b 0x752084c0090d41))) (q (q (w 0x2412d410f8012 0x1fc4b5854e8013 0x123a03fc0b300fa 0x226c2c8411b936e) (w 0x152209eca030cf6 0x4fe4b587cb1766 0x1dc20a4ccdf108d 0x1fba0b3c76d17ce)) (q (w 0x1fdc3da87e700aa 0x5b62a3881480ab 0x1d2a0bac1670f09 0x1b5c3b887871382) (w 0x111c09d417f8f0a 0x61647f83148277 0x17120c3c02f10c9 0x21ac4a6865d0a5e)))) (q (q (q (w 0x2d0c33441898c22 0x64638485f104e6 0x1ed20d4c3d50fd9 0x7c39c87710a3a) (w 0x6de1ea87f28357 0x1e045a6888d17c9 0x23e421c8aca8373 0x6f60d887ed0b92)) (q (w 0x1ed4083c107023d 0x5341ea85d90fde 0x184c18284db0352 0x41c30a41bf8b7e) (w 0x1ed446687f0820f 0x1220e1c7ef0fee 0x71e102820b0b8e 0x23e448a86d50386))) (q (q (w 0xc140db85c90d6a 0x110a0e1c1bf036f 0x12c413c84b50a8a 0x1fbc3fb80bd02f6) (w 0x17c448a86ef0ee2 0x69c3be41cb8e12 0x93c09581cb026e 0x74e38281c28397)) (q (w 0x1fdc0bd87391271 0x6e42e486b50fde 0xc20eac7090be2 0x76616d81d78436) (w 0x211c14b843d0cd2 0x93c09580bd034e 0x221c44841e5840a 0x93c0dc81d503ca))))) (q (q (q (q (w 0x17c40e1800d0256 0x74c48a87090dde 0x136c08341bd837a 0x1dc42df86130387) (w 0x74e3da87ef0f22 0x2f439b80cf003d 0xcdc30a80a30156 0x1ed40bd81d3068e)) (q (w 0x33e0de87710fde 0x172447c820b0021 0x245436a82050b8e 0x31243b64011819e) (w 0x172447c80110efa 0x1fd2008c0cf040a 0x1d0c05e801f1066 0x7464489231162))) (q (q (w 0x1f143c081bd0362 0x4422887f3169a 0x17043b989b4819f 0x40c49184f30e86) (w 0xe412080cf0062 0x1e040de848108a2 0x443f98b4d0f8a 0x2e41758088819f)) (q (w 0x16f44f381ff00fe 0x94430d810f11da 0x1b8447c86b50772 0x44442582750b92) (w 0x210c5a687f3019e 0x1e8c41887810f8a 0x6f42c985b30022 0x1fbc3c881068023)))) (q (q (q (w 0x33e2df861309b6 0x40e2e488f90871 0x245436a81c7019d 0x1ed2087c5c911f2) (w 0x71e3c487bd0092 0x8140fa410f821e 0x7563b8817b03a7 0x23e4087877d0eda)) (q (w 0x1a34066410f8b92 0x2f404480ff043e 0x6ec30a807f0172 0x14b44cf869f0966) (w 0x1e443f587f90fe2 0x7962e486b50fde 0x79e42081591091 0x81410585c709dd))) (q (q (w 0x245436a861f03ca 0x1b840e385c911f2 0xe843ba41c784ea 0x24640f585b11386) (w 0x1dfc3c3877102f6 0x1b540e3877d0eda 0x43c13a89151306 0x87c1478272821f)) (q (w 0x1e043d181c2838f 0x94412a819e8387 0x70c088c1111096 0x23e435a85f1038e) (w 0x16fc2e487090c26 0x210c42b8b4d0fe6 0x43c3d188310f8a 0x460de85930022)))))) (q (q (q (q (q (w 0x23f40d881e90061 0x1fbc0bd82790436 0x2f438485f10902 0x43e127812b026e) (w 0x1df40cfc1a70ee1 0x43e1c7824f021e 0x12cc13c83430201 0x14b40bd869f03d6)) (q (w 0x1fbc3f587f90fe2 0x93c09580bd026e 0x1c242f885c90d6a 0x5ec65b81ea8203) (w 0x43c080877d0efe 0xe3c127812b0e0a 0x18c52940118022 0x44240897f0a1a))) (q (q (w 0x87c2b38398834f 0x185403f80b90112 0x14b40bd84b70772 0x1fdc3da87eb0fe2) (w 0x172435a87710fde 0x16720dec7090dc6 0x10b435d8567097a 0x10c06f82e70642)) (q (w 0x13f403f84e309ce 0x7bc5298615023e 0x2f9c42082db03f6 0x5e40b98297055a) (w 0x184c0a58b6b02f6 0x2454377865d0b7e 0x1c2437185c90d8e 0xba424380888297)))) (q (q (q (w 0x41c03f80b903fe 0x16fc30986150c66 0x1c242f881c70dc6 0x7a647e8179829a) (w 0x2e4104c08903ed 0x23040c78277044a 0x211c4208699052e 0x52c0e381e91052)) (q (w 0x172447c85250252 0xc520a5c7090be2 0x294c16d81c9000e 0x2bfc03384fd0712) (w 0x1e48a865d0b66 0x152a0e4c1ef01b5 0x30c2b3863d01a6 0x6419e8089000a))) (q (q (w 0x197430a87b900fe 0x1e2438486e3122a 0x12dc25087c30376 0x187c3de81c9093a) (w 0x1f042e486b512d6 0x25ac3e487c3000e 0x30e0a587890f82 0xb6c069c1b103ad)) (q (w 0x24640bd800704e6 0x1e143bf86d70666 0x30c3b4877d0eda 0x69c38485f1037a) (w 0x7e453d40078022 0xf1c24787ed12ae 0x25fc52d85310362 0xb9c35d40c381ea))))) (q (q (q (q (w 0x63c30a81bb186e 0x5ec0948b730772 0x1ed43c887f1133e 0x1ad429287710fde) (w 0x5ec0f4414b8b92 0x7c15b83fe834f 0x119c25680bd0e82 0x69c0e4c699101a)) (q (w 0x8d467741a78252 0x2bfc033817d0712 0x75e2e488f903ee 0x7ac61b83410861) (w 0x7fc0fd81d703de 0x119c4ab807b01fa 0x25ac3e181410056 0x69c3c487c102ba))) (q (q (w 0x1ad42c985b30a4a 0x4a466e41418b92 0x30c0a581410eda 0x4424080070b26) (w 0x184c2308106800f 0x30e2e488f90b7e 0x2dcc37680930061 0x136c06140939056)) (q (w 0x5061ae8114820f 0xab40c7898d0b3a 0x1fbc34c8563052e 0x1e7441488471092) (w 0x245432e86ef020e 0x4407a80070a4a 0x5042cf414b8902 0x197437782ad0b3a)))) (q (q (q (w 0x6c447e4141852e 0x69e10d8031031f 0x1c2416d85f11182 0x1b5c3b8817b13ce) (w 0x52e0a5877d0f0a 0x10c2ce83a90be5 0x1ef414d84970932 0x10401941d78f92)) (q (w 0x152c0eb820d83ee 0x2c34314863b008a 0x47c06d807b03f6 0x1ef43c484db0c2a) (w 0x1a04309861f0f6a 0x23e448a86ef0b7e 0x11638486e30b92 0x2ecc48a865d132e))) (q (q (w 0x1db43e587b50f92 0x52e003814b0f82 0x75e10f829104e5 0x39c107848702b5) (w 0x6ec0d98475191e 0x23f4061807f0172 0x1ad447c861508c2 0x5ec0eb86e30b92)) (q (w 0x238a0adc7090be2 0x2e40cc81bb01fe 0x185431988fd00fe 0x5ec24e87090dc6) (w 0x213c108c5c90d6a 0x14940ad87ab0292 0x1aec343831e8293 0x24c41f4835d097a))))))))) (q (q (q (q (q (q (q (q (w 0x9bc138898d0b3a 0x158c48a86ef02e6 0xa640cc859c842b 0x75c0fa81f70112) (w 0x1fc05c8229842a 0x16fc3098615133a 0x172447c89150dde 0x20a438486e30be2)) (q (w 0x211c42485631082 0x16720a4c5250292 0xd043ba422b890e 0x75c11288fd0112) (w 0x5ec107896d0a96 0x25bc3c2877f1232 0x1ad40a487790efa 0x1c2437185f10b92))) (q (q (w 0x3ec12486fc8293 0x640f540838106 0x47c07e808302fa 0x152c2df86130c2a) (w 0x2ecc3e187090dc6 0x4fc3e5896b0f92 0x5243c487c10eda 0x440a587090dc6)) (q (w 0x41c0e44083800e 0x1204008808301ea 0xdcc1d2877481f7 0x6c44c384fb0756) (w 0x1df431988fd03f2 0x120407d85bf0d02 0x84207dc0110106 0x23e423080c308ea)))) (q (q (q (w 0x4fe29280c38b92 0x1c344be414b8b26 0x12bc146852d13ce 0x10541fa85a70b56) (w 0x7c3a081230876 0x18544ce80a30156 0x172435a85bf0c26 0x6cc12941238296)) (q (w 0x52e31988fd0332 0x323c4b68357159e 0x1df43bf87871232 0x1b8c09187690ef2) (w 0x3ec2e487090d6a 0x20c2c980070a4a 0xeac2e740fb8022 0x187c06d81f90a7a))) (q (q (w 0x1ef43da85bf11be 0x1db429280f5156e 0x92418a87b48247 0xa6c2b5854b012a) (w 0x245432e87bd039a 0x1431e87090dc6 0x1ed204ac78902fa 0x2c4c21581f909de)) (q (w 0x195a0bec7bd0f12 0x641ab819901fe 0x3fe0f582e903ea 0x3f407f809502f9) (w 0x149430a811f00fe 0x187c3e587890b26 0x172447c85bf0c26 0x25ac3e087090dc6))))) (q (q (q (q (w 0x1db43e581230f86 0x1204003808301f6 0x1fac10940078022 0x23f41888197039e) (w 0x14942c180610c66 0x87c0a7827700c3 0x2f438485f104f2 0x1c127817b0256)) (q (w 0x20e0038a670022 0x4ac3c286d702bd 0x325c3b9827a812b 0x25452d858310ca) (w 0x25624080f516de 0x9dc05b80890771 0x1de40eb820f0dae 0x1c242f885c90d6a))) (q (q (w 0x2de0bd81eb0686 0x3ee3bf84630ee9 0x93c041877d012a 0x1e00880070256) (w 0x169c13b80a31935 0x5944018617051a 0x95c2d540118b0e 0x2f941468bc10b52)) (q (w 0x17c40bd8011003e 0x3e2008c5870e12 0x28540ee8741095e 0x144c00888430fde) (w 0x1c0df809909fa 0x4648a86d50cba 0x33a041c1690a45 0x184c0e140958206)))) (q (q (q (w 0x6c404a88430b7e 0x1c24080110106 0x1df40ea87808023 0x172447c80110107) (w 0x147c0db401181a2 0x1240f24095801e 0x121c0a687090dc6 0x33e2e486b5191e)) (q (w 0x6a4067815b10a9 0x5e40f8400b8016 0x1b8c2e488f903ca 0x1fca067c17b0e12) (w 0x1e8c41888570222 0x2540058593019e 0x1ad447c824502f6 0x147c423400b8b92))) (q (q (w 0x22b414b82db03ce 0x210c3f7820504c6 0x1b5432e800b0f3a 0x67c3c0400b922a) (w 0x44068800b0efa 0x5ec54b400b800e 0x25619d85c88023 0x2032067c95b0b11)) (q (w 0x3e63f7877d12ae 0x267405982710199 0x16fc309868b0c2a 0x23e40fb87090dc6) (w 0x2c3433683cf0b92 0x1c12280f91622 0x1df4414879d09b6 0x33c0ef40f98fde)))))) (q (q (q (q (q (w 0x2ac30a40cf8ee6 0x2d54067874101ff 0x1c24080f90362 0x26207cc77d0016) (w 0x2c00380f90a1a 0x1041b6803281f3 0x3e45f388468083 0x24540a041038fde)) (q (w 0x21242b1810303fe 0x20a43ce800b0a4a 0x40e07c88470fde 0x2abc2b083c50699) (w 0x14340788ab3176e 0xa5c081800f12fe 0x12043f780f9108e 0x3e6005800702ca))) (q (q (w 0x7640c84103820e 0x33c396829515fa 0x1c0c7848116aa 0x40c3b880f90016) (w 0x230400b81a6819f 0x1dc4067878502fe 0x19740bd80070206 0x3e438485f1122a)) (q (w 0x6c40fc8010819f 0x3e4067897f01e2 0x1ed2008c00b0902 0x187c3b687bd01b6) (w 0x12c11d801e819f 0xa6c0218a5b0f72 0x8343e087bd0902 0x136c30a811f00f6)))) (q (q (q (w 0x172447c85bf0c26 0x1ed458681fb0c52 0x2c0038245019e 0x443b687bd0f12) (w 0x1db41228044819f 0x1c06787cb1766 0x3c2008c0110f82 0x23e4008897f01d2)) (q (w 0x4600584810b92 0x6cc0dd81730b45 0x23e404a81f50c2a 0x1e7412280458b92) (w 0x51c19840cf9052 0x1d04079843b0eba 0x28c05582e7003e 0x184c30a899d023e))) (q (q (w 0x1c84074c79d0b7e 0x33c3f7806b161a 0x2c00382450292 0x21043be88290f3a) (w 0x2b415640f98022 0x3a4173884701e6 0x7ec3908615023e 0x1fbc0358b0d03fe)) (q (w 0x210407c85b3019e 0x9143ce88290efa 0x19742df8613000e 0x18cc056c011122a) (w 0x7fc0fd8968819f 0x1da43bc89190ee2 0x5242c980cf027e 0x2c2928007048a))))) (q (q (q (q (w 0x5ec00885c90d6a 0x30c29840cf815a 0x30e29281690b26 0xee411280190111) (w 0x221c0f588c104ee 0x7a43bc877f19ba 0x18cc06181bd03fe 0x5a4056817b019e)) (q (w 0x17c40058007048a 0xa6a005c0110e12 0x18540dd81b300fe 0x172447c809503ea) (w 0x1ef412287090dc6 0x2b63e1876d0f82 0x39c14d80190941 0x185408f807f01fa))) (q (q (w 0x172435a85bf0c26 0x7ec58887090dc6 0x25ac3e180ad0f6a 0x1e243de87c10eda) (w 0x1c12280110016 0x93c3198a668017 0x53c03040118016 0x17c4030cbe504f2)) (q (w 0x2f4533817b0e12 0x2c127812b048a 0x1dcc198407f800e 0x5c04e8785025e) (w 0x28c1e6886502be 0x1c2438985f104ee 0x1dc40bd82030622 0x494003807f0efa)))) (q (q (q (w 0x2c127812b001a 0x5ec03040178022 0x17c409580bd14ce 0x2dc37340618e12) (w 0x24643b8817b04a2 0x1da43bc877d0efe 0x172447c86b500c2 0x1c1228011002e)) (q (w 0x1494005824f0256 0x44087800a8023 0x2a00bc00b0e0a 0x404005406194ce) (w 0x441c780fb002e 0x93c00b80610256 0x72c0dc40618016 0x17c4030800f0a3e))) (q (q (w 0x93c00880170e12 0x1e003800b0256 0x502005c02b0ed9 0x14dc003400f8ac6) (w 0x7c025817e8023 0x13ec1b9823b005e 0x1c47e81b116aa 0x1dd448a865d0902)) (q (w 0x103200bc0110efa 0x5c005404b834a 0x20a00bc00701de 0x5c2e488f90022) (w 0x337200bc01701a2 0x74c3c080f51196 0x24542e4865d11f2 0x1fe3408cc680c3))))))) (q (q (q (q (q (q (w 0x1df40bd80610ee1 0x4600b84810022 0x4400385370ed9 0x89400c80e68023) (w 0x52c14b88c104ee 0x71c0fa82051622 0x6ec30f864d121a 0x1acc64783570772)) (q (w 0x1dc40bd81eb0e12 0x1df43b487790efe 0x2c00880070a6e 0x332005c00701de) (w 0x2244f5821f09be 0x1a043f587f30402 0x2f438486e30b7e 0x2cc0dd80050d12))) (q (q (w 0x2e430f890d08c2 0x20c458840118c2a 0x39c0088205038e 0x7dc0fa81bb0c5e) (w 0x185405c80b30c9a 0x4630f890d08c2 0xe745b9806d0061 0x5e21d841515e2)) (q (w 0x15342cf83c91209 0x91400b87f70ace 0x1bbc0f980450362 0x243423080a3122a) (w 0x187c453811f01de 0x1b8c0ca80bd003e 0x185405587370e12 0x10ec4b188008033)))) (q (q (q (w 0x12ac20c84af083a 0x4b445687430dfe 0x1974008817104de 0x7c05580a3122a) (w 0x1fc2008c615017a 0x44425882d0092 0x4630f890d08c2 0x7d4138826f0031)) (q (w 0x6630f890d0c2a 0x7e437f81fd0831 0x7c05180110032 0x7d200cc615017a) (w 0x24c5ba40459156 0x139c0218321048a 0xb6c08b84fd09c6 0x7bc2538315098e))) (q (q (w 0x3bc094817104de 0x1860ff81fb03f2 0x122c193868914ad 0x6ec04480050642) (w 0x7fc03081f7038e 0x67400c804503f6 0x245432e84790022 0x260c38486e30c9a)) (q (w 0x118405c80b304ea 0x187c453811f121a 0x1da002c615017a 0x25cc42781f90136) (w 0x1448a865d0bfe 0x2c0088479033a 0x7cc0d98318800b 0x1dc43b48205183a))))) (q (q (q (q (w 0x243448a800b092a 0x143c0877f0c3e 0x2dba008c0050eea 0x5c425384c718ee) (w 0x144396401988f2 0x9cc1128089015e 0x1d2c175801903ee 0x1934486877908ae)) (q (w 0x7fc094877f0c3e 0x18605184510ee2 0x221c03085470eed 0x5d40fc86c90666) (w 0x29643898479033a 0x245432e812919ba 0x4400580050ee2 0x18400c827680c3))) (q (q (w 0x1b24443861f0c9a 0x11e40ce817503f2 0x4a466e8a590e26 0x143b889150cba) (w 0x1062002c0110016 0x151c00f40118dfe 0x1854051815d0022 0x11e4005819d0f92)) (q (w 0x1406880050eda 0x4a40c68cdc800b 0x10a2008c0050ee2 0x51432e84af110a) (w 0x42a00cc205115a 0x191402640118022 0x22ec479406188a2 0x184443588f90cba)))) (q (q (q (w 0x184051812100db 0x1b44ce40778a1a 0x1b62868077003e 0x1de1c0802109ed) (w 0x1dc030847b01ad 0x262c24740778a1a 0x13dc1b983a50756 0x3c40fc81f30362)) (q (w 0x267430888f90cfe 0x1b43f38077003e 0x1428680110016 0xcd4031839080db) (w 0x25742c284011786 0x130c009875b0432 0x1b40ce8bab1426 0x2c00281290a1a))) (q (q (w 0x814023874280c7 0x2ac05e8045003e 0x187c30a890d0146 0x1b603180110016) (w 0x12b405180470e6d 0x1b43f380110c2a 0x1cbc23840478016 0x7c4ce886b0d36)) (q (w 0x4403687f7008e 0x264c00f404780c6 0x5c00e8b7280ef 0x1cdc21d877b15e2) (w 0xac25680a301de 0x2f422f40178c2a 0x1f9c3f98017003e 0x44005800500da)))))) (q (q (q (q (q (w 0x31a008c04700c6 0x28c00bc853051a 0x8140ae8451009a 0xec400c40478f6a) (w 0x5c35f81ad051a 0x574102804708a2 0x281a00bc7b90f6a 0x20fc38a84f706e6)) (q (w 0x2eac0098aab0132 0x1ee400b87c50a1a 0x443b6815d000a 0xf401940178016) (w 0x17c2f381270c52 0xfbc14f81d1116a 0x214c3028c510326 0x114402680a3196a))) (q (q (w 0xca00cc20509b6 0x188c31481810002 0x64c14f81d10bce 0x32d4429860518a2) (w 0x64089801e8003 0x1f1410284ef0d4e 0x1ed43de878902ba 0x200cc7b90f92)) (q (w 0x182000c4db1176 0x624a80010146 0x1a9c3e486df003d 0x407881f909de) (w 0x1e243b687b90032 0x2c00287b50f7a 0x600880170f92 0x2cfc002c02106fd)))) (q (q (q (w 0xdec06087930023 0x10ec45a8051123a 0x185405180ab0e6e 0x304008401780ee) (w 0x22d402886a906f6 0x81401c87430876 0x243405180ab008a 0x264c00f861f0c2a)) (q (w 0x25c3f94011802e 0x5e00087f90fce 0x82c418800f10a9 0x24342fe820503fe) (w 0x247c30f891512ae 0x125400880170033 0x152a008c0010016 0x7d413581b11562))) (q (q (w 0x98c27e85b5012a 0x243411182051342 0x1dc438486e30c3e 0x443b487870f02) (w 0x460058001092a 0x2f400f843b03d9 0x12b430a87370146 0x9840cd40178fce)) (q (w 0x2434051804503f2 0x5c03b861f0c2a 0x7dc0e78040802f 0x2e410a890d03ea) (w 0x176430f807b017a 0x1fdc3fc87910056 0x5c29284db092a 0x8600580010022))))) (q (q (q (q (w 0xf240fb82710a9d 0x1b4c4dc84730362 0x1b8c30f890d14b6 0x26343a340338e12) (w 0x14420e874912ea 0xce0518033009a 0xa5c2b1822b001d 0x47c07780328073)) (q (w 0x18542df80ab0c26 0x3a00bc01700ee 0x5c010400f83fe 0x5e00880010016) (w 0x8600580010305 0x2eac01784eb0061 0xb6c0fc874b0436 0x2bf447689c10cd2))) (q (q (w 0x1dc430f8667052a 0x32454581e28067 0x2704389874b0083 0x130c30f86670e16) (w 0x27c63340478ee2 0x1cb4023805f851a 0x11a019c4c30066 0xcc058804502ee)) (q (w 0x1dc401087770892 0x1e1c30f890d0022 0x8600b800b0002 0x1da43b8800f02e9) (w 0x3e3c289150ef2 0x149400b87870042 0x400584950022 0x215c02487f88023)))) (q (q (q (w 0xcdc0434017907a 0x1fcc39b843b0832 0x2c3414789c08043 0xea41bb82e7018a) (w 0x1d0c21d8419066e 0x11410288311096 0x2ac05980a308c2 0x199c34080210172)) (q (w 0x267400f8017023e 0x28c05585bf0c26 0x187c48684610c2a 0x1f9a00bc0010022) (w 0x5c40488110092 0x5e30f890d08c2 0x1fdc3f88a350fe5 0x6448a86fb0ff2))) (q (q (w 0x40058017092a 0xf417340178022 0x109c45a813111e2 0x12544e985a1083a) (w 0xf7c0558749107a 0x149402883851372 0x7ec05587490146 0x16fc46f829717ce)) (q (w 0x21743fc89150dde 0x185430f890d08c2 0x16fc309811f01de 0x1fac2b182288033) (w 0x1bbc32687f70fe2 0x2cc30f890d122a 0x1c343b240218172 0xce30f86671382)))))))) (q (q (q (q (w 0xcc147826f0411 0x2e4059884f1072 0x243430a804503fe 0x1140ff80390c3e) (w 0x185448a86ef092a 0x8430f890d08c2 0x1dac29284950032 0x267400f8a390c2a)) (q (w 0x6623c85bf0c26 0x205c38882291029 0x2e400c8809101e 0x125430a899d0166) (w 0x193448685bf0c26 0x149448a86ef0c3e 0x2c00b84790ed6 0x1dc200bc0110002))) (q (q (w 0x12543c08a230446 0x1e1c00887690016 0x3a00cc0170002 0x125400c85250ed6) (w 0x1e1c00884790016 0x76a007c0170002 0x1a9c4eb4011883e 0x1ed43de820501b6)) (q (w 0x1e2a00bc7b90f8a 0x1341ef850f000a 0x160ae841514da 0x244c4cb89d30465) (w 0x1429f87c91766 0x28c46f86670dde 0x16fc30f891512ae 0x1e240ae849508ce)))) (q (q (q (w 0x1ed429287b90f96 0x265c4954005802e 0x1ed430f866712ae 0x1f243de87890646) (w 0x1dac2df88df0eda 0x5c3e587b908f2 0x3c3b6800b000a 0x1b540ac40018002)) (q (w 0x1648a89a104c6 0xc52000c04f0001 0x7ec0ff82c50f52 0x2e32e869b0046) (w 0x2c3431181810411 0x104c3fc400f83fe 0x1e406240198fee 0xdcc021833f07ca))) (q (w 0x4341d889eb00e2 0x1e44095800d10ca 0x2b8c2df868101de 0x1f9c000812b017a) (w 0x93c000838f026e 0x218002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,942112),(1,131955824672880),(2,2535598340221989761007329571258400),(3,126456052269171),(4,20771499876441781772478166434222194720),(5,8356662271940369928425283883630617),(6,1761313),(7,411078879733990674340921124806412365611014),(8,4594123668697924133577592960190805970455380000),(9,9335174030110902853747),(10,9335174030110902599710),(11,1080963969751187487),(12,113648325319744228522917952),(13,5132046386646207308121320438808690),(14,15772000427),(15,14362787926),(16,131953610088479),(18,1058472920454586482),(19,118209714733110),(20,98415552807026),(21,2147737626),(22,1269899),(23,1286299),(24,103366039781530),(26,1378164161628233746),(27,1121515066619011186),(29,1085496718316191858),(31,1837523629387644960),(32,616566986015765835068709478545),(37,7261949482789720653150695157325846),(39,183),(41,63473070155292609173970966),(42,103372308198039330067316767),(43,1400987),(44,72846303991413845055160352),(45,1548467),(46,945840589512499232),(47,9187564043776405217337),(50,1121523315976618153),(51,58830449360938),(52,1121513417552896114),(53,3689641567411534815249),(55,1396214294466838550),(56,5369356358),(57,945799907514777631),(58,12684992669),(59,963870379506663455),(63,1932106369461837903),(64,10537361542),(66,14094516363),(69,136904365744242),(70,9150643533480527052914),(71,1121523862712033394),(72,1121523315238314098),(79,1121528813937434777),(80,8389263392),(82,15772303499),(84,139103388999794),(100,1085496714423672977),(104,131953609588768),(105,103364428193835),(106,129207784521867),(109,15975330763532558139423),(110,833228058772643872),(111,720928),(112,139103456174248),(113,4464621020429662339104),(114,614083548195174838264646516872),(117,139103993348269),(118,282280554021248159845097685010),(123,9187564045424397779089),(127,30238717501465),(130,20771276769942791544706641363871195163),(132,282280554353289553171869614098),(138,20771459324013159049212607835098382370),(140,1139547610426310770),(141,139102651039894),(142,2535598341431173753980246311804957),(144,157232310509590),(147,9150666051473898553478),(148,139104395567159),(149,704545),(153,1837523629186318408),(154,118205150617623),(156,1134992873239355453),(157,1139547610090266738),(158,1135043460707573874),(160,4594123672187695309478365920875471600529719328),(161,9187564028380088311922),(168,42041724011791171932260833528505622560),(169,9187564043220945027206),(170,1769969634775760968),(171,968354193495605362),(176,74962293205176722878677106),(177,5111783787106199814651092227203186),(179,819721655856398366),(181,423331371335540864638721484565448774582327),(182,136345280954400),(183,60150102410084754279964678472482504744),(194,215421214094086426219935694879),(195,1269793),(196,710653753731583773532532113440),(197,626470506182407361891413753970),(200,1035911480937472050),(206,9335174030110903517366),(208,74962256311735307656568946),(213,8486466144287712608288),(215,972877585137418326),(218,7261719206000008070234621592002630),(223,9150666053678559313952),(224,5050916749439382585730167891755024),(226,1040393641698910238),(240,35737819283481),(259,136349643120670),(270,72544035075516254988255254),(272,76473745082646487886209056),(275,2535598340524442603884562377736224),(280,309519468376650186454691405856),(284,170161290326085189071523529513524093321250),(286,9335174029553294376990),(295,12214255649),(296,11142315362309909176365),(302,544983937114783785),(303,1139547609419292786),(306,31240868792888314689201333667581379725222815866914),(314,416),(317,75264524574524632911257745),(361,9335174026812032729202),(386,1117024661197291550),(397,30790016876566),(398,1085496718316462194),(402,127008760971421),(404,9187564043222757023858),(407,945799354604838929),(409,1116992767172804638),(410,14228750536),(412,391856603189739542),(431,968390482211733654),(446,1035946122064060530),(453,1630361895557537869),(454,562998336295403549),(455,16107044897),(458,116010691477590),(463,129208119345182),(474,9187537018878160076914),(479,1382623778508455942),(486,117659959230487),(494,14430134386),(497,14161174642),(542,35738154893360),(548,76171514199764864320847987),(559,508950190749900822),(562,4868347791147642144683789977378842),(563,43432857034774),(567,23622975520),(571,194621209395299),(572,15705333875),(574,129208120270962),(575,15705358563),(583,2072776),(596,68727060914236),(598,355814609279770649),(606,13282160193960348811304),(660,2434154103344120398951144307089448),(664,1139547611097038878),(666,76171477279255118197964914),(667,10402136095),(673,8523368657785053610098),(675,8120885280),(681,9187537010630480781426),(684,2072789),(685,134154512908402),(686,1099002567986659442),(687,124258908258418),(692,139104932798617),(700,139104933027954),(701,136905641074802),(703,139102516559986),(705,1179681),(709,563012083009577008),(711,3209985700643714891807),(719,1693419988130136120),(728,13577366650333239574593),(735,428),(740,424),(742,68727262290027),(746,1292580925502464031),(748,4295229462),(753,11807051200049700929566),(757,16912449569),(758,945818049456635935),(759,15089887040847405711394),(760,3449143),(773,4612194984013515423776),(778,2147737622),(783,432),(792,3691274262),(795,508963937866612774),(796,1121523315237953650),(806,3547447),(812,1035927979517337616),(813,80273610948638),(829,134155586953330),(831,3481935),(840,3449175),(842,3514711),(844,1035926881885814886),(853,396364600662482975),(857,3449191),(858,3481959),(871,1396172513092231190),(873,132506923409578),(875,100063678767134),(884,128107534303346),(888,8671014676762847412338),(890,481941790816591927),(898,2072609),(900,420),(902,1638557),(910,193522435817504),(919,16106790976),(924,126458199072832),(926,1441214007528095776),(930,35736879628313),(945,124259243802738),(949,76171514199766513923932342),(953,136903761952921),(971,80273610948686),(975,9298244509318241714380),(987,114912522731674),(999,15704342561),(1003,118207835979890),(1012,4169360520858424303638),(1023,7453178208505624264726),(1037,1121514514984001650),(1055,98967926169768),(1065,2398328957551801262102),(1071,16107307057),(1073,98967590600871),(1074,1277985),(1076,2941249),(1077,3383583),(1081,9335174016363585175666),(1082,2941215),(1084,3449209),(1087,16643981345),(1088,1058473471284658290),(1091,136351656124446),(1095,75264155635162102235725938),(1098,66528238829624),(1101,15168348274),(1104,12617969311018801094687),(1111,9298276030116244635762),(1112,189172077218226198),(1120,11437526296992653131814),(1121,21542600736),(1123,126457864577158),(1129,136904366006386),(1131,292766963208470545),(1142,35737886392352),(1143,1080990361923018823),(1146,118761685827698),(1148,3481903),(1149,292766964349452320),(1152,1292563332980850710),(1153,2066283055127843823638),(1155,292764764185214993),(1156,2066283061724913590294),(1158,3547439),(1159,1035927976699158551),(1161,1117010367546597430),(1162,413),(1166,136903627317395),(1167,9150666024531299672096),(1168,931039717331005828323848421448),(1170,194069171658822),(1172,1139547610493419634),(1178,12618608874393092939858),(1184,216193674982449174),(1188,129206845006024),(1192,1585335794150318160),(1195,6714970662938188447775),(1200,9150666024533648482336),(1201,66527433523256),(1206,1612345298024710199),(1214,9298194926832661831741),(1217,3416427),(1219,75264524660114467851730974),(1222,563016481593032760),(1225,47832447057951),(1227,11806479223652350337056),(1230,1288077325875019807),(1232,62126769504288),(1236,4169360520860639100960),(1239,118761685434482),(1244,14094540954),(1248,11806479192865420607517),(1249,13356005721448725102666),(1266,118761685311602),(1269,183626025787466),(1297,1080992561818869790),(1298,1135039063265132746),(1316,1139547610761625714),(1328,639009),(1331,15435874337),(1333,127008761258150),(1348,9335174026812368273522),(1352,202317723697256),(1380,13097638680886774136866),(1391,13208337187767973437495),(1406,292766964819165209),(1410,116009685147786),(1417,819754099772031030),(1418,13208332681419566997559),(1430,16106790942),(1446,1080990366620844071),(1457,1504258906229694538),(1460,16107307089),(1461,1117019163639873575),(1463,98967590600734),(1465,98967590600768),(1487,124806650757288),(1501,3800421136337516027952),(1512,126456051646503),(1528,8389328928),(1536,123617129618052973334986786),(1539,29058531370),(1544,8855256872091256086551),(1565,1396182408629731369),(1599,13097638688034136662050),(1610,10200817695),(1611,1245217),(1624,1135039063265132749),(1626,2914801757321091604502),(1627,126449676247070),(1634,8120885328),(1635,1504264404861640783),(1641,238046415151126),(1646,1139543208419590174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2561561 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x11e2011c7050001 0x219464a80338082 0x160c00684c30892 0x331201cc0230002) (w 0x12f435e8155075a 0x641ab82990796 0x108c355898d1142 0x1a5437780390fee)) (q (w 0x8c3fc85bf122a 0x40958a610fd6 0x41278525092a 0xcc22440198042) (w 0x4dc00c40218986 0x61c00040198002 0x660278019000e 0x7600e80750061))) (q (q (w 0x1dd43c080190389 0x1a011c019165a 0x1e432802f009e 0x82011c0230002) (w 0x1c143c340138026 0x13c36b4021931a 0x4c3c284230042 0x160c00c812b001a)) (q (w 0x8c0008c9710ca 0x182a000c001000e 0x6743b5400785e2 0x6619e804a8027) (w 0x2522010c2071351 0x19437883b50992 0xc6233891e8047 0xce000839f0bb2)))) (q (q (q (w 0x7e410180f70e29 0x1cec07f87b88073 0xd7c02b86d2807b 0x1ee2020c3dd0fae) (w 0x7ec00440439326 0x1dc2022c8ed0013 0x1cdc3f387b5095a 0x4d42334047992e)) (q (w 0x10a024c0010056 0x10e00f83cd08ce 0x10c64b80490079 0x81c06f403d992e) (w 0xa021c001002a 0x4021823d0042 0x1db414a8775192e 0x8601e872d008e))) (q (q (w 0x1e1c48a800b03c1 0xc6a005c7790ed2 0x422021c72d052a 0x2bf40f0819103f6) (w 0x5ec02180a70e8a 0x400580210efa 0x1dd43bc8769192e 0x1cb4023876d052a)) (q (w 0x151c66e4021807a 0x268400587810252 0x1db414a8021003e 0x11c01e872d0eea) (w 0x1e12005c04f192e 0x86286876d02a2 0x1de43b4800902cd 0x223a004c76d0002))))) (q (q (q (q (w 0x404883dd1372 0xc746588542807b 0x11f4469800b0876 0x2a2446980230002) (w 0x8e000847d009e 0x1d8c01280a50051 0x96000847d07ba 0x1f243e280e30f71)) (q (w 0x220419b8033017a 0x123c53588630346 0x11f41cf80eb0152 0x10e012801f0002) (w 0x244c3e282050719 0x2f43da874f0f96 0x41cf80430066 0xea019c025003e))) (q (q (w 0x18dc608403b8002 0x51c42f8b691282 0x5c458284af01ca 0xcd41a48a6b1102) (w 0x28941c0837b024e 0x10c019853507c6 0x23444d803b0342 0x11f40118025003e)) (q (w 0x2c000804f073e 0x38428a8a48804b 0x401b825f10e6 0x416985690016) (w 0x117c3cb40338016 0xc05280a30cb6 0x10ec1ee89af123a 0x10e000800b1036)))) (q (q (q (w 0x25b2023c45f0fcd 0x23bc421899d10ea 0xe3440b40498f02 0x11c3f482050eaa) (w 0xec409c873c809b 0x81443581890cba 0xa342d784af0242 0x146023820510a6)) (q (w 0x1442f18b2d1185 0x11dc1478c7e80a3 0x20c4024858f1282 0x1e043f987a3169a) (w 0x2eea028c00100a2 0x1dd4030cb2d040a 0x243c3b8878100c7 0x1342324065817a))) (q (q (w 0xdec3ff80ef043a 0x194028841d0ee6 0x10c00f84db0016 0x13606880250066) (w 0x1f9c0d583c90bd9 0x19603f86b680a3 0x2b7c25780dd0b5d 0x1dc43be877500ca)) (q (w 0x94021801f0c2a 0x243c031877080cb 0x7c0128065017a 0xa3c56440638086) (w 0x32d44818477039e 0x2f44ce85d51162 0x20445a688310092 0x43c087f30f46)))))) (q (q (q (q (q (w 0x10c00f84db00c6 0x1342298773004a 0x13da021c0d10016 0x10fc1cb87b700ae) (w 0x55a024c00b0ee6 0x206c1ee891d014a 0x12a026c0010016 0x183c34b86b90be2)) (q (w 0x1fbc39c899d19a6 0x2702031c0bd0fce 0x1d744be871d0022 0x1a6c00c88291092) (w 0x17c434886b30cba 0x484318860f10d6 0x1b4a008c0bd0672 0x7040a18217107e))) (q (q (w 0x235c0c2871b051a 0x40088bd10272 0x7c05e800b01b2 0x32434c4011809a) (w 0x241c2c7817b0cb2 0x114c0a1828d056e 0x7c05e800b0002 0x7c0318011009a)) (q (w 0x24942374011809a 0x23ec0fc89870756 0x4005803705e2 0xecc02e40638eea) (w 0x7406485530e26 0x114c0a182b716de 0x5ec031874b005e 0x32dc3c3877d0eea)))) (q (q (q (w 0x401b80110ee2 0x7c02180330016 0x46012804f009a 0xf2449a8c070d2d) (w 0x15c29d89b903f2 0xdec36980490362 0x2c20e87730a1e 0x126027804d003e)) (q (w 0xa340da88691381 0x400580690af6 0x15c01c895680af 0x154c19787148073) (w 0xadc589801d0192 0x1d3c01784530286 0x1f043e5833d0072 0x443b687b50f72))) (q (q (w 0x13400f8049006e 0x402780330086 0x6fa008c0250016 0x10200ec011004a) (w 0x5844f280cb086a 0x41ee837d014a 0x7403b80338016 0x1e1a01cc0250022)) (q (w 0x1df4010817b008a 0x1da43bc8771110e 0xcc00f80010072 0x860128011003a) (w 0x8401cc91301bd 0x7400880250066 0xe0406a4011809e 0x8614b8b6a803b))))) (q (q (q (q (w 0x392012c7050021 0x226c1928535160a 0x23423e800b003a 0x3409280010342) (w 0x44011802510ca 0x1acc025401d8076 0x1a0c33e864d0d22 0x345308739198e)) (q (w 0x4ac05e8a670256 0x36008824f003a 0x413d803716e5 0xe3c06480490016) (w 0x442c18865001a 0x11cc27d400d803a 0x2d8c58a81b106e6 0x243433f86b503ee))) (q (q (w 0x298402a86970d26 0x44127817b0256 0x4400e8a67001a 0xe3a006c011026e) (w 0x1df43b8812b00c2 0x4008824f073e 0x9ec01b8b6e803b 0x1dcc530801d0192)) (q (w 0x4432800b08a6 0x7600680110b06 0x15841e484730ab9 0x1acc2cf8935162a) (w 0x1c2400088790d22 0x32dc0b588c10436 0x5ec3b884db14c2 0x93c000839f0efa)))) (q (q (q (w 0x7443f8423110e 0x13c00680110256 0x42b48118801b 0xe5403940118016) (w 0x11c39787e7017a 0x46200ec7f30002 0x130c0058001013e 0xf401681528047)) (q (w 0x4005881b123a 0x7600e802580ee 0x142016c0010c71 0x11fc00085790cf6) (w 0x472019c7f3001a 0x12a41ac83b707da 0x1fe45f880a10b9a 0x164c00087f30066))) (q (q (w 0xce3a9800d0fe2 0x2c094856910e5 0x6ba01bc0010116 0x185420e80a3017a) (w 0xcc01b87f917e2 0xce006847f0002 0x28c05e87d7003d 0xbc01dc615006f)) (q (w 0x400e8033007b 0x4e43058816803b 0xf7400185ed101e 0x9403b80110002) (w 0x940168076804b 0x409d803a804b 0xe4c22d402d88fe 0xf743b18029010a))))))) (q (q (q (q (q (q (w 0x4469800b1036 0xb423f80770053 0x96000803d004a 0x26e446386e90f3d) (w 0xf7447a80290102 0x11fc005881b0876 0x9400e40298002 0x143e5401d801a)) (q (w 0x164c3e28011040a 0x1624a87c30f12 0x58c1948217173d 0x4261808f0026) (w 0x1ac38a40118016 0x1e2400280230022 0x1ee2002c7b50f7a 0x1d3c00387cb0442))) (q (q (w 0x400687c30f6a 0x13fc11340078f8a 0x81400384550f96 0x1ed43de85930f8a) (w 0x1e000800d0f86 0x123c21f84cd1251 0xaa009c00b0002 0x4c3e587b9020a)) (q (w 0x7c00287c1000e 0x1e243de87b5004e 0x160068001003a 0x14003c0010479) (w 0x7611887868027 0x43bc87810026 0x143bf876d0ee2 0x17c4764013801a)))) (q (q (q (w 0x1c4c10184c30016 0x400980150022 0x4e00680050ee2 0x1de43c080070039) (w 0x343bf87710002 0x560948530800f 0x1de4014803f003d 0x17bc1c2876d002a)) (q (w 0xa4c14782510286 0x172402288f9051a 0x5ec00380150f0e 0x1db43bf80130efa) (w 0x143b487790ee2 0x16006800b0002 0x41ee85ed0fcd 0x108c3f487e6800f))) (q (q (w 0x1fdc003801f017a 0x258400140078fe6 0x2f401840038002 0x140038003003e) (w 0x6c2474003802e 0x1e000805b0ab2 0x170c0c584510a85 0xf74003857f0ab6)) (q (w 0x119c0b640078002 0x14003801f017a 0x9c02c400b8006 0xe00580030002) (w 0x430a8537006d 0x265c00780da8017 0x197447c80bb016a 0x24542e4861f0c2a))))) (q (q (q (q (w 0x1f243e58027003e 0x1e243de87b50f86 0x1400680010016 0x482001c003092a) (w 0x28c08d400b9202 0x41ee800b001f 0x4e3f7817b0436 0x86c00580211211)) (q (w 0x3423f80010ec6 0x4c00083dd001e 0x1423f80010ec6 0x2e03b8003001a) (w 0x2c00080270071 0x244c5f8400b800a 0x4f400f89930f96 0x3423f80010016))) (q (q (w 0x1b3a001c0050006 0x1c4d7877d0146 0x151c06f801f083a 0x418287090be2) (w 0x1e3c288870eda 0x260c0a085b502dd 0x5cc0bd81ef03f6 0xccc13a89151342)) (q (w 0x1da43c3800902ce 0x221c3b687710ef2 0x1c006877f0f0a 0xe02780050006) (w 0x1c44a881990a51 0x1cbc548858b13d6 0x1b5434d812b14c2 0x441c784ff122a)))) (q (q (q (w 0x17ac2c985830f9e 0x219422a85c90cfe 0x2982002c00d0006 0x2f40028a670032) (w 0x1c2435986910be2 0x4dc001812b049e 0x1c1400140058006 0xe3c59685b0800f)) (q (w 0x1b543b885830022 0x1400385eb122a 0x16001800d0f9e 0x1453386f514c1) (w 0xc095824f0f9e 0x15b44904005801a 0x6cc60086c10266 0x11cc03389c30716))) (q (q (w 0x424a8053115e 0x1ba004c9150dde 0x11fc533855f02f6 0xdcc66283510012) (w 0xf24225844f0e1a 0x1e443f584231142 0x2f4002887f0f9e 0x1a442f882751306)) (q (w 0x4ac127800d0e12 0x17ac0008865005e 0xc09b8003000e 0x16c425d82388013) (w 0x1da41c78a23040a 0x108c4b187710ef2 0x1f3c48a86d50256 0x30ec069825c8017)))))) (q (q (q (w 0xb6c662835b022a 0x40178265087a 0x1c2434885f112c6 0x108c44a856f0ada) (w 0x6ec05f83be801f 0x97413b807d006a 0x17c400081731876 0x3c43240118e12)) (q (w 0x2c29287710ef2 0x1da444380070bd6 0x93c002887f0012 0x2e001812b001a) (w 0x230413b807d01d9 0x44005817b04a2 0x22542f888f90ade 0x1c2f587090b92))) (q (w 0x1de43b888870846 0x1443f80090ed2 0x1f3c0958001049e 0x27800d0006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h7 h23 h48 h55 h59 h61 h79 h95 h96 h97 h103 h109 h110 h112
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2561561 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4095,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u23 Z1189 23),(R u98 Z2163 98),Z3424⟩,⟨(R u1 Z423 1),(R u95 Z1373 95),(R Z2538 u97 97),Z3686⟩,⟨Z652,Z1545,Z2761,Z3879⟩,⟨Z941,(R u109 Z1898 109),Z2998,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4120,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1242,(R u48 Z2228 48),Z3496⟩,⟨(R Z510 u66 66),Z1411,(R (R Z2620 u55 55) u59 59),Z3761⟩,⟨(R (R Z749 u7 7) u31 31),(R u34 (R u1 Z1669 1) 34),Z2804,Z3912⟩,⟨(R u82 Z999 82),Z1959,(R Z3096 u59 59),Z4007⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4153,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1285,(R Z2270 u112 112),Z3561⟩,⟨Z533,Z1453,Z2673,Z3800⟩,⟨Z794,Z1765,Z2912,Z3934⟩,⟨Z1057,Z2034,Z3221,Z4044⟩⟩,⟨⟨Z353,(R u82 Z1329 82),(R u63 (R u48 Z2392 48) 63),Z3616⟩,⟨Z607,Z1503,(R (R Z2721 u55 55) u61 61),Z3835⟩,⟨(R u82 Z903 82),(R u98 Z1827 98),Z2965,Z3957⟩,⟨(R u82 Z1108 82),Z2106,Z3318,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4106 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1196,(R Z2193 u59 59),Z3456⟩,⟨(R u65 Z446 65),(R u95 Z1384 95),(R u34 (R u18 Z2560 18) 34),Z3703⟩,⟨(R u109 Z664 109),(R (R u95 (R (R Z1600 u79 79) u87 87) 95) u96 96),Z2776,Z3883⟩,⟨Z963,(R u34 Z1911 34),Z3007,Z3983⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4141,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1256,(R u48 Z2236 48),Z3517⟩,⟨Z517,Z1418,(R Z2644 u123 123),Z3765⟩,⟨Z779,(R u34 (R Z1729 u2 2) 34),(R Z2880 u55 55),Z3917⟩,⟨(R u82 Z1009 82),(R (R Z1984 u7 7) u55 55),(R (R Z3119 u123 123) u128 128),Z4012⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4157,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1293 18),(R u110 (R u109 Z2311 109) 110),Z3577⟩,⟨Z546,(R (R Z1470 u31 31) u61 61),Z2681,Z3809⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z1782,(R (R Z2933 u59 59) u61 61),Z3939⟩,⟨(R Z1070 u87 87),Z2064,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4048⟩⟩,⟨⟨Z395,Z1341,(R u48 Z2453 48),Z3620⟩,⟨Z615,Z1510,(R (R Z2726 u55 55) u61 61),Z3848⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),Z2971,(R Z3961 u79 79)⟩,⟨(R u82 Z1120 82),(R u34 Z2119 34),Z3324,(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4110 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1202,Z2200,Z3464⟩,⟨(R u65 Z452 65),Z1398,(R u98 (R u82 Z2586 82) 98),Z3719⟩,⟨(R Z695 u46 46),Z1623,Z2783,Z3896⟩,⟨(R u18 Z971 18),(R u98 Z1932 98),Z3017,(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z175,Z4145,Z175,Z175⟩,Z1265,(R u48 Z2242 48),Z3539⟩,⟨Z522,Z1429,Z2652,Z3784⟩,⟨(R u48 Z784 48),(R u98 Z1739 98),Z2897,Z3921⟩,⟨Z1023,(R u48 Z2019 48),(R Z3123 u128 128),Z4016⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4161,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1303 18),(R u110 (R u109 Z2363 109) 110),Z3589⟩,⟨Z558,(R u95 Z1475 95),Z2692,Z3817⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,Z2946,Z3945⟩,⟨(R u18 Z1081 18),(R Z2089 u45 45),(R u63 Z3268 63),(R Z4053 u103 103)⟩⟩,⟨⟨Z402,Z1355,(R u48 Z2460 48),Z3637⟩,⟨Z619,Z1516,(R (R Z2747 u119 119) u125 125),Z3860⟩,⟨Z917,Z1850,Z2981,(R (R Z3966 u79 79) u96 96)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R u98 Z2145 98),Z3333,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4116,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1229 u87 87) u96 96),(R (R Z2221 u111 111) u123 123),Z3489⟩,⟨Z486,Z1403,Z2610,Z3756⟩,⟨Z718,(R Z1631 u31 31),Z2793,(R Z3903 u96 96)⟩,⟨(R u18 Z983 18),(R u98 Z1944 98),Z3091,Z3995⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4149,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1277,Z2258,Z3547⟩,⟨Z529,(R Z1441 u96 96),Z2664,Z3792⟩,⟨Z789,Z1751,(R Z2908 u119 119),Z3926⟩,⟨(R u23 Z1038 23),(R u48 Z2026 48),(R Z3199 u61 61),(R Z4038 u103 103)⟩⟩,⟨⟨⟨Z287,Z4165,Z287,Z287⟩,(R u82 Z1322 82),(R u110 Z2375 110),Z3602⟩,⟨Z565,(R Z1498 u125 125),Z2699,Z3830⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),(R (R Z2960 u123 123) u125 125),Z3953⟩,⟨(R u18 Z1089 18),(R u109 Z2096 109),(R u63 (R u48 Z3272 48) 63),Z4059⟩⟩,⟨⟨Z406,(R (R Z1367 u31 31) u59 59),Z2512,Z3668⟩,⟨Z632,Z1533,(R Z2751 u125 125),Z3868⟩,⟨(R u23 Z934 23),(R Z1877 u45 45),Z2992,(R Z3973 u79 79)⟩,⟨Z1182,(R u98 Z2157 98),Z3341,(R Z4078 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4097,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u23 Z1190 23),Z2170,Z3427⟩,⟨(R u1 Z426 1),Z1375,(R Z2539 u97 97),Z3688⟩,⟨(R u109 Z653 109),Z1546,Z2762,Z3880⟩,⟨Z951,(R (R Z1901 u97 97) u103 103),Z3001,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4121,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1248,(R u48 Z2229 48),Z3498⟩,⟨Z512,Z1412,Z2623,Z3762⟩,⟨(R (R Z750 u7 7) u31 31),(R u34 Z1719 34),Z2805,Z3914⟩,⟨(R u82 Z1000 82),(R Z1979 u55 55),Z3111,Z4009⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4154,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1286,(R Z2271 u112 112),Z3572⟩,⟨Z536,Z1455,Z2678,Z3801⟩,⟨(R u48 Z796 48),Z1766,Z2920,Z3936⟩,⟨Z1058,Z2053,(R u110 Z3222 110),Z4045⟩⟩,⟨⟨(R Z377 u7 7),(R u82 Z1331 82),(R u63 Z2399 63),Z3617⟩,⟨Z612,Z1504,(R (R Z2722 u55 55) u61 61),Z3837⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2966,Z3958⟩,⟨(R u82 Z1109 82),(R u109 Z2109 109),Z3319,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4107 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1197,(R Z2195 u59 59),Z3460⟩,⟨(R u65 Z447 65),(R Z1391 u123 123),(R u34 (R u18 Z2561 18) 34),Z3704⟩,⟨(R Z665 u79 79),Z1617,Z2779,Z3884⟩,⟨(R Z964 u87 87),(R u34 Z1917 34),Z3010,Z3984⟩⟩,⟨⟨⟨Z139,Z4142,Z139,Z139⟩,Z1259,Z2239,Z3524⟩,⟨Z518,Z1423,(R (R Z2645 u119 119) u123 123),Z3771⟩,⟨Z780,(R u98 Z1735 98),(R Z2881 u55 55),Z3918⟩,⟨(R u82 Z1011 82),Z2011,(R (R Z3120 u123 123) u128 128),Z4013⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4158,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1297 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3578⟩,⟨Z547,(R (R Z1471 u31 31) u61 61),Z2682,Z3810⟩,⟨(R u18 (R u1 Z833 1) 18),Z1792,(R (R Z2934 u59 59) u61 61),(R Z3940 u79 79)⟩,⟨(R Z1072 u87 87),Z2067,(R u63 Z3265 63),Z4049⟩⟩,⟨⟨Z399,Z1343,(R u48 (R Z2456 u46 46) 48),Z3632⟩,⟨Z616,Z1512,Z2733,Z3849⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),Z2972,(R Z3962 u79 79)⟩,⟨(R u82 Z1121 82),(R u34 Z2125 34),Z3325,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4111 u103 103),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1208,(R (R Z2217 u111 111) u123 123),Z3465⟩,⟨Z455,Z1399,(R u98 (R u82 Z2587 82) 98),Z3721⟩,⟨(R Z697 u46 46),(R Z1628 u31 31),Z2787,(R Z3897 u79 79)⟩,⟨(R u18 Z972 18),(R u110 (R u98 Z1936 98) 110),Z3071,(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z184,Z4146,Z184,Z184⟩,Z1267,Z2252,Z3540⟩,⟨Z524,Z1430,Z2654,Z3787⟩,⟨Z785,(R u98 Z1742 98),Z2898,Z3923⟩,⟨(R u23 Z1027 23),(R u48 Z2020 48),Z3177,Z4034⟩⟩,⟨⟨⟨Z244,Z4162,Z244,Z244⟩,(R u18 Z1306 18),(R u110 (R u109 Z2364 109) 110),Z3591⟩,⟨(R Z559 u79 79),Z1478,Z2693,Z3823⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1800 34),Z2948,(R Z3946 u96 96)⟩,⟨(R u18 Z1083 18),(R u109 Z2091 109),(R u63 Z3269 63),Z4054⟩⟩,⟨⟨Z403,(R (R Z1363 u31 31) u59 59),Z2488,Z3639⟩,⟨Z620,Z1519,(R (R Z2748 u119 119) u125 125),Z3861⟩,⟨(R u23 Z922 23),Z1852,Z2989,(R Z3967 u79 79)⟩,⟨(R (R (R u23 (R Z1153 u7 7) 23) u31 31) u55 55),(R u110 (R u98 Z2148 98) 110),Z3335,(R Z4075 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4117,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1235,(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨Z489,Z1404,(R (R Z2615 u55 55) u59 59),Z3758⟩,⟨Z725,(R u34 (R u1 Z1663 1) 34),Z2794,(R Z3906 u103 103)⟩,⟨(R u18 Z985 18),(R u110 (R u98 Z1948 98) 110),(R Z3092 u59 59),Z3996⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4150,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1280,Z2259,Z3553⟩,⟨Z530,(R Z1442 u96 96),Z2665,Z3793⟩,⟨Z791,Z1752,(R (R Z2909 u119 119) u128 128),(R Z3928 u103 103)⟩,⟨(R u23 Z1039 23),(R u48 Z2028 48),(R (R Z3200 u46 46) u61 61),Z4039⟩⟩,⟨⟨⟨Z288,Z4166,Z288,Z288⟩,(R u82 Z1323 82),(R (R u110 Z2381 110) u112 112),Z3613⟩,⟨Z593,Z1500,Z2700,Z3831⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),(R (R Z2961 u123 123) u125 125),Z3954⟩,⟨(R u18 Z1094 18),(R u109 Z2097 109),(R u63 Z3273 63),Z4060⟩⟩,⟨⟨(R u1 Z417 1),(R u95 Z1368 95),Z2513,Z3680⟩,⟨(R Z643 u45 45),Z1534,(R (R Z2752 u119 119) u125 125),Z3873⟩,⟨(R u23 Z935 23),(R u109 Z1886 109),Z2994,(R Z3974 u79 79)⟩,⟨(R u23 Z1184 23),(R u98 Z2158 98),Z3372,(R Z4079 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4101,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u23 Z1191 23),Z2179,Z3445⟩,⟨(R u65 Z440 65),(R u95 Z1379 95),(R u34 (R u18 Z2551 18) 34),Z3692⟩,⟨(R u109 Z654 109),(R Z1547 u96 96),Z2767,Z3881⟩,⟨Z952,Z1905,Z3003,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4122,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1251,(R u48 Z2230 48),Z3500⟩,⟨Z513,Z1413,(R (R Z2641 u119 119) u123 123),Z3763⟩,⟨Z777,(R u34 Z1723 34),Z2859,Z3915⟩,⟨(R u82 Z1007 82),(R (R Z1982 u7 7) u55 55),Z3117,Z4010⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4155,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1288,(R u110 (R u109 Z2307 109) 110),Z3574⟩,⟨Z541,Z1464,Z2679,Z3803⟩,⟨(R u48 Z797 48),Z1780,Z2921,Z3937⟩,⟨Z1059,Z2056,(R u110 Z3223 110),Z4046⟩⟩,⟨⟨Z380,(R u82 Z1332 82),(R u63 Z2401 63),Z3618⟩,⟨Z613,Z1507,(R Z2723 u55 55),Z3840⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),Z2968,Z3959⟩,⟨(R u82 Z1113 82),(R Z2114 u97 97),Z3321,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4108 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1199,(R Z2196 u59 59),Z3462⟩,⟨(R u65 Z449 65),Z1394,(R u98 (R u82 Z2577 82) 98),Z3706⟩,⟨Z671,Z1618,Z2781,Z3885⟩,⟨(R Z966 u87 87),(R u34 Z1918 34),Z3015,Z3985⟩⟩,⟨⟨⟨Z172,Z4143,Z172,Z172⟩,Z1260,(R u48 Z2240 48),Z3536⟩,⟨Z519,Z1424,(R (R Z2646 u119 119) u123 123),Z3773⟩,⟨(R u48 Z781 48),(R u98 Z1736 98),(R Z2883 u55 55),(R Z3919 u79 79)⟩,⟨(R u82 Z1012 82),(R u48 Z2013 48),(R Z3121 u123 123),Z4014⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4159,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1299 18),(R u110 (R u109 Z2361 109) 110),Z3579⟩,⟨Z548,(R (R Z1473 u31 31) u61 61),Z2690,Z3813⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1794 u97 97) u103 103),(R (R Z2935 u59 59) u61 61),Z3941⟩,⟨Z1076,Z2080,(R u63 Z3266 63),(R Z4050 u96 96)⟩⟩,⟨⟨Z400,Z1344,(R u48 (R Z2458 u46 46) 48),Z3633⟩,⟨Z617,Z1513,Z2736,Z3854⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),Z2977,(R Z3964 u79 79)⟩,⟨Z1126,(R u34 Z2131 34),Z3327,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4112 u103 103),Z88,Z88⟩,Z1224,(R (R Z2219 u111 111) u123 123),Z3467⟩,⟨Z478,Z1400,Z2594,Z3722⟩,⟨Z711,(R Z1629 u31 31),Z2788,Z3901⟩,⟨(R u18 Z974 18),(R u110 (R u98 Z1942 98) 110),Z3085,(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z185,Z4147,Z185,Z185⟩,Z1268,Z2253,Z3542⟩,⟨Z525,Z1436,Z2655,Z3789⟩,⟨(R u48 Z786 48),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2906 u119 119) u128 128),Z3924⟩,⟨Z1032,Z2021,Z3195,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4163,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1316 82),(R u110 (R u109 Z2365 109) 110),Z3595⟩,⟨(R Z560 u79 79),(R u95 Z1484 95),Z2696,Z3826⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),Z2958,(R Z3949 u103 103)⟩,⟨(R u18 Z1087 18),Z2093,(R u63 (R u48 Z3270 48) 63),Z4057⟩⟩,⟨⟨Z404,(R (R Z1364 u31 31) u59 59),Z2499,Z3641⟩,⟨Z621,Z1525,(R Z2749 u119 119),Z3864⟩,⟨(R u23 Z924 23),Z1855,Z2990,(R (R Z3969 u79 79) u103 103)⟩,⟨(R (R (R u23 (R Z1154 u7 7) 23) u31 31) u55 55),(R u98 Z2151 98),Z3337,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4118,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1236,Z2223,Z3493⟩,⟨Z497,Z1406,(R (R Z2616 u55 55) u59 59),Z3759⟩,⟨(R Z747 u31 31),(R u34 (R u1 Z1666 1) 34),Z2795,Z3907⟩,⟨(R u82 Z997 82),(R u110 (R u98 Z1949 98) 110),(R Z3093 u59 59),Z4005⟩⟩,⟨⟨⟨Z194,Z4151,Z194,Z194⟩,Z1282,Z2265,Z3559⟩,⟨Z531,Z1447,Z2670,Z3794⟩,⟨(R u48 Z792 48),Z1763,(R (R Z2910 u119 119) u128 128),Z3929⟩,⟨Z1043,(R u48 Z2029 48),(R (R Z3201 u46 46) u61 61),Z4042⟩⟩,⟨⟨⟨Z293,Z4167,Z293,Z293⟩,(R u82 Z1325 82),(R u63 (R u48 Z2388 48) 63),Z3614⟩,⟨Z594,Z1501,Z2707,Z3832⟩,⟨(R u82 Z901 82),(R u34 Z1813 34),(R Z2963 u125 125),Z3955⟩,⟨(R u82 Z1103 82),(R u109 Z2102 109),(R u63 (R u48 Z3274 48) 63),Z4061⟩⟩,⟨⟨(R u1 Z420 1),Z1370,Z2525,Z3683⟩,⟨Z650,Z1535,Z2753,Z3874⟩,⟨(R u23 Z936 23),(R u109 Z1887 109),Z2995,(R Z3975 u79 79)⟩,⟨(R u23 Z1186 23),(R u110 (R u98 Z2160 98) 110),Z3395,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4103 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u23 Z1192 23),(R Z2191 u59 59),Z3452⟩,⟨(R u65 Z443 65),Z1381,(R u34 (R u18 Z2557 18) 34),Z3697⟩,⟨(R u109 Z663 109),(R u127 (R u95 Z1592 95) 127),Z2768,Z3882⟩,⟨Z953,(R u34 Z1906 34),Z3004,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4123,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1254,(R u48 Z2235 48),Z3505⟩,⟨Z515,Z1415,(R (R Z2642 u119 119) u123 123),Z3764⟩,⟨Z778,(R u34 Z1726 34),Z2878,Z3916⟩,⟨(R u82 Z1008 82),(R (R Z1983 u7 7) u55 55),(R (R Z3118 u123 123) u128 128),Z4011⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4156,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1290 18),(R u110 (R u109 Z2309 109) 110),Z3575⟩,⟨Z542,(R (R Z1469 u31 31) u61 61),Z2680,Z3806⟩,⟨Z814,Z1781,Z2932,Z3938⟩,⟨Z1069,(R (R Z2059 u103 103) u112 112),(R (R Z3225 u125 125) u128 128),Z4047⟩⟩,⟨⟨Z385,Z1337,(R u63 Z2402 63),Z3619⟩,⟨Z614,Z1509,(R (R Z2724 u55 55) u61 61),Z3847⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),Z2969,Z3960⟩,⟨(R u82 Z1115 82),Z2117,Z3323,(R (R Z4067 u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4109 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1200,Z2198,Z3463⟩,⟨(R u65 Z450 65),Z1395,(R u98 (R u82 Z2583 82) 98),Z3716⟩,⟨(R Z694 u46 46),Z1620,Z2782,Z3886⟩,⟨Z970,(R u34 Z1924 34),Z3016,Z3986⟩⟩,⟨⟨⟨Z173,Z4144,Z173,Z173⟩,Z1264,(R u48 Z2241 48),Z3538⟩,⟨Z520,Z1428,Z2647,Z3774⟩,⟨Z783,(R u98 Z1737 98),(R Z2884 u55 55),Z3920⟩,⟨Z1021,(R u48 Z2016 48),(R (R Z3122 u123 123) u128 128),Z4015⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4160,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1302 18),(R u110 (R u109 Z2362 109) 110),Z3582⟩,⟨Z554,(R u95 Z1474 95),Z2691,Z3816⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1795 u97 97) u103 103),(R (R Z2938 u59 59) u61 61),Z3944⟩,⟨(R u18 Z1077 18),(R Z2086 u45 45),(R u63 (R u48 Z3267 48) 63),Z4051⟩⟩,⟨⟨Z401,Z1349,(R u48 (R Z2459 u46 46) 48),Z3635⟩,⟨Z618,Z1515,Z2745,Z3858⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),Z2978,(R Z3965 u79 79)⟩,⟨(R u23 Z1130 23),(R u34 Z2132 34),Z3328,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4113 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1227,(R Z2220 u123 123),Z3488⟩,⟨(R Z483 u2 2),Z1401,Z2598,Z3724⟩,⟨(R u110 Z716 110),(R Z1630 u31 31),Z2789,Z3902⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),Z3087,(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z186,Z4148,Z186,Z186⟩,Z1274,Z2257,Z3543⟩,⟨Z528,Z1440,Z2656,Z3791⟩,⟨(R u48 Z787 48),Z1746,(R (R Z2907 u119 119) u128 128),(R Z3925 u96 96)⟩,⟨(R u23 Z1037 23),(R u48 Z2025 48),(R (R Z3198 u46 46) u61 61),Z4036⟩⟩,⟨⟨⟨Z275,Z4164,Z275,Z275⟩,(R u82 Z1319 82),(R u110 Z2374 110),Z3596⟩,⟨(R Z564 u79 79),(R u95 Z1487 95),Z2697,Z3829⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),(R (R Z2959 u123 123) u125 125),Z3950⟩,⟨(R u18 Z1088 18),Z2094,(R u63 Z3271 63),Z4058⟩⟩,⟨⟨Z405,(R (R Z1366 u31 31) u59 59),Z2511,Z3665⟩,⟨Z630,Z1532,(R (R Z2750 u119 119) u125 125),Z3866⟩,⟨Z926,Z1868,Z2991,(R Z3970 u79 79)⟩,⟨(R (R (R u23 (R Z1155 u7 7) 23) u31 31) u55 55),(R u110 (R u98 Z2154 98) 110),Z3339,(R Z4077 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4119,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1239,(R u48 Z2224 48),Z3495⟩,⟨Z498,Z1407,(R (R Z2619 u55 55) u59 59),Z3760⟩,⟨(R (R Z748 u7 7) u31 31),(R u34 (R u1 Z1668 1) 34),Z2802,Z3910⟩,⟨(R u82 Z998 82),(R u98 Z1950 98),(R Z3094 u59 59),Z4006⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4152,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1283,Z2269,Z3560⟩,⟨Z532,Z1452,Z2671,Z3799⟩,⟨(R u48 Z793 48),Z1764,(R Z2911 u128 128),Z3932⟩,⟨Z1048,(R u48 Z2031 48),(R u110 Z3220 110),Z4043⟩⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R u82 Z1328 82),(R u63 (R u48 Z2390 48) 63),Z3615⟩,⟨Z599,Z1502,Z2719,Z3833⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),(R (R Z2964 u123 123) u125 125),Z3956⟩,⟨(R u82 Z1107 82),(R u109 Z2103 109),Z3317,Z4062⟩⟩,⟨⟨(R u1 Z421 1),(R u95 Z1372 95),(R Z2537 u97 97),Z3684⟩,⟨(R u109 Z651 109),Z1536,Z2755,Z3875⟩,⟨Z937,Z1888,Z2997,(R Z3976 u79 79)⟩,⟨(R u23 Z1187 23),(R u110 (R u98 Z2161 98) 110),Z3417,Z4091⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
