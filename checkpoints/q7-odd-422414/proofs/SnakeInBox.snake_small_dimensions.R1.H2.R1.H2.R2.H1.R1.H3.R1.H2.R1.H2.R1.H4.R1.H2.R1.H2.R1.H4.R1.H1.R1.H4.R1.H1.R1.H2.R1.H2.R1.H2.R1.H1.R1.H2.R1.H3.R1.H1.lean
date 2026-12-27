import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (lf 10805829783) (lf 5973286983) (lf 127558852591782)) (node (node (lf 918828891648401546) (lf 128653061865496) (lf 918828891648401546) (lf 918828891648401546)) (lf 1400875) (lf 43435743043599) (lf 13577380161132188991536)) (node (node (lf 7748434236364146507923) (lf 133056342933606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816485367955) (lf 6241820755) (lf 16376365244)) (node (lf 32437673631771) (lf 1531963) (lf 12765570287405265141786) (lf 3522871))) (node (node (node (lf 10134560903) (lf 3506545) (lf 10134560903) (lf 10134560903)) (lf 88521357631641) (lf 15638012041) (lf 136904835915977)) (node (node (lf 87420906365063) (lf 1294366) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 62127843434573) (lf 1666395641519816754)) (node (lf 30238650327059) (lf 7852236853) (lf 9003002018649834406036) (lf 3326211)) (node (lf 102814874558611) (lf 846779546229620890) (lf 12839352759550854397980) (lf 3293509))) (node (node (node (lf 110512261177481) (lf 3539321) (lf 110512261177481) (lf 110512261177481)) (lf 3691323431) (lf 129207314784459) (lf 1630361895557480490)) (node (node (lf 82209907429036952849072136) (lf 131953610063926) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8707709976289488486540) (lf 1080978823360118984) (lf 16712114419)) (node (lf 118209782161559) (lf 1396146674501828646) (lf 118211594469526) (lf 3408159)) (node (lf 8043618171440365453450) (lf 12483739806) (lf 6376054863) (lf 3424599))) (node (node (node (lf 11476787339) (lf 1179664) (lf 11476787339) (lf 11476787339)) (lf 3825541159) (lf 7315529805) (lf 132507057873101)) (node (node (lf 1812111379) (lf 1966192) (lf 1812111379) (lf 1812111379)) (lf 97318323159184) (lf 133605092925651) (lf 136905641238745)) (node (lf 84628054252200188107210772) (lf 31339772715033) (lf 136903762043081) (lf 3309867)) (node (lf 6936696433977169445004) (lf 12027736546106405347334) (lf 194621209395299) (lf 3473761)))) (node (node (node (node (lf 1204363) (lf 3441003) (lf 1204363) (lf 1204363)) (lf 10671546511) (lf 5436416009) (lf 62129454243913)) (node (node (lf 43432789811215) (lf 86871887822876) (lf 43432789811215) (lf 43432789811215)) (lf 3959775243) (lf 12322848423038629232654) (lf 132507057856689)) (node (node (lf 117108525670547) (lf 136355548954736) (lf 117108525670547) (lf 117108525670547)) (lf 133602945163411) (lf 7852499029) (lf 1056863)) (node (lf 50031738724379) (lf 1414163272303001642) (lf 120410684874907) (lf 3391803))) (node (node (node (lf 11208351879) (lf 3473779) (lf 11208351879) (lf 11208351879)) (lf 88521290514584) (lf 58829174317131) (lf 136905372803241)) (node (node (lf 113810124955783) (lf 126454441230366) (lf 113810124955783) (lf 113810124955783)) (lf 4094042157) (lf 5436465169) (lf 134706483585203)) (node (lf 47830836371463) (lf 16443154611) (lf 47834326425623) (lf 3514795)) (node (lf 120409073885339) (lf 1423171020843745308) (lf 121510733389981) (lf 3342663))) (node (node (node (lf 1812045835) (lf 3359103) (lf 1812045835) (lf 1812045835)) (lf 6912532487) (lf 120410416439435) (lf 129207851638955)) (node (node (lf 114908697059465) (lf 117660227125306) (lf 114908697059465) (lf 114908697059465)) (lf 166029477363750) (lf 1080978823225868432) (lf 16443662517)) (node (lf 118209782210711) (lf 12416639155) (lf 5973401673) (lf 3522847)) (node (lf 51129505521691) (lf 1745097) (lf 6241853473) (lf 3359067))) (node (node (node (lf 13624500363) (lf 128652524994576) (lf 13624500363) (lf 13624500363)) (lf 7046897705) (lf 15906480331) (lf 130307900154029)) (node (node (lf 3422773267) (lf 126457662455886) (lf 3422773267) (lf 3422773267)) (lf 1466419) (lf 133604958691475) (lf 136905574121688)) (node (lf 101715094462613) (lf 11511308765289616048152) (lf 136903761928345) (lf 3457327)) (node (lf 8117414155484147122316) (lf 113812943986823) (lf 16242262243) (lf 3162467)))) (node (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (lf 2214846493) (lf 14564270279) (lf 66528037642313)) (node (node (lf 5301723147) (lf 119857237147676) (lf 5301723147) (lf 5301723147)) (lf 10994736881380184383498) (lf 113813078204559) (lf 132506990739632)) (node (lf 954862087250813074) (lf 1089971177462849682) (lf 16443416787) (lf 1056881)) (node (lf 50029859659787) (lf 12685107379) (lf 120960977551514) (lf 3244349))) (node (node (node (lf 13356032135) (lf 3277173) (lf 13356032135) (lf 13356032135)) (lf 368681) (lf 58829174300683) (lf 1117020816129196200)) (node (node (lf 927828394321764486) (lf 136350046027806) (lf 927828394321764486) (lf 927828394321764486)) (lf 12684992683) (lf 7583965201) (lf 134156727763122)) (node (lf 87421443301523) (lf 12685058197) (lf 12617996332616565440534) (lf 3326221)) (node (lf 120407194820747) (lf 12685107373) (lf 995415378645057692) (lf 3408207))) (node (node (node (lf 2885902347) (lf 3473791) (lf 2885902347) (lf 2885902347)) (lf 127004935774343) (lf 981897982156300426) (lf 1062978719843958954)) (node (node (lf 114910844690577) (lf 131953878499386) (lf 114910844690577) (lf 114910844690577)) (lf 1450033) (lf 63228026200147) (lf 1117027414004367540)) (node (lf 7896026205551489900690) (lf 12416639127) (lf 66526426882073) (lf 3195173)) (node (lf 51131384602653) (lf 47834058006599) (lf 12986931216839938277408) (lf 3490139))) (node (node (node (lf 95117487743115) (lf 86871619387416) (lf 95117487743115) (lf 95117487743115)) (lf 15637749927) (lf 14027432077) (lf 15906480301)) (node (node (lf 12013707411) (lf 136353804124246) (lf 12013707411) (lf 12013707411)) (lf 63225475784723) (lf 133605361344659) (lf 136904768684216)) (node (lf 7969714099905612644488) (lf 136901614297257) (lf 1794139) (lf 3162419)) (node (lf 18144022454287) (lf 118211393151111) (lf 1612345848116297766) (lf 3359079)))) (node (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (lf 2214830105) (lf 15638077641) (lf 13282196226605859799080)) (node (node (lf 5301854223) (lf 133051376877596) (lf 5301854223) (lf 5301854223)) (lf 102266125508746) (lf 114363102445710) (lf 1990771)) (node (lf 17044108140551) (lf 4094074931) (lf 14564368533) (lf 3227907)) (node (lf 85232590957988797898440714) (lf 103916399648923) (lf 6241869909) (lf 3178821))) (node (node (node (lf 92918464454791) (lf 3375481) (lf 92918464454791) (lf 92918464454791)) (lf 1482921) (lf 12175328519691929477130) (lf 59930564976683)) (node (node (lf 44532435656719) (lf 117659958689846) (lf 44532435656719) (lf 44532435656719)) (lf 15906250925) (lf 114912858284177) (lf 66528306159701)) (node (lf 100615985504407) (lf 31339772796967) (lf 118211661586583) (lf 3277079)) (node (lf 6862900449933387776138) (lf 851282596235411612) (lf 778271) (lf 3539279))) (node (node (node (lf 10403029131) (lf 85771570872336) (lf 10403029131) (lf 10403029131)) (lf 126455112851590) (lf 5436448843) (lf 62129722712109)) (node (node (lf 7674638256168252850316) (lf 1753174) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7583703057) (lf 63227757748243) (lf 13872528070710125199448)) (node (lf 1253401) (lf 828762948696850582) (lf 5973286937) (lf 3326245)) (node (lf 121506572230805) (lf 47834057990151) (lf 1859683) (lf 3293533))) (node (node (node (lf 95118293082253) (lf 113259898847256) (lf 95118293082253) (lf 95118293082253)) (lf 12416524425) (lf 8707854109071898132620) (lf 62129722695729)) (node (node (lf 14161207443) (lf 133055537627226) (lf 14161207443) (lf 14161207443)) (lf 63225878437907) (lf 1089990970819895442) (lf 16443482301)) (node (lf 7969822190145161560200) (lf 833265998702641304) (lf 50033349713947) (lf 3408183)) (node (lf 10551960966121102983182) (lf 1035941177416278150) (lf 127008828350631) (lf 3506535))))) (node (node (node (node (node (lf 141838208024582) (lf 3342697) (lf 141838208024582) (lf 141838208024582)) (lf 10805829775) (lf 7047028807) (lf 127008761233574)) (node (node (lf 918828892453707914) (lf 131951596797976) (lf 918828892453707914) (lf 918828892453707914)) (lf 3959791659) (lf 12322848423588720623686) (lf 13577380161132188794928)) (node (node (lf 86321931657363) (lf 136354877866086) (lf 86321931657363) (lf 86321931657363)) (lf 133603213615283) (lf 7852433491) (lf 15839494332)) (node (lf 50029859676187) (lf 33539064487979) (lf 121510733439179) (lf 3211577))) (node (node (node (lf 11208302727) (lf 3539313) (lf 11208302727) (lf 11208302727)) (lf 88521357631633) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 113809185431687) (lf 113260301500446) (lf 113809185431687) (lf 113809185431687)) (lf 3288703019) (lf 5436465225) (lf 1666395641519685682)) (node (lf 47830836371475) (lf 12416622771) (lf 1761367) (lf 3350935)) (node (lf 120407060603027) (lf 1548349) (lf 14832853205) (lf 3342661))) (node (node (node (lf 900812294115631238) (lf 3187075) (lf 900812294115631238) (lf 900812294115631238)) (lf 6912548903) (lf 120410282221707) (lf 130307900334283)) (node (node (lf 79724190736521) (lf 136351656640566) (lf 79724190736521) (lf 79724190736521)) (lf 3288686607) (lf 941365585509941392) (lf 136905641320661)) (node (lf 118208171532435) (lf 1396146674501828630) (lf 1777753) (lf 3440927)) (node (lf 8043618172539877081226) (lf 630857) (lf 6376054815) (lf 3473751))) (node (node (node (lf 13624270987) (lf 113259361976336) (lf 13624270987) (lf 13624270987)) (lf 2751782921) (lf 7315628109) (lf 132507057873069)) (node (node (lf 1812127763) (lf 1982578) (lf 1812127763) (lf 1812127763)) (lf 131953275011240) (lf 118211795902611) (lf 136905641238713)) (node (lf 84628054252200188107210760) (lf 66524279136297) (lf 119311441666201) (lf 3359023)) (node (lf 8117288054694580748428) (lf 12027736550504451858438) (lf 133606435250403) (lf 3490145)))) (node (node (node (node (lf 9799024774) (lf 3457387) (lf 9799024774) (lf 9799024774)) (lf 720663361889681550) (lf 7047159881) (lf 62129454243881)) (node (node (lf 5301739535) (lf 102265050841116) (lf 5301739535) (lf 5301739535)) (lf 7181131819) (lf 114912858300615) (lf 132507057660081)) (node (lf 99516339658901) (lf 133603213598867) (lf 6241820693) (lf 25636634718)) (node (lf 32437673615379) (lf 1414163272303001626) (lf 120960977617098) (lf 3473723))) (node (node (node (lf 13355835527) (lf 3506547) (lf 13355835527) (lf 13355835527)) (lf 88521290514576) (lf 58829979623499) (lf 132506789159081)) (node (node (lf 711647915559436422) (lf 128653464518686) (lf 711647915559436422) (lf 711647915559436422)) (lf 7315267629) (lf 62127843434513) (lf 133605898215603)) (node (lf 47832447049751) (lf 12685090997) (lf 12617996333166656897094) (lf 3547567)) (node (lf 102815008776339) (lf 103916399665309) (lf 14832853149) (lf 3162443))) (node (node (node (lf 1812062219) (lf 3383707) (lf 1812062219) (lf 1812062219)) (lf 10847144912192706764806) (lf 129206509461643) (lf 129758144512202)) (node (node (lf 97317584773263) (lf 119859250413626) (lf 97317584773263) (lf 97317584773263)) (lf 166029477363726) (lf 1728595) (lf 16712114389)) (node (lf 118209782145159) (lf 101717107957927) (lf 8120901719) (lf 3178785)) (node (lf 51129237069845) (lf 1745101) (lf 6241787937) (lf 3391835))) (node (node (node (lf 7453250302387237781643) (lf 131951059927056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879653543) (lf 13758980237) (lf 16175177933)) (node (node (lf 5570256915) (lf 131955220676686) (lf 5570256915) (lf 5570256915)) (lf 32439284441139) (lf 133605361377491) (lf 136905574121656)) (node (lf 101715631349911) (lf 101717107974297) (lf 1117012018962530504) (lf 3506479)) (node (lf 8117414157133615890572) (lf 127008023060679) (lf 1892455) (lf 3228003)))) (node (node (node (node (lf 1543626759) (lf 3244397) (lf 1543626759) (lf 1543626759)) (lf 18144022437905) (lf 15638012103) (lf 66528037642281)) (node (node (lf 2080497671) (lf 126454307012636) (lf 2080497671) (lf 2080497671)) (lf 102815948431499) (lf 114363102478534) (lf 132506990543024)) (node (lf 954862087519248530) (lf 1089973376486105234) (lf 14295916693) (lf 3162371)) (node (lf 50031738740763) (lf 12685107371) (lf 990912328639266970) (lf 3309885))) (node (node (node (lf 7305658333200028598407) (lf 3309941) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 434217) (lf 58829979607051) (lf 1117024664621220008)) (node (node (lf 927828394254614662) (lf 102266795671606) (lf 927828394254614662) (lf 927828394254614662)) (lf 15906218155) (lf 132505178595533) (lf 1099011914909499570)) (node (lf 100615582834835) (lf 16443220149) (lf 119311441748167) (lf 3211535)) (node (lf 120409073901723) (lf 12685107357) (lf 778331) (lf 3440975))) (node (node (node (lf 5033385995) (lf 3506559) (lf 5033385995) (lf 5033385995)) (lf 127005875298439) (lf 1053955576194228362) (lf 129207784521898)) (node (node (lf 6493974569610265067656) (lf 133053390143546) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288702993) (lf 63227623530515) (lf 2039929)) (node (lf 7896026202252887867526) (lf 12282388631) (lf 8120901717) (lf 3227941)) (node (lf 121506840682651) (lf 56630151028807) (lf 12987084340327049003040) (lf 3539291))) (node (node (node (lf 112709673787531) (lf 100065759117336) (lf 112709673787531) (lf 112709673787531)) (lf 12416589993) (lf 15906611405) (lf 1080994218401956012)) (node (node (lf 14161191059) (lf 126458467762266) (lf 14161191059) (lf 14161191059)) (lf 32439284424723) (lf 1089990970954121427) (lf 1121530463204868280)) (node (lf 7969822190145161576596) (lf 136901614297241) (lf 51133398278219) (lf 3277107)) (node (lf 18144022421519) (lf 127007486173319) (lf 1612345848116068390) (lf 3408231)))) (node (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (lf 2214830097) (lf 14027399305) (lf 136905372803303)) (node (node (lf 81605370651179753903570950) (lf 136349911810076) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 128655344107691) (lf 113813011087502) (lf 64329148555315)) (node (lf 30238650343447) (lf 7852171315) (lf 16443482325) (lf 3260675)) (node (lf 87421711769747) (lf 12550824107) (lf 6241869901) (lf 3195205))) (node (node (node (lf 92919001325703) (lf 3424633) (lf 92919001325703) (lf 92919001325703)) (lf 1482925) (lf 120410416455883) (lf 1630362445917470794)) (node (node (lf 44533509398543) (lf 119858981978166) (lf 44533509398543) (lf 44533509398543)) (lf 12684992653) (lf 132505178595473) (lf 66528306159669)) (node (lf 118208171548823) (lf 31339772796951) (lf 118761685926086) (lf 3522841)) (node (lf 8043492070650799079562) (lf 1532087) (lf 6376087639) (lf 3162451))) (node (node (node (lf 11476770955) (lf 86871082516496) (lf 11476770955) (lf 11476770955)) (lf 126456052375686) (lf 6241755211) (lf 1639370194860736556)) (node (node (lf 7674638256168252850312) (lf 1785946) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11216124826914660876304) (lf 63228026183699) (lf 13872528070710125199416)) (node (lf 31338296188951) (lf 1515577) (lf 8120901657) (lf 3162407)) (node (lf 121506572230797) (lf 56630151012359) (lf 63229100089443) (lf 3318163))) (node (node (node (lf 112710479126669) (lf 117657945423896) (lf 112710479126669) (lf 112710479126669)) (lf 15637881001) (lf 1695823) (lf 62129722499121)) (node (node (lf 12013756563) (lf 136354072559706) (lf 12013756563) (lf 12013756563)) (lf 11289920813158069854226) (lf 1089990970954113170) (lf 15906611389)) (node (lf 1269787) (lf 1116994424628740264) (lf 12765570287955625001034) (lf 3424567)) (node (lf 10551960966121102950414) (lf 1035945575462789254) (lf 127558852821190) (lf 3539303))))) (node (node (node (node (node (lf 1138823) (lf 3359083) (lf 1138823) (lf 1138823)) (lf 10671579287) (lf 5973352521) (lf 1908841)) (node (node (lf 1171471) (lf 133051108442136) (lf 1171471) (lf 1171471)) (lf 7181017131) (lf 12322848423588720623630) (lf 13577380161131920359472)) (node (node (lf 117108257235091) (lf 131957099724906) (lf 117108257235091) (lf 117108257235091)) (lf 133602810945683) (lf 6241853525) (lf 134156258083004)) (node (lf 32437539397651) (lf 33539064422427) (lf 121510733439131) (lf 3309881))) (node (node (node (lf 13355786375) (lf 3391859) (lf 13355786375) (lf 13355786375)) (lf 88521357598865) (lf 1663051) (lf 128108608430249)) (node (node (lf 113810124972175) (lf 117658348077086) (lf 113810124972175) (lf 113810124972175)) (lf 4094009387) (lf 62127843434569) (lf 1666395090623021106)) (node (lf 47832446984211) (lf 12685058227) (lf 48934106587159) (lf 3449251)) (node (lf 102814874558603) (lf 33539064504349) (lf 121510733455517) (lf 3162439))) (node (node (node (lf 900812294652502150) (lf 3219847) (lf 900812294652502150) (lf 900812294652502150)) (lf 3691307015) (lf 129206375243915) (lf 130307900334251)) (node (node (lf 97316511015053) (lf 1523770) (lf 97316511015053) (lf 97316511015053)) (lf 3288653839) (lf 1080978823360118928) (lf 136905641320629)) (node (lf 118209782145171) (lf 1396146674501730326) (lf 5973401685) (lf 3473695)) (node (lf 1286173) (lf 178126521466952) (lf 6375989279) (lf 3490135))) (node (node (node (lf 11476885643) (lf 119856431841296) (lf 11476885643) (lf 11476885643)) (lf 3825606697) (lf 14027432139) (lf 15906726093)) (node (node (lf 3422740499) (lf 2031736) (lf 3422740499) (lf 3422740499)) (lf 131953275011216) (lf 133605361361107) (lf 136905641107641)) (node (lf 88520954929301) (lf 66524279136281) (lf 136903762043033) (lf 3408175)) (node (lf 8117414157133615939732) (lf 118211393167559) (lf 15705358563) (lf 3514795)))) (node (node (node (node (lf 1105927) (lf 3506539) (lf 1105927) (lf 1105927)) (lf 1318945) (lf 5973286921) (lf 66527500755017)) (node (node (lf 2080497675) (lf 1277980) (lf 2080497675) (lf 2080497675)) (lf 7181000715) (lf 114912858300559) (lf 132506789224625)) (node (lf 117108525703317) (lf 837769598330101906) (lf 14564368595) (lf 8658034801)) (node (lf 50029859659795) (lf 1414163272302936090) (lf 990912328639266970) (lf 3506491))) (node (node (node (lf 11208417415) (lf 3539315) (lf 11208417415) (lf 11208417415)) (lf 88521290481808) (lf 58829979639883) (lf 136904835670185)) (node (node (lf 927820697673220230) (lf 131951999451166) (lf 927820697673220230) (lf 927820697673220230)) (lf 7315365933) (lf 7583965261) (lf 134156727894226)) (node (lf 47832446984199) (lf 12416622741) (lf 12617996333166656897046) (lf 3383707)) (node (lf 120407194820755) (lf 12685107381) (lf 14832803997) (lf 3342667))) (node (node (node (lf 2885804043) (lf 3408255) (lf 2885804043) (lf 2885804043)) (lf 100616656707719) (lf 129207314768011) (lf 129758144512170)) (node (node (lf 114908697043081) (lf 126456320278586) (lf 114908697043081) (lf 114908697043081)) (lf 166029477330958) (lf 50033618231379) (lf 16712114357)) (node (lf 6715326495144419672198) (lf 101717107957911) (lf 5973401625) (lf 3244321)) (node (lf 51129237069837) (lf 14228750536) (lf 5973352481) (lf 3440987))) (node (node (node (lf 9887797121271134789642) (lf 136349106503696) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12416524455) (lf 14832771277) (lf 16175177901)) (node (node (lf 10134659219) (lf 136353267253326) (lf 10134659219) (lf 10134659219)) (lf 63225610018867) (lf 120410953375891) (lf 136905573990584)) (node (lf 119307280490633) (lf 136901614297269) (lf 977398781112287384) (lf 3522863)) (node (lf 1302559) (lf 118210990497927) (lf 57731273252903) (lf 3309923)))) (node (node (node (node (lf 2617368583) (lf 3309933) (lf 2617368583) (lf 2617368583)) (lf 2214846489) (lf 13490512009) (lf 13282160193960348811304)) (node (node (lf 43432789794823) (lf 128653330300956) (lf 43432789794823) (lf 43432789794823)) (lf 129205167038635) (lf 936862535504150670) (lf 132506722107568)) (node (lf 1237015) (lf 1482805) (lf 14832836821) (lf 3187075)) (node (lf 50031738707987) (lf 12685107355) (lf 120410617757850) (lf 3350935))) (node (node (node (lf 9740205152083657170950) (lf 3342709) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 160532187676712) (lf 12175256455500821782538) (lf 1925227)) (node (node (lf 1187857) (lf 1490998) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 114912858316945) (lf 133605831098546)) (node (lf 118207768879251) (lf 16443154581) (lf 119311441748119) (lf 3490065)) (node (lf 120409073868947) (lf 12685058205) (lf 778327) (lf 3457359))) (node (node (node (lf 5033517067) (lf 3539327) (lf 5033517067) (lf 5033517067)) (lf 100066833784966) (lf 1053962173263995018) (lf 1941613)) (node (node (lf 7674566190327676371080) (lf 136351925076026) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7583703085) (lf 63228026216531) (lf 66528305946681)) (node (lf 7896026205551489900678) (lf 100617327796375) (lf 5973385241) (lf 3260709)) (node (lf 86322065875085) (lf 56630687899719) (lf 12987084340327048937504) (lf 3178845))) (node (node (node (lf 95118293049483) (lf 102264782405656) (lf 95118293049483) (lf 95118293049483)) (lf 11879653513) (lf 14832738445) (lf 1974385)) (node (node (lf 10403111059) (lf 128657491050586) (lf 10403111059) (lf 10403111059)) (lf 63225878470707) (lf 981902380739747986) (lf 16443613405)) (node (lf 7969822186296669536392) (lf 136901614280857) (lf 51133398278171) (lf 3309875)) (node (lf 17044242358287) (lf 127008023044231) (lf 1612345298024710182) (lf 3424615)))) (node (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (lf 2214797329) (lf 15638143177) (lf 132506789404873)) (node (node (lf 87420906365067) (lf 100066161770526) (lf 87420906365067) (lf 87420906365067)) (lf 128654404575370) (lf 1712209) (lf 63228563054643)) (node (lf 47830836387863) (lf 4094107701) (lf 14832803989) (lf 3285391)) (node (lf 87421711769739) (lf 12550824091) (lf 6241869853) (lf 3227973))) (node (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (lf 12081004712) (lf 129206509478091) (lf 1630362445917470762)) (node (node (lf 44533509529617) (lf 126456051843126) (lf 44533509529617) (lf 44533509529617)) (lf 15906349229) (lf 132505178579089) (lf 1675403390463148084)) (node (lf 100615582834823) (lf 31339772698647) (lf 118761685926038) (lf 3244315)) (node (lf 8043618172539944263826) (lf 1532063) (lf 6376087631) (lf 3359063))) (node (node (node (lf 13624254603) (lf 100065222246416) (lf 13624254603) (lf 13624254603)) (lf 1384489) (lf 7315497035) (lf 1639371844329504812)) (node (node (lf 7674638256168252833928) (lf 1884262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833297) (lf 12470512453668838203410) (lf 13872528070710125068344)) (node (lf 48929945346057) (lf 31339772813337) (lf 136903762043093) (lf 3211559)) (node (lf 121506572181645) (lf 56630687883271) (lf 194620672491619) (lf 3375457))) (node (node (node (lf 112711552868493) (lf 119856968712216) (lf 112711552868493) (lf 112711552868493)) (lf 15637749897) (lf 44535523139599) (lf 62129454063665)) (node (node (lf 14161240211) (lf 128658296356966) (lf 14161240211) (lf 14161240211)) (lf 11289920815357093109778) (lf 1744981) (lf 16376496348)) (node (lf 17044376608787) (lf 1116994424628740248) (lf 12765570287955625000986) (lf 3473719)) (node (lf 10551960965571011592206) (lf 1646665) (lf 127558852821158) (lf 3178857))))) (node (node (node (node (node (lf 1204359) (lf 3391851) (lf 1204359) (lf 1204359)) (lf 10671579279) (lf 7047094345) (lf 66528037642343)) (node (node (lf 2080514063) (lf 136349643374616) (lf 2080514063) (lf 2080514063)) (lf 58827831877675) (lf 12322848423588720590862) (lf 132507057856721)) (node (node (lf 99516339626131) (lf 136355146301546) (lf 99516339626131) (lf 99516339626131)) (lf 133603213631667) (lf 7852466261) (lf 134156258083004)) (node (lf 32437539397643) (lf 32439015923739) (lf 121510733373595) (lf 3359035))) (node (node (node (lf 10134610055) (lf 3424627) (lf 10134610055) (lf 10134610055)) (lf 88521223381137) (lf 50033081294923) (lf 136905372803273)) (node (node (lf 113810124955787) (lf 119857371365406) (lf 113810124955787) (lf 113810124955787)) (lf 7315234859) (lf 7583965263) (lf 134706483716307)) (node (lf 30238650327047) (lf 12148170901) (lf 48934106488855) (lf 3482023)) (node (lf 120407060603019) (lf 33539064438813) (lf 14832853197) (lf 3211591))) (node (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (lf 6912663591) (lf 129207314800843) (lf 130307900137643)) (node (node (lf 114908697059469) (lf 113262180548666) (lf 114908697059469) (lf 114908697059469)) (lf 2886000655) (lf 1080978823360086160) (lf 16443662549)) (node (lf 118208171532423) (lf 1396146124410372118) (lf 66526426882133) (lf 3490079)) (node (lf 33537319477275) (lf 1679561) (lf 6241853521) (lf 3539287))) (node (node (node (lf 13624369291) (lf 126453501706256) (lf 13624369291) (lf 13624369291)) (lf 7046832169) (lf 14832738507) (lf 15906726061)) (node (node (lf 5570224147) (lf 119860592590926) (lf 5570224147) (lf 5570224147)) (lf 131953274978448) (lf 120410819158163) (lf 136904835801273)) (node (lf 84122774184073) (lf 11511025036863824265240) (lf 136903762026649) (lf 3440943)) (node (lf 8117414157133615939724) (lf 127007486189767) (lf 16242229475) (lf 3539297)))) (node (node (node (node (lf 1006706695) (lf 3539307) (lf 1006706695) (lf 1006706695)) (lf 18144022470681) (lf 14027399367) (lf 66527500754985)) (node (node (lf 43432789794827) (lf 113260167282716) (lf 43432789794827) (lf 43432789794827)) (lf 58827831861259) (lf 114912858267791) (lf 132506990739664)) (node (lf 117110136316053) (lf 1089973376620331187) (lf 14832804051) (lf 1056889)) (node (lf 32437673615371) (lf 1414162721943142426) (lf 120960977617050) (lf 3522875))) (node (node (node (lf 13355901063) (lf 3178869) (lf 13355901063) (lf 13355901063)) (lf 88521156264080) (lf 50033081278475) (lf 1080992019110232232)) (node (node (lf 927828394321764490) (lf 133051511095326) (lf 927828394321764490) (lf 927828394321764490)) (lf 11879686315) (lf 7583965257) (lf 134156727894194)) (node (lf 84023517546404981246148614) (lf 16443187381) (lf 12617996333166656798742) (lf 3211529)) (node (lf 102815008776331) (lf 103916399599773) (lf 14832738461) (lf 3359055))) (node (node (node (lf 5033287691) (lf 3441023) (lf 5033287691) (lf 5033287691)) (lf 127005875314855) (lf 1053962173398221003) (lf 129758144315562)) (node (node (lf 114910844559501) (lf 128655343566906) (lf 114910844559501) (lf 114910844559501)) (lf 166029074677774) (lf 63227757764691) (lf 16443416757)) (node (lf 7895918115861830975622) (lf 12416639143) (lf 66526426882121) (lf 3178789)) (node (lf 51131384569883) (lf 1630279) (lf 12987084340327049003088) (lf 3473755))) (node (node (node (lf 86321394720907) (lf 85772107743256) (lf 86321394720907) (lf 86321394720907)) (lf 11342766217) (lf 15906513101) (lf 132507057627309)) (node (node (lf 10403094675) (lf 119861129461846) (lf 10403094675) (lf 10403094675)) (lf 63225878454323) (lf 133605092909203) (lf 1121530463204868280)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 1117012018828214424) (lf 3244337)) (node (lf 18144022454295) (lf 127008023109831) (lf 1612345848116297798) (lf 3342691)))) (node (node (node (node (lf 4764852231) (lf 3342701) (lf 4764852231) (lf 4764852231)) (lf 2214846481) (lf 14564335817) (lf 13282196222757367775272)) (node (node (lf 5301723143) (lf 131951865233436) (lf 5301723143) (lf 5301723143)) (lf 129205167022219) (lf 114363102478478) (lf 1085497268139327664)) (node (lf 17044108140563) (lf 3825639475) (lf 16443449557) (lf 3195139)) (node (lf 50031738707979) (lf 103916399648939) (lf 1810525) (lf 3547567))) (node (node (node (lf 84122371432583) (lf 3252619) (lf 84122371432583) (lf 84122371432583)) (lf 1417385) (lf 12175328513094859710474) (lf 59930565173323)) (node (node (lf 26940249612303) (lf 113261912113206) (lf 26940249612303) (lf 26940249612303)) (lf 11879686285) (lf 132505178595529) (lf 2007157)) (node (lf 87421443301511) (lf 1499191) (lf 119311441649815) (lf 3522833)) (node (lf 120409073868939) (lf 12684992669) (lf 778319) (lf 3490127))) (node (node (node (lf 9597722763) (lf 83572547584016) (lf 9597722763) (lf 9597722763)) (lf 126456052383911) (lf 1679437) (lf 62129722712141)) (node (node (lf 7674638247921714299016) (lf 1687630) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703081) (lf 50033618214931) (lf 66527500640313)) (node (lf 7896026205551422750854) (lf 12282290327) (lf 8120901705) (lf 3309861)) (node (lf 103914386186389) (lf 56630687948871) (lf 12987084340326780502048) (lf 3244381))) (node (node (node (lf 112710479093899) (lf 1245208) (lf 112710479093899) (lf 112710479093899)) (lf 15637815465) (lf 15906480269) (lf 62129722695761)) (node (node (lf 12013723795) (lf 131956025983066) (lf 12013723795) (lf 12013723795)) (lf 63225610002451) (lf 1089988771796639890) (lf 16443613373)) (node (lf 7969822190145161576584) (lf 136901614182553) (lf 51133398212635) (lf 3359031)) (node (lf 10551960966121102983190) (lf 963883583378350214) (lf 128108608643271) (lf 3457383)))) (node (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (lf 10625473221738958618640) (lf 14564270217) (lf 132506789404841)) (node (node (lf 113809185431691) (lf 102265185058846) (lf 113809185431691) (lf 113809185431691)) (lf 128655344099466) (lf 5436465229) (lf 1666395641519816786)) (node (lf 47832447000599) (lf 7852204085) (lf 16443416725) (lf 3293443)) (node (lf 120407194837147) (lf 12550758555) (lf 6241820701) (lf 3260741))) (node (node (node (lf 110511187435657) (lf 3506553) (lf 110511187435657) (lf 110511187435657)) (lf 1368103) (lf 113813212455051) (lf 1630362445917274154)) (node (node (lf 82209907429036952849072140) (lf 128655075131446) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906218125) (lf 132505178546321) (lf 1675405039931916340)) (node (lf 118207768879239) (lf 30239992635415) (lf 118761685827734) (lf 3359007)) (node (lf 8043618172539944263818) (lf 1499295) (lf 6376087583) (lf 3408215))) (node (node (node (lf 10403045515) (lf 102264245534736) (lf 10403045515) (lf 10403045515)) (lf 3288670247) (lf 6241787981) (lf 16175177963)) (node (node (lf 1204243) (lf 1917034) (lf 1204243) (lf 1204243)) (lf 132503030800529) (lf 120410953392339) (lf 13872528070709319761976)) (node (lf 48932092911641) (lf 66524279136309) (lf 119311441764505) (lf 3244331)) (node (lf 121508719730837) (lf 12027664488512367419398) (lf 194621209362531) (lf 3440993))) (node (node (node (lf 112711552966797) (lf 126454038577176) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034123400) (lf 44535523106831) (lf 13577380161132188991568)) (node (node (lf 14161436819) (lf 131956831289446) (lf 14161436819) (lf 14161436819)) (lf 133602945179827) (lf 5973385299) (lf 16376496316)) (node (lf 17044376608779) (lf 1116994424628641944) (lf 12765570287955624935450) (lf 3506487)) (node (lf 10805829787) (lf 5436416071) (lf 1044962122311188646) (lf 3211625))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2182485c4eb0a75 0x16dc241490d85b2 0xf32488c4a7121f 0x103c24b4913882e) (w 0x21c16549158936 0x1fc642587f0922f 0x220a39fc84b0e7d 0x7da441c9090ab6)) (q (w 0x18405549198326 0x247625a84969237 0x17ea48fc83d1075 0x158c1e649218bc6) (w 0x1d8e42587629247 0x20ee41d883d0fbd 0x249e36e89258bae 0x1f72494c6070db1))) (q (q (w 0x24b60fd892b8e7e 0x1cb639688490e15 0x1f72497c84b1071 0x212c42449319096) (w 0x24d638587dd1267 0x1fc441c49378bae 0x24e630389290bde 0x216a3c3c84b0f0d)) (q (w 0x1fda49dc8ad0962 0x24fe2fa893d8e4e 0x1c2c499c9331071 0x24bc3bb49419252) (w 0x24be223858a8eef 0x12624a1c2710c65 0x11944894945804e 0x2a4a4c499128f)))) (q (q (q (w 0xf941f883cd087e 0x2124425881a9297 0x12d425c83cc929b 0x254621f83cc929f) (w 0x204a4a9c72b0e91 0xf1432d879d106e 0x1cd63f2873492ab 0x91c16449579042)) (q (w 0x256e353864a92b3 0x21524aec8530e15 0x1d263a4870b0e56 0x257e3b4881f0e89) (w 0x12624b0c3cf0931 0x4fc29f49638972 0x259e0c981f892cb 0xb2a4a4c9490935))) (q (q (w 0xc2c00549698516 0x1d3c421877092d7 0x14fa3b8c23505f6 0xf324b6c40f082e) (w 0x25be20783f90966 0x7ea4b8c95f03f1 0xc324b9c2150236 0xacc37f49758646)) (q (w 0x197c34749778562 0x25ee32f864e92f3 0x1bc24a3c50d128d 0x1b04358497d8aca) (w 0x260632f864a92ff 0x1ba24c1c3b31189 0xdbc0b749858c4e 0x26263f287e2930f))))) (q (q (q (q (w 0x1eda3dac81f0f69 0x262e3b587b78fca 0x17523bdc7250ef5 0x212c3e4498d9256) (w 0x1e324c7c7dd0f93 0x211c3c4478d8e52 0x1e363c687d08f13 0x26460cd819d0015)) (q (w 0x1c2a4c9c3ef0925 0x112446b484f909e 0x169c21d8590932b 0x248e2af8922932f) (w 0xd124ccc7270ed1 0x16d446c499b86b6 0x6fc00481bc933b 0x6fe0d8800a837b))) (q (q (w 0x1ddc1a2499f835a 0x1dfe394877e9343 0x1f024d1c747068a 0x26963a187c1907a) (w 0x212c3de49a78a5e 0x26a63bd87428f7b 0x26ae342872b1045 0x1dfe3a3877f068d)) (q (w 0x21424d6c0f502ad 0x1da63858769103e 0x1cac3b649af859a 0x1eca4d9c2cd1363) (w 0x169c1e649b58f82 0x22e42a588c2936f 0x26ee3de87dc9373 0x17523a3c7290e8d)))) (q (q (q (w 0x1dca394c7290fc6 0x1c763aa82fd0e3a 0x1d623aac7990789 0x1642391c2350e46) (w 0x1b0437647598892 0x26f629c849a8ee7 0x1d8e16687630fb9 0x2a4dfc4ed0a79)) (q (w 0x1de24e0c8d7014e 0x1b0435749c38f12 0x271e2f1864c938b 0x1f743d7c84b0f5d) (w 0x272e42387ca9393 0xf9424c47bf8f7e 0x273e3fa85f2939b 0x1d124e8c6c10dd1))) (q (q (w 0x1c944e749d38f6a 0x273e33586928e4b 0x1f0a4eac70f11c9 0x4d40ba49d7927a) (w 0x14740ef811293b3 0x18c05549db8662 0x7ea4eec4990926 0x20f43d949df934e)) (q (w 0x278e224858a93c3 0x279648084d511e5 0x279e46d84d511c5 0x44a4f4c6070be5) (w 0x766077851d03b2 0x78a4f5c5db1155 0x257c0fd49ed8b52 0xedc0f449ef859a)))))) (q (q (q (q (q (w 0x138c29e49f18b5e 0x9c434a49f38abe 0x106431849f584d6 0x214a4fbc6930d22) (w 0x1d240fd48538fca 0x1c44387890893f3 0x105c20e869493f7 0x2076393881c93fb)) (q (w 0x27fe25b861d0845 0x280615882bd0c9d 0x280e1e483cb0991 0x1262402c84b1009) (w 0x8e41be484b87e6 0x20f4413437d86fe 0x16c03080d286ff 0x281632a869080b7))) (q (q (w 0xca503c27305c1 0x91c4794a0987e2 0x211c3bc4a0b9176 0x9ec2114a0d904a) (w 0x284641c86de941f 0x284e0a381430015 0x1c4a50ac49d0931 0xc3a78a179086)) (q (w 0xa141468a19846a 0x28762ad86dc9437 0xb3a50fc8471049 0x211c3f94a218516) (w 0x1c4c0014a23904a 0x103c1fd47138e2a 0x289601784988e2b 0x289e1a287770dbd)))) (q (q (q (w 0x1c5624d8715092d 0x23523b2c8470ec9 0x6cc2c74a298516 0x28b625b83cc9457) (w 0x192a395c72b0f1d 0xd9450e478f8bb2 0x28be12385f4943b 0x194a393c7270ef9)) (q (w 0x126a518c06500ce 0x18c3294a33888e 0xb643424a3580c2 0x197c3264a378962) (w 0x28ee35b86fc9473 0x1adc51ec3a30e01 0x270e4e18340947f 0x26da520c65f0df9))) (q (q (w 0x290e2c589b78b46 0x29160da84ed0b29 0x1c02523c5170da1 0x1d944124a498652) (w 0x1a7c32a8a3a904b 0x165c35b87009477 0x29360da858e9497 0x202a527c3e5136d)) (q (w 0x1e2e3c58a51903e 0x294e38183330df9 0xe2a393c7270fed 0xa2c31f47f785ea) (w 0x18fc3c5838c94ab 0x2966423880694af 0x144427b4a5b8ef2 0x297e25b849894bb))))) (q (q (q (q (w 0x1902530c68b0ce5 0x19543814a638bb6 0x209c41e880894cb 0x299e34f863b104f) (w 0x1a3a534c72b0711 0x1d944034a6b8c3a 0x201e12383408ecb 0x235a536c51b0e05)) (q (w 0x210c3dd4a6f8b6e 0x29c635b86dc8f77 0x16523d5c8430f55 0x1b2c3804a73888e) (w 0x164407e81be94eb 0xd944724a778b16 0x29ee1f3849894f3 0x165253ec3e50a7d))) (q (q (w 0x20f43fa4a7f89d6 0x2a061f7849a907b 0xf32541c5b311b5 0x16e44504a8587ca) (w 0x1502544c3bf150f 0xf32545c02d0062 0x25b429e8a8d8a2a 0x267c2ca4a8f88da)) (q (w 0x16e446d88a11516 0x124a548c99d0b66 0x2a44e04a9387ca 0xc424d49c191ae) (w 0x16dc27689c111ae 0x16cc46d85b91142 0x2a1254ac99d1522 0x29dc24b849b08da)))) (q (q (q (w 0x13b426f89c1152a 0x16e446d88d71142 0x267454885b30b6e 0x26741f7825a9523) (w 0x96e53780311512 0x13b42a08143150d 0x96c4ce85b311b6 0x265446d4a898016)) (q (w 0x2a244cac5b30b6e 0x251c29f4a899522 0x2a444ce8a8b128f 0x1264544802d04b6) (w 0x29bc544802904b6 0x1a4c13b863084b7 0x145c1e64a898d1e 0x2a561f885409523))) (q (q (w 0x1624543899f133a 0x2822543ca6f1506 0xf34005853f083e 0x112426f84ed1296) (w 0x14542c7494b8876 0x14f42088a09879a 0x2a1c12d894b0a82 0x96e2db88d70876)) (q (w 0x26724a5c4110799 0x270212dca8304b6 0x16e446d88a109da 0x26742a08a878b66) (w 0x29bc12d847b0922 0x29be32988de84b7 0x237a54bc28b1189 0x270424d4a998c9e))))))) (q (q (q (q (q (q (w 0x16e427688d71142 0x96c4ce85410b6e 0x143c1e64a9b9506 0x80e1018496953b) (w 0xb96173823705c9 0x16442368a9d151d 0x293c46d42e787ca 0x2a6c2db88d70b66)) (q (w 0x125c543858d133a 0x22841f8899f05ce 0x16dc2dc88db11ae 0x96c54d899d0b66) (w 0x265405389bc84b7 0x235c2dc88a11426 0x6c42ca825b0b6e 0x16e44508a13132a))) (q (q (w 0x176c46f425b84b6 0x18ea4cac8dd05cf 0x1c9c1a249bd9476 0x293e35b86e89477) (w 0x18ba543c32306f1 0x2a6e37486ed04f6 0x2a0a54fc2770de1 0x294431f425b84b6)) (q (w 0x96e12d899c9507 0x1db24cec9990595 0x285c3cc476d9356 0x28623ccc3c50006) (w 0x1bf2175c2eb05e6 0x14342c549ab8a2e 0x2a8625885d6942f 0x82c551c0670935)))) (q (q (q (w 0x1f944104aa5814e 0x2a9e275853c9043 0x2aa62d384410b21 0x1ab24b2c92312c9) (w 0x13942c78aab8a36 0x2abe2238492955b 0x2ac631685610dd1 0x2ace374827b0dd9)) (q (w 0x2ad62a084110a79 0x8d255bc08710b9 0x119c2c7471d8e3a 0x4740fb4ab98b2a) (w 0x211c3a04abb8b86 0x1c2c49986dc908f 0x24d649a85d29267 0x15ec55ec9cb1099))) (q (q (w 0x10bc3cc4abf8e16 0x103c3004ac1884e 0x178c3564ac38832 0x162c0338452958b) (w 0x26a40fd4ac78b1e 0xe1c35249a98686 0x1adc36c43878c82 0x10540224ac98c0a)) (q (w 0x2b3613c8acb804a 0x175a567c61b0d29 0x1f2a568c52f1376 0x13343cc47cb908e) (w 0x60c2bf484789ae 0x207c3e74ad3885a 0x10b4320857b1016 0x202e49585d68f9f))))) (q (q (q (q (w 0x1b7a40fc18103ed 0x2496303855b124a 0x2aec08e854d134d 0x36400f804495ab) (w 0xfbc2a04ad781ba 0x19c02f849695b3 0x1a7c3f2882a95b7 0x9e4021482b8fa2)) (q (w 0x1c843ca87ac95bb 0x192a21bc003086e 0x2b8621e8adf8cca 0x7da3f1c8210fc5) (w 0x129c33f480b9016 0x4ac4d381f69043 0x93c30f85fc934f 0x2b9625185d695c7))) (q (q (w 0x1f12573c26b04b1 0x14bc429c70b10a6 0x1d263a4891895d3 0xf12426c84d0e15) (w 0xdc0b747a38f46 0x2bb634386e895d7 0x212642489310b9d 0x2ba23e2c7e50f89)) (q (w 0x1cac42a49318256 0x2bbe385838f15d3 0x21543c0c7970f01 0xd94578c70b0686) (w 0xbc29e4af3823e 0x12742494af58a76 0x124a57cc3cf15ef 0x126a57dc4970056)))) (q (q (q (w 0x1e041a34afd804e 0x2bd41fc853a95ff 0x124c57d83fa9603 0x2c160c98aee9607) (w 0x173a583c6650799 0x4ac0fb4b098a86 0x25364a6870a9617 0x14b2586c6070bdd)) (q (w 0x1bc23efc7df0f82 0x2c3e31185fd04da 0x17f2588c3490d5d 0x1aba589c623049e) (w 0xf1258ac6c505fe 0xc41fb479d8f3a 0x180a58bc5fb0bfa 0x250c3014b1987e6))) (q (q (w 0x186c37449438bf6 0x2c7601484989637 0x1bf258fc6c10d59 0x64c1c74b218d82) (w 0x1b1417f86b09647 0x2c9e1b9856c964b 0x15ba594c1930afd 0x2cae29d85410282)) (q (w 0x1ab23d0c7a10789 0x1c2a596c6b70bb2 0xaac4aa485190a2 0x20ee41d86d8965f) (w 0x1bb2424c8490e15 0x1f943e84b318ace 0x1f960db85948fa3 0x17ba574cae90e15)))))) (q (q (q (q (q (w 0x4342904b338c0a 0x2ba6574838a966b 0x114259bc5a30df9 0x2ce6326864b00d2) (w 0x15f23fac9e10fe9 0x120a4f0c70b157a 0xf5c4884abd87ae 0x2cf615882989677)) (q (w 0xfbc29d4b3f872e 0x2d0e30d868e9683 0x24a25a2c3cf090d 0x16e44b949298e1a) (w 0x27ce09a89f292e7 0x27fa4f8c07f13e1 0x1c3c50e49ff87ce 0x24662df8918943b))) (q (q (w 0x2a8249cc70d1271 0x16d45684aa18e22 0x2b562dc8ad495a3 0x24922dcc5b91015) (w 0x1c7c001480b8e1e 0x1c8639080028e3f 0xa38bc7170005 0x1c6c00147198e32)) (q (w 0x1c6e3a782348007 0x8d23a7c7510469 0x1d5c11a47518ea6 0x1d4e3cd83c4846b) (w 0x1c2a1e2c79f0789 0x1e5c39b470b90aa 0x1cee3cb873a8e6f 0x1e923abc8430fd1)))) (q (q (q (w 0x210c3ad47979086 0x1c5e42287168eb7 0x1d4a3a7c8450e9d 0x20dc3f54753908a) (w 0x1c6641b87188f37 0x1e723a8c8370ea1 0x2064001479d906e 0xf1640c83c48007)) (q (w 0x1c7a3cfc7db0fb1 0x1f6c3d0471f8fb6 0x1cc63ca87308f43 0x2982390c7950e41) (w 0x170c585479588de 0x1f6610a8ad48f4b 0x2af23edc5c31261 0xd344ba47e9885a))) (q (q (w 0x1fae2398692869b 0x2a2240cc71f0ee9 0x143c55548378cd6 0x1abc28886b49087) (w 0x12244e981f8908b 0x2496031845490ab 0x19ca498c4990926 0x1c82530c701057a)) (q (w 0x7ec555c1290246 0xf641e88798957b 0x2c2e2708b4095ab 0x1a0a5a3c9cb1099) (w 0x3e427a4b49903a 0x2d3607f84f49697 0x1fba5a7c5d90d69 0x18414e4b518e42))))) (q (q (q (q (w 0xba426586b096a7 0x2d5e08a820a96ab 0x2d3e17484cb169d 0x18ea55dc1831575) (w 0xad41704b5994b2 0x1a3c34987030c3e 0x50429e4b5b8cd6 0x25743a381f696bb)) (q (w 0x1ece1bf87b296bf 0x1f443fc4b618d3e 0x10b41eb85ef0af6 0x141fd849896c7) (w 0x2d9e22a8b6580c6 0x14443804b699606 0x2db61d9870096d7 0x14b25b7c1150a7d))) (q (q (w 0xa40054b71823e 0xf641e88ac096e7 0x176435b869e96eb 0x2de63d0880096ef) (w 0x17725bdc65f1671 0x29443e14b7d96a2 0xf5c2ed852b0c76 0x16425bfc4d5085a)) (q (w 0x1ea41f04b818366 0x298437e4b838e42 0x16425c2c6cb14c3 0x1bf25c3c42502f6) (w 0x10942c54b898d96 0x132c29e4b8b8996 0x2e3e35b86ec971b 0x1b425c8c3330e05)))) (q (q (q (w 0xdfc3e64b938666 0x20ae415857a972b 0x7ac0f380ef0221 0x2e660158540972f) (w 0x1c0a5cdc6050d1d 0x14ea5c9c6fd1726 0x192a5cec3cf0996 0x12743474b9f88ce)) (q (w 0x2e8e216857a9743 0x212255fc42d157d 0x9a430a4849894e 0x2e9e09d853c974b) (w 0x2ea62d685af0799 0x17643524bab8e06 0x1b1c2708b34975b 0x205e3918816966b))) (q (q (w 0x2e4c4d5c5151355 0x14ec07c84f8975f 0x2ece1f58bb18a7e 0xfac5dac61d0bf5) (w 0x2ee604a8720976f 0x1a825d9c3c91765 0x80429e4bbb8bb2 0x2efe1e48b92977b)) (q (w 0x14fa5e0c3eb0bf5 0x103c3474bc387d6 0x10643484bc58826 0x4ec29f4bc78d26) (w 0x2f2e33583cc9793 0xf6429780130911 0x2f3e2f1864a979b 0x2f4636f831f0d79)))))))) (q (q (q (q (q (q (q (w 0x2f4e36384e10d59 0x18025e8cbd10db1 0x1b243574bd587d6 0x2b1a5ecc2ff17af) (w 0x120a5edc65f0cd6 0x1c825eec45f08b6 0x121c241804f0026 0x2f8615a869097bf)) (q (w 0x2e9636c8ba50db9 0x1f5e3ce87d70b41 0x2f8e33084410c95 0x3525f2c46b01a9) (w 0x118c5974be7844e 0x2fa6303867f0d0a 0x18ea5f5c3cf0a7d 0x14ea5f6c46308b6))) (q (q (w 0xd5c3004bef87d6 0x2fc61f5861d156a 0x16425f9c1a714fd 0x104c2fe4bf5889a) (w 0xe543814bf78c06 0x1f7e3ef85d297f3 0x29025cdcb9b0bdd 0x2ce24adc65f12b6)) (q (w 0x2fee2f18bcf08ce 0x14ea5fec3f50a7d 0x10744bc4bff978a 0x197c5ff8c01882e) (w 0x1b2418186ae97ff 0x301635386fe9807 0x2ce2603c1030201 0x3f427b4c05980a)))) (q (q (q (w 0xf5c2954c098b22 0xf242078bb09817 0x303e08a8b8c981b 0x1642608c4cb0d45) (w 0x114c2c84c13884a 0x2b1c27b800901fa 0x5e40768112982b 0x16941e640ed82ee)) (q (w 0x51c5fe4c178b52 0x1ca6394895c9833 0x1bf260dc03104a9 0x10944de4c1d8cd6) (w 0x26f62c785910996 0x306e2fe8c1b0bf5 0x307e1ad85430dd9 0x2c3c378834f1835))) (q (q (w 0x12f43474c218bfa 0x48c2984c238cc2 0x19843254c2589b2 0x30a631383cc984f) (w 0x30ae2b0855d0799 0x2f02616c6210bf5 0x52c5fe4bc18c42 0x17ec2088b16985f)) (q (w 0x15a42b383cc9863 0x145423689129867 0x3026604858a9227 0x30d63338a010e05) (w 0x576060815d03f5 0x308261bc1a30b1d 0xdb43754c398c36 0x110456f4c3b8d9a))))) (q (q (q (q (w 0x199c1d8870295bf 0x1b341d68700987b 0x85408e8ad0987f 0x2aa43328bf89883) (w 0x213c1bf869e9887 0x311e30285fa988b 0x199c624c3b70e05 0x313636586e89897)) (q (w 0x1bc2627c3710de1 0x18a43488c5184e6 0xf40bb4c538cbe 0x315e15782e098ab) (w 0x1a5262cc4250b01 0x13546054c5b893a 0x1ad2429c8531817 0x26dc5904c5d89e2))) (q (q (w 0x318616e869698bf 0x162a631c2bd0e01 0x2c82632c47308d2 0x13ac6158c650b4e) (w 0x319e4c4880c98cb 0x1ac2634c46d0799 0x34a635c6c50606 0xecc2d84c6d80f2)) (q (w 0x31be3608b210dfe 0x2c82638c66d0dfd 0x26dc639c3cd0cd6 0x2d343574c7589ca) (w 0x178c6104b4d8d5a 0x31de13b862e9843 0x2c0a63cc3ef0bf5 0x24ba63dc4930822)))) (q (q (q (w 0x10ec6044c7d8a1a 0x320621e83cc98ff 0x17ba641c2b30531 0x14fa642c3cf0bb6) (w 0x2a6a4a2c3f1128a 0x126a54dc3c90d96 0xc6c35f4c87813e 0x24ba644c69f0d4a)) (q (w 0x2dc2645c51b0a22 0x2e141e64b718a9a 0x31fe1e58c7e970b 0xf32646c6f50dd1) (w 0x1a0a5c4c9b71712 0x305c2c84c8f8fc6 0x14ac00d83e09923 0x14445204c938a5a))) (q (q (w 0xf945d84c958a1e 0x18424b4c978792 0x326e22586531933 0x290263ec51518f9) (w 0x12dc1e68c8b136e 0x10f46134c9d8966 0x4160828100984f 0x16c264fc7530f4d)) (q (w 0x4ac0fd4ca18792 0x329621284969947 0x2a32653c02904a9 0x1f442bf4ca988ce) (w 0x112c24b4cab92ba 0x13bc0a2853c995b 0x32c636186ac995f 0x1a3a48ec43d1239)))))) (q (q (q (q (q (w 0x12cc30d899308d2 0x32d621e84929967 0x2a4a516c4b31459 0x13bc29e4a93896e) (w 0x308630d8c20996f 0x32e61e3843d1605 0x197c60089ab0799 0x32f613986949977)) (q (w 0x32fe34982b50dfd 0xfbc4c989250931 0xf1c1e5856a924b 0x330e20e856a9983) (w 0xc32662c3e51261 0x109424d4cc7864a 0x29c653886b09993 0x2a72665c65f178d))) (q (q (w 0xe642c74a9d88ce 0x1b1c27287010d66 0x333617486a48d67 0x2852667c7a11065) (w 0x94c58c4cd1879e 0x30de2788c369633 0x334e12983f30c01 0x2d0266ac50d09f1)) (q (w 0x335e1f7853f01f2 0x180266cc4690e05 0x3d456c4cdb84d6 0x10744a14cdd81fa) (w 0x20ec2eb4cdf8bf6 0xf2c3358b929077 0x188c1bb86f099c3 0x339602f849a99c7)))) (q (q (q (w 0x952616c3e71859 0x11bc1e64ce784d6 0x188c1b886ea99d3 0x33b61e5867299d7) (w 0x2a84677c7e30d09 0xfa424c4cf18962 0x33d626a852c99e7 0x82a67bc9231791)) (q (w 0x13542954cf98336 0x33f6303868499f7 0x14ea3c6c78d0719 0x24c267fc4eb07ca) (w 0x34061e384111802 0x1bfa681c6cd0dd9 0x145c3754d0588e6 0x1bf448986e89a0f))) (q (q (w 0x342e08d89a89a13 0xe32686c6c90dfd 0x11cc3474d0f8e56 0x1c9c2f74d11879a) (w 0xf342868ac68e4f 0x345638f88329a27 0x19ac37e86e10d1d 0x12c46478aa09a2f)) (q (w 0x107413b8632991f 0x20623580809a33 0x250a68dc1890af9 0x3e40054d1d8bc6) (w 0x14fa690c02d1a3f 0x2d1429f4d2387e2 0x178c3294b458f5e 0x349e28689489a4b))))) (q (q (q (q (w 0x34a654a83f10a7e 0x34ae0c5818f0e41 0x34b60c681910e3d 0x29d2697c4610cb9) (w 0x12f44e74a758b5a 0x2b3413e86f0939f 0xa46734acd9596 0x145c28686ac99cf)) (q (w 0x34ce1d187069a63 0x13d269ac5e31a61 0x13c21b4d378a1a 0x164407e858a886f) (w 0x34ee1da87009a73 0x174a4efc11d13bd 0x14345a54d3d8b2e 0x34fe23284549697))) (q (q (w 0x1efe2c087bf0a55 0x2b2a667cccf17a1 0x2b2e06a80d904ea 0x35060f380ef03d5) (w 0x37413e842115ad 0xad415c87029a87 0x351e04f800a9a8b 0x1aba6a4c41d0799)) (q (w 0x18fa6a5c3030d8a 0xad43494d4d8852 0x60c2df81f89a9f 0x354e1f383cc9aa3) (w 0x86c4444d55932e 0x356605584969aaf 0x12526adc4df1485 0x2e6a6aec3f10146)))) (q (q (q (w 0x28c24c4b9b927a 0x26dc2c74d5f87e2 0x5140a5800a9ac3 0x359625b84929ac7) (w 0x1bba6b3ca230d3d 0xca41884d698d6e 0x1a7c50683449ad7 0x1ba437886b706b6)) (q (w 0x14ec690853e941b 0x35be4d882ca9adb 0x130a3b6c76d0599 0x335429f4d7188ca) (w 0x35d607b800a9ae7 0x16542c8850f18d1 0x35e6194830c9aef 0x12626bdc6b50d5a))) (q (q (w 0x251c24c4d3f9a7e 0x35f620883f8928f 0x1ad26bfc5410a7a 0xca435a4d8189d6) (w 0x1ad26c1c4eb0d5a 0x360e2758d83061a 0x952504cab91411 0x36162fd860304e2)) (q (w 0xfc454a850d0a7d 0x2e9c28981729b0f 0x362e054884a9b13 0x28225abc08516ad) (w 0x13b46c6c53d156a 0x36461f58d849b1f 0x192a4e1c9c30715 0x18fa641c6531906))))))) (q (q (q (q (q (q (w 0x10743004d938eca 0x365e1f786029b2b 0x35da6ccc41502e1 0x366e24d8497081e) (w 0x2b0a6cec3eb0799 0xfbc6c24d9f847e 0x368e26586a49b43 0x369612482431431)) (q (w 0x1c0437f84730b61 0x36a62ed869e9b4f 0x1a8a6d5c2d910bd 0x327c1ef4dad85ea) (w 0x36be23684c8993f 0xb226d8ca1f0d45 0xbd41a04db39362 0x36de224800a9b6b))) (q (q (w 0xfbc540894715b1 0x14342998948928f 0x29f653e83cc9b73 0x36ee20e84130a7d) (w 0x29226dec2470bb9 0x6b46c74a49864a 0x14f40158d7c9b1f 0x150c5f54d7d8a82)) (q (w 0xa4015860297d7 0x14f41f58a089b7f 0x25b46624a098a82 0x16ac2c84cc5878e) (w 0x54a6e1c19f1b83 0x18fa6e2c0050012 0x143c27b4a6594ca 0x297e1f48a5e9b8f)))) (q (q (q (w 0x37261e684e51ac1 0xf242d18b6b1ac1 0x372e30d85fc96d7 0x36526e6c467092d) (w 0x2ccc3744dcf87ce 0x374620983fa9667 0x374e38b875d0495 0xfea6eac3bf1b89)) (q (w 0x176c3504dd78822 0x376e313868e9bb3 0xe6c32686670479 0x1bb455989750646) (w 0x160c6158b4c9bbb 0xe6c1c886530e02 0xe6e36086ad0d5e 0xe6c4ba8d490dd5))) (q (q (w 0x1abc35680ff1bba 0xe5c186439b8d82 0x1bfc23383250ca2 0x1bfa1cbc6650dfa) (w 0xc8c11e86670762 0x19463768ab312ea 0xe5c3288d310735 0x1b0435786ad01fe)) (q (w 0x19342348652872f 0x22c04c885a8737 0x228c04388628ca3 0x2644fc46518ca2) (w 0x377e095852c9bbb 0x3786450821710c1 0x12126f1c20d01ba 0x129c46b4de5894e))))) (q (q (q (q (w 0x1c444104de78cfe 0x105c20c86ee9043 0x29a6534870a9bd3 0x235c6f5c0991141) (w 0x2d165a287dc9bdb 0x13e26f7c5970e05 0x236a6f8c5850a1e 0x6bc0054df3885a)) (q (w 0xd2c1bd41ab8356 0xca0d7c26d0646 0x2fdc1fb434b87e6 0x37de2f186029beb) (w 0x37e646e83d711b1 0x13d26fdc5e30bf9 0x29b43684dfd8a1e 0x318e63186fc94db))) (q (q (w 0x23aa6ffc6670c99 0x21ba475c4a90962 0x21f2700c89b0ab6 0x18c2701c8fb0ab6) (w 0x12c44054e059b76 0x16744454e07843a 0x382e3d784849c13 0x120a706c65f0d21)) (q (w 0x13bc6bf4e0f885a 0x384e36086fe9c23 0x22f270ac3d7116d 0x18c53f4e178bb6) (w 0x10bc21388469c33 0x19ce23986729c37 0x1c0270ec03d01b5 0x532339c6ff0ce6)))) (q (q (q (w 0x130270fc53d15ea 0x388623784190d0e 0x1642634c51b18d1 0xd2711c44d034e) (w 0x131a01ac40d0022 0x130a262c4c5078e 0x9cc34844c78796 0x389e25385d49c4b)) (q (w 0x38a619783230d5d 0x27d2715c6070d01 0x18ac2fe85fb081e 0x38be16f823c9c5b) (w 0xfc0b84e3185ba 0x14ac4da84829c67 0x197c5c88a408907 0x1bfc63487029723))) (q (q (w 0x38d630d869098d3 0x1bfa71bc66d1a9d 0x1a9271cc6cd075a 0x9cc34b4e3b86fe) (w 0x32f63148cbc9c7b 0x1bf271fc65f0dfd 0x10b42bf4e418d9a 0x391625f83cc9c87)) (q (w 0x17ba723c1a90b1d 0x359c2f747f58fea 0x2ec400383f89acf 0x30ac69b4e4989f2) (w 0x178c58883969c97 0x3936145863c9623 0x393e20e84111241 0x394611b86331835)))))) (q (q (q (q (q (w 0x8f2729c0690531 0x13bc0054e55856a 0x396603381c29caf 0x125a1abc3570a7d) (w 0x24ac2e84e5b888e 0x1534384859d1576 0x2ea41db87068e13 0x176c49f88509577)) (q (w 0x32ae0c48caa927f 0x221a72ec4190c65 0x21ea443c54b0a9a 0x156c4384e5f8ab6) (w 0x1aa407f83129cc3 0x288c3524e638652 0x397c4784a238bde 0x3f429e48f1910e))) (q (q (w 0x14ec2098b009cbf 0x399e0a088a49ccb 0x1ab407b83531af1 0x211469884e10a7a) (w 0xf1c22a891486a7 0x14ec20986f09af3 0xeec1df889e9cd3 0x39b63648d3a9cd7)) (q (w 0x22da737c6650e05 0x20a738c8c1094e 0x11bc3814e7380ba 0x39de08581789ceb) (w 0x1c8273cc099116d 0xf3273dc7a3011a 0x11bc5484e7d8d9e 0x105c4898c690e02)))) (q (q (q (w 0x30cc1ba8e769523 0x107421081789cff 0xf2c2b64e818c62 0xae43ca4e83878e) (w 0x2d2e29a8b4a8f2b 0x2026f8c0fd1be1 0x98c01a408180ba 0x98e3638b36806b)) (q (w 0x376a594c5bf1651 0x170c6ef4b37896e 0x33d62dd8cf49bbf 0x2cd2569c5bd15a5) (w 0x16f43f44b358abe 0x303620b8c0c8fd3 0x302a4b3c5bf12cd 0x170c6124c0b8b7a))) (q (q (w 0x340620b8d00984b 0x389a651c5c31945 0x15847344e278e22 0x31062a68c409cd3) (w 0x378a429c5bd10a5 0x83c3844de383da 0x1c263868940841f 0x2f323e7c5bd0f9d)) (q (w 0x1c4442449418b82 0x1efe2dd87be9093 0x1aca5e6c711191d 0x1c446f346b38b46) (w 0x277e2e189de991f 0x20ea241c5c10905 0x170c55e483b8e1e 0x2d8e2e08b62957b))))) (q (q (q (q (w 0x2be05780050161 0x2c60a8800702a9 0x2dc20a8c5ad1669 0x16ec67d41558b6a) (w 0x2dc62b08c96966b 0x389a67dc5b71bc9 0x16dc4244de58b6e 0x2afe2de8abe9093)) (q (w 0x310a5bfc5c116fd 0x17043964c438b4e 0x2fa63868be89bcf 0xf5c254808b090d) (w 0x9c5cc4e278b6a 0x1400381b89733 0x3a162cb858e8373 0x366a743c5db0be1))) (q (q (w 0xf5c2f94e89888e 0x3a363f785e09d17 0x14fa747c46508a1 0x1b043754e9187f2) (w 0xf3c21287be9d27 0x86444647bf892e 0x17f45fb86329d2b 0x3a6625384869d2f)) (q (w 0xd9e3a7878306cd 0x1e0e3268e530c95 0x211a729c0a914bd 0xccc3754e9b87aa) (w 0x37d66fa86029d3b 0x3a7e212842d1531 0x3a86002844b0e29 0x3a8e2f486ab0b29)))) (q (q (q (w 0x1902752c42d0b01 0x144429e4ea7885a 0x6ee07a81ba9d53 0x20a755c4210089) (w 0x399c438408388ee 0x19b45368c709ccf 0x255e4ab80c09d5b 0x2bd236dc6070db5)) (q (w 0x4643904eaf89d6 0x3ace0d485909d63 0x1f925aec4cb16b9 0x29b437f47e5889a) (w 0x15042088a8c9d6b 0x33b43684eb78a7a 0x1bb2676c6731d6a 0x1bc275cc6cb0a2a))) (q (q (w 0x216a75dc419082e 0x132c7424ebd85b2 0x3afe1eb88a29d0b 0xd942a8811f144d) (w 0xd0e17a83428aa3 0x289e1b683710479 0x3b064ae87b70911 0x1bb24d9c2471365)) (q (w 0x6044484ec386f2 0x3b1e0fc89671d8b 0x1d9616487651c99 0x364e1458d9312d1) (w 0x176c72688270d41 0x186c60d482785ea 0x1a8441282c89d93 0xa2c0c08894904b))))))))) (q (q (q (q (q (q (q (q (w 0x1d043c483890716 0xa2c52b4ecb9d8e 0x3b160c98ec494af 0x91c7268a5b0681) (w 0x2de252dc2f50bb6 0x99c30c845d0a06 0x190435286a10806 0x296c16485f10bea)) (q (w 0x24f44cc85db0516 0x1de450f877d14a2 0x1de612382f50682 0x153467a89bb0ba1) (w 0x1b8c63845d1823e 0x4ac08d887a8efb 0x22cc14588be90f7 0x2de6387872894b7))) (q (q (w 0x21d4387855b1269 0x86442b4ecd84b6 0x1c3c49b4ecf8436 0x6240c988889da3) (w 0x3b560c1888a9da7 0x21ec439811d1171 0x21ee4e58ad290e7 0x22e6165895f12cd)) (q (w 0x21c76bc24713dd 0x217c466889f0236 0x262c2424ed990ea 0x21c45c498b8596) (w 0x36ce6d9870a9173 0x363276dc4bb0d29 0x10744854d8d89d6 0x105c4854edd8826)))) (q (q (q (w 0x11247324edf881e 0x1ac42fb80f70016 0x146c4218eaf1216 0x29fc76e83cd1952) (w 0x13ac2c78ab91b1a 0x379404c892c9dc3 0x21562e288549dc7 0x3b961eb80990911)) (q (w 0x37fa773c12b0689 0xbcc1a34dff852a 0x98418f82349dd3 0x3bb609f800a9dd7) (w 0xdb40a64eef826a 0x3bc6004800506ea 0x27ba779c6cd13a9 0x13546d64ef58132))) (q (q (w 0x243648688e09b5b 0x25a445f824711f9 0x9cc1714ef7859a 0x35413a82e29df3) (w 0xf5c2434efb81b2 0x3bfe3c6857e9dfb 0x3c0615f82b901b1 0x7e2781c59703cd)) (q (w 0x22e2782c193010e 0x96c39648b98516 0x2b962ab8ae49e0f 0x1c8e1b1835f0e45) (w 0x17c2784c06f03c1 0xdbc11e4f0b848e 0x3c3e4db892e9e1b 0x2932788c0850931))))) (q (q (q (q (w 0x28c4254f1389e2 0x32960428ca49e2b 0x34e278bca510c79 0x36fc6fa4f19888e) (w 0x154c2ab8c9e9e37 0x3c7e2248d209e3b 0x125a790c44715f5 0x1c4a791c09f0892)) (q (w 0x186c3754f25831e 0x343e687870a9e4f 0x193a502c6051409 0x3cae3308f29887a) (w 0x3cb633084410c9d 0x3cbe35a884509e9 0x3832798c1270e25 0x106c34a4f338c3e))) (q (q (w 0x40c0ab4f358842 0x2b4e3e58ad29e6f 0x33ca79ccbc7136d 0x167468d4f3b8972) (w 0x1d6e3ad871a9e7b 0x1e2479fc25b1099 0x1adc6084f418716 0x3d0e12d870a9823)) (q (w 0x1c027a2c6b71481 0xe9c38d4f478d82 0x24546d784969e93 0x1b6e38686da9b5f) (w 0x39327a5c59d0e51 0x100c30c4f4d8bb2 0xf3230cc5f10bea 0x3d3e34989fd08e6)))) (q (q (q (w 0x3d461b182410681 0x3cc2792c18b1e49 0x17842f84f318242 0x3d562ab85ce9ea7) (w 0x1772534c28b14d1 0x28b27abc71b0eae 0x178c1cb4f598d96 0x3d7632c8e4c9eb7)) (q (w 0x1a827afcac314d5 0x1fb411a85dd0d76 0x3d8e16882cc9ec3 0x1c7a7b2c9b70e01) (w 0xb227b3c093011a 0x3fc1864f698506 0x3db636387009ed7 0x1a0c34084070c2d))) (q (q (w 0x1a4a30bc2a9055a 0x21cc45246818cbe 0x3d3e28a8f4e9edf 0x366a4afc95f0595) (w 0x3dc63298a3500ca 0x3dce15782b90c9d 0x1a4c34a866f1851 0x391625e8e448cdf)) (q (w 0xa2c1c4466f8cde 0x3dde03c80d89eeb 0x3de6197832b0dfd 0x34ca7bdcbe31711) (w 0x107463b4f7d8b2e 0x2ea263bc7731d26 0x1dcc7498f47083a 0x18bc20e86ec9eff)))))) (q (q (q (q (q (w 0x29027c0cc3b0d9a 0x178c5ec4f838b2e 0x3e1e25f8a6a9f0b 0x1a5240bc8170cb9) (w 0x12527c4c61d097e 0x1b343394f8b884a 0x2eae7c38baa9f1b 0xdcc31085690de1)) (q (w 0x213452c86409f1f 0x200c30c4f918bb6 0x3e5604c89669f27 0x295262ec30918b9) (w 0x34045b34a55885a 0x3e5e652863e96cf 0xbf27ccc36b1ced 0x24b42eb42fd9032))) (q (q (w 0x24b61e786009033 0x6627cdc61f1db5 0xbf20ccc7190e7a 0x19a432742fd81d2) (w 0x1c661eb8a2e8cd3 0x1cf61e6862d0de1 0x3e7615e82b51c69 0x3e7e4508ded13f1)) (q (w 0x21aa7d0c4210085 0x23ae4758863094e 0x1bac28a841d0ad9 0xb7c34a4fa38dda) (w 0x22727d2c4bb0c52 0x29e443b4e799cf2 0x21cc08f887094f3 0x2640fd4fa78a46)))) (q (q (q (w 0x1bb27d5c11d1f53 0x2d327d6c6cd06ea 0x19947944faf8d82 0x1f44292857c9e53) (w 0x3ece640864a9f63 0x3eca4a6c94d0d09 0x91c4d74fb3960e 0x3ed61358c1a935f)) (q (w 0x13fc22c80931cf5 0x15f42bf8d5109b6 0x24d44e5840512a6 0x167442687290e16) (w 0x3ec45af4e7b8306 0x14b27d8c93512ba 0x24d45af87c50aea 0x2d243a24fb792ba))) (q (q (w 0x3ee631586949693 0x218262dc60518b5 0x3cca7ddc8d70116 0x147c0894f3385be) (w 0x33bc6f24fbd81de 0x1c4c4084cef894e 0x3f0650386f09f7f 0x35427e1c6551691)) (q (w 0x254c6a84ad395a6 0x15ec07587129f8b 0x25c048847d0afe 0x3ec60c98fb09f8f) (w 0x3f264738189111d 0x35c27e5c26b0d21 0x186c3784fcd978e 0x23bc09588ba9f9f))))) (q (q (q (q (w 0x3f463a38d5091df 0x15fa7bbc2dd1eed 0x1ca44e58fd388b2 0xd2a7eac59b109a) (w 0xdc09e80a304a6 0x3f5e03c81e68697 0x3f6600280070385 0x3f5a7edc07b03c5)) (q (w 0x350472c4fd7876e 0x4340f14fdd88f2 0x3f86085816e9fbf 0x36a514ca29120d) (w 0x1d5c7a94fe384d6 0x3f9630f86949ea7 0x384a62ac36f18a9 0x34f27f3c667076e))) (q (q (w 0xb7c7cd4d3d9312 0x34b40918b5e9f37 0x3b6a7f4c0931ece 0x193a315c2df0c56) (w 0x1bc06a4feb8cca 0x3f767ee81e69fdb 0x5c2574c2f515d1 0x128c7aa4fef8a2a)) (q (w 0xdd436286ec9eab 0x3a2e1238e8a9fe3 0x1a0432f841918d1 0x244c0f14ff39c1a) (w 0xddc31186ea9feb 0x3fe61da823c9fef 0x4340b94ffb876e 0x135435245678ace)))) (q (q (q (w 0x16643d14ffd85ea 0x400616e886c9fff 0x5da801c1970e3d 0x654801500586f6) (w 0xf3c6238820a007 0x260e4c1888c988f 0x8f239eca9b0e79 0x132c2c950078762)) (q (w 0x402626787988b27 0x7d43908fd50f45 0x402e046809303e6 0xc1c462828b1609) (w 0x3a6c297430785d2 0x18345e84b058a5a 0x166441987a31d37 0x48c49a8fe90e42))) (q (q (w 0x24c0468b0503e6 0x1f0439688390a96 0x7c47e94fe9909e 0x3fa42cd89350b9e) (w 0x1cb442687dd1396 0x8444464fd38a96 0x2c8e1458b229fd3 0x1602806c59d1119)) (q (w 0x2a807c1910866 0xabc11e5011834a 0x222a80ac2772027 0x91c74350178422) (w 0x22ac7828868a033 0x3c14431501b919e 0x26346a8501d9146 0x85c42c498d8b3a))))))) (q (q (q (q (q (q (w 0x3af4456501f8422 0x234414589049d7b 0x407c6ab885aa043 0x231c04c889e9aaf) (w 0x36ae6d588d0a03f 0x1302811c211103d 0x3640698465007e 0x406e80d88f4a04b)) (q (w 0x224c813c5db1c99 0x40ae10a8876a053 0x21f443a8f9510e1 0x4747db487d90f2) (w 0x8444374fb78a9a 0x864444502d842a 0x23b210cd02d10e2 0x374a816c8790ab6))) (q (q (w 0xb6434282cd0c26 0x40be2ad88d48c27 0x5764a9873702b9 0x2162818c36d1a05) (w 0x2166767886f043a 0x21be69282b3179d 0x220a43ad02f10e9 0x174c2ea902d094e)) (q (w 0x85c10e88709107 0x216c10a88569d9f 0x22c43248579d9e 0x14740884ecf91ce) (w 0x320a817c1e103ce 0x34c45a65033888e 0x34c4316856ca06b 0x333a316ce930ee6)))) (q (q (q (w 0x197c3c150378a12 0x40ee51a8ea0a073 0x1aa81ec4a7126d 0x408c700503f88ce) (w 0x337c29f4e0190ea 0x21940c9885ea047 0x41060fd81f7010e 0x239a821c3cb0add)) (q (w 0x163280ec8c7203a 0xfbc811458d8916 0x41162258c86a047 0x2d045d98f1f1325) (w 0x31e466f89431cba 0x7e278fce9707de 0x1d1c4d882cf00a2 0x411e046895d0e16))) (q (q (w 0x382a40cc4a71031 0x14fa705c7dd0952 0xa5c329504987de 0x28463968a10a097) (w 0x1ab25dfcbbf1511 0x413636087731696 0x14f42a084110add 0x41463038a10a09f)) (q (w 0x232a829c3ef1291 0x3aa43684e099c12 0xf3c5954a47948e 0x415616a82349d53) (w 0x20e425684af206d 0x1cb476889350e12 0x379c3ee50378c0e 0x2a6f3c4a70bae))))) (q (q (q (q (w 0x64309505795b6 0x28de3038a368c27 0x253282cc03104b1 0x29a447e494d8c0e) (w 0x62c309505b919a 0x27e40fc82cd031e 0x85c04382d90962 0x26c451b895d0e8e)) (q (w 0x184e396870b1036 0x2242678c2d919e1 0x26f282ec81f1232 0xa2c53149bd8bb6) (w 0xb2a82fc42514c7 0xc643b8497192e2 0x3b3676688d4a0c3 0x112831c1b11b19))) (q (q (w 0x419606980d90836 0x20a755c27d1d55 0xcd47de4083857e 0x3e9e19b8fa69f7b) (w 0x383a77ec5c11df9 0x16cc79e4e0f8b7a 0x403e2df900e9e7b 0x3bd2772c5c11dc9)) (q (w 0x16dc5724ef58b8a 0x38ae3868e2a95cb 0x28da7aac70f1ea9 0x8ec7564a378e1a) (w 0x17062e08faa9d5b 0x249a2e1c5c3134d 0x16d42e849278e1e 0x17462db8ee28b6b)))) (q (q (q (w 0x3772118c2310c2d 0x16cc4c645c58b8a 0x26362de8ec08c2f 0x3f1a0aec21302b9) (w 0x16ec58242138b7a 0x16ce2d98e7a8b77 0x3d524d3c70f15c9 0x16f472145b78b6e)) (q (w 0x2b962df8f048b7b 0x19ba582c71119dd 0x84430b466f85ba 0xc1e2df83068c2f) (w 0x12122d9c2110b65 0xf2426345bf8952 0x2e640158d72898f 0x35ce159823c99df))) (q (q (w 0x377644c90291129 0x1a5a721c1891129 0x3afc4544e7b8c0a 0x3b0634e86409d7f) (w 0xa2c81082d910d1 0x23262a588c89dc7 0x2dba782cf350085 0x1ea41ef4b6f879e)) (q (w 0x3d562bb863e9e6b 0x1f241c58b551a35 0x9c478f4b558f0e 0x3c7e63c8d972046) (w 0xf327d5c4eb0b15 0x150c5c64bef97de 0x217c0438d50971b 0x92a6a8c8cb1116)))))) (q (q (q (q (q (w 0x1d3c3b8875d0002 0xaa418c825f0003 0x25a4591838d059e 0x1e244cc874f8516) (w 0x1d760c987410e8a 0x16f23b8c28b15dd 0x6242ce8de5131e 0x35466a8889e931f)) (q (w 0x2a827e3c08b12d1 0x145c8275021842e 0x32bc18481450d62 0x5144df502389de) (w 0x419e2538efca053 0x962834d02b1141 0x874430506b84de 0x41be6f682cea0db))) (q (q (w 0x1252838c09f1d41 0x164429c89b70972 0x41ce04f84490b2a 0x84444681a12021) (w 0x1c120d5c1ab1142 0x16cc48050118caa 0x41d6454889311e6 0x41de1f289970799)) (q (w 0x1d6646b85970eb1 0x20626f3cde7126a 0x236c83988d71bda 0x156c67888610e92) (w 0x231443b88a10c0e 0x23ca40cc11511ba 0x33c646688a90e92 0xeec1df8819029d)))) (q (q (q (w 0x379c46d414f8012 0x152c46288a10e92 0x132c2cb87de9033 0x23623efc5950b22) (w 0x53c09c81411032 0x3ffa09cc3bb022a 0x174c390814f895e 0x20662ad81170bae)) (q (w 0x89c0378fd71df5 0x12742cb859d111a 0x2bba6f3c5d70ba6 0x402c4f480e5058e) (w 0x152c2a98557193e 0x24c40c88771bce 0x21844b38f95010a 0x3f543ee8747107a))) (q (q (w 0x1cb44ae884f0c26 0x228446d81930e92 0x184e02388dd118a 0x3f5a656c09f1959) (w 0x3bec01f8de79752 0xcdc3094fff81aa 0x1d62309c3bb077e 0x3a623acc935207a)) (q (w 0x25746f688d70f6e 0x14fc26f83cf20ee 0x150c2a588d90a7a 0x4e41df86130eb2) (w 0x2ea47ef83cc8273 0x27c7ff84b9096a 0x16645f4461380de 0x454584853e8eb3))))) (q (q (q (q (w 0x37e41e9842d0eb2 0x129c2438cfb079e 0x184c6f688d703fa 0x22841088193111a) (w 0x28dc43083bf20d2 0x1f7440d87470f6e 0x231446d872d12ba 0x21da3acc20d11ba)) (q (w 0xb444a64b09a0da 0x235c0319025094e 0x16ac03786130b22 0x37844508211111a) (w 0x83446e83bf20d2 0x4e61dd81390eb2 0x152c7d8814f0bad 0x1c840018739025e))) (q (q (w 0x259c049808d1032 0x25747ea87dd0e8e 0xe0c987490e5a 0x10942238a6311bd) (w 0x174c81b85970b22 0x213452c872d0fba 0x21dc0a089be825f 0x150c2a5855b11b2)) (q (w 0x4bc81e88d6829f 0x228400188db029e 0x37c4628337077e 0x3fe40f2412f8016) (w 0xf401f8ba91fae 0x1e41db81e0829f 0x5bc1b5836f047a 0x8444468103029e)))) (q (q (q (w 0x41a46f088a10266 0x2c097820d077e 0x4be09c83bb11ba 0x4e6081822702dd) (w 0x237a309c103029d 0x235c6568495190a 0x3b4481b903d093a 0x1ce6427883d0c0e)) (q (w 0x171c33f863717d1 0x154c30385810afa 0x176c53747598aae 0x1d6446d84eb11c6) (w 0xf3c26585ef0bb2 0x21dc0a0853f0a7a 0x150c2a5855b11b2 0x20f451b88610e72))) (q (q (w 0x2574427881b0fa2 0x19446e86070e5a 0x1ce60bd806700be 0x1674450819b1119) (w 0x237a001c0df0006 0x236c4978d3920be 0x40f42cb88d70006 0x296407e8935206e)) (q (w 0x14f446c4003909a 0xc06fc5430a96 0x1ce400580f501fa 0xe46e88c5066e) (w 0xad401f8ba90e09 0x195406c80d51df6 0x206c4a68e2b093a 0xb541b347058e5a)))))))) (q (q (q (q (q (q (q (w 0xc7c35b870505ae 0x181c19b8a110e12 0x206c51b886102b2 0x15f2382c8dd0e5a) (w 0x152c2e488d916ba 0x25743e887050a86 0x236c108888d041a 0x2284108888d034e)) (q (w 0x16402f83bf20d2 0xd62382c00302f6 0x41a40de813920d6 0x1ce607a80fb077e) (w 0x68c3accfe91141 0x1ce44304819835a 0x284440d835b146e 0x3f406f88190e5a))) (q (q (w 0xc382800b01ea 0x35a001c8dd0c0e 0x4ba382cae720d6 0xe47083bb0006) (w 0x4540a08e0110e1 0x21d448c8e02825f 0x1ce608a814110e2 0x220444285db070d)) (q (w 0x109422684cb09d6 0x16ac5af85910b1e 0x504097887110ea 0x29644ae8747022a) (w 0x399a40cc84d143e 0x1ac243ac11516be 0x403446d488589c2 0xefc7848758937f)))) (q (q (q (w 0xc4c1928327041a 0x152c4f3852c94c7 0x29be2d5858e93cf 0x235a5aecde70479) (w 0x321646f88db1d4a 0x7a26f3c03f01a9 0x2e342be4327864e 0x38064ae87d1126a)) (q (w 0x259a733cb5f022a 0xc4724e99a016 0xf242868e908007 0xf543cc4e9189f2) (w 0x33d459a81290246 0x32660348c989d4b 0x2374471893f11bd 0x3f7e7e989669e13))) (q (q (w 0x3a9445148af915e 0x3e544544ea59816 0x24c475288cd11d2 0x234a7ffcb35079e) (w 0x33847ff8901115e 0x16642cd849d077e 0x152c49a8ed10b2e 0x1f143a3804711b2)) (q (w 0x22be00183bb12ba 0x234e46287491141 0x235a7ffc1150292 0x3e544b38641194a) (w 0x237c450828b0bb6 0x1d1c1df8ca5918a 0x12744268a5912ba 0x3e5646e88e31da2))))) (q (q (q (q (w 0x218239cc1490e71 0x3294572900b8976 0x1d1c46288e31142 0x2b964268a5912ba) (w 0x33c445482f91d31 0x2b9482d88cd1202 0xf241fc87010746 0x13e4288850f077e)) (q (w 0x155c39c80df0a7e 0x3e542a1855b0aa6 0x244ae8747115e 0x40e2457c3bb0006) (w 0x226644c89019896 0x2264752890120e9 0x166c24e83bf1936 0x1f142cb85990b3a))) (q (q (w 0x11c4ae89351da2 0x226646c854b0bce 0x3ffc480ce911afd 0x24768849d1936) (w 0x325427c4ae58bce 0x2b942ad873901be 0x24001895d0e8e 0xc1dd88af1132)) (q (w 0x22be08a88d29133 0xffc42383dd11b9 0x234e46c852f0a5a 0x2b96216901f0911) (w 0x325646f83071141 0x1d5264dcfdf1155 0x48c389882f1d36 0x2992678ce6b0252)))) (q (q (q (w 0x29a457783a30aee 0x326c532c5970516 0x29644ae874719e2 0x1664427891f109a) (w 0xefc2a589350b36 0x23f459188a89937 0x3cbc1748c9b119a 0x3b442cd88d3077e)) (q (w 0x152c3e2872b126a 0x2446c895d0e16 0x2c8e2f28699008e 0x2992678c3bf1141) (w 0x20dc1e64a6585d2 0xd64532901a906f 0x2b9c11e827305be 0x36ec34786950cda))) (q (q (w 0x12744628bd9106e 0xc49a8ed1115e 0x29644ae87470bca 0x2b944634a65909a) (w 0x233c4b78837198a 0x231e1e7895d0f6e 0x228c572ccc5106d 0x380455f849d0326)) (q (w 0x19b47174e6b8e52 0x33145e28695203a 0x383c4b788371b76 0x1edc3a38e6b0b8e) (w 0x150c29f83cf12ba 0x259c04280d48b8f 0x20dc037803f044e 0x220480d88ab12de)))))) (q (q (q (q (q (w 0x3cf45ec85c7112a 0x37c29f84cb118e 0x29942a1855b0e72 0x1d1c3e883bf06a6) (w 0x226459185e512ba 0x25e2591c0030776 0x165c24e8a411592 0x213c49a8ed1123e)) (q (w 0x193c4b78c989593 0x13845e283f90896 0x236439c80df0a7e 0x1d1c2a1854b0ab6) (w 0xc32f895d1592 0x22661dd88991646 0x2c8e5e2896f106d 0x331643889f3106d))) (q (q (w 0xefc46e8ca511c5 0x1cb43ee85d7093a 0x213452c895d0e8e 0x33140054ca58776) (w 0x1ca4700849d0326 0x3806271800a998b 0x33142cb8ce1079a 0x5d41138a06998b)) (q (w 0x1a540798ddd02e2 0x13e443e86550cda 0x325c5e28dbb082a 0x331429f83c9181a) (w 0x37c2658f3d077e 0x152c2ad88d90e72 0x29644628ca50a86 0x257442687470fa2)))) (q (q (q (w 0x325e1dd88990006 0x228c8238fd31579 0x25743a383d70bda 0x1e8c49887ff174a) (w 0xff436c83cf0ea6 0x20dc35b852b078e 0x1ad442286af0996 0x23641df800b0612)) (q (w 0x1a642f280030cea 0x16642cd85d7093a 0x25743e287dd0ba6 0x226464b872d1072) (w 0x20dc72b8ab48bdb 0x17b41df8353115e 0x226400185d7093a 0x1cb43ee8c970bca))) (q (q (w 0x32bc00545ed8776 0x17b42a1854b11b2 0x3ab22f6cc971132 0x22be81c8a390562) (w 0xc2f683bb0bce 0x23642a58ac8992f 0x2a22652c5ed0006 0x248c2b186610966)) (q (w 0x32bc0a290231afe 0x325c0058ca509de 0x17b644c80030bda 0x124c1e384691511) (w 0x109457b48999262 0xf2c259883695ef 0x124c1eb88e6992f 0x1a3c3028dd10bde))))) (q (q (q (q (w 0x18f4212865511e6 0x127414585db1f22 0x24dc47a883d14b2 0x23cc564884f109a) (w 0x23642a588f91196 0x32961dd85ed0006 0x24dc2cb849d177d 0xa2c31e8655126a)) (q (w 0x23d42ed884d14b2 0xc2f388cb115e 0x10d25dfc8f911e6 0x1d5448087ab08f6) (w 0x156c2a985570e72 0x1d1c0058047177e 0x190431e845d12ba 0xa2c2ed884d14b2))) (q (q (w 0x23cc47c88af11ea 0x1eae46580030bce 0x165c5298a470df9 0x2c8a5dfc145126a) (w 0x150c701853f13e6 0x19543d58145177e 0x23d414585db0c7a 0xc4268a59115e)) (q (w 0x23e42f388cb11e6 0x18f61dd85ed194a 0xd622f6c5ed11b5 0x38344fb827104f6) (w 0xd6457387ab8cbe 0x28e4158903891e7 0x2b9e1e78cf693ef 0x29644dec9bd11bd)))) (q (q (q (w 0x2134564859706fe 0x23744718935109e 0x2c8e37d8f389593 0x17b25dfc9f504b1) (w 0x2f12564c0031592 0x137c83b83f90caa 0x176c06f853f1c9a 0x238c46f800b1032)) (q (w 0x213452c88dd118a 0x40a400185e7115e 0x152c46c83bf0a86 0x17b41dd8ac90ab6) (w 0x37c2d5812e9033 0x152c46c855b0b1e 0x23744de88e2825f 0x104420a8174937b))) (q (q (w 0x32966fc88d69593 0x236429585910892 0x132c275895d0f8a 0x23642a5800b0b1e) (w 0x20642c784f109d6 0x5240974caf8bda 0x152c46c84eb0a7a 0x257449a87470a86)) (q (w 0x20641dd8caf0b2e 0x28b4249412f8bda 0x37c39c88d88bdb 0x235a40cc54b0ab6) (w 0x32be46e88e310a6 0x162c2658ca50a55 0x2c0338adb198b 0x25743e2859711b2))))))) (q (q (q (q (q (q (w 0x4bc49a8937093a 0xa2c7c84ddd8c7a 0x237446288e311be 0x24d42cb8d39084a) (w 0x37761dd863d1bba 0x380e033805f0e29 0x3e7a564cac907f5 0x409c4714e57822a)) (q (w 0x39ae46f88dd118a 0x19544268e9194b2 0x415c56384df1726 0xcac1dc4e9999c2) (w 0xd6428b87011d37 0x248c5df866d209e 0x3f40d19029175e 0x338474c80fb01ea))) (q (q (w 0x24d449b8597093a 0x18f46ee83bb025e 0x19547354ddd8006 0x29642c284df1726) (w 0xefc43a884d0a7a 0x150c2a5855b11b2 0xeec097817b1bba 0x179c1dd88af0c7a)) (q (w 0x1dc447e463d8006 0xba44698c9b119a 0x1a640058f2f008e 0x1f040bd8fd50bca) (w 0x152c42788db126e 0x3f435a477191b2 0x17943b8887581f6 0x1dc61dd863d025e)))) (q (q (q (w 0x236c5e983bf14c9 0x17943b8863d0776 0x10545f3901a91a7 0x231c41b85c710fa) (w 0x17c5ec896f15b6 0xefc0de81c300b2 0x1ce426584e10a7e 0xc38589531032)) (q (w 0x236c3b885e5025e 0x156c2a183bb0c7a 0x18f4097887511a6 0x165c2c545c78bca) (w 0x380c66247398996 0x1f042cb800b00ce 0x23642a5884f126a 0x21da3b8c12f0b8e))) (q (q (w 0x3adc0a089350ab6 0x19c2c585970b4e 0x21d43b884eb0016 0x4bc31e85e50b8e) (w 0x19c032897a8b8f 0x171c001812f0016 0x20fc69e8d448ee3 0xd6c13986dd047a)) (q (w 0x1adc36488f30f56 0x3d407e80df0d62 0x4bc001877101f6 0x1142097c63d0b8e) (w 0x32bc46d448d891a 0x35420a83fa8b8f 0x171c25d809f1132 0x8346f0875900de))))) (q (q (q (q (w 0x152c0978003077e 0x366231ec00b11b2 0x12ec44c83fb0822 0x4cc081854b0b8e) (w 0x41a46f0875911b2 0x834001863d077e 0xeec457463d825e 0x18f62f380030c7a)) (q (w 0xd623b8ce311bc1 0x1dc41dd836b14c6 0x12ec04f80d90e0a 0x834005890100de) (w 0x41a40a087591bc2 0x158c5ae4705877e 0x4e40b8836b06de 0x1c140818141029e))) (q (q (w 0x41a46f087590c7a 0x4bc1068003077e 0x10540778170829f 0x226400583fb0822) (w 0x45425d88af1c06 0x23644f3854b0b8e 0x378483485e7041a 0x171e0d5884f0f82)) (q (w 0x2c48084bb15b5 0x18f683481411bc2 0xdbc70287711db5 0x12ec5df835906d6) (w 0x18f407d80fd1afe 0x41a46f085c70282 0x4bc001814f077e 0x179464a8f2e829f)))) (q (q (q (w 0x183470d45c791b6 0x235c2f7852b1dca 0x18d483885e1194a 0x4a438f87ed0b8e) (w 0x3f4c0c981fd0246 0x1a6446288db1142 0x254c427883d0f82 0x11c42887b50e16)) (q (w 0x23746f088d90a96 0x15f41d18f028b8f 0x1ad414584cb1a1e 0x272c2f28c9511be) (w 0x18364508193109a 0x256a31ec4bb1959 0x15f42c08597084a 0x183431e8d7f0996))) (q (q (w 0x231446d88a10326 0x1836037884d1396 0x25e231ec4bb15c9 0x1832382c8371b76) (w 0xc00585c70282 0x1d646f09069041a 0x124a306c12f077e 0x32940c984bb18b2)) (q (w 0xf3c46288db1142 0x13bc46c854b0a56 0x4cc08181010996 0x1f044e5860d0612) (w 0x1d641dd884f109a 0xc1df90691bc2 0x3212306c14f025e 0x325431e86b50996)))))) (q (q (q (q (q (w 0x5444bd88db0bca 0x1942e381410006 0x41a40bd800b1cb2 0x21344e587591bc2) (w 0x29c20d5c12f0356 0x41ac0b745c786b6 0x3f406f85c706b2 0x6ac07d80f501de)) (q (w 0xefc834872d1072 0x4bc106814f0c1a 0x12ec224849281df 0x26f20a7c3cf194a) (w 0x29642f385ab115e 0x1d64427884d06fe 0x4bc07783bb077e 0x53c29541ab8006))) (q (q (w 0x152c46c884f0f82 0x29bc26584eb11b2 0x301a0a7c7591bc2 0x2c27883090266) (w 0x41a400181ab029e 0x4bc07783bf0eb2 0x6ae0d1800a829f 0xefc3ac814f034e)) (q (w 0x2182077c12f01de 0x4022097c88d0436 0x12ec791414f89b2 0x171e1778da48437) (w 0x18362238d77155d 0x28cc64183f30bcd 0x2a5231ec005088e 0x1c2e0038d8709f2)))) (q (q (q (w 0x22123b8c00719dd 0x18c24c47ab8d8e 0xc2427786b49033 0x2216221858a90fb) (w 0xe32463c51302e1 0x104c1fc48d38516 0x23f666b800a91e7 0x20b2442c885158d)) (q (w 0x3e9c7b7496f9ade 0x264c22588fc92f7 0x8c12a49bd928a 0x1874300842313ea) (w 0x264c233892493cf 0xf2c2728ac694c7 0x29c6053820a94cb 0x1152572c143196d))) (q (q (w 0x362c0054b5d800a 0x2f660d88bf4977f 0x1aba5f3cd9d1215 0x2fd63768ab3150e) (w 0x28ca603c61b1861 0xcb40894c5987e6 0x22d264ac17102ee 0x119c2274c9b94f2)) (q (w 0x237476b88b4995f 0x32de12d88a11bda 0x331601580270a7d 0x229c4518abf1155) (w 0x96c0c9857c99af 0x34f648c87cb19df 0x28426b7c1150996 0x326c47288770ab6))))) (q (q (q (q (w 0x87449a4d9984b6 0x96c4318879205a 0x12a410e872890c7 0x87612d88691102) (w 0x3bfa43cc1931ccd 0xa2c12d842d1da6 0x19045a7857a9bbb 0x1e1c216828b1eea)) (q (w 0x1e1e12d88050f92 0x12a40458e0b0ba9 0x132c55f47c984b6 0x2d3e3e585bc900b) (w 0x96c1238769059d 0x3816331823c8ed3 0x2a223f5c46d0fd5 0x1faa705c46d08e6))) (q (q (w 0x313a72cc4671ee6 0x33bc66b4c4f8c52 0x399e04e800a99af 0x1aa74cc0f70699) (w 0x11d46a14ea5815e 0x17dc3564ed788da 0x46c2e84ee58dd2 0x3b9429d4f23842a)) (q (w 0x2e8e5d188aa9dcb 0x96c55f8d1b1129 0x14f40a48d7a9e73 0x272c79c4f6f95ca) (w 0x279a79cc25b109a 0x18741f5860106ae 0x239c69e88a29f2b 0x14f408a905c9fa7)))) (q (q (q (w 0x3ce42de84cb1156 0x1d1c42689cb1da6 0x39927efc25b12ba 0x25926b7cdbb1ade) (w 0x27546cc4fff87da 0x132c79c88daa013 0x1a3c3029009174e 0x165c4ea846d08e6)) (q (w 0x326c57888b4a013 0xba408a900d84b6 0x143c3d5853d174e 0x27541df90090b62) (w 0x12fc431500991ae 0x2ea41f58f9519ee 0x236a431c5af0b2e 0x12fc10e828b0f9e))) (q (q (w 0x2edc7ca8cf70bb2 0x132c4318ba907d6 0x16bc4ea859717de 0x237a10ed0090b5a) (w 0x165c46d8863957e 0x165c431500993aa 0x132c80488d690c7 0x8747b7c5e51ede)) (q (w 0x244444b421d8702 0x16f429d8189079e 0x3ce44e587b70996 0x96c216884d12ba) (w 0x275446b88db11be 0x239c79e888ea013 0x8742cb9008911f 0x132c4ea8862843b)))))))))) (q (q (q (q (q (q (w 0x235c2d785ad17de 0xe047b7821d11b6 0x27543ac8fde843b 0x87446d859711ae) (w 0x3dbe7ca8ba890c7 0x3e566bd80f70d69 0x395c29e4fdf8a7a 0x21344e58cd70996)) (q (w 0x96c10e89d50b2e 0x14f40a08fdea013 0x179466b901d8996 0x41a45d484bf1ede) (w 0x218c4ea83810b2e 0x40245a3821d1bc2 0x3dbe46d825b13aa 0x2fbc0a085e51fbd))) (q (q (w 0x220c66b84cb0a7a 0x21344ae89cb1312 0x2e8a804c25b0702 0x40225d1c25b19de) (w 0x40262d685af0b2e 0x2fbc2658b471745 0x16b42d789d50b2e 0x40748344b4784b6)) (q (w 0xe0442689cb19ae 0x235c5a385e504b6 0x8744ea85972012 0x87646d8f6f10c6) (w 0x218e081813502e1 0x2f4c1e683bf1b21 0x2fec2f18c1908e6 0x14fc08a8d3c968f)))) (q (q (q (w 0x22845f783eb0996 0x178c2398bd3079a 0x16c25d1c59717f6 0x2fec2f1847317a6) (w 0x379441b88969833 0x272c4c488d71a36 0x16c4236884d12ba 0x165c58084cb0a1e)) (q (w 0x328266bc25b13aa 0x335c46d4ca1878e 0x335e10e8c191942 0x238443b813b0e09) (w 0x235c47284a70ab6 0x165c49a8729093a 0x96c5a385ad13aa 0x22ea382ccd7043a))) (q (q (w 0xd5c3f3811515fe 0x3794174853f047e 0x23dc35783eb17ee 0x197c37a88e71752) (w 0x165c5fd85e31746 0x25e46b788a086af 0x21e612d88789177 0x21e445184a71159)) (q (w 0x96c394849d1176 0x165c5d488db10f3 0x335c382835713aa 0x143c2d84357843a) (w 0x2fec6508b011c16 0x2cbc34247058cbe 0x212430385531042 0x225c44985b7094e))))) (q (q (q (q (w 0x1f4468d888f1136 0x1cb44ae87dd1036 0x16c422b88db04b6 0x328458084cb0a1e) (w 0x18d42cb87051832 0x2c222dbc21d13aa 0x9cc13a82df02f2 0xed40ef83b7047a)) (q (w 0xf345ff8ccb180a 0x16b42d7820d0cbe 0x8f401f8e7683bf 0x41a44908271035e) (w 0x199c37a86af1bc2 0x178c5a383eb0c06 0x17ca0d7c20d17f6 0x181c1238d9915ce))) (q (q (w 0x237447288e1116a 0xefc427883d0b5e 0x77c5d481af13aa 0x96c10e83570b6e) (w 0xaac21389548e0b 0x154c41086851652 0x2124303881b0fa2 0x2384396895d094e)) (q (w 0x237412d88a111ca 0x18d42cb870511ae 0x2ea40d783fd13aa 0x8741ab85b703be) (w 0x4ec1bc41af91b6 0x17dc6d3853f0656 0xefc4ba89c50f56 0x1b0455986e90ee6)))) (q (q (q (w 0x25d4357421d95ca 0x2b9410e85e5077e 0x2a10ec7730d82 0xde46178ed71d4a) (w 0x22b21abc4750452 0x34f444488ab131e 0x14fc08a8fd311b6 0xdcc4ba89c50bee)) (q (w 0xee415a897706ae 0x143c2d88da70656 0x186c77284cb09de 0x1ba43b98caf1566) (w 0x8740de85970d82 0x22aa1abc381035e 0x3b2c45388a31bba 0x8a415a8ad70ca2))) (q (q (w 0x11d41d183730772 0xba44ba832308da 0x1abc27785b11b4e 0xd5c2f28b0117a6) (w 0x1b0455987730b2e 0xe040d78ca1043a 0xe0410e875904b6 0x13bc1a6421d835e)) (q (w 0x36ec2f28e650d5e 0xe0410e8ba90c42 0x6bc36086e90ee6 0xd363608b10843b) (w 0x2a741958a010771 0x1b041c08ca11b4e 0x23821abc50f0ee6 0x23ac39485b78e22)))))) (q (q (q (q (w 0x7840378b0904b6 0x2c1da832d033a 0x5240a3820106f2 0x21e2382c4ef19ee) (w 0x8f243cc8db0b6e 0x21e483483751fce 0x189c2098dbb0e0a 0x39941ab85af1752)) (q (w 0x1dcc2cb821d069a 0x6bc36086e91566 0x14fc0168d84835f 0x8762f183eb17ee) (w 0x197c6028bff0799 0x195440d8820869b 0x1a9c2f886ff0fe2 0x25d473b43578bb2))) (q (q (w 0x31a45444705861a 0x1b64800823c90f3 0x17dc35686b70d92 0x20dc34786050c3e) (w 0x244c28a85431e9e 0x3ce425484cb0a82 0x262441c85cf11ae 0x27542a1895d0e5a)) (q (w 0x4ec2cb85b108e6 0x6bc28a8ca10ade 0x150c49a875904b6 0x96c2cb81af13aa) (w 0x328460c8e0a8e5b 0x222439688da9113 0x1cb60d785150b62 0x132c2ec8f951d6d)))) (q (w 0x235c2168abf0c82 0x165c1c088df0516 0xefc12d884d14b2 0x41a449a488f93aa) (w 0x150c2cb8923111e 0x6bc12d89d50b5e 0x16bc65d88db0e5a 0x396c1af0e5a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,74962256289190918019350622),(26,1188999232510689289),(45,6494024117452704669832),(64,111611974123661),(65,130302598029450),(87,113260302041231),(88,963870386419859607),(111,115458788237401),(118,534854176828936409132123234440),(119,74961887142613322904313950),(130,64383048328715367900954771),(151,10470162465),(156,55616380669045303061651592),(167,34759827421229969580310534),(168,1094492921246490777),(170,1540278906819895321),(174,8782516118010110126727959729545230),(204,27202970889757340920266758),(213,986374640459923590),(215,73450397984372782437875771),(220,837756402579759239),(221,8043492070650799120522),(222,981886983952629915),(223,986375739971616902),(236,121508115734677),(239,40380189014579919351441060076268527649),(257,936862535503847583),(263,38991215381850356149624857),(265,117580801518802893183508495),(268,86871888822305),(269,1085487920612253835),(270,73450914551753641461096630),(280,911232676960712175905661231149),(282,222104838832168),(301,95),(305,133606502260949),(370,16107577488),(371,128650578813027),(373,17833685210871661313736710),(382,34456525915544701768908806),(387,73448995856134409284182047),(403,66497856869826268782346380),(417,11437499272096421175318),(421,8523328107792261324935),(422,4929222291818727117477766762168508),(425,1094498968695120058),(427,4929187622242964945071329432428582),(435,2103172047373022330904),(446,136351858475160),(447,3449203),(451,7505387856700126030729720984199195),(459,1121529913650462902),(461,129207784546474),(482,220457719136328),(539,32039412254177976394047494),(577,26599578134329822517215302),(582,8043721780623295242378),(610,131955422773392),(611,117112015798416),(680,38690090808156164995727385),(691,75263491412736369298186390),(710,66499000698579723998519450),(713,990912328102002771),(729,576523980329181213),(730,284754017687187878264692801561),(731,1966209),(732,38688873214930670927953942),(733,6936839127603273488371326264623110),(734,12765628834750780792858),(735,12322848423038628798478),(736,10551929466762301792281),(737,26599578080272879938953242),(738,576504185160458262),(739,284757341052438048398643445770),(744,4169378535256933785622),(758,1085484072322023622),(774,8670956116774760267930),(777,48362825755862776908226697),(779,4722776354418281652238),(780,891425031574052344718489354278),(789,1085481323140030609),(790,75264598406561664846864536),(798,73148683042801838890008711),(808,113260302041103),(820,1058458625931321514),(823,1121528812594897041),(825,1099010266178748588),(832,132506923434160),(857,1094498968963555515),(877,13872496542763753201720),(898,4381461043096104420541146531512456),(900,4464634545523806421080),(901,8929206034605582499975),(905,213856219643910),(906,8486466158039661658246),(907,216055242899462),(908,13208332681419566997559),(909,213308745809960),(910,34456525915544702910005266),(911,222652312666118),(912,224851335921670),(913,1842038771873669164),(914,1896072624640409638),(915,1400676665629884486),(916,576512435524599840),(917,3547451),(918,614091710621416263979179294779),(920,3350797),(922,3514641),(923,3547409),(924,120410079993939),(925,3547417),(926,75264487744112721952964777),(927,3383583),(931,3514655),(932,38689094625413994817773590),(935,427444833521999235499864098696167518584846),(936,218256548134952),(937,216059672625224),(938,213310893555784),(939,3187043),(940,10604478497),(941,162181455118376),(942,5821333838919515698717910599196686),(945,194067023839246),(946,32644945174211963858010150),(948,576517380843585550),(950,38689795660247136882442254),(952,8929206034601757237383),(953,136905506881720),(955,3088695),(956,297140370178357800864439533623),(957,3449143),(958,9187564044323275612333),(959,1292563332980850710),(960,3547447),(961,1062978719843827884),(963,1022611918641283308761683296315),(964,3416379),(965,2974011),(966,1562782060006162458),(967,129758144315491),(970,130307833077937),(971,3187015),(972,3099395317538511470598),(973,3252579),(974,218258695880776),(975,3318109),(976,222656742391880),(977,224306009833544),(978,10551929453568162258970),(981,133605092925618),(983,3383631),(985,3039567),(986,3481935),(987,3514703),(989,3187027),(990,3383639),(991,4219253764885110406635521900691482),(992,3449175),(994,3514711),(996,4722780857471038914577),(997,2842911),(999,32342381650910976496230442),(1000,3514715),(1003,3431499767861029175324),(1004,391851652568793113),(1005,4722762847470307696671),(1007,4442347877523953961508349472407574),(1009,3023201),(1010,1058466323049701515),(1012,100949254004974105169363023),(1013,132505983885488),(1016,3383655),(1018,1508763056686776390),(1019,11585073225236054728730),(1026,7785102518687781052495),(1027,1396172513092231218),(1029,299615645461918801333137440793),(1035,4132561606655254822952),(1036,936862535571259531),(1038,3481969),(1039,86441664356061815668711446),(1040,1657386792527921231),(1042,35063091961341453757923366),(1043,35063092006408789804146743),(1045,287236849347507371761057022026),(1051,9150670554528199868616),(1053,36574286156393677350109216),(1054,3449191),(1057,133605831188693),(1058,133605831123122),(1059,27506272503542194532073478),(1060,62128581705807),(1061,1040445877024571527),(1062,27918336094),(1063,28186771550),(1064,28455207006),(1065,38689869442725882091987023),(1066,23879015370781403396653070),(1067,86871620321313),(1068,85772108693537),(1073,65289927079803932852248712),(1079,1094503917571096749),(1081,963870386016215063),(1082,133605830647955),(1084,9150670557827942645948),(1085,126034464712438064106168349),(1086,1094498968694874259),(1089,7140022271288023457899419649409056),(1090,8634067138824709456011),(1091,136349643120727),(1092,41210997091624210897829473525859721372),(1100,614091105900292572028834799814),(1111,9150675064176684843194),(1116,32342123247851514003447825),(1123,65289853522512868277403784),(1124,963872582959571002),(1129,1414189110893436954),(1141,131955220938833),(1143,8043744286519219970071),(1144,136353804386393),(1145,1049465170840576134),(1150,8523368657784717525126),(1152,599232500292500697545736077446),(1157,1094495120471548102),(1158,16107307057),(1159,1504246261309063238),(1160,1504264403250921542),(1161,14832836817),(1162,113813011112078),(1163,1360113478563782673),(1164,10551947470165694996502),(1165,770202407363797126),(1166,1058459725644046478),(1167,3449209),(1168,1094503917638443206),(1169,119311441690777),(1170,70730683825120790760251596),(1171,36574286111354382004453408),(1172,13872496542763753201752),(1173,2892063),(1174,127558852329543),(1175,1058466873409683663),(1176,8634058125577939419334),(1177,4722911482202540408888),(1178,576512435524665376),(1179,576512435256164384),(1180,36574286196931022469922886),(1181,1080950781651853342),(1182,3481959),(1183,38689869460746878073749542),(1184,103375480398456633684475911),(1185,9150666051479267770566),(1186,972895730972352647),(1187,1040449725315334286),(1188,977397681265098894),(1189,119311240364231),(1190,38690090848697360352673840),(1191,116562259992721),(1192,954876934080757899),(1193,3547423),(1195,111526358554691710335696904),(1196,1360143716006101034),(1197,8966203116540420317386),(1198,28723642462),(1199,157783140155406),(1200,114363101986887),(1201,932355637073027214),(1202,968386083359498375),(1203,10551947470165694996494),(1204,1360145915297792014),(1205,1094477525801844870),(1206,118211527385238),(1207,203962628521998),(1208,28411527837543640338743310),(1209,1288059732078305294),(1210,837771247731761298),(1211,16375980203),(1212,132506923630800),(1213,7896026205551489114135),(1214,1121523864993988761),(1215,136905506832562),(1216,132506923581642),(1217,12684050460),(1218,1121530463808848073),(1219,55314591967526261657600136),(1220,3514721),(1221,28412708595820634847920142),(1222,4722776353871411855374),(1224,87421711769734),(1225,1040449725382910154),(1226,128658296430691),(1227,120410416455834),(1228,3481903),(1229,1396217593001721878),(1230,233649442471950),(1231,120407194820742),(1232,1697887849535553558),(1233,1292563883072208918),(1234,2810143),(1235,1585333594590093344),(1236,232749654376493142173167042574),(1237,15839469781),(1238,7896026205551691227270),(1239,4722830405312002261006),(1240,3547439),(1241,1950115267191635982),(1242,2810191),(1243,14832853192),(1244,1117010367546597430),(1245,2892119),(1246,8671010164919097753807),(1247,14631010397),(1248,87420973473870),(1249,18136064262251954405949466),(1250,136905506963634),(1251,1094504467595583658),(1252,2892111),(1253,3416411),(1254,968388282987126926),(1255,132504909906065),(1256,136905507012824),(1257,2744607),(1258,2031745),(1259,2941271),(1260,65289927187888124550340744),(1261,121508719665298),(1262,7674777888648294695046),(1263,26599578080260235488075790),(1264,4722789871818260496410),(1265,990912328639307915),(1266,8929260079443331440723),(1267,72846304000435343800713398),(1268,13208413754460270542886),(1269,8633787858466026315806),(1270,66196252509633430609363084),(1271,28411527819529241829228558),(1272,923333041904107668),(1273,118211795427475),(1274,132505111175335),(1275,1085496717980704954),(1276,4722789838828884639758),(1277,16644964481),(1278,132505715417264),(1279,8892371093803075444872),(1280,129206173802669),(1281,131955691233424),(1282,132502963200105),(1283,101716705247376),(1284,8523382168583801094294),(1285,1035947773277192231),(1286,5050894460773731803735194545209366),(1287,65289669010057027776749704),(1288,4722911475605470642232),(1289,118208171532426),(1290,113812742193233),(1291,990912329109119178),(1292,1918659564040838266886),(1293,3947837442596651810822),(1294,1693419988129865753),(1295,3416435),(1296,1360145915297710094),(1297,34760454700612563551961138),(1298,936862532081139847),(1299,136901614297260),(1300,1117021362931564587),(1301,990912328639144095),(1302,132505379938511),(1303,1612345298024710199),(1304,129207784136843),(1305,1058466322848465038),(1306,129207784038539),(1307,1657391190909968401),(1308,132506923581610),(1309,1616823056242884630),(1310,16376365117),(1311,14764908605),(1312,134156593750236),(1313,120410617757896),(1314,986406529451647123),(1315,9150688575523980214422),(1316,14765433011),(1317,12617424989),(1318,990912328639144083),(1319,136904768684149),(1320,3481963),(1321,15839494325),(1322,13355929156955451023419),(1323,3984978645767349035034),(1324,3416427),(1325,1053944579600334891),(1326,1103514963975757970),(1327,1085481323139809415),(1328,1099010266179010764),(1329,70730683838633239379574991),(1330,8966171583096624423118),(1331,35063092006408789468790858),(1332,4722848419710847377458),(1333,1085497268072218825),(1334,9150688575525389566132),(1335,120410617389210),(1336,7637672709877644050571),(1337,1058466323049865370),(1338,136903493386397),(1339,990912328102043782),(1340,136349642858551),(1341,1040445877025054862),(1342,7969961830324536705174),(1343,1094495120404332698),(1344,1040449725315760270),(1345,1914089222441615402),(1346,968390482010407111),(1347,833265998635532440),(1348,9150670557827942711496),(1349,118211594215559),(1350,121510599164104),(1351,995413729243439254),(1352,14564335804),(1353,1085485721589465289),(1354,968389382498336903),(1355,12483125291),(1356,129755929460842),(1357,1121528264047395029),(1358,121510196502728),(1359,1121515066820534441),(1360,12987016786332369551377),(1361,932353984919879819),(1362,7637843847213575487627),(1363,1094495120471548054),(1364,129207314784410),(1365,1842020078430904330),(1366,1094498968963555482),(1367,1058466322915647686),(1368,1121530462063894697),(1369,136905573990569),(1370,118211594494102),(1371,819734300642762767),(1372,120410617782426),(1373,1099008064873668765),(1374,123623216985036756824997898),(1375,4722848418613416312911),(1376,27506161805062804009533446),(1377,127007620407462),(1378,1099011915513651410),(1379,8634067138824709456076),(1380,569517102945257196904988704902),(1381,62871485144761566481203340),(1382,1121515067826962569),(1383,1121528813870252208),(1384,38688873246482259215908886),(1385,264946977058585738679398146062),(1386,26297235985448724523532298),(1388,1040449725517127830),(1389,114363102093451),(1390,900821639964467334),(1391,129207784661197),(1392,129207784562893),(1393,1085494518957400233),(1394,1094493471136538771),(1396,38689869402176441069002778),(1397,55616491349509745386070151),(1398,9187577559523492823249),(1399,4722789853673566847002),(1400,4722789852024635015190),(1401,38690090763120168722120729),(1402,118761685926023),(1403,113812741693515),(1404,113813010128967),(1405,114363102478471),(1406,932356186828890247),(1407,1950088878576943126),(1408,8486475169637500305608),(1409,8486466158589753508040),(1410,4169432585602442068000),(1411,130307900211400),(1412,10201727009),(1413,8966158070098450620623),(1414,13208413754460270772294),(1415,1121523315976634537),(1417,1121523315976364201),(1418,1121529913046130869),(1419,8560329705974331457736),(1420,1040455772629557383),(1421,1121530463808970968),(1422,936862535235461255),(1423,136905506963666),(1424,136905507045596),(1425,1085489020929548464),(1426,1121529911972389045),(1427,75263639121825537983979703),(1428,12765561280205473407007),(1429,74961333870937287085834423),(1430,133604756594787),(1432,1121530461929537689),(1433,108208048433055081740124230),(1434,12618090910408166268998),(1435,1121528814205788361),(1436,8707921672962785788108),(1437,12322934004626561294410),(1438,103916332474506),(1439,103915862712458),(1440,1040450275608510671),(1441,1121528814205984976),(1442,874050957662513207375844466702),(1444,10589007621191241433136),(1445,119861331779735),(1446,9003105606939157643476),(1447,10588913034053053702170),(1448,195164521971718),(1449,128654404575375),(1450,68626344792006845190309010120823250970),(1451,720663361888641039),(1452,1878060425422848074),(1453,8892371096002165842064),(1454,1053962173263995015),(1455,4722789838828884672534),(1456,1508769654561849426),(1457,2170475350252355925755882562535503),(1458,69521130771167260804972683),(1459,40047740026386157697401127764670120139),(1460,579425459663930110651060027592),(1461,120410818969754),(1462,134155184070813),(1463,118761684787223),(1464,9187568539678377894089),(1465,91819019985034),(1466,27506272508047443628711954),(1467,1666466567536140370),(1468,544987238133006368),(1469,8892389113699881304268),(1470,3911169165215450349574),(1471,284758853980834210783664201807),(1472,990912328102273183),(1473,30830486416546749686562822),(1474,9187559541275551695048),(1475,120960976511003),(1476,1121526064285843656),(1477,120960976576587),(1478,118207567044691),(1479,136903694680181),(1480,132506923532469),(1481,1117025764334338260),(1482,3039579),(1483,544757697290793403921059741836),(1484,118211594018951),(1485,128457260727661745998151750),(1486,118761684885575),(1487,1062978719844114637),(1488,132506990739537),(1490,7627077366491404415415201427030088),(1491,972895731106177177),(1492,14832697501),(1493,8892393620046274076817),(1494,1666456664415027250),(1495,1117025764334338265),(1496,8929206035155875692742),(1497,8929264583050610270409),(1498,1085494518957547718),(1499,1085494518957662409),(1500,15089792453708613804042),(1501,1666456664482406450),(1502,972895731106193567),(1503,8523332624586430890122),(1504,1121523315976626377),(1505,1040450275608436886),(1506,132506990485703),(1507,132506990485680),(1508,972895730300870809),(1509,132507057684680),(1510,34156139324219942154534929),(1511,1094504467595583690),(1512,931043344366741608341088960596),(1513,133605831139541),(1514,1044962121573015718),(1515,133605830860978),(1516,1058466873409265803),(1517,8892398117600668303566),(1518,12322848430735546228806),(1519,1012735900909727103666564030482),(1520,1085497268139172013),(1521,1085496717980950733),(1522,62871706699349633019265160),(1523,73450766923757856256327884),(1524,7464226349789387355817909219360840),(1525,118207567044679),(1526,1630361895557636173),(1527,8523368657785053659340),(1528,8892371093253520957623),(1529,8966104026352293486731),(1530,75264635376617605148623000),(1531,127008761258150),(1532,129757137559707),(1534,1040450275608019079),(1535,1085496717242679497),(1536,132506923507913),(1537,133605830910133),(1539,75264524642109967430238414),(1540,8929215044004330766538),(1541,103367400792108542938767439),(1542,1089990971021205705),(1543,118761684885527),(1544,1666466566462398514),(1545,120960977158219),(1546,599233709292125307270466224332),(1547,121510733349021),(1548,601709892007988350497647607964),(1549,1044962122311057576),(1550,134156593627341),(1551,136905572950073),(1552,9187573055923731357912),(1553,1085496718383489169),(1554,12618090908207934595091),(1555,1085496717980852429),(1556,1121528814004502732),(1557,136903762043084),(1558,1121523315976560841),(1560,8560329705974532849870),(1561,136903761952921),(1562,129207381868717),(1563,1094495670428213395),(1564,1121528813870399704),(1565,136904768413877),(1566,129207381745837),(1567,136903963140277),(1568,4722758340022389432345),(1569,129207314784443),(1570,4722888963654916227154),(1571,111229698818183583326920775),(1572,129757137445021),(1573,129207381631133),(1574,136904768684245),(1575,1121528812863414441),(1576,1121523865061040297),(1577,1121528814138753193),(1578,65288746528717261354746001),(1579,97318256050320),(1580,8671010166567827783815),(1581,132502963167313),(1582,1094498968963309715),(1583,1121529913717514440),(1584,8892393620597372199057),(1585,16376365229),(1586,1121529912576647383),(1587,2974049),(1588,129756399468732),(1589,1121529911972421813),(1590,53199119357155448965939336),(1591,75264598451599862023159995),(1592,134156593365165),(1593,9187573055922724569288),(1594,9187573055922657452232),(1595,9187573055373639614641),(1596,1044962122311327951),(1597,8486479672687237652682),(1598,1058466323519676623),(1599,8929215044004330725581),(1600,1058462474557808840),(1601,1058470170803519626),(1602,104580717454789894455574554),(1603,932356186828841099),(1604,112443752355270242096283730),(1605,1103511116020621519),(1606,1121526614914212056),(1607,1657437920154189928),(1608,986399382491603098),(1609,6937391252185562137352696987500616),(1610,534854175943384603354314457224),(1611,9150670554527864299720),(1612,114363102224523),(1613,136351656902713),(1614,1085496717511106767),(1615,25995004526041467670028294),(1616,121510666248348),(1617,10551929453568162258958),(1618,126458200178759),(1619,100066833784975),(1620,121510599155912),(1621,38689094629935189449990173),(1622,1058460275534078091),(1624,1121529913046376658),(1625,9187564043225576104141),(1626,1058460275534569670),(1627,69520835506141542702383126),(1628,8671005660219488985293),(1629,132506923507916),(1630,1121528812326559913),(1631,1099010816068944045),(1632,136354006221005),(1633,1117020815256895700),(1634,118761685377159),(1635,851282596369686674),(1636,113812742193227),(1637,132506923376816),(1638,1666430276136091730),(1639,7626502960197297506168624367894600),(1640,113808983597127),(1641,1044962121035997319),(1642,1089990971155439762),(1644,120960038035644),(1645,1044962120431968425),(1646,1040449725315375251),(1647,9150666051479267909830),(1648,1117025764669882573),(1649,1121523315305160857),(1650,932356186828923019),(1651,100067437764751),(1652,130306356682952),(1653,1121530463137489065),(1654,74962330121231250302075052),(1655,12765561280206010277919),(1656,1499166),(1657,936862535436583047),(1658,12618090910408166268950),(1659,968386083359547545),(1660,5903674262249538740366),(1661,1504264403250921486),(1662,111225898316026437949849648),(1663,8966104026902922125513),(1664,1085487371528036553),(1665,136903694680245),(1666,134155251327164),(1667,1121523865128444088),(1668,1121530463473434833),(1669,232749654376493142173167067150),(1670,133606502006965),(1671,4722789854223926640666),(1672,8892375600151817486536),(1673,70730278001255868154872008),(1674,205060126621702),(1675,9187564037178396377293),(1676,1117024664621359281),(1677,104575551798932480008347677),(1678,74962367014719950362837190),(1679,116008611299462),(1680,116009685147786),(1681,972895730904776839),(1682,1094503917571096746),(1683,977397131509285006),(1684,968387729405624455),(1685,1842004685268148230),(1686,1824007878944710662),(1687,1639371844329545772),(1688,133605831155925),(1689,134156258082877),(1690,1094503917571219669),(1691,981904030141407378),(1692,120960977551507),(1693,134155184021661),(1695,70730204160228680669446282),(1696,8117414157133615882380),(1697,70427603630808318149271692),(1698,14765400237),(1699,932325396946477190),(1700,128107668996300),(1701,1121529913046163637),(1702,13355929156954645700650),(1703,1085497266528559277),(1704,708167595791306964464969400352),(1705,1040448076048335047),(1706,8523382166934332694682),(1707,86871888756769),(1708,62871780481821228651331718),(1709,986406530189967560),(1710,7933036814230610911367),(1711,968388282986668167),(1712,120410617741466),(1713,118209782145162),(1714,1085481323207401670),(1715,35063091988392191936053318),(1716,1121523865061097589),(1717,1103514961828012178),(1718,972895730300936330),(1720,941365585442832528),(1721,130304208887976),(1722,98416425255046),(1723,986403230916870298),(1724,8634058125027780444298),(1725,8966135548799832473746),(1726,8486470663288824971407),(1727,8486470663288824971398),(1728,1094498968963571890),(1729,73450582456316567458594962),(1730,1040455772025569414),(1731,968391031765778567),(1732,534855084593230290777869066390),(1733,1040445877024710791),(1734,1094495120403939478),(1735,986406526565662867),(1737,3984978645767281836046),(1738,1040450824424702118),(1739,1040455773166624934),(1741,986402131404865678),(1742,1040449725651321031),(1743,127007620407335),(1744,8523413693780991590534),(1745,1666447868322136114),(1746,3800263490556664102922),(1747,1098998170074448028),(1748,13651113095330943262802),(1749,1080966174814453809),(1750,111829918476942290041921591),(1751,8855432564711244300430),(1752,1878064824006098994),(1753,576512432571498534),(1754,11437499272096421175334),(1755,986402131471908998),(1756,977399330801049742),(1757,128107534688406),(1758,1594332548849655847),(1759,127008760782983),(1760,120410080518298),(1761,120410080534685),(1762,963870386017198219),(1763,1089992620221554834),(1764,1094495119666118810),(1765,1121528813870399654),(1766,995409880751382670),(1767,1040450824827379878),(1768,1049465171377447046),(1769,30829600828698431366184966),(1770,963857741633478795),(1771,1035947225669755014),(1772,13651113095330943262770),(1773,1121528814205796553),(1775,12617969311018801094687),(1776,10604380193),(1777,7674638245172531699743),(1778,1585329197416046624),(1779,62871558931738411075223692),(1780,1121530461661241528),(1781,10603847695),(1782,13825720335),(1783,15839232093),(1784,133055739748507),(1785,119853948723275),(1786,8523413693231168536710),(1787,1094503917571063974),(1788,126458199138375),(1789,1094503917638443174),(1790,995415378779332754),(1791,129207784399021),(1792,968391032034115718),(1793,8486466158036507517062),(1794,1085497818096238760),(1795,36574175471425633317494801),(1796,981886983817895994),(1798,132506923630768),(1799,12322906976431257542726),(1800,73450730012249808406995078),(1801,136905507045564),(1802,7600878270131204579382),(1803,8486321992267675230262),(1804,8966104026349072146571),(1805,27506272503543844001349638),(1806,62870636635070971071570062),(1807,65289927304997658451706002),(1808,130307765969102),(1809,1058466873409249419),(1810,1085497268139139241),(1811,1504258906229694481),(1812,133605830893749),(1813,13577348635934797389872),(1814,1085494518957547689),(1815,1085466478122467473),(1816,132503232192657),(1817,65289410570967669760229521),(1818,1121528814205984944),(1819,132505111339181),(1820,136905036882101),(1821,1896078671618916402),(1822,8892393620597372297385),(1823,134156593750204),(1824,136905037152437),(1825,8633778846318163615771),(1826,132505379938449),(1827,990912328639144093),(1828,4908912642396202648349303235002568),(1829,9187460452737296728210),(1830,1630362445917470779),(1831,1094503917571219657),(1832,74962256293718161576345773),(1833,1085481323139948679),(1834,103915929870504),(1835,7600770210131178405920),(1836,1085496717645291693),(1837,1058466322915647630),(1838,1117024664621293736),(1839,972895727415115923),(1840,711652312129151006),(1841,134704335896755),(1842,8597218685024632193230),(1843,716152614832693382),(1844,1121514518809747640),(1845,13356532709133836042348),(1846,133605428207773),(1847,129207381893308),(1848,1080977172481056822),(1849,918845935957803149),(1850,120960306487484),(1851,65288783476248604570755208),(1852,927841589400092687),(1853,1085497266528452713),(1854,134703866249397),(1855,75263159357832243644145800),(1856,614088687900872197106937569428),(1857,119311374590104),(1858,120406858768467),(1859,13208386729564038815782),(1860,1058466322848104590),(1861,13208337187767973437495),(1862,224308023345251),(1863,981899631557959818),(1864,15385674557241886720108),(1865,136905507012792),(1866,10469253145),(1867,9150666051479267508390),(1868,102266997989527),(1869,851282596570955932),(1870,1121523863249158325),(1871,1062942976655351883),(1872,8671005660219421343883),(1873,8634098664021563957402),(1875,13355924648408021327914),(1876,74961333870937287085711431),(1877,128103306305670),(1878,1117025764669620397),(1879,1094495120471548039),(1880,15089576277628300705802),(1881,990912328102273181),(1882,1117025764334076084),(1883,995413729243398294),(1884,136904030462136),(1885,136903225057464),(1886,1080950781651591198),(1887,8486430102296889712670),(1888,109412029908191688335450154),(1889,75264635254996223537774744),(1890,981870484633411611),(1891,708167594684214036332414230542),(1892,9187564043226314096808),(1894,9150422813659686715424),(1895,981897978128842767),(1896,544987237864570912),(1897,711654509138894875),(1898,6862891406993494630427),(1900,38219077798237607465094493431413473312),(1901,1085495067438088337),(1902,1094502817254269129),(1903,1094495120404390089),(1904,1094502817254269082),(1905,72544183090852946040463403),(1906,75264635376620353927962834),(1907,11437373169657520111647),(1908,11437247068317056942099),(1909,1819518574713471015),(1910,968358042658816138),(1911,118207768879242),(1912,9187311814154826997899),(1913,16443154561),(1914,2914801757321091604502),(1915,91282533493058972573630478),(1916,131953811923116),(1917,72543223797119520225738892),(1918,12322888959833724805134),(1919,232760536037143348928926007322),(1920,8744693534779314937998),(1921,6936696433977169379421),(1922,8892123369431062618246),(1923,3383424),(1924,73148646198809850488078374),(1925,1612345848116297783),(1926,833266548458487961),(1927,1058466323049865416),(1928,114363102445583),(1929,1094495670428459155),(1930,1040445877024596103),(1931,1914089222441812010),(1932,1058466873409659027),(1933,8523413693231168536719),(1934,36573289951140106843250694),(1935,74962330121229603585056975),(1936,1058466322915647623),(1937,4169378535258477289497),(1938,1751932692720738310),(1939,1121530463808970936),(1940,129206509478058),(1941,1085496716705767594),(1942,1085496717511073962),(1943,8966135553199758000274),(1944,1751930493697449994),(1945,1085496718316085393),(1946,15052930516600733884422),(1947,529893348768813499840763961478),(1949,932355633516232839),(1950,1558295504352665629),(1951,3408000),(1952,576493741612089370),(1953,3539072),(1954,132506923532405),(1955,136905506914492),(1956,14314948153214964662301),(1957,4722789871267766075421),(1958,1630427866926506043),(1959,1085489020795486384),(1960,1396182408629731369),(1961,117581244339748101895807014),(1962,109411771653780155100643355),(1963,3911169165217732329512),(1964,1121531013564604623),(1965,1121529913650503862),(1966,13355951674954057474093),(1967,1085497268072161446),(1968,8195009592078595304595239553302568),(1969,166038134374414),(1970,134155117068476),(1971,222653185146895),(1972,1360119526280503334),(1973,950361788171845811),(1974,133605428469948),(1976,8670987648569691422859),(1977,129206173704365),(1978,1414189110893436978),(1979,72845455256526777952116878),(1980,15839207605),(1981,75264524664632913973436616),(1982,134156257042493),(1983,1121529910496002205),(1984,75264487744095128357609640),(1985,134156593750109),(1986,1094503917570941109),(1987,1085497268072161425),(1988,1085494517279621265),(1989,936862535235256395),(1990,9187559541273404022956),(1991,1121523314298642585),(1992,38689869460746878073782314),(1993,1010267275345448851108805279782),(1995,109415461452963107158966287),(1996,65288746582760457151651976),(1997,1085494517682217105),(1998,1121528813870096557),(1999,7600770197484512477206),(2000,1049431081818857606),(2001,9187577548526832779416),(2002,1121528812259319953),(2003,711652309847171095),(2004,10551960991959693385750),(2005,1094495670428688586),(2006,136903694655641),(2007,9187573047676253159636),(2008,316941063208429079121145102367),(2009,1058470171474780360),(2010,8560329705972183736487),(2011,38689094625429387980562457),(2012,1085481872895901865),(2013,13825605647),(2014,134700644655253),(2015,200662080110598),(2016,9187523502580042137744),(2017,10589498521797297569840),(2018,15975290212992829071374),(2019,11142315349115366932497),(2020,8043708243427744768027),(2021,1085497268139008167),(2022,72846488436349784127045776),(2023,1121528813870317752),(2024,15827716260403152658446),(2026,4722789871267564748826),(2027,8117346603139205382289),(2028,981886983952621703),(2029,66498483964537087903039633),(2030,321263112565330333312722423503567937839244),(2031,73450582442805770187129014),(2032,55617266144289887205113992),(2033,62870378371646739346210952),(2034,1085494517749383337),(2035,1121529913650028701),(2036,10469253151),(2037,129206375235754),(2038,62870046285209169762017416),(2039,66801010567343725257851016),(2040,1121529912375025817),(2041,132506923270320),(2042,65591937173778705698422924),(2043,1121530463137374361),(2044,103915392925853),(2045,12684951709),(2046,111829881506892948957519927),(2047,968386083560824967),(2049,1824007880823758854),(2050,5030572426815351926442546225660040),(2051,103916399657128),(2053,132505178595344),(2054,9150404799263593086998),(2055,12765628834200420605963),(2056,134155184078957),(2057,98967926169768),(2058,128105185681579),(2059,837755296490463263),(2060,13208386729564038815799),(2061,5801348568476083368658189708673056),(2063,927843788423381007),(2064,12987016786332369543185),(2069,10200817695),(2071,465519862336850895076083253388),(2072,136903694672053),(2073,8670987648569691291786),(2074,9003105606939157668054),(2075,316949224269467305101539082272),(2076,1085496717980680364),(2077,8671005666816961405067),(2078,4722875441310490812448),(2079,66800715464475091397607563),(2080,708167595791243879977809338390),(2081,1117012018358452376),(2082,1058459725174284427),(2084,1040450275608486038),(2085,1058470170803527819),(2086,9187573047676252913815),(2087,9150553451042148909206),(2088,38690090848697360352739384),(2089,8523373161384681005198),(2090,1819516375354712104),(2091,936862532349608070),(2092,126457193234599),(2094,708167594684214036332414230550),(2096,34456636605016344422055954),(2097,8966104026349407748235),(2098,435805674616520401644369838214),(2099,12322934004626561294350),(2100,10604445729),(2102,9663946777),(2103,1360200347767095334),(2104,8671005660219421368459),(2107,8080642294766793973914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223e46b884911c1 0x6bc39685430b2e 0xee415a8f4e8e5b 0x2d0c2f289c5064a) (w 0x11b43608da70702 0x1cb428a85b108e6 0x3f241c64893835e 0x1f9c3ee872b0f0e)) (q (w 0x129c47047878516 0x173c45dc8d71147 0x237a473c25b0b6e 0x150c44988e70f0e) (w 0x1b0428a8da70746 0x1e1e2cb81af0e5a 0x236a449c18916a9 0x1cb42b08ba90f0e))) (q (q (w 0x1e3468d4787835e 0x1ac4265888d0312 0x280411e8281064a 0x1b044bc86290c9e) (w 0x224a3c6c25b0746 0x239c3ee888d04b6 0xe8c36085430f1a 0x11cc23388db0f1b)) (q (w 0x14546d385b108da 0x1cb42cb87870d82 0x1cb42b08ba9035e 0x21ec42641af835e) (w 0x235c46f888d1142 0x91c42e472d84b6 0x1da445a478790ce 0x21ee6f688dd109b)))) (q (q (q (w 0x237c430842d0f91 0x2d3c0fc47c991ae 0xa741d0489384b6 0x2afc5ce848892ab) (w 0x320a4c7c25b085a 0x14545804ad78bb2 0x91c4604ae78a1e 0x2acc76148ff91fe)) (q (w 0x2c46287851b18d6 0x2d12597c1af1189 0x129c2e88de5022a 0x1ed44c74b4584b6) (w 0x268c7d4498f90a2 0x2b4c46f49a384b6 0x27543964ad3911a 0x236c59783bd0b2e))) (q (q (w 0x2d1e1de8b2e8e5b 0x204a5a7c3bd0eb1 0x20842f0865b0f36 0xb543f8881d0be2) (w 0x379458287dd0fc2 0x222412388e10c0e 0x165c57385b108ae 0x235c65086350d32)) (q (w 0x22d45a788e511ba 0x196e3968c19165e 0x132c1de8e571d6d 0x235c2cb88df157e) (w 0x158c43b472d84b6 0x22846f68f23168a 0x165c1a683bd11c2 0x235c1d985ad0b5e))))) (q (q (q (q (w 0x2cbc2d7872d1752 0x196c45a88db13aa 0x2fbc40288de869b 0x96c4c7421d843a) (w 0x103c1ab853a8e5b 0xb440698de3146a 0x238425386070eda 0x91c39688df03be)) (q (w 0x37b4037821d11ba 0x3ffc01f88630016 0x378445090690ac6 0x2ea41a6820d077a) (w 0x236c46b88e5116a 0xecc2d685af0b2e 0x77e32d89d5165e 0x21e210ec25b13c1))) (q (q (w 0x9cc63b434d8cbe 0x196e28a8b1086af 0x16dc42c87c911b5 0x18a471e8e928e5b) (w 0x374396479b847a 0x188c7498ef904f2 0xeb411e472d8452 0xe444e247c98762)) (q (w 0x1e6c3e4872d0bca 0xec42368475168e 0x369c2d886fb075a 0x1b0459785970cb6) (w 0x401c6d3465b83be 0x1b045978ae70e5b 0x1cb23cdcca103be 0xdd43cd8ee50a1e)))) (q (q (q (w 0x196c2b287731566 0x196e0ef86c1165e 0x243442c8b0511c1 0x18a4347472d91ae) (w 0x18146a1872c8f37 0x22347e288a08e5b 0x194447387e711b6 0x1cb4749827901ba)) (q (w 0x1d64114879b06ae 0x2acc2a18565168e 0xec42368475047a 0x369c2d886fb075a) (w 0x2cbc2cb8ca115ce 0x77c32d8c190d82 0x2c0d281e08453 0x36ec7ff816902d6))) (q (q (w 0xafc4e28bf50616 0x189c7bf86730bca 0xecc61586e90c42 0x243465b41698d82) (w 0x36ec6a181151bc2 0xe841de81d303b6 0x8f418183751df2 0x5a41cb86670c8a)) (q (w 0x18847108f7f1562 0x16bc61586e90c4e 0x31bc1d98ba90d82 0x77c11485af0b5a) (w 0xeec5974169965e 0x2b9c724416982d2 0x7da0b5c1691602 0x96c0fd41d384b6)))))) (q (q (q (q (q (w 0x77e12d852a83b7 0x174a0fbc25b0bad 0x96c0fc41fb84b6 0x7f612d81fc83f3) (w 0x15f2114c25b0afd 0x96c2bd42bf84b6 0xd5e12d85d48607 0x14ba23ac25b0b9d)) (q (w 0x96c298452b84b6 0x14b612d852c8a5f 0x1212298c25b0b01 0x96c243448584b6) (w 0x122612d8488890f 0x27ba2bdc25b13f1 0x96c4d4457d84b6 0x160612d89348aff))) (q (q (w 0x207a2e7c25b1541 0x96c40545d384b6 0x175e12d8af08bab 0x24ca322c25b15e5) (w 0x96c427465184b6 0x19ce12d895c8cb7 0x20aa396c25b10a1 0x96c5ef47f184b6)) (q (w 0x202e12d8aee900b 0x2f7240fc25b16bd 0x96c5e6482b84b6 0x214612d8c92909f) (w 0x32aa43cc25b126d 0x96c68d488984b6 0x24ce12d893e91cf 0x20ea49ac25b1889)))) (q (q (q (w 0x96c493483b84b6 0x24de12d8e06924f 0x1c22394c25b0e51 0x96c4c5470984b6) (w 0x257612d8ec6927f 0x3bfa4c5c25b1db1 0x96c768498f84b6 0x278612d8b789353)) (q (w 0x3d2a4f7c25b14d1 0x96c7c849f984b6 0x2a8612d8db294d3 0x26ba558c25b1f61) (w 0x96c7cf49af84b6 0x2bc612d8fd495df 0x220a579c25b1a1d 0x96c0ae488384b6))) (q (q (w 0x2c1612d8fb682bb 0x2ba2588c25b1a15 0x96c81b4ae984b6 0x2d1612d901a965f) (w 0x41424b8c25b12e1 0x96c2df4b4784b6 0x2d3e12d905c8b7f 0x28425aac25b2081)) (q (w 0x96c0774a1184b6 0x2d7e12d8f0881df 0xa5bcc25b1909 0x96c81e400384b6) (w 0x253612d894c973b 0x3ea23a4c25b0e91 0x96c3ef4ba384b6 0x96e12d90208fbf))))) (q (q (q (q (w 0x1fea5e6cfd10ce5 0x1f142954bdd95fe 0x21cc4bd889c97bf 0x25ee1a4897490e7) (w 0x31ca4c5c98b1165 0x12224c2c6c1130a 0x1a4a3fac3d70fea 0x1ac2331c6631ee6)) (q (w 0x1b0c28786ed150e 0x2fbe4d2852e950f 0x387a5fac3d70a5d 0x125c1fd84550012) (w 0x246476a43fb8932 0x2240ed4bfb83a6 0x306621d8992980b 0x12d404f8c2b11f9))) (q (q (w 0x1dc2617ca811326 0x2dbc2434771804e 0x311603781e296df 0x1e8a637c6cb1635) (w 0xde22aac5550ab2 0xa2c49f432f865e 0x27c24c4559885a 0x32160a58d2298ef)) (q (w 0x398a649c099090d 0x32ae37683590776 0x32be24f859b06ad 0x121a65bc4650981) (w 0x36ec3174cd793a6 0x342e0c081f88c5f 0x76a687c1170e41 0x1f740fb495f92be)))) (q (q (q (w 0x2e8c2538d1b8e7e 0x140407587989a47 0x350e13082c89a7b 0x142e28580e10f31) (w 0x79a6b7c4ed15b1 0x27241ab4d91857a 0x2d0c15c8ace9b33 0x58407081d29b67)) (q (w 0x27f40b840e1822e 0x19cc4c484749bbb 0x5e2703c70f0a96 0x372705c1e31226) (w 0x7aa710c1711226 0x254c7a140cf819e 0x193a72bc1fd1c7b 0x27c7f64e6388de))) (q (q (w 0x1bc0ce81e29d4b 0x3b1e4a981da9d87 0x121a765c28b1015 0x272625381f71392) (w 0x14ac297854509b9 0x1236232848c89bb 0x30b41368d070799 0x3b9a683c6230bfa)) (q (w 0x2aba768c7430ef6 0x2c1276ac4170822 0xb6448b4ed78e22 0x3b6667a88da922f) (w 0x14c2772c9b50911 0x34fc24d4eff9396 0x1a945ca85309e13 0x3c8e07788e4972b))))))) (q (q (q (q (q (q (w 0x26d677e89b51815 0x3ce68268c650ee5 0x7f27a5c4d50439 0xd8440b4f6f97de) (w 0x12f45c4436186ba 0x60c4c14f91897e 0x135429849838326 0x1bb419587009f2b)) (q (w 0x3de43764f9f8d9a 0x1f2e3e585309f53 0x19725b1c5db16c5 0x119c2284fb19f7e) (w 0x1ee44a981f89f6f 0x22466b8c049f7f 0x35c02e808299af 0x80c1154083892e))) (q (q (w 0x44a06bc5af08ce 0x2e9c09d817501e6 0x3cc29e4203845e 0x66c11e814313e2) (w 0x3f2621d8dc29f8b 0x3f147e484f91779 0x40c4ec42038406 0x1fc23c843f0016)) (q (w 0x35c101822b045a 0x1fe779823d128a 0x16bc0f38d4120ad 0x237c45c8cf081af) (w 0x387c1dd88c510c2 0x2b6c4cb88db09f2 0x80e6f089450016 0x3512116c8b91141)))) (q (q (q (w 0x24055849708ce 0x80e4a282d10406 0x23143bc8361104d 0x21dc1df83bd116a) (w 0x19d446e88df11c6 0x179c51c82a108ae 0x28e406b80ed0406 0xabc03f8e37056e)) (q (w 0x25141e68043047a 0x1a242f386b71de6 0x1bb451686270c52 0x1b4c3b986f11f9e) (w 0x1ba4779823c8087 0x2cdc313807f8cda 0x3b67bc823c81af 0x9cc06b83cd0cd6))) (q (q (w 0x237a101c9d50086 0x8b66f08861045a 0x1a3c3718cbf0405 0x9cc06b83cd0cd6) (w 0x10e4ea8043145a 0x1a5434986271795 0x16dc4ea8a2d0086 0x38dc2458a008087)) (q (w 0x143c37f823d0a76 0x2acc32f8a411ef2 0x16dc4ea86cb0dda 0xde45d383c08407) (w 0xec4287853d06a2 0x2acc376832b047a 0x22d21b0c9d50d96 0x237446f88e30ef2))))) (q (q (q (q (w 0x19b41b086fc8917 0x1bb4559832b047a 0x10c2db89d50d96 0x1b2c287870086c3) (w 0x1c9c1a1477993aa 0x237c47188b50bb6 0x2ac1fd472791ba 0x26dc11e8ef11f5a)) (q (w 0x1c046388687077a 0x2acc39388c50dfe 0x1bb41ad86e90c0a 0x2bd41e78351022a) (w 0xd843bc853d0a76 0x1bb410185e517a6 0x16dc4ea86cb18de 0x10e02183c90796))) (q (q (w 0x1bfc101ce3705c1 0x1a4c34786e10c52 0x10c2db855d145a 0x10c2db8c2b0cd6) (w 0x38e480386fe8087 0x10e02189d486c3 0xfee3468c4d1459 0x1c9e1578c990539)) (q (w 0x275439383fb0b6d 0x1c9e365897687f7 0x1a443bcc62906c1 0x1c9c14d8aed1173) (w 0x16dc1fd8a2d0d96 0x1154581472793aa 0x1a5464c866b0c4e 0x8f24eccacf0d26)))) (q (q (q (w 0x32fe3768bbd8656 0xfec39389d90b6d 0x32fa1fdc9d50086 0x25dc37f87279566) (w 0xf345a18cb893b3 0x2762678cb37145a 0x10c4ea8cf10d96 0xfee1fd85b70cbe)) (q (w 0x22324ecc68d0dd1 0xefc43b88a1041e 0xd6c369848b06e6 0x1bf45d48eb91086) (w 0x236c02188d90cea 0x1b2c45c88c50bca 0x1b2c4ec8c6f093a 0x275425b84b3079a))) (q (q (w 0x21642ce85b49173 0x16d644688b510ee 0xf343658aed1171 0x21664ea84b70966) (w 0x223412381891385 0xba41a488c5116a 0x1ac41d1835b06c2 0x2ea42878eb918a6)) (q (w 0x197c52085e718d2 0x31bc46e88591472 0x12cc46d83cd0d96 0x21661fd89d5096e) (w 0x1a54335862716d1 0x22e63408693159e 0x1bfa4e1ce371779 0x276645c86890dc6)))))) (q (q (q (q (q (w 0x1a3a5b4cef30dd1 0x10c4e189d900fe 0x1fe4ea8859197a 0x8f24ecc6890de1) (w 0x3f163818a531c6e 0x2d9451c845508ce 0x1a3c58185e70c52 0x1dcc4ec8b371686)) (q (w 0x10c42c88b900fe 0x1fe2db83fb13aa 0x2acc3768c631779 0x1b2c2d183fb8e02) (w 0x27663138c8c90b3 0x1bc27e4c9b7166e 0xf3431380d7197a 0x3f244c28c090876))) (q (q (w 0x21662db8859145a 0x3784450887303b5 0x3bcc1ba86f29fa3 0x275442c807e9fa7) (w 0x254c7e8407f8086 0x231440783bd0776 0x23742ed8d930c76 0x3d1c2f488e3185a)) (q (w 0x19544fe82d10086 0x2524042841d0d1e 0x237c21283c90b6e 0x15a42088417155e) (w 0x1baa42cc07f13aa 0x275442c86f5140e 0x27f420b868f0cda 0x216603f841d0b6e)))) (q (q (q (w 0x3f464ea8cbd1385 0x275442c86f70dd6 0x105c2db841d0d1e 0x16dc2f68d0100fe) (w 0x1bde03f83c90822 0x10941ca8a571189 0x1c041d189ab0caa 0x26dc2868d6102f6)) (q (w 0xf3403f88df0a2e 0x216622386f70876 0x3f566f081f91141 0x34e42868c7509ed) (w 0x1fc02189b71486 0x27542db88590dee 0x145c5038f2690b3 0x2d0c6d9866b079a))) (q (q (w 0x275442c8b031172 0x4006021807f0dee 0x2314726878b1ee9 0x195417483910bb2) (w 0x2c8435886ad0746 0x3b223c5c8df1e8e 0x3e74383500786da 0x341c803823d0cda)) (q (w 0x244c793878b0bd2 0x143428b84b31976 0x26aa683c07f145a 0x3452803c07f0cda) (w 0x32240ca81970036 0xdfc1c68cf5166a 0x203c404872b0f82 0x13544628e6b0516))))) (q (q (q (q (w 0x237c47185db11b2 0x26942964e6b91ba 0x406e529823ca013 0x407637586290d0e) (w 0x236473583b30b69 0x1a4432a83a311c6 0xcac11e827306e2 0x407437387010da6)) (q (w 0x216446d8543200e 0x30cc65d8913093a 0x28b428b84fd0966 0x10c03f90011a0e) (w 0x341c2f286ad13aa 0x28b465d85170a1a 0x1fc4ea90010966 0x80c38345b58b6e))) (q (q (w 0x22e434786e10c52 0x1fc02184b30cd6 0x1a2c37e420390b2 0x10c42c845516ca) (w 0x32a410183cd0a2e 0x1b9e03f85b50dee 0x1a4432a86ad1cd5 0xedc11e86290dce)) (q (w 0x7a41d183b3076a 0x1b4c2f288db0a86 0x140218e0300ba 0x145c27e885908aa) (w 0x80c1e685190a1a 0x1fc2da86f71952 0x22846ea8aa48dcf 0x1b9c117888d041e)))) (q (q (q (w 0x145b28dd7093a 0x80c619845510ee 0x236c02188d90b6e 0x1fc2da8ca910b2) (w 0x10e4ea86350dee 0x1fc21e8cbb0b6d 0x10c46f42038b6a 0x3f4438040438406)) (q (w 0x19ac1e685171e4e 0x16dc6838b431952 0x16d437b807f13aa 0x3dd472140438086) (w 0x5ec52b407f91ea 0x21ca101c6550b1e 0x10744a48c3b014a 0x77c296856d079e))) (q (q (w 0x83e2a184cb0a1a 0x1f04107820316cd 0x31ec212863b1012 0x19546198c2b11b2) (w 0xe8c61f88c50cd6 0x17944e288e30bb6 0x237432f88df1492 0x3bcc3808fd11e4e)) (q (w 0x3e947e2866d047a 0x1bb44ea80430b6e 0x8f477987011fa2 0x16dc7d28fc50cda) (w 0x16da101c04313aa 0x2752107c0430976 0x1ba2117c5b71f92 0xb7411e8ef30d12)))))))) (q (q (q (q (q (q (q (w 0x3e94107822f1172 0x16d64ea85b70086 0x179c22a82991471 0x2c0c3b98b6508ce) (w 0x16d459b8f791c72 0xb7411e8ef31636 0x83c101822f1172 0x275402185b71f4a)) (q (w 0x8f47798fa8845f 0x3e94107869305ba 0x16d64ea80430b6e 0x6ec373c3a10781) (w 0x14f404f80a516a6 0x1a241b683230106 0x1bb47d68acd0a1e 0x8f449883cd0dd2))) (q (q (w 0x19ac32f86fb0dea 0x3f245d485b50cda 0x83c101822f01ae 0x275402185b71f4a) (w 0x231418083a08107 0x28c5a9800b1b26 0x31dc2128587010a 0x104468085ed1292)) (q (w 0x197c37d83cd11be 0x8f416886550cd6 0x27547d285150cde 0x83c10180831e9e) (w 0xf0206bc5b70086 0x14dc82c80a506b2 0xc9463d8493092e 0x3de471c86ff1952)))) (q (q (q (w 0x3bcc06b8b371686 0x20c28a866f047a 0x10c4ea85b71f4a 0x31ea021c20f0406) (w 0x24c46158dd716ba 0x35e02188d68107 0x302c32a8b9b0f85 0x80e2ed83d716fe)) (q (w 0x1fcc52c828b1d4d 0x83e2ed80d70bde 0x8be26d82f91729 0xa1e14782871f61) (w 0x136e1c68f7d0b79 0x203c406872b0fa2 0x10b411782871d4e 0xdfc284869e8b0f))) (q (q (w 0x3a9c26888090f9e 0x65438982870eaa 0xf4c1ed8587032e 0x35c2db8675041e) (w 0x1424533420f8bb6 0x20241bf85751912 0xa3c26d45878c76 0x654117428f832e)) (q (w 0x14c42c38302845f 0x1c8441a87a309a2 0x741e9828f045e 0x20f43e885f10bde) (w 0x203c404880d0e56 0x1814370820f0c76 0x30ac22b866b0d1e 0x150c2ed820311b2))))) (q (q (q (q (w 0x10b44ea86d30b6e 0x6bc60e420381ae 0x1b046988b4d1856 0x10c46d820311c6) (w 0x1baa0d7c5b713aa 0x31d407f897b083a 0x80e36089c50d5a 0x9cc11e8c3b0915)) (q (w 0x1a54375866d06b6 0x80c33a86d30d1e 0x179446e88df035e 0x83e4ea85b70702) (w 0xa3e4db8d171a25 0x158460a86f5041d 0xf1c1e4841d1bb6 0x17940d78203051e))) (q (q (w 0x16dc4ea804311be 0x179a0d7c38111ba 0x1bfc32588db0f1a 0x165c2d78467136e) (w 0x197c4bc8d170dc2 0x10c0d78c011976 0xd820d7c5b713aa 0x197c4bc879b0dc2)) (q (w 0x1de2101c5b713aa 0x16dc4ea868f0dc2 0x238c3609034841f 0x27542a188db16fe) (w 0x2e8a1b0c8d901ae 0x1f1c2d589530432 0x21cc4e1852b0e02 0x1bac1de82731142)))) (q (q (q (w 0x35c2db89d50776 0x1bd460a448b91b2 0x107424584db8d82 0xd8414783c913fa) (w 0x30cc61588d907ae 0x179410786550cd6 0x6bc462820311be 0x27542a1804311ba)) (q (w 0x1d920d7c0d70b6e 0x16141d088c50516 0x14003829d1a6e 0x1044300823f04aa) (w 0xc8c28a86b1079a 0x289c4e1823d0e02 0x17a43608e9304e6 0x237c6158c310bb2))) (q (q (w 0x25e416886550cd6 0x186c5678b431b66 0x16dc4ea8043035e 0x8f41b88974835f) (w 0x2714356832301fe 0xbd4412420393aa 0x10c7dd420f848e 0x10761dd88c4851f)) (q (w 0x8b2245c39118d1 0x31a41df8b3f0c9e 0x358446d80431ae2 0xc3c00480fb01fe) (w 0xb4424588c50626 0x244c3458e411642 0x6bc20b89d50b6e 0xa041458a98845b)))))) (q (q (q (q (q (w 0x9ac1ac811512be 0x1b944508de1047a 0x31a437e83bf056a 0x244c3458e4105a2) (w 0x6bc20b8d710b6e 0x10744ea822d0086 0x23744d987b8845b 0x17a421685fd090a)) (q (w 0xe4c46d864f11be 0x8f45fc826b0b22 0x127406b8c69056a 0x1a2c7208b2105a2) (w 0x27542db868d1226 0x10c0d784171ae2 0x1a82245c22d116a 0x193c2ec828112de))) (q (q (w 0x236c2ac88df2072 0x1adc1dc83c11b86 0xbd463486fd056a 0x8b445a848b118a) (w 0x127406b80431ae2 0x238c72082d1082e 0x27542db868b1642 0x8f2116c1af1226)) (q (w 0x38c4116448b85ba 0x16dc4ea868b1c82 0x236a116c1af1226 0x3e4446e88e3136a) (w 0x16dc4ea8e351642 0x23722c3c49d01ae 0x17641b085b5980e 0x12143d88a590c76)))) (q (q (q (w 0x35c02188db085a 0x12f465d88df093a 0x157446c85870caa 0x244c11689d51c8a) (w 0x2b1c0d785b70a86 0x391425e850d1976 0x6bc48985b70086 0x2e0446988c486c3)) (q (w 0x20b44a9872b1faa 0xe8c35b85db0d3e 0x1bf446f84cb02f6 0x2f8c2c58d7718d2) (w 0x238c261846f1ae2 0x16dc02184c718e6 0xa2c46f44c793aa 0x16dc1d189f7071a))) (q (q (w 0x1b843484587918a 0xd84261846f0dfa 0x16dc4ea8043045a 0x8b60d784171226) (w 0x150c32a8b7f0b69 0x237c2ae88d901ae 0x12f465d8ac711b6 0x1ab447180431226)) (q (w 0x6bc722850d0a2e 0x39144d589d50b6e 0x17a21b0c5b7035e 0x143465d83610f16) (w 0xa3c72284bd0a2e 0x244c2db89d5045a 0x47c45a41af835e 0xa9c1c6422d90ee))))) (q (q (q (q (w 0xbd41a34361855a 0x1fa42ed8b608987 0x9b412a45b589aa 0x180475d83bf0d17) (w 0x335a370c419081e 0x2b410546e5823a 0x17d41ad8a3a8def 0x2c0412385db1cd2)) (q (w 0x237c2f48c3911ba 0x14ec1e786990086 0x1d960d7853d022a 0x2c6c3bcce650dd1) (w 0x2c046348b428f17 0x1d923c6c78b0df2 0x22d43c6876597fe 0x6bc29e81490086))) (q (q (w 0x1d963b288b48f1b 0x38d47ce8e45140d 0x1d945808b431f9e 0x10c3c586cb0e06) (w 0x1e340d7853d0292 0x1f3c3b28bca8f9f 0x1e2c29e86cb0292 0x10c26a89d511b2)) (q (w 0x52626585b7035e 0x3964327800908a1 0x29044bb83bd12f6 0x1794191823d0cbe) (w 0x1ab4314861b0d62 0x238c3b989d10d82 0x27543b2c1af0086 0x132c2db85710292)))) (q (q (q (w 0xad43378fcc8293 0x1c0c36583b91c6e 0x2f6c02186fd14a6 0x162c2c78a2b033e) (w 0x3de437947f38086 0x3142407c1af1de6 0x20962db8627035e 0xa2c46e85db041d)) (q (w 0x6bc2f488df1872 0x1ecc242420f91c6 0x176421287b38d42 0x1adc1078a390c9e) (w 0xad415786ff051e 0xb4417a8825047a 0x2f1c45a849d097e 0x238c46283bf1bb6))) (q (q (w 0x189c40781af13a2 0x275446d87f3136e 0xef42db84cb0292 0x1fcc4db8627191a) (w 0x132c0a489d511b6 0x27620a4c5b7035e 0x83a42cc9d5035e 0x8f415a86ff0d6e)) (q (w 0x2f1c45a82d1104a 0x274442c880f077e 0x16dc3f989b70c4e 0x6cc46289d5035e) (w 0x193c7b9829890b3 0x6c442c865f1996 0x1fcc4db85950366 0x1eca0d9c9d50b6e))))))) (q (q (q (q (q (q (w 0x1adc17a828f0bb2 0xabc37f88c51472 0x209411e82b5077a 0xefc24e84bf116a) (w 0x197c4bc8ccb101e 0x26dc31389d111c6 0x27540d785b70fe6 0x24fa3d9c1b3084a)) (q (w 0x127425f82d1051e 0x23141458ddb178e 0x16dc4ea87f3136e 0x1ecc46f81b3084a) (w 0x26dc3138c8d077a 0x27542db81af0fe6 0x1adc2ed8a668367 0x13dc5db86e911ba))) (q (q (w 0x238c46f86550792 0x27540d789d10bd2 0x19ac2298009084a 0xf323d9c0430cbe) (w 0x6bc33587b3189a 0x3a6c37947f393aa 0x26dc3658b810e02 0x370c4ea81af079a)) (q (w 0x27540d786e8904b 0x237441388b490b3 0x2e045db8c4f118a 0x1b3437a84db047a) (w 0x20941e488590d6e 0x274447185e90fe6 0x19544ea81af0086 0x197c46f866b0cda)))) (q (q (q (w 0xf5c17a8a228fe7 0x176c45a88d9118a 0xefc26f88e3187e 0x26dc63a823d11ba) (w 0x189c314861b079a 0x197c46f87f30c0a 0x5242db866d0cd6 0x171a3f9c1b313aa)) (q (w 0x17c432080e900a6 0x24f452885870712 0xa2c41688290e56 0x176c15088c50d3e) (w 0x237c11e83a30762 0x294c38188e30d6e 0x179c46e8c1d17c6 0x186c5c489b718ea))) (q (q (w 0x275430286270c52 0x171e5f087028b0f 0x1be437448258b4e 0xb447b9820e904f) (w 0x1adc1df8bc7116a 0x171c2c188270dfe 0x6bc4e888251712 0x2f1a107c8c513aa)) (q (w 0x83c11e89b718a2 0x171e4ea880f035e 0x1274722828f0909 0x20a421287b50d1e) (w 0x1b2c1dc86a31b86 0x171c37e87030d6e 0x8f462788b505ea 0x238c40788c5041e))))) (q (q (q (q (w 0x6cc3f9858713a2 0x27540d785b70292 0x2f1463441b3877a 0x2ec437c820f8d1e) (w 0x274428784f30dd2 0x3f02147c9d5035e 0x1c0c36582b51c8a 0x1a3c34881af0dfa)) (q (w 0x6cc4ea85b7051e 0x161e72484f2851f 0x2c842e3c6fd0d96 0x189c0d981af0086) (w 0x27542db828f0c36 0x1dcc4e18e128fe7 0x143c1e6846d0b0e 0x189c314861b0fe6))) (q (q (w 0x16dc0d78043051e 0x1dca147c1b313aa 0x80e4ea81af0406 0x17bc29883db2005) (w 0x1afc41e87d11066 0x18ec5338809101a 0x231410188e30bb6 0x1b2c2878315187e)) (q (w 0x8f446e85e509fa 0x189c314861b079a 0x275436985b70c0a 0x299a3f9c8df085a) (w 0x238c21685db149e 0x20364ea81af13a2 0x17ec1e683eb09e5 0x17a440688dd18de)))) (q (q (q (w 0x197c46f87f313a2 0xa3c32a866d0cd6 0x27540a485b7035e 0x30e2147c1b311b6) (w 0x306a279c65f0bd2 0x1bc413985e9077e 0x1a642798e350c36 0x27540d9828f0eca)) (q (w 0x1b823f9c5b7035e 0x1c0c6348fb7000a 0xabc15a87f30c9e 0x2d0c71a8273047a) (w 0x186c36686f109e6 0x1a640d780431636 0x6cc4ea828f0eca 0x1e6c7e244f38b6e))) (q (q (w 0x192c5bd846508ce 0x359a370c9d50086 0x8f41eb82b51cf6 0x1bf452988d90d6e) (w 0x176c0a487cf0e06 0x1a642f386e111be 0xa3c3b284f311ba 0x1e6e2db81b313aa)) (q (w 0x1bf446c86b70b69 0x1e6c24e85b58f9e 0x1b8446f88dd11b6 0x1d9434c84f30bce) (w 0x16dc0d989d5051e 0x23742da88da8f37 0x13cc2f386e111be 0x275414787650d32)))))) (q (q (q (q (q (w 0x18a45d085b70366 0x16d62db89d50f36 0x1adc5b186050dd1 0x165c3c687f111b2) (w 0x237c21685db0b6a 0x236c0a481af0dc2 0x1a6427985e711ba 0x6cc4ea828f0eca)) (q (w 0x1e2c46c45b58b6e 0x202441e85ef07ae 0x299c31d86050d6e 0x237c21685db101a) (w 0x23742da86550cbe 0x236c147876509e6 0x6bc02189d50366 0x12120a4c1490b6e))) (q (q (w 0x10940bd81b39f7e 0x37aa147c58b1ac2 0x2bb437e44f38292 0x1d963658aec8b6b) (w 0x376a3c5c66d1bb5 0x168c1e68627191a 0x27540d785b70b4e 0x4ac4b688d88f1b)) (q (w 0x228412389a3022a 0x275475d835b0292 0x1b961eb86e48f37 0x27542db86270d21) (w 0x37c46b586e68f9f 0x14fc29d80f906a2 0x3bd21a8c6f9035e 0x1e6c09588dd1b3e)))) (q (q (q (w 0x2372373c1491142 0xd3c43b86010dca 0x236437388b506e6 0xb441398c5706a2) (w 0x3aec37486f50f9e 0x127425f840f10c2 0xf3431389d10f1a 0x16ac2d188a10eb2)) (q (w 0x5242db81af0b4e 0x3514665435193aa 0x261461d8c15047a 0x10c1e383c90c4e) (w 0x6bc4ea8c4f06a2 0x20941e646e58b6e 0x1ba411e86cb0cda 0x6bc4ea8c4f1876))) (q (q (w 0x3e4426346e78b6e 0x186c34388dd0bce 0x1b941478c750dce 0xd4427989d50b6e) (w 0x1a1e24e81491142 0x162c58d86c114b9 0x3bf421288dd1a72 0x328c3a287b5090a)) (q (w 0x6bc24e8687116a 0xd4427989d50b6e 0x1a1e29181491142 0x2d0c4bc866b09b5) (w 0x136e58d8c6f0c36 0x1ed42978b8b0911 0x4ac3a187450f82 0x5ec42a478d9946))))) (q (q (q (q (w 0x1e6e2c58d61084a 0x7e23f9c65f1ef5 0x16444a9880982f6 0x1fd42f784250ff6) (w 0x179c3f988df0bb6 0x18143cd8c7511c6 0x1e3445a86e50dce 0x1a1c26d88dd07ae)) (q (w 0x16dc0d780430a46 0x22841a884f313aa 0x131c7e244db8292 0x294c11e82b5139e) (w 0xf342f3866b0e06 0x399446e84df18ea 0x13cc02186e70c36 0x16dc0d78c4f06a2))) (q (q (w 0xad43e744c793aa 0x30ec11e866d0e06 0x6bc62784c70c4e 0x23641a889d50b6e) (w 0x109424444c789b6 0x5ec29f8591079e 0x1ed40ed81f9022a 0x1a1e416882912a6)) (q (w 0x23742ed898111bd 0x6bc34f85d91872 0xfea372c9d50b6e 0x314c17343fb835e) (w 0xec461c823d11ba 0x17644ea85b7035e 0x15fc60786a28dcf 0x132c5268e1e8f1b)))) (q (q (q (w 0x1b9c11e869f06ee 0x1e3417a88c50762 0x1a1c26388b506b6 0x6bc27981491142) (w 0x1b0447186cd0d6e 0xd4426d88d907f6 0x36a446f44c793aa 0x23742f387f30996)) (q (w 0x1bc47e786271cca 0x228434385b70086 0x1adc0d784f30292 0x23641fd86c111c6) (w 0x1b9e4ea835109b6 0xf3426587b30dc9 0x131c381866b17b6 0x1b0447186e70dc6))) (q (q (w 0x1a1c1fd86b70d96 0x6bc02184db11b2 0xd4427989d50b6e 0x31221fdc1491142) (w 0xb479b44c78cda 0x25f413f817902ee 0x313c16f8377007a 0x3bcc69d44db8c52)) (q (w 0x131c83484db047a 0xfec1068de10eb2 0x27540a485b7035e 0x328c45a435186a2) (w 0x22840d78c4f09e6 0xfee4ea85b70292 0x236c343c42d11bd 0x3bf4244849d12f2))))))))) (q (q (q (q (q (q (q (q (w 0xf5c1fd87450f6a 0x16dc314835109e6 0x314c2f443fb93aa 0x1b8e31489d1161e) (w 0x1b8c46c83fb11b9 0xfee0d785b713aa 0x10b40ed89d30911 0x236c45a88df0236)) (q (w 0xddc5d88877079e 0x314c55986f10d96 0x313c1a884f307f6 0x18a44e881491142) (w 0xdde4ea81af0b6e 0x37843ac84db20d1 0x27540a485b7035e 0x1a521bbc377041a))) (q (q (w 0x189c25f8fd30916 0x27542db81af1752 0x41a43ac8de106ee 0x131c11e43fb8292) (w 0x131c7d6823c8917 0x6bc3ac906907f6 0xddc4ea81490b6e 0x1d042ed8b5887f7)) (q (w 0x10b44b388e30caa 0x237c4628f470e0e 0x3bcc5c88c3f076a 0x186c26388dd047a) (w 0xddc27989d50b6e 0x236c0a488a107f6 0x6bc5b444db86a2 0x27542db84db0916)))) (q (q (q (w 0x2fb414344db86ee 0xf6c117863b0c82 0x224c42a85db14b2 0x25740c988e30e82) (w 0x1794462842d0406 0x3bcc5c88c3f11be 0xfec27986750476 0xd4446d81491142)) (q (w 0x16dc30d88dd09b6 0x171c580420393aa 0x10b42ed87f511b2 0x238c2f386e111be) (w 0x80c11e866d1642 0x1814313861b11ba 0x27542db81af0086 0xd4446d837709e6))) (q (q (w 0x236c0c1888c8087 0x13545d888d88407 0x21541e78531045f 0x10c4e888e311b6) (w 0x1d044e589d5035e 0xd4426d820303f2 0x52445083fb09e6 0x10b461a88de87b7)) (q (w 0x1ba436583db084a 0xd4446d89d5035e 0xbd458843db8086 0x21dc45a88c506b6) (w 0x3f4c61d8c3f0de6 0x238c1ed823d1de6 0x27540d7804313a2 0x22841fd837709e6))))) (q (q (q (q (w 0x280439340438292 0x197c11486ff084a 0x224c3a088df1396 0x189c5d4820303f2) (w 0x27542db81af10b2 0x52445083fb09e6 0x10c2cb835111b6 0x396444988de87b7)) (q (w 0x16dc5d483cd0406 0x52445083fb09e6 0x1b2c2cb835111b6 0xf6c366823d0086) (w 0x1fc20a4c37713aa 0x3dcc2ec8425045e 0x6bc70686e1178a 0x1adc2cb835111b6))) (q (q (w 0x8f402186f50d96 0x1b0447183770d9a 0x27540a4862707b6 0x83c5d842038b6e) (w 0x176c3f884d511b2 0x1adc0d78c3911ba 0x238c37c86f50d96 0x17a42db81490c4e)) (q (w 0x10b44ea83db0d82 0x10c2cb820311be 0x259a021c35111b6 0x35a0a4c1930f96) (w 0x36cc11e40438086 0x1b8c36688d7145a 0x8f206bcb1b18de 0x1ba43368cbd0d9a)))) (q (q (q (w 0x8f20d7c68f0de2 0x80e0d786290cda 0x83e0d786290479 0x1c1c1bc850f174d) (w 0xefc1e686cb0dda 0x29c24b8b65087e 0x35444b48b44845f 0x1cb41d087471332)) (q (w 0x265c03580850ce6 0x378456d8351887e 0xf3421f84791752 0xc443be86ed0d96) (w 0xadc16e82d10086 0xabc70985e71472 0x83c71b822f0d26 0x6bc31386290406))) (q (q (w 0xeec189835086ef 0x11e45d48de115b6 0x10c36583cd087e 0x1df437643519c26) (w 0xb74168837706a2 0x384c2f38a39056e 0x2c1178693055e 0x18a4101820f1c6e)) (q (w 0x3562117c1af0c4e 0xf341df835188ce 0x189c37f87030d96 0x26bc45943778012) (w 0xf321edcef7119a 0x1bfc38186cb1b9a 0x1cb44cc83db010a 0xddc16886270086)))))) (q (q (q (q (q (w 0x28e40d782dd045e 0xabc71b8e130bce 0xdde1018693041e 0x1b2c1de83510799) (w 0x241bb86ff0e06 0xb740d78627045e 0x80c1078e370d26 0xd462338afa845f)) (q (w 0x1bfc38186cb079a 0x38dc11781af0c4e 0xafa101c203041e 0x6ec4aa420f89aa) (w 0x22e475b83bd1de2 0x197c3448da70a1e 0x38e47e48ba90cd6 0x8ec0d78627187e))) (q (q (w 0x1b34376832b0646 0x3a4479f41bb8406 0x6ec32f86550086 0x80c36686ed1ef2) (w 0x2a1c5d48da68377 0xdb47b281bb1e8e 0x1b347d686ed0656 0x6bc31386290406)) (q (w 0x6ee26a852e835f 0x1f7206bc0d7035d 0x10c39441af9e0e 0x12ec24e8de10407) (w 0x1d94516422f81ae 0x2fec465437798d2 0x3d642da43fb969e 0x8bc279c59709b7)))) (q (q (q (w 0x3894379422f81ae 0x1bec37c8cbf0c52 0xedc09787288b6b 0x127425d80430b6a) (w 0x16d425b83768b6b 0x16d632f8c6886ef 0x35c279837709b5 0x192c2328b3881af)) (q (w 0x3964158870286ef 0x196a26dc66d1472 0x235a279c6a106fe 0x165c1ab45b781ae) (w 0x2c5c20785fa8b8f 0x1b9640e872c8dc3 0x14ba373c3d50bdd 0x14a424446f38f8a))) (q (q (w 0x3cfa294c7b703fa 0x2640fe47279b62 0x7f4240852e8e83 0x12ec34947658a62) (w 0x1e36541872c8efb 0xee01d813d130d 0x3fd22dfc42d0b7d 0x40c0f147b3818e)) (q (w 0x1fc61958e9c8f9f 0xb8a3f9c5f70dd1 0x1bc23fac2390476 0x1cb2197c6e9065e) (w 0x30cc7d1480d94a2 0x30cc3b9480f8ee6 0x209e0528e5a904b 0x125c24c843b1aa5))))) (q (q (q (q (w 0x3fc1884829929e 0x20b6258835681ff 0x29ea42cc17b1559 0x129c0fb48938972) (w 0x234e2ce82289173 0x3e324aac69d0a61 0x14542b6495d8476 0x25be3db867292bf)) (q (w 0x1c0c75a89130dc5 0x187c4bc82390cbe 0xca4bdc5e90bce 0x29424c4981806e) (w 0x1e36216878c930b 0x36b24c3c42d0a61 0x4ac6ef83430daa 0xdfc3e087d30f02))) (q (q (w 0x124a36ac4d50f9a 0x13c45b947cd88ce 0x1f4e6bb85951586 0x2ac358851b129d) (w 0x161400581ad01f6 0x268e249849b0fa6 0x6e428d839d0d61 0xa45618c17079a)) (q (w 0x1f4c2c289a30152 0x1f4e249846d0936 0x24347d3857d1141 0xe844ed81751bc2) (w 0x26ae4cc872c9347 0xb341678ee31b55 0x1bbc4fd89a31356 0x2b0c11f825504da)))) (q (q (q (w 0x55c25b841b0832 0x165475186a711b2 0x244c6928a7f1aee 0x27c02f88b51b0a) (w 0x140048061014e 0x126c04284930fa6 0x13fc02787988ddf 0x2bc44738b2901ce)) (q (w 0x1d1c0fc80130fa2 0x10140c0881f0ce6 0x237227fc7290b02 0x15243d147d3961a) (w 0x25bc3f448e78a8a 0x129425087a28fd3 0x234e0c488d2894b 0x268e1eb8bdf0ce5))) (q (q (w 0x32a24d5c84703bd 0x26ce24b84990822 0x26d62f082490be9 0x19024e1c0431e7d) (w 0x23bc453480d901a 0x163a477cb350a56 0x2bfc7a149cf8df2 0x275634c8eac93a7)) (q (w 0x16da4ecc2f51015 0x10c55049db9976 0x28063308cf093f7 0x288e38182b10c99) (w 0x7e2513ce3d12cd 0x2d240fc4a2b9c7a 0x3dc251dc0870962 0x11945f24a4d888e))))))) (q (q (q (q (q (q (w 0x294e08d8748949f 0x38ca52bc5ab1c45 0x29042604a67844e 0x1a0413b897894f7) (w 0x2a1e22389149507 0x2a3254cc3c71ffd 0x2a360b78173083e 0x782246c0630919)) (q (w 0x129c2ea4aa58342 0x33e06880ce8bab 0x1bac365894b0de1 0x252e04c848881a3) (w 0x14fa566c0870af9 0x2fbc6514aed8aca 0x244c7a74aff8256 0x13ce2ed84f29603))) (q (q (w 0x1f042c08e850a59 0x1c844734b118cb6 0x6ee1eb81ba962f 0x2362594c46b1ce5) (w 0x11947314b3f9db2 0x23e46ec88f4968b 0x23e6021867291eb 0x23d635184d511e9)) (q (w 0x1bb45a4c51109f1 0x11143274b4d99aa 0x37840d28c44969f 0x32da5a9c20d0eb2) (w 0x34c6f04b598832 0x112c2f44b5d841a 0x41925b0cd971502 0x2b4a5b1c00500e2)))) (q (q (q (w 0x2b4e46b88a11bda 0x3c9a5b2c0851d8d 0x15b25b3c36d0d8a 0x3c9c7e7851713fa) (w 0x153408f852a93fb 0x2dce0028e0296d3 0x2dfe24d84650931 0x96612c90591639)) (q (w 0x237c46e84f311c5 0x169c63f44f38086 0x2e062d38ce0963b 0x3d92494c54b1251) (w 0x7ea5c5c3c90d96 0x137c6b04b958a96 0x30ac06b4b9b8792 0x139435840d788f6))) (q (q (w 0x31dc4ee4ba18d8e 0x2f6e2d587589797 0x5ec5efca6f0eb1 0x2e1e5c3848897c3) (w 0x3b0a5f2c1592055 0x1c444164bf98446 0x22e638888b8905b 0x2212077c70f01dd)) (q (w 0x8dc5b1488593c6 0x2b9e1e48ae693c7 0x2f2a5b1c0431e45 0x8545824bcb800a) (w 0x2536386894c960b 0x1c0a5fdc7111a45 0x148c4774c0b8cd6 0x30c61e484c091df))))) (q (q (q (q (w 0x28ea61ac0432019 0x26dc1474a3b85b2 0x3be36980ee851f 0x2d7a386c70d168d) (w 0x1c444e44b478086 0xdb61b68f809393 0x3b5a5afc7111739 0xf2c6184b9d842a)) (q (w 0x2bbe0218aee9863 0xc1a43dc04310f5 0x1c4451d43078086 0x16ce38785b28e23) (w 0x17923a7c1930e9d 0x18c1054a3b8c46 0x11cc7094c499b86 0x4ac5fa4c4d8e02))) (q (q (w 0x313e609848497eb 0x15040d683f50015 0x314627590631b1a 0x273a629c94f1abd) (w 0x414c6b64395872a 0x365c6df83ef000a 0x33a424b49cf9b42 0x1dbc16d4c57922a)) (q (w 0x5ec78142db8ea2 0x113a3b7c5310606 0x18c6bb444f88ca 0x23d44f24c7f80be) (w 0x1ac247ac727143e 0x37b40a449e59d32 0x322646d88c51142 0xddc34990150d1d)))) (q (q (q (w 0x2dec1bbc39b0cc2 0x6f402c81ea991b 0x3f2c2fe41bd8386 0xd943284cb78c3e) (w 0x261e0c98986997f 0x335e277830b0d69 0xbf2674c05f0385 0xbf61a38345062e)) (q (w 0x3d1c59082bd0479 0x8340f3875899e3 0x16762ce84fe9a0f 0x239443b85d511c1) (w 0x24da2eac8d711ba 0x21c4456885b06ca 0x21c6454889d1162 0x24de7a382bd1641))) (q (q (w 0x4e2689cd1b03f1 0x1ec4914d1b826a 0x354649188629a47 0x6ba6acc28112e1) (w 0x4d408041af8086 0x6f60de81e49acf 0x16526b5c3d703bd 0x193a6c9c5911b8e)) (q (w 0x18416c81db1f86 0x2c45088611bc2 0x33144e0849d129e 0x10c24d8493010a) (w 0x14ec27784e111c2 0x367e46b853f022a 0x36a6277830912fd 0x10c450906914a5)))))) (q (q (q (q (q (w 0x20f42fa4a5390ee 0x91c6d8c5d90cb6 0x50c2a083cf1906 0x2314004804314a6) (w 0x192c6b9865294a7 0x371e1df8de09ae7 0x22f645e812b1151 0x344259ecb3d0c9d)) (q (w 0x3d6a688c5151226 0x228c23a4dcd9f0a 0x375609588d89147 0x77a5f9c44d17e5) (w 0x8940b84dd99376 0x2f742f84deb806e 0x3f407d897e97bb 0x377c70a88bc9c07))) (q (q (w 0x77c75f852d03be 0x1b2452486b0917b 0x2a4a70ac667047a 0x20661f28a2d1032) (w 0x2a4e5d48c0b0799 0xd8c09681251431 0x152c75788d89817 0x40c5524e1f8a86)) (q (w 0x237467e88e4954b 0x122267ec04311c2 0x1212712c72d0f6a 0xcb40b84e33885a) (w 0x3b4c445432d82ee 0x222e76288cb0306 0x2aca720c66d14d5 0x1d1c2944e438d82)))) (q (q (q (w 0x39261458af28a53 0x1e243fb8a3f1b59 0x390c11e4e63943e 0x329431289209cd3) (w 0x14a477f4625879e 0x26421689c311f2 0x126403188fc9cd7 0x320247ec9451326)) (q (w 0x126424b8a9b07ca 0x26f623d85b7137a 0x1da2640c0071c21 0x3ba2708c2890122) (w 0x118431d4e73824a 0x9842f84e8588b2 0x199c511426184d2 0x28061e58a009447))) (q (q (w 0x102c20689570d09 0x1dcc7218bbc881b 0x178c43a49579e8e 0x13842af853c977b) (w 0x393c6b68bf69d23 0x3db26b6c5e307d6 0x264c0b44e998b5a 0x19ac38185a708ce)) (q (w 0x249649281689d3b 0x13ac5458bf104a9 0x8f43648701124a 0x1874720860113ea) (w 0x3a741e68cbb07d6 0x2f8c1bb49259522 0x2a2e74a887686ef 0x21e270bce17117d))))) (q (q (q (q (w 0xa2c4ac4e418a96 0x3a765c08cba9d2b 0x31f663e8ed50799 0x142a751c0431e85) (w 0x5404684098812 0x74c0b18161068a 0x254c39d878112e6 0x7dc0fd845f1d46)) (q (w 0x46c5f2855b0086 0x22d44728877035e 0x1764517450b9936 0xeec325883d116a) (w 0xabc16582990ece 0x25ce140869305a2 0x29ca5f2c7b70911 0x235c4e084f1035a))) (q (q (w 0x3afe5098d8c9d5b 0x3b0e0218df91c49 0x329c1e686251c49 0x178c6fa8aad18ba) (w 0x16542128ebf1d86 0x2c4cf84f11572 0x21402180a1013a 0x36fc056462588f6)) (q (w 0x11ec04286251d86 0x2132056c4251d5a 0x194c64182810776 0x180c46e80850086) (w 0x13c400580290056 0x389a056c0ad0b2a 0x236402186730f6e 0x194c6fb88dc8ca7)))) (q (q (q (w 0x21844cf80290056 0x2b2426cead0c4a 0x121a056c5e3146a 0x19cc3db8ca78952) (w 0x21442680ad1bf2 0x3ab431288610086 0x267c70c8ebe815b 0x2b605684eb1732)) (q (w 0x12364ad848d0d01 0x2144d782d1121a 0xa46fb88dd0086 0x2a405681690142) (w 0x22d2312cb990056 0x194c312884d877e 0x1c05089c110c2 0xa40158df711ba))) (q (q (w 0x194e3b082908c4b 0xa8c0c88d2d0326 0x37e63b489af1cae 0x7f445a81930839) (w 0x10c7a189531bf2 0x90c1549060883b 0xe3416782cb071e 0x128c2e689aa9bf3)) (q (w 0x32947618efd084e 0xa246f080a311ae 0x23140c98a271bf2 0x4ac09188b50776) (w 0x1cac3db87c5083a 0x2147a186731362 0x3402186350d32 0x236446d86251142)))))))) (q (q (q (q (q (q (w 0xa40158df711ba 0x60c1d9888c884f 0x348c68349ab91b6 0x326c2ea4d23a0d2) (w 0x31403d848d12ca 0x5a431280af1732 0xa40158df7084e 0x326c24685d49bf3)) (q (w 0x37e40f382270196 0x22344d58d231e8e 0x236c450817b0306 0x2bc013853f1732) (w 0xeec21381690c4a 0x32e014802b1bee 0x22ec4cc8f630919 0x2140fc8d130e8a))) (q (q (w 0x2e6431288a10086 0x5a4013853f0a86 0xeec45a8247084e 0xa40158df711ba) (w 0xecc73740cb8196 0x32c3ac90691246 0x189401580270a7e 0x2b02065c42702d2)) (q (w 0x1664298848707a6 0x3944e587b70b96 0x3cfc339841d043a 0x1d6469183a31e82) (w 0x22840c988dd0086 0x10944ad88ba8307 0x64c0c18c891a26 0x5a406588c51fb2)))) (q (q (q (w 0x18d404288d7015e 0x1894450800d0086 0x9c29f854311b6 0x37dc2138b990996) (w 0x344a057c0290056 0x32e0c9814915ee 0x12c465a8cbb11c1 0xa8c1484183893a)) (q (w 0x1d844d882cf059a 0x7dc0c88d2d0fce 0x22d412381831a26 0x378406588c50776) (w 0x132c05780a310c2 0x109c29f8b990a86 0x10c31a808511b6 0x228446e8027001a))) (q (q (w 0xa40158df70c4a 0x16442cb8728815f 0x10c557849d088e 0x60e3a388f88197) (w 0x32c0bd83d383f2 0xac31288a1010a 0x13ac5cc441d815e 0x228404283d2884f)) (q (w 0x3b946b543d38c4a 0x12363d688e70872 0x123424f896f1df9 0xeec4628d2b031e) (w 0x12360218aff116a 0x1f740ed852503f5 0x12243dc87af12a6 0x16542c784250b2e))))) (q (q (q (q (w 0xf4c0bd848d0996 0x340218635010a 0x23642b886251142 0x109c65288d711ba) (w 0xa40158df7015e 0x2e1c0fe43d3883a 0x1f1c3e189530f6a 0x1f14339441d8a56)) (q (w 0x2cb4586448d8086 0x239465d88e11252 0x14a4619883f0ff2 0x132c2c584250882) (w 0x10740f7848d1ad6 0x235c46e88d90a86 0x38543814529994a 0x22d42c78c5503ae))) (q (q (w 0x10746b5812b0996 0x255a20ec20d0a96 0x236420e88e51fce 0x329446b875911ba) (w 0x3784051852902e2 0x109c834820d1142 0x7c0158df7015e 0x189404280270052)) (q (w 0x256c2c5401f87a6 0x3bf424488bb084a 0x236400f87c30f6a 0x28c65288d711ba) (w 0x2bc21383d31bc2 0xa401586251bee 0xf4c3ac85ab010a 0x6aa00fc625015e)))) (q (q (q (w 0x6ae00f8a6f00be 0x6ac2788a570015 0x38f468541ab803e 0x22d41dd88c507a7) (w 0x355c06583cf15fe 0x22840218085013e 0x132c0d5888d015a 0x3bf2065c0630b2a)) (q (w 0x1d1421c87b508b2 0x1d640c08d0b10aa 0x48c09487210f5a 0x22842b881811ede) (w 0x1d6457f441d911a 0x107446283bb116a 0x132c06588d7194a 0x21402380630b2a))) (q (q (w 0x148c05688a10c6a 0x3b0a065c1ab0bd6 0x29cc2ca88d7084a 0x214065800b09e2) (w 0x32e2f58523003e 0x23141e9c04307a5 0x223445080850eb2 0x17c00581b5083b)) (q (w 0x2b400f81ab0196 0x2ef453980b28197 0x178c51a800b09e2 0x2b400f80cb11ba) (w 0x3dc5de8d8c8197 0x178c51a8d810016 0x6ae06588d9003e 0x3bbc21cd0690af5)))))) (q (q (q (q (w 0x363453f811500c6 0x2b44508043010a 0x3c3a056c0cb11b2 0x3d45538d7d1daa) (w 0x7c056805f0016 0x6ac06588d909d6 0x10c0428438815b 0x50c77788a10197)) (q (w 0x6ae08a801f0016 0x28ba21ccda90add 0x2d8c39688b5127a 0x22d222cc8dd0086) (w 0x15942ae8a530872 0x13bc46e88db08b2 0x2b464185d90016 0x12441f283cf0a7a))) (q (q (w 0x13bc0d58d7d0a82 0x3faa21cc01f0016 0x1fec4d882cf0502 0x91c28f85f5079a) (w 0x22d408086b10bb2 0x10e41dd896b19ae 0x35f41e783e50922 0x2c27781ab0a82)) (q (w 0x6ae46e801f010a 0x28d446e80431b61 0x237445a81ab048e 0x23146cf83bb079e) (w 0x1c4442781930a86 0x2b446d88e1121a 0x19546f0865f10c2 0x246c031805f0c9e)))) (q (q (w 0x11ec450801f0156 0x3cac33089728873 0x145c1e683cf11ba 0xf9407d86b10a7a) (w 0x2c07e80f50a82 0x24e470188e488b3 0x123c248845911c2 0x176435b8543079e)) (w 0x21d4358853d0a82 0x6ac07d80fd01ea 0x21421c809f0016 0xd5c8dd003e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,9150666050926625734784),(15,133606434529415),(26,1188999232510689289),(29,6752269527285920596103),(33,129),(45,6494024117452704669832),(63,6369256037377223101650926905475099),(64,111611974123661),(65,616564870211051010642616639692),(86,133606435152015),(87,1094503916698198151),(88,963870386419859607),(101,711652313605070870),(103,66498631664601462463430801),(104,1121523864255914168),(107,1121528812796502220),(111,115458788237401),(112,708186330525489717430808944659),(118,129754788626600),(119,126456119214201),(127,1089987120515678387),(130,64383048328715367900954771),(151,10470162465),(156,55616380669045303061651592),(164,27506087995559712257204238),(167,34759827421229969580310534),(168,1094492921246490777),(170,1540278906819895321),(174,1072082975572320985181528924174),(180,1094496220117393614),(181,69521389070625237620080840),(193,287),(204,27202970889757340920266758),(213,73450914547249491540689039),(215,353),(217,24181431311140196295327758),(220,837756402579759239),(221,103367400792108542871592982),(222,4462669911486872350414054800654482),(223,986375739971616902),(233,1288047087694594070),(236,121508115734677),(237,1288047087694561294),(239,1540279456911474758),(251,1585337443484827680),(252,1288047087694594062),(253,1585337443753328672),(254,1288046537603203086),(257,6174670880),(263,12765664863547799822362),(265,117580801518802893183508495),(268,86871888822305),(269,1085487920612253835),(270,576511335945879578),(276,1558296054712582170),(278,100065759387671),(279,9187564034978701623374),(280,911232676960712175905661231149),(282,222104838832168),(300,1035942277397414055),(301,1585329197147217937),(304,1612345298024603689),(305,133606502260949),(323,277331515976455218006417620998),(327,542281213191584289324355805198),(351,1558296054712647706),(365,4132304886632550826000),(370,16107577488),(371,128650578813027),(373,17833685210871661313736710),(382,6287829244992428595538186706436102),(385,1558296054712647754),(387,8965941876968122966047),(403,66497856869826268782346380),(406,7969808679346279465096),(407,9187523502580377649304),(417,11437499272096421175318),(421,8523328107792261324935),(422,9150670557278186832060),(424,995409880751382663),(425,1094498968695120058),(427,1585337443753263136),(432,1414190210337841178),(435,2103172047373022330904),(438,9187559539074045223080),(443,8892389113699075989684),(446,136351858475160),(447,3449203),(451,7505387856700126030729720984199195),(458,1103502319323422907),(459,1121529913650462902),(461,129207784546474),(482,220457719136328),(489,265729972281516046),(493,747786514375157185347024453646),(509,86446239720617418101612566),(516,230281330858954635311359008774),(518,2596428230617843604473831256891406),(526,102265185861775),(531,1094495120403849351),(539,32039412254177976394047494),(551,1053962173599563979),(570,1585337443753328720),(577,26599578134329822517215302),(578,1504246261309063182),(579,1504246261309030414),(580,1504245711217672206),(581,1085488468556316829),(582,343),(594,1837530776011939919),(609,11437499272096353927190),(610,131955422773392),(611,132505916514461),(621,1085496717980836013),(622,846853145309220564801958363154),(633,1089999768120098866),(639,38689020838437699979567133),(645,136351656902687),(661,1540279456911376406),(662,1540279456911474710),(663,1540278906820018198),(664,1558295504352788506),(680,38690090808156164995727385),(682,224306345377817),(684,32342123342444150420537358),(691,75263491412736369298186390),(701,576478346570022926),(702,1771058585456223633422),(703,16926990841650492131688462),(704,70374918914080),(707,599232500292505204447992463560),(710,66499000698579723998519450),(713,990912328102002771),(718,4722776342873476685853),(729,544998782937587741),(730,1085496716839944380),(731,136905372663886),(732,38688873214930670927953942),(733,6936839127603273488371326264623110),(734,12765628834750780792858),(735,12322906976431189925902),(736,10551929466762301792281),(737,26599578080272879938953242),(738,576504185160458262),(739,1585388573459873824),(743,1585329197147226129),(744,4169378535256933785622),(745,10551803340134145040406),(747,576491542320398358),(758,1085484072322023622),(774,8670956116774760267930),(777,48362825755862776908226697),(779,4722776354418281652238),(780,891425031574052344718489354278),(789,1085481323140030609),(790,75264598406561664846864536),(791,8855486620552029077654),(798,73148683042801838890008711),(802,4722911466257004249113),(808,576527280542253112),(809,14905446625006609326090),(813,3440768),(817,1085496716772851885),(820,1058458625931321514),(823,1121528812594897041),(825,3506304),(832,132506923434160),(835,128648968003659),(837,101717040750726),(857,1094498968963555515),(874,859166961513258265664530341919),(877,13872496542763753201720),(880,8560329705974331482318),(881,1121528813870317737),(882,3022976),(883,13208337187768711700553),(887,601708682713224841146840694966),(889,1932092074401251350),(891,510079659085119510680716787846),(898,4381461043096104420541146531512456),(900,544999334170386520),(901,8929206034605582499975),(902,544997684231733304),(905,213856219643910),(906,8486466158039661658246),(907,216055242899462),(908,13208332681419566997559),(909,213308745809960),(910,34456525915544702910005266),(911,222652312666118),(912,224851335921670),(913,1842038771873669164),(914,1896072624640409638),(915,576524531696025650),(916,70374918848544),(917,3547451),(918,3473536),(920,3350797),(922,3514641),(923,3547409),(924,120410079993939),(925,3547417),(926,75264487744112721952964777),(927,3383583),(928,1288072926217846806),(931,3514655),(932,4722776342873476685846),(935,52178324404540922302229504235372011534),(936,218256548134952),(937,216059672625224),(938,213310893555784),(939,3187043),(940,10604478497),(941,162181455118376),(942,5821333838919515698717910599196686),(945,194067023839246),(946,57496048109911269118111202800784588822),(948,576517380843585550),(950,38689795660247136882442254),(951,856711332602670283501880361034),(952,1089990971020664967),(953,136905506881720),(955,3088695),(956,75264635318065312367788238),(957,3449143),(958,1085497266461343889),(959,1292563332980850710),(960,3547447),(961,1062978719843827884),(963,1035927979517337616),(964,3416379),(965,1121528812326690989),(966,4722852930459380867114),(967,129758144315491),(970,130307833077937),(971,3187015),(972,3099395317538511470598),(973,4462672394016559073049172209033230),(974,218258695880776),(975,3318109),(976,222656742391880),(977,224306009833544),(978,10551929453568162258970),(981,133605092925618),(985,537329149327595157081480634511),(986,3481935),(987,3514703),(989,3187027),(990,3383639),(991,4219253764885110406635521900691482),(992,3449175),(994,3514711),(996,12685107368),(997,1292583126337929242),(998,995409880751382726),(999,66496823744058005826723980),(1000,3514715),(1001,13208904651218371756102),(1003,3431499767861029175324),(1004,391851652568793113),(1005,4722762847470307696671),(1007,542278793643060783018334748694),(1009,3023201),(1010,1058466323049701515),(1012,38689574294820702671994959),(1013,132505983885488),(1016,136904768463029),(1017,9187577554025263595719),(1018,16107610289),(1019,11585073225236054728730),(1026,123624987840968476690931730),(1027,1396172513092231218),(1028,1288114707726852110),(1029,576493191252230170),(1030,576519582752784426),(1031,75264635376614856235516088),(1035,4132561606655254822952),(1036,8892299034010014261387),(1038,3481969),(1039,576478346570055702),(1040,1657386792527921231),(1042,1121529911569744025),(1043,8670956117324985524369),(1044,8523382166934332252302),(1045,1504253408134668358),(1046,1585329197415661585),(1051,9150670554528199868616),(1053,4464634540574997348384),(1054,3449191),(1057,133605831188693),(1058,133605831123122),(1059,27506272503542194532073478),(1060,62128581705807),(1061,1040445877024571527),(1062,1302582),(1064,846849518089030855946956030024),(1065,38689869442725882091987023),(1067,86871620321313),(1068,1094498968963555355),(1073,65289927079803932852248712),(1079,1094503917571096749),(1080,614090803521047510010643480606),(1081,963870386419859479),(1082,133605830647955),(1084,70374650413088),(1085,1035941176207982634),(1086,1094498968694874259),(1089,871584749913088801013112733728),(1090,1053963273782313099),(1091,136349643120727),(1092,4722780864068108902429),(1093,8043618172539943247899),(1095,131955220512856),(1097,1040445326866129038),(1100,614091105900292572028834799814),(1105,12987588762177012170831),(1111,9150675064176684843194),(1116,1585329197147611168),(1117,16107814993),(1118,846820507706706249576388157522),(1123,65289853522512868277403784),(1124,963872582959571002),(1129,1558295503815794717),(1139,224306345467980),(1141,131955220938833),(1143,846816880043695580120248672326),(1144,136353804386393),(1145,1049465170840576134),(1146,69290918202838283242896288751320490034),(1148,428),(1150,8523368657784785199302),(1151,1080990366620844071),(1152,599232500292500697545736077446),(1157,1094495120471548102),(1158,16107307057),(1159,1504246261309063238),(1160,1504264403250921542),(1161,14832836817),(1162,113813011112078),(1163,1360149212691685393),(1164,10551947470165694996502),(1165,770202407363797126),(1166,1058459725644046478),(1167,3449209),(1168,1094503917638443206),(1169,119311441690777),(1170,73451135912683075731620028),(1171,4464634531778367258656),(1172,13872496542763753201751),(1173,2892063),(1174,127558852329543),(1175,1058466873409683663),(1176,8634058125577939419334),(1177,4722884455657577693222),(1178,576524531696156754),(1179,136905506914477),(1181,1080950781651853342),(1182,3481959),(1183,2951834876849242325006),(1184,103375480398456633684475911),(1185,9150666051479267770566),(1186,972895730972352647),(1187,1040449725315334286),(1188,977397681265098894),(1189,1504245711217672223),(1190,544997684231667760),(1191,116562259992721),(1192,954876934080757899),(1193,3547423),(1194,104576326593708772664172570),(1195,1121529912643748012),(1196,1360143716006101034),(1198,1121528264315601077),(1199,995414829023428760),(1200,114363101986887),(1201,932355637073027214),(1202,968386083359498375),(1203,10551947470165694996494),(1204,1360145915297792014),(1205,1094477525801844870),(1206,118211527385238),(1207,2744448),(1208,1771076599854733148174),(1210,837771247731761298),(1211,16375980203),(1212,132506923630800),(1213,1090003616210059433),(1214,1121523864993988761),(1215,136905506832562),(1216,59847953079089831810809991),(1217,103909955985435),(1218,936862535235395729),(1219,104576031409769848825667615),(1220,3514721),(1221,4665414777546453007189362027659296),(1222,4722776353871411855374),(1223,27808651491857247890653210),(1224,87421711769734),(1225,1040449725382910154),(1226,128658296430691),(1227,120410416455834),(1228,3481903),(1229,1396217593001721878),(1230,233649442471950),(1231,120407194820742),(1232,1697887849535553558),(1233,4722830402015615115286),(1234,2810143),(1235,1585333594590093344),(1236,66526359715872),(1238,7896026205551691227270),(1239,576517380843634702),(1240,3547439),(1241,995414828620832910),(1242,108211921663782136048041991),(1243,14832853192),(1244,1117010367546597430),(1245,2892119),(1246,75264303213621040587071630),(1247,14631010397),(1248,87420973473870),(1249,416),(1250,136905506963634),(1251,1094504467595583658),(1252,4169360520860974448654),(1253,3416411),(1254,968388282987126926),(1255,8523413693781327339702),(1256,136905507012824),(1257,576490992228941846),(1258,1117025211356913779),(1259,2941271),(1260,4722884429266077171738),(1261,1121528814138654798),(1262,7674777888648294695046),(1263,26599578080260235488075790),(1264,66526628151328),(1265,53199119357152700186869899),(1266,9003105598140916899991),(1267,72846304000435343800713398),(1268,13208413754460270542886),(1269,8633787858466026315806),(1270,66196252509633430609363084),(1271,576519580202524722),(1272,923333041904107668),(1273,118211795427475),(1274,132505111175335),(1275,1085496717980704954),(1276,576510785451458589),(1277,3221569574),(1278,75264524642103368145567896),(1279,8892371093803075444872),(1280,9187564045424532250829),(1281,131955691233424),(1282,132502963200105),(1283,101716705247376),(1284,8523382168583801094294),(1285,1035947773277192231),(1286,5050894460773731803735194545209366),(1287,65289669010057027776749704),(1288,576527279736946744),(1289,118208171532426),(1290,113812742193233),(1291,990912329109119178),(1292,1918659564040838266886),(1293,3947837442596651810822),(1294,1693419988129865753),(1295,3416435),(1296,1360145915297710094),(1297,129207784669357),(1298,936862532081139847),(1299,4722776342873476685838),(1300,1117021362931564587),(1301,576478346570055694),(1302,132505379938511),(1303,1612345298024710199),(1304,129207784136843),(1305,1058466322848465038),(1307,1657391190909968401),(1308,132506923581610),(1309,1121524965713928361),(1310,16376365117),(1311,14764908605),(1312,134156593750236),(1313,120410617757896),(1314,986406529451647123),(1315,9150688575523980214422),(1316,14765433011),(1317,12617424989),(1318,1058470171944542347),(1319,7564079388915934544008),(1320,3481963),(1322,13355929156955451023419),(1324,3416427),(1325,1053944579600334891),(1326,1103514963975757970),(1327,1085481323139809415),(1328,1099010266179010764),(1329,70730683838633239379574991),(1330,8966171583096624423118),(1331,65289410557456870878118033),(1332,4722884455657577725994),(1333,1085497268072218825),(1334,9150688575525389566132),(1335,120410617389210),(1336,7637672709877644050571),(1337,1058466323049865370),(1338,136903493386397),(1339,990912328102043782),(1340,136349642858551),(1341,73753145957113853959045320),(1342,7969961830324536705174),(1343,1094495120404332698),(1344,1040449725315760270),(1345,132506923434153),(1346,968390482010407111),(1347,1058466322848489614),(1348,9150670557827942711496),(1349,10470228001),(1350,66800678634040638034854036),(1351,995413729243439254),(1352,14564335804),(1353,1085484071852146845),(1354,968389382498336903),(1355,12483125291),(1356,118210990121095),(1357,1121528264047395029),(1358,121510196502728),(1359,1121515066820534441),(1360,70371965747238),(1361,932353984919879819),(1362,56826413324833400894414988),(1363,1094495120471548054),(1364,129207314784410),(1365,1842020078430904330),(1366,1094498968963555482),(1367,1058466322915647686),(1368,38689020838453094954303519),(1369,136905573990569),(1370,118211594494102),(1371,819734300642762767),(1372,120410617782426),(1373,1099008064873668765),(1374,123623216985036756824997898),(1375,4722848418613416312911),(1376,27506161805062804009533446),(1377,127007620407462),(1378,1099011915513651410),(1379,8634067138824709456076),(1380,569517102945257196904988704902),(1381,62871485144761566481203340),(1382,1771058585456223633425),(1383,1121528813870252208),(1384,38688873246482259215908886),(1385,70729761217668684261842976),(1386,26297235985448724523532298),(1387,1058456975589851235),(1388,1040449725517127830),(1389,114363102093451),(1390,900821639964467334),(1391,129207784661197),(1392,129207784562893),(1393,1085494518957400233),(1394,1094493471136538771),(1395,1035949424760234190),(1396,4722884429816101527578),(1397,55616491349509745386070151),(1398,1121514518004048022),(1399,113260301123606),(1400,576510785250131994),(1401,576493741612023834),(1402,118761685926023),(1404,113813010128967),(1405,114363102478471),(1406,932356186828890247),(1407,26297162157928485549760526),(1408,132505983983792),(1409,8486466158589753508040),(1410,576510785921212441),(1411,130307900211400),(1412,10201727009),(1413,8966158070098450620623),(1415,1121523315976634537),(1416,66194370797584786510839830),(1417,1121523315976364201),(1418,1121529913046130869),(1419,3283912300070531317766),(1420,1040455772629557383),(1421,1121530463808970968),(1422,1089991520709894349),(1423,136905506963666),(1424,136905507045596),(1425,1085489020929548464),(1426,1121529911972389045),(1427,75263639121825537983979703),(1428,111611974221965),(1429,74961333870937287085834423),(1431,38690090853206458142228512),(1432,1121530461929537689),(1433,108208048433055081740124230),(1434,12618090910408166268998),(1435,1121528814205788361),(1436,8707921672962785788108),(1437,12322934004626561294410),(1438,8707921659766699933834),(1439,12618554848791562485782),(1440,1040450275608510671),(1441,1121528814205984976),(1442,129206643695786),(1443,1089999768119722022),(1444,1103514964244193426),(1445,119861331779735),(1446,9187568539678109270162),(1447,1062978718434410635),(1448,195164521971718),(1449,8117409652433872838689),(1450,86446239720610821031845910),(1451,720663361888641039),(1452,1080992017700995275),(1453,8892371096002165842064),(1454,6493965560761608634401),(1455,62128313196576),(1456,73148535450834849361936523),(1457,136354878382214),(1458,1950137255880548374),(1459,9187573055923462529205),(1460,1540278906014588953),(1461,120410818969754),(1462,134155184070813),(1463,100953275899579284265820174),(1464,9187568539678377894089),(1465,1035945575932190859),(1466,27506272508047443628711954),(1467,1666466567536140370),(1468,12766200861180406939674),(1469,8892389113699881304268),(1470,3911169165215450349574),(1471,113813212414094),(1472,1117025764669874381),(1473,30830486416546749686562822),(1474,9187559541275551695048),(1476,1121526064285843656),(1477,136903896244412),(1478,118207567044691),(1479,136903694680181),(1480,132506923532469),(1481,1117025764334338260),(1482,12987084355170455969824),(1483,544757697290793403921059741836),(1484,118211594018951),(1485,120410953392282),(1486,508956791510655001),(1487,1062978719844114637),(1488,133605361361074),(1489,1288072926284996630),(1490,7627077366491404415415201427030088),(1491,972895731106177177),(1492,14832697501),(1493,8892393620046274076817),(1494,1666456664415027250),(1495,1117025764334338265),(1496,8929206035155875692742),(1497,8929264583050610270409),(1498,1085494518957547718),(1499,1085494518957662409),(1500,15089792453708613804042),(1501,1666456664482406450),(1502,1094503917570711699),(1503,8523332624586430890122),(1504,1121523315976626377),(1505,1040450275608436886),(1506,132506990485703),(1507,132506990485680),(1508,972895730300870809),(1509,936862535235387531),(1510,4722776328030002585614),(1511,1094504467595583690),(1512,931043344366741608341088960596),(1513,133605831139541),(1514,1044962121573015718),(1515,133605830860978),(1516,1058466873409265803),(1517,121510733004833),(1518,31435871780642546117820438),(1519,986403777719517217),(1520,986403777718525979),(1521,1085496717980950733),(1522,1932087675817869326),(1523,73450766923757856256327884),(1524,7464226349789387355817909219360840),(1525,118207567044679),(1526,1630361895557636173),(1527,1292580927314640918),(1528,8892371093253520957623),(1529,8966176086146227085451),(1530,103366957998188231465033759),(1531,127008761258150),(1532,8117283551094550700171),(1533,4169360520858424303638),(1534,1040450275608019079),(1535,1085496717242679497),(1536,132506923507913),(1537,133605830910133),(1538,10551893412126692392977),(1539,75264524642109967430238414),(1540,8929215044004330766538),(1541,299607785746815195682787483658),(1542,1089990971021205705),(1543,118761684885527),(1544,1666466566462398514),(1545,120960977158219),(1546,599233709292125307270466224332),(1547,121510733349021),(1548,8523382168583667310797),(1549,1044962122311057576),(1550,134156593627341),(1551,136905572950073),(1552,9187573055923731357912),(1553,1085496718383489169),(1554,12618090908207934595091),(1555,1085496717980852429),(1556,1121528814004502732),(1557,136903762043084),(1558,1121523315976560841),(1559,75264155635160452833616006),(1560,131955691233486),(1561,136903761952921),(1562,1116992773346967574),(1563,1094495670428213395),(1564,1121528813870399704),(1565,136904768413877),(1566,129207381745837),(1567,136903963140277),(1568,4722758340022389432345),(1569,129207314784443),(1570,66496823744058005491163275),(1571,111229698818183583326920775),(1572,66194592298163197122363531),(1573,129207381631133),(1574,1121530463942975676),(1575,100953423491586954449510414),(1576,8966158071747717619862),(1577,968390482009923719),(1578,65288746528717261354746001),(1579,1067469673812541582),(1580,8671010166567827783815),(1581,132502963167313),(1582,1094498968963309715),(1583,1121529913717514440),(1584,8892393620597372199057),(1585,16376365229),(1586,1121529912576647383),(1587,2974049),(1588,129756399468732),(1589,1121529911972421813),(1590,53199119357155448965939336),(1591,1121528813870317781),(1592,134156593365165),(1593,9187573055922724569288),(1594,9187573055922657452232),(1595,936862535235281035),(1596,1044962122311327951),(1597,8486479672687237652682),(1598,1058466323519627468),(1599,986403230782185611),(1600,8966153565948462940307),(1601,1058470170803519626),(1602,972895730905047175),(1603,932356186828841099),(1605,1103511116020621519),(1606,8892389113699881304244),(1607,1657437920154189928),(1608,986399382491603098),(1609,1504246261309030431),(1610,534854175943384603354314457224),(1611,9150670554527864299720),(1612,114363102224523),(1613,136351656902713),(1614,1085496717511106767),(1615,25995004526041467670028294),(1616,121510666248348),(1617,10551929453568162258958),(1618,126458200178759),(1619,1504245710948802574),(1620,121510599155912),(1621,75263602214811197378969750),(1622,1058460275534078091),(1623,12987084338676909056032),(1624,1121529913046376658),(1625,9187564043225576104141),(1626,1058460275534569670),(1627,1085497268072366249),(1628,8671005660219488985293),(1629,132506923507916),(1630,1121528812326559913),(1631,4722911482202137485337),(1632,136354006221005),(1633,1117020815256895700),(1634,118761685377159),(1635,851282596369686674),(1636,113812742193227),(1637,132506923376816),(1638,1666430276136091730),(1639,7626502960197297506168624367894600),(1640,113808983597127),(1641,1044962121035997319),(1642,1089990971155439762),(1643,1094498968694907027),(1644,120960038035644),(1645,1044962120431968425),(1646,1040449725315375251),(1647,9150666051479267909830),(1648,1117025764669882573),(1649,1121523315305160857),(1650,932356186828923019),(1651,100067437764751),(1652,8043618172539877081231),(1653,1121530463137489065),(1654,74962330121231250302075052),(1655,12765561280206010277919),(1656,1121529912643453096),(1657,936862535436583047),(1658,12618090910408166268950),(1659,968386083359547545),(1660,5903674262249538740366),(1661,1504264403250921486),(1662,13577920662914648899632),(1663,8966104026902922125513),(1664,1085487371528036553),(1665,136903694680245),(1666,134155251327164),(1667,8117414156033902870561),(1668,1121530463473434833),(1669,10551803340134145040398),(1670,133606502006965),(1671,15089576277628300640262),(1672,1085495068377948360),(1673,38688873214930670927953934),(1674,205060126621702),(1675,9187564037178396377293),(1676,1117024664621359281),(1677,64986551913254707258335368),(1678,74962367014719950362837190),(1679,116008611299462),(1680,116009685147786),(1682,1094503917571096746),(1683,977397131509285006),(1684,968387729405624455),(1685,1842004685268148230),(1686,1824007878944710662),(1687,1639371844329545772),(1688,133605831155925),(1689,134156258082877),(1690,1094503917571219669),(1691,981904030141407378),(1692,120960977551507),(1693,134155184021661),(1694,28110587807869520008265734),(1695,70730204160228680669446282),(1696,8117414157133615882380),(1697,1360118426768850985),(1698,14765400237),(1699,932325396946477190),(1700,128107668996300),(1701,1121529913046163637),(1702,13355929156954645700650),(1703,1085497266528559277),(1704,64987289796530653948436616),(1705,1040448076048335047),(1706,8523382166934332694682),(1707,86871888756769),(1708,6309002663585047068686),(1709,986406530189967560),(1710,7933036814230610911367),(1711,968388282986668167),(1712,120410617741466),(1713,118209782145162),(1714,1085481323207401670),(1715,64987511238522682488291475),(1716,1121523865061097589),(1717,12618036865563303231567),(1718,8966176092743297212554),(1719,8523382168583599734931),(1720,941365585442832528),(1721,1058470170803470504),(1722,98416425255046),(1723,986403230916870298),(1724,8634058125027780444298),(1725,8966135548799832473746),(1726,8486470663288824971407),(1727,8486470663288824971398),(1728,1094498968963571890),(1729,73450582456316567458594962),(1730,1040455772025569414),(1731,968391031765778567),(1732,534855084593230290777869066390),(1733,1040445877024710791),(1734,1094495120403939478),(1735,986406526565662867),(1736,71636972158769917806723212),(1737,8929210537655118545042),(1738,1040450824424702118),(1739,1040455773166624934),(1740,1508776250087964704),(1741,986402131404865678),(1742,1040449725651321031),(1744,8523413693780991590534),(1745,1666447868322136114),(1746,3800263490556664102922),(1747,1098998170074448028),(1749,1080966174814453809),(1750,111829918476942290041921591),(1751,8855432564711244300430),(1753,1121528813870252205),(1754,11437499272096421175334),(1755,986402131471908998),(1756,977399330801049742),(1757,128107534688406),(1758,1594332548849655847),(1759,127008760782983),(1760,120410080518298),(1761,120410080534685),(1762,963870386017198219),(1763,12282101793),(1764,1094495119666118810),(1765,1121528813870399654),(1766,1121529913650503861),(1767,1040450824827379878),(1768,1049465171377447046),(1769,30829600828698431366184966),(1770,117651435413527),(1771,1035947225669755014),(1772,1589819052812550214),(1773,1121528814205796553),(1774,596747853951963501626255376520),(1775,12617969311018801094687),(1776,10604380193),(1777,7674638245172531699743),(1778,1585329197416046624),(1779,62871558931738411075223692),(1780,1121530461661241528),(1781,65287861012938631364616327),(1782,13825720335),(1783,15839232093),(1784,133055739748507),(1785,119853948723275),(1786,8523413693231168536710),(1787,1094503917571063974),(1789,1094503917638443174),(1790,995415378779332754),(1791,129207784399021),(1792,968391032034115718),(1794,1085497818096238760),(1795,66526628208720),(1796,981886983817895994),(1797,4239479217460481894408915371786376),(1798,132506923630768),(1799,12322906976431257542726),(1800,4722830397065933545483),(1801,136905507045564),(1803,8634112154473641828406),(1805,27506272503543844001349638),(1806,62870636635070971071570062),(1807,1094495115034959961),(1808,4482848325663525781442146834940040),(1809,1058466873409249419),(1812,133605830893749),(1813,13577348635934797389872),(1814,1085494518957547689),(1815,1085466478122467473),(1816,132503232192657),(1817,12322906976431257542670),(1818,1121528814205984944),(1819,132505111339181),(1820,136905036882101),(1821,1896078671618916402),(1823,134156593750204),(1824,576527278596030496),(1825,136905506881705),(1826,132505379938449),(1827,990912328639144093),(1828,576519580202524698),(1829,9187460452737296728210),(1830,1630362445917470779),(1831,1094503917571219657),(1832,74962256293718161576345773),(1833,1085481323139948679),(1834,103915929870504),(1835,576477796478664718),(1836,1085496717645291693),(1837,1058466322915647630),(1838,1117024664621293736),(1839,972895727415115923),(1840,711652312129151006),(1841,1032508487927246966222481711130),(1842,8597218685024632193230),(1843,716152614832693382),(1844,1121529912375017644),(1845,3948013107173992423450),(1846,133605428207773),(1847,129207381893308),(1848,1080977172481056822),(1849,11437373171306787553299),(1850,120960306487484),(1851,65288783476248604570755208),(1852,927841589400092687),(1853,1085497266528452713),(1854,134703866249397),(1855,75263159357832243644145800),(1856,614088687900872197106937569428),(1857,119311374590104),(1858,1630361895557537869),(1859,13208386729564038815782),(1860,1058466322848104590),(1861,13208337187767973437495),(1862,224308023345251),(1863,981899631557959818),(1864,1094492921246458006),(1865,136905507012792),(1866,11142315362309506523184),(1867,9150666051479267508390),(1868,133604958503069),(1869,851282596570955932),(1870,9150675064176684785881),(1871,1062942976655351883),(1872,8671005660219421343883),(1873,432),(1874,62871780292669494613074056),(1875,13355924648408021327914),(1876,74961333870937287085711431),(1877,128103306305670),(1879,1094495120471548039),(1880,15089576277628300705802),(1881,990912328102273181),(1882,1117025764334076084),(1883,995413729243398294),(1884,136904030462136),(1885,136903225057464),(1886,1080950781651591198),(1888,109412029908191688335450154),(1889,1035945567341592590),(1892,9187564043226314096808),(1893,576519580135342106),(1894,9150422813659686715424),(1895,981897978128842767),(1896,10588822942266880737311),(1898,1058466323519627465),(1901,1085495067438088337),(1902,1094502817254269129),(1903,1094495120404390089),(1904,1094502817254269082),(1907,11437373169657520111647),(1909,1819518574713471015),(1910,968358042658816138),(1911,118207768879242),(1916,131953811923116),(1917,72543223797119520225738892),(1918,12322888959833724805134),(1920,8744693534779314937998),(1922,8892123369431062618246),(1923,3383424),(1924,8634058125027579117706),(1925,1612345848116297783),(1926,833266548458487961),(1928,114363102445583),(1929,1094495670428459155),(1930,1040445877024596103),(1931,1914089222441812010),(1932,1058466873409659027),(1933,8523413693231168536719),(1934,36573289951140106843250694),(1935,74962330121229603585056975),(1936,1058466322915647623),(1938,1751932692720738310),(1939,1121530463808970936),(1940,129206509478058),(1941,1085496716705767594),(1942,1085496717511073962),(1943,8966135553199758000274),(1944,1751930493697449994),(1945,1085496718316085393),(1946,15052930516600733884422),(1948,9187573047676051587223),(1949,932355633516232839),(1950,1558295504352665629),(1951,3408000),(1952,576493741612089370),(1953,3539072),(1954,132506923532405),(1955,136905506914492),(1956,14314948153214964662301),(1957,4722884447410435317786),(1958,1630427866926506043),(1960,1396182408629731369),(1961,117581244339748101895807014),(1962,109411771653780155100643355),(1963,3911169165217732329512),(1964,1121531013564604623),(1965,1121529913650503862),(1966,13355951674954057474093),(1967,1085497268072161446),(1968,8195009592078595304595239553302568),(1971,222653185146895),(1972,1360119526280503334),(1973,950361788171845811),(1975,26297162157915291007500302),(1978,1414189110893436978),(1979,72845455256526777952116878),(1980,15839207605),(1983,1121529910496002205),(1985,134156593750109),(1986,1094503917570941109),(1987,1085497268072161425),(1988,1085494517279621265),(1989,936862535235256395),(1991,1121523314298642585),(1993,1010267275345448851108805279782),(1994,12765664862997775466522),(1995,109415461452963107158966287),(1996,65288746582760457151651976),(1997,1085494517682217105),(1998,1121528813870096557),(1999,136903963377845),(2000,1049431081818857606),(2001,9187577548526832779416),(2002,1121528812259319953),(2005,1094495670428688586),(2006,136903694655641),(2007,9187573047676253159636),(2009,1058470171474780360),(2010,8560329705972183736487),(2011,995415378242396298),(2012,1085481872895901865),(2013,13825605647),(2014,134700644655253),(2019,11142315349115366932497),(2023,1121528813870317752),(2027,8117346603139205382289),(2028,981886983952621703),(2029,66498483964537087903039633),(2030,321263112565330333312722423503567937839244),(2031,73450582442805770187129014),(2032,55617266144289887205113992),(2033,62870378371646739346210952),(2034,1085494517749383337),(2035,1121529913650028701),(2036,10469253151),(2038,62870046285209169762017416),(2039,66801010567343725257851016),(2040,1121529912375025817),(2041,132506923270320),(2043,1121530463137374361),(2044,103915392925853),(2045,12684951709),(2046,111829881506892948957519927),(2049,1824007880823758854),(2050,5030572426815351926442546225660040),(2052,1292581477406097430),(2053,132505178595344),(2055,12765628834200420605963),(2056,134155184078957),(2057,98967926169768),(2059,837755296490463263),(2060,13208386729564038815799),(2061,129757137436840),(2063,927843788423381007),(2071,465519862336850895076083253388),(2072,136903694672053),(2073,8670987648569691291786),(2076,1085496717980680364),(2077,8671005666816961405067),(2079,66800715464475091397607563),(2081,1117012018358452376),(2082,1058459725174284427),(2084,1040450275608486038),(2085,1058470170803527819),(2087,9150553451042148909206),(2089,8523373161384681005198),(2090,1819516375354712104),(2092,126457193234599),(2098,435805674616520401644369838214),(2099,12322934004626561294350),(2100,10604445729),(2102,9663946777),(2103,1360200347767095334),(2104,8671005660219421368459),(2107,8080642294766793973914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b0a21cc93712ad 0x116646d88df085a 0x123e32f8b9f16f5 0x372c71a826b1d91) (w 0x2844293834484d7 0x17c42f087ef0e46 0x3d0c3c0872d127a 0x14a630390188923)) (q (w 0x3e822eac6c1101d 0x393c1e6462584fa 0x16d44bc47119a6a 0x1ee6216898e8f5f) (w 0x21dc3e1c55b1351 0x10e23fcc8e50276 0x4dc105480f8b2e 0xcc40f3483f8142))) (q (q (w 0x446004806f0222 0x19042a68c6703ed 0x1274212828b20d2 0xeec78a849b118a) (w 0x94c30185d90086 0xd2c43b80a307e6 0x213e60b892e8697 0x179446d83071e5d)) (q (w 0xf3421e843b11be 0x253c679884b15f6 0x21561df88a10146 0xc1c765885911b5) (w 0xd2c2f2884505d2 0xefc450804311be 0x6e242cc3bb118a 0xf2474484e5109e)))) (q (q (q (w 0xdac15d823c909f 0x5bc01d81e3037a 0x4f401b8227021a 0x33442dc42bb9fb2) (w 0x41a42a6811d0fb2 0x1f66450804310ee 0x89c0868fef0575 0x28c3ec813d006e)) (q (w 0x228446288db0326 0x1d644df84fe8577 0x223446d88a10086 0x216442782bb09ff) (w 0xefc05188d910aa 0x23723ecc3bb118a 0x10941a5828b14d2 0x13fc7448d9311be))) (q (q (w 0x28c46c80430372 0x1f6447188c5077e 0x144453041b98776 0x125c2c584bb09ff) (w 0xa2c46e8a69084a 0x18f460b88df0696 0x10c1e483cb0576 0x23141df80a311b2)) (q (w 0x6e41dd87d911c6 0x237c1458a688373 0xf3446e8425087a 0x253c679884b15f6) (w 0x23143ec88e30372 0x2c02180a30776 0x13540c985308373 0x320c22388db084a))))) (q (q (q (q (w 0x149c2bd42bb918a 0x12746e385ef10f2 0x195434886930c0a 0x25a472682d1121a) (w 0x294415d88df0bb6 0x1cb43e88999127a 0x10c47185e70ce6 0x21c1dd88c511b2)) (q (w 0x17ac1df88a110c2 0x152c40788e48577 0x371c43c8d310e52 0x10c57d849d145a) (w 0x371c4048aac8697 0x1a4c51684b308aa 0xd2c212863f0caa 0x29444b482d1121a))) (q (q (w 0x19cc39687471332 0x10c46f85e50516 0x218404383bb118a 0x289a1a5c3bf1142) (w 0x10c22388db1b8e 0x218404383bb118a 0x17ac1a583bf1142 0x193a31ec2bb11b2)) (q (w 0x315c0bd890d1ab2 0x236c4278d9b145a 0x18f457d8dc7144e 0x17ac15d834b003e) (w 0xeec46288d90086 0xefc4508861010e 0x236c0bd8d92803f 0x371c0218a2703f2)))) (q (q (q (w 0x21c02186730e8e 0x23141df88a110c2 0xfcc12986030bc6 0x2c0dc801f11ba) (w 0x371c0a442bb8776 0x109422388db09aa 0x23642f188e30576 0x218404383bb118a)) (q (w 0x94c30183bf1142 0x6e400f88dd07e6 0x371c40441498016 0x2bec46d84191aee) (w 0x26643c484250e9e 0x1cb479f880d0e8e 0x17a414586990ce6 0x180c2ec814911be))) (q (q (w 0x237412983f319a6 0x22844628087003e 0x10c19b83bf0776 0x7e0dc88610016) (w 0x5c20a4c6e50d09 0x23d479f41b98a1a 0x21ac04388ac8577 0x29246828c328697)) (q (w 0xca67d68329064a 0xd4231ec6c11899 0x11a457d43519226 0x1b041a886fd08de) (w 0xca418988250ee6 0x10f46414329800e 0xeec194835886a3 0xf32194c373027a)))))) (q (q (q (q (q (w 0x5d475d86ed0a3e 0x4f412c8b7f1866 0x934129802906e6 0x8e19480230062) (w 0xc60028007003d 0x28920bac3bf20d1 0x2c8466a4259804e 0x158454e843b08d2)) (q (w 0x52c54a8afb1856 0xc60038031190a 0x21e423d85430b6d 0xc424e802302ea) (w 0x12c443c40318086 0x361c2a18c5310c2 0x7c4708c850296 0xc40218007000a))) (q (q (w 0xc401181748063 0x253c5278d5c8047 0xdc05183f112ca 0xc609e8d87041a) (w 0x33a194c36b1fc1 0x253c08681710a2a 0x31b403c82b501aa 0x4341f4856a819f)) (q (w 0x93401d8c550066 0x1d6419480cf047a 0x28c01b8031077e 0x4f4011820d1b8e) (w 0x33e51688988063 0xdae43085cf11c1 0x2a520dcc5130371 0xc40ba46e58296)))) (q (q (q (w 0x1c0463183b88063 0x112c64c864e82eb 0x1ca682c853e8773 0x10fc0398c9900d5) (w 0x2bfa039c09f15b6 0x18ca3c4c3cf010a 0x1ac213ec42104fa 0x82a210ccc70df2)) (q (w 0x251a3ecc19d013a 0x28a43dc4809814a 0x35ea3dcc8d5120e 0xf32407cd850a72) (w 0x393c654485596fe 0xfbc24988fd14c6 0x244c585485982d2 0x21660b48859145a))) (q (q (w 0x1bb247ac565174d 0x1384361853d13ca 0x10f43318298920f 0x2b62331c4b31e56) (w 0x29c00584ef0286 0x6fa49cd0530152 0x314455c81470286 0x331c193495789d6)) (q (w 0x88c3ec4327861a 0x21561f788548fb3 0x14ea4adcb4109c2 0x3dc2a047f38fe6) (w 0x25ce35686b10bee 0x20b217fc2ff1e5d 0x1cba3b1c2d90ec6 0x2934819472f8e2e))))) (q (q (q (q (w 0x15ec5288f96931f 0x16ac75949ab8e5a 0xec4336870293cb 0x166425187a2944b) (w 0x32bc2aa858110f2 0x14aa514c6731312 0x121251ac3d70a96 0x163c21285971b32)) (q (w 0x171c2c54a518b2a 0x6cc39f84250fba 0x6ce528817b03f2 0x243a2e3cb231481) (w 0x48c3b245738ae6 0x149c243476589ae 0x1b82528cb5f094e 0x1552529cdb30c36))) (q (q (w 0x33440fb45559a1e 0x1cfc3e087dd0a56 0x9dc66d4a578e86 0x2ab60c981fc94c7) (w 0xe1a57bc1891119 0x134c3524387884a 0x204c389879d05e2 0x19e432e88171022)) (q (w 0x13c00b82ab04ce 0x3a1c1678aa10806 0x1cb449e8f431362 0x203422e8f3f143e) (w 0xf2440c42f18bb6 0x134e1f788fc88bb 0x30123cec96f1c1d 0x3d32044c08916de)))) (q (q (q (w 0x37dc47148118caa 0x173470d890e9027 0xf5c4d1852f0a92 0x206633987c50f6e) (w 0x25be2e48525057d 0x2a8648785cb0451 0x2b0404b83d9090d 0x17342a285c90606)) (q (w 0x166c3aa4b0b8a92 0x38c4b74b0d8b32 0xf5c6b58b0b0a5e 0x3bf404b881892df) (w 0x1f444b785cd0a4a 0x19ce33987b70f8a 0x386a2b9c57308e9 0x84c244842d136a))) (q (q (w 0x127c2e587550eae 0x262449e85730946 0x135447c872d0fa2 0x2fe2109c3d7099a) (w 0x146408845738222 0x11d2088c19d17f2 0x238a2e5c59b093e 0x1ec565463d8c7a)) (q (w 0xf341f289849033 0xe5c471496f929e 0x26d66c088e2872f 0x2362387c70f03ed) (w 0x1f042dd4b0b89aa 0x22640b44b2d8ece 0x1ad447148999216 0x1b2636488e28d6b))))))) (q (q (q (q (q (q (w 0x18c41e48413019d 0x1a4c5e38c688827 0x242e17583888c63 0x132c2ec869d0d69) (w 0x2dbe7da85fc8d3b 0xe2a4c5cdab1315 0x398a5c3c3a505de 0x25fc4714b9f8b2e)) (q (w 0x2ab604c8aac92ff 0x1cf2602c1691641 0x30ac681473d9856 0x319e2168488989b) (w 0x5e2640cc8111c5 0x9ee13e863304f6 0x18ce02180991455 0x2e5a0a4c0430291))) (q (q (w 0x14c2515c2b7056a 0x1d92644c191085e 0x1f4c4704765831a 0x2dd65ba84848fa7) (w 0x274a64cc0991926 0x10c4ec82f5058e 0x271e4e388e293a7 0x156c65f8a4b0b01)) (q (w 0x39844584a4b8086 0x13ae27588e2995f 0x238a189c6990625 0x1b144714305860a) (w 0x1abe35788e28d8b 0x238a356c6ad11c5 0x178c47146b18d62 0x1b4634c86d08bc7)))) (q (q (q (w 0x17a24b5c96b11c5 0x1aac47145e98d32 0x1a9e35388e28d57 0x13e2188c6990621) (w 0x10c0fb44f98d32 0x7ee02181fa83ef 0x238a360c6c111c5 0x10c36e46c78d8e)) (q (w 0x1b7e02186de8dbb 0x238a36cc0430db1 0x139447144e189c2 0x13a627488e289cb) (w 0x13ea27bc69909ed 0x13c447144fb8d32 0x13be27788e289e3 0x1a0a354c6a911c5))) (q (q (w 0x10c33f46838086 0xd5e02183568cff 0xc3a23ac04308e9 0x1b0c471430f8d32) (w 0xc2e18588e28d87 0x1a12184c30911c5 0x10c2bd46858086 0x29fe53f88e28af7)) (q (w 0x179a52ec69914b9 0x10c56845e78d32 0x1606021858095a3 0x238a2ebc0430bad) (w 0x10c3224b219642 0x16e602185b88c8b 0x1f6a592cb2511c5 0x1a645c947db8086))))) (q (q (q (q (w 0x2ec634c8bb09727 0x238a5e9cbd311c5 0x10c78349219242 0x19460218650997f) (w 0x238a5d2c0431749 0x10c32d415182a2 0x1cb6021872c8cb7 0x2f4255fc043157d)) (q (w 0x10c4054bd18086 0x210e42188e29017 0x238a422c84511c5 0x10c40f426384c6) (w 0x308661088e2903f 0x2eca5e7cbcf11c5 0x1a6460a4bb38d32 0x319663288e2982b))) (q (q (w 0x3032604c6991811 0x10c6204c0d8d32 0x31d663a88e29883 0x2eba429c04310a5) (w 0x1a646704baf8d32 0x334e68e88e2998f 0x238a66dcd3111c5 0x1a645b84ce199fe)) (q (w 0x33ce69a88e296e3 0x238a359c6b311c5 0x360c4714c37986e 0x21e6021887899ff) (w 0x238a681cd4b11c5 0x10c6674d059b92 0x29b634c8a6c999f 0x2222687c6991be1)))) (q (q (q (w 0x10c49948898086 0x24d602189349267 0x238a68ece2911c5 0x3abc47149c5938a) (w 0x34c670988e29a47 0x238a1a9c35311c5 0x10c2a84bd797ae 0x34d634c8eb48aa3)) (q (w 0x238a676c69919d9 0x31ac4714d4b9d26 0x35666bd88e298d7 0x3d0262fcc5f11c5) (w 0x3b844714d5d8086 0x35ee76f88e29aef 0x238a6c0cd8d11c5 0x10c4c64c039806))) (q (q (w 0x360e76e88e2931b 0x238a4f7c04313dd 0x1dcc4714d879e8e 0x36367bf88e28ee7) (w 0x238a6cccf8511c5 0x3cbc4714b15962a 0x36a67ad88e29b3f 0x8c24fcc04313f1)) (q (w 0x349447142318086 0x36ae78988e29a4b 0x2ac2534c04314d1 0x10c4d74ab18086) (w 0x171602185c4935f 0x2bca578c04315e1 0x10c4414af38086 0x2c160218b049107)))))) (q (q (q (q (q (w 0x185a183c30711c5 0x21bc47146178086 0x2ba60218ae890df 0x3c7a597c043165d) (w 0x1a645234db18d32 0x2b1656288e2948f 0x2842316c62d11c5 0x1a645a34a118086)) (q (w 0xe0218002968f 0x238a43ec87d11c5 0x1eac4714c5d98ba 0x22be34c88ae8f57) (w 0x1f7a3a4c0430e91 0x1a645c047df8086 0x1dc634c87709703 0x2402385c6990e15))) (q (q (w 0x21d447149018d32 0x5a60b488e290eb 0x238a3b4c0430ed1 0x29944714dc79fbe) (w 0x37267d588e294cb 0x238a6f8cfe711c5 0x10c10e4be797ce 0x2b9657288e2843b)) (q (w 0x3d2a3b6c0430ed9 0x10c1ed4df78086 0x161e34c858687b7 0x238a6fccfaf11c5) (w 0x27444714b1f963e 0x380e79c88e293a3 0x238a639cc7311c5 0x10c4ec4825904a)))) (q (q (q (w 0x37ee6fd88e293b3 0x2f324d1c0431345 0x10c4064bcd8086 0x1bbe37788e2901b) (w 0x16723c6c0430f19 0x1a644bd459d8086 0x1fa602187e892f7 0x2c425cac0431729)) (q (w 0x10c72b4b118086 0x2d9e5b388e29c27 0x13ca5a6c6991699 0x1a6458e44f38d32) (w 0x335634c8cd4963b 0x1c9a628cc5111c5 0x2e8447147278086 0x2d8634c8b609743))) (q (q (w 0x238a5a4c6991691 0x1a646c94cb19962 0x344e0218d129b27 0x228a49bc93711c5) (w 0x39a447148a38086 0x386673688e29c2b 0x3b2a678ccf111c5 0x10c5134e258086)) (q (w 0x389e72188e2944f 0x238a70fce1f11c5 0x335c4714bf397e6 0x1036021840c99af) (w 0x238a708c0431c21 0x2494471485990b2 0x38a674c88e2924b 0x238a6b6cd6d11c5))))) (q (q (q (q (w 0xbfc47145d58baa 0x38f60218e4885ff 0x238a5decbbd11c5 0x1c44471497392e6) (w 0x24e649c88e28e23 0x238a056c0ad11c5 0x2bc47144218842 0x1a6402182ba815f)) (q (w 0x28a60218a288577 0x238a407c80f11c5 0x10e4471495b92b6 0x241e48388e28873) (w 0x238a553caa711c5 0x1a6407f4e439d22 0x255e4ab88e281ff 0x3a72427c84f11c5))) (q (q (w 0x6ac47146998d32 0x26ae02189aa8357 0x6ca213c42711c5 0x10c24841b38086) (w 0x295e0218a568923 0xbc2720c0431c81 0x10c3ce42f18086 0x19ce02186728f3b)) (q (w 0x172a109c0430425 0x226447140438086 0x226668688e28b97 0x238a602cc0511c5) (w 0x37344714d0d9fe2 0x27b611389ec91c7 0x15bc299841f0065 0x22ec67e4033a09e)))) (q (q (q (w 0x37362658b788adf 0x2822724c4a90405 0x235a0d6c1ad09da 0x12741ab4a099c92) (w 0x1c043358e7c9c93 0x176c78b4e4f8e06 0x152c47d4e578e5a 0x2d9c2f28b149cc3)) (q (w 0x22b449d86829cc7 0x39b640e86829cd3 0xbbc7ba83210e4d 0x79a73ecea30e56) (w 0x226a748cd410386 0x181c743489b9e7a 0xdb611c836c9d27 0x22ca50ac0851429))) (q (q (w 0x3a6646788cd2032 0x13ca338c6711575 0x22d274ec8b505ea 0x3ab646e88df2032) (w 0x3abe46b88bb0f39 0x3892759c2f50bad 0x1adc3284eb585ea 0x2540fe4ebf8d62)) (q (w 0x3b162cb85809d87 0x3022763c3c72085 0x11046044a17942e 0x169c6044ecb8796) (w 0x33d2769c3cb0882 0x5b406a4ed7891a 0x3b763ee81f69db3 0x17062e0854d0e7e)))))))) (q (q (q (q (q (q (q (w 0x14aa76fca990015 0x1474546492d925a 0x391477c451d8796 0x1ac2770c0d301aa) (w 0xcac1bd4ee381f6 0x3ba617486b09dcb 0x2392778c0850af5 0x3bce09785810a96)) (q (w 0x236416e8a6b1752 0x1b1c42c8631145a 0x1be636086f90b2e 0x24dc69882b51645) (w 0x1a3a77ac66d1647 0x21826c1cd831af6 0x152c41d88d70952 0x3bca41dc68f0c0a))) (q (q (w 0x2f1c2d5859705ba 0x360c4db866d11b2 0x381a6c1c66d136e 0x249c4724ef7893a) (w 0x7fc0b98c9b11e2 0x3ef43d288a1040a 0x318c35b859102f6 0x127411b823b06f6)) (q (w 0x15ac46c84c7025e 0x28b47228d711b92 0xad45e383371c6e 0x19b41318d830e06) (w 0x19b45918ea312a6 0x80c24e8dda83ff 0xb4404589ae924f 0x165c49389b68117)))) (q (q (q (w 0x12fc63049278cda 0x2c8c09789269647 0x16ac33689b70c4e 0x318624e8202924f) (w 0x2ba4351817b0b25 0x38dc23288c505ea 0x2e2432d837f0d6e 0x19b438183a30c4e)) (q (w 0x249c63181ff144a 0x249c38182b50d22 0x27bc46f45938cda 0x27541d1869185ea) (w 0xec446281ff0b26 0x249e0ff859313aa 0x35840bd8ae91189 0x249c2e383cd0a22))) (q (q (w 0xe8c1d882b5178e 0x7fc2c98b8113aa 0x232432841ff8cda 0x164e2eb82f511aa) (w 0x27545c983b71941 0x1c9a2e3c3c90cda 0x164c464852505ea 0x149646c88e50ca2)) (q (w 0x127463185971c0d 0x4bc47282dd0d26 0x1adc46c866d1576 0x14960ff85c70a4a) (w 0x34d22c9c3b713a9 0x14942e3c23b0762 0x152c36e45258cda 0x26ba464c65b123e))))) (q (q (q (q (w 0x232446c4927810a 0x239433686ff0d6e 0xb7433686309193 0x3dc28e8a8a944b) (w 0x1bf428784210d62 0x4bc6a78e450d8e 0x23241d883b706f6 0x8dc11d83370a4a)) (q (w 0x3622210c20d0cda 0x391409d820d1246 0x1d646a784bd1516 0xdec1db866d025e) (w 0xdee19b82370476 0x36ec5e282090931 0x28b45448de10d1e 0x5a442c86c705ba))) (q (q (w 0x275438186ff0c62 0x10841bd84bd8cda 0x193c2f2442183fe 0x18c7af89d51b3e) (w 0x79c1058ba900c2 0xef40ce8075061a 0x4ba292c66d0476 0x2c12a8525144a)) (q (w 0x8340ff84bd046e 0x10b44444525866e 0x236c46f888d137e 0x235c14f82c100f2) (w 0x19b416e877d1fe6 0xef4462800903fe 0x27c454681e49193 0x232409781030336)))) (q (q (q (w 0x8342108a7906b6 0x235c2548e069193 0x131c2cb8ba91ca6 0x2364430812f11ca) (w 0x7024f8c1ff097a 0x28401b8c6d077a 0x144f882dd107e 0x29e40ff88c90a4a)) (q (w 0x31a2292c421041a 0x1c406980d9007e 0x1c633682dd013a 0x2e405e83b907b5) (w 0x381c46b89b1093a 0x3d7c46e89a31d46 0x79c2a585971752 0x23941de819d00ea))) (q (q (w 0x9540388861025e 0x45409b81310016 0x29e433682370a4a 0x10840ff84bd11b2) (w 0x2032292c337041a 0x1d5c76b842d0bbe 0x1c6c46f82811346 0x152c7f982c111ae)) (q (w 0x1df4095836306be 0x239446d807905ba 0xa843ac8de11142 0x7fc25e88d90cda) (w 0x3bda150c5250842 0x19b44728d4f137e 0xdec46c83b703fe 0x19cc10942a18542)))))) (q (q (q (q (q (w 0x236c44688dd1e7a 0x1ed460288d90427 0x235c4e189cb0e5a 0x27dc4f7807e86f7) (w 0xdec2f382f515d2 0x1df4751872b118a 0xe8c0ff866d025e 0xec415a83b71f3a)) (q (w 0x248c0b5407f8542 0x235c650821311b2 0xa7c160807d0e06 0x83403883bd118a) (w 0x272c39687b50eb2 0x1df471a8a8b1386 0x1fc09782dd1fe6 0x1c633681ff0542))) (q (q (w 0x131a03ec6271645 0x1f6336807d1752 0x84e0f3817b1c49 0x1a5c15d8c0d11b1) (w 0x189c6988e351fe6 0x2ecc585429f8d6e 0xa7c04588dd0e4e 0x30cc2db86ff0d6e)) (q (w 0x218446d85af1752 0x231417a906d10ee 0x1c403e8de1077a 0x19b403f8d3103fe) (w 0xadc71a408b8542 0x1adc46f8e9d0426 0xbd404587071896 0x19b46988337118a)))) (q (q (q (w 0x1c403e8de1077a 0x1c610682a100fe 0x2ea203ec2371d91 0x80a03fc4c70f16) (w 0x1c403f849d0b2e 0x2f145da407f898e 0x84e03f85928117 0x172a14fc087135d)) (q (w 0x150c46c816907ca 0x80c2c08b95093a 0x32fc3ee8e291526 0x19b410987030b2e) (w 0x1fc0ff8071076e 0x29aa03fc07f11ca 0x165c7148a9318c2 0x1fc1db866d0e06))) (q (q (w 0x218203fc21300e2 0x3c2c46e42a19412 0xade302865b107a 0x271c1508a2d0d1e) (w 0x24f439642a18bb2 0x28e2160c5f10577 0x3fcc16e90130542 0x1c411b823b00fe)) (q (w 0x84c38185971c52 0x23ea03fc66d076e 0x400c11a42139136 0x2884132824511b6) (w 0x276a150c28b0596 0xdee26d8b7b08f6 0x108623d83bd15a5 0x10842db89130d1d))))) (q (q (q (q (w 0x1c0c2cb8ead0c0a 0xdec46d88c50762 0x1fc038866d066e 0x7fc32d883d0bce) (w 0x19b42e388c486f7 0x1adc74e437b86f6 0xa041d18a390dfe 0x236c0c489d915d2)) (q (w 0x179c0ff866d066e 0x62603f888d06f6 0x275435b8bbb00f9 0x236a1bdc66d0dfe) (w 0xe8c3fb842195ee 0x1fc19b82f506f6 0xdfc751872b0312 0x1c0a1bdc1ff0cb6))) (q (q (w 0x3e742f487af1942 0x1f6336807d0c36 0x1f42e3837b1189 0x7fc33683370312) (w 0x3184349407d80fe 0x19b449b81898b2e 0x7fc4df820286f7 0x1a4c24e807f00e2)) (q (w 0x20ec3dc44bd8cda 0x1be41c088d711b6 0x39642cb82dd00e2 0x11b4544885911b2) (w 0x16c403e8ca11a62 0x1c0c0ff86ff0a36 0x1fc33684bd056a 0x12f603f81ff0842)))) (q (q (q (w 0x2164292cef311b1 0xb746348a890b27 0xec438186311942 0x7fc33688c5137e) (w 0x12f625e807d00fe 0x12f469882b506f5 0xdee03e80710cda 0x19b437e82b50311)) (q (w 0x1c41bd86b718e2 0x6263ee835680e3 0x165c64b81690a49 0x16c4236869305ba) (w 0x7fc65086ff0a36 0xe8c698807f0e06 0x164c03e866d00e2 0x11b434982dd0b2e))) (q (q (w 0x7fc37f851b0b62 0xe8c698807f0e06 0x1c603e866d00e2 0x3b5a03ec4ad08e9) (w 0x4e446c8543022a 0x3de444c8d1b1cee 0x1fe1da803f041a 0xdee46b8abf11bd)) (q (w 0x132c26a83050d61 0x1fc32f86f506f6 0x23642d588db0b2e 0x37845d4803f1aa2) (w 0x1fe2d79069041a 0x1c5420980c50d29 0xcb44ff80f503c2 0x115411e8e7f1a02))))))) (q (q (q (q (q (q (w 0x1c32f866d0df6 0x16b472285ab0012 0x16bc01f8d510206 0x3a02182cba90c56) (w 0x1a3c59b82dd01da 0x18ac1828f870efa 0x37847228ba9041a 0x1fc83481030b5a)) (q (w 0xb7403c80dc80ff 0x8f416f8fb881db 0x391401f807f01da 0x8346f090691752) (w 0x116203fc7590b5a 0x9c46b8a670ac6 0x1bc042800b0146 0x332c6f180db03ba))) (q (q (w 0x16ac03f820d1f12 0x3784834803f0eb2 0x1e8c4a0872083bb 0x1f140c68191099a) (w 0x39ac1bd849f0f6e 0x235c703842d11f2 0x158c68088df11b2 0xff483485431802)) (q (w 0xdee12388dc860b 0x1e040ab834507d6 0x1a242118ea3005e 0x22d41ad8f79022a) (w 0xc147cc817902e2 0x8f40858e7f11ca 0x16bc2cb81dd05be 0x3b403f85ab11b6)))) (q (q (q (w 0x1d646f09069007e 0x37841e68e45041a 0x22843ac85af0b5a 0x91c5fb88a880ff) (w 0x152c38641dd847e 0x146ce8d84860b 0x10462088d9487fb 0x25a2209c9d31c25)) (q (w 0x57c76b40b98172 0x3a8a0afc34311b6 0x8b40af84238f02 0x231442688d9066e) (w 0x57e83485ab10ee 0x57e0af83bd20d1 0x2afc3528ad711bd 0x3edc5098ab50996))) (q (q (w 0xdfc46b88db0b2e 0x107c29d44598cb6 0x13e425ec0d51596 0x1164004809d00de) (w 0xefc60688b505ea 0x41b41de88c512de 0x8348348877079a 0x57c2d785ab0b5a)) (q (w 0x844448415f9516 0x90416b82cc88b3 0x14960f98f310e36 0xc741d482a90595) (w 0x3bac3504593870a 0xe244f782830bba 0x1c7c3f687930b26 0x7c40c58247048a))))) (q (q (q (q (w 0x104c2eb8347031e 0x1cac3c089b105ea 0x164e32d837f1d46 0xc846da8dbd0d41) (w 0x1c7c29287ed063a 0x2ba44ec82830512 0x49c09081ef1c4a 0x26c43c0837f0b26)) (q (w 0x164e17a8ea30cb6 0x76a2e3c245068d 0x3dc6c045cba012 0x3de67f89b510ea) (w 0x3ba2313c49d0b71 0x1ed4396462b8d6e 0x98c04583cc8c63 0x19ce2f18be30cbe))) (q (q (w 0x214234bc4070dcd 0x1b9e586879709aa 0x344a37ac7131619 0x65c4ec46f982f6) (w 0xc3e192830e8df7 0x5bc0bb810f0ad5 0x5be2118346821f 0x1c9a2b5c9cb1385)) (q (w 0xa9c148477d89aa 0xa7e16c829e8f17 0x14b23d7cd471bc1 0x2294458854b091a) (w 0x253c63b448d8872 0x11744a885ec8f73 0x27c4a7849488bb 0x20ee24e86828fef)))) (q (q (q (w 0x22840a081150195 0x236c30b888c8197 0x32e065849a8c2f 0x2d543e5c1930f95) (w 0x11241dd886510be 0x15ea41fc4250016 0x132c41f885f810e 0x2d84561895a907f)) (q (w 0x32c6f0883e9123 0x3e44508535190a 0x1f2c48c483f822a 0x29823e5c8db118a) (w 0x253c25d85110a1e 0x10fc41f809f0932 0x15ea065c0cb0896 0x32c005483f9e22))) (q (q (w 0x32e07c8535190a 0x17a456184e50799 0x180c519825916fe 0x3e400f4899804e) (w 0x1ebc24d489b8196 0x78a452c0050892 0x1ebc6f0806f1546 0x23263ac820d000a)) (q (w 0x23ee02e806703c5 0x37f427a85131191 0x14c446d48a5914a 0x45421287ca9193) (w 0xeec45088a50996 0x1f2e07c80cb1136 0x321c0c1c18316a9 0x229408a83bb0f96)))))) (q (q (q (q (q (w 0x3e445080cb1136 0x24667248bca8f97 0x24643f38b650935 0x112467285910b2e) (w 0x25060d38dc09233 0x228445281151231 0x226c3e580cb01f2 0x1bce37988f88197)) (q (w 0x23623e5c2271889 0x4541e784cb0de6 0x32e065889b8a72 0x2174433901910d1) (w 0x11ec2db84c8914b 0x2dfc0588c3304b2 0x32c0ab802f004e 0x132607c84f70792))) (q (q (w 0xf2426484bb1709 0x160c12c8a3309ee 0xbc0138b7f0936 0x10e406580f902ae) (w 0x160c5bf80b11866 0x55c013802f0936 0x2392058c0cb01f2 0x246646c84c99c82)) (q (w 0x55c12c849d1bc2 0x2c605880cb01f2 0x2c425d84ff129d 0x160c12c8b7f1466) (w 0x55c013802f0936 0x2982058c0cb01f2 0xb6456644ff8976 0x123608a848c92a3)))) (q (q (q (w 0x166c0c8818d162d 0x1f4429683030a62 0x3408a88f90f8a 0xbc24d8425091a) (w 0x32c0ab88d9004e 0x34dc6fe84fb0996 0x1bf2006c0f90162 0x3446d448d8caa)) (q (w 0x31dc005400d8162 0x14e407c894f18a6 0x2542058c00d09c2 0x219447b8a0b042e) (w 0x39b447f4865914e 0x15f60ed857d0e8a 0x22d410b89af10cd 0x1db22bec0850afa))) (q (q (w 0x22b445882470c0e 0x2142be889d1152 0x193c24e8655121a 0x112c22e80610926) (w 0x36122bec4e10016 0x4542be48a78bc6 0x4fc45380b101f2 0x15f6065800d0a72)) (q (w 0x11bc1e6841913a1 0x277448d844b0c9e 0x14d42be84e10156 0x3409f80b10a72) (w 0x229e225800a8afb 0x3e409f857d0936 0x21922bec00d0a72 0x21c442b898b0e92))))) (q (q (q (q (w 0x9fc6ff823c90cb 0x219460182e506fa 0x1f2437f4871872e 0x190c172837d04fe) (w 0x274443888650d4e 0x204c01080b1022a 0x1064516849b005a 0x14e40138b7f079a)) (q (w 0x15f40a6894509c2 0x3429a80f90196 0x25145208a028043 0x3e45a480cb029a) (w 0x14e40108bb10a1e 0x2772058c00d0a6a 0x2c409f8a411406 0x2ec428780f91692))) (q (q (w 0x3429a85390042 0x3407c8eec8163 0x365c32186fc85cb 0x142c450437d9536) (w 0x21e42858cae8afb 0x127425d849b06fa 0xb940a68d5f004e 0x143c07c8b490196)) (q (w 0x14d429c80211762 0x8669080b1001a 0x340108eed20d1 0x14e4058904501f2) (w 0x3af47344021801a 0x1f844a9881d03b6 0x16ac6ab83570fce 0x164432785970caa)))) (q (q (q (w 0x214223805f00c2 0x2c557849d1466 0x2abc01385ed129e 0x8426f8a33088e) (w 0x3429c80f9022a 0x3e4013800a8043 0x3429c849b0163 0x22c43028a0c85cb)) (q (w 0x28dc0a485db048e 0x22b449d8ebd1152 0xdf644e88ab10b6 0x181449a8d6910d9) (w 0x21a445285db1d26 0x91c32d883d053e 0xd2c10b81da8a17 0x266c285434b90d6))) (q (q (w 0x142e7518781048e 0x85e433821710bd 0x22d23f0cab70af5 0xdf41a582170a16) (w 0x32fc47c881b0e8e 0xb9400287f71b42 0x32c26581150bda 0x17a426f85390a6a)) (q (w 0xb96010800d09d6 0x4fc28588570fc1 0x45400582170696 0x1d1c29a80f90996) (w 0x11246908d9711f2 0x32c01085e905ca 0x2a10bc00d09d6 0x3e410b8a2d04b2))))))))) (q (q (q (q (q (q (q (q (w 0x34172844909be 0x253c0588498842f 0x112426f8539042e 0x2982058c00d05ca) (w 0x27ac52f89350d6e 0x2c400588a9004e 0x11241e68d211b2e 0x17a417285830876)) (q (w 0x3e426584eb09be 0x1cb2058c021001a 0x23ec3ac42179332 0x1f2c1fd42e5841a) (w 0x15c24d434b96aa 0xfee0f188fb06fb 0x7f415f89d31c11 0x22d41fd888b08b2))) (q (q (w 0x2a8a15fc34b041a 0x1d1c3e882bf00be 0x454002814d11f2 0x144c07c88a10996) (w 0x14d429c8bb10a1e 0xafe065800d0162 0xd2e22a8afd0015 0x2ec41e580f9057e)) (q (w 0x3405885350a72 0x3e41a542bf8042 0x14d429c8bb10796 0xd2e010800d0162) (w 0x21c530900b1261 0xafc1a58b530af6 0x2d241e585130a1e 0x14d407c81151762)))) (q (q (q (w 0x8400680b10a72 0x1e1c17e42bf9142 0x11c55b80870126 0xecc0f4434b8702) (w 0x2141a58a8100ba 0x3a8c40f857b0f02 0x4540d287cb034a 0x140a6800d1142)) (q (w 0x7a615f80f90196 0x207c2bd87810695 0x1a2c0bc434b9d46 0x144ad88910836) (w 0x21430b417991fa 0x23f424e822b02f2 0x4540f487b90696 0x138445080b10a6a))) (q (q (w 0x5340068539057e 0x5e607c80cb000a 0x343412a8e5d0c01 0x1ee411c834b11fa) (w 0x138422e80050226 0x1d4040837c8227 0x1d60d283b303ce 0x44c03a894f1d49)) (q (w 0x4540bc816502ce 0x138445085390a6a 0x140a6800d057e 0x2a7203ac0f90196) (w 0x1fdc03782271bce 0xe82040c94f013e 0x2a041fe80690d56 0x126423683b30696))))) (q (q (q (q (w 0x20477881a509c2 0x11b4249408189c2 0x1d404085b1087e 0x138445080b1022a) (w 0x5340068539057e 0x1d607c80cb000a 0x60a040c115107d 0x1d404084e1129e)) (q (w 0xafc45080b1022a 0x378203ac00d0a72 0x3415f84e1129e 0x379c1e6407580ea) (w 0x27c3fb843f00ba 0x14e403a8bca80bb 0x253c02e4075801a 0x2c09f885680bb))) (q (q (w 0x44e2cb84388197 0x32c2bd80851e11 0x2c429c80f9022a 0x3403a88a10042) (w 0x228429c80808043 0xafc2708021129e 0x14e424c4075801a 0xafc2708021129e)) (q (w 0x9c3d7400d801a 0x3603a80f9001a 0x32010c7bd1db9 0x160c6fe4027877e) (w 0x8624e802080eb 0x54c47882590a5a 0x3e4265811511b2 0x16dc3fc4081804e)))) (q (q (q (w 0x14d429c8499093a 0x3407c847b1382 0x55401082588163 0x2c446c81530a9a) (w 0x3e42658877116a 0x51c68f4021804e 0x2d3470140b1801a 0xd141ad8c9b01f2)) (q (w 0x1dec45a837b022a 0x32e01385e50cb6 0x9541368de90ff1 0x36842f486a712b6) (w 0x32c2698891093a 0x29c29a8147004e 0x1124225800d0162 0x226469f40b18162))) (q (q (w 0xbc00680a9005a 0x3e401381531b8a 0x2a6c27b40cb8162 0x1d40408d270872) (w 0x54c017800d0152 0x2c401080cb01f2 0x10ec27a4021804e 0x10e404040cb8796)) (q (w 0x842238d2709f6 0x54c03a80a9005e 0x9c00680f90162 0xbe10988d48043) (w 0x8409b80f9114d 0x152c0174081801a 0x23e43e287d10a5a 0xef410088fb0872)))))) (q (q (q (q (q (w 0x13ec27a84550a26 0x236426581151696 0x8409d80cb00ea 0x36dc04080f9001a) (w 0x3407c8021026e 0x8141048d9a8043 0x82424d402f801a 0x8600680211136)) (q (w 0x552040c3cf0de5 0x236443b88f90f8a 0x132c68f8147026e 0x2c601388b5001a) (w 0x25bc54e851311f5 0x2dfc5848a8b0972 0x371429c849b0932 0x29c010820d004e))) (q (q (w 0x4ba013c00d0162 0x126c22588fb09fe 0x144404080a7041a 0x13d46fe83cb0a26) (w 0x2c407c84cb022a 0x34013813b11b2 0x112401740218042 0x840408498805f)) (q (w 0x9c09d88d9005e 0x132c08a80b1014e 0x157c4a4400d801a 0x13e40b440218a6e) (w 0x1dc81f81e6804f 0x1de314897c805f 0x9a040c4230689 0xdda058c3cb0b52)))) (q (q (q (w 0xe947a440cb984e 0x61c0c289ef0e26 0x9041228eb505ea 0x14b4265897e81f3) (w 0x23e42eb87c505d2 0x10240b1411f823e 0x121a0a6c45f02c2 0x150c089415396ea)) (q (w 0x5e62998dd682cb 0x2fc0fc81cd00d9 0x1cc447c87350e8e 0x1a0c32c86570f46) (w 0x1b616c840d0a0a 0x64071872f0069 0xb340ed81f90182 0x26c44a9873702ba))) (q (q (w 0x173c1ab806d1046 0x2fa01ac1af05b2 0x245c024876b0e6a 0xd416c828d12e2) (w 0x348244049810a 0x2fe615806d9682 0x68c0f240c19966 0x309c38840e3982e)) (q (w 0x4ac379415d8bc6 0x61e12888128307 0x178c0368cdb139d 0x290c76a8ce0835f) (w 0x2e120e6c4eb088e 0x404c34041e98b46 0x178c5718d991472 0x10e460e8c2a8403))))) (q (q (q (q (w 0xc2400542058d82 0x6440fc4209908a 0x45c7584213811e 0x15ec0c68bb8822f) (w 0x28a4109811703a6 0x254c450887720d2 0x1adc60f41179d46 0x95639385d71dae)) (q (w 0x96631a89951019 0x2de426583070d69 0x228443d81930ad6 0x18d42f2857108f6) (w 0xefc216828b04b2 0xc1e7228692857f 0x127473d434b86a6 0xd2c46c87e91d16))) (q (q (w 0xe8c0b487028697 0xb5c3f4890b11b2 0xe041a588e10cf6 0x384431a85e50ae2) (w 0x1da404b847b1f76 0x196c41e8ea30e56 0xb443c682ab0caa 0xafc45a824713f6)) (q (w 0x10b4145825911ba 0x22344df8888857f 0xf321a5c42d0ae2 0x138c082435389be) (w 0xd5e2ad8580820b 0xdde3168a3b1a95 0xf3c1f787db11b1 0x5160a28d6e86f7)))) (q (q (q (w 0x178c5538adf0e21 0xf343888bc286fb 0x1c0c1c989f687f7 0x9c1cb8cd30cbe) (w 0x15041cd825309d6 0x33cc38890531026 0x2ff41fa8dbf1ada 0xff62f18005000e)) (q (w 0x1e0c1e384db1ca1 0x30140058cd710fa 0x19945e7843d088a 0x178c5e9837d07f6) (w 0x138429e437d87fa 0x25c048871287f7 0x10261118cf8812f 0x1036114849d1f15))) (q (q (w 0xc8618c83210ef9 0x12c0c680171705 0x15ec40f86f30a92 0x2e4220dc4d51dae) (w 0x1adc3574423891e 0x20ac3cc444585d2 0x263418185310096 0x13542a785471582)) (q (w 0x11762a5870e88b3 0x2c320fbc54d03ed 0x1d1c25182131e62 0x123e47c88790b02) (w 0x2f52211c4231919 0x11b403944d39b76 0x32b226dc1690b62 0xfd440944f5929e))))))) (q (q (q (q (q (q (w 0x337a016c3fd005a 0x18c464943fd87de 0x13fe36583cc89f7 0x142e44b82111159) (w 0x30ac29bc4411485 0x15ae278897e8a73 0x2aba2d8c12b0af5 0x25a22e7ce890f12)) (q (w 0x3ada10bc905042e 0x139c1e64617826a 0x18a660b858f1d96 0x18b611280a50415) (w 0x18c647c87b702a5 0x2eb233dc14306f9 0x1a2e6d086818996 0x2ea2387ca670799))) (q (q (w 0x13bc6b3472f807e 0x230447f80808e63 0x194431585d68103 0x9e0138dfc8c57) (w 0x170239ac23b1455 0x8442ce4215842a 0x228404380348423 0x127401ac86111be)) (q (w 0x11c69284971052 0x238402f80650892 0xefc27281a70eb2 0x125a2cec4eb16e6) (w 0x112402f859d145a 0xf4c446459d89ca 0x11246e043d3918a 0x10761dd841c8b83)))) (q (q (q (w 0x107439bc4491b35 0x245220ec3bf0b82 0x290c20e805f0892 0x1676224841d0b3a) (w 0xf9424c84170a75 0x23822e0cd0f136e 0x1274516894f006a 0x162c26f875915b6)) (q (w 0x2a042f3898f0b82 0xefc2ce8449008e 0x107402f81a70776 0x43c4438878806b) (w 0x86c3ac8f050456 0x17e44c78a610f2a 0xc94818832b06b2 0x1bf438081750472))) (q (q (w 0x2c740d383bf000a 0x14441e48a1711b2 0x345b9849b1812 0x16741dd80350b16) (w 0x127420e805f0892 0x26da01ac41d15b6 0x107402f8035122a 0x2ba445a40358892)) (q (w 0x2fbc3d2410f918a 0x2b740b941758256 0x86e28685130372 0xcae460882d10b9) (w 0x29c00480050f5d 0x25b463f441d8e6e 0x1cdc224800d0926 0x11242ca84df20ee))))) (q (q (q (q (w 0x22fc25880488a23 0x1f7a024c85d1182 0x274464a8873110e 0x35546e88dd7082a) (w 0x140ab88d9083a 0x364c39b80a7006a 0x165428785110012 0x11242c885ab136e)) (q (w 0x22a4123876282af 0x105644e88ad10b6 0x105402480850b61 0x8ac0ab85ed0dde) (w 0x29c04f80850b56 0xd446c841d0e6e 0x165c28880091b26 0x11242ca85910a1e))) (q (q (w 0x55e32f84148093 0x230c4dc8dd91729 0x173c1e78dd10dd2 0x55c46c8a2d0bda) (w 0x2934353847318fa 0x124030864f1a4a 0x132c2c885970a1e 0x14440048d930b2a)) (q (w 0x21404f80a7083a 0x1422480350e6e 0x127439f81888457 0x1a0a0c4c5cf1946) (w 0xcac25882d90fc6 0x8ac0c4885d1182 0x34940ab865511b2 0x165c02480610c9e)))) (q (q (q (w 0x364c2ca84cb0b22 0x29c20e85110012 0xd439b8085013e 0x168c6e440498892) (w 0x193c75085e718ae 0x17c0328449149a 0x356c51641578092 0x1448a84970e2a)) (q (w 0x8ae024805f0892 0x1d1c0958ab703f1 0x179407b8b728657 0xd402481b702ae) (w 0x1eb432b8434882b 0x22cc3908e4d101a 0x385c45f88c114b6 0x270c52c812b0246))) (q (q (w 0xe8c2e08702883b 0x22cc726838d0caa 0x5ec70b88bf14b6 0x2964751872b00be) (w 0xd402481b71386 0x3cd4499438d82ae 0x3a6412387210c12 0x10d675a88d1119a)) (q (w 0x23641c6812111be 0x20f40fc8013083a 0x23e432d881f0e8e 0x11c2b8847b082a) (w 0x6dc0ab822b02f6 0x13721c6c0350092 0xbac3dd83dd0026 0x1f1416b88d90e36)))))) (q (q (q (q (q (w 0x3dc18c82f30552 0x38f447c876913f6 0xa2c1238eb51016 0x22ac454889f115a) (w 0x10762f28571113a 0x4ac26ec413202d 0x10741c688b511b2 0x6c4023803502f6)) (q (w 0x55c20a81a70456 0xd1a288c049036e 0x91c21a859d85ee 0x384c46688cf0126) (w 0x20f475187810826 0x2e1c29245a38cb6 0xf6c467889505aa 0x48409381f3086a))) (q (q (w 0x20f428885230b46 0x3a8c32d89b10e56 0xe3445a850b082a 0x11ec0ab822b083a) (w 0x69c0bd8035008e 0x55e02481b1036e 0x69c0db817b09b9 0x2a0446c88b50256)) (q (w 0x12402f844902ae 0x25d4358422b806a 0x1394442851b0a3a 0x246ab82191052) (w 0x2a044d681b7034e 0x140d8803500be 0x1942248d25041a 0x290a10cc1570092)))) (q (q (q (w 0xdfc52685d91b46 0x3ad417a865b1156 0x22d410c822b113e 0x24540d881b702f6) (w 0xd4024805f0892 0x8ae2658a428433 0xe3602481b11141 0x20a447c832b103d)) (q (w 0x55c54088d902f6 0xd4024805f0892 0x290a195c38d0432 0x17c48a832b09ca) (w 0x2bca195c0490892 0x5d452d88b3147a 0x290c4db84cb14ba 0xf3c48a817b0012))) (q (q (w 0x23641c682190936 0x17c22481571502 0x1240db832b006a 0x5ec1158174836f) (w 0x86424d83cf122a 0x112454088d9071a 0x8ae0ab804900be 0x8ac72086e91185)) (q (w 0x17dc62b8c7d1916 0x6dc526864f168a 0x125c46c849d0432 0x17c0ab8a810936) (w 0x112401a804900ca 0xd478c800a806b 0x17e23f852a8093 0x5320abc4eb0b1d))))) (q (q (q (q (w 0xdc527414d86ca 0x866518820a836f 0x198a115c2bb1d0d 0xcae25986610772) (w 0x149c402882b11cd 0x244c65a438d824a 0x10566b28b028773 0xe2a0a5c14b1a51)) (q (w 0x23621c5c38900a2 0x3c0cc441d928e 0x3e025816301c2 0x3864e88e270c5d) (w 0x1220ccca9711bd 0xf9c4f344359e42 0x11fe2f18d588893 0x7aa259c1310811))) (q (q (w 0x16b426ec079076e 0x40c6ee83cc8a17 0x129c0d941318262 0x146e1788e568a23) (w 0x14761eb854d13bd 0x7c467a85c91bed 0x2f9447c41f183e6 0x31f2292c3d70a47)) (q (w 0x6b22d1c06d1d8e 0x2ea472741ad8286 0x12bc58643b5876a 0x121422d82028b83) (w 0x127e47c87b7093e 0x31ba2e7c2df1fc9 0x64c46245ed8aba 0x100437a45f991b6)))) (q (q (q (w 0x15dc4878485002e 0x1c9a304c213031a 0x154c3aa4663947e 0x1d1c1098f31091e) (w 0x46c2e2448f91f2 0x4fc01b832c8ddf 0x1cde08683cc865b 0xd1a3b1c55d120d)) (q (w 0x56e17a8db502b6 0x1e9a3b5c5e31835 0x407c70947898e2e 0x137411e44138826) (w 0x4fc57544dd8206 0x3254463853c8f1b 0x1e9e2b28fac8f2b 0x1eb67a88f570d41))) (q (q (w 0x864a3802100d9 0x206a3dcc4431921 0x1f2e34187bb997e 0x13e23f0c4ef1dc5) (w 0x159466247e38372 0x1fde4b488de8fd3 0x218405785bf11bd 0x23e43db808511b6)) (q (w 0x2eba057c8d70ee2 0x2bc6c08c9108d2 0x25945cc812f0162 0x1fa41038a99198a) (w 0x1c050802b0152 0x33542a040a9828e 0x3eec65340af8a7e 0x23ac67e47e990c2)))))))) (q (q (q (q (q (q (w 0x248c5d48cc7121a 0x943f18af50aca 0x32fc40d80af07ea 0x67c6948a99000e) (w 0x51c054820b025e 0x1edc3f447e3841a 0x1fa61e788d711f2 0x1fe624e883711d5)) (q (w 0x1edc3fc8fbb090d 0x2de23fcc8d711f2 0x132c3fc880586fa 0x1fe647c87d10a82) (w 0x1f442a084cb1009 0x198474f480591f2 0xa0446d8b790a62 0x1f444d78769121a))) (q (q (w 0x1204298481391f2 0x201446e88131d9e 0x132c47c87d10ff2 0x1fa429f85410aca) (w 0x67c3f18e43079a 0xefc45a88d7025e 0x34a454c820b02f6 0x1f8e10681470152)) (q (w 0x7547708d4501a5 0x5dc3ca81b903b2 0x1c5d3832d1bd6 0x2a43f180370416) (w 0x15ba0eac20d028e 0x3a5446f864f0cc2 0x206c4ac8281118a 0x22d475189b1197e)))) (q (q (q (w 0x36c23880d283b3 0x293c0ec88dc8adf 0x248c106856f05a2 0xef41df81d50aca) (w 0x2a469487e3006e 0x1f445bc41d5828e 0x31441be81d991f2 0x1504265820b02f6)) (q (w 0x2a40ea8d2907ea 0x2ba23cac147041a 0x343c46282f50cc6 0xfd42a084cb0f2a) (w 0x22d41de817b03aa 0x83405483bf0416 0x67c54540a9828e 0x2c220eac20d0416))) (q (q (w 0x2a40ea86638142 0x1c0a383f5015e 0x237c255855883ab 0x231443088e111b6) (w 0x12ae48680851382 0x5ec1038d2903b1 0x1504275837d0996 0x7560ea814707ea)) (q (w 0x8340ea86630415 0x198a0eac0a9028e 0x3ad446f46638152 0xef41df88b5118a) (w 0x51c331820b02f6 0x2a45844795841a 0x3a3c40c84508fc7 0x1f8c545819f015e))))) (q (q (q (q (w 0xef469487951906 0x8342f386630416 0x2a40a38007000a 0x132c464466383aa) (w 0x114403d8acb0a82 0x5ec00284251d1e 0x2a2c0cf88f90fa2 0x284694820b0152)) (q (w 0x1baa3cac20d028e 0x198434485e51a3a 0x1cd411e82e30d8a 0x35406c84790072) (w 0x95a01cc07b1d8e 0xf34019841f1fc6 0x75400380391c96 0x2a2c0cf8169077e))) (q (q (w 0x834694820b0152 0x150428687950142 0xce0a386630a7e 0xa64158823b172d) (w 0x1ec23781d90c9e 0xcc722896d0982 0x14fc2a084cb0a1a 0x67c0b4817b000a)) (q (w 0x82c05483bd1516 0x51c050820d1a52 0x237a019c7950cc6 0x7661d180399c7a) (w 0x1fd414c8b970c9e 0x1ec237856f0e6a 0x2a2c10684c10796 0x201c46e4257918a)))) (q (q (q (w 0x326c28b86b105d2 0x1e04270876315ea 0x391412b42b19d46 0xac41e6807b01aa) (w 0x1e54019802507da 0x5ec545819f02d2 0xef410588b51a52 0x1410680a1077e)) (q (w 0x198c0ea80a9028e 0x248a019c0a91612 0x37248348de1036e 0x109c6918033041a) (w 0x305c2b190688153 0xcc3ac8d230152 0x1d6454c8c168153 0x1a0a0dbc03320d2))) (q (q (w 0x162423c8655094e 0xca411e41d59732 0x238464182df07b6 0x1430081d50bce) (w 0x206c0158029027e 0x162423c82b9197e 0x235c75189b11732 0xb440d480a90146)) (q (w 0x3740db80d5010a 0x8343ac892300f6 0xcc6f09069006e 0x2a43448d188153) (w 0x6dc5cc858908f2 0x1ec06a80dd0aca 0xdc10687591246 0x2a60198de120d2)))))) (q (q (q (q (q (w 0x32442128cfb11c1 0x8f416f88f90f6e 0x27b40f3810b056a 0x21405188d70152) (w 0x248c03d80d501ba 0x1d640db820d0ac6 0xcc8348de1006e 0x79c1398e548153)) (q (w 0xfb450741b781ba 0x1ec03c83cd047a 0x95e66280d483ab 0x5c40bb810d03aa) (w 0x4fc01b80a9065a 0x83483487591bc2 0xdc12b40a98066 0x41a40198de1041a))) (q (q (w 0xcc83442578066 0x5c408681d48563 0x378401b832d02ee 0x83412b82b1027e) (w 0x75601987590066 0xca43c68ee503d5 0x3b416f823d0216 0xdc06e8565027e)) (q (w 0x1d64491807b041a 0x95e01981d51bc2 0xe6c46f89ef1189 0xd6414c82e90d56) (w 0x3a440db83a3056a 0x1c00283bb0386 0x35406e87f50052 0x37843ac807b041a)))) (q (q (q (w 0x25a45b688c4836f 0x237c75186a71362 0x249c46e837d0bfe 0x95c68c81b7116a) (w 0x1c5cc87710162 0x2142b2813f0152 0x374168802b0052 0x83401b80d50146)) (q (w 0x37843ac892300f6 0xcc834803303aa 0xae0198de08053 0xcc015803720d1) (w 0x8f415a8e748057 0x15bc196817704e6 0x4346628a99079a 0x41a4015813f02e2))) (q (q (w 0x8346f080290eb2 0x2bd41e680b10066 0x4344a780071532 0xac106813f02e2) (w 0xcc6f0875920d2 0x244c37e402b8052 0x41a4015892308de 0x1b62054c0330052)) (q (w 0x17fc3028cbf1072 0x1594472854304a2 0x1a9c01990690056 0x1c2446e83f50a82) (w 0xccc36883b7047a 0x4fc3ac80a90d6e 0x23842b288e50a86 0x41a4015855f1c8a))))) (q (q (q (q (w 0x39d401980291bc2 0xac01489231226 0x2f7a014c03320d2 0xae3ac84ed0346) (w 0xa401589410015 0x7740b740338eb2 0x24fc45a809905ea 0x5dc14581150282)) (q (w 0x34c24e82d104e6 0xf3411e803f01aa 0x3f5c46f85e91246 0x55c085810d11ae) (w 0x69c22680630886 0x16ac03782e5006a 0xa4106802b0016 0x23146f0875920d2))) (q (q (w 0x363a015c033084a 0xa400540338286 0x2c601580330153 0x5be106813b1891) (w 0x1c9c1ad8b8f14f1 0x3520b8c2f51d66 0x3aac3108ab90982 0x5c43788fcf0996)) (q (w 0x5c67598a7906b6 0x5c42088c170221 0x56c11f824711ba 0x1bc04e8ea30f02) (w 0x21dc58487d9022a 0x3520b8c035041a 0x17946bd8be7083e 0x2fcc2d285a9182e)))) (q (q (q (w 0x22d40b8815701ee 0x23141df809d00de 0xa4058816f1612 0x82a058c02b041a) (w 0x2a2c097813b1cce 0x83401980290162 0xac01981bf0056 0x1a1c244402b8052)) (q (w 0xd2c46f40b191b6 0x1eb20b7c8db177a 0x369c35b86d1062a 0x2ba414183a311ca) (w 0x5bc4ec82f51d6a 0x3a8c32d878106fe 0xa446b8d7f0bd6 0x22d40bd88c50056))) (q (q (w 0x5be07e8a8b13e6 0x26cc2348baf10e9 0x253c24b891d0bca 0xf342b2816f1012) (w 0xefc55a89f3174e 0x2a2c09d812f040e 0x5be01581c101fa 0x150433d83cf0161)) (w 0x58c4ef1902 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,1117024664419754118),(6,14161666199),(7,26127463994133958726140578275525758645027588980751),(15,963884131992879242),(16,1040449725315358862),(17,136903090692231),(19,8154442781860782784658),(20,14429511713),(21,120410953170977),(22,1058472920454586482),(23,507612241893141447603477659787),(24,113811735502881),(25,120410952949907),(26,14698537099),(28,128646887464986),(29,6752269527285920596103),(33,1585317102519705677),(36,1058466873409659014),(45,6494024117452704669832),(46,64080706283422559432220811),(47,103366404595865470422401039),(54,127008090284239),(56,16174653495),(57,936862535705043083),(58,995413179554685074),(59,9187564034427402395801),(62,1585329197416120397),(63,132505983500321),(64,8855473083357954768918),(65,616564870211051010642616639692),(68,6775032974612055878588697816588305),(69,1085497268072366281),(75,213860313350159),(84,118207299010593),(86,129207314276466),(87,8043748798918967836787),(88,55499690921690316197050273082104209422),(92,91277847348960285165887505),(95,1121523315238363340),(96,1121528813870309583),(101,1085496717980836020),(103,614091105900292572029103235270),(104,1121523864255914168),(107,1121528812796502220),(111,115458788237401),(112,75264487744112722690883698),(113,66196068168295132548989075),(118,72845455256526777952116872),(119,126456119214201),(123,8338914727845095194738),(124,4243233054552609841181),(127,950359589014364275),(130,64987621918987124745617555),(135,837769593967050778),(136,544759207414955676838015410315),(137,136903694106717),(139,86871619887183),(143,75259838525024071626186777),(151,10470162465),(152,40047293748989299493529522600487837832),(156,55616380669045303061651592),(162,8523382168583600005267),(164,62129386946608),(165,968387731620216967),(166,3122269039913937477638995475949369358056243206),(167,34759827421229969580310534),(168,968391028410359922),(169,826971452515142071626267508750),(170,1540278906819895321),(171,990912328974418034),(173,93695994037013331371630617),(174,8892389116448593272946),(175,121506236358689),(178,136896848830553),(180,995415378846400626),(181,69521389070625237620080840),(183,64986625709239851155537953),(186,26297162157928485549760538),(188,1035947225468428422),(193,391858252256043039),(195,8671010155020405497970),(196,319901816720906869024092501516591881773070),(204,15704997931),(213,71032878373021100350234738),(214,1040451924875534483),(215,8671010164368804855922),(217,66196436616743308373516302),(220,7859263322892843270280),(221,103367400792108542871592982),(222,4462669911486872350414054800654482),(230,1058466323385409650),(233,1288047087694594070),(236,128655544508442),(237,1288047087694561294),(239,1540279456911474758),(244,75264487762128770334032072),(248,103367400738063144695619599),(251,1585314902959194137),(252,1288047087694594062),(253,193520221224992),(254,1288046537603203086),(255,132505849405495),(256,8892389116447989096562),(257,6174670880),(258,1121528813132111986),(260,8338887688651923308658),(263,12765664863547799822362),(264,50031738740765),(265,10551947481160811274251),(266,391857153348198425),(267,8855491059270000443406),(268,71032730551344142352498827),(269,527426234951974958342899630214),(270,50583642456090),(276,1558296054712582170),(277,517972787999858726),(278,100065759387671),(279,9187564034978701623374),(280,111234457600773039487164461),(282,222104838832168),(298,616528899539132577154924429334),(300,1035891143395065898),(301,1585329197147217937),(304,1612345298024603689),(305,129757070663794),(309,9187564045975429071030),(317,614090803631881119930512515220),(318,136355549880457),(323,277331515976455218006417620998),(327,542281213191584289324355805198),(335,508963386432938001),(336,50182778671111172432358382607752454158),(347,128108540477495),(349,359),(351,1035886744274853947),(352,57181517660198),(365,4132304886632550826000),(371,128650578813027),(373,17833685210871661313736710),(376,34760639186070447197601830),(382,6287829244992428595538186706436102),(383,68312352552513623454531698),(385,1558296054712647754),(386,544997684231725112),(387,1085497266796888209),(388,100617327632498),(389,102816350888050),(391,851282596369686643),(392,819754100241612915),(393,837768498751094899),(400,517963990765641781),(403,544749839051600474697813344396),(404,55315034689386229911437448),(405,1085496716705767610),(407,9187523502580377649304),(417,11437499272096421175318),(421,702620371849437243),(422,9150670557278186832060),(424,8670987641972487307402),(425,986406530055766216),(427,66526627758105),(432,1414190210337841178),(435,2103172047373022330904),(437,1585399019894145056),(438,1121528264047124661),(443,75264266311108648865300594),(445,8523328116583991533599),(446,1058472920454709362),(447,3449203),(451,7505387883296789250697935456788507),(453,1414163272303001611),(454,826972057051852366034575482903),(458,1103502319323422907),(459,1121525514999611506),(474,132504574402717),(476,8670965129472042967238),(482,220457719136328),(489,837755294745616398),(493,91282533493061179851276302),(509,972895731307430002),(510,74962256293718162717466831),(516,5866771763054372855950),(518,856717076402198422209696505882),(521,510087517065877825003079286806),(522,72846267097939997529555142),(525,284757040001736913736574427158),(526,1040445323443552342),(528,119857236893723),(529,1085496717980942542),(538,1058466873409667279),(539,32039412254177976394047494),(540,136903963377778),(546,124252666609715),(548,72846304000435344203391158),(551,1053962173599563979),(556,471006293541859169428238257925715126272006),(558,1585333595127021600),(570,193520221225040),(575,71032915243979706371031154),(577,26599578134329822517215302),(578,1504246261309063182),(579,1504246261309030414),(580,1504245711217672206),(581,1085488468556316829),(582,16376365165),(583,2454396891008091227285190986686487),(584,20106885893416393068330141798646513702),(591,43435876941838),(594,1837530776011939919),(597,594281949061048160847328837775),(601,5866771764703640297614),(606,4361238062473167932601977978077324),(609,11437499272096353927190),(610,131955422773392),(611,132505916514461),(612,136345280970784),(617,1040449724912812182),(621,547235391754361879383183024242),(622,544748025146276650297196699793),(624,118211795902578),(626,120410819158130),(628,117112149532786),(629,120410953375858),(631,118211661160562),(632,120410684416114),(633,1053968764427460658),(634,1058462474557333643),(635,963886882650996851),(636,981901281160478835),(637,43985767284767),(639,136905641001160),(645,7859092186107271610513),(648,66196436765362096076742670),(653,4243233078742939418662),(654,31133049944347491539558414),(657,43435675926542),(658,463918595677175822),(660,108203325485551235583762487),(661,1540279456911376406),(662,1540279456911474710),(663,1540278906820018198),(664,1558295504352788506),(667,1058466323049849032),(668,75264303227132939450597576),(680,4464580488031405129753),(682,26901403531150036876476422),(684,32342123342444150420537358),(691,75263491412736369298186390),(693,1121516715685077106),(697,4462655047742924050855373231497355),(701,17594266599438),(702,136351656951960),(703,16926990841650492131688462),(704,6174736416),(707,569518312498392242719450267763),(710,66499000698579723998519450),(713,34760786543823863930937372),(718,11437499269896189689875),(721,74962071826273577196970136),(728,391843406298734606),(729,544998782937587741),(730,1085496716839944380),(731,136905372663886),(732,3246987262537337356310),(733,6936839127603273488371326264623110),(734,12765628834750780792858),(735,12322906976431189925902),(736,1747458784068591697),(737,26599578080272879938953242),(738,43432857034774),(739,1396146124410241031),(741,26599578134303431016497166),(743,1085494517749325969),(744,4169378535256933785622),(745,10551803340134145040406),(746,9187473961886441472114),(747,30790016974870),(753,129208120270962),(755,15436898419),(756,15705333875),(758,1121528813870309589),(764,119859249930267),(772,55501069823451235724832934148880719899),(774,8670956116774760267930),(777,48362825755862776908226697),(779,8154429269961918849171),(780,891425031574052344718489354278),(786,128102769434758),(787,7711135357172067811350),(788,581898015048859899945064489075),(789,63473070155292609173970966),(790,7637668203529170501777),(791,8855486620552029077654),(792,27506272508047993652527118),(793,43432857034778),(798,136902956515442),(802,544983387359035417),(808,66528238829624),(809,14905446625006609326090),(813,420),(820,1058458625931321514),(823,1121528812594897041),(824,1098991022443438237),(825,1085496718316494962),(829,8671010164365583343730),(831,1657386792527921232),(832,1666456670857748530),(833,1657386792527724592),(834,1657386792259289136),(837,7505063546636816165178097359806514),(840,1053905538750308407),(843,13208332681419567013961),(844,9150670557277448773747),(846,97863179329587),(851,134705409843314),(852,134704335839346),(854,134155586912370),(855,134155586650226),(856,134154512908402),(857,1017933926604693618),(858,124258908258418),(864,16712114290),(865,136905641074802),(866,136905640812658),(867,16443416690),(868,16443154546),(872,1117027411990839411),(874,859166961513258265664530341919),(876,1693419988130267224),(877,13872496542763753201720),(878,1693419988130136120),(879,1693419987324829752),(880,8560329705974331482318),(881,1121528813870317737),(882,968389382498607239),(883,6936868841488946826899891111444552),(887,355814609279770649),(889,47834259308566),(890,3431504264859693957126),(891,510079659085119510680716787846),(892,5718887023599782453262),(893,4243160996958571937803),(898,4381461043096104420541146531512456),(900,544999334170386520),(901,8043748803866770071667),(902,544997684231733304),(903,534854177566702585440382386321),(904,1058472920589369458),(905,213856219643910),(906,8486466158039661658246),(907,216055242899462),(908,13208332681419566997559),(909,213308745809960),(910,34456525915544702910005266),(911,222652312666118),(912,224851335921670),(913,1842038771873669164),(914,1896072624640409638),(915,63779392602162),(916,8486475169634681413782),(917,3547451),(918,424),(919,995381839580504201),(920,64986330538815023928729714),(923,918844285683703957),(924,120410079993939),(925,3547417),(926,75264487744112172197150889),(927,3383583),(928,1288072926217846806),(931,3514655),(932,409860003831472150),(935,52178324404540922302229504235372011534),(936,218256548134952),(937,216059672625224),(938,213310893555784),(939,3187043),(940,10604478497),(941,162181455118376),(942,5821333838919515698717910599196686),(945,1121514519010951282),(946,856757880895007686586643243027),(948,56628540162062),(949,8671014676762847412338),(950,4169432579003291844622),(951,856711332602670283501880361034),(952,981902925864427635),(953,136903694680178),(955,3088695),(956,75264635318065312367788238),(957,3449143),(958,522480784801194034),(959,1292563332980850710),(960,3547447),(961,1062978719843827884),(963,1035927979517337616),(964,179771359182854),(965,10994750418568285085706),(967,129758144315491),(971,3187015),(972,3099395317538511470598),(973,4462672394016559073049172209033230),(974,481935193277063238),(975,3318109),(976,222656742391880),(977,224306009833544),(978,10551929453568162258970),(979,136903627546777),(981,118211795632242),(983,7637663695530825400353),(985,537329149327595157081480634511),(986,3481935),(987,3514703),(988,8080597252170094690443),(989,369),(990,3383639),(991,4219253764885110406635521900691482),(992,3449175),(993,66525822451737),(994,3514711),(996,12685107368),(997,62129655382064),(998,995409880751382726),(999,66496823744058005826723980),(1000,3514715),(1001,13208949747138566045766),(1003,3431499767861029175324),(1004,716158662482206859),(1005,396364600662482975),(1007,66196141802109452939427862),(1008,1098996516981465202),(1010,1058466323049701515),(1013,132505983885488),(1016,136904768463029),(1017,75264635322574959376261330),(1018,16107610289),(1019,1360215734286155790),(1029,32438948806682),(1030,58830449360938),(1031,4685796232327918672635962653196402),(1032,1630433372470599739),(1035,4132561606655254822952),(1039,17594266632214),(1040,1657386792527921231),(1042,1121508469750571122),(1043,8670956117324985524369),(1044,8523382166934332252302),(1045,1504253408134668358),(1046,1585329197415661585),(1051,9150670554528199868616),(1053,1657439569421631536),(1054,3449191),(1057,124259646742642),(1058,124259109585010),(1059,27506272503542194532073478),(1060,62128581705807),(1061,1040445877024571527),(1062,1302582),(1063,4766908538978287230469930816168050),(1064,846849518089030855946956030024),(1065,4243215057748501389391),(1066,8523364152535823220878),(1068,8892371096552592826482),(1073,65289927079803932852248712),(1079,1058472919582482546),(1081,963870386419859479),(1084,5906235424),(1085,1035941176207982634),(1089,106394622792125097779626016),(1095,131955220512856),(1097,1040445326866129038),(1105,1585399016404484175),(1107,1058459725509836934),(1111,9150670557277918281843),(1116,1585329197147611168),(1117,16107814993),(1118,846820507706706249576388157522),(1129,1558295503815794717),(1137,1121525515335147634),(1139,224306345467980),(1143,846816880043695580120248672326),(1144,136353804386393),(1145,1049465170840576134),(1146,1121514518809403545),(1148,428),(1149,8117481711128026448011),(1151,1080990366620844071),(1152,569518312461471699435135221875),(1158,16107307057),(1160,1504264403250921542),(1161,14832836817),(1163,1360149212691685393),(1164,136353803796512),(1165,770202407363797126),(1166,1058459725644046478),(1167,3449209),(1168,1058473471284658290),(1169,119311441690777),(1170,72846304004942792456896626),(1171,78621994049584),(1172,13872496542763753201751),(1173,2892063),(1174,103371717906723774963310614),(1175,1058466873409683663),(1176,8634058125577939419334),(1177,517972787932479526),(1178,63779392733266),(1179,136903963025522),(1180,69823472938063306794721394),(1182,3481959),(1185,9150666051479267770566),(1187,1040449725315334286),(1189,1504245711217672223),(1190,544997684231667760),(1191,116562259992721),(1193,3547423),(1194,104576326593708772664172570),(1195,8523382168583465590898),(1196,1360143716006101034),(1198,1121528264315601077),(1199,995414829023428760),(1200,114363101986887),(1201,932355637073027214),(1202,968386083359498375),(1203,10551947470165694996494),(1204,1360145915297792014),(1205,842271545871089778),(1206,118211527385238),(1207,7933054828629254725777),(1209,73753072219680453824766066),(1211,16375980203),(1212,132506923630800),(1213,1085492317383893107),(1214,1121523864993988761),(1215,136903291977842),(1216,59847953079089831810809991),(1217,103909955985435),(1218,936862535235395729),(1219,104576031409769848825667615),(1220,3514721),(1223,1058470171944542394),(1224,87421711769734),(1225,1040449725382910154),(1226,128658296430691),(1227,120410416455834),(1228,3481903),(1230,233649442471950),(1231,120407194820742),(1232,1697887849535553558),(1233,463919145969901590),(1234,2810143),(1235,1585333594590093344),(1236,66526359715872),(1237,515045622238861879591110434838),(1239,56628540211214),(1240,3547439),(1241,995414828620832910),(1242,1017933926738837618),(1243,14832853192),(1244,1117010367546597430),(1245,2892119),(1246,75264303213621040587071630),(1247,14631010397),(1249,416),(1250,136904365719666),(1251,1062978720179241074),(1252,4169360520860974448654),(1253,3416411),(1254,968388282987126926),(1256,136904768684146),(1257,4243016879569526505487),(1258,1117025211356913779),(1259,2941271),(1260,517946396431958042),(1261,1121528814138654798),(1263,26599578080260235488075790),(1264,66526628151328),(1265,53199119357152700186869899),(1266,120410080764061),(1267,72846304000435343800713398),(1268,13208413754460270542886),(1271,58827899101234),(1273,118211795427475),(1274,132505111175335),(1275,1085496717980704954),(1276,50033148035101),(1277,3221569574),(1278,75264524642103368145567896),(1280,9187564045424532250829),(1282,132502963200105),(1283,101716705247376),(1288,66527433523256),(1289,118208171532426),(1290,113812741693455),(1292,1918659564040838266886),(1293,3947837442596651810822),(1294,1693419988129865753),(1295,3416435),(1296,1360145915297710094),(1297,129207784669357),(1299,409860003831472142),(1302,132505379938511),(1303,1612345298024710199),(1304,129207784136843),(1305,1058466322848465038),(1306,12618117938602933084182),(1307,1657391190909968401),(1308,132506923581610),(1312,134156593750236),(1313,120410617757896),(1314,986406529451647123),(1315,9150688560678224183411),(1316,14765433011),(1317,846743254090383385),(1320,100949475293838794884833294),(1321,75264524642109967228846253),(1322,13355929156955451023419),(1323,86748065148955690476503062),(1324,3416427),(1327,1085481323139809415),(1328,1099010266179010764),(1329,127006882013353),(1330,8634067138824910782578),(1331,65289410557456870878118033),(1332,517972787932512298),(1333,1085497268072218825),(1334,9150688572223633391731),(1335,120410617389210),(1336,7637672709877644050571),(1337,1058466323049865370),(1338,136903493386397),(1339,990912328102043782),(1341,73753145957113853959045320),(1342,7969961830324536705174),(1343,986406529451376754),(1344,1040449725315760270),(1345,132506923434153),(1346,968390482010407111),(1347,1058466322848489614),(1348,9150670557827942711496),(1349,10470228001),(1351,995413729243439254),(1352,14564335804),(1354,968389382498336903),(1357,1121528264047395029),(1359,1121515066820534441),(1360,856755455849084218238610710554),(1362,56826413324833400894414988),(1364,129207314784410),(1365,1842020078430904330),(1366,10551947481162623213590),(1367,1058466322915647686),(1368,3394610784961363705887),(1369,136905573990569),(1370,118211594494102),(1372,120410617782426),(1374,123623216985036756824997898),(1375,481935743771099215),(1378,1099007517198532722),(1379,8634067138824709456076),(1380,569517102945257196904988704902),(1381,62871485144761566481203340),(1383,1121528813870252208),(1384,3247018814125625311254),(1386,26297235985448724523532298),(1387,1058456975589851235),(1388,1040449725517127830),(1391,129207784661197),(1392,129207784562893),(1393,1085494518957400233),(1394,972895727683526770),(1395,1035949424760234190),(1396,517946946456313882),(1398,1121514518004048022),(1399,113260301123606),(1400,50032946708506),(1401,32989308600346),(1402,118761685926023),(1404,113813010128967),(1405,114363102478471),(1407,26297162157928485549760526),(1408,132505983983792),(1409,8486466158589753508040),(1410,50033617788953),(1411,130307900211400),(1412,10201727009),(1414,213311497658440),(1415,1121523315976634537),(1416,8080367507011749019670),(1417,1121523315976364201),(1418,1121520564311597170),(1420,1040455772629557383),(1421,1121530463808970968),(1422,986405980031524979),(1423,136904365981810),(1424,136905037152370),(1426,1121511768218574962),(1427,75263639121825537983979703),(1428,111611974221965),(1429,74961333870937287085834423),(1430,6145825153060858341837383464468486),(1431,4464625538324551630880),(1432,1121530461929537689),(1433,108208048433055081740124230),(1434,12618090910408166268998),(1435,1121528814205788361),(1436,8707921672962785788108),(1437,12322934004626561294410),(1438,8707921659766699933834),(1439,12618554848791562485782),(1441,1121528814205984976),(1442,129206643695786),(1443,1053968764359983142),(1444,1103501769634365555),(1446,9187460449436949430387),(1447,1062978718434410635),(1448,195164521971718),(1451,720663361888641039),(1452,1080992017700995275),(1453,8892371096002165842064),(1454,6493965560761608634401),(1455,62128313196576),(1456,69823399115032921807872115),(1457,136354878382214),(1459,9187564043223428407410),(1460,1540278906014588953),(1461,120410818969754),(1463,1044962122311057585),(1464,9187460451637516640371),(1467,1666466567536140370),(1468,12766200861180406939674),(1470,3911169165215450349574),(1471,113813212414094),(1472,1117025213437550707),(1474,9187559541275551695048),(1476,1121526064285843656),(1477,136903896244412),(1478,118207567044691),(1480,132506923532469),(1481,1117022464725647475),(1482,1585333595462623264),(1485,120410953392282),(1486,508956791510655001),(1487,1032476752812825342963425402906),(1488,120410818887794),(1489,1288072926284996630),(1490,931039717331005828323848421448),(1491,972895731106177177),(1492,14832697501),(1493,8892393620046274076817),(1495,1117022464725688435),(1496,8043753311868605218931),(1497,8523377665534265466995),(1499,1085494518957662409),(1503,8523332624586430890122),(1504,1121523315976626377),(1506,132506990485703),(1508,972895730300870809),(1510,409845160357371918),(1511,1062978720179503218),(1512,113652751966364216383438932),(1513,124259244089458),(1515,124256962101362),(1516,1058466873409265803),(1517,121510733004833),(1518,31435871780642546117820438),(1520,986403777718525979),(1521,1085496717980950733),(1524,7464226349789387355817909219360840),(1525,118207567044679),(1526,1630361895557636173),(1528,8892371093253520957623),(1530,103366957998188231465033759),(1531,127008761258150),(1532,8117283551094550700171),(1533,4169360520858424303638),(1535,1085496717242679497),(1537,124257364779122),(1539,75264524642109967430238414),(1540,8117553798412569755763),(1541,299607785746815195682787483658),(1543,118761684885527),(1544,1666466566462398514),(1545,120960977158219),(1546,579422437386274564424498511987),(1547,121510733349021),(1548,8523382168583667310797),(1549,1044962122311057576),(1550,134156593627341),(1552,9187564045425673175154),(1553,1085496718383489169),(1554,12618090908207934595091),(1556,1121528814004502732),(1557,136903762043084),(1558,1121523315976560841),(1559,75264155635160452833616006),(1560,131955691233486),(1561,136903761952921),(1562,1116992773346967574),(1563,990912325082046578),(1564,1121528813870399704),(1565,136904768413877),(1566,129207381745837),(1567,136903963140277),(1568,391857152744218649),(1569,129207314784443),(1571,111229698818183583326920775),(1573,129207381631133),(1574,1121514518406955189),(1575,100953423491586954449510414),(1576,8523382168580378509426),(1578,65288746528717261354746001),(1579,1067469673812541582),(1580,8671010166567827783815),(1581,132502963167313),(1582,1017933924591100018),(1583,1121526064285810802),(1585,16376365229),(1586,1121516718302879858),(1587,12322906976431190360078),(1589,1121511768487010418),(1593,9187564037178060767346),(1594,9187564036628237844594),(1596,1044962122311327951),(1597,8486479672687237652682),(1598,1058466323519627468),(1600,8486470661086043594866),(1601,1058470170803519626),(1602,972895730905047175),(1604,12765556771658379026443),(1605,1103511116020621519),(1607,1657437920154189928),(1608,986399382491603098),(1611,9150670554527864299720),(1612,826971452515142071626267615250),(1613,136351656902713),(1614,1085496717511106767),(1615,25995004526041467670028294),(1617,10551929453568162258958),(1618,126458200178759),(1620,121510599155912),(1621,75263602214811197378969750),(1622,1058460275534078091),(1624,1121520566325100658),(1626,1058460275534569670),(1627,1085497268072366249),(1628,8671005660219488985293),(1629,132506923507916),(1630,1121528812326559913),(1631,413),(1632,136354006221005),(1633,1117020815256895700),(1635,1117025213504659571),(1636,113812742193227),(1638,1666430276136091730),(1639,930967483754975380807849967688),(1640,113808983597127),(1641,74962256311735308865028210),(1642,981904029939548275),(1643,1017931725836279922),(1644,120960038035644),(1645,124259378307186),(1646,1040449725315375251),(1649,1121523315305160857),(1651,100067437764751),(1652,8043618172539877081231),(1653,1121530463137489065),(1654,74962256307208068395270259),(1655,12765561280206010277919),(1656,1121517265575280754),(1658,12618090910408166268950),(1659,968386083359547545),(1661,1504264403250921486),(1664,1085487371528036553),(1665,1121520564580032626),(1666,986400482003206258),(1667,8117414156033902870561),(1668,1121530463473434833),(1669,10551803340134145040398),(1670,1121515066619011186),(1672,1085495068377948360),(1673,3246987262537337356302),(1674,205060126621702),(1675,9187564037178396377293),(1677,64986551913254707258335368),(1680,116009685147786),(1681,986407080079450226),(1682,1058472919582457970),(1684,968387729405624455),(1685,1842004685268148230),(1686,1824007878944710662),(1687,1639371844329545772),(1688,136905036890226),(1689,134156258082877),(1690,1117022462577901683),(1691,981904030141407378),(1692,120960977551507),(1693,134155184021661),(1694,28110587807869520008265734),(1696,8117414157133615882380),(1697,1360118426768850985),(1700,128107668996300),(1701,136904768422002),(1702,13355929156954645700650),(1704,64987289796530653948436616),(1705,1040448076048335047),(1710,32989308665882),(1712,120410617741466),(1713,118209782145162),(1717,12618036865563303231567),(1721,1058470170803470504),(1722,98416425255046),(1723,1049459124130234482),(1724,8634058125027780444298),(1725,986406529921523826),(1726,8486470663288824971407),(1727,8486470663288824971398),(1728,986406526230118514),(1730,1040455772025569414),(1731,136903963148402),(1733,1040445877024710791),(1734,1121499673657581682),(1736,71636972158769917806723212),(1737,8080637785666051260531),(1739,1040455773166624934),(1742,1040449725651321031),(1744,8523413693780991590534),(1746,3800263490556664102922),(1748,1121525515335155826),(1749,990912327095312498),(1750,111829918476942290041921591),(1751,8855432564711244300430),(1752,74962256293718162583183475),(1753,1121528813870252205),(1754,11437499272096421175334),(1756,977399330801049742),(1757,128107534688406),(1759,127008760782983),(1760,120410080518298),(1761,120410080534685),(1763,68312278770055771986509938),(1764,990912328974811250),(1765,1121528813870399654),(1766,12766200861180743499802),(1767,1040450824827379878),(1768,1049465171377447046),(1769,30829600828698431366184966),(1770,117651435413527),(1775,12617969311018801094687),(1776,10604380193),(1778,1585329197416046624),(1782,13825720335),(1783,15839232093),(1784,1121525511442636914),(1785,119853948723275),(1786,8523413693231168536710),(1787,517964540790104090),(1788,9187496482084272898162),(1789,1058473471284396146),(1790,995415378779332754),(1791,129207784399021),(1792,968391032034115718),(1794,1085497818096238760),(1795,66526628208720),(1797,4239479217460481894408915371786376),(1798,132506923630768),(1799,12322906976431257542726),(1800,463914196288331787),(1801,17044175241230),(1802,1121515066552057970),(1803,8634112154473641828406),(1804,120958427046002),(1805,27506272503543844001349638),(1806,62870636635070971071570062),(1807,986362543550120025),(1808,4482848325663525781442146834940040),(1809,1058466873409249419),(1810,58827831918618),(1811,136903694557298),(1812,117110606110834),(1813,13577348635934797389872),(1814,1085494518957547689),(1815,1085466478122467473),(1816,132503232192657),(1817,12322906976431257542670),(1818,1121528814205984944),(1820,136905036882101),(1821,1896078671618916402),(1822,58827899101210),(1823,134156593750204),(1824,66526292607008),(1825,968391028141899890),(1826,132505379938449),(1827,990912328639144093),(1828,193528072994848),(1830,1630362445917470779),(1835,517973337956999210),(1837,1058466322915647630),(1839,972895727415115923),(1840,1117012560395837527),(1841,9187564044872695849074),(1842,8597218685024632193230),(1845,3948013107173992423450),(1847,129207381893308),(1848,1080977172481056822),(1849,11437373171306787553299),(1852,927841589400092687),(1853,1085497266528452713),(1854,517972786523103285),(1857,119311374590104),(1858,1630361895557537869),(1860,1058466322848104590),(1862,224308023345251),(1864,4462669911486872350414054800588938),(1866,11142315362309506523184),(1867,9150666051479267508390),(1869,851282596570955932),(1872,8671005660219421343883),(1873,432),(1874,62871780292669494613074056),(1875,13355924648408021327914),(1876,74961333870937287085711431),(1877,128103306305670),(1878,13208922725544895602792),(1879,1080977167447973958),(1881,517946396499173398),(1882,517972784979566618),(1883,995413729243398294),(1884,136904030462136),(1885,136903225057464),(1887,7748434218219788238904),(1888,109412029908191688335450154),(1889,10551893411576601034759),(1890,14831779872),(1891,136354006147224),(1892,9187564043226314096808),(1894,9150422813659686715424),(1896,10588822942266880737311),(1897,1058466323318284403),(1899,517963990832963606),(1900,537328847096122236276697055372),(1901,1085495067438088337),(1903,968384431072100490),(1907,11437373169657520111647),(1909,1819518574713471015),(1911,118207768879242),(1914,1121528813064659058),(1916,131953811923116),(1917,72543223797119520225738892),(1918,12322888959833724805134),(1920,8744693534779314937998),(1926,833266548458487961),(1928,114363102445583),(1930,1040445877024596103),(1932,1058466873409659027),(1933,8523413693231168536719),(1934,36573289951140106843250694),(1938,1751932692720738310),(1939,1121530463808970936),(1940,129206509478058),(1941,1085496716705767594),(1942,1085496717511073962),(1944,1751930493697449994),(1945,1085496718316085393),(1949,932355633516232839),(1950,1558295504352665629),(1954,132506923532405),(1960,1396182408629731369),(1961,117581244339748101895807014),(1962,109411771653780155100643355),(1964,1121531013564604623),(1966,13355951674954057474093),(1968,8195009592078595304595239553302568),(1971,222653185146895),(1972,1360119526280503334),(1973,950361788171845811),(1975,26297162157915291007500302),(1978,1414189110893436978),(1979,72845455256526777952116878),(1985,134156593750109),(1991,1121523314298642585),(1993,1010267275345448851108805279782),(1994,12765664862997775466522),(1997,1085494517682217105),(1998,1121528813870096557),(1999,136903963377845),(2001,9187577548526832779416),(2002,1121528812259319953),(2006,136903694655641),(2009,1058470171474780360),(2011,995415378242396298),(2013,13825605647),(2019,11142315349115366932497),(2023,1121528813870317752),(2029,66498483964537087903039633),(2030,321263112565330333312722423503567937839244),(2034,1085494517749383337),(2036,10469253151),(2038,62870046285209169762017416),(2041,132506923270320),(2043,1121530463137374361),(2044,103915392925853),(2045,12684951709),(2046,111829881506892948957519927),(2049,1824007880823758854),(2050,5030572426815351926442546225660040),(2055,12765628834200420605963),(2056,134155184078957),(2060,13208386729564038815799),(2061,129757137436840),(2071,465519862336850895076083253388),(2076,1085496717980680364),(2077,8671005666816961405067),(2085,1058470170803527819),(2087,9150553451042148909206),(2090,1819516375354712104),(2098,435805674616520401644369838214),(2099,12322934004626561294350),(2100,10604445729),(2103,1360200347767095334),(2104,8671005660219421368459)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa043278ab5160d 0x276421284cb11be 0x10844698f3d0b7a 0x1f44058888d137e) (w 0x236c4f988f90f6e 0x22d446b80850016 0x5bc1df862d0416 0x23140158029041a)) (q (w 0x2c6545813b025e 0x132c3328923174d 0x223446f8f3d0c9e 0x19403388f90fa2) (w 0x125a0b7c17b1d6a 0x19ac77d4171929e 0xf3423c8f01036f 0x1c0a0dfc0d5007e))) (q (q (w 0xf34237864f03b2 0x390c26d81bf12da 0x231401588db02de 0x19c0bd83bf116a) (w 0x274105806500b2 0x2a2c09d812f0162 0x150c0364059841a 0xa6c15789e280cf)) (q (w 0x274037813b00d6 0x235a058c19d0fb2 0xf3c46d88df18ce 0x23e43db8e010a82) (w 0x82c042802b0052 0x1640148991041a 0x19ec18781e482df 0x4240808d7d1d6e)))) (q (q (q (w 0x2c204819b09c6 0xa41068a1302de 0x5be1e58059077e 0x2d3429d8c311595) (w 0xd6c46e8c2b1f9e 0xbd41a18247186a 0xf2c45a820d02b6 0xc9c28f86b0837f)) (q (w 0x6fc0b484e117f2 0x21dc4628ea30f02 0x27403781150276 0x5bc004819d0fb2) (w 0x5be02c83bf0056 0x326c472855b0c55 0x2d8446e41bf8ec6 0x6fc0ad823f048e))) (q (q (w 0x21dc4628ea30f02 0x45409d800d1426 0x5bc05283bf116a 0x1f64204800a837f) (w 0x5bc05281bf0383 0x7020b7c0590052 0x25ba0dfc0a50052 0x6fc509894f00e6)) (q (w 0x36413a8044837f 0x6742b9404581aa 0x7040af81688383 0x70e106813b1426) (w 0x413c2a18b431145 0x1e3c46f41d58a7a 0x7542658abf0d4a 0xdfc0ad824711ba))))) (q (q (q (q (w 0x3a8c32d87dd0f02 0x5a423982f5197e 0x235c43b85971f6e 0x1094291415b91b6) (w 0x3abc46f41d5810a 0x75423c86650cd6 0x78c0798541079e 0x2c46b820702b6)) (q (w 0x83446d88c5008a 0x1f641df88b50052 0xac0b781bf0386 0x56e02c807b078e) (w 0x2c0eac19b0f9d 0x1ec3ec8029041a 0x6fc0e1815b0b5e 0x56e02c802b02de))) (q (q (w 0x35041d18b3d0d21 0x22d4014800b041a 0x2a20ecc7d9077e 0x3c44bf40a98fb2) (w 0x2b9427781e31d8e 0x764054819b03aa 0x11b4232846f118a 0x70c106807b02b6)) (q (w 0x164015816f037e 0x196c2ec8e3a8153 0x7941d186911906 0x132c27780f305ea) (w 0x8340cd83cd156a 0xac22883bf116a 0x2ad41e640f18fb2 0x76601584f902b7)))) (q (q (q (w 0x6fc01480f10015 0x6fc0e188c50fb2 0x2a402c802b02de 0x66c3098d5081e3) (w 0x3c40b4815f03b2 0x8340df81c30152 0x2a60b780590056 0x248a078c19d14e1)) (q (w 0xfbc27785e90772 0x237456c8da100da 0x2c240148337135e 0x1fac312813082df) (w 0xb444868a2d0d2a 0x82c4f9808502de 0xefc45a800b0336 0x4ec014820d01e2))) (q (q (w 0x66c37b41319612 0xa40058029041a 0x2ea20b7cb090276 0x2448080af07d6) (w 0xa4098816902de 0x12aa098cb090276 0x82c00486650cd6 0x6740158b090276)) (q (w 0x16410680a902de 0xb4c1508e3c837f 0x23141af88df07b6 0x1a9c3288cb710c2) (w 0xf3c29f85410a86 0x3a8c3db89b1090e 0x8f447286b711f2 0x235c1db8205183a)))))) (q (q (q (q (q (w 0xe8c04283bf116a 0x193c0f181e70662 0x11e4262849d00c2 0x82c02b8063037e) (w 0x2c2409d820d033a 0xac02c813102de 0x23d452341c38152 0x131460e81c31692)) (q (w 0x18c00481bf08f2 0x15c0f181e70662 0x4c4584813b0416 0x2a40b7819d0056) (w 0x24320dfc059041a 0x23744d782d10d2a 0x33dc4b68dbb07d6 0x78c08681bf079a))) (q (q (w 0x82c45a808500ae 0x8340b7819d077e 0x2a40988b090276 0xf3202bc02b00b2) (w 0x33dc29e83e50436 0x248c09d8029041a 0xb44349890c82df 0x6fc4938496837f)) (q (w 0x11dc238899311ba 0x5bc00581d508d6 0x15c07883bf116a 0x2a4584813b0262) (w 0xac014820d00b2 0x2d241e58a7a80af 0x3f4309405989f2 0x1641be40a990c6)))) (q (q (q (w 0x272c7fd876e80b3 0x237c707842d0f62 0x2a4005806f00b2 0x132c2998c551752) (w 0x37843ac849d041a 0xf3c46b802b11b6 0x504207802907f2 0x1e7202cc05720d2)) (q (w 0x235c01588db093a 0x2ebc1be40a9879e 0x159423780a911be 0x16429e8a8f1246) (w 0xfe402b90690282 0x10e202cc40f0052 0x15c1e040a98aca 0x138429d405980b2))) (q (q (w 0x4c64e388de81e3 0xf342368e5f03c5 0x8344318a67019a 0x237a0b7c103026a) (w 0xf3c27d41bf8f3a 0x3f402c85408387 0x248c489847103c6 0x83409a810302de)) (q (w 0x15c6f0875920d2 0x1c1c08586d080b3 0x2cac08783a3037a 0x17e43ac820d19aa) (w 0x15942b188a10056 0x23720b7c05720d2 0x37b44a685590262 0x33a40328b5d05a2))))) (q (q (q (q (w 0x8340de8d0702da 0x235c46d88c520d2 0x1966f0875900de 0x1d1c1518ec305d5) (w 0x2bcc0a482650676 0x1c3445a88f91aba 0x239446e80030c0e 0x4c466980388263)) (q (w 0x12740b780650746 0x228401585f9118a 0x11c46b8e4511c2 0x378401480590016) (w 0x239448985630a86 0x41a4491846f0aca 0x2f3c0df403980ae 0x12740e18038808f))) (q (q (w 0xe602b88a111ae 0x4540a084131169 0xac2fc84f90a7a 0x11bc02380571142) (w 0x103c1fc83cd08ca 0x236c834849d079e 0x15c02c802b11ae 0x384a023c0390052)) (q (w 0xac2fc80599bda 0x14fc08a80571142 0x2d7201cc0470072 0x33a47fd803d05be) (w 0x41a410681bd03c6 0xa4005806f0056 0x1fc02b8de10eb2 0x41a408689f300ae)))) (q (q (q (w 0xf2c26080570eb2 0x1d6201cc0390792 0x3784834894f02a2 0x3542023c03900ae) (w 0x2ea40de81eb019a 0x2a6c001810f0746 0x83445085f9008e 0x12e425d802b0052)) (q (w 0x1b43ac894f021a 0x41a46f084b51246 0x1d62001c0570072 0x195473d40399752) (w 0x1960bd89d8808f 0x15c01480ef0781 0x4c6277853c819b 0x78a066c0cd11c9))) (q (q (w 0x4d4640416d9752 0x35401e8ffa82df 0x78c0f58ce9037f 0x8343978ea48387) (w 0x7566f0875920d2 0x75400581350261 0x41a42b2802902d2 0x1d645b88ba88263)) (q (w 0x3acc45a41d58262 0x4540a0835b03b3 0x354447989010de2 0x2b9c1e3803f1762) (w 0xa409881d502d6 0x41a42b28de10eb2 0x39944be4131841a 0x22d4759835b169a))))))) (q (q (q (q (q (q (w 0xa448081150282 0x299c2c3416b8aca 0x4d408189f31afe 0x37843ac802902d6) (w 0x3f6a0b5d0690aca 0x27cc29e83cd01fa 0x2cca0eac1350206 0x14f429f8b49079e)) (q (w 0x8167fd81bc83bb 0x196c41e81dd02ce 0x3a9446f803d0bb6 0x2dc40ea800b195a) (w 0x37843ac802902d6 0x4c4834856511ba 0xc066820d118a 0x4c421c802b00ae))) (q (q (w 0x41a42b288c50056 0x33606680570006 0x6da098c56314cd 0xa410682bd0166) (w 0x1edc3e88aa082d7 0x5ac23c842511f2 0x236c2a088d7079e 0x7ac0bd80fd19ba)) (q (w 0xf345d4807b03c6 0x15c015820d0262 0x27cc09a80090006 0x15c6f08103019a) (w 0x2ea207ec0570eb2 0xac3ac81691766 0x4c602b80cd00da 0x71446285931141)))) (q (q (q (w 0x5ae45a80570eb2 0x14f427c810d0409 0xac106814118aa 0x15c07e8de10eb2) (w 0x5ac47041b78262 0x33a46c8416b836e 0x75616e8f770d26 0x6f40bd83a315d1)) (q (w 0x173c11e41bd83c6 0x5ac0ea81bd0216 0x1bc4628003041a 0x1d6401480fd0016) (w 0xac09880571bc2 0x5ae0db88b5019a 0xac001820d0385 0xa407e800b00de))) (q (q (w 0x4c402b8de10eb2 0x85c2538558836f 0x3fec69282df11be 0xb44042806300c2) (w 0x8340b380dd01aa 0xac46d88c50006 0x1bc066806d11ae 0x378401480fd0016)) (q (w 0x15c3ac81b702d6 0x3741398176819b 0x8340668ffb007a 0x3f4005806f0006) (w 0x15c3ac8de10052 0xf3415c8fdc819b 0x36401e803f047a 0x3346838ce901aa))))) (q (q (q (q (w 0x4c40db810b021a 0x1d646f0800b00de 0x15c0158029041a 0x3b62066c0fd0006) (w 0x83468381eb19d2 0xc5d48de10eb2 0x2c037802b0ac6 0x37843ac802901fa)) (q (w 0x237a06ec057019a 0x11e432a866514aa 0x23144e18a590072 0x235c6f0875900de) (w 0x236c00187af00c6 0x157c2b183cd0056 0x33401480fd0016 0x1bc06e81bf00ae))) (q (q (w 0x3f43ac8de10016 0xc02b8029041a 0x3fb2001c05720d2 0x2c01f8d7b00c6) (w 0x29fc55c8617182e 0x8340d484eb02ae 0x37843ac90690052 0x5a40f3402b8006)) (q (w 0x8340d284f500de 0x40c39840398006 0xa4005896b0342 0x15e3ac90690006) (w 0x378401583b30071 0x544001875900ae 0x341a01cc75920d2 0x3760b480cd8766)))) (q (q (q (w 0x24014806b0f5e 0x15c03781a50056 0x1ae3ac80031bc2 0x3f608583ab03c1) (w 0x382c086894f01b9 0xf402d80d504e6 0xac1498061047a 0x6946f0806f01fa)) (q (w 0xc834875900ae 0x43470540dd841a 0x34c2278273129e 0x172085c03d01aa) (w 0xbc0b4810d150a 0x8f41d781e703c2 0x37403580630216 0x694037803901fa))) (q (q (w 0xc106802b00ae 0xae6f0875920d2 0xbe1dd83110741 0x2a9400581a50526) (w 0x83411d8079075e 0x1d6483480030052 0xba01cc02b1bc2 0xbe106800301fa)) (q (w 0xba02bc14118a9 0x694004802b0766 0xbe00190690eb2 0x91c46e89e51765) (w 0x105c02b88b513f6 0x1d648348003041a 0x332015c02b1bc2 0x43401583cd08da)))))) (q (q (q (q (q (w 0x35416882731c16 0xa04034806100b6 0x3f411e803d005e 0x41a4001820d034a) (w 0xae01c8de10eb2 0xf468d82731c41 0x40c07e81e3047a 0xac00581a1026a)) (q (w 0x41a40018029041a 0xae01c8de10eb2 0xf3411e83010209 0x4d40818a67007a) (w 0x2c4918d510342 0xe4015806f00f6 0x83483487591bc2 0xc1de80030052))) (q (q (w 0xa604b871a8007 0x17c422886051845 0x197c14c85d90c9e 0xae12380712072) (w 0x14c42fa842515ad 0x2bd429f84cb079e 0x20f447c87d1028e 0xac45d402f8cb6)) (q (w 0x237c017854310f2 0x91c32d82bf107a 0x17ac45a88d711b6 0x34a41de83bf0006) (w 0x51c105819f02f6 0xae00580a10446 0x2bc2a0802d1b99 0x237447c83f50fa2)))) (q (q (q (w 0x5ec0cf802b028e 0x28469482230416 0x2c82015c00b028e 0xac462402f8cca) (w 0x3edc7ed402b877a 0x11cc0f1403988a2 0x1a546dd83cd00f6 0x237a01ece45060e)) (q (w 0x320c46b88db057e 0x179c07988c50072 0xcc0038c811afe 0x1024052819b0446) (w 0x2fac24340338286 0xc46b88bb16be 0x238401cc8f90f6e 0x1024052808500af))) (q (q (w 0x134c0b6405b8286 0x16c01e8ce7018a 0x88c1df84e301e6 0xcc0a184090336) (w 0x78202dc3bd0056 0xf403d8e31064a 0x19bc717403d82b6 0x4248278e45159e)) (q (w 0x1a52030c103020e 0x78c18780c512e6 0xf428a851703ca 0x88c03081010f66) (w 0x66c20483bd077e 0x16c02b81430a7a 0x29404283bd0066 0xae01581430812))))) (q (q (q (q (w 0x442019c4bd0089 0xcba01ec2231226 0x11675586f104f2 0x35416f868d065d) (w 0x3b3202bc04501a6 0x45400185971d66 0x1f641df813b1936 0x16e1de884d0056)) (q (w 0x88c5fc85130381 0x16c275802680c3 0x2400680610a1e 0x16e01587d90276) (w 0x147c520844f0161 0x12ec5d48bf90b1e 0x16c01984bf1c8a 0x27400283bd0446))) (q (q (w 0x1f6409d806f033a 0xf4019405b8056 0x27400282230a6a 0xce3ec813b00de) (w 0xefc111805700b5 0x4ec037809d000a 0xf601580330fb2 0x3bec3fa82b5205d)) (q (w 0x16ac013405781b2 0x2400680611862 0x1f2c04040278fb2 0x30c437e806d0caa) (w 0x2ea45fc81c10a3e 0xb44013853b081e 0x15c24e8033022a 0x240ce83bf013a)))) (q (q (q (w 0x1bc11187d90276 0x1eac0ec88c4804f 0x34c0208ba90382 0x14186802720ca) (w 0x2404e806f022a 0x1f6409d8c9b0446 0x1fd48324027877e 0x3be454f40418472)) (q (w 0x11406982b51ff6 0xf4020902f004e 0x674037813b0066 0x14004809d0fb2) (w 0x88c1df83bd0056 0x14fc6dc8540804f 0x1244392865a8057 0x4e407a8e0a8067))) (q (q (w 0x155c5f4403d8206 0x207c607821c8083 0x1d543cb83e0808b 0x16e0bd8b1080af) (w 0x18643c8c5b1421 0x20cc35e831b0bad 0x9946a140638f42 0x1ae31089b680d3)) (q (w 0x236a03cc43913a2 0x1a72040c5f91bee 0x91c38c834705d2 0x2862f18422813b) (w 0xd140fd80110299 0x1cec3c087dd02c6 0x31043e387bd031e 0x17a008cb690b86)))))))) (q (q (q (q (q (q (q (w 0x21e447c857b0f8a 0x2be30386de80bf 0x58400781cb03f5 0x1ef44a9873b0fba) (w 0x170c4ef80110f8e 0x1a5a007c36516d2 0x4670d87211d1a 0x1f1459a83ff0dcd)) (q (w 0x2c647c858110f2 0x31617a84d51195 0x2bc47ca843703f1 0x33647c87d10e8e) (w 0x36d2069c7c1167d 0x35630286df0eee 0x239a06ec12b0985 0x2c420d8af11556))) (q (q (w 0x3f63d08eea81eb 0x1ac2080c4af10f1 0x152c59741058d92 0x37945ca88ec820f) (w 0x30cc3328c5e8213 0x3b44651410b8ad2 0x4c65a885e08223 0x4d6101847d0451)) (q (w 0x2eac536823905c1 0x197c4ea8ff31c7e 0x50e263901a8283 0x2220a3c9a7091d) (w 0x17e431940898a86 0x17747a28934829b 0x165c46f87210fde 0x33bc4c38c890252)))) (q (q (q (w 0x231426a8765155a 0x17ac0a6800311b2 0x1f143a389c31396 0x237a0b0c8db11f2) (w 0x236423d80a11cd6 0x53446281930006 0x235c0a6c8db02c2 0x251c07a88d882c3)) (q (w 0x289c08a8085011a 0x64c07ac5eb0e92 0x58e0b0814d118a 0x291a033c06711b1) (w 0x2edc5d48701076a 0x5ae3df849882cf 0x5b617d8f670ee9 0x11220cdc9f70b69))) (q (q (w 0x16b45d48a2d1a02 0x178c25b819a833b 0x1f34498419b8402 0xc64072816c834b) (w 0x389471e8a270e92 0x58c19b819b11be 0x586462819302c2 0x5840b1c1ed0781)) (q (w 0xbfc437823c82c3 0x66e2f180090896 0x21da0dbc75d12cd 0x21451041bd823a) (w 0x6fe3018499047e 0x3520b0c16111b5 0x365c63c8543047e 0x197c0a140d580da))))) (q (q (q (q (w 0xca40618e908287 0x38f409984dd0746 0x237c0b587af013e 0x41a403f81430a96) (w 0x12ec78a820d1f36 0x231400188d909aa 0x378446d85f911ca 0x53446b8fe903da)) (q (w 0x3864245409f82c2 0x27c061cf9b00fe 0x235c0f68de11fd2 0x3dba04fc14d02c2) (w 0x125c2498085079e 0x239436a8f95084a 0x236c26a85f9118a 0x37840a688d70976))) (q (q (w 0x27c45a812b03da 0x27e0b0800311b2 0x235c04f80c30eb1 0x7b40a681611bc2) (w 0x30e798871a813f 0x358a0a1c0851a25 0x5364a38a810896 0x3d60c9847b01e9)) (q (w 0x152c0b0c06d11b1 0x151c02b416b8a86 0x3b5c0fe8401002e 0x3a8c4a987410de6) (w 0x23e43e8853108b6 0x235a00bcdf709aa 0x7062fc80578c66 0x1b401085430285)))) (q (q (q (w 0x3d607a88da8287 0x54a0e1c1c1118a 0x236425381f10b32 0x3a8c4a987650006) (w 0x1f1400188d90fa2 0x235c04088f90f6e 0x70c46d800311b2 0xca4786803c8103)) (q (w 0x32406381030a16 0x126c24987af129e 0xc42a58b35079e 0x236410688e51bc2) (w 0x3e5443b84250006 0x1f143e88115023a 0x17e42f588f9002e 0xc46c81ed0eb2))) (q (q (w 0x238404088db0386 0x3b5a00bc8e5013e 0xc46c803d8a96 0x236400b88b50256) (w 0x236c47281c30006 0x2061fe806c802f 0x21408a812b0839 0x189a063ca270e92)) (q (w 0x2144a38499022a 0x150c2f188df036e 0x17ac03683ef0102 0x17045584081866e) (w 0x23409187130992 0x236451387490126 0x17e446d80170102 0x70404f88e1118a)))))) (q (q (q (q (q (w 0x20406388b48103 0x20646d88c50382 0x37ec5fb873704f5 0xd42063c7110bc6) (w 0x14aa064c4b500e6 0x18c40f9808f15aa 0x152c02184750b32 0x1d9465f87dd094e)) (q (w 0x254c47c87c50fa2 0x235c00188d91d46 0x239404f88e111b6 0x40c38741538102) (w 0x66c00582090266 0x32438880c7049e 0x1d64001820d0062 0x3266f090690bc6))) (q (q (w 0xdec04289631285 0x32445a812b1c26 0x7b42f18de10a96 0x239404f85f9002e) (w 0x54c040800311b2 0x14b426b816c813f 0x389471e81f30632 0x23642f583370e9e)) (q (w 0x3a8c39589b10006 0x23ea064c8f90f8a 0x115423a810d0b2e 0x126c5bf849d129e) (w 0x384c1bd80850932 0x152c06488b50256 0x1d6410690691bc2 0x32fc3ee88df11b6)))) (q (q (q (w 0x27c00188d903da 0x17e446288e502a6 0x22200bc0170102 0x23e443c89530f6e) (w 0x28c46bb40819d46 0x26d41aa8d751bf6 0x2262f1837d005a 0x1834042849d0df1)) (q (w 0x5344c985430ac6 0x111c2d1806d07de 0x32744db8434813f 0xf4c0bd8dc08193) (w 0x235c0f68ded0c66 0x133c49a410d802e 0x1e8c2ee83e30d72 0x6c69587ef0f52))) (q (q (w 0x1f743db89a71296 0x171424f8cbf11f2 0x235c0f68ded0c66 0x18d42f5810d084a) (w 0x19cc00dc8e5118a 0x8fc837410d802e 0x5c0448918829b 0x22600d810d1176)) (q (w 0x178c04480f71231 0x5c08688bb0036 0x152c7628f188037 0x239404f88d9003e) (w 0x22600b801b006a 0x183424e817b0285 0x1b41f789930ac6 0x2be42e1409f888e))))) (q (q (q (q (w 0x4ac3ef817b0b72 0x15f404f88d90a96 0x23940f68089116a 0x6e00b801b088e) (w 0x1bcc296854715a9 0x63c0c5858f0996 0x1f143a3874102f6 0x1284627408991f2)) (q (w 0x1d1c3a0808902f6 0x124a044c8f90f6e 0x6e2086c3e70972 0x30240068143806e) (w 0x43460b892f0092 0x2b7c0634153888e 0x40120cdc5e304a6 0x1c14690825117ae))) (q (q (w 0x178c56f8711018e 0x8f20cdc19b08fe 0x37845c884c71e66 0x6c0f687590b56) (w 0x50c00541b9802e 0x10946048d390b16 0x37b40448485022a 0x7b46f09069041a)) (q (w 0x236446b88f90f6e 0x6e447088bb0006 0x231400b85ab1c46 0x6c0f688e50eb2) (w 0xc106801702a6 0x6c6f090690eb2 0x6e40cd408983da 0x388c61b800b006e)))) (q (q (q (w 0x1d6410680170b56 0x6c0f68de120d2 0x2edc4db401b8112 0x2e5408489088113) (w 0x50e1da823c8213 0x50c1e48bb71829 0x54e2f48b81098e 0x6612f80191ba5)) (q (w 0x2edc5c08353158d 0x12a4040419b8bd2 0x118c623882a8103 0x25a400c8a208373) (w 0x37b42e2818f0316 0x17ac0f683370c66 0x6675189b111ae 0x165c5ca808911b1))) (q (q (w 0x132c2a58dde8113 0x2e040cd8ac711b2 0x1f142f480170112 0x1f7400c88b511f2) (w 0x231447288df197e 0x23c79840898036 0x1f5c3aa8d0b0ba6 0x2d7c6f285530372)) (q (w 0x6445a808911c2 0x17a400b8571134e 0x235c46f88e5118a 0x1d1c65f881b0fba) (w 0x6600d88f90f6e 0x8fc5fb8c1702a5 0x17a45718ded1442 0x3a8c4d888df118a))))))) (q (q (q (q (q (q (w 0x132c5f08eb48113 0x23e43e281ed1bbe 0x1d6a0a9c00311b2 0xf640a7824b1cfa) (w 0xb54214843107a2 0x33ec51084fb05ae 0x37b447088bb12d2 0x152c0a988b50112)) (q (w 0x6400188d90eb2 0x23e475187b71362 0x231447288df11ae 0x6c00b85eb03da) (w 0xd40a2800a8033 0x13f43eb40899632 0x3b0471241459052 0x3584521817b084a))) (q (q (w 0xf9c0ef84cb0516 0x296424e81bf079e 0x39042a589b10f8a 0x236475188f91386) (w 0x237c46285e90112 0x248c24e8c1882a7 0x3542a18c9b10f2 0xdec78840d580da)) (q (w 0x13242a58ca3093a 0x3a8c4a980d511b2 0x6400d85e9002e 0x54c45a88e5118a) (w 0x6c47280170032 0x66e1d18e3c82a7 0xf9c29580e303de 0x26c43e281bf079e)))) (q (q (q (w 0x8342f48ea311f2 0x40c071c00311b2 0x152c25d8f150016 0x236483487591bc2) (w 0xd40f681530006 0x239446280170032 0x7e20a9c01b11be 0x4a40a7808d031e)) (q (w 0x6fc1e7852b03be 0x132424e84af095a 0x23e43e288e50a96 0x305c273858c829f) (w 0x38c25c894f1286 0x41a43ac81030346 0xd40f6801f029e 0x254c4d885e91b62))) (q (q (w 0x152c12d88611d46 0x238465f87dd11ca 0x8fc30140e391be 0x38c45a837b01ba) (w 0x2364751854b0f02 0x231447281531b62 0x6c00b85e90032 0x2994754879a8033)) (q (w 0x13ac5f889b70132 0x13ac6b18ad881c7 0x5ec0ab414f806a 0x54e2c0881f0b2e) (w 0x4a4251859f0f31 0x160424f817d02fe 0x26431985c51c82 0x6c071801682fb))))) (q (q (q (q (w 0x24944f340e38032 0x1aba0bfc3eb1af6 0x16c40f41bf8bb2 0x4ac0e0c54b00b7) (w 0x38e07188d68387 0x1f5c3fe85091749 0x160409488391e4a 0x32fc24f86330946)) (q (w 0x13242a5817d00be 0x17ac33a80e311b2 0x239446280170ae2 0x17e0f68ded11ae) (w 0x13240d984eb11b1 0x5c00c805f1176 0x17e0f68ded11ae 0x63c0c583d91ba5))) (q (q (w 0x2071c7410a56 0x38f471282a90632 0xb3c12f80e303de 0x1d1c3e289b10596) (w 0x23642a588f91d46 0x235c6f6805f0006 0x239400c85eb03da 0x237c462828b066e)) (q (w 0x1d645ca40018036 0x34e42ca85970346 0x23e44068989084a 0x23642788c5d0bb2) (w 0x401a814f003e 0x7b400b80190516 0x6c46f88e5118a 0x4540a9400182c6)))) (q (q (q (w 0xfbc27585430a82 0x214425401780da 0x13942e5800b145a 0x6601a84cb09e2) (w 0x22ba02fc5d91019 0x2362071c0010bce 0x126c24e83f11c82 0x297c64b8455092e)) (q (w 0x52c077414f800a 0x54e26583868297 0x7e2066c1230199 0x154c0204123858a) (w 0x154c5f440419036 0x129c5af8de5134e 0x5f60bd8e8882c7 0x2fb472682ad102d))) (q (q (w 0x2394462887706ae 0x20f413089c314b2 0xc7400088dd0cb6 0x207c06183668317) (w 0x395c02a8385054a 0x196c41e82610c76 0x118c4f041a3863a 0x68c15688171d0a)) (q (w 0x231418e818b02b2 0x9844e18a5911ca 0x446e865b107a 0x5ec60985f88317) (w 0x16442fc41a384b2 0x393446241b382f6 0x237c4ca89c314b2 0x38f41248d2a8397)))))) (q (q (q (q (q (w 0x154c36b87a30456 0x80c2c08e85080a 0x270c52c88dd118a 0xd820eac8df132a) (w 0x68e46282a70346 0x205c35d82ef09e5 0x7542cb8bed0346 0x237c130818b0396)) (q (w 0x239446280e3132a 0x196c41e867511ba 0x270c52c8ea30e56 0x37c36f418b8002) (w 0x39c38f82350c1e 0x45400986bb0996 0x207c0fc84f30d4a 0x1541c282a50706))) (q (q (w 0x2374462863b1cae 0x23e43a38cbf1072 0x270c52c865b06fe 0x205202ac8df132a) (w 0x101469785530f42 0x37e10185811d0a 0x15432a82ad1bde 0x270c52c86750746)) (q (w 0x223202ac8df132a 0x68c2fc81810b56 0x2e4a0d1c8c506c2 0x64c0c085a109fa) (w 0xa1a0eac597118a 0x35740fc801305f2 0x1e7c0ea881f15e6 0x37c5f6865d102a)))) (q (q (q (w 0x1540e586550346 0x1d1c33a88e5118a 0x2964751872b11f2 0x44ca818b1386) (w 0x236a02ac0e311be 0x12645578085144e 0x19fc2318f1c81bf 0x127426489e11352)) (q (w 0x17c41e7801d01be 0x239447086070fa6 0x20f465f881b11ba 0x17e200ec8d70cb6) (w 0xf3c4f48123131e 0x38ac33f849d01be 0x202a06fc607118a 0xa0446d85f912aa))) (q (q (w 0x192c3268425088e 0x38e47c87d1118a 0x74071865501bd 0x23142f3816311ae) (w 0x1f7446e88e511c2 0x23e43a38cbf1036 0x402a865b107a 0x54c0d940df8c6a)) (q (w 0x60444685ab14de 0xdfc462817b0bf2 0x38e4e18a590cb6 0x962091c1ed1bd9) (w 0x48c14580851992 0x20f43e983cf118a 0x237c07181f90cb6 0x37c47c8747132a))))) (q (q (q (q (w 0x15600088e500aa 0x37e25386091bc9 0x12620a9cc8501dd 0x7d4568418b945a) (w 0x68e2a584a71392 0x290438186a713ed 0x27341e641b38cbe 0xf9441b41cb929e)) (q (w 0x17945e98a2d019e 0x53e0a780ee819f 0xf9465d83fb0799 0x756067802b0656) (w 0xba43218d331ab9 0x132c36386b10d5a 0xf3c1f481df079a 0x127465c8afb0932))) (q (q (w 0x152c5ca845d0b2e 0x32fc3ee814b11b2 0x52e07788f90f8a 0x76632f8bff1511) (w 0x2ffc0ec849d051d 0x13ac372800a83bb 0x35aa0f0cc5d006a 0x3bc70f8b950e72)) (q (w 0x77627581dc81df 0x11742cb849d0869 0x109407741e3972a 0x1f043da87dd0912) (w 0x3be3a187450e7e 0x32464e8bc50829 0x79e22381cd0cbe 0x7be721892314f9)))) (q (q (q (w 0x1f7a0fdc0851d11 0x22d2100c1d302f6 0x52c0ea82059baa 0x1d245138115010a) (w 0x239446d85f900ae 0x15e0008055118a 0x289c47c87d10269 0x1d5c586413591ae)) (q (w 0x150c2ab85e1008a 0x41c597801d11b2 0x2394462805502c6 0x18d42fc88db11ba) (w 0x32fc40d87dd11c2 0x1bd200ec00100ae 0x4d404789a701ce 0x289c00988d716f2))) (q (q (w 0x32fc3ee88db0e92 0x812022c8f90fa2 0x1d2402a80cf029e 0x11446d8a27010a) (w 0x231447285f9003a 0x403c79840578002 0x371c3aa88b50996 0x150c2ab855302a6)) (q (w 0x23840838b2f11b2 0x154578804500ae 0x17942fc88dd11ca 0x231446d874911be) (w 0x400e88f90fa2 0x29bc2d581b2803b 0x23140bd8181111a 0x236465280ee808b))))))))) (q (q (q (q (q (q (q (q (w 0x239404c81dd03f2 0x235c022800111ba 0x7b41e08055003a 0x2d7c02089e0808b) (w 0x37b42884041997e 0x15400e81ed09d6 0x390446c88d711c2 0x11647280451176)) (q (w 0x322c38a87e10015 0x3a242238035109e 0x5d445a4057815a 0x24bc46c801f0996) (w 0x253c6d78dc91e32 0x5ec1e78057145a 0x111c7448a331cb6 0x15e05681ed006a))) (q (q (w 0x740008055008a 0x23642a58d6a808b 0x16ac53781570996 0x23140bd8181111a) (w 0x18cc47c87c511ba 0x402a801d11ca 0x4d60f080f681df 0x4ac45a8c5d003d)) (q (w 0x4d446c854b00b6 0x239407788d7006a 0x42f28055003a 0x4a422c401d808a) (w 0x214c1eb87650376 0x1f443e287b70e8e 0x153c423401f91f2 0x7cc04a808f1346)))) (q (q (q (w 0xc46c85310a4a 0x16f4216882b008b 0x15600188d907ae 0x23e1e1845f17d1) (w 0x25632b845f0cfd 0x7cc09480111df9 0x1edc02a89a3085e 0x196c41e88f90fa2)) (q (w 0x4600188d909ae 0x197c54182631c89 0x35ac008804480ab 0x23642a5801f0086) (w 0x1f1465f87dd0006 0x2d8a008c8f90fa2 0x1034703401f8062 0x166c04685ba8063))) (q (q (w 0x2141e783dd0062 0x22d40958e130fb6 0x1f4400888d7003e 0x236c2fc88f90f8a) (w 0x23942a5800111ba 0x4600e800311b2 0x315428c8cc304fd 0xec16f836f049a)) (q (w 0xdc0768329047a 0x3bf45b1849d1176 0x1edc08a81f3116a 0x83447c89a30fb6) (w 0x7b46f0906911ba 0x235c46c88e50a96 0x8f2018c003194a 0x16ac2638e1900aa))))) (q (q (q (q (w 0x401887588077 0x372018c01d03da 0x236446e88c5048e 0x7400f88b50006) (w 0x91c51040438002 0x2abc24c88df010a 0x25446f40458976 0x16ac667892f00fa)) (q (w 0x238430387090a06 0x377c2658043008a 0x1dec4d883cf07aa 0x1f7440d88390f8a) (w 0x23e432d8ea30fb6 0x23743ac88c5197e 0x23942a581ed1bc2 0x22d4008800311b2))) (q (q (w 0x400e8031003e 0x34243658e448003 0x3f3a008c65f12f2 0x294c6038acf140e) (w 0x3b2200ec61b0dc2 0x36cc2e7823d1876 0x17b4370401f8c36 0x7e30d801f1c8a)) (q (w 0x1c4459c8b0f1c09 0xc647185e30196 0x10e36283750dd5 0x2a2022c54310f1) (w 0x30ac21c405582d2 0x5941014095805e 0x33ac11e40a996be 0x3765b386c11dea)))) (q (q (q (w 0x3fca076c1a70f71 0x27dc51c9039055e 0x1edc528857a81df 0x31943bc412991f2) (w 0x7a09ac4eb0d82 0x7e30d80110bd2 0x199c37681d71d35 0x2e2c5cd84df0a42)) (q (w 0x26dc1e68b890d96 0x14e20a5cadf1782 0x1adc26587f30ac2 0x17642f486a10d4a) (w 0x2b7c615814a829f 0x252c4db8c128297 0x36720a9c3cf07d6 0x55e29e853f09be))) (q (q (w 0x94411e41639246 0x15ec50a887882cb 0x8020d3c37b02eb 0x157442a41b39256) (w 0x1b0c59841bb80da 0x75e2a581a683ab 0x6ca0eec4cb10a1 0x6ce22381e30a96)) (q (w 0x78630e8e2d0ed5 0x36a0f6ccc10e21 0x324401b827716b2 0x37d478d85fd1d2e) (w 0x116c69e41f397ee 0x21241e883d91bbe 0x14c47c87c50fb6 0x8062658ebe80a7)))))) (q (q (q (q (q (w 0x18aa0f0c5e303c1 0x151402942058996 0x1edc0c68cfb1932 0x14e09588f91c26) (w 0xbaa103c71f0f25 0x80a104c2d705aa 0x402047c4ad011e 0x5b40fc41018aae)) (q (w 0x207c3a380e50632 0x5b647c8e251c7a 0x3ba101c5010b01 0x165c0c442178bce) (w 0x29cc04285910996 0xf7a0c4ce89088e 0x4ac09381210f12 0xbdc1768a1a8437))) (q (q (w 0x1dec2bd83470126 0x24c17e421d8cb6 0x194a111c04b048e 0x26bc02882a30e3e) (w 0x48409381f50ed2 0x32fc40d808e8453 0x74c11181da811f 0x1cca0e9c9530f02)) (q (w 0x26e009809b0e2e 0x76e0968b7d1ff9 0x236456c870b0d15 0xbd42f5811503b6) (w 0x13c02f88448447 0x2884042809b1052 0x3a8c4d8847b067e 0xbcc174828b016a)))) (q (q (q (w 0x16045ca806680bf 0x28ba033c8f91312 0x1adc808422b85e2 0x15d42bb87270c7e) (w 0x9264e18a590b2e 0xa2c74a80bb0ed1 0x197c5e28aae8177 0xe3a064cc9d0192)) (q (w 0x1cac1778e7d0af2 0x152c5af424b9d46 0x1961408064849b 0x240d8844d1b25) (w 0x8ae1158e4c8363 0xe9c0c280291441 0x27bc75a80f9074a 0xa675189b105ea))) (q (q (w 0x2cbc2a9808f0ea9 0x274379408f8202 0x38447398131025a 0x18d412383d70e32) (w 0x196c41e8ea30f02 0x2b1c2cb888281f3 0x179462889570276 0x29aa098c0f709d6)) (q (w 0x19542128a431af6 0x17642f28e4d101a 0x296414580f709d6 0x2dc40dd40f79386) (w 0x27147b58b1e849f 0x395c1688a0484af 0x9661458e952032 0x37da12dc6070aa1))))) (q (q (q (q (w 0xc46c425f973e 0x36c0128dd084c3 0x29e0538ea0804b 0x24ba12ac4d504a9) (w 0x3572131c98f0d02 0x1bb20e4c1d10392 0x27ba0e8c62109fe 0x2e20e3ce25038e)) (q (w 0x3ff42f140b9817a 0x15340b040bd8bb2 0x98402041618a86 0x44504273860a) (w 0x9de2f3898e84eb 0x91c13cc3cf13d1 0x12742588861130a 0x181c32686550cfe))) (q (q (w 0x1da404d834684f7 0x65c0ca8247146e 0x20f413d828113b2 0x3a8c32d881b0f02) (w 0x238446d82f5197e 0x9d400088c511ba 0x239413b847b0bce 0x419c0278c0a8137)) (q (w 0xd7c1558b3b146a 0x1edc3e2882104c2 0x1040a482731036 0x235c65f88f90c0e) (w 0x18d446e88e11176 0x179c45788e50136 0x23c41e8f528083 0x18d4027c6070cb6)))) (q (q (q (w 0xa0c16a82c8811f 0x181c75180331362 0x91c0478261048e 0x18d446e88e511c2) (w 0x2362019c8c50082 0x1274516845d01e2 0x17c41e7860512f2 0x196c4c4883d145e)) (q (w 0x17641958cbb11f2 0x23e46e824701de 0x3eec2a180f11c89 0xb4424e89af1352) (w 0x32943028e0d12f2 0x20f451785f1079e 0x23c46e82470cb6 0x3bc2ec804111ca))) (q (q (w 0x1b1c7c1408f8066 0x25e424e8a2d1c0e 0x26e46e82c10c0a 0x26c46b82bb0e31) (w 0x10446e88e5048e 0x98401980ef0bb2 0x11141a04033811e 0x20e436d8db50083)) (q (w 0x17647518781197e 0x20f430382470be2 0x3044732408f8cb6 0x385204dc6f10dda) (w 0x5a2078cdf11a1a 0xba09ac095026a 0xba0a4ccb908da 0xbe0788c330b5e))))))) (q (q (q (q (q (q (w 0xf32078c3370781 0x5a65b88c2b1536 0x4b4389882f0d7d 0x65c1818509063e) (w 0x36b41a083471ce6 0xbd4123825f09aa 0x270c46288dd11b6 0x23e43e88ea30f02)) (q (w 0x320c212865b06fe 0x5a446c80a704e7 0x1b4c2f3898f15c2 0x12744c240a78066) (w 0x27442a1836b10f2 0x28bc2f883cf0c0a 0x32fc3ee88dd048e 0xe5c2ec865b107a))) (q (q (w 0xcc19b80f1014e 0xd6c04d88d8814f 0xd041a38543071a 0xbd41238b5f1bca) (w 0x237447088d71176 0x1e0465f87dd118a 0xdfc47c87b71d46 0x3e446b409b8cb6)) (q (w 0x236407cc8c511ba 0x29c04d8135826a 0x40ec139409b8066 0xcc36985e7131e) (w 0x29e04d82610006 0x30cc1ad811f10ed 0x9844e88d4b0a86 0x5242ec82b7023f)))) (q (q (q (w 0xcc19b80a7072e 0x320a053c09b0006 0x2146f681150432 0x2cec8338347084a) (w 0x238446b82f5048e 0x3a8c3c088c511ba 0x8342f388f90f6e 0x866053809b04c2)) (q (w 0x29c10c80f904c1 0x5f446d409b8136 0x15ec3a4881f010a 0x1e940bd8188814f) (w 0x11ec57089da81f3 0x62614486fa82fb 0xcc10cc32b13b5 0x862139c47b0136))) (q (q (w 0x30a4378421988f6 0x26a13bcc3303aa 0x9cc09a409b842e 0x2c2019c0330136) (w 0x26e47288db0a96 0x2394470824d11ad 0x21dc09d8038826b 0xdac0b5855b1f76)) (q (w 0x26a10bc8e1004e 0x152c09a8b5f03c6 0x26020f1c8e111ca 0x2c0428fbb07ea) (w 0x26dc1318bd90072 0x238432d837f035a 0x19c45d403989a6 0x223446d89bf13f2))))) (q (q (q (q (w 0x21dc45d87c2835b 0x134c4db803904c6 0x175c6da8115047e 0xdfc751878105ea) (w 0x1f7410b81ad0cb6 0x193a01cc033197e 0x1994554844100ca 0xe464d813b02c6)) (q (w 0x78c46c8217035a 0xcdc4728cbf0fba 0xcc00d88a10bd6 0x2d5c67d4039918a) (w 0x111c26588d70a5a 0x370c2d5858f084a 0x6240ed4065833e 0xc46d8b3f024a))) (q (q (w 0x1274413418984c2 0x4bc0e48e07111e 0x194130854b111a 0x98431a854b0312) (w 0x1f143db82f511c2 0x83432d837f11f2 0x22842f588c511ca 0xe601c80330036)) (q (w 0x26dc1d18421021d 0x2ffc5208e3f1752 0x1a9435084cb0d6e 0xdfc46280ef0bb2) (w 0x231417a83370cb6 0x2a0c5c8823c821f 0x2e5424e859700e2 0x1f7408788d90992)))) (q (q (q (w 0x43e4728039197e 0x3d820e4c12d0b8d 0x72438f88e51ea2 0xe8c1c4838b0506) (w 0x1a8426c86b71c7e 0x1e04395837f0d4a 0x17ac31a8ea30cb6 0x3bc2ec82f504c2)) (q (w 0xcc01c810f118a 0xdf433d880e8073 0x2b12087c5e3005a 0x1f1435b879703ba) (w 0x4042c08651161a 0x11ec4c788db11f2 0x4d42a585e30bd6 0x23642f180ef11c2))) (q (q (w 0xe400d88a1021e 0x1c8a0edc3370066 0x1e8c11f867d1ed2 0x26c411080c7199e) (w 0x16042cc859b1072 0x32fc7518101035a 0x263c57088db1c82 0x152c2f180ef11c2)) (q (w 0x6c450810f11b2 0xcdc64d80330072 0x14ac1e78d84818f 0x4d209bc115026e) (w 0x178c07781db018e 0x6c450810f11b2 0x231401c83370066 0x1e0402040c791ca)))))) (q (q (q (q (q (w 0x37ea020cea30ca2 0x104508823f0c0a 0x9bc60d40418bc6 0x43e2f1827d1bf6) (w 0xd6c64d813702ed 0x152c47c80410f8a 0x83400d88a111ca 0x178c077810f04c2)) (q (w 0xcc063800303da 0x235a00dc039066e 0xe62a18c7d16be 0xcba020cc331f59) (w 0x2fa035cf9f00d6 0x199c5c440c795c2 0x30cc0e886f0821f 0x52e0a7814a826f))) (q (q (w 0x2443eb818515a9 0x15140dc838d13a6 0x37944888cfb0a92 0x235c45d842516be) (w 0x1f742b8898f1906 0x23e43db8cbf1036 0x196c1bf814b11b2 0x6c46282f511c2)) (q (w 0x31f445d414f8066 0x10443b806b03ee 0x2acc310810f047a 0x1a8435b80390dd2) (w 0x3b4c0d8814f0bb2 0x1f741bf814b11b2 0x238417a8cbf0cb6 0x6c0198337118a)))) (q (q (q (w 0x1c0c5ec8b3c8073 0x1ae33285a70882 0x8f201cc03901e1 0x165c5878a231f3e) (w 0x43e5af8de50a86 0x9540ca81970445 0x235c06388d904be 0x270c3ee837f021e)) (q (w 0x236c17a8cbf0cb6 0x18d419b88c511c2 0x342063c01b0066 0x188c2fe85fb04da) (w 0x188427f8976821f 0x35cc60d864d08ce 0x8ec11b86671446 0x31e01c80c68297))) (q (q (w 0x16041b58027137d 0x132c35b87f30a86 0x2f435286a111b2 0x32fc32d87dd06fe) (w 0xcc46288db05ea 0xe406385d90036 0x1147e7403981e2 0x25e4008849d140e)) (q (w 0xe430d80711c1a 0x238201cc0330036 0x2e2440d8655191e 0x306c3028621197e) (w 0x11656f810f131e 0x23840c485cd0cfd 0xcc2f58635118a 0x23e43e28cbf1036))))) (q (q (q (q (w 0x306c302865b06fe 0x1e0c32a8665021e 0x52c00d8033066e 0xcc00d8337008a) (w 0x57c69d40458072 0x10636680411516 0x150c61980651515 0xbd435086b71566)) (q (w 0x98410688c511c2 0x23e43e287b70bb2 0x1141e0865b06fe 0xc769801b066e) (w 0x30cc0af40658072 0x2312063cc630dd2 0x31c35b86a105ea 0x8f43338b890c42))) (q (q (w 0xc769804100ca 0x11432d837f0bb2 0x10600d80330072 0xcc46280bd11b5) (w 0x31449a406584c2 0x2f632d837f0d42 0x196c1bf804100c9 0x2f2020c039008a)) (q (w 0x281c2ec813700d6 0x2c2435b8f59003a 0x25e40088d091bc2 0x186c038865f1c1a) (w 0xe400182610082 0x1652008c0330036 0x2764352817b0996 0x7632d837f05ea)))) (q (q (q (w 0x3f3c67183750479 0x13a465840399866 0x1041a883cc8083 0x36a400d40418012) (w 0x4600883370066 0x393200dc3c903d1 0x26547568e950cf2 0xcdc46e88e111be)) (q (w 0x20f475189b1118a 0x444e18a590cb6 0x18dc00e88da8067 0x24443ce84250c72) (w 0x206c20584011042 0x238447c87b7197e 0x11608a8254803b 0x19658e89b71709))) (q (q (w 0x73c04d80a50289 0x26a41b580b108be 0x36c40b5806711b2 0x32fc3ee85eb08f6) (w 0x1ae47088e50202 0xa446c82171119 0x3d4403588d7026a 0x1f7401985e911ca)) (q (w 0x3c47518781197e 0x4446f89ef1d6a 0x2e12035c8c505ea 0x18b2058c9b7132e) (w 0x1b443b88d9008a 0x20b42a1816110c2 0x2c446d82490b02 0x32fc3ee85e9185a)))))))) (q (q (q (q (w 0x1160bd88df11c2 0x73c3eb86571a99 0x379400e85050492 0x11446b88bb1172) (w 0x32fc3ee803300d6 0x238407889c314b2 0x27bc1d18eb50516 0x231417a801111be)) (q (w 0x2e2c27b8a6e803b 0x144c08184f6808b 0x1ae2d58a6f03ca 0x1c4c35c83ff0ea9) (w 0x36b459a8e0700fa 0x236c0cb8249032a 0x152c322887700d6 0x23e43e28cbf0fba))) (q (q (w 0x5ec17a865b06fe 0x200411883a880fb 0x2f680183210f26 0x29bc02280f303c9) (w 0x239405e88db0b56 0x1f444683a302f6 0x71c0e483a3111a 0xbd41458eb513de)) (q (w 0x17ac46288e111be 0x1e0465f881b0066 0xc10680111d46 0x257200ec01d04c2) (w 0xcdc4e28257064a 0x1b2019c01d0022 0x188408f40459272 0x3fec6c38ba90b5e)))) (q (q (q (w 0x2f2203ec6c11fee 0x326c2a188d9079e 0x23c597810713d2 0xcdc46e88e5048e) (w 0x231400e865b107a 0x2f647080011142 0x1af419d85030a59 0x1c8c02588351c4a)) (q (w 0xd7c16a83dd1432 0x152c4f48e7306c6 0x23c4948e950ed2 0x20e446e88e5048e) (w 0x3a8c3c089b1197e 0x196c41e88f90f8a 0x2314130801d0516 0x238400880bd11be))) (w 0x11f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644522015),(1,1761313),(6,14161666199),(7,20106399071014924861603669499260903446),(8,15772106807),(11,69823546725036846611693599),(12,328070587612533144686934891384009293815830),(13,9187559541275484659916),(14,131953878523959),(15,9187564043224971616371),(16,1040449725315358862),(17,136903090692231),(18,4726370954754116574936580775616654),(19,118208171581585),(20,34760565272969172463452189),(21,968387732626915470),(22,1058472920454586482),(23,1121525510368862322),(24,75264524660127114785833074),(25,1121528263778713655),(26,14698537099),(28,9187564043224837619865),(29,8892389109847496466546),(30,544998782938046486),(32,616565172294882412767007105138),(33,1121523862712033394),(34,8523364152535822884978),(35,1085481871217631337),(36,1058466873409659014),(39,36574212409956377234292768),(41,279801955150985975170978799630),(42,9187460451637449138290),(43,581901339779362822050015346719),(44,927828386737504278),(45,8080070268882895757334),(46,64080706283422559432220811),(47,314457298850149577337801145013354094641175),(48,8892123343588780605472),(49,289712426678033318798936170518),(50,616566683747358887126347874419),(51,1040445321496985632),(52,166030081343529),(53,542282421675042377043832676467),(54,127008090284239),(56,16174653495),(57,936862535705043083),(58,995413179554685074),(59,9187564034427402395801),(60,1121523315506872434),(62,75264155373921981725859873),(63,132505983500321),(64,968317352741691409),(65,616564870211051010642616639692),(68,8523413695980551921847),(69,1085497268072366281),(71,1117024664419778615),(74,1121525514597228658),(75,213860313350159),(77,74961444114493184276021280),(78,886458763679773548575596142614),(79,581901642010853766051817324575),(80,8892389116448660373618),(83,8670901992204095709206),(84,9186992021192653266976),(86,129207314276466),(87,13872496541113814548536),(88,75264487762128769931346074),(92,11142315350214878437393),(93,91277847448051572334321681),(95,1121523315238363340),(96,1121528813870309583),(97,16624648679265192862998538),(100,132506923524303),(101,1085496717980836020),(102,19109802600157536914409200847297896454),(103,614091105900292572029304561778),(104,1121523864255914168),(105,15533140412437671641110),(106,2765606863079965477694527868339474559001878560),(107,1121528812796502220),(110,9187564043225844342898),(111,58492806847479776049039024765580599323),(112,75264487744112722690883698),(113,6862706768207549816859),(118,986401031759044747),(119,132506923581626),(122,69823509795469320947761183),(123,4888640136615059691762176672751675),(124,708172734943746073946409402399),(126,35364179619045444489150503),(127,950359589014364275),(128,66528037380128),(130,115460869079154),(132,106394622792125093753053216),(133,9187537015030875889778),(134,1040445326933696657),(136,26296202859673312393682958),(137,136903694106717),(139,86871619887183),(143,9187523495978743554081),(145,13824679951),(148,4169356017258796933134),(151,10470162465),(152,3925268754930961743543497332287274093541998624),(154,1117024662808354848),(155,1121523314499977369),(156,55616380669045303061651592),(160,74962293205223455478489203),(161,1085477472903168157),(163,7139707789480872375356228272119831),(164,75264303276670885547319410),(166,1360200348372025386),(168,968391028410359922),(169,827013769789359056083864903711),(170,1540278906819895321),(171,8523382169133892862102),(173,968390482211733654),(174,8892389116448593272946),(177,8523382168583398432918),(178,1040430481513177223),(179,5030634338628354797874855768408179),(180,616566683599780431486799937651),(182,34458333727990772299718682),(183,8486470661086244921458),(184,954876934013198478),(186,7637843807622633086998),(188,1035947225468428422),(190,1121528814138835151),(191,4888632708974824096584567916773490),(193,391858252256043039),(195,8671010155020405497970),(197,1085484072321990798),(204,15704997931),(205,103911029956634),(206,72846304022958839898226845),(209,299615644871555431480852471835),(210,8634071641874446803142),(211,69823103431138356519755798),(213,71032878373021100350234738),(214,8855477606751744761888),(215,8671010164368804855922),(217,581898014790249660051473293334),(219,2312459644815663473045341129138190),(221,9187518998432672448654),(222,83568722436119),(223,134152364900451),(224,8080218887670598983702),(225,8080218887672142495775),(227,481917599077376029),(228,1396163716932059143),(229,7933054828629254611086),(230,1058466323385409650),(233,1072090532207288853195393327126),(234,1121513417552896114),(235,571990864525514653307196661782),(236,74962293205222907535048912),(239,1540279456911474758),(240,8892389116447519326322),(243,8892389115898971676786),(247,7933032308978427805810),(248,103367400738063144695619599),(249,22655951782511281075139767109197489874695722573969),(252,1288047087694594062),(253,1058466322848104463),(254,1288046537603203086),(255,132505849405495),(256,6567585888473581248568),(257,48384216555552),(258,36574212297353739012333590),(259,174273801043974),(260,34154331367639992252841990),(263,12765664863547799822362),(264,50031738740765),(265,10551947481160811274251),(266,391857153348198425),(267,871582331729448714674874818592),(268,1121528814138679482),(269,23576710133417695275835402),(270,2332742040212665789989130447609878),(276,32040334510305874335195159),(277,60154828196664102148691861537802240038),(278,100065759387671),(279,9187564034978701623374),(282,222104838832168),(292,465500215336639020521167863835),(293,34760565327021164353462314),(295,75264155648675650097758323),(298,75259875432023017860251670),(299,9187496464489939107954),(300,886456350919561797646399529015),(301,36574175471421784959795225),(304,704545),(309,9187564045975429071030),(314,16644522142),(315,9187564028380088311922),(316,13208765039629923311654),(335,508963386432938001),(351,1035886744274853947),(352,57181517660198),(365,4132304886632550826000),(371,128650578813027),(385,1558296054712647754),(388,100617327632498),(389,102816350888050),(393,837768498751094899),(404,55315034689386229911437448),(421,702620371849437243),(422,9150670557278186832060),(437,1585399019894145056),(438,1121528264047124661),(443,75264266311108648865300594),(445,8523328116583991533599),(447,3449203),(458,1103502319323422907),(482,220457719136328),(525,284757040001736913736574427158),(529,1085496717980942542),(540,136903963377778),(558,1585333595127021600),(577,26599578134329822517215302),(582,16376365165),(591,43435876941838),(594,1837530776011939919),(601,5866771764703640297614),(629,120410953375858),(632,120410684416114),(633,1053968764427460658),(637,43985767284767),(648,66196436765362096076742670),(653,4243233078742939418662),(654,31133049944347491539558414),(660,108203325485551235583762487),(662,1540279456911474710),(663,1540278906820018198),(667,1058466323049849032),(682,26901403531150036876476422),(691,75263491412736369298186390),(693,1121516715685077106),(701,17594266599438),(702,136351656951960),(703,16926990841650492131688462),(704,6174736416),(718,11437499269896189689875),(728,391843406298734606),(729,544998782937587741),(731,136905372663886),(735,12322906976431189925902),(738,43432857034774),(743,1085494517749325969),(744,4169378535256933785622),(746,9187473961886441472114),(747,30790016974870),(753,129208120270962),(755,15436898419),(756,15705333875),(764,119859249930267),(780,891425031574052344718489354278),(788,581898015048859899945064489075),(789,63473070155292609173970966),(791,8855486620552029077654),(792,27506272508047993652527118),(793,43432857034778),(798,136902956515442),(808,66528238829624),(813,420),(820,1058458625931321514),(823,1121528812594897041),(824,1098991022443438237),(825,1085496718316494962),(831,1657386792527921232),(833,1657386792527724592),(834,1657386792259289136),(844,9150670557277448773747),(852,134704335839346),(856,134154512908402),(857,1017933926604693618),(858,124258908258418),(864,16712114290),(867,16443416690),(868,16443154546),(872,1117027411990839411),(876,1693419988130267224),(878,1693419988130136120),(879,1693419987324829752),(881,1121528813870317737),(887,355814609279770649),(889,47834259308566),(909,213308745809960),(910,34456525915544702910005266),(911,222652312666118),(912,224851335921670),(913,1842038771873669164),(915,63779392602162),(916,8486475169634681413782),(917,3547451),(918,424),(926,75264487744112172197150889),(927,3383583),(928,1288072926217846806),(931,3514655),(936,218256548134952),(937,216059672625224),(938,213310893555784),(939,3187043),(940,10604478497),(948,56628540162062),(950,4169432579003291844622),(951,856711332602670283501880361034),(952,981902925864427635),(953,136903694680178),(957,3449143),(958,522480784801194034),(959,1292563332980850710),(960,3547447),(963,1035927979517337616),(965,10994750418568285085706),(977,224306009833544),(978,10551929453568162258970),(979,136903627546777),(981,118211795632242),(986,3481935),(987,3514703),(989,369),(992,3449175),(994,3514711),(996,12685107368),(1000,3514715),(1003,3431499767861029175324),(1005,396364600662482975),(1007,66196141802109452939427862),(1010,1058466323049701515),(1016,136904768463029),(1017,75264635322574959376261330),(1019,1360215734286155790),(1030,58830449360938),(1032,1630433372470599739),(1039,17594266632214),(1042,1121508469750571122),(1046,1585329197415661585),(1053,1657439569421631536),(1054,3449191),(1057,124259646742642),(1058,124259109585010),(1060,62128581705807),(1061,1040445877024571527),(1062,1302582),(1068,8892371096552592826482),(1081,963870386419859479),(1084,5906235424),(1085,1035941176207982634),(1097,1040445326866129038),(1107,1058459725509836934),(1117,16107814993),(1118,846820507706706249576388157522),(1139,224306345467980),(1143,846816880043695580120248672326),(1144,136353804386393),(1148,428),(1151,1080990366620844071),(1158,16107307057),(1161,14832836817),(1163,1360149212691685393),(1165,770202407363797126),(1166,1058459725644046478),(1167,3449209),(1168,1058473471284658290),(1169,119311441690777),(1170,72846304004942792456896626),(1172,13872496542763753201751),(1174,103371717906723774963310614),(1177,517972787932479526),(1179,136903963025522),(1182,3481959),(1185,9150666051479267770566),(1187,1040449725315334286),(1189,1504245711217672223),(1191,116562259992721),(1193,3547423),(1196,1360143716006101034),(1198,1121528264315601077),(1199,995414829023428760),(1200,114363101986887),(1202,968386083359498375),(1203,10551947470165694996494),(1204,1360145915297792014),(1205,842271545871089778),(1212,132506923630800),(1213,1085492317383893107),(1215,136903291977842),(1217,103909955985435),(1218,936862535235395729),(1220,3514721),(1223,1058470171944542394),(1226,128658296430691),(1227,120410416455834),(1228,3481903),(1230,233649442471950),(1231,120407194820742),(1232,1697887849535553558),(1233,463919145969901590),(1234,2810143),(1235,1585333594590093344),(1236,66526359715872),(1237,515045622238861879591110434838),(1239,56628540211214),(1240,3547439),(1241,995414828620832910),(1242,1017933926738837618),(1243,14832853192),(1244,1117010367546597430),(1245,2892119),(1246,75264303213621040587071630),(1247,14631010397),(1249,416),(1250,136904365719666),(1253,3416411),(1256,136904768684146),(1259,2941271),(1261,1121528814138654798),(1266,120410080764061),(1268,13208413754460270542886),(1271,58827899101234),(1274,132505111175335),(1277,3221569574),(1278,75264524642103368145567896),(1280,9187564045424532250829),(1283,101716705247376),(1288,66527433523256),(1289,118208171532426),(1292,1918659564040838266886),(1293,3947837442596651810822),(1294,1693419988129865753),(1295,3416435),(1296,1360145915297710094),(1299,409860003831472142),(1302,132505379938511),(1303,1612345298024710199),(1304,129207784136843),(1306,12618117938602933084182),(1308,132506923581610),(1313,120410617757896),(1314,986406529451647123),(1316,14765433011),(1317,846743254090383385),(1322,13355929156955451023419),(1323,86748065148955690476503062),(1324,3416427),(1328,1099010266179010764),(1329,127006882013353),(1332,517972787932512298),(1335,120410617389210),(1338,136903493386397),(1339,990912328102043782),(1347,1058466322848489614),(1348,9150670557827942711496),(1352,14564335804),(1354,968389382498336903),(1357,1121528264047395029),(1364,129207314784410),(1366,10551947481162623213590),(1367,1058466322915647686),(1370,118211594494102),(1374,123623216985036756824997898),(1380,569517102945257196904988704902),(1391,129207784661197),(1392,129207784562893),(1398,1121514518004048022),(1399,113260301123606),(1407,26297162157928485549760526),(1408,132505983983792),(1409,8486466158589753508040),(1410,50033617788953),(1417,1121523315976364201),(1418,1121520564311597170),(1421,1121530463808970968),(1422,986405980031524979),(1423,136904365981810),(1424,136905037152370),(1426,1121511768218574962),(1427,75263639121825537983979703),(1428,111611974221965),(1430,6145825153060858341837383464468486),(1431,4464625538324551630880),(1434,12618090910408166268998),(1435,1121528814205788361),(1439,12618554848791562485782),(1441,1121528814205984976),(1442,129206643695786),(1443,1053968764359983142),(1447,1062978718434410635),(1453,8892371096002165842064),(1455,62128313196576),(1461,120410818969754),(1463,1044962122311057585),(1467,1666466567536140370),(1472,1117025213437550707),(1474,9187559541275551695048),(1478,118207567044691),(1482,1585333595462623264),(1485,120410953392282),(1486,508956791510655001),(1488,120410818887794),(1489,1288072926284996630),(1490,931039717331005828323848421448),(1492,14832697501),(1503,8523332624586430890122),(1506,132506990485703),(1510,409845160357371918),(1512,113652751966364216383438932),(1513,124259244089458),(1515,124256962101362),(1517,121510733004833),(1518,31435871780642546117820438),(1521,1085496717980950733),(1525,118207567044679),(1530,103366957998188231465033759),(1531,127008761258150),(1533,4169360520858424303638),(1537,124257364779122),(1550,134156593627341),(1552,9187564045425673175154),(1554,12618090908207934595091),(1557,136903762043084),(1558,1121523315976560841),(1559,75264155635160452833616006),(1561,136903761952921),(1564,1121528813870399704),(1565,136904768413877),(1566,129207381745837),(1567,136903963140277),(1569,129207314784443),(1573,129207381631133),(1574,1121514518406955189),(1576,8523382168580378509426),(1579,1067469673812541582),(1580,8671010166567827783815),(1582,1017933924591100018),(1589,1121511768487010418),(1593,9187564037178060767346),(1594,9187564036628237844594),(1597,8486479672687237652682),(1613,136351656902713),(1615,25995004526041467670028294),(1617,10551929453568162258958),(1618,126458200178759),(1620,121510599155912),(1621,75263602214811197378969750),(1626,1058460275534569670),(1627,1085497268072366249),(1630,1121528812326559913),(1631,413),(1635,1117025213504659571),(1638,1666430276136091730),(1639,930967483754975380807849967688),(1640,113808983597127),(1643,1017931725836279922),(1644,120960038035644),(1645,124259378307186),(1649,1121523315305160857),(1653,1121530463137489065),(1654,74962256307208068395270259),(1656,1121517265575280754),(1658,12618090910408166268950),(1661,1504264403250921486),(1664,1085487371528036553),(1665,1121520564580032626),(1666,986400482003206258),(1667,8117414156033902870561),(1668,1121530463473434833),(1670,1121515066619011186),(1672,1085495068377948360),(1673,3246987262537337356302),(1674,205060126621702),(1675,9187564037178396377293),(1681,986407080079450226),(1684,968387729405624455),(1686,1824007878944710662),(1688,136905036890226),(1690,1117022462577901683),(1691,981904030141407378),(1694,28110587807869520008265734),(1700,128107668996300),(1701,136904768422002),(1705,1040448076048335047),(1712,120410617741466),(1717,12618036865563303231567),(1721,1058470170803470504),(1724,8634058125027780444298),(1728,986406526230118514),(1730,1040455772025569414),(1731,136903963148402),(1733,1040445877024710791),(1734,1121499673657581682),(1737,8080637785666051260531),(1744,8523413693780991590534),(1746,3800263490556664102922),(1748,1121525515335155826),(1749,990912327095312498),(1750,111829918476942290041921591),(1752,74962256293718162583183475),(1753,1121528813870252205),(1754,11437499272096421175334),(1757,128107534688406),(1759,127008760782983),(1761,120410080534685),(1765,1121528813870399654),(1767,1040450824827379878),(1775,12617969311018801094687),(1776,10604380193),(1778,1585329197416046624),(1782,13825720335),(1784,1121525511442636914),(1785,119853948723275),(1786,8523413693231168536710),(1788,9187496482084272898162),(1790,995415378779332754),(1791,129207784399021),(1795,66526628208720),(1801,17044175241230),(1802,1121515066552057970),(1803,8634112154473641828406),(1804,120958427046002),(1806,62870636635070971071570062),(1809,1058466873409249419),(1810,58827831918618),(1811,136903694557298),(1812,117110606110834),(1813,13577348635934797389872),(1817,12322906976431257542670),(1818,1121528814205984944),(1820,136905036882101),(1822,58827899101210),(1823,134156593750204),(1824,66526292607008),(1825,968391028141899890),(1826,132505379938449),(1827,990912328639144093),(1828,193528072994848),(1830,1630362445917470779),(1835,517973337956999210),(1840,1117012560395837527),(1841,9187564044872695849074),(1847,129207381893308),(1848,1080977172481056822),(1849,11437373171306787553299),(1852,927841589400092687),(1857,119311374590104),(1860,1058466322848104590),(1864,4462669911486872350414054800588938),(1866,11142315362309506523184),(1873,432),(1875,13355924648408021327914),(1878,13208922725544895602792),(1882,517972784979566618),(1884,136904030462136),(1885,136903225057464),(1887,7748434218219788238904),(1890,14831779872),(1892,9187564043226314096808),(1899,517963990832963606),(1901,1085495067438088337),(1903,968384431072100490),(1907,11437373169657520111647),(1909,1819518574713471015),(1911,118207768879242),(1914,1121528813064659058),(1917,72543223797119520225738892),(1918,12322888959833724805134),(1928,114363102445583),(1930,1040445877024596103),(1938,1751932692720738310),(1939,1121530463808970936),(1940,129206509478058),(1941,1085496716705767594),(1942,1085496717511073962),(1944,1751930493697449994),(1949,932355633516232839),(1950,1558295504352665629),(1960,1396182408629731369),(1962,109411771653780155100643355),(1964,1121531013564604623),(1966,13355951674954057474093),(1968,8195009592078595304595239553302568),(1971,222653185146895),(1978,1414189110893436978),(1991,1121523314298642585),(1993,1010267275345448851108805279782),(1997,1085494517682217105),(1998,1121528813870096557),(2001,9187577548526832779416),(2002,1121528812259319953),(2009,1058470171474780360),(2013,13825605647),(2019,11142315349115366932497),(2023,1121528813870317752),(2034,1085494517749383337),(2036,10469253151),(2041,132506923270320),(2043,1121530463137374361),(2044,103915392925853),(2060,13208386729564038815799),(2085,1058470170803527819),(2090,1819516375354712104),(2100,10604445729),(2103,1360200347767095334),(2104,8671005660219421368459)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c462880351425 0x7419b8217035a 0x23e44c48275011e 0x333a05ec8e50022) (w 0x18fc0ef86770a02 0x125c24c8425079e 0xdac24e84ad014a 0x152c7208135172a)) (q (w 0xa2c08080bd11b2 0x231400e88df11ca 0x23e44c487c504ea 0x270c52c8cbf1072) (w 0x315a05ec8e10022 0x298437e83cb08d2 0x31605288931752 0x381c34185970919))) (q (q (w 0x31448688610172 0x10fc5df40c584c2 0x253c44984b3079a 0x24b2063c0a502e2) (w 0x24344fd823f067a 0x1b6443b8605018e 0x1adc3638a1d0dba 0x32fc41c881b018a)) (q (w 0x23e43e28ea31362 0x9842a588df0516 0x1d442ef8f5c818b 0x31e3a5874d0eae) (w 0x1f5a078c2d91f8d 0xa2c52a863f0852 0x25a4092809681e7 0x195c33c80630eaa)))) (q (q (q (w 0x1944308850901e6 0x296475189b11422 0x31c10f40639386 0x18c034836506be) (w 0x31446b884901e2 0x296475189b1038a 0x237c450828b1386 0x18e130854b0bd6)) (q (w 0x3cf4296805f11b5 0x17e47c87d10f8a 0x27ec72686790db1 0x1ac419c85d90d6e) (w 0x32fc41c8ebf0d6a 0xba414589c314b2 0x27ec048820880d3 0x4b419f88d71442))) (q (q (w 0x1a4265852d00be 0x18c097888d038e 0x3a8c4d882610a96 0x237c14588f90f8a) (w 0x23c00088c511ca 0x238400880bd003a 0x150c089882c80c7 0x2a2034c36b10c2)) (q (w 0x3422047c8d71176 0x109424b849b0bee 0x393405286410caa 0x238446f80690516) (w 0x29642f285d90d82 0xf0447c89c31312 0xcc00e8337118a 0x2382048c01100c6))))) (q (q (q (q (w 0x740318091011e 0x29448687f6811f 0x341e0820b010a 0x5ec4d8820d066e) (w 0x3dd4174897f1c7a 0x393432a8d310746 0xcc2ec89c314b2 0x23c751872b11be)) (q (w 0x7403188c50022 0x150c03c88da811f 0x238446b8849085a 0x19545908597011e) (w 0x270c4068a591c9a 0x17642f288df0516 0x7400880630066 0x884035401d918a))) (q (q (w 0x73c46d888d01aa 0x96446e80670492 0x445088e5066e 0x20f475189b10516) (w 0x3ad40bd85e90cb6 0x7417a89ef0746 0xce00888df118a 0x236a031c13b02cd)) (q (w 0x23640358b950492 0x96446e406782f6 0x2234110806700c6 0x228401988d70052) (w 0x23e44c4828b0002 0x17a432d883d1362 0x239475187811ea2 0xbd44f783a31d6a)))) (q (q (q (w 0x4446f88c5003a 0xffc21587a28053 0xc0c35c8e070e42 0x9240ca8197166a) (w 0x1ac46d84d51b5a 0x71c2a581c9111a 0xa4106800304c2 0x1f443e2828b11ca)) (q (w 0xdfc751878111f2 0xe8c75a817b0cb6 0x237c46282f513de 0x18142fe40298022) (w 0x8fc1238a1111ba 0x326c43b8db50ab6 0x231419b85e90052 0x44751878111ca))) (q (q (w 0xafc06788d68053 0x16fa019c8db11be 0xcc02288d71f76 0x54401388db10c2) (w 0x2284462833701ee 0x237c47c87b70002 0x9e014801d0022 0xb4443080851c39)) (q (w 0xa2c74a80bb0ed2 0x20442fe4063893a 0x237430f89f50d1e 0x165c70c823d00c6) (w 0x23647208b95093a 0x23140388221004e 0x262400088a111ca 0x296475189b111f2)))))) (q (q (q (q (q (w 0x4400e88df1386 0xd2c46b40278052 0x236c0198e43008a 0x7419b80f70276) (w 0x237c00088a1118a 0x29da019c0290022 0x36c06c80371652 0xb444308085044a)) (q (w 0xa2c74a80bb0ed2 0x13c42c74045893a 0x362c01a899f0016 0x2e9411986bc80c7) (w 0x333c41887ff0c2a 0x235c4d383c50ea6 0x167c02288dd00c6 0x127422f8597137e))) (q (q (w 0x23642a58e41172a 0x19d4013888d0066 0x228447288c500e2 0x20e447c89890002) (w 0x237c75189b1197e 0x9e0148011003a 0x3b6c25d80251309 0x1d2c04b88d7004b)) (q (w 0x21405b8861043e 0x3a543b48e7305a2 0xa2c45088dd048e 0xce1308003041a) (w 0x10ec03184b71a09 0x1166e185ab033e 0xe8c32a8f551c79 0xa2c3638e290dfa)))) (q (q (q (w 0x298a031c9c314b2 0x28b47f28b5b1aa6 0x218405c8e0700c6 0x67470c823d1f36) (w 0x3a8c4d8804511b6 0x195465b404584c2 0x203431f823d0bb2 0x370c2d584251c32)) (q (w 0x50a031c9c314b2 0x19542ec808b196e 0x18c46d8a551d4e 0x714019804511ae) (w 0xa2c4508071066e 0x296475187811362 0xcec10040339386 0x9446b89a31ad6))) (q (q (w 0x3a543b482d1010a 0x237c14588e511ba 0x132c082402585d2 0x1c47cd805f047a) (w 0x1204510404585d2 0x203429681df067e 0x2f5c35885d90996 0x39142e7823d0d92)) (q (w 0x235c1a588db1742 0x71c1748025008a 0x152c019812f111a 0x9c106800304c2) (w 0x2284472807102b2 0x1f14462828b0002 0x237c75189b111f2 0x60148011003a))))) (q (q (q (q (w 0x984116820502a9 0x1c82012c55b066e 0x1e8c179804b002a 0x27bc71e89690592) (w 0xb4422f84070a12 0x1844d485810746 0x287450880251496 0x464d88770ab6)) (q (w 0xa2c47283370052 0x20e447c87c5118a 0x237c75189b1197e 0x6fa000c011003a) (w 0x19544f78e4d05d2 0x5638086fd0746 0x292431e8c4d0ba9 0x271412b8323064a))) (q (q (w 0x4dc61589fc804b 0x2dbc33586e304da 0x186c2fe826b1d92 0xa2c123822a804f) (w 0x20f446f88dd132a 0x4432d89c314b2 0xcdc2f28025118a 0x52012c0010022)) (q (w 0x270c52c88df1d8a 0x17a436089d10a86 0x2314012861b004e 0x400e8011066e) (w 0xcdc2f48026802b 0x9400e80010022 0xf1c6888c1c8023 0x1b044e8811f0053)))) (q (q (q (w 0x54012861b0022 0x26f2000c01d0002 0x3407040119366 0x2fc1e381ba802b) (w 0x6e1e5801a803b 0x9645081bd014d 0x22d2019ca0113b5 0xefc13a40458002)) (q (w 0x44264045808a 0x5a406688d88097 0x207c513801315c2 0x11ec45085f911b6) (w 0x179c4c78635008a 0x9446c4013918a 0x38541b8873d1866 0x223448e8df1047a))) (q (q (w 0x259c0348211010a 0x15c3a3898911b6 0xdb4462801311f2 0x228447080450782) (w 0x2a1c08680aa8027 0xd42238049136e 0x3ca4617891a804b 0x9405f824f087a)) (q (w 0x231407a88a08093 0x17e1b9813680af 0xf04011802500ad 0x35ca030c013008a) (w 0x30b458a8041114e 0x4c03085e31626 0x4e02283c10046 0x2b244a78cb50799))))))) (q (q (q (q (q (q (w 0x4e40818567007e 0x8c838800b0266 0x37843ac8003041a 0xa6201fd06906e6) (w 0x3ca425a80731896 0x41a4022805f0b5e 0xf0401f8de10eb2 0x5c2009c013008a)) (q (w 0x6c0fc8861010a 0x10944d880e3122e 0x23e440687471d46 0x228446f8199132a) (w 0x6e02288e10026 0xbe41d48093040d 0x84451384330cb2 0x395c71e8e250496))) (q (q (w 0x26542fc88db101a 0x237445088df0332 0x6c00988c511c2 0xd462e800a8037) (w 0x1062f280450046 0x231446f85f902d9 0x336c54d40618002 0x106020806080c7)) (q (w 0xb247b382d70469 0xf02033cda51442 0x228400d80130082 0x30b404480648037) (w 0x6c1e085e900ae 0x29ba00dc0450026 0xd4446800b09e2 0x5b4030817b0302)))) (q (q (q (w 0xf0401180010036 0x4c46f88c5008a 0x106184856a8037 0x15e69b8dfd0871) (w 0x8c01a80410015 0x17dc48981a48083 0x8f43b98d4b126e 0x2c7c4bf8b250692)) (q (w 0x1863608ceb0082 0xb3a00dc01b1141 0x1e4404687510486 0xbe417783a900ce) (w 0x26c40718e251c7a 0x395c32c85db1d46 0x3fa40e288dd0516 0x238400988c511be))) (q (q (w 0x66c74840678036 0x1ec46d80730326 0x17c0328ba9096a 0x8340228067185a) (w 0x41a41e08fe90006 0x17a446f88c51bc2 0x37e202fc01b0026 0xc2f2804100c6)) (q (w 0x33ac3388ff880c7 0x1b046c688251f1e 0x17c031806586e6 0x3fa4009804520d2) (w 0x4e45083c10036 0x6e2f3804502fa 0x2364440811d00b5 0x165c68b8c2b1866))))) (q (q (q (q (w 0x150c43c8581093a 0x474534887e80bf 0x236463d805b084a 0x127468b8c2b1866) (w 0x150c2c088790b2e 0x11ec0228013045e 0x8bc00d805f0516 0x231423d80450026)) (q (w 0x127468b808280b7 0x150c2c088790b2e 0x11ec0228013045e 0x34200dc05b0036) (w 0x17a46e585fb069e 0x30430d80c9163a 0xce23d803280b7 0x36cc7ce8f590e0d))) (q (q (w 0x17a4589823d0cda 0x16c6808d110066 0x186c23d822f1876 0xf04022801b0182) (w 0x864009401b8026 0x28b40d24033808a 0x2c7c66d817918e6 0x10468080330bca)) (q (w 0xf04011847b045e 0x14f2011c013008a 0x6c01140339956 0x1060ae8c208047) (w 0x352c680850d164d 0x186c23d822f00c2 0x8c02080dd0182 0x11400983c10036)))) (q (q (q (w 0x2cdc581401b9142 0x395c5348655084a 0x398c337823c8047 0x237c145802303aa) (w 0xdcc00188dd007e 0x37847d284bb20d2 0x1ec3f881ea8047 0x344401c823d066a)) (q (w 0x36cc7c78fcf1e4e 0x12ec7d280230c36 0x1d646f088c506e6 0x11400983c120d2) (w 0x4e025801b041a 0x150c1e7853f11b1 0x2d7c27d8129022a 0x37b446b88a115de))) (q (q (w 0x4c47088bb0026 0x6dc46f401b8096 0x23144508ded11b6 0x13ea011c0130002) (w 0x4c46b88a11176 0x98446b88dd07ae 0x6a01cc0130036 0x10946c9403f9bc2)) (q (w 0x1d0467d88db02f6 0xc4508ded155a 0x106462801311ae 0x37d41ac85d91999) (w 0xa043328b4e80b7 0x135402d823f20de 0x159c1e680ed11b6 0x26641b98003041a)))))) (q (q (q (q (q (w 0x98432d837f0e5a 0x445a8f8f0026 0x1d6483480450072 0x454020405f8036) (w 0x1cb43da800b00be 0x6c47088f90e8e 0x135431488da8083 0x4c1ac805b01f6)) (q (w 0x9841b987590006 0x41a400088b50266 0xad46548e6e80b7 0x2d1477d80d90cd2) (w 0x16c11f906f0502 0x159c0b983cd00f6 0x2409981030166 0xdcc3ac820d0082))) (q (q (w 0x196c1bf872d1332 0x445a8f8f0026 0x41a401f80450072 0xca418940098036) (w 0x94c09e803706b2 0x445a820d000e 0xa2c0a68602800f 0xfdc00488df0bd2)) (q (w 0x1cb44cc8f8f000e 0x1d6401f80390006 0x41a41b98013118a 0x114000801b116a) (w 0x22d4834875900ca 0x6c02280390002 0x1ca401940078096 0x261b9856500ee)))) (q (q (q (w 0x239c3d182031ad5 0x236477e8abd0946 0x1ed43e2818f0012 0x18cc24f811512a6) (w 0x1714751872d11f2 0x22d46f688dd000e 0x4c00088c511ae 0x265434f400984ea)) (q (w 0x128c69e850901de 0x21e42c085e70b42 0x287c2aa8d810faa 0x63c0c085f91e4a) (w 0x127c08a811902f6 0x2bbc31981171386 0x37b446b88c5000e 0x6e00488770026))) (q (q (w 0x237400d851d11b1 0x2446b8ded10ee 0x2362004c8a10026 0x20443c84fb0a4e) (w 0x4c46b84a915de 0x4c003801f10c2 0x8a00dc2750012 0x17ac00380130062)) (q (w 0x400d88b501ba 0x22840048275000e 0xb4402385ee8013 0x237c3fb85db1c9a) (w 0x127407788c5000e 0x179c46e83d71dfa 0x270c52c88f90f6e 0x3a8c4d8872d127a))))) (q (q (q (q (w 0x2446b809904c2 0x6e4508013000e 0x6c13a8013003d 0x1fc6394013800e) (w 0xdcc13b81d5078e 0x22d46f0801320d2 0x1c00082750012 0x15c58f40018096)) (q (w 0x261c08000800f 0x4e4708e2b11c9 0x200dc3ad0001 0xa5c0004023852a) (w 0xce4b580008063 0x201bc1b50001 0xe6400040398352 0x1060d08000807f))) (q (q (w 0x2022c3a10001 0x2414840478766 0x16e1dd80008097 0x202fc3bd0001) (w 0xe7c0004061873a 0x1961c8800080c7 0x2033c3930001 0xec400040698616)) (q (w 0x1de621800080e7 0x2040cc3d0001 0x1acc0004083987e 0x22e68180008113) (w 0x2047ce390001 0x1f9400040919c8e 0x2966358000812f 0x2053cc030001)))) (q (q (q (w 0x412c00040a99b56 0x2ce1ca80008157 0x205bc7c90001 0x2438e40b99bfe) (w 0x2f666b80008177 0x2060c0090f15 0x279400040c5948a 0x31e00482288003)) (q (w 0x1a92004c00903a5 0x48407280e71c2e 0x26dc66c8a42819b 0x361a068cab502b6) (w 0x23b206ac03f0b0a 0x152c458890317ea 0x36646c88bd1372 0x3564e280d5163d))) (q (q (w 0x39844dc84d50305 0x23e43e288d911de 0x37601c875881b7 0x22d443d81fb0ed1) (w 0x3b7c6c940e191ba 0xc601880c50afa 0x3164508aff1169 0x253c0428aaf079e)) (q (w 0x329406240e39d12 0x362062c8d91bda 0x236407181091376 0x165c5ed84cb0062) (w 0xf3432387010b2a 0x2aa45b58d350da2 0x16cc446403180ce 0x11c45088e511b6)))))))) (q (q (q (q (q (q (q (w 0x152c09580d281b3 0x34e46c88e5116a 0xf3c24d86471a69 0x91c3b489e9010a) (w 0x237447288b510f6 0x364396893d0502 0x21ea018c8e10062 0xa04039829d006a)) (q (w 0x34d41598cec81c7 0x392071c0e301cb 0xc601880e301b2 0x23fc3c389171141) (w 0x243439689fb1332 0x7e2018c2810062 0x334433f40c7818e 0x181c12380850be6))) (q (q (w 0x237447288b50ed2 0x1cb449e8cbf1036 0x193406cc65511c2 0x31c2bd40e390f6) (w 0x193432a8012818f 0x237445a80c70586 0x23e43a388a10c6a 0x38c009ccbf1036)) (q (w 0x237a018c0310bce 0x237447288b50a52 0xc4470872d127a 0xb0434d89288063) (w 0x4ac1238607068e 0x20e445088dd11ca 0x38e32d877b197e 0xc447088b504c2)))) (q (q (q (w 0xbb458283688063 0x34b41a3825d0f0a 0x1e940958ee7047a 0x5a446d88d90172) (w 0x37b40498e89123a 0x179c31a80c7010a 0x23e43a380310da6 0x91c450865b0ef6)) (q (w 0x2362072c8b511ba 0x46c095887715da 0xf3c28d821d022a 0x237c7568b470c16) (w 0xa7c123886101ca 0xc445088dd116a 0xc6470872d127a 0x11414081f10ed1))) (q (q (w 0x984095834705d2 0x196c3bd88f90f8a 0x1ac46d88dd048e 0x41a40018759008e) (w 0x39645a88a1041a 0x11c03540318062 0xc106875920d2 0x197c0338d3480d7)) (q (w 0x39e01885e71472 0x286c17686bb09e5 0x146c10e80cd024e 0x3ab4123860f1266) (w 0x237447288b511be 0xdfc396893d1142 0x39e07380ed8cb6 0x28e4211828101c1))))) (q (q (q (q (w 0x3cc43fe40e182fa 0x97410e828d0c32 0x1c4517823d0a36 0x22d446f8995048e) (w 0x24f433a88a111ba 0x39c36980e10e5a 0x31a070c0310bce 0x3e4a063c8f90e8e)) (q (w 0x49c133828d0e42 0x15ec4d78769019a 0x91c2f8865b06fe 0x2582066c72d127a) (w 0x39e4308b470976 0x100c1ef82691dcd 0x91c51785f10c32 0x31c2ed80cc81df))) (q (q (w 0x99415182da819b 0x36a078c9af0ed2 0x12ec7448499079e 0x3c4042809911ae) (w 0xc33a8de1016a 0x1dec1a382ed068a 0x91c130812b0cb6 0x1d443af40db916a)) (q (w 0x99415180510096 0x4ac4d7876903fa 0x276a025c63504c2 0x36c065804b0132) (w 0x1dec1a2834705da 0x91c47c865b0e8e 0x38413088b50256 0x12e46e80310bce)))) (q (q (q (w 0x19d46f080b501e1 0x21c07388d680a3 0xbb402880850132 0x4ac1238345068e) (w 0x196c3bd8261116a 0x384018804b11ba 0x36437f40319142 0x21ec57081cb0d9e)) (q (w 0x21400d890d0586 0x27ec14080128097 0x91c01885e70096 0x2382009c635018e) (w 0x237400988d901c6 0xd1408a862e8027 0x3134615835b0dd2 0x1bb2025c6cd0472))) (q (q (w 0xd6c75c86eb1a92 0x91c02588d91dce 0x1b34041865b0ef6 0x4c047866511ba) (w 0xb5c47040138062 0x2282025c24113f6 0x86a009c8b50026 0x257407640518806)) (q (w 0x4e01880130036 0x1cb205ac24713f5 0x4842ce40cb933a 0xa0416880b481b3) (w 0x237400d8a391fe6 0x36e00980310bce 0x21473c8bc50315 0xb4436782cb069a)))))) (q (q (q (q (q (w 0x3fcc71f8281011e 0x266400d8a390cbe 0xc42f380db0e5a 0x904061408f8026) (w 0xb342bd8285051a 0x30e39689990196 0x1ea440182e701dd 0x36404980990e42)) (q (w 0x13436982470cea 0x2d44d780ed1142 0x196c3bd872d127a 0x26458085b6809b) (w 0x1b4c4508083019a 0x13407682d10cea 0x23c009803111ba 0x14ba009c0e5116a))) (q (q (w 0x18c51c4031813a 0x34a4005404d8bce 0x28c45708169006e 0x9e401540378bce) (w 0x91c01b88e111ca 0x454396893d11ba 0x21440f812b11b2 0x13447c874703f2)) (q (w 0x7e46f6801302f6 0x4c0bd88f90e8e 0x24ca015c8b51142 0x24f446f901900a2) (w 0x23446e82470e5a 0x5ec40f863303f2 0x4c4508ea312a6 0x235a015c8b50056)))) (q (q (q (w 0x1e9408a88d9128e 0x254c04c8085103e 0x746d840379d46 0x11412e80b6809b) (w 0xd1c1748281043a 0xb22028cea30f02 0xc5c028804b20aa 0x3641a383451ece)) (q (w 0x12e75189b10f02 0x32fc40d883b1355 0x4dc4cb88da80a3 0x3bac43b88e50efa) (w 0x175c1ad835d06be 0x2347b38a1905da 0x9040fa817b0126 0x141c20080fc811f))) (q (q (w 0x30942eb852d0e4e 0x195c04780e901d6 0xb1416380510cb2 0x5ec47c87c50096) (w 0x13446c88e103ea 0xac01b80850bd2 0x236201bc12311be 0x12646d0837b0a96)) (q (w 0x218447284bb1096 0x17a40138087010a 0xde01580370246 0x134025cdbf1b41) (w 0x8f40398044809b 0x159429e8ce301fe 0x1a8c5c686dc80a3 0xc5402888e50d76))))) (q (q (q (q (w 0x20e416580c30502 0x5ec4d88115197e 0x2364751895303f2 0x21dc32d837f0256) (w 0x236a043c57b0236 0x37c21285970b22 0x238467d8de516be 0x1edc65f87dd11ae)) (q (w 0x254c0fc817b11f2 0x4ac46c804d1d46 0x21a026c5e90af6 0x15ec166833f067a) (w 0x252a043cea31362 0x23e1e781531be6 0x14fc4b28b01198d 0x21c168808f1b0a))) (q (q (w 0x17a401388d710ee 0x45447c87b7009a 0x254c0fc817b0236 0x15ec09588d91d46) (w 0x1340258946809b 0x45409588d911be 0xac01b85e90af6 0x9201bc8b51142)) (q (w 0x171446b402598b2 0x2e0434c81568097 0x22344c18140809b 0x236c46b8bcd0c66) (w 0x45409588d9009a 0xdc450802b0096 0x19c5a2404b9bda 0x1b2c4bd8ebb079a)))) (q (q (q (w 0x7c68482e1140e 0x9c71a8b430c36 0xdc038865f0096 0x2aa40b1401f8056) (w 0x3d84176871a804f 0x1292025c2d705aa 0xcfc34186a509a2 0x12c06582cd0182)) (q (w 0x1c843f687610bba 0x236c1098d2d1e62 0xdfc0bd8877004e 0x254c08a8121024e) (w 0x18cc377881b1362 0x32fc751857b0cb6 0x235c45086350bd6 0xdc472801f11c2))) (q (q (w 0x22ec22e40278056 0x2364651873f0fba 0x7c45088e5004e 0x8f2013c8a10246) (w 0x1e9c67180510046 0x4540bd88770aca 0x8e2bd86330dde 0x20c0408ce30479)) (q (w 0x8542cb854310ee 0x4ac45d85d117f6 0x235c470802311b2 0x7c450802b006e) (w 0x1dc200fcded004e 0x7405f804900ee 0x9420d88da803b 0x11ec2f5857b010a))))))) (q (q (q (q (q (q (w 0xdc00e88d90256 0x7600f88a10056 0x3ca465a84b51235 0x84491809f0ee2) (w 0xdc00e88a10afa 0x7c015806d07de 0x214012809a8047 0xdc23d85eb0b62)) (q (w 0x236400e801f0056 0x7645a88a10046 0x150c61c8b771635 0x2faa00fc4d519ea) (w 0x17145af84fb022a 0x4a446c4023894e 0x9647088d71bda 0x7200dc01b12b9))) (q (q (w 0x269451a401d80b6 0x112c05540279746 0x7406e806a8057 0x141c2528630806f) (w 0x1c843f685dd0d3e 0xdfc37983d90e3e 0x135476b818d0322 0xdc46d8e130cb6)) (q (w 0x98409588d71bda 0x22d44708635003a 0xc06940498bd6 0x2cfc2e68e328097) (w 0x235c6f688df11b6 0x1edc45a812b0006 0x98402488f90f8a 0x7a024c037003a)))) (q (q (q (w 0x196c1bf88f90f8a 0x236c32d804b04c2 0x12401b82610256 0x16200fc01d116a) (w 0x7413088b50256 0x16c00f801302f6 0x17a43248044803f 0x124c0058d850082)) (q (w 0xba402e894f1e2a 0x834023825514ea 0x22d483487591bc2 0x98426a86f3079e) (w 0x7c45a812b003a 0xdc00e826111b6 0xf446d401f80b6 0x98445a812b11ca))) (q (q (w 0xdc00e801f00b6 0x146df8d78803f 0x83a002cd851286 0x4c6ef817b0b92) (w 0x23e43e887c5116a 0x7413084d5003e 0x228401b88db00b6 0x19cc050401380be)) (q (w 0x18c796401d8026 0x7e2758d8102b6 0x235c45a86ef1141 0x33c201bd06910ee) (w 0xf636083771f46 0x46c020c0091d45 0x17c02d8036808b 0x21dc2a68878806f))))) (q (q (q (q (w 0x165c72480108093 0x2ba008c013012a 0x4464d88e50ab6 0x46c00487e71082) (w 0x21dc0d588b511ba 0x4c02d81af1142 0x3e2008c8e1006e 0x153446d80ad14ae)) (q (w 0x21dc45a88e1173a 0x16c43988d91142 0x3612025c013006e 0x3ecc1f38bf702ca) (w 0x178c5eb88450172 0x61a026c01300b6 0x2e4019823d07e6 0x178c02680a70056))) (q (q (w 0x44025402b8026 0x2394123825a8023 0x21dc45a88e111ba 0x34c40338f2a8097) (w 0x136009865f01ae 0x25e40ec800d1b75 0x1eaa006c65f1512 0x28b41a6805180ca)) (q (w 0x4c026800d096e 0x2c1446d400d8056 0x2364026c8a110ee 0xac00881e7001a) (w 0x5d2008c013006e 0x228443b88b50236 0x1b42a183ef00b6 0x11446e4059806e)))) (q (q (q (w 0x16c4508877116a 0x2a42022c0590026 0x1460098a2d00a2 0x373c741895f1709) (w 0xf41bc826d1c4e 0x4c00d803700b6 0x22d202cc011008a 0x17602d88a1034e)) (q (w 0x11402c887311e2 0x1f7a02cc03700b6 0x1d41bc8e270a86 0x3544cb8a610baa) (w 0x271458f806900ae 0x21cc46c801b0d82 0x16c02c80110bca 0x12c0228013006e))) (q (q (w 0x16c02288d900b2 0x8f424e8cbc8097 0x236400c80a50092 0xdc77a86c11e4e) (w 0x25fa00cc5430026 0x34442868d8700ca 0x228400c8d010ada 0x114439822f0c36)) (q (w 0x12c009847b00b6 0x21cc02e4019806e 0x114478803700b6 0x1845d040198032) (w 0x12600983cd1a0a 0xf41bc8a2d1979 0x16c117808b19b6 0x114009803708f6)))))) (q (q (q (q (q (w 0x4400c85e50096 0xf3c7888110807b 0x2374472800f048e 0x326c4508877116a) (w 0x23642b88089145a 0x442f2804b10e6 0x4c01b805b0032 0x13401e804511e2)) (q (w 0x17c834804511b2 0x171400488e8801f 0x51a008c0131d46 0x2142bf4019893e) (w 0x160c376849506b6 0x10201bc2e90d52 0x16c6d4403d8026 0x25c01940418026))) (q (q (w 0x178c27589b5005a 0x68c689402d8026 0x230473c88b71ce2 0x2bbc09588c31372) (w 0x8f41388921079e 0x2b7c053804917ee 0x178c450802b0172 0xb601688d90026)) (q (w 0x2245f181e10799 0x10401680130bc6 0x199c698402d80b6 0x34347138e15016e) (w 0x42c020c00f0026 0x1442022c00f0026 0x37b446b80c50996 0x1fec3bd80308093)))) (q (q (q (w 0x328c00487430f8e 0x37b446b88dd194a 0x2a004c12b0026 0x4c27580971a46) (w 0x248c2b185368063 0x4c275816f0062 0x2282018c02d001e 0xb401888e10092)) (q (w 0x12600981cc8063 0x236409581b311c9 0xc445088b50092 0x157c00f4031808a) (w 0x25c0058d23027e 0x3c00984eb02de 0x239401388dc803f 0x7c46c812b11ae))) (q (q (w 0x228401680450062 0x16c01880c9116a 0x9e0098da8803f 0x228445a800911b1) (w 0x1042b28c330292 0x26013800f0026 0x2364095854b17f5 0x22d445088d70046)) (q (w 0x2447088e50056 0x2374123804e804f 0x18d400988b511ca 0x16c4708009004e) (w 0x4c01580a08013 0x18d46f680c6804f 0x2401388dd116a 0x4ac01e402d803e))))) (q (q (q (q (w 0x2374016800d11b2 0x2400f8027116a 0xba004c05b1142 0x2a006c00f0026) (w 0x388c0f980a904a2 0x83400780390b56 0x1d640068de10006 0x7400985e30012)) (q (w 0x14c46d401f8056 0x37b4470823d003e 0x2e405388d71176 0x4c2f1802b003a) (w 0x120a00ec00904c2 0x109446b88bb194a 0x401d8e890996 0x2b401c85ab0122))) (q (q (w 0x9842a58de10006 0x4c3ac800d11ca 0x268436f401f8012 0x254c0c681fc804f) (w 0x17c45ee87fb0176 0xd8c39187ef0bc2 0x140c6ef402b86be 0x247c3e08929199e)) (q (w 0xb3425784ad0ece 0x4c01582d50eda 0x152c1238607004e 0x275c6ef402b8256) (w 0x3d9c2f084d70be2 0x4c39182350fde 0x91c013835f06c6 0x2cb44ac40278256)))) (q (q (q (w 0x38ac34282a708c2 0x23401382d50f76 0x4ac303802b0126 0x1fc38140278a96) (w 0x9c46d402b8cbe 0x18d400e88dd003e 0x238400688e504c2 0x243ac80470056)) (q (w 0x14a004c8a1116a 0x98446b88bb1bda 0x2602d8008801b 0x30cc7fb85a719e1) (w 0x4c00d80790d82 0xa4619401d801e 0x3c00980790d82 0x106401b401f8c36))) (q (q (w 0x15a463a402793a2 0x3c0ff8b1f1c2a 0x2362014c0130116 0xae08a812b1b02) (w 0x9a00ec01f0039 0xcc2b48a6107d2 0x3c01a80b1132e 0xac00880130d82)) (q (w 0x4c4e28b1f01aa 0x1794014801d0bca 0x361a008c009003a 0x22d200ec0470b56) (w 0x4ac2eb40118022 0x1fcc4bf88d905d2 0x18841e688430a1e 0x30cc09b89d106b6))))))))) (q (q (q (q (q (w 0x24dc0398d3108e6 0x6c3608ff7047a 0x6e0048013001e 0x1b040388ff70479) (w 0x3c009861b0086 0x5402a401b8036 0x2c7c03480070aca 0x17940078013138a)) (q (w 0x1e00480110036 0x385403485651a6d 0x3c03889c5163e 0x179400380130116) (w 0x22d400880090036 0x8c46b40079142 0x2362008c013002e 0x238400880158386))) (q (q (w 0x89c3b7401191ca 0x15d42bb807b1306 0x16041b581f9137e 0x842a18923010a) (w 0x3c01188d700da 0x32fc3ee88e111b6 0x75a00dc8f90e8e 0x6c46c80250256)) (q (w 0x1c47289c31396 0x4645a80070022 0x1945cd817f1ac1 0x6e00984eb00c2) (w 0x2cc577811501a1 0x6c5d086b1002e 0x2bba00bc01309d6 0x1f746f688d70032)))) (q (q (q (w 0x173c05b4019997e 0x157c492805116b6 0x216400c806d1246 0x3c009801711b6) (w 0x564728015002f 0x5446d81a70031 0x5c46c812b0a96 0x46008800711ca)) (q (w 0x22d200ace450b9d 0x1dfc5d140118022 0xac01f80d0802f 0x4c2758017022a) (w 0x2a54005401785d2 0x5c46b80351dde 0x13ac00788dd048e 0x2f4c05e89b50026))) (q (q (w 0x4400485e50026 0x70401e8902802f 0x4400b88d90256 0x327a00bc8b5000e) (w 0x2cbc08089e90aa6 0x33c0f788e108ae 0x454095812711b2 0x196c01e847b107a)) (q (w 0x237446d82470032 0x24007801311ca 0x22d400b80070022 0x37e2003c05b1142) (w 0x11c714807d0bca 0xc0078013003a 0x1c45a80090eb2 0x114c0518f3a8007))))) (q (q (q (w 0x1bc03d800b1a0a 0x16ac00080a91a0e 0xe46f08009008e 0x600980070eb2) (w 0x20345e884331a29 0x9143008a1b0c0a 0x4c65f8839047e 0xb5414289fa8017)) (q (w 0x176400583470176 0x237c470800d000a 0x135c3ed83cf0ef6 0xd8c00088db099a) (w 0x377c265862b06be 0x4c2a5865b0f82 0x22d4130812b0012 0x6003800311ca))) (q (q (w 0x386471480150479 0x3784000807100fe 0x1c3ac8047116a 0xba435a40018026) (w 0x179446e8247068e 0x152c6ef84cb0002 0x1dec095800311ca 0x22d4004865b0f82)) (w 0x2284009800704c2 0x5f00b6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h23 h32 h48 h55 h59 h61 h95 h96 h97 h112 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u95 Z756 95),(R u34 Z1801 34),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R Z296 u66 66),Z3935,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1023,Z1971,(R Z2881 u55 55)⟩,⟨⟨Z455,Z4155,Z455,Z455⟩,Z1267,(R u34 Z2122 34),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z621,Z1447,(R Z2302 u61 61),Z3579⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,(R u65 Z116 65),(R u65 Z116 65)⟩,Z804,(R u98 Z1841 98),Z2681⟩,⟨⟨Z331,(R (R Z3966 u32 32) u96 96),Z331,Z331⟩,Z1076,Z2014,(R (R Z2934 u59 59) u61 61)⟩,⟨Z524,(R u18 Z1306 18),Z2166,Z3327⟩,⟨Z650,(R Z1498 u125 125),(R Z2354 u62 62),Z3639⟩⟩,⟨⟨⟨Z186,Z3864,Z186,Z186⟩,(R u23 Z922 23),Z1886,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z378,Z4046,Z378,Z378⟩,Z1126,(R Z2058 u112 112),(R u126 Z2992 126)⟩,⟨Z548,(R (R Z1363 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3462⟩,⟨Z669,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R u63 Z2399 63),Z3719⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3903 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z972 18),(R u34 Z1917 34),Z2782⟩,⟨⟨(R u1 Z411 1),(R (R Z4075 u32 32) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1229 u87 87) u96 96),Z2093,Z3111⟩,⟨Z588,Z1402,Z2257,Z3524⟩,⟨Z718,(R Z1769 u33 33),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3805,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u95 Z767 95),(R u34 Z1812 34),Z2653⟩,⟨⟨Z309,Z3940,Z309,Z309⟩,(R u23 Z1037 23),(R Z1984 u55 55),Z2898⟩,⟨⟨Z492,Z4163,Z492,Z492⟩,Z1277,(R u34 Z2134 34),(R u63 Z3235 63)⟩,⟨Z628,(R (R Z1469 u31 31) u61 61),Z2320,Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3839,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z826 u96 96) u112 112),Z1855,Z2691⟩,⟨⟨Z344,Z3975,Z344,Z344⟩,(R u18 Z1087 18),(R u48 Z2020 48),Z2948⟩,⟨Z530,(R u82 Z1323 82),Z2185,Z3337⟩,⟨Z654,(R (R Z1526 u32 32) u62 62),Z2364,Z3651⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3880,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u23 Z936 23),Z1893,Z2745⟩,⟨⟨Z386,Z4054,Z386,Z386⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R Z2063 u112 112),(R u126 Z2998 126)⟩,⟨Z557,(R u95 Z1368 95),(R u48 Z2228 48),Z3467⟩,⟨Z675,(R u98 Z1736 98),(R u48 Z2448 48),Z3733⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3913,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z985 18),(R u98 Z1937 98),Z2789⟩,⟨⟨(R u1 Z423 1),Z4108,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1235,Z2100,(R (R Z3118 u123 123) u128 128)⟩,⟨Z594,(R Z1420 u32 32),Z2269,Z3540⟩,⟨Z722,Z1779,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u48 Z781 48),(R u98 Z1827 98),Z2664⟩,⟨⟨(R u23 Z316 23),Z3951,(R u23 Z316 23),(R u23 Z316 23)⟩,(R Z1048 u17 17),Z1997,(R (R Z2907 u119 119) u128 128)⟩,⟨(R Z509 u66 66),(R Z1285 u81 81),(R u98 Z2151 98),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z633,(R u95 Z1474 95),(R (R Z2326 u111 111) u125 125),Z3601⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z890 18),Z1868,(R Z2697 u114 114)⟩,⟨⟨(R Z351 u87 87),Z3979,(R Z351 u87 87),(R Z351 u87 87)⟩,(R u82 Z1107 82),(R u48 Z2031 48),(R (R Z2961 u123 123) u125 125)⟩,⟨Z539,(R u82 Z1331 82),(R Z2196 u59 59),Z3380⟩,⟨Z659,(R u126 Z1535 126),(R Z2377 u112 112),Z3682⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3884,(R u1 Z211 1),(R u1 Z211 1)⟩,Z953,(R Z1900 u97 97),(R Z2751 u125 125)⟩,⟨⟨Z399,Z4061,Z399,Z399⟩,Z1182,Z2070,(R Z3015 u114 114)⟩,⟨Z561,(R u95 Z1373 95),Z2233,Z3489⟩,⟨Z687,Z1751,(R u48 Z2457 48),Z3739⟩⟩,⟨⟨⟨Z276,Z3919,Z276,Z276⟩,(R u82 Z1000 82),(R u98 Z1944 98),(R u126 Z2799 126)⟩,⟨⟨(R u65 Z440 65),Z4122,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1245,Z2109,(R (R Z3122 u123 123) u128 128)⟩,⟨Z613,Z1429,Z2276,Z3553⟩,⟨Z726,Z1790,(R (R Z2616 u55 55) u59 59),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u48 Z790 48),(R u98 Z1837 98),(R Z2673 u50 50)⟩,⟨⟨(R u23 Z320 23),Z3958,(R u23 Z320 23),(R u23 Z320 23)⟩,(R (R Z1070 u81 81) u87 87),(R (R Z2009 u111 111) u119 119),Z2912⟩,⟨Z517,(R u18 Z1293 18),(R u98 Z2158 98),Z3321⟩,⟨Z643,Z1479,(R u48 Z2330 48),Z3632⟩⟩,⟨⟨⟨Z173,Z3858,Z173,Z173⟩,(R u82 Z907 82),(R Z1877 u33 33),Z2710⟩,⟨⟨Z362,Z4039,Z362,Z362⟩,(R u82 Z1115 82),Z2044,Z2968⟩,⟨Z544,Z1343,Z2211,Z3427⟩,⟨Z665,(R Z1547 u96 96),(R u63 (R u48 Z2392 48) 63),Z3688⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3896,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z966 u81 81) u87 87),(R u34 Z1906 34),Z2757⟩,⟨⟨Z403,(R (R Z4068 u32 32) u96 96),Z403,Z403⟩,(R u23 Z1192 23),Z2080,(R Z3092 u59 59)⟩,⟨Z565,(R Z1391 u123 123),(R u48 Z2241 48),Z3496⟩,⟨Z704,Z1764,Z2488,Z3747⟩⟩,⟨⟨⟨Z287,Z3928,Z287,Z287⟩,(R u82 Z1010 82),Z1955,Z2872⟩,⟨⟨(R u65 Z447 65),Z4130,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1254,(R Z2115 u97 97),(R u126 Z3222 126)⟩,⟨Z617,(R Z1441 u96 96),Z2294,Z3574⟩,⟨(R Z748 u31 31),(R Z1795 u97 97),Z2636,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3800,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u95 Z758 95),(R u34 Z1802 34),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R Z298 u66 66),Z3936,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u23 Z1025 23),(R Z1979 u55 55),(R Z2883 u55 55)⟩,⟨⟨Z486,Z4156,Z486,Z486⟩,Z1268,(R u34 Z2125 34),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z622,Z1452,Z2307,Z3582⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3832,(R u65 Z117 65),(R u65 Z117 65)⟩,Z805,Z1850,Z2682⟩,⟨⟨Z333,Z3969,Z333,Z333⟩,(R u18 Z1077 18),(R u48 Z2016 48),(R (R Z2935 u59 59) u61 61)⟩,⟨Z525,(R u82 Z1316 82),Z2170,Z3328⟩,⟨Z651,Z1500,(R u126 Z2361 126),Z3641⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3866,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u23 Z924 23),Z1887,Z2732⟩,⟨⟨Z380,Z4048,Z380,Z380⟩,(R u23 Z1132 23),(R Z2059 u112 112),Z2994⟩,⟨Z551,(R (R Z1364 u31 31) u59 59),Z2223,Z3463⟩,⟨Z670,(R u34 Z1719 34),(R u63 Z2401 63),Z3721⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3906,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z973 18),(R u34 Z1922 34),Z2783⟩,⟨⟨(R u1 Z417 1),(R (R Z4076 u32 32) u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1230 u87 87) u96 96),Z2094,Z3112⟩,⟨Z590,Z1403,Z2258,Z3536⟩,⟨Z719,(R Z1770 u33 33),Z2525,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3806,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z772 u111 111),(R u34 Z1813 34),Z2654⟩,⟨⟨(R u23 Z310 23),Z3945,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u23 Z1038 23),Z1985,Z2901⟩,⟨Z497,Z1280,(R u34 Z2135 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z630,(R (R Z1470 u31 31) u61 61),(R (R Z2323 u111 111) u125 125),Z3594⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3840,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z827 u96 96) u112 112),Z1860,Z2692⟩,⟨⟨(R Z347 u87 87),Z3976,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u18 Z1089 18),Z2021,Z2958⟩,⟨Z531,(R u82 Z1325 82),(R Z2191 u59 59),Z3339⟩,⟨Z656,Z1532,(R u126 Z2365 126),Z3661⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3881,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z941 u17 17),Z1894,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z387,Z4055,Z387,Z387⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2064,(R u126 Z3003 126)⟩,⟨Z558,Z1369,(R u48 Z2229 48),Z3469⟩,⟨Z678,(R u98 Z1739 98),(R u48 Z2450 48),Z3735⟩⟩,⟨⟨⟨Z244,Z3914,Z244,Z244⟩,(R u82 Z997 82),(R u98 Z1938 98),(R u126 Z2793 126)⟩,⟨⟨(R u1 Z424 1),Z4110,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1236,Z2102,(R (R Z3119 u123 123) u128 128)⟩,⟨Z597,Z1423,(R Z2270 u112 112),Z3542⟩,⟨Z723,Z1780,Z2594,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3813,(R u1 Z99 1),(R u1 Z99 1)⟩,Z782,(R u98 Z1828 98),Z2665⟩,⟨⟨(R u23 Z317 23),Z3955,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1057,(R (R Z2005 u111 111) u119 119),(R (R Z2909 u119 119) u128 128)⟩,⟨(R Z510 u66 66),(R Z1286 u81 81),(R u98 Z2152 98),Z3317⟩,⟨Z634,(R u95 Z1475 95),(R Z2327 u125 125),Z3603⟩⟩,⟨⟨⟨Z139,Z3848,Z139,Z139⟩,(R u18 Z891 18),Z1872,(R Z2699 u114 114)⟩,⟨⟨(R Z352 u87 87),Z4034,(R Z352 u87 87),(R Z352 u87 87)⟩,(R u82 Z1109 82),Z2040,(R Z2963 u125 125)⟩,⟨Z541,(R u82 Z1332 82),Z2198,Z3384⟩,⟨Z660,(R u126 Z1536 126),(R u63 (R u48 Z2385 48) 63),Z3683⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3885,(R u1 Z212 1),(R u1 Z212 1)⟩,Z963,(R Z1901 u97 97),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z400,Z4062,Z400,Z400⟩,(R u23 Z1185 23),Z2074,Z3071⟩,⟨Z562,(R u95 Z1379 95),(R u48 Z2235 48),Z3491⟩,⟨Z701,Z1752,(R u48 Z2458 48),Z3741⟩⟩,⟨⟨⟨Z277,Z3923,Z277,Z277⟩,(R u82 Z1007 82),(R u98 Z1948 98),(R Z2802 u114 114)⟩,⟨⟨(R u65 Z441 65),Z4127,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1247,(R Z2111 u97 97),(R Z3123 u128 128)⟩,⟨Z614,Z1430,Z2281,Z3559⟩,⟨Z729,Z1791,(R (R Z2619 u55 55) u59 59),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u48 Z792 48),(R u98 Z1838 98),Z2678⟩,⟨⟨Z322,Z3959,Z322,Z322⟩,(R (R Z1071 u81 81) u87 87),(R (R Z2010 u111 111) u119 119),Z2921⟩,⟨Z518,(R u18 Z1297 18),(R u98 Z2160 98),Z3323⟩,⟨Z645,(R u95 Z1484 95),(R u48 Z2331 48),Z3633⟩⟩,⟨⟨⟨Z175,Z3860,Z175,Z175⟩,(R u82 Z910 82),Z1880,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z363,Z4040,Z363,Z363⟩,(R u82 Z1119 82),Z2047,Z2969⟩,⟨Z545,Z1344,(R (R Z2217 u111 111) u123 123),Z3439⟩,⟨Z666,(R u127 (R u95 Z1592 95) 127),(R u63 Z2394 63),Z3697⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3897,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z969 u81 81) u87 87),(R u34 Z1910 34),(R (R Z2778 u50 50) u62 62)⟩,⟨⟨Z404,(R (R Z4069 u32 32) u96 96),Z404,Z404⟩,(R Z1208 u32 32),Z2083,(R Z3093 u59 59)⟩,⟨Z571,Z1394,(R u48 Z2242 48),Z3498⟩,⟨Z706,Z1765,Z2499,Z3756⟩⟩,⟨⟨⟨Z288,Z3929,Z288,Z288⟩,(R u82 Z1011 82),Z1958,Z2875⟩,⟨⟨(R u65 Z449 65),Z4131,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1259 u17 17),(R Z2116 u97 97),(R u126 Z3223 126)⟩,⟨Z618,(R Z1442 u96 96),(R Z2297 u61 61),Z3575⟩,⟨(R Z749 u31 31),(R Z1796 u97 97),(R (R Z2641 u119 119) u123 123),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3801,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u95 Z762 95),(R u34 Z1810 34),Z2647⟩,⟨⟨Z300,Z3937,Z300,Z300⟩,(R u23 Z1027 23),(R Z1982 u55 55),(R Z2884 u55 55)⟩,⟨⟨Z489,Z4158,Z489,Z489⟩,Z1271,(R u34 Z2128 34),(R u126 (R Z3228 u125 125) 126)⟩,⟨Z624,Z1455,Z2309,Z3586⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3835,(R u65 Z118 65),(R u65 Z118 65)⟩,Z808,Z1852,Z2683⟩,⟨⟨Z335,Z3970,Z335,Z335⟩,(R u18 Z1081 18),Z2017,(R (R Z2938 u59 59) u61 61)⟩,⟨Z528,(R u82 Z1319 82),Z2174,Z3333⟩,⟨Z652,Z1506,Z2362,Z3642⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3868,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u23 Z934 23),Z1888,Z2733⟩,⟨⟨Z382,(R (R Z4050 u32 32) u96 96),Z382,Z382⟩,(R u23 Z1135 23),(R Z2061 u112 112),Z2995⟩,⟨Z554,(R (R Z1366 u31 31) u59 59),(R u48 Z2224 48),Z3464⟩,⟨Z671,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2402 63),Z3722⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3908,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z981 18),(R u98 Z1932 98),(R u126 Z2787 126)⟩,⟨⟨(R u1 Z420 1),(R (R Z4077 u32 32) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1232 u87 87) u96 96),Z2096,Z3113⟩,⟨Z592,Z1404,Z2259,Z3538⟩,⟨Z720,Z1777,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3763⟩⟩⟩,⟨⟨⟨⟨Z88,Z3808,Z88,Z88⟩,Z777,(R u34 Z1814 34),Z2655⟩,⟨⟨(R u23 Z314 23),(R (R Z3946 u32 32) u96 96),(R u23 Z314 23),(R u23 Z314 23)⟩,(R u23 Z1039 23),Z1988,Z2904⟩,⟨Z498,(R Z1282 u81 81),(R u98 Z2145 98),(R u63 Z3269 63)⟩,⟨Z631,(R (R Z1471 u31 31) u61 61),(R Z2324 u111 111),Z3595⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3841,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z828 u96 96) u112 112),Z1866,Z2693⟩,⟨⟨(R Z349 u87 87),Z3977,(R Z349 u87 87),(R Z349 u87 87)⟩,(R u18 Z1094 18),(R u48 Z2025 48),(R (R Z2959 u123 123) u125 125)⟩,⟨Z532,(R u82 Z1328 82),(R Z2193 u59 59),Z3341⟩,⟨Z657,(R u126 Z1533 126),(R u126 Z2374 126),Z3670⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3882,(R u1 Z206 1),(R u1 Z206 1)⟩,Z951,Z1898,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z392,Z4059,Z392,Z392⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2065,(R u126 Z3004 126)⟩,⟨Z559,Z1370,(R u48 Z2230 48),Z3471⟩,⟨Z680,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u48 Z2453 48),Z3737⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3916,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z998 82),(R u98 Z1942 98),(R u126 Z2794 126)⟩,⟨⟨(R u65 Z434 65),Z4112,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1239,Z2103,(R (R Z3120 u123 123) u128 128)⟩,⟨Z606,Z1424,(R Z2271 u112 112),Z3543⟩,⟨Z724,Z1781,Z2604,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3816,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u48 Z784 48),(R u98 Z1829 98),(R Z2670 u50 50)⟩,⟨⟨Z318,Z3956,Z318,Z318⟩,Z1058,(R Z2006 u111 111),(R (R Z2910 u119 119) u128 128)⟩,⟨Z512,Z1288,(R u98 Z2154 98),Z3318⟩,⟨Z637,(R u95 Z1476 95),(R (R Z2328 u111 111) u125 125),Z3613⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3849,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1874 u33 33),Z2700⟩,⟨⟨Z353,(R (R Z4035 u32 32) u96 96),Z353,Z353⟩,(R u82 Z1113 82),Z2041,(R (R Z2964 u123 123) u125 125)⟩,⟨Z542,(R u82 Z1334 82),Z2200,Z3397⟩,⟨Z663,(R u126 Z1545 126),(R u63 (R u48 Z2388 48) 63),Z3684⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3886,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z964 u81 81) u87 87),(R Z1903 u97 97),Z2753⟩,⟨⟨Z401,Z4063,Z401,Z401⟩,(R u23 Z1186 23),Z2076,Z3087⟩,⟨Z563,Z1381,(R u48 Z2236 48),Z3493⟩,⟨Z702,Z1754,(R u48 Z2459 48),Z3742⟩⟩,⟨⟨⟨Z281,Z3924,Z281,Z281⟩,(R u82 Z1008 82),(R u98 Z1949 98),Z2859⟩,⟨⟨(R u65 Z443 65),Z4128,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1248,(R Z2112 u97 97),(R u126 Z3220 126)⟩,⟨Z615,Z1436,Z2283,Z3560⟩,⟨Z735,Z1792,(R (R Z2620 u55 55) u59 59),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u48 Z795 48),(R u98 Z1839 98),Z2679⟩,⟨⟨Z328,Z3964,Z328,Z328⟩,(R (R Z1072 u81 81) u87 87),Z2011,Z2932⟩,⟨Z519,(R u18 Z1299 18),(R u98 Z2161 98),Z3324⟩,⟨Z646,(R u95 Z1485 95),(R u48 Z2333 48),Z3635⟩⟩,⟨⟨⟨Z184,Z3861,Z184,Z184⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1881,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z373,Z4044,Z373,Z373⟩,(R u82 Z1120 82),Z2053,(R (R Z2990 u50 50) u62 62)⟩,⟨Z546,Z1349,(R (R Z2219 u111 111) u123 123),Z3445⟩,⟨Z667,(R u127 (R u95 Z1595 95) 127),(R u63 Z2396 63),Z3716⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3901,(R u65 Z227 65),(R u65 Z227 65)⟩,Z970,(R u34 Z1911 34),(R (R Z2779 u50 50) u62 62)⟩,⟨⟨Z405,(R (R Z4073 u32 32) u96 96),Z405,Z405⟩,Z1224,(R Z2089 u33 33),(R Z3094 u59 59)⟩,⟨Z574,Z1397,Z2252,Z3500⟩,⟨Z715,Z1766,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3758⟩⟩,⟨⟨⟨Z289,Z3930,Z289,Z289⟩,(R u82 Z1012 82),Z1962,Z2878⟩,⟨⟨(R u65 Z450 65),Z4153,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1260 u17 17),Z2117,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z619,(R Z1443 u96 96),(R Z2299 u61 61),Z3577⟩,⟨(R Z750 u31 31),Z1799,(R (R Z2642 u119 119) u123 123),Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3803,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u95 Z764 95),(R u34 Z1811 34),Z2652⟩,⟨⟨(R u23 Z308 23),Z3938,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1032,(R Z1983 u55 55),Z2897⟩,⟨⟨Z491,Z4160,Z491,Z491⟩,Z1274,(R u34 Z2131 34),(R (R u126 Z3229 126) u128 128)⟩,⟨Z626,Z1464,Z2311,Z3589⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3837,(R u65 Z125 65),(R u65 Z125 65)⟩,Z814,Z1854,Z2690⟩,⟨⟨Z341,Z3971,Z341,Z341⟩,(R u18 Z1083 18),(R u48 Z2019 48),Z2946⟩,⟨Z529,(R u82 Z1322 82),Z2179,Z3335⟩,⟨Z653,Z1508,(R u126 Z2363 126),Z3644⟩⟩,⟨⟨⟨Z194,Z3875,Z194,Z194⟩,(R u23 Z935 23),Z1892,Z2736⟩,⟨⟨Z383,Z4053,Z383,Z383⟩,(R u23 Z1141 23),(R Z2062 u112 112),(R u126 Z2997 126)⟩,⟨Z556,(R (R Z1367 u31 31) u59 59),Z2226,Z3465⟩,⟨Z674,(R u98 Z1735 98),(R u48 Z2446 48),Z3724⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3912,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z983 18),(R u98 Z1936 98),(R u126 Z2788 126)⟩,⟨⟨(R u1 Z421 1),Z4104,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1233 u87 87) u96 96),Z2097,Z3117⟩,⟨Z593,(R Z1415 u32 32),Z2265,Z3539⟩,⟨Z721,Z1778,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3809,(R u1 Z89 1),(R u1 Z89 1)⟩,Z778,(R u98 Z1826 98),Z2656⟩,⟨⟨Z315,Z3949,Z315,Z315⟩,Z1043,Z1991,(R (R Z2906 u119 119) u128 128)⟩,⟨Z501,(R Z1283 u81 81),(R u98 Z2148 98),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z632,(R (R Z1473 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3596⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3842,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z829 u96 96) u112 112),Z1867,(R Z2696 u114 114)⟩,⟨⟨(R Z350 u87 87),Z3978,(R Z350 u87 87),(R Z350 u87 87)⟩,(R u82 Z1103 82),(R u48 Z2028 48),(R (R Z2960 u123 123) u125 125)⟩,⟨Z536,(R u82 Z1329 82),(R Z2195 u59 59),Z3352⟩,⟨Z658,Z1534,(R u126 Z2375 126),Z3680⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3883,(R u1 Z207 1),(R u1 Z207 1)⟩,Z952,(R Z1899 u97 97),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z395,Z4060,Z395,Z395⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2067,(R u126 Z3010 126)⟩,⟨Z560,(R u95 Z1372 95),Z2231,Z3488⟩,⟨Z681,Z1746,(R u48 Z2456 48),Z3738⟩⟩,⟨⟨⟨Z275,Z3918,Z275,Z275⟩,(R u82 Z999 82),(R u98 Z1943 98),Z2795⟩,⟨⟨(R u65 Z437 65),Z4114,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1242,Z2106,(R Z3121 u123 123)⟩,⟨Z612,Z1428,(R Z2275 u112 112),Z3547⟩,⟨Z725,Z1789,(R (R Z2615 u55 55) u59 59),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3817,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u48 Z786 48),(R u98 Z1836 98),(R Z2671 u50 50)⟩,⟨⟨(R u23 Z319 23),Z3957,(R u23 Z319 23),(R u23 Z319 23)⟩,Z1069,(R (R Z2008 u111 111) u119 119),(R Z2911 u128 128)⟩,⟨Z513,(R u18 Z1290 18),(R u98 Z2157 98),Z3319⟩,⟨Z638,Z1478,Z2329,Z3620⟩⟩,⟨⟨⟨Z172,Z3854,Z172,Z172⟩,(R u82 Z906 82),(R Z1875 u33 33),Z2706⟩,⟨⟨Z361,Z4038,Z361,Z361⟩,(R u82 Z1114 82),Z2043,Z2965⟩,⟨Z543,Z1341,Z2205,Z3399⟩,⟨Z664,(R u126 Z1546 126),(R u63 (R u48 Z2390 48) 63),Z3686⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3895,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z965 u81 81) u87 87),Z1905,Z2756⟩,⟨⟨Z402,(R (R Z4067 u32 32) u96 96),Z402,Z402⟩,(R u23 Z1189 23),Z2077,Z3091⟩,⟨Z564,(R u95 Z1384 95),(R u48 Z2240 48),Z3495⟩,⟨Z703,Z1763,(R u48 Z2460 48),Z3745⟩⟩,⟨⟨⟨Z282,(R (R Z3925 u32 32) u96 96),Z282,Z282⟩,(R u82 Z1009 82),(R u98 Z1950 98),Z2871⟩,⟨⟨(R u65 Z446 65),Z4129,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1251,(R Z2114 u97 97),(R u126 Z3221 126)⟩,⟨Z616,Z1440,Z2285,Z3572⟩,⟨(R Z747 u31 31),(R Z1794 u97 97),Z2623,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z798 u32 32),(R u98 Z1840 98),Z2680⟩,⟨⟨Z330,Z3965,Z330,Z330⟩,(R (R Z1075 u81 81) u87 87),(R u48 Z2013 48),(R (R Z2933 u59 59) u61 61)⟩,⟨Z522,(R u18 Z1303 18),(R u98 Z2163 98),Z3325⟩,⟨Z648,(R u95 Z1487 95),(R u48 Z2342 48),Z3637⟩⟩,⟨⟨⟨Z185,Z3863,Z185,Z185⟩,Z917,Z1882,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z377,Z4045,Z377,Z377⟩,(R u82 Z1121 82),Z2056,(R (R Z2991 u50 50) u62 62)⟩,⟨Z547,Z1355,(R (R Z2221 u111 111) u123 123),Z3460⟩,⟨Z668,(R u127 (R u95 Z1598 95) 127),(R u63 Z2398 63),Z3718⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3902,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z971 18),(R u34 Z1916 34),(R u126 Z2781 126)⟩,⟨⟨Z406,(R (R Z4074 u32 32) u96 96),Z406,Z406⟩,Z1227,Z2091,(R Z3096 u59 59)⟩,⟨Z584,Z1398,Z2253,Z3521⟩,⟨Z716,(R Z1768 u33 33),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3760⟩⟩,⟨⟨⟨Z293,Z3934,Z293,Z293⟩,Z1021,Z1965,(R Z2880 u55 55)⟩,⟨⟨(R u65 Z452 65),Z4154,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1265,(R u34 Z2119 34),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z620,(R Z1445 u96 96),(R Z2300 u61 61),Z3578⟩,⟨(R u95 Z753 95),(R u34 Z1800 34),(R Z2644 u123 123),Z3794⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
