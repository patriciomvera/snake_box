import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2396177 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874394) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 63227757748243) (lf 3350935)) (node (lf 87420906365067) (lf 106114751766673) (lf 1810525) (lf 3187075)) (node (lf 100615985488007) (lf 1116998273120780468) (lf 136904835915945) (lf 100066161770526)) (node (lf 35736342732825) (lf 5973352521) (lf 136905574121656) (lf 12214640694))) (node (node (node (lf 11208351879) (lf 1876082) (lf 11208351879) (lf 11208351879)) (lf 783720904639398026) (lf 16443449557) (lf 3342667)) (node (lf 114910844690577) (lf 819754100241744018) (lf 123160135041180) (lf 105562780467216)) (node (lf 32437539397643) (lf 68723839311925) (lf 16175177901) (lf 11678277678)) (node (lf 123705863938193) (lf 12175202411205714526218) (lf 3416479) (lf 16107044922))) (node (node (lf 2885804043) (lf 15906349229) (lf 118211594469526) (lf 3375457)) (node (lf 12013707411) (lf 1499191) (lf 1013430876934635680) (lf 12214255640)) (node (lf 6936696433977169445004) (lf 106115557171361) (lf 132507057856721) (lf 15435874339)) (node (lf 434221) (lf 8707854109071898132620) (lf 3490077) (lf 639043))) (node (node (lf 9887797121270329483274) (lf 1450033) (lf 123709622509781) (lf 3285391)) (node (lf 47830433718291) (lf 66524816023607) (lf 128108608643271) (lf 95667980976156)) (node (lf 87971601793174) (lf 1876169) (lf 66528306159669) (lf 11677679662)) (node (lf 127005338443943) (lf 62128917192721) (lf 3326251) (lf 16107044942)))) (node (node (node (node (lf 1204363) (lf 1015898) (lf 1204363) (lf 1204363)) (lf 12416589993) (lf 14228807826) (lf 3473729)) (node (lf 96217938927759) (lf 132504104607913) (lf 53332555816989) (lf 3416479)) (node (lf 819742003734659206) (lf 1414163272303001642) (lf 9150634525732254580904) (lf 10603839518)) (node (lf 53330676293661) (lf 14564270279) (lf 1711436585663037532) (lf 12214747190))) (node (node (node (lf 13356032135) (lf 1876092) (lf 13356032135) (lf 13356032135)) (lf 3020251149) (lf 1761367) (lf 3359063)) (node (lf 7674638256168252850312) (lf 4094107701) (lf 1585320401323098144) (lf 9664413712)) (node (lf 50029859659787) (lf 106115557073053) (lf 925775) (lf 1335354)) (node (lf 1008894837821505680) (lf 7315497035) (lf 3383707) (lf 12885450816))) (node (node (lf 5033517067) (lf 26941189349415) (lf 53332287348809) (lf 3514795)) (node (lf 12013756563) (lf 1396146124410372118) (lf 827491) (lf 639000)) (node (lf 8117414155484147122316) (lf 106115490054320) (lf 132506990739632) (lf 933923)) (node (lf 1482915) (lf 5302214727) (lf 3440927) (lf 827459))) (node (node (lf 112710479093899) (lf 35737416572945) (lf 136903762043081) (lf 3424627)) (node (lf 30238247673863) (lf 35737953443865) (lf 127558852821190) (lf 10469531676)) (node (lf 1318945) (lf 125358554317000) (lf 68727597867061) (lf 126455514972206)) (node (lf 127005338427527) (lf 132506252353737) (lf 3326259) (lf 14362034262)))) (node (node (node (node (lf 1543626759) (lf 131956428636256) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 5704933397) (lf 3178821)) (node (lf 783705509597364358) (lf 8855301943827363070096) (lf 68725987057749) (lf 3383707)) (node (lf 84628054144109948558278664) (lf 1548349) (lf 1941675) (lf 10604027934)) (node (lf 53330676293649) (lf 15638077641) (lf 3162371) (lf 548922))) (node (node (node (lf 40133852274697) (lf 15436054630) (lf 40133852274697) (lf 40133852274697)) (lf 7315234829) (lf 1540279456911376406) (lf 3539287)) (node (lf 3422724115) (lf 12685058227) (lf 123709890961617) (lf 131951059927056)) (node (lf 87421711769747) (lf 103915929829532) (lf 647215) (lf 639011)) (node (lf 352291) (lf 7315496973) (lf 3522833) (lf 123158187999296))) (node (node (lf 11476787339) (lf 3154468879) (lf 66526426882073) (lf 3309923)) (node (lf 15944596496403) (lf 101167352135830) (lf 1876195) (lf 1875992)) (node (lf 10551681742394114621454) (lf 581699) (lf 1085497268139327664) (lf 1015843)) (node (lf 1482925) (lf 1712209) (lf 3195173) (lf 16643981379))) (node (node (lf 43431850270731) (lf 97318524526737) (lf 1117012018962530504) (lf 3342709)) (node (lf 47830836371475) (lf 106115288719541) (lf 127008761233574) (lf 123155772080156)) (node (lf 53328528793629) (lf 56630687948871) (lf 2039929) (lf 11677958190)) (node (lf 8486322021408760414342) (lf 1080987069898653896) (lf 3424567) (lf 126458199326806)))) (node (node (node (node (lf 10134560903) (lf 15436914790) (lf 10134560903) (lf 10134560903)) (lf 96218878664843) (lf 14564368595) (lf 3342661)) (node (lf 82209907429036952849055752) (lf 63225878470707) (lf 123709890928797) (lf 10939924496)) (node (lf 32437673631771) (lf 68723839311931) (lf 1941613) (lf 10604134430)) (node (lf 106113677910161) (lf 15638012041) (lf 3260675) (lf 15033172026))) (node (node (node (lf 1138699) (lf 16643981426) (lf 1138699) (lf 1138699)) (lf 12685025453) (lf 119311441649815) (lf 3490139)) (node (lf 3422773267) (lf 16443187381) (lf 123709823844560) (lf 10469212184)) (node (lf 1286173) (lf 1441187618913452064) (lf 7584194609) (lf 737315)) (node (lf 1400995) (lf 15906513101) (lf 3211543) (lf 131954281152576))) (node (node (lf 7453250302387237781643) (lf 96768768688294) (lf 66526963769417) (lf 3178861)) (node (lf 116560313360530) (lf 35737953558581) (lf 1892455) (lf 16643981336)) (node (lf 1288046537603203086) (lf 630857) (lf 1666395641519685682) (lf 105564793733166)) (node (lf 1368103) (lf 44535523123217) (lf 3162407) (lf 15033172046))) (node (node (lf 43433863553039) (lf 132503030849705) (lf 1558296054712647754) (lf 3424633)) (node (lf 84023517546404981246148614) (lf 136901614297257) (lf 136905372803303) (lf 136349911810076)) (node (lf 35736342749201) (lf 127008023044231) (lf 1693419988130136120) (lf 12214452278)) (node (lf 7046766631) (lf 1080987069898621072) (lf 3391803) (lf 14362312790))))) (node (node (node (node (node (lf 1138823) (lf 16107044954) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 63228026183699) (lf 3375425)) (node (lf 96216999387275) (lf 132504104607917) (lf 53332555817045) (lf 3219847)) (node (lf 118208171532423) (lf 1116994424628740264) (lf 136905372803273) (lf 10603675678)) (node (lf 53328528777241) (lf 7047159881) (lf 136905573990584) (lf 15369420854))) (node (node (node (lf 13355835527) (lf 16643981413) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 14564368533) (lf 3359055)) (node (lf 6493974569610265067656) (lf 98968060313746) (lf 121510263619740) (lf 9664225296)) (node (lf 50031738724379) (lf 68723839311917) (lf 132507057627309) (lf 12214255651)) (node (lf 123708011454621) (lf 13691871370) (lf 3449251) (lf 933946))) (node (node (lf 5033287691) (lf 15906218125) (lf 1777753) (lf 3408225)) (node (lf 10403111059) (lf 1396146674501828646) (lf 1859683) (lf 475160)) (node (lf 8117288054694580748428) (lf 106115557105825) (lf 132507057856689) (lf 15436374118)) (node (lf 10773348927599370633250) (lf 5436465227) (lf 3522845) (lf 14362001475))) (node (node (lf 86321394720907) (lf 35737416622097) (lf 136903762043093) (lf 3482023)) (node (lf 17044108140551) (lf 66524279136297) (lf 128108608643239) (lf 100066027552796)) (node (lf 87971601793166) (lf 1745101) (lf 68727329415253) (lf 123156980039726)) (node (lf 127005875314855) (lf 132506252353741) (lf 3211569) (lf 933966)))) (node (node (node (node (lf 1335435) (lf 15033213024) (lf 1335435) (lf 1335435)) (lf 11879653513) (lf 1744981) (lf 3506497)) (node (lf 96217938911371) (lf 132504104607889) (lf 68725718605909) (lf 3441021)) (node (lf 963857191810515078) (lf 1414163272303001626) (lf 9150666052578913616040) (lf 117658348077086)) (node (lf 35736342700049) (lf 15638012103) (lf 1711436585663037500) (lf 136351656640566))) (node (node (node (lf 7305658333200028598407) (lf 131956831289446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234859) (lf 48934106587159) (lf 3408215)) (node (lf 7674638256168252833928) (lf 7852204085) (lf 1585320401323032608) (lf 123154966773776)) (node (lf 50031738740763) (lf 105565801316524) (lf 925743) (lf 12885426211)) (node (lf 1008911880453079184) (lf 7315529805) (lf 3244301) (lf 12885540928))) (node (node (lf 9597722763) (lf 3288719403) (lf 66526963769431) (lf 3539297)) (node (lf 14161240211) (lf 101717107957911) (lf 860261) (lf 14362001432)) (node (lf 8117414157133615890572) (lf 106115490054304) (lf 1085497268139327664) (lf 1335410)) (node (lf 1417385) (lf 5302214671) (lf 3490079) (lf 15435874371))) (node (node (lf 918828891648401546) (lf 62126769446929) (lf 136904298930389) (lf 3506547)) (node (lf 47830433718279) (lf 66524816023593) (lf 127558852821158) (lf 10469621788)) (node (lf 18144022470681) (lf 1630279) (lf 112434528969722038816768052) (lf 131953073193006)) (node (lf 127005875298439) (lf 123709085524113) (lf 3391797) (lf 123159664394326)))) (node (node (node (node (lf 2617434119) (lf 15033319520) (lf 2617434119) (lf 2617434119)) (lf 15637749897) (lf 6241853525) (lf 3195205)) (node (lf 1187857) (lf 1466419) (lf 68725987057741) (lf 9663873040)) (node (lf 84628054252200188107210772) (lf 35738222026805) (lf 1859787) (lf 15369224222)) (node (lf 88521357631633) (lf 14027399305) (lf 3187075) (lf 639034))) (node (node (node (lf 40134926082057) (lf 16107061360) (lf 40134926082057) (lf 40134926082057)) (lf 11879686315) (lf 1540278906820018198) (lf 3359067)) (node (lf 1812127763) (lf 16443154611) (lf 123709890961569) (lf 9664610320)) (node (lf 87421711769739) (lf 1581121) (lf 1974385) (lf 1335374)) (node (lf 417827) (lf 14027432139) (lf 3195157) (lf 12885729344))) (node (node (lf 13624270987) (lf 3154436111) (lf 66526963769429) (lf 3342691)) (node (lf 29139004497941) (lf 101167352037526) (lf 1908965) (lf 15435874328)) (node (lf 1288047087694594070) (lf 614467) (lf 64329148424243) (lf 1335420)) (node (lf 1876141) (lf 53331750412365) (lf 3227941) (lf 1015875))) (node (node (lf 43431850270727) (lf 132503030849709) (lf 1117015867454554312) (lf 3252619)) (node (lf 30238650327047) (lf 136901614297269) (lf 1908841) (lf 126454307012636)) (node (lf 18144022437905) (lf 47834057990151) (lf 66528305946681) (lf 12214288438)) (node (lf 1384489) (lf 1008921229187940496) (lf 3506487) (lf 131955757547606)))) (node (node (node (node (lf 11208302727) (lf 16107044965) (lf 11208302727) (lf 11208302727)) (lf 11745468587) (lf 14832804051) (lf 3342663)) (node (lf 114909770817679) (lf 92484965266054652776169490) (lf 123709890863261) (lf 95667175669776)) (node (lf 50029859676187) (lf 33539064504349) (lf 68726792233005) (lf 136350046027806)) (node (lf 123705863954577) (lf 1663051) (lf 3293443) (lf 827450))) (node (node (node (lf 1006739467) (lf 1015922) (lf 1006739467) (lf 1006739467)) (lf 11879686285) (lf 118761685926086) (lf 3539291)) (node (lf 5570256915) (lf 12685058197) (lf 123709823844512) (lf 10603446296)) (node (lf 85837127663781805736280084) (lf 1441187618913386528) (lf 7584161873) (lf 1335386)) (node (lf 1466531) (lf 14027432077) (lf 3424537) (lf 12885835840))) (node (node (lf 15944059559947) (lf 96768768688270) (lf 53332287234073) (lf 3244397)) (node (lf 1237015) (lf 31339772813337) (lf 7047274595) (lf 1015832)) (node (lf 88521357582479) (lf 11953940565911115726914) (lf 1666395090623021106) (lf 11677491246)) (node (lf 88859811084653856798556166) (lf 62128917192783) (lf 3309863) (lf 827470))) (node (node (lf 43432789794827) (lf 106114751783057) (lf 1558296054712647706) (lf 3449251)) (node (lf 100615985488019) (lf 136902151184565) (lf 132506789404873) (lf 10469998620)) (node (lf 53328528793617) (lf 117661167575174) (lf 1693419987324829752) (lf 117659958689846)) (node (lf 3825606697) (lf 1728595) (lf 3440955) (lf 15033172058))))) (node (node (node (node (node (lf 1204359) (lf 933978) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 102158438002440724053245970) (lf 3408193)) (node (lf 87420906365063) (lf 132503030833297) (lf 53332555817037) (lf 3375485)) (node (lf 118209782210711) (lf 1116998273120780456) (lf 136905372803241) (lf 105563719991326)) (node (lf 35736342732817) (lf 99135754527527676485877768) (lf 136904768684216) (lf 126456051843126))) (node (node (node (lf 11208417415) (lf 16644874360) (lf 11208417415) (lf 11208417415)) (lf 3288703019) (lf 16443482325) (lf 3539279)) (node (lf 7674566190327676371080) (lf 4094074931) (lf 1843297) (lf 9664315408)) (node (lf 32437673615379) (lf 68723839311901) (lf 1080994217999302828) (lf 12215148598)) (node (lf 123708011454609) (lf 1679437) (lf 3514795) (lf 16643981370))) (node (node (lf 2885902347) (lf 8707709976289488486540) (lf 53332287348821) (lf 3440993)) (node (lf 12013723795) (lf 1396146674501828630) (lf 13060754226330580041762) (lf 12885426200)) (node (lf 8117414157133615939732) (lf 106115288670369) (lf 132506789224625) (lf 16107044899)) (node (lf 1384611) (lf 5436465223) (lf 3359007) (lf 737347))) (node (node (lf 95117487743115) (lf 62126769446959) (lf 123709622509769) (lf 3359091)) (node (lf 30238650343447) (lf 66524279136281) (lf 128108608413863) (lf 10469457948)) (node (lf 87971601760398) (lf 1876173) (lf 68727329415221) (lf 11677769774)) (node (lf 100617059360903) (lf 123709085556881) (lf 3162419) (lf 16643981390)))) (node (node (node (node (lf 1335443) (lf 15369764960) (lf 1335443) (lf 1335443)) (lf 15637815465) (lf 6241820755) (lf 3522881)) (node (lf 96217938911367) (lf 7084346957107568115856) (lf 68725718605901) (lf 3506557)) (node (lf 963870385950048390) (lf 1414163272302936090) (lf 1941731) (lf 10603937822)) (node (lf 53328528744465) (lf 13490512009) (lf 1711436585662906428) (lf 12214829110))) (node (node (node (lf 13745036271623) (lf 15435972710) (lf 13745036271623) (lf 13745036271623)) (lf 7315267629) (lf 1540279456911474758) (lf 3424599)) (node (lf 1204243) (lf 93091568025198314593337364) (lf 1585320401054597152) (lf 15369109520)) (node (lf 50031738707987) (lf 105565801316508) (lf 843855) (lf 12886237248)) (node (lf 1008911880453062800) (lf 5436448781) (lf 3326221) (lf 117660629778496))) (node (node (lf 10403029131) (lf 3288719375) (lf 53332287348761) (lf 3162467)) (node (lf 14161436819) (lf 100617327796375) (lf 893029) (lf 737304)) (node (lf 1302559) (lf 106115489988768) (lf 132506990543024) (lf 16643981347)) (node (lf 1482921) (lf 5302181903) (lf 3522847) (lf 16107044931))) (node (node (lf 918828892453707914) (lf 91882494582086001678942224) (lf 136904298930377) (lf 3539315)) (node (lf 47832447000599) (lf 66524816023577) (lf 1044962122311188646) (lf 117658213859356)) (node (lf 18144022470673) (lf 47834058006599) (lf 136905641074869) (lf 11677876270)) (node (lf 6715398561535624495238) (lf 132505178546321) (lf 3359031) (lf 14362124374)))) (node (node (node (node (lf 4764917767) (lf 136354475212896) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 7852466261) (lf 3227973)) (node (lf 82209907429036952849072140) (lf 32439284441139) (lf 68725987057693) (lf 85771570872336)) (node (lf 84628054252196339615170568) (lf 35738222026797) (lf 1859755) (lf 126454441230366)) (node (lf 106113677910173) (lf 15638143177) (lf 3195139) (lf 14362001466))) (node (node (node (lf 109962438189190) (lf 136355548954736) (lf 109962438189190) (lf 109962438189190)) (lf 12684992683) (lf 119311441748167) (lf 3391835)) (node (lf 3422740499) (lf 12685090997) (lf 123709890896033) (lf 136349106503696)) (node (lf 85772310036618) (lf 35738222010417) (lf 7584194665) (lf 14362001443)) (node (lf 811043) (lf 14832738507) (lf 3227925) (lf 15369502784))) (node (node (lf 11476885643) (lf 97318524510375) (lf 53332287332377) (lf 3211625)) (node (lf 10182981059645553156114) (lf 100617260679318) (lf 1941733) (lf 16107044888)) (node (lf 1288047087694594062) (lf 680003) (lf 1666395641519816786) (lf 100067235512366)) (node (lf 1876149) (lf 44535523155985) (lf 3309861) (lf 14362001486))) (node (node (lf 25840603766799) (lf 106114751783081) (lf 51133398278171) (lf 3375481)) (node (lf 47830836371463) (lf 106115288719529) (lf 66527500509225) (lf 131951865233436)) (node (lf 35736342749209) (lf 98531217785703672605851654) (lf 1693419988130267224) (lf 105565330604086)) (node (lf 3288670247) (lf 1080978823225868432) (lf 3522871) (lf 14362230870)))) (node (node (node (node (lf 13355786375) (lf 16108003440) (lf 13355786375) (lf 13355786375)) (lf 11611234443) (lf 16443416787) (lf 3457353)) (node (lf 114909770817677) (lf 92487031301390908245950482) (lf 123160135106764) (lf 100065222246416)) (node (lf 32437539397651) (lf 68723570860077) (lf 13429734148748914294828) (lf 10604216350)) (node (lf 123708011454623) (lf 50033081294923) (lf 3326211) (lf 1876026))) (node (node (node (lf 1812045835) (lf 16644014200) (lf 1812045835) (lf 1812045835)) (lf 15906250925) (lf 118761685926038) (lf 3244381)) (node (lf 5570453523) (lf 16443220149) (lf 123709823778976) (lf 1335320)) (node (lf 85837127663781805736280076) (lf 1441187618644951072) (lf 7584161841) (lf 15033172003)) (node (lf 1859747) (lf 15906611405) (lf 3522841) (lf 136352327729216))) (node (node (lf 24740957921293) (lf 96768768655502) (lf 66526963769369) (lf 3309933)) (node (lf 17044108140563) (lf 66524279136309) (lf 57731273482279) (lf 86871887822876)) (node (lf 87421577519247) (lf 1679561) (lf 2007157) (lf 11677581358)) (node (lf 100617059377319) (lf 53331750412305) (lf 3244331) (lf 1876046))) (node (node (lf 43432789794823) (lf 132504104607919) (lf 1558296054712582170) (lf 3506553)) (node (lf 118208171532435) (lf 136902151184553) (lf 132506789404841) (lf 10940039198)) (node (lf 53330676293663) (lf 126457260597382) (lf 136904835801273) (lf 12214550582)) (node (lf 7046832169) (lf 63228026200147) (lf 3506491) (lf 827482))))) (node (node (node (node (node (lf 1335431) (lf 16643981402) (lf 1335431) (lf 1335431)) (lf 15637749927) (lf 118211795902611) (lf 3440961)) (node (lf 96216999387271) (lf 106114751733905) (lf 68725987057755) (lf 3391869)) (node (lf 118209782145159) (lf 1116998273120764072) (lf 8855486620552901755048) (lf 10603749406)) (node (lf 53328528777233) (lf 14027399367) (lf 68727329235005) (lf 131953610063926))) (node (node (node (lf 13355901063) (lf 1015909) (lf 13355901063) (lf 13355901063)) (lf 4094009387) (lf 16443416725) (lf 3293523)) (node (lf 7674638256168252850316) (lf 7852171315) (lf 1585320401323098192) (lf 117657408552976)) (node (lf 32437673615371) (lf 106115557138589) (lf 925799) (lf 475171)) (node (lf 864779649745649808) (lf 5436448843) (lf 3547567) (lf 1015866))) (node (node (lf 5033385995) (lf 1433647) (lf 66526426882133) (lf 3490145)) (node (lf 14161207443) (lf 1396146674501730326) (lf 126459139874978) (lf 548888)) (node (lf 8117414157133615939724) (lf 869298094524989600) (lf 132506990739664) (lf 16107462768)) (node (lf 1417379) (lf 5436465167) (lf 3408159) (lf 15033172035))) (node (node (lf 112709673787531) (lf 35737416605713) (lf 136904298930391) (lf 3391859)) (node (lf 47830836387863) (lf 35737953542169) (lf 127008828350631) (lf 105563585773596)) (node (lf 87421510402190) (lf 1876181) (lf 68727597867093) (lf 15369355310)) (node (lf 127005875364007) (lf 132505178579089) (lf 3309875) (lf 1015886)))) (node (node (node (node (lf 89070240874630) (lf 126458870415456) (lf 89070240874630) (lf 89070240874630)) (lf 12416524425) (lf 7852433491) (lf 3547567)) (node (lf 711647915559436422) (lf 8855234388183685070992) (lf 68725718605853) (lf 3539325)) (node (lf 48929945346057) (lf 1414162721943142426) (lf 15906660523) (lf 123155906297886)) (node (lf 53330676293657) (lf 14564335817) (lf 1711436585126035516) (lf 12885426234))) (node (node (node (lf 22541666230281) (lf 136354877866086) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 1540279456911474710) (lf 3490135)) (node (lf 1543675923) (lf 12416622771) (lf 12986944727638820388896) (lf 126453501706256)) (node (lf 50031738707979) (lf 105565801250972) (lf 843823) (lf 1335363)) (node (lf 319523) (lf 7315628109) (lf 3457297) (lf 12885639232))) (node (node (lf 10403045515) (lf 3154468903) (lf 66526426882121) (lf 3195235)) (node (lf 1220629) (lf 101167352135846) (lf 958565) (lf 15033171992)) (node (lf 17044242358287) (lf 106115221553312) (lf 132506722107568) (lf 16644333688)) (node (lf 1876137) (lf 12322785372643846045710) (lf 3178789) (lf 933955))) (node (node (lf 1171471) (lf 106114751783085) (lf 1008925627905638600) (lf 3309941)) (node (lf 30238650327059) (lf 66524279021593) (lf 127558852591782) (lf 10469720092)) (node (lf 35736342749213) (lf 56630687899719) (lf 134705476960436) (lf 136351119769646)) (node (lf 8486285992611741450374) (lf 132506252353681) (lf 3408183) (lf 15369683030)))) (node (node (node (node (lf 9597689991) (lf 15033401440) (lf 9597689991) (lf 9597689991)) (lf 10994466657705893576714) (lf 7852433429) (lf 3293509)) (node (lf 82209907429036952849072136) (lf 63225610018867) (lf 105180088500219139439820828) (lf 86871082516496)) (node (lf 1269787) (lf 35738222026781) (lf 129757540335786) (lf 131951999451166)) (node (lf 123705863954589) (lf 14564270217) (lf 3227907) (lf 737338))) (node (node (node (lf 109962438246537) (lf 16107143280) (lf 109962438246537) (lf 109962438246537)) (lf 11611234445) (lf 119311441748119) (lf 3440987)) (node (lf 5570224147) (lf 12416622741) (lf 123709622460577) (lf 9664692240)) (node (lf 86871821664394) (lf 1441187618913452080) (lf 7584194641) (lf 14362632278)) (node (lf 1368227) (lf 14832771277) (lf 3277077) (lf 126456722931776))) (node (node (lf 13624369291) (lf 97318524477583) (lf 66526426865689) (lf 3342697)) (node (lf 99516339626131) (lf 1515577) (lf 2007269) (lf 933912)) (node (lf 1288047087694561294) (lf 811075) (lf 1666395641519816754) (lf 11677417518)) (node (lf 1026919682631073954) (lf 53331750412361) (lf 3326245) (lf 737358))) (node (node (lf 43432789811215) (lf 97318524493969) (lf 50033349713947) (lf 3408249)) (node (lf 47832447049751) (lf 136902151184567) (lf 108807456308923179341512744) (lf 10469916700)) (node (lf 53328528793625) (lf 127008023060679) (lf 1693419988130267192) (lf 12214362166)) (node (lf 3825541159) (lf 1080987069898653840) (lf 3359035) (lf 136353804124246)))) (node (node (node (node (lf 10134610055) (lf 933989) (lf 10134610055) (lf 10134610055)) (lf 11745452171) (lf 14832836821) (lf 3162443)) (node (lf 97317584773257) (lf 100617462112403) (lf 123160135106716) (lf 9664151568)) (node (lf 50029725442067) (lf 68723570860061) (lf 16175177933) (lf 11677319203)) (node (lf 106113677893777) (lf 50033081278475) (lf 3350935) (lf 15435874362))) (node (node (lf 2885787659) (lf 12684992653) (lf 118761685827734) (lf 3318163)) (node (lf 10134659219) (lf 9002857885867424759956) (lf 123709555343520) (lf 11677319192)) (node (lf 103914386186381) (lf 106115557171377) (lf 7583965233) (lf 15033720928)) (node (lf 368681) (lf 14832738445) (lf 3391773) (lf 12885917760))) (node (node (lf 42333143965709) (lf 96218677297294) (lf 66526426767385) (lf 3342701)) (node (lf 30238247673875) (lf 35737953558553) (lf 7047274567) (lf 10940022812)) (node (lf 720663361889681550) (lf 1745097) (lf 68727597867123) (lf 117659421818926)) (node (lf 96218610196615) (lf 62127843434513) (lf 3309867) (lf 15435874382))) (node (node (lf 43433863667727) (lf 132503030849681) (lf 1558295504352788506) (lf 3539321)) (node (lf 118209782145171) (lf 864792845495992488) (lf 136904835915977) (lf 95668115193886)) (node (lf 18143888220177) (lf 4899528713) (lf 136905574121688) (lf 123157516910646)) (node (lf 7046897705) (lf 63228026216531) (lf 3522875) (lf 1876058))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20fe29385290fbd 0x1da2420c38f06d1 0x1daa421c82b0a56 0x210e42185270a5e) (w 0x180c422c6910b89 0x1b4a424c153108f 0x117436a484b88ba 0x54a426c8351022)) (q (w 0x169c306484f8256 0x203a428c33d0c1b 0x182a425c82f1096 0x214e2e5833d0b4a) (w 0x181c42ac67b0cf1 0x2166095879890af 0x19e442dc67b0c89 0x217e2bc84ad10bb))) (q (q (w 0x1902430c17d0959 0x21960ab8863908a 0x15e2433c6910ce9 0x1a442fb486985da) (w 0x17b2435c6410bef 0x1174365486790ce 0x21be16b82d090db 0x1732438c3b31081)) (q (w 0x114436745cd8b4e 0x200c24486f490e7 0x21de07b884e90eb 0x55243cc3170de9) (w 0x66c0b2487b8256 0x179634085e490fb 0x21fe0e1829d0b9e 0xb0a440c10502cd)))) (q (q (q (w 0x1394284488385c2 0xc6419b48858716 0x153c1dc8548910f 0x222e00d80349113) (w 0x22361c3838f087d 0x180a150c2af0541 0x2246184888f8bee 0x55a449c19d02c9)) (q (w 0x19cc2da48958b92 0x18f433986148b6b 0x13aa24bc49706b6 0x1a24321463d83ce) (w 0x226625588978d0e 0x3a44dc737001d 0x22763aa87250116 0x191a2d4c5a90d09))) (q (q (w 0x2286305889f8c92 0xa241a748a38956 0x229e1f484be914b 0x1712454c5a30be1) (w 0x218c25545c58b52 0x1a1c34486049157 0x18ca457c33b115b 0x22ce32088b18d22)) (q (w 0x17e245ac5a50bf9 0x22e62e388b78d12 0x3a45ac8b50c71 0x22c4342473b8e76) (w 0x22f6451833a9177 0x3a45fc753001d 0x1cfc007472d8e5a 0x1ca6394800e8e7f))))) (q (q (q (q (w 0xcc2460c1310266 0x230e1a5834f0472 0xcea462c1e704b1 0x1a442f648c79142) (w 0x232642b85788bdb 0x17ca465c5ed0c05 0x19ec31648cd8b4a 0x10c4468c5c9119f)) (q (w 0x18a6348862891a7 0x22a42e448d58cea 0x1c96392800e91af 0xb5246cc26f0699) (w 0x18a432048db83ce 0x1a1e344868691bb 0x75a2d2c5a50b95 0x1cdc0eb45cb84de))) (q (q (w 0x18441ad47378fde 0x20a43a981d691bf 0x1c5c29487088ea7 0x238e29487aa91c3) (w 0x167c2eb48e58f72 0x22c0b1459f8386 0x172e13a85ca8baf 0x239e0db81bb05a9)) (q (w 0xd22474c08b02cd 0x22dc2f748eb84fa 0xb24477c30b11db 0x188e348862291e3) (w 0x16ca479c6890c69 0x9f441b45b38d06 0x13e43f848f58ee2 0x13f427748f78fe6)))) (q (q (q (w 0x19ec44a48f983c2 0x13e43b545f18be2 0xa0c1a648958ed2 0x6dc0dd82ce91f7) (w 0x23fe15882ce91fb 0x172a480c8d302ad 0x172e47e81e711fe 0x97a47ec1e709dd)) (q (w 0x14b438448ff83ce 0xffc40049038e2a 0xc5c37d4905905a 0xc5c3d149078632) (w 0xc943b849098dee 0x14c43d5490b8dc2 0x55a487c759121b 0x13e4470491190a6))) (q (q (w 0x1c8400749139206 0x239e473800e8e43 0x1eac48ac52d0f6d 0x1f5429687f0922f) (w 0x1cce399800e9233 0x10f248dc2731111 0x6dc0f7491d880e 0x15241c8850883df)) (q (w 0x9d412e491f8a9a 0x464379492183ba 0x1602491c79f0e2a 0x153a492c4d309ae) (w 0x1fea493c38f072a 0x24a63788817091e 0x24ae26a83b90a49 0xc0618281cd0601)))))) (q (q (q (q (q (w 0xc160e581d10605 0x19a22fcc5f90611 0x1a4433246698cf6 0x24be104828c925b) (w 0x1634498c8ad0671 0x24d6456858c9267 0x199249bc6890bdd 0x217425745a98b52)) (q (w 0x199615a8330895f 0x19e42c685a30d15 0x19e634386768b47 0xc2a49cc19502c1) (w 0x24f619c893b911e 0x164249fc18f0d95 0x11742bc49418d02 0x25162af871a9287))) (q (q (w 0x1c72333c6890ccd 0xb7c3654945928a 0x164c2c88000928f 0x164e2af85588b23) (w 0x252618488ed0591 0x1b624a5c2ed0d95 0xc324a6c2df05c2 0xcc41a4494f911e)) (q (w 0x7344a9c28912a3 0xb7c3b949558396 0x169e2d385fe92af 0x250a2ffc55f0b19) (w 0x1174257894385ca 0x6f426884c6895f 0x25662fb8684898f 0x15242a6839107e5)))) (q (q (q (w 0x257642e857a92b7 0x257e0ec821504bd 0xb0a4b0c2e50d91 0xb8438248ed91da) (w 0x259614c855a92c7 0x259e02a805102c5 0x25a619c88cb0589 0x25ae11a823904b5)) (q (w 0xc2a4b6c20104b5 0xbd41a4496f8532 0x25ce14380a292e3 0x151a4bac4fb0a8d) (w 0x1a0430f49778a32 0x25e60ce81608c3f 0x2aa4bdc55f0fcd 0xb943de497d872e))) (q (q (w 0x26061c4837c92ff 0x1b9a4c1c441087a 0xa42204985863e 0x16842fc4987804a) (w 0x14222d0c5ef042a 0x17e62a3854d041a 0x2626230846506d1 0xb5c17282d30ee9)) (q (w 0x26360cb84bc9317 0x18d2236c46d06d1 0x72c1834937926e 0x264620d8368931f) (w 0x15fc2c282b90add 0x265622885789327 0x87c12f49978abe 0x1af635e800e9333))))) (q (q (q (q (w 0x266e1a782b50699 0x2924cec6850b1d 0x2040538287006a 0x44a08610933f) (w 0x714007461186b6 0xd2c1048302838b 0xfa41b44941869a 0x15fc26b89929343)) (q (w 0x269604081629347 0x269e25f83b70975 0x26a61ae836308e2 0x26ae0b180c31125) (w 0x26b625e838f0975 0x26be040819b02c5 0x12a24d8c38906f5 0xd8c25048c7918e))) (q (q (w 0xf84256449f893e 0x26ce43184a88943 0x131a4dac0e702a5 0xa7c16844e789ce) (w 0x26e634485c6936f 0x5e418588b902a9 0xf9425e49bb8632 0x24dc16249bd834a)) (q (w 0x24de1ff829908f6 0xe761ce839f0c21 0x26fe1c8838709dd 0x10f24e0c8b90619) (w 0x17c416249c388ce 0x271619283388be3 0xfd2464c8c90671 0xd7c25c84bb0342)))) (q (q (q (w 0xfbc34e49c786c6 0x27260c7818b0efe 0xd24e5c2890a91 0x76107801d071a) (w 0x12b21c6c4f90a9d 0x18d24e6c43111ba 0x13cc2a749b99372 0x11ac23649cf84c2)) (q (w 0x26861f189a088db 0x21c41b483b90a2d 0x218c2564871871e 0x1dc1ee815513a3) (w 0x275608c815293a7 0x26d4073844d11a5 0x1a4c0b686b891a7 0x29c00b803493af))) (q (q (w 0x121c23e40178156 0x25b64b6825e93b3 0x22ce23d88b30951 0xe842ce86010c41) (w 0x14a43b546218002 0x2336466862e93b7 0x54c46bc8d70589 0x277e296876893bb)) (q (w 0x18b6316885b0951 0x55a42dc9df0eb9 0x54a4f0c42f11a2 0x13f427549d193a2) (w 0xf5c25649e383c6 0x279e22e86be93cb 0x163a30cc61906b5 0x63c19c89e9915a))))))) (q (q (q (q (q (q (w 0xf4425549eb8632 0x27be18c875693db 0x18ba4f8c44d0d7d 0xdf421d462f8c92) (w 0x17d630785f493e7 0x10f24fac31f0dc1 0xc2a4fbc43b004e 0x1a342c749f9863e)) (q (w 0xb22323c6470c92 0x27dc4f949fb8bea 0x12ac431815493e7 0x27f623384b890c7) (w 0xb3c168802503dd 0x280607b815293ff 0xb4a501c2ed0d7d 0x233c2174a058412))) (q (q (w 0x282606382d0940f 0x140427582030b09 0x28360f184ea9417 0x1d7230ac61506b5) (w 0xdea507c76b0a52 0x284627484eb0052 0x13e42bf4a1389e6 0x285e1038506942b)) (q (w 0x129a50cc55d0b19 0x11cc21e4a1b91ba 0x185e30b835a943b 0x15d250fc19d134d) (w 0x119c4f94a2190ba 0x18e632486389447 0xce2501ca030eb1 0xc441a44a2590ae)))) (q (q (q (w 0x12f420f84be944f 0x28ae27985489453 0x151a516c9590b19 0x13c0b24a2f89f2) (w 0x59c37f4a3182c2 0x1d640d2869a9467 0x16340aa890b00ee 0x1a4434486850b8e)) (q (w 0x46c23d86330c6a 0x18ce0b487710dc2 0x160a31ac07702a9 0x814445469185ee) (w 0xa8e0dd82a2840b 0x15ba0f6c1b703d9 0x6e4110456f89ae 0x7c60db81f08443))) (q (q (w 0x141a442c4d31109 0x134c285450789a6 0x149626a85248a17 0xa82284c4d30a11) (w 0x6c410b42a18376 0x13de26584f6842f 0x15aa1d0c3530741 0x6cc14e456b899e)) (q (w 0xa6e0d9829a853b 0x101228ec4cd0a39 0x6bc0ed440586aa 0xdd61a8837483b7) (w 0x2662262c1b50989 0x6cc43f488b8116 0xcfe19f85ca8367 0x271a2e5c2ed1315))))) (q (q (q (q (w 0xd4c310487f8932 0xe761a9839c8c43 0x22cdc59b0001 0x1654000459d8b3a) (w 0x165e2cb80008b2b 0x70a000c5990001 0x17440e145998b9e 0x17462e981c28b9f)) (q (w 0xab20e1c5d50385 0x184c1ad42ad8bd6 0xe1630e838486b7 0xab22dfc6890b7d) (w 0x19ec2dd42ad8d12 0x16be33185ae8b77 0x17021c2c6630709 0x183c2d845c18c92))) (q (q (w 0x16f630785bc8b63 0x19322e1c60f0b85 0x1a042ec45d38d02 0x1766341864e8bab) (w 0x173a2cac6830b29 0x1a0c1ad45cf8d06 0x165e339859686b7 0x18522e8c6730ba1)) (q (w 0x198400045eb8ce6 0x183e31f86268003 0x185a2cdc63f0b35 0x18042d646138c7e) (w 0x178630085e08b5b 0x16722f4c6010bd1 0x6dc007459d8c02 0x7260e4800e836f)))) (q (q (q (w 0x3a0dec1bd001d 0x6ec00741b98372 0x71e0e3800e8377 0x3a300c72f001d) (w 0x1d0c00746158dfa 0x18763a5800e8c2f 0x3a313c747001d 0x1d3c007463f8dbe)) (q (w 0x3e34c800e8c93 0x75a003c00703ad 0x340eb400b8016 0x13241ab84c4801b) (w 0x1316103888483af 0x234a326c17b13a5 0x111c309464f82ee 0x22dc1854447889e))) (q (q (w 0x1d6417b8754889f 0x198e09189f88cc3 0xa82339c1050ea9 0x1c0dd42a18596) (w 0xc5c19c42cb8016 0x1a0617689c48cf7 0xcf2341c3bd0a99 0x183c2f3468985da)) (q (w 0x1632202c29d080a 0x179e240849b13ea 0x183e2bc88d5085d 0xb12227c44f0b8d) (w 0x19cc37f46998bea 0x58c02581428ce7 0x3ec0de46df8266 0xca41a646fd8202)))))) (q (q (q (q (q (w 0x1d0e2e2858e8e5f 0x1d1e18c82ed0671 0x284a3a5c9e90675 0xaec06c474f8986) (w 0x5840a18147017e 0xaee2ce8652828f 0x126c1f281a10979 0xcf442b857a910b)) (q (w 0x151c13084f311a7 0x1c390498b8a9a 0x4d2390c00b001a 0x46c4da49c7800a) (w 0x5a40d186bf0dc2 0x21be149886e93a7 0x153c28c82610e95 0x281a3a5c4f90a8e))) (q (q (w 0x289a4fac5c908a2 0x100c1ce49f985ae 0x284e45d847a940f 0x216a307c0ed0c1d) (w 0xbf4390485b942a 0x11ea513c76705f6 0x284c2c64a359372 0x1d5c509c31f0246)) (q (w 0x1b84240875f07fe 0x1dbc2af87610932 0x1d9c1b487710eda 0xa640ac8672946f) (w 0x22c423e86630796 0x1a3c34285cd0b4e 0x1d5c18f81230b1a 0x1d74339c0db0abe)))) (q (q (q (w 0x107c2408a37087a 0x1d8424c86e10836 0xda43b8876d0ede 0xcdc3304a378ece) (w 0x163c33185390532 0x22c430685a70d0a 0xc7c091847b0c76 0x1dac1ff82d70eae)) (q (w 0x216c37087710902 0x1db43b084990ebe 0x107c2128a370b06 0x11ea330c76706d2) (w 0x216e2c686630aa6 0x19845078a151445 0x107c2128a370836 0x542330c76706d2))) (q (q (w 0x27720a8c42f11a2 0x22bc2c64a378532 0x22be2af848f064a 0x1a3c30686810d7d) (w 0x1d6424783250b1a 0x27d2340c1690abe 0xffc4e989f581ce 0x274e35f819d0dfe)) (q (w 0x6da51cc0ed085d 0xb943074a3b8042 0x168e2d185788c1f 0x28f62af848f064a) (w 0x1144073817313c1 0x290603b86bf147f 0x1d3e2aa874f0ae9 0x39c03b811b02a1))))) (q (q (q (q (w 0x69437086ff0d36 0x5460b481a3033a 0x18a437f80e7085d 0x1474309865c9487) (w 0x291e32a84f6948b 0x9a41908a498b9e 0xcf419c857704ce 0x75a525c6030cea)) (q (w 0x38c06e81290576 0x24b40ab81550aaa 0x1dc2968a4b108a 0x24d215dc55f05da) (w 0x1b8448589c5091e 0x157c15d86ff032e 0x5a438f875b0eca 0x2140b242bb85da))) (q (q (w 0x1bfc03b8a3e9217 0x28fe0b989b4926b 0x542340c6810dc1 0x1dc20a8c6bf08a2) (w 0x24d434d4a4b947a 0x292c37081a1032e 0x1d6435f845105da 0x19ca0a8c3ff02a2)) (q (w 0x1b84339c771091e 0x1dc2526c1a3126b 0x2114301833913de 0x4ac3ab49ef82a6) (w 0x27be0b486ff13de 0x280c4f781971269 0x10f406d8a4d0eb2 0x12ec3ae81510ebe)))) (q (q (q (w 0x11ec247877082a3 0x46c0aa85c711e6 0x1a6c37086ff00ee 0x5a40d281a3033a) (w 0x1dbc0a883fb0976 0x24d63ae876d0cc2 0x145a340c87f0d01 0x8541cd84c30a32)) (q (w 0xc3423f85550b16 0x22dc47986670d0e 0xfbc34d86350b8e 0x157c09583190d02) (w 0x1d740b487710eae 0x1dc2340c6ff0eb2 0x14cc525845f0576 0x1afc34d83f505da))) (q (q (w 0x1a040cb819b0dc2 0x12ec3ae89350eb2 0x1dbc0a883fb0972 0x1db43b383690cc2) (w 0x123c50941518ec2 0x1a0606d81648577 0x1d3e3a7855f0ee1 0x199c33a852d0ed2)) (q (w 0x24d63ae862b0c52 0x18dc33488550e9d 0xe740b0811708fe 0x39c07087690dfe) (w 0xdcc1b8836d01b6 0x1c7c3b2842d085e 0x24d43ae875f07fe 0x1afc221876f0816)))))))) (q (q (q (q (q (q (q (w 0x544230875f07fe 0x3863b6876706d2 0xd3c1a58239051d 0x1d3e188834a8817) (w 0x290a070c0e10ec1 0x15e43708675032e 0xbb41ff855f147a 0x24d64e987590ee2)) (q (w 0x27be17683191191 0x1afc07089350ec1 0x54422184610ebe 0x1db43b7876706d2) (w 0x5462d3866281c3 0x152249ac4f91421 0x289c1a28a038a42 0x1bfc09586349427))) (q (q (w 0x163424786e1032e 0x180c30288450d0e 0x284c3ac83190672 0x13e42ae858505ae) (w 0x1d5c4ef8169142a 0xfbc34d84bb0eba 0x11ac33084b9141e 0x386070876706d2)) (q (w 0x163416b855d0b05 0x38607087708cc3 0x216e247812310b5 0x11ea070c0e10ec1) (w 0x276a507c11b091e 0x269c0704a1387c6 0x684520869a944f 0x157c2478632947b)))) (q (q (q (w 0x19cc21e46338dc2 0x1bfc3af863307f6 0x22bc3ac8a1f13a6 0x126c2a686e104c2) (w 0x1dac1f184b9077a 0x289c3b881690a52 0x1dbc3b0875d01c2 0x8c22046338eda)) (q (w 0x15d427985468ce7 0x12f24e9c63710aa 0x122c3094a139426 0xdb40eb84790ca2) (w 0x24b421685550792 0x13642ba86750c52 0x274c2a385f909e6 0xffc2af83a50a3e))) (q (q (w 0x15d433c85e6944f 0x1dac2a384f30eae 0x157c1de83b70a52 0x1dbc3ae80e11426) (w 0x18cc3b884430eda 0x1c863b387208bcf 0x10b4509c3c5094d 0x18dc47988cf0c86)) (q (w 0x129c46e842c9483 0x290423c83c30792 0x156a521c3ff1483 0xa143904a4b8986) (w 0x293e0c78338949b 0x10fc21d80c70811 0x1634117851c818f 0x196c28e4a518b12))))) (q (q (q (q (w 0xddc27d84e894a7 0x279e4f3876e94ab 0x15d42c484f312ed 0x295e145834c92ef) (w 0xff40ff835b148d 0x215423c85750af2 0x291e342868b1162 0x274c2f583fd08f1)) (q (w 0x162452885190cb6 0xf0c1eb83d3148e 0x17ae2af852d07a2 0x197c27b835914a1) (w 0x7fc154859f0cae 0x16342ba8579045e 0x191434388550b12 0x157c2f584a70c86))) (q (q (w 0x1c7c3ad87650ee2 0x14b4294876b0ede 0x75c2ab41ff93ce 0x7fc24387708bd7) (w 0x15341c8854883ff 0x274e145854e8caf 0xd320ffc1ff0ed9 0xa2c1a749e7833e)) (q (w 0xe242394a47833e 0x7fe0ff876094b3 0x163452dc8970951 0xce445084a894bb) (w 0x184c32e8a5094bf 0x13c41c584ea94c3 0x29961bc843e94c7 0xb42533c8ab02a5)))) (q (q (q (w 0x28f437f4a698192 0x268425e4a3d832e 0x14341c484e894d7 0x13ec4d08547097e) (w 0x14b429487690ed6 0x1b8451e85e706be 0x157c3b083ff0576 0x1d8c3b787670eda)) (q (w 0x1d5c3af877103fe 0x29ac23084ba8ed3 0xfa41f180e0947b 0x147c4c54a6d8972) (w 0x12dc4c486bf05da 0x28f453681690886 0x7fc3b187690ece 0xe1c0634a6f8ede))) (q (q (w 0x29bc4ed4a7186be 0x11944534a6f8eb2 0xddc06345e78bce 0x18cc4ef8a7386be) (w 0x1d8c3b485e70966 0x29be53789db03fe 0x25de343885512ed 0x46c31a85c70b92)) (q (w 0x1b8437f8761091e 0x5a40d1819d0d36 0x157c3b38a3d137a 0xf8c3b787710eda) (w 0x29bc319844301c2 0x1b860ff87630ed2 0x18cc37084b30bcd 0x12ce0ff87630ed2)))))) (q (q (q (q (q (w 0x29b445381a30945 0x12cc1ae835f08ca 0x7fc3b18a6f0ed2 0x23cc50741ff93b6) (w 0x15742c044b38b8e 0x1a1c19c858d05ae 0x12ac32586430c1a 0x85a2f3c74b07a2)) (q (w 0x2992319c5d10bba 0x13e42f346e18206 0x1d2e17b83488bcf 0xc7c3b4c6470955) (w 0xa40f64a65892a 0xa8a0f6c4eb09d2 0x29b616a82d3055e 0x10fa537c10103d6))) (q (q (w 0xfca53ac37708d2 0x15242a38209149a 0x10040788432949b 0x1006281836881e3) (w 0x29de234846306d1 0x11162488445094d 0x29e627483891421 0x285453dc4251325)) (q (w 0xedc4204a7d89f2 0x140c4c94841883e 0x147c2a34a7f86be 0x2a0e18c83389503) (w 0x264a542c3190675 0x290a543c35f0722 0x1dc4243876d13e2 0x15ba4f8c7630ec2)))) (q (q (q (w 0x282c3904a89857a 0xd8c526850d0a42 0x28544c985850ada 0x29cc4ed876709f2) (w 0x277c0ff89f10ebe 0x264c27c89de8e43 0x1d9c53f80e106c6 0x382390c1ff0e42)) (q (w 0x276a070c35f06c6 0x14a444a47218e42 0x264e0ff88958a5a 0x36c09180d50221) (w 0xc40b387570aca 0x197c30c85b714a2 0x1dc2ce80010dfe 0x1d94037807300e2))) (q (q (w 0xe94294871f0eb6 0x1afc0c6876714ee 0x121c2218a430ebe 0x1c840ff876d0ec2) (w 0xf43084001822e 0xf3c04a802d06fe 0xff42018001012e 0x1d6c3b289d908f2)) (q (w 0x1d9c53b83a50e3e 0x290c3af86bf031a 0x16f42d881ff0eda 0x190445886230c96) (w 0x121c25386430d0e 0x639084430ec2 0x28ca01ec3fd140d 0x8843ab80510256))))) (q (q (q (q (w 0x13a443884390466 0xe72038c1170ece 0x15542ad85630172 0x130c0384095807a) (w 0xc401e847b012a 0x41e58097005a 0x6342d888b1125a 0x129c34d864b0c82)) (q (w 0x15241e883e704c2 0x1c7c3b2851f0a8e 0x29dc294876b09f2 0x1d7c35f84630ece) (w 0x1d8424384431486 0x639081ff0eda 0x1dc2038c319118d 0x64ef87630002))) (q (q (w 0x276c04ac9a11501 0x43b3846d01c2 0x64c9872103fe 0x54a05cc3190bcd) (w 0x227c25640e181ca 0x36606c81488223 0xda20ffc31f10b5 0xd641ba437f8a3e)) (q (w 0x2cc2ce86210c36 0x11e423d8015008e 0x160a1acc42f085a 0x173c2f143758ada) (w 0x10741b4426d84da 0x237c30f83a0873b 0x141427c81ee8743 0x15962268a388ac7)))) (q (q (q (w 0x157c2ba85350b11 0xd661ff83588a6b 0x12a432189770c89 0x1a1c42a85348b6f) (w 0x14d625386430c8a 0x14f62bd853d0679 0x178e2ab829305a1 0x12a230dc8970b19)) (q (w 0x19e42ba461f90ba 0x14d429b853b0b12 0x3dc0ab45358abe 0x1a6e17b834a8a6f) (w 0x19be309866f0ad5 0x58a38fc8510c95 0x9041a6405780ae 0x1d5e0ca834c8e43))) (q (q (w 0x26423b2c4fd1395 0x22c41ac43b5876a 0xd6625486410c52 0x25a23b3c44b0959) (w 0x10223b5c3190532 0x118c20447718832 0x216e10084ee90a3 0x10ba42ec62f0cd5)) (q (w 0xffc216487187fe 0x25de2af88c892d3 0x264607383ff13c1 0x262a4c9c0fb02c1) (w 0x43ae49db85da 0x1d7607285f08003 0x277e1b483bd0a8d 0x13a24f0c0ed126d))))))) (q (q (q (q (q (q (w 0xbf42c249f189f2 0xd2c2128a88940f 0x191c2544a338b06 0x28e6210856e8c8f) (w 0x61c52e4a4d8b02 0x48c23d4a5d892a 0x2a2e29887789513 0x121c038489d913a)) (q (w 0x2a3638f84ac80e3 0x1c92547c45d0d81 0x11443604a918262 0x6343604a938f16) (w 0x2a5e2948778952b 0x2a1254cc2ed0f15 0x1b0254dc4871146 0x6043604a9d8306))) (q (q (w 0x2a8613d825c953f 0x2a42551c31f0b1d 0x27a45424a918266 0x11741768a5e93d3) (w 0x494093859c94bf 0xce4155858c824b 0x253c54241278642 0x12641b44aa58632)) (q (w 0xb9c19c4aa78936 0x2c3924aa98626 0x151a555c783001a 0x157c2aa4aad8a1a) (w 0xe2455684e8955f 0x14a43c3852d0f0a 0x2ab63bc8395071e 0x962558c31f14b9)))) (q (q (q (w 0x121c2db4ab384fa 0x122445945b78abe 0x2aae0038aaa956b 0x25429684f90f09) (w 0x2ade235846d0ef2 0x1dec27c8a8114ed 0x1e0c2968a430f0a 0x1dfc24387790886)) (q (w 0x121c52187789503 0x1a744e987749573 0x13cc360818d031e 0x162434588550aea) (w 0x157c22184870b6e 0x11e41e4877893a7 0x1a1431488b112d2 0x1de255dc3ff0b12))) (q (q (w 0x1c044c88abd80ee 0x1b8c0d081970d3a 0x1dec0b48abb091e 0x1dfc4c484bd0d82) (w 0x1e3420f855f13a6 0x1e0c28c851f06d2 0x274e3c48aad0886 0x5a436086890ee9)) (q (w 0x1dfc37184bd0346 0x1a262408487091e 0xbbc01980d50229 0xa6c2e880db03fe) (w 0xff4152844114c2 0x15542ab83fb0806 0x174c2f285b503ae 0x1b0452886590cb6))))) (q (q (q (q (w 0x1ddc3c18989074a 0x8bc22187810e46 0xce2af858d0b12 0x16dc1458a950d39) (w 0xcc18c877f0eea 0x24b434386890b1a 0x18342de85a71162 0x15d433f86750cee)) (q (w 0x17e4279826109b2 0x274c2af85470a9a 0x2ab422187830ae2 0x1dcc3c687890a66) (w 0x1e2c2338a808067 0xce3c687890066 0x1de208acab90f19 0x1dfa14dc7850a5a))) (q (q (w 0x110c3c18115156e 0x456019877b0f12 0x4bc3bc83c908fd 0x75c05a86510b36) (w 0x10bc2aa8559002a 0x18a4458892d12d2 0x13cc26c85750cea 0x274c2af85470bf2)) (q (w 0x1dec1ff81150f16 0x1e0c3c687730066 0x2ab422187230eee 0xd6200ac77d0f12) (w 0x2a5c3c34033890e 0x97200ac015022b 0x2e43ba4087810e 0x7fc371819508e6)))) (q (q (q (w 0x5840b487890ee6 0x45c2948787155a 0x10dc296878508f6 0x121c1fd8a410ef6) (w 0x1932152c4430efe 0x87c02c42ef8256 0x3f4548889d0e4a 0x1dec37184410206)) (q (w 0x1a1c1528a4303fe 0x190432185a71162 0xf4424384a70c96 0xbbc38087890776) (w 0xecc3b983630efa 0xf9c34e83e30efe 0x110c00a85290f0e 0x1663c685310eaa))) (q (q (w 0x13b2152c3190bfd 0x7844e582590a1e 0x12b43bf43a589fa 0xd3444f8169096e) (w 0xc0c2bc82b50cfa 0x1e2c1e8844305ae 0x121c30d84ac886f 0x5a425b83110efe)) (q (w 0x157c21b834f0692 0x10de1e884430f16 0x16d6274850d0a91 0x14a43c3827d086d) (w 0x27ba21bc5310eaa 0x157c21b87751392 0x14a43c384430f16 0x9fc1f944378d82)))))) (q (q (q (q (q (w 0x10dc27c846b0b6a 0x1dcc3c4877d11f2 0x14b43c280150f1a 0x14c43aa85290f0e) (w 0x1e0c556805906d2 0x16607386c0802b 0x1de22dac27f04b5 0x14ac3aa4015802a)) (q (w 0x16f6139825a8b6f 0x87c4b681f104bd 0x121c50d89688ba7 0x129e24384a68bcb) (w 0x1e2c36087470ee9 0x11ac0d181690bf3 0x240230dc41f097a 0x254236464d81ce))) (q (q (w 0x2a143c6465988d6 0x644256864b0c1a 0x9f434e87750ee6 0x15241e883e704c2) (w 0x1d54221851f145e 0x13e432c877f0a62 0x14a43c3852d0f0a 0x97232dc7830ef2)) (q (w 0x1c961f9868984fe 0x1c94517850f04bd 0xdec50880230052 0x13e432c865b14ee) (w 0x1e1400a8aad0f06 0x1d5429487870a5a 0x1dca32dc7790a62 0x12b4325860d150a)))) (q (q (q (w 0x1dd434e83dd0322 0x1c96130827d04fe 0x1e1c221878d0a9e 0x1de429887550a52) (w 0x22760f084ea8e8f 0x1e243be850d086e 0x14b43c285490ee6 0x1e3432d85310eaa)) (q (w 0x9fc3bc85290f0e 0x1e1c556874707e6 0x1de429887550a52 0x10dc3be4747894a) (w 0x1e3432d87730f12 0x1e143a384fd0ef2 0x1de429487870a5a 0x25b6288854c9203))) (q (q (w 0x1c94272890104b2 0x54221878d0e8e 0x14a43c3852d0f0a 0x1d1e3bc85310eaa) (w 0x1e1c480c51f0a99 0x1c943c649c98a52 0x14c43aa89c90e4b 0x28824e9c5290f0e)) (q (w 0x1e343c484a70abe 0x1e2c2a484f30efa 0x147c4e9872507a2 0x14c43aa865b0e8e) (w 0x110c3bc85290f0e 0x172c0c589768e4b 0x1a7421c83190d82 0x9fc3bd84e50eea))))) (q (q (q (q (w 0x2724513809504fa 0x1ddc3c1836307c6 0x5455684430f02 0x14c43aa852d0f0a) (w 0x1c943bf865b0f16 0x1dcc3c685290f0e 0x172e3bc877d0f12 0x1b8c13c84370c35)) (q (w 0x18c415d825d0c1a 0x25a41ff80230052 0xda44c4877b06f6 0x1e243be855f0b96) (w 0x110c3c1878d0ee6 0x1d5400a836b155a 0x1dfc32d878b0a62 0x1de429487870e4a))) (q (q (w 0x10de3c18aaa802b 0x1e1a2e5c2810e5d 0xd2a2dbc27b0b6e 0xc9c21b461b864e) (w 0xe6400b465b8652 0xd3a055c0ab0426 0x78412c42138332 0x1c96004810c8733)) (q (w 0x50c0a2823f00d5 0x1d1e08d81548e5f 0x247a3aaca7b0afd 0xfca3c0c1cb04e6) (w 0x1dc421f49c98766 0x274e081873e8ee3 0x6b24f7c0c50375 0xd140d64a1b84fa)))) (q (q (q (w 0x289e0f382d29443 0x29060dc81b704bd 0x290e08180fd0e75 0xcea528c10302c9) (w 0xc2a530c317030a 0x3f40b048ed91da 0x1b2c07e86bc94f7 0x80c15182d09503)) (q (w 0x2a4653681ef039a 0x209254ac2990ab1 0xa641614a97924a 0xe541c5843e9557) (w 0x180c2f682c2955b 0x165c2d58060956f 0x10f401189808b2f 0x8c27845ab8882))) (q (q (w 0x3ec44d49818042 0xc3924ab98202 0x21a622888688e4b 0xb4c167810113dd) (w 0x2afe27c84ea9577 0x7340e5820112a1 0xb44167810103de 0x157c22e85a292a3)) (q (w 0xdfe493837e8b47 0x4ea560c13302c5 0x1a5a068c11f01a2 0x1a9208fc07900fe) (w 0x47e08f870900ea 0x1baa561c0f7085d 0x2b163c987090232 0x1e8438b81190de9))))))))) (q (q (q (q (q (q (q (q (w 0x2b2624a84a8958f 0x1872565c59b0bbd 0x2b36410800b000e 0x2b3e13a826f000d) (w 0x2b4613a826f0595 0x962569c08d02c9 0x2c00381b9036e 0x2b5e44f866a95ab)) (q (w 0x96c12c804f1475 0x2b661ff88b29477 0x185256ac00d15a9 0x3438980070016) (w 0x343964adb8e26 0x2b763da80070016 0x72256fc08d0e59 0xaea570c08b011a))) (q (q (w 0x22c56f4ae38abe 0x86404681b895bf 0x866139825904ba 0xdea572c61f0af1) (w 0xffc15d4ae794c6 0x824101825895d3 0x2bb606482d495d7 0x1f82577c21b04bd)) (q (w 0x1bea578c3dd07c2 0x247a579c4870912 0x1ae257ac1d30a42 0x1b3257bc6f908ba) (w 0x142257cc80708ba 0x26842a74509955a 0x23410181f0955b 0x29ea57dc25b04b2)))) (q (q (q (w 0x22c0074a7b8262 0x59a57ec08d0112 0x12542574aff811a 0x4144734b0187ba) (w 0x2c160f282d49607 0x239a583c4871165 0x2c260828081010a 0x59a24fc49f0781)) (q (w 0x102450e4b0b8122 0x202250ec35d06c6 0x2bce57986ef092a 0x1aca4bdc97b0fc5) (w 0x2012586c6b70abe 0x18b44384b0f8abe 0x2a41dd806c8c5b 0x5fc34e40a98146))) (q (q (w 0xd741af84a29623 0x24a657989289627 0xd3a58acb131359 0x27dc0844b1785fa) (w 0x7a412e4109887a 0x77e0ef808693ef 0x2c661f283eb06d1 0x2c6e00f802504b9)) (q (w 0x131c28b4b1d93de 0x160c1ca8a16963f 0x285c2c24b218b02 0x2c842b7842106be) (w 0xfdc1ae83f8942f 0xfe622e86ba87ef 0x12aa591c36307e5 0x13e42a44b2587b6))))) (q (q (q (q (w 0x2ca62988708964f 0x12e2595c18f0d75 0x1a1c3154b2d9342 0x31c002837c965f) (w 0xe542854b318812 0x1c32599c57d0422 0x60c35d4b35890e 0x11443074b378dba)) (q (w 0x1bfe59486fe8c1f 0xcb619681d1065d 0x1b0a197c2f7059d 0x247a59cc7a508a2) (w 0x161259dc1d30482 0x112c54b4b3d85ee 0x112c4394b3f901a 0x1b64226881490e7))) (q (q (w 0x21b43f5487390e6 0x9d417a834e90db 0x3ec57689929683 0xd7c1b183f495db) (w 0x21cc43687f69687 0x1b2422687d490db 0x2d1615982ce90e7 0x27ca5a3c0ff0c29)) (q (w 0x204a1c5c43b0716 0x9625a4c6d7089a 0x314151405180a2 0x2b6a5a5c2d3059e) (w 0x97256dc329064e 0x10841bf405180a2 0x1aea1bfc5850b02 0x21742ad4b4d81da)))) (q (q (q (w 0x290242ec3ff10e2 0x5ac0704b4f81fa 0xa04143843681c3 0x2d4e4c484be96a3) (w 0x33c149855d057d 0x1a1c09d830b0b1a 0x33e18f85bf116e 0x22f202cc0590ef5)) (q (w 0x225215fc3170312 0x41455c48958a62 0xb2e00682ca917b 0x2c1255cc21b0b79) (w 0xe3c5384b05820e 0x29fe1b08a7e94e3 0x19ba537c00514dd 0xd4c1d0466f899e))) (q (q (w 0x2c864928b208743 0x267a57ac1cb15e9 0x5fc580499f8006 0x1e060e987809603) (w 0x297a4cfc199133d 0x7c3394a5f831e 0x2d560f28a6c8ce7 0x271a5abc3251265)) (q (w 0xf7435b49c78006 0xf743754b598fce 0xbc41a44b5b8d2a 0xbd41788ad496bb) (w 0x2d86236869096bf 0x26da102c35d0409 0xecc1d149b781f6 0xa8c00281ee96c7)))))) (q (q (q (q (q (w 0x2d9e1588b659696 0x2da626984d50a91 0x2dae3f383711061 0x10fa5b6c2b105a1) (w 0x77448f4b6f86fa 0x7c1694b7183ce 0x2dd604d81a896e7 0x2c825bbc1311325)) (q (w 0x60c3734b7983ce 0x2df602a8a3a96f7 0x142e2758a630a15 0x1a5a531cae90e19) (w 0x325bfc70f034a 0x29a44c949b7936e 0x22c5604a6981f6 0x22ee45d85fe9703))) (q (q (w 0x186a039c073012d 0x7940db4b83832a 0x4045204b859576 0xaf42c04b8781f6) (w 0x1aac1ef87d89713 0x21f6044887c87bf 0xb425c5c18d0d75 0x17fa5c6c5810566)) (q (w 0x345204b8f863e 0x9d4567800b1723 0x343244acf84de 0x2e4e41280070016) (w 0x204a573cae709e1 0x157c3fc4b95833a 0x187c2bd4b978fea 0x2e6610d82588c3f)))) (q (q (q (w 0x25c25cdc31111d5 0x126c4c449718512 0x2d7e2688b5e973b 0x2094410855f1051) (w 0x22fc2af8acc973f 0x1c005800d0c92 0x340de4b9f973e 0x2e8626880070016)) (q (w 0x15ba5d1c00d036d 0x157c4194ba5883a 0x123c4034ba7906e 0x123c4024ba98df2) (w 0x157c3c54bab8dee 0x2a4e549877a975b 0x11e023805b0279 0x42a1f0c3e10955))) (q (q (w 0x13c30a4baf88ce 0x2ec622888708c2b 0x2dca5a3cb05168d 0xe3c2c24b738042) (w 0x79412f43918722 0x185600f86149767 0xb3a5dac0ff05a1 0x16a42ff4bb783ce)) (q (w 0x12a444b85fe8b53 0x2ee65268b3c912f 0x16125ddc2750731 0x140451cc5811472) (w 0x414513450185fa 0x2efe14c82c4977b 0x2f0617982f91741 0x2a0621481031501))))) (q (q (q (q (w 0x1af25e1c5290d91 0x1c368800b001a 0x1c0dc4bc58da2 0x1c3994bc7801a) (w 0x2f263ee800d0016 0x1bba5e5c29f059d 0x55443d8bcd8232 0x155c33485c8979f)) (q (w 0x2f360958bcc97a3 0x2b525e9c52f0c2d 0x85412c4bd596d2 0x3943654bd783b2) (w 0x14bc3f84bd981ee 0x34003873e97b7 0x60c3494bdd8016 0x1340354bdf830e))) (q (q (w 0x1b725f0c14b028a 0x1b925f1c1230256 0x39c3ca4be58236 0x1625f3c6c30e06) (w 0x5dc355405997b2 0x2c0074be982e6 0x20364068bdc97d7 0x2c00680070c2d)) (q (w 0x345664bdd9032 0x2fbe08c80e097db 0xcea5f8c1990699 0x5d43674bf384ca) (w 0xb7c0ba833897eb 0xc2c022821697ef 0x14c43ec4bf98612 0x13da3b1c76317f7)))) (q (q (q (w 0xffc54a4bfd8706 0x156423a858c952b 0x22dc33386870616 0x15ac2f4867088eb) (w 0x15fa14ec2a7053a 0xd32153c4d709a6 0x14455d44d784f6 0x17a604485b48ad7)) (q (w 0x263a338c2810699 0x16451b498f83a2 0x1d40aa4bff8ef6 0x58a601c12b1803) (w 0x197428e4c05833a 0x184e24886128cbb 0x19ba527c2ed149d 0x124430c42ab8556))) (q (q (w 0x11644f244918926 0x184e249861293cb 0x4c5fc81bf03b5 0x17b45df82991556) (w 0x4c0ed4c078bee 0x302602c870a83b7 0xb7617182dd0b3d 0x54a171c1750d95)) (q (w 0x2240b1459f81b6 0x303610f825a9817 0x155a607c4870955 0x26045734ad795ae) (w 0x304609989a49303 0x294a609c4f90b01 0x4643764a538ba2 0x305e1f7854c982b))))))) (q (q (q (q (q (q (w 0x30663ea85290fe5 0x166c2ed85df180d 0x126458c4c07808a 0x2efa60dc4bf0976) (w 0x1dec2fd88a900b2 0xc2c09587e8983b 0x1fd414c8319183a 0x251c3d6870b0ef6)) (q (w 0x30763ca87ad0ef6 0xc240598013180d 0x17dc5df8aab0616 0xa6419c86030bda) (w 0x307e0c586ca980f 0x226a610c0890d4e 0xb7c5df4c2380aa 0xc2c2fd88a90d96))) (q (q (w 0x5940b180db022e 0x2c6c6114c259842 0x301a611c0c304b6 0x1cd43e187d50a5a) (w 0x251c3fa8319048e 0x30924a3c77b0f5a 0x1fd414c894702d2 0x1dec3d68319183a)) (q (w 0x16442749478f2a 0x30762fe85a5180f 0x972612c3290e6d 0x80c39b4c2780de) (w 0x30ae0ec82589853 0xe820e1c6130385 0xf0c1d383fd0702 0x11ec25484ab0092)))) (q (q (q (w 0x23cc320830f13b2 0x301c2e38845116e 0x1dec14c87ed090e 0x307418543a78256) (w 0x1e54095877b0532 0x301e13e8c188c27 0x252260ec5e1042d 0x96c12e821503b2)) (q (w 0x30961938c249293 0x1fd438586130fd1 0xb5c0d1834a8c27 0x4ac1d38bff0fd6) (w 0xc4418f86ed0fd2 0x1e543fa870b0c26 0xb0c11a8c2a874f 0xd341a782d70cca))) (q (q (w 0xe9e1d389468c27 0xc345ffc8b902b1 0x30b60b986ca9857 0x23ba617c27b0d4e) (w 0x1e5437686130232 0x2efa309c34d0622 0x309402c8aeb0b42 0x1dec3fa82990c26)) (q (w 0xb5c1a683110f2a 0x5a43858c2f069e 0x251a1d3c947074e 0x36c47845a1980e) (w 0xbec5c1461383b2 0x30be10d873691df 0xc0c1208b2715f5 0x30be3f98737185e))))) (q (q (q (q (w 0x13b4618c38706f5 0x8443b2854f0a1e 0x1fcc617820315d6 0x2343ea89190a52) (w 0x9744b58c28985f 0xd341a7899b185e 0x192c0a887e89853 0x1f5424a83dd0956)) (q (w 0x6543f586a70dda 0x54614c819d0332 0xc4461786811291 0x5441a6834f1336) (w 0x1e543bd87f50532 0x5462d083a7128e 0xe9c4a38c071851 0x16420a8c15102d2))) (q (q (w 0x9fc61143a781e6 0x307c0b181650d4e 0xe0430845a19842 0xec20b80af0022) (w 0x12a4255858d075a 0x4f409d815502a6 0x17042d2889f0d0a 0x125418585fd0bee)) (q (w 0x279a01dc31f0232 0x121c53340af84f6 0x5ac36543ad8256 0xabc47544178dda) (w 0x63436546818562 0x17542cc477b8d4e 0x251e2818aac8bab 0x11ae535846b0975)))) (q (q (q (w 0xc220a5c4230295 0xa644a4caab17ae 0x30c392813493cf 0x180c2fb896e955b) (w 0x5460a887f897af 0x1f524f6c9ed0a99 0xf445174c078a62 0x110c2c588610a32)) (q (w 0x23dc60985850aba 0x2852611c7f10fe6 0x162c430855d0886 0x2c9c2a7851907a2) (w 0x30a63f887f311ee 0x1fcc47b837f164d 0x1d7a47bc7f10fde 0xda20a8c151180e))) (q (q (w 0x30be2a68927077a 0x2efa077c0ef074d 0xb944a183a790ce 0x30ce17d834a90cf) (w 0x1fca61ac4870b19 0xc143324c378a56 0x12fc24d846c860b 0x224419b4c39897a)) (q (w 0x30f64df89749877 0x12f261fc52b0ebd 0x30ba620c19b07de 0x63c4bb4c2f883e) (w 0x1fdc3f586cb10da 0x1e543fc83190fea 0x1cda4a5c7f71296 0x1002621c2f305f2)))))) (q (q (q (q (q (w 0x10062a6854f0a46 0x308c291c4d91231 0x18143058687113e 0x984139833b1886) (w 0x1e543fc83190fd6 0x308e29981511296 0x1a1c44f85231851 0xc643f586050c16)) (q (w 0x148c47b4c298a66 0x308c614833905ae 0x252c3ca87f90632 0x2462291c5330ebe) (w 0x26dc5c2888b03ce 0x1fbc13982791886 0x2c7a47bc1511296 0x2c9c2a686571392))) (q (q (w 0x195e10d85210bd2 0x26dc5708c0d1709 0x310c2b581dd0e6e 0x252c3f788f70cae) (w 0x1d7c291870b02a2 0x85447f45239832 0x14458e456b80de 0x195e0f38a27059e)) (q (w 0x148e3d68c070a45 0x23de59082b3142d 0x1fac3d6893f0a45 0x21ec2b5830c8a47) (w 0x2dc412c456b8256 0x252e1088a0c927f 0xfb627d83ed0a9d 0x13ee15882b5059d)))) (q (q (q (w 0x1c2c16a888b1179 0x1e5423a856b0526 0x2114302815103ce 0x195a23ac6030bee) (w 0x2a1419c826105ae 0x11d43f449b78632 0x1fdc3fc87f5172e 0x1fe418c8919136e)) (q (w 0x1d7c0a887ad0f2a 0x1410c4475980e 0x15ac621837b0e16 0x21142fb8a7f0b0a) (w 0x180c3f4865911fa 0x24640f389b709f2 0x1fe418c85230fde 0x54423a87ad0f2a))) (q (q (w 0x29bc445889a941b 0x1bb4385819716ee 0x1a1c3f481ff0ad6 0x181442285f71162) (w 0x1fc40f389b70c06 0x1fd450687f30a4e 0x1e543fc83190a46 0x1d7a2b5c1510f5a)) (q (w 0x25a4dbc56b17b6 0x1a9c52280790062 0xfbc13087d50b16 0x152434385af07a2) (w 0x12343028609145e 0x1b2c11185210916 0xb5c62189330672 0x19642bf85850aba))))) (q (q (q (q (w 0x14cc4db84f90fd2 0x148c3f787ed0f86 0x1eb43ca87f90632 0x15ac3af815108ea) (w 0x1e62b5875f186e 0x2d2a111c0530745 0x11b425d447583ba 0x1c2c0b485a08a47)) (q (w 0x14c43af456b85c6 0x1f543d680790ad6 0x12644d08c388ad7 0x4cc0c086ec8b43) (w 0x5940b188bd0d96 0xb8c38581691842 0x15ac3f98151187e 0x1eb203cc7ad00f2))) (q (q (w 0x26cc60142e3983e 0xdfc2a4456b890e 0xfc118859686ff 0x163c06e80e30762) (w 0x1a1c4ea813d061a 0x190c2e685c30b4e 0x37608c831f0c96 0xbd461286710e6d)) (q (w 0x38e0a8807905e2 0xd2c1a782871849 0x27fa071c07901c6 0x165e17b84f904fa) (w 0x1bdc338c55f0df5 0x20f424388068ebf 0x28361ff8558936f 0x22c3c5870951)))) (q (q (q (w 0x9a419e4a1784ba 0x3dc46b8a00963b 0x90411c8b2691af 0x1a941ed86b09643) (w 0xffc5074af195e2 0x14c429787de96e3 0x28442968818970b 0x13441b084d30fba)) (q (w 0x30665c2800097b7 0x1f9a60fc5310d49 0xf743eb4c218a62 0x308e25484ad090e) (w 0x160420f839508dd 0x121c3164c298b06 0x14c429587e0987f 0x1b02622c0011887))) (q (q (w 0x1b1254cc94d1532 0x187a4bfc94d12fe 0x1645a6461f890e 0x14c43644b4d8852) (w 0x121c2978358988f 0x1f0439887d70fc6 0x312e47f80009893 0x2fb25e3c00b178d)) (q (w 0x6dc1674bed9042 0x1adc24386a8989b 0x31461db83f2989f 0x20da59acb350e39) (w 0x200a629c6f5064a 0xc3a62ac6f50236 0xcea62bc2c9049e 0x22dc301830d0496)))))))) (q (q (q (q (q (q (q (w 0x1baa62cc5c7108a 0x2d2a62dc7d70246 0x9445524c5d83c6 0x4ac62c887b049a) (w 0x132c2ba424d8632 0x13e42c24c59899e 0x27ee4fd863098bf 0x2fae003800d17d5)) (q (w 0x2d2a630c12b0ee5 0x6ec6264c63840e 0x3e62dc80f88377 0x16e60c481910d29) (w 0x3136170844b0af5 0x10de21b82e11725 0x2c003800d0c4d 0xa641ff855a98cb))) (q (q (w 0x31a6347858c98cf 0x4b6096812f0b35 0xe84310836f01e1 0x11ec23f8483090a) (w 0x9042a440f187fe 0x8ce1198bc686df 0x1a92310c11902a9 0x2f3a601c7091806)) (q (w 0x1c34377807f02e2 0x31ae3a387970fae 0x31b60e681d1051d 0x31be3c9807f0e05) (w 0x2f3c635cc6b0dc9 0x305660a8794979f 0x172445b88a918ad 0x5ec2b54c578b8e)))) (q (q (q (w 0x2c4208829c8ad7 0x198c50781ff0b1a 0x22dc47986870276 0x5b43a385c70b7e) (w 0x1ee2058c31f00ea 0x1b1209dc6d5031e 0x2caa0b6c17d02ee 0x1c39d429d82fa)) (q (w 0x1ae2208c00d0016 0x5c659b817702e2 0x1f92595c81d18c9 0x104259bc6c908ba) (w 0x11743d244118ffe 0x1ad422e869298cb 0x12a42558b3707ba 0x2fae3568bea98e3))) (q (q (w 0x2f7c35c818d0d29 0x31ce24387e697bf 0x31d636d845d1079 0x31ae3818c6f18d5) (w 0x26d2632cc650d85 0x1be263bc6c9158a 0x12543f34c79892a 0x121c5ac4c7b8dd6)) (q (w 0x1e4a63ec4ad0952 0x121c63a4c7f8a62 0x31e441e4c8198e2 0x32066408c7c98f3) (w 0x2f22641c28b1885 0x321e1418c858a62 0x30063538c010e15 0x2c5a644c5310dd5))))) (q (q (q (q (w 0xd3a645c287033e 0x5ec5c54c8d833e 0x1a5c0bb86929717 0xbd44524b8b9716) (w 0x323e22686d2914b 0x1baa648c5291655 0x1bd2649c6c90306 0x2d2a64ac6d50306)) (q (w 0x2e5c2c64c9789f6 0x213a5cbc7f90fee 0xb2a4d9c4871366 0xa041a34c99952e) (w 0xc9c2084347833e 0x26cc3eb4c9b8652 0x67c52b49b38f26 0x308429889b2993b))) (q (q (w 0x328603a8990993f 0x328e43888d1109d 0x14c43c987d70fc6 0x3296073844d02ee) (w 0x1d043e580331059 0x1bb2019c8011062 0xa0c01d83490652 0x1cd43e187ed0f2a)) (q (w 0x260a653c7370ff2 0x32a616984410052 0x6a2071c19f01c5 0xcc41a58349050e) (w 0x141a655c1cb039a 0xbdc348858108d2 0xd2411d8148995b 0x308c354423b8652)))) (q (q (q (w 0x19042568c7d16b2 0x2be46114caf908a 0x31c46408c4f1012 0x219608f88651847) (w 0x26ce3f38b371365 0xca41a34c4f8a62 0xa0c1b78348868f 0xa1c6468caa9903)) (q (w 0x1e9c0958808850f 0x172e0cf85ca991b 0x12a435380dd0dda 0x1cdc43684870ad6) (w 0x1fe439a87c30f2a 0x3760bb84a50fd2 0xd400e8397087d 0x1aa4095869e803b))) (q (q (w 0x1cde0ab815300ea 0x13e459e8443193d 0x32ae1938b5c993f 0x744205828f0352) (w 0x5dc64f8c42851f 0x36c17b824713fe 0x1a9c2b587e8993f 0x1e5401d86ed033e)) (q (w 0x1fe439a87c30fda 0x2840cf849e9963 0x144c286828f00ce 0x13c460981c914ee) (w 0x28634882f7124a 0xa2c08f8caf02ad 0x41c21c80a1195a 0x36c25282471962)))))) (q (q (q (q (q (w 0x1d2c34d86910886 0xb3415182b10566 0x5dc64f8293018a 0x7fc41c40a1994a) (w 0x31d422e8af915ee 0x313a166c4a918ca 0x2860bb80db0142 0x10445cf83111869)) (q (w 0x67c2e58a570ea6 0x104449482cc8823 0x22dc47986870c82 0x1fc0ab85c7108a) (w 0x5dc25288651366 0x1046297884a859b 0xac45b384f91771 0x2144654449f85ee))) (q (q (w 0x1a4460984431962 0xa0c16582b3053e 0x91c24f874b0d36 0xbdc1688293124a) (w 0x30a4212856e893f 0x304066823b0882 0x326415184e50192 0x102c14781a91772)) (q (w 0xb4449288f70ae2 0x1102060c2f705a6 0x110c65884630812 0x2e3434d869109ca) (w 0xb4c15882b3053e 0x8ee17b82d10526 0x1fb43ca803b0dd9 0x11043fc87350f86)))) (q (q (q (w 0xa8c2728347019a 0x30411d8bb91932 0x1294123849f11ee 0xa4c16989250ae2) (w 0x2ee201dc2f705a2 0x1aca060c2f7171a 0x1f5a11dc7e307ba 0x14c4147c7931806)) (q (w 0xd1e611864b0b9a 0x5dc652803b02ee 0x1314220440b8142 0xa8c6538c81019a) (w 0xd245b482b10596 0x329401d840b0516 0xb4414982d302ee 0x53c187440b8142))) (q (q (w 0x17342d38bcf18d6 0x172c28b864b042a 0x138416683a3095a 0x15342a483d107e6) (w 0xb2c1418521123e 0x110c239836706c6 0xa4c220843d0712 0x29b416a8009019a)) (q (w 0x102c17880dd094a 0x32940bb80a10076 0x28c0298516829f 0x9142a4834109c6) (w 0x2c032821d0a42 0x1102032c28b16d2 0xf9c2628369080e 0x34290854d0a92))))) (q (q (q (q (w 0xfb400e8065036e 0xa2c5b482f103d6 0x247c2908006803b 0xa2c5b4801d03de) (w 0x91c06e814f068e 0x5dc65280a10076 0x1ad201dc40b05e2 0x1e9441e88070ad6)) (q (w 0xee01d8c4280cb 0x28653681eb11cd 0x162a06ec1cd18b9 0x14bc418882d0abe) (w 0x12b403286430d0e 0x153c4e583d10a32 0x5dc5a582071772 0x129414380dd039a))) (q (q (w 0xbd414483490622 0x91c06e88430076 0x1042032c03b05ea 0x7345a58207167a) (w 0x19422182f501ba 0x37201dc4a50076 0x14ac41a406585ea 0x2c0038ba281bb)) (q (w 0x31bc09587d6829f 0x7ae0ab815300fe 0x7be21e8a590881 0x26c201dc03b1651) (w 0x3002103c0270872 0x46c3cb421d982a 0xa1e27c8b3c848b 0x1be440381190161)))) (q (q (q (w 0xb3641e87a50d6a 0x27fa01dc03b188d 0x213c377434796ca 0x112c52e436793aa) (w 0x1bcc35787f10abe 0x254a203c831105a 0x634316440b8396 0x30940058b3f0d5a)) (q (w 0x121c06d81050376 0xb445668bc50ea6 0xd2c15183291936 0x12940ca8b771706) (w 0x25d428689f08873 0x41423783910712 0x13e460980c10842 0x7fc3eb40c1850e))) (q (q (w 0x1e4c3f186eb0fce 0x169c45886870a62 0x31c432586410c86 0x19421c892917be) (w 0x129401d80c114de 0x14bc29880328183 0x3060608b848713 0xe465ac849516b5)) (q (w 0x108636a844d0fe5 0x10e6361844d0f29 0x200a110c9670441 0x1f343a2883306b2) (w 0x118e61b85310a56 0x1ac2060c0c11885 0x1e8437a8ba71562 0x37606e852b106e))))))) (q (q (q (q (q (q (w 0x242a02bc08100ad 0x30440dd44738202 0x3040cc8b7708e6 0x15c28b449f8076) (w 0x11bc1b181bb0a4a 0x160408284ff09c6 0xaf45b689510b06 0xcc411082b109f6)) (q (w 0x1a6c1a782810516 0x15e0cc8a6908e6 0x21b4231852b1929 0x41426c84a51252) (w 0xcc41588b6d12a2 0xd2c1a782810516 0x30424f80570332 0x15e12384a50076))) (q (q (w 0x306584810502c9 0x886141836f0699 0xd2140c04f0121 0xdbe05180a70726) (w 0x20e41c9c1ff100d 0x118e3d2883d0df2 0x15e42798a03173d 0x1a1c42a84630af6)) (q (w 0x190c32285a71162 0x24a4254864b0c82 0xbd417884a510da 0x5a401d8195068a) (w 0x127e02b82d705ee 0x190c343895d08c5 0x192c2d386411162 0x131625289290956)))) (q (q (q (w 0x2be422e81ff0dad 0x131463a8af718ca 0x169c458868708c6 0x12ac32586410c86) (w 0x15342a483d109e6 0x24a45b4800d0a42 0x14844ad44c5894a 0x29b40db8a1d0016)) (q (w 0x2da424f8105098a 0xbdc17882d7094a 0x15c1a2816905ea 0x127e01d8a6f032a) (w 0x1316252886d01b9 0x22c4270c6411845 0x2be421e83fb1512 0x3742218af718ca))) (q (q (w 0x127c26281051252 0x5a401d8195094a 0x3765c2805705ee 0x321424fc32911f5) (w 0x2e7a262c2f505e2 0x15ec2bc84f30442 0x22c4343885508c6 0x190432186450b4e)) (q (w 0x21b449484a90c96 0x37417a82f1094a 0x15c16b82f717be 0x584140816489ff) (w 0x131427f4281820a 0x374537828100ae 0x2e1462182470076 0x13fe07d81c681bb))))) (q (q (q (q (w 0x324c3ea8c490fcd 0x1496252886d0a62 0x30400ec01d15d9 0xdbc04084ff0a4a) (w 0xbdc2628665047e 0x295c239805705ea 0x374145803b0332 0x2ddc6088bd2898b)) (q (w 0x2cec33244ff88e6 0x295c14584c509fe 0x66402b82f505ee 0xee621803b01ba) (w 0x2d3202bc15d0c29 0x38c03c40dd8582 0x5760c98c1081c7 0x2e3204ac3650129))) (q (q (w 0x73428044c585e6 0x14060828b4689ff 0x247a292c5050b2d 0xd84543456b96d2) (w 0x172e2668a448b2f 0x251a30ac4cd14a5 0x74c20046ad86be 0x1cd617b8bb88803)) (q (w 0xdfa3a9c92511ed 0x30c02b437f96d2 0x1fb60ce89aa80af 0x30ba1c7c38f0b2d) (w 0xe44254459796d2 0xd7c5914391895a 0xef41db85509087 0x40407d81b8877b)))) (q (q (q (w 0x1f3c4b487c290a3 0x8c3b8486586a2 0x48c55a46738ce6 0x1a7c0c686c291ef) (w 0x73417a8c6291f7 0x2dcc47345098a12 0x5840b2804f14d2 0x14ac40848e7820a)) (q (w 0x251e29687d8923f 0x1fea4a8c22b0611 0x654378879915d2 0x205c409855f0fd6) (w 0x67440a803b033a 0x328435549538076 0xaec378819f0d9e 0x5a43cc87fb07fe))) (q (q (w 0x205c409855f0fd6 0x1c3c40a886d0076 0x1c0a4adc03b12a6 0x1c7436e894514c6) (w 0x259e4c8880892bb 0x2c342af80750db6 0x233c43887d692eb 0x1b6a39bc7370b92)) (q (w 0x1ae436683ff0576 0x14c439b80e717ce 0x1f8a15dc95d12ea 0xaee15d87378a62) (w 0x157c59c8ae90d99 0x114435c86d70db6 0x1a1c5cb42bb8576 0x1fa418f85c7091e)))))) (q (q (q (q (q (w 0x1c2c3768795043a 0x118a10ec2bb0ff2 0x171c45b88f30d0e 0x1d407381570577) (w 0x1c6c35a86d90fee 0x256c0d181a5043a 0x2fea3fbc95302d2 0x123c05849538076)) (q (w 0x248c3cf88010163 0x1abc37987151062 0x248e29785710582 0xa1e27c8659050d) (w 0x256e17b89250e2e 0x1e8437a80b11005 0xa1c56388370d62 0xb04295892312b6))) (q (q (w 0x68c17b89250ae2 0x254c0ce87f7034a 0x1fde0ae873e8163 0x12fc238ca2908e1) (w 0x256e09186fa9247 0x25763cb848f0dc9 0xd2c1a682f1190d 0x25d60588c43114a)) (q (w 0xd3c11c88a51909 0x2ba437549ab8162 0x1f9c3c987d712f6 0x280e29889b18fca) (w 0x25d44d58b83180e 0x11c24d5c7371886 0x127c5e44471924e 0x1cdc60385311362)))) (q (q (q (w 0x2c462188a505e2 0x52c25d49279356 0x5cc366414b8932 0x1a524d5c70d0d52) (w 0x275c35d49b182e6 0x1c5c0b586f493af 0x1b740bf821c943b 0x249c35d869715b6)) (q (w 0x291662180b1114a 0x26c64eb816b1361 0x8765228927043a 0x12fa493c2831791) (w 0x11c61f7828b08e2 0x291624f83271791 0x11c4522821d0fc9 0x229401d897517f6))) (q (q (w 0x8762988c430162 0x11c60e6820d0e69 0xac415e85250b01 0x13e41a3452585ee) (w 0x11c462185250e6a 0x87417b869b069e 0x2002058c0b1048e 0x876218887106e2)) (q (w 0xd1e25f897d002d 0x11c637981231001 0x42a39ac2750001 0x251c407497582b6) (w 0x1cd60588734928f 0x2dcc0cf8195011d 0x77412e80510662 0xd240e581cd0002))))) (q (q (q (q (w 0x1cd639a80b105ea 0x1e624bec1e70a15 0x1f823cac7950896 0x291641f882b0a5a) (w 0x289c5b98bcb12e9 0x96413783451742 0x79c285851511fe 0x1cd40588001148a)) (q (w 0x1fc422886d28e6b 0x294e0f38c9692eb 0x2b5252cc6570001 0xbc42b58b690a42) (w 0x25c400088eb04fa 0x26024b8c0b10e6a 0x9f412c825d0a2a 0x2c44b8800103ce))) (q (q (w 0x1a1c55149718e6a 0x190c3c986eb18f6 0x297620383910a5a 0x2974531c52d0fcd) (w 0x101e28c8947080e 0x205441e8c790c8d 0x191c0cc84068c8f 0x240a203c1690a32)) (q (w 0x297634785cd02ae 0x163c2c584950ebd 0x14b432686d2950f 0x31dc25683c7078a) (w 0x1a3c34685cd113e 0x251c4818919150e 0x193a326c51902d2 0x1b6c3d3811916d6)))) (q (q (q (w 0x205c3fc86fb0e3a 0x146432384070c9a 0xd0c18881690ad6 0x25c41a0895510da) (w 0x2dcc04744078e6a 0x774490864780a2 0x654193832915aa 0xd0c5b48407033e)) (q (w 0xd04058800114a6 0x9721a1c73512e2 0x123c3af44078c8e 0x162c587858f0b16) (w 0x1dc29686ae8c8f 0x193e53188308c9b 0x23c004810b05a1 0x101c0f2851104b6))) (q (q (w 0x15ac12083310d02 0x25c41a08a5312aa 0x6740d2800104fa 0x2c439a83430346) (w 0xcfc178834a8683 0x9d44be84d11742 0x101e522834384de 0xcc411a88c51489)) (q (w 0x1cd6203899b069a 0x25f4293881915a9 0xca417a8b5f1656 0x101c4cd834d069e) (w 0xd0405880010e6a 0x9f44cd8bd4880f 0x24fa39ac8a50002 0xd340008241046a)))))))))) (q (q (q (w 0x101c39a81d30506 0x1fe2058c0b10682 0x12a2141c8170896 0xca446c4341890e) (w 0x1d7e50e86d4880f 0x2002462c16b0de1 0x85418648d9890e 0x73423a491984b6)) (q (w 0xca4137834888eb 0x20dc29487e6927f 0x2876295800092e3 0x316c4ea831f089d) (w 0x23843f387930dd6 0xb3c06d82930a52 0x9641a28bbd144e 0x28740f3897d0a2a))) (w 0x291403281690162 0x89f 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,14564114486),(11,62871522110316105037914252),(14,22655962932882052124542676449259724578872234238097),(25,69516998200529762499805216),(29,106115153797167),(30,2332724719933924086383570313297926),(35,703177750375228977241928114187),(40,96768768655499),(43,85222285762590),(44,117659958239255),(50,127006546518185),(56,309514329630174497402702397472),(57,673463562802440916150167601159),(60,14362869846),(67,792729752825897095),(74,1085495068646342861),(80,1040432129304051850),(84,435806883542358030672054009992),(85,8597119583838905966732),(87,869298093920854161),(88,136353804722359),(92,5050916748228279694518374927654944),(96,7932924198398517723281),(99,118761685942470),(103,69289822828910869351608530264234631194),(104,703177750965524787600633831443),(108,544757697290793402271590924428),(110,86867257516055),(112,10551785325185745502233),(113,117658281451606),(119,117570471175457090184601610),(120,258939178936375123683495602908291778752929865773694982),(124,118477903405421912725274630),(132,7969961829223346978962),(136,1932097572362125344),(138,16107618358),(143,86871082655759),(146,123615100291544634567647238),(147,114859759342597481028821024),(150,122407096840672632358789126),(157,1080969471202172961),(163,66498742218955219549765772),(165,8301994203254759858316),(167,1026919682631073959),(168,14362787926),(174,87421711687819),(182,105559626096671),(184,86871888371745),(217,282280554095039643588122443794),(219,91819019944070),(220,94018043199622),(221,828762946549137542),(222,124804368777350),(225,20771215915288153484462606280588328994),(226,92918531571846),(227,95117554827398),(228,99515601338502),(235,23757373539),(237,10847144907794660253719),(239,792729753027223687),(245,10552249204743659053078),(246,8560329705972183711912),(247,9150593985088197378198),(248,1035927981128999046),(255,940939013525403965817992208413),(258,13758685321),(259,14564253847),(265,869295894964723857),(267,1342097980676988938),(268,8892118868581690892434),(270,103371643597287042329468950),(272,1085495066498539680),(273,13691871375),(281,1026919682966642856),(285,79172488405073),(290,31887917817883),(294,37782289463144991374442527),(310,2271877479334687806636249575604240),(320,64986515096331602600525958),(321,1008923972597653593),(323,75264524642111067478565047),(327,10552249258073060139040),(333,15436529718),(334,86867928686625),(336,101716839293074),(337,12081062034),(338,114852565094406981989965883),(339,16711983320),(341,297140974714950986839901093945),(342,126034796609696959604080660),(349,157796562862200),(351,29319845686888028321480733),(357,1026919683100868776),(358,614065412905716362652573622303),(366,123617129618052973334986786),(369,963875879145185297),(375,29319808829436374502596625),(384,136352328261814),(386,1116996623853338780),(406,12886450332),(407,1121502422369714342),(415,69823878667341090608521391),(416,12987070831177367224352),(417,614090803557990551499536982176),(419,68009751991583458383241356),(428,156546838408199490898281799097936335093792),(429,14499591248083033849922),(435,10552240204141474078742),(439,53198934889708114599313542),(442,1121515068766748853),(447,1121528813937164464),(450,128452205653182433972502536),(452,8485939171454599159840),(453,1049465171511795922),(454,1121528813870252208),(455,16711819465),(456,12987210468604741615648),(457,7708172398804647232075067671666717),(460,1040428282691272873),(462,1103507267192979656),(464,30226244894692669982834698),(466,72846303919362302492926121),(467,13909362977973501091862),(470,309514329630138465305336471574),(474,1026942225236975816),(478,1085495068377850032),(495,1008885488952279121),(496,12987016787981905428497),(502,1085494517279621265),(507,131956429430928),(508,711635268088307742),(512,9187564032779745624237),(514,282276323961615250046836957202),(515,869290946961080477),(517,8892199939423237120156),(520,1117019166458191919),(523,963856087935885343),(528,1080981565830078553),(539,74960116241692341310070841),(540,117654254460986),(546,12987070831177098764368),(547,122408203798455938494070850),(551,74962256122557733618810993),(561,14021083914130299256952),(565,9187564041576979857568),(566,1121521666642092236),(568,1035913683047768091),(569,824246703410520199),(570,101167352111273),(584,123315045737123898500644930),(587,2028478672963555933725056765018140),(591,1085473624679514269),(592,12987016787981636993041),(595,12987070831177367224400),(599,299616551934913576221182001177),(601,10588994098295986184221),(610,1121523862846480534),(611,1884387),(619,869298093920878737),(624,1855619395582959648),(627,15235342503),(635,13282160193960348811304),(637,103916131229862),(639,136904701386921),(640,64986515114354246910296094),(643,1080992019110232232),(644,74961998034791482231546006),(645,9150666051479267508390),(654,1639371844329504812),(657,9187505493132220924064),(658,75264524470952838343073969),(666,37783396492999085485949016),(667,10551929453568162258958),(670,931027628072796158036596424736),(689,9187564044322335940742),(690,12618009843415447429145),(693,9150670557827942449320),(695,16443408564),(707,106390084339080283384422432),(712,14351864145614343323654),(713,13651153631026661179442),(714,14499438098204019736582),(715,1085489020795486384),(716,14315123789751604543522),(717,14942159955973048975366),(718,15089733908562725388294),(719,1288112508703596570),(720,75264524628598619060306077),(721,309521584070576447955929595929),(722,3514655),(723,3547451),(724,13688047119174080364604),(725,1035946125889290383),(726,3350797),(727,3481873),(728,3547409),(729,3219733),(730,1085463728873414798),(731,8855306450176104865846),(732,702640713217089569),(733,3449113),(734,1085463729074946190),(735,3416349),(736,3514653),(737,3547421),(738,3121439),(741,33853944717761840547381292),(742,3547423),(743,14499591230488700059682),(744,14647165183078376472610),(745,8486322025255373201542),(746,10884029392041627942946),(747,788217906391629963),(748,3219811),(752,3350827),(753,111832427540413526741770338),(754,309519770017737215563648335942),(755,5050916748228279694518374927663136),(756,1085463728873529489),(757,13652184952592550117426),(758,3383607),(760,16926990841650492131688462),(762,3547447),(763,3383611),(764,792356585627828931104357138464),(767,14020088512500852293692),(768,80273610948675),(774,3547457),(775,4464634531228745654297),(776,2028448957264014187361744988487686),(777,50478224155869445255217178),(778,33853944681719847509622818),(779,1035908187906162790),(780,15052993570294320398402),(781,869295895300276381),(782,80273610948722),(783,309521583664748077786442694688),(784,10551803340134145040398),(785,3383631),(787,1080944184179867760),(788,3383639),(790,284755528881373903497283764246),(791,3514711),(793,247603725590029681966163705866),(794,10551893412126692425745),(796,3514715),(798,1044962122311065775),(799,702641815480746012),(803,14020228126288726818876),(804,1116972981198831736),(806,1035907084434268175),(807,1884284),(811,1040432681274704047),(812,9187564043776204480729),(813,7121294492848293650486),(814,1819515829424324652),(816,114857140314784724117061689),(817,11585118278274758623261),(818,103916265373852),(819,3416435),(820,3449203),(823,297140974714950986839901093940),(824,702628070175957020),(825,968356393055805575),(828,3121529),(829,11806208973589243494429),(832,1085473625216540847),(833,1085489020191482032),(835,3416445),(836,1085463728604979342),(840,1121530462130938039),(844,1950089428668399638),(845,1121502422705299616),(854,9187564041576979701936),(862,80273610948632),(879,8117288055794293702795),(880,1040450275608092807),(894,1022417731398590602),(895,11678236702),(911,1589806406348177440),(912,1067459226371465376),(914,117659959222411),(916,80273610948666),(918,864771402066083904),(919,544755278406032920444406988938),(921,80273610948686),(922,8892199938872944361518),(923,933935),(925,80273610948698),(927,1008886590141939808),(929,1292601819780579388),(931,10551947455322220896270),(933,1121502422705299632),(935,106115221422141),(937,9187559539074112315559),(938,1121523865866707160),(939,869298093987979421),(942,16926990841650492131713038),(943,1080950782457413665),(945,15033811040),(946,1085497268072095913),(947,12987052816778589241376),(948,37782916796576829731733536),(949,309519768837001462063827255318),(952,968389931650171026),(957,963849491604750369),(960,9150670557827942441133),(970,1008923972396064826),(1014,1013416029701955726),(1019,67705712670180088998838368),(1030,1008905284121591904),(1055,1884273),(1056,125359158403281),(1057,123159598211216),(1058,3383583),(1059,2629919),(1060,1445673074652561430),(1061,1117019166458298457),(1062,1117024664016519257),(1063,10551947470165694996502),(1064,824252750724522122),(1065,1292568830941724704),(1066,3449209),(1067,3088705),(1068,1008859099196284955),(1069,1044962120431968425),(1070,34760233285634986286137366),(1071,36574286124865180886564896),(1072,12986944725439260139551),(1073,29319845686869884500393998),(1074,1540348726412509251),(1075,299616552599018869327990562838),(1076,13872496542762008059929),(1077,2892091),(1078,136354475982937),(1079,100615380738099),(1080,12618090910408166268950),(1081,117654254461006),(1082,1080949679992873053),(1083,86441553801713007995387935),(1084,8855139778499468304443),(1085,10551947470165694996494),(1086,1013406134097330321),(1087,1080987620124303517),(1088,968374535870169230),(1089,11437526296992653131814),(1090,123708816728209),(1091,11806479192865622130736),(1092,132506722082992),(1093,96218408804491),(1094,118211527385238),(1095,2629947),(1096,1445688469694595114),(1097,1013416029701980302),(1098,136904835448911),(1099,309521584070576447957808676896),(1100,1715924790516776992),(1101,963850593868234838),(1102,1044962122311000233),(1103,3514721),(1104,2892097),(1105,1445708812874547232),(1106,1085473625350676640),(1107,1085491219751575712),(1108,3449143),(1109,1292586425543950368),(1110,3121473),(1111,309521584070549411513952895005),(1112,3383643),(1113,29319845736440270149648410),(1114,2842939),(1115,3416379),(1116,2580767),(1117,12802603403636021887036),(1118,824246153117778006),(1119,80273610948732),(1120,716158662817660986),(1121,869295895233167516),(1122,8264843959342521901081),(1123,29319845722916825407553568),(1124,36574286084320138514333728),(1125,2629943),(1126,2810167),(1127,3449175),(1128,2810143),(1129,36573843362462369216593952),(1130,3088727),(1131,26296202859679909463449626),(1132,1035896640617848925),(1133,1040432131183337622),(1134,2892119),(1135,14315123807345938333762),(1136,16107421726),(1137,12885827648),(1138,16107700288),(1139,968375087236645023),(1140,788217356300238987),(1141,1085473625686343855),(1142,18136064262251954405949466),(1143,1121502422235340957),(1144,18136064257745605194104854),(1145,3416411),(1146,869292043183980590),(1147,29319808829438023770046493),(1148,1085494517078286505),(1149,79171347234849),(1150,1044962120432017583),(1151,1040432130981970062),(1152,132505111470256),(1153,15436333086),(1154,126450683011155),(1155,85766269542459),(1156,85769557909565),(1157,720663361621205127),(1158,12885426223),(1159,12886327360),(1160,19647110820264355939139598),(1161,136904835317790),(1162,126456722743360),(1163,15436611648),(1164,94907170881870340119027738),(1165,1085495067303862445),(1166,972895731307430035),(1167,131956428505135),(1168,869295345141883022),(1169,9150598488137800417440),(1170,16711983288),(1171,8892199937224012529742),(1172,15033663581),(1173,131957301846188),(1174,3383667),(1175,7084382987553988771984),(1176,1715907196183052320),(1177,37783211921949166198521888),(1178,9187564043226314358984),(1179,2332704912893443004169322554933270),(1180,869282149794267286),(1181,1445688469694595098),(1182,19647258443769736931311642),(1183,869295894897729693),(1184,9150454358654328406176),(1185,13872496542762679066649),(1186,1116979576859156510),(1187,15436873824),(1188,52178486817342868605389232924977979442),(1189,1040455771153162409),(1190,136343804387383),(1191,1445688469694529562),(1192,11585046203638290464813),(1193,123158255820847),(1194,1085473625417785500),(1195,819690870202114073),(1196,3121467),(1197,702629717698109467),(1198,85770296336442),(1199,96216797241383),(1200,66525688438839),(1201,7084261359569871495198),(1202,13651108582383788974135),(1203,307043889607107016498484551694),(1204,12618090910408166268998),(1205,103915594293390),(1206,132505111232683),(1207,11585073225236054728730),(1208,1966204),(1209,58336906516558436010918024),(1210,1035945570160394329),(1211,309521584070535900715876286496),(1212,1013416029702013078),(1213,8121131086),(1214,74962256293718160435437736),(1215,136352327213111),(1216,1040455773099180175),(1217,1035946125889290374),(1218,7084252354570109820987),(1219,118211594215559),(1220,1026944424662982860),(1221,596758433233301074223644999712),(1222,1013430876397363357),(1223,136352328261805),(1224,284753715345052483775252078606),(1225,824246703410593939),(1226,13872496542762007986201),(1227,113643639274792352479641625),(1228,96218408665227),(1229,106115020226720),(1230,1855551773201891388),(1231,62871522186872349894213771),(1232,1085492869623087313),(1233,136904768684244),(1234,720663361889640587),(1235,123709555318944),(1236,1117016417008984224),(1237,86871083008033),(1238,123709823721632),(1239,1013397337668722827),(1240,711654512695451679),(1241,9150021952606893760534),(1242,10551929440923711389721),(1243,136347495702621),(1244,2842911),(1245,309504657042854804172140847118),(1246,1013430876196315281),(1247,127007620407462),(1248,1292566082363932698),(1249,1121520016703504534),(1250,11806479192865420607517),(1251,10470252679),(1252,1008921229120831632),(1253,1085497268139204777),(1254,29319698144468883111936022),(1255,132505110650929),(1256,29319698112917294823981078),(1257,67707778714526292569571424),(1258,10551803340134145040406),(1259,711654512695451672),(1260,12765709902292852490266),(1261,596758433233301074223644803097),(1262,16926990841650492131721238),(1263,72846340947973834312122568),(1264,2332704912893443004169322554933273),(1265,1085494518957400233),(1266,12987052816778052313120),(1267,6369444191570174390306302847287351),(1268,309517654212968340240143351840),(1269,309517654397557380915957006361),(1270,106394364519677170971017248),(1271,98416425255046),(1272,1121528813870399686),(1273,1035946675981140168),(1274,10588976081698453446681),(1275,1040428282691043463),(1276,106114683740217),(1277,1544764912113598486),(1278,1121520017039089872),(1279,8486331036855090659496),(1280,10551929453568162258970),(1281,1116978477213081647),(1282,824256049930616982),(1283,1121523865061171369),(1284,950360688727310483),(1285,1121523315976634537),(1286,13651113095329869389874),(1287,12765709898993713274909),(1288,1044962122311319752),(1289,12986944727638820380743),(1290,1121530463808970968),(1291,96768164479022),(1292,1711502556964552764),(1293,72846045570359781772984464),(1294,1425521),(1295,1013428677173059743),(1296,8264974608270527529104),(1297,9187514500331140169928),(1298,1697892797673570336),(1299,1040432681274695830),(1300,123709354016928),(1301,132506990280809),(1302,1418702609883824188),(1303,1121528814205984976),(1304,87971601760395),(1305,9187473962985214902432),(1306,1292583676697788442),(1307,284744042757759830836367278102),(1308,136904768422068),(1309,792729753094414482),(1310,8892357587952868188320),(1311,10551929440373620023313),(1312,788210208669253766),(1313,968361341193633882),(1314,1966310),(1315,1085473625417687185),(1316,2271889873848535090615370251567138),(1317,1666456664415027250),(1318,1121523865128206516),(1319,11806461196059701379097),(1320,968361891486351495),(1322,1085494518957662409),(1323,1085473625686147217),(1324,1040432681274703918),(1325,1715924790516842528),(1326,14057454898944539803662),(1327,4464548965583463874585),(1328,11806208973588706598929),(1330,37782916796570231252451357),(1331,29319845686869884500394006),(1332,828762947488833683),(1333,8892357587952868163744),(1334,100616455241874),(1335,127005875232903),(1336,14430118089),(1337,127008090284233),(1338,1121523315238314134),(1339,1121521666105204940),(1340,1044962122311344342),(1341,968361891486474387),(1342,9187564043226448634072),(1343,136905372664009),(1344,968361341193633816),(1345,11806479192865622130720),(1346,11806479192865622065184),(1348,12765561280206010277917),(1349,12214255663),(1350,29319698112935438443741216),(1351,819721659145199670),(1352,8486326528305781686406),(1353,1117010367546597430),(1354,111829918476942290041921591),(1355,15369437304),(1356,136351656190009),(1357,309514329630138468605683433504),(1358,819708462119526429),(1359,819690869933482013),(1360,869290946491195534),(1361,14020088505352482938909),(1362,37781330205425513064038426),(1363,1026944424931295389),(1364,11806208973589042167833),(1365,11437499272096421175334),(1366,963870386285666455),(1367,13651153631026661310546),(1369,1085473624813813926),(1371,1445686270402904102),(1372,132502896615566),(1373,828762947891486858),(1374,819684821075894287),(1375,1121528813870399654),(1376,720663362090942603),(1377,12617969311018801094687),(1378,86871888216091),(1379,1080950782457413659),(1380,12987070831177165439005),(1381,11031450212346624032774),(1383,8412584591307564245134),(1384,68915892971992665942253714),(1385,788217906391597191),(1386,8412526042313250930856),(1387,1589834447854518322),(1388,284755528881373903497283764250),(1389,7121294485151041167390),(1390,864790096045736000),(1391,7084337941660231131200),(1392,815247750492995727),(1393,37783396492986989851140125),(1394,36574286124867380446691360),(1395,1040455773099180166),(1397,101716571013289),(1398,824250002012627091),(1399,96218878623886),(1400,131951059804241),(1401,10469777501),(1402,1117025214175510701),(1404,136345952141401),(1405,69520060742900351029821599),(1406,788217355763310608),(1407,788217356300238983),(1408,2535600817008393658009086796701713),(1409,7932924197847889428614),(1410,968374537145409671),(1411,37782510941183411468107802),(1413,52594139911488624389079174),(1416,6715263390865646919705),(1417,14832705692),(1418,123708548317340),(1419,1121502421899878560),(1420,1026944424327389329),(1421,96768768532615),(1422,11806208971938969419793),(1423,129757808771242),(1424,1121528813870096557),(1426,12987016787981905813536),(1427,1121528814205984944),(1430,8892357587952868196564),(1431,3121495),(1432,8486475169637634564296),(1433,131957033476281),(1434,86867928915998),(1435,136345952133198),(1438,1121523865061171383),(1440,869295345141883040),(1441,131955691233424),(1442,1103483076057931942),(1444,123152953450583),(1445,101167352152230),(1447,64986219880867479893917830),(1448,7121262966551994310710),(1449,8412728725739174199456),(1450,824254949143756935),(1451,37783211921949165929889821),(1452,79173159493713),(1454,869298094457921712),(1456,75264635309063060177035447),(1457,14027415690),(1460,16175112368),(1463,8486475169636828758150),(1464,104576695600647841765384221),(1465,101167351849095),(1466,8265082685865290072207),(1467,824246703410618515),(1468,75264635363083714307678375),(1469,7084252339176946802713),(1470,792729752087707787),(1471,7121168378859754864656),(1472,788217906391654539),(1474,1884207),(1475,6752296548333794738314),(1476,1121523863249158325),(1477,86871083065377),(1479,114852565094406981989916701),(1480,564555066033151200969620537478),(1481,1116991675178483832),(1482,869283249439785056),(1484,96768768712870),(1485,1085473625417834557),(1486,8412728729038313152669),(1488,124806650757288),(1490,16443400372),(1491,131949516464240),(1492,1116978477884440669),(1493,85770296508509),(1494,9150404784419448447030),(1495,75263934283211826116313222),(1496,103367622207080622914215958),(1497,824254950485901447),(1498,968375087236792467),(1499,1040432681274720431),(1501,1040437628540108969),(1502,8523364137141049614495),(1503,11437499272096421175318),(1504,1121521114201645228),(1505,925720),(1506,98967590600728),(1507,1026919682631098536),(1508,98967590600782),(1509,828762948898177171),(1510,85765866643483),(1512,1292596872448065586),(1515,11843327642267988451354),(1516,117651435413527),(1517,1876182),(1518,1035926881885814886),(1519,85771571437601),(1520,544755279439118145865691332752),(1521,711654509138894875),(1522,702611573541429275),(1523,117658347847703),(1524,1008885483583037465),(1525,810742502202146832),(1526,98967590600818),(1527,10551803352778528759833),(1528,869298093987979409),(1529,11806425149670160719904),(1530,1008859097451470879),(1531,11806208974138932191257),(1532,94911671369464737698267180),(1533,15033172015),(1534,13282160193960348950568),(1535,1418650926796947470),(1538,1013416029702013070),(1540,963870386419318807),(1541,788217906391629969),(1542,96768768458891),(1543,12987070831177367158816),(1545,1121530463808970936),(1547,1085497267669303441),(1548,1884334),(1549,8412728726285708402833),(1550,1841997539315113994),(1551,9664061456),(1552,1015855),(1553,1585403417940729888),(1554,7896075762190894997590),(1555,96768768655375),(1557,18136064199188363872485390),(1558,963817601472126993),(1560,117661771554950),(1561,1121502422705283232),(1562,14020088509750865256508),(1564,9187505493131415257245),(1565,19647258443769736931442730),(1566,1085497268072161446),(1567,309519770017737215563647942678),(1568,1085491220019667089),(1569,1966127),(1570,1966254),(1571,385048),(1573,1040432130646196270),(1574,113643491624268673533354039),(1576,1008927826593251472),(1577,1080949679992610877),(1578,1080949679992332315),(1579,86742604520875811462660118),(1580,206716307021912),(1581,85767141941275),(1583,1121528813870317752),(1584,819705163584626715),(1586,136345952133178),(1587,111829881506892948957519927),(1588,1945623766286172220),(1590,1080963428250927248),(1593,53332555817038),(1594,136347764138073),(1598,12987156399570287263776),(1599,475183),(1601,106114751537199),(1602,98967590600751),(1604,10469367836),(1605,1121502421430018193),(1606,8321753115),(1607,1035883995898519639),(1608,1080962878159519823),(1609,85768417165345),(1610,1080949679992872993),(1611,103916198355110),(1612,6789212565475876470904),(1613,869298643206905946),(1614,1085473625686122641),(1617,284753715345052498618726211606),(1621,869295345544593565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2396177,get4 s2396177 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2396177 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23cc34381ff1005 0x1d40aa85c7116e 0x69456387170d62 0x401d8811033a) (w 0x1d63d086f502d2 0x33c38b85c710f5 0x123c0918bbd1696 0x200c037833f068a)) (q (w 0x25f428a88ff04b2 0x1e8437a807503ce 0x113c419881d106e 0x5a452280b100ca) (w 0xc7c08c830a80eb 0x1b5c0b586f6889f 0x96411a866494a7 0x79c1a1834f069a))) (q (q (w 0x1d65228075188a 0x298e17a82750cad 0x1f62543c5291365 0x2a1e5438ab18a52) (w 0x2746578812b13a1 0x1e84408884d1006 0x289c06d88e1150e 0x9ec0b481a3032a)) (q (w 0x145412c8343068a 0x79c531897d00ea 0xa0203acc45148a 0xbc430d428194de) (w 0xec0ce8bfa8687 0x254c000461b8002 0x159c2b4840492a7 0x123c0688a0f0b1a)))) (q (q (q (w 0x23cc343844f100a 0x5542e385bf116e 0x1e8c38c831f0232 0x34641d86d70dee) (w 0x1f9c202c48f171d 0x1e4c37585c70d0e 0x344298828f0fae 0x186c4a981a5023e)) (q (w 0x5a405884290582 0x68c5fd40d18002 0x346000803b01a2 0x1e9408c82bb02a9) (w 0x69437c871b023e 0xec40a81a3033a 0x3460b480d10ede 0x13c140801d0141))) (q (q (w 0x414473816102ca 0x90c332401d80ca 0xfbc1a780170a9a 0x5e52b828b07da) (w 0x26c40aa85c50809 0x1c2456287930dd6 0x14c43eb87e70fc6 0x1944a98017023e)) (q (w 0x2c460c80d1003a 0xd0c64240a180ea 0x34403280a1093e 0xb32050c0751832) (w 0x28f424082c1002e 0xec40a88250162 0xd0c5c9401780ea 0x28438d8017093e))))) (q (q (q (q (w 0x194068801d0002 0x5e03a80b11832 0x760e682f50815 0x153c444888d07e5) (w 0x4140ce81990a12 0x191c327406584fa 0x171c45b88f308c6 0x36c52e890302ae)) (q (w 0x2d7403782d10622 0x2b5412d868105e2 0x14640328af50a22 0x9f45b4801d0ad6) (w 0x5a40588075002e 0x28617a847480cb 0x1942908cab15a9 0x9f4050856b16d2))) (q (q (w 0x1cd2032c075002e 0x2842b580650e42 0x1d400b827d048e 0xbc410d8ad480cb) (w 0x79c12c8a630cae 0x5c13e8b6900ca 0x5fc34b401780ea 0x1964d889d70dba)) (q (w 0x1e9203ac2150611 0x2f3438640a18f2a 0x20c60640b197c6 0x90e07386d481a3) (w 0x8de12d823706dd 0x5b60b6829d0e09 0x1af2140c18d0d41 0x64c4c9428f831e)))) (q (q (q (w 0x121c52d8c348577 0xb540668a6c859b 0x6b604481ac8687 0x1b12205c2ed0dad) (w 0x5a44d282818502 0x1b9c0c186c488c7 0x10f403c45098266 0x1af22b5c4430896)) (q (w 0x103c1d045c58186 0x2be21d0c47d08f6 0x36c35d8c65109e 0x183442a853c881f) (w 0x234a29ec64b0c8a 0x14f4256853f0a76 0x7140e483068a77 0x5f4384453d8376))) (q (q (w 0x5f438a461b8f56 0xa3c39647218f6e 0x6240c786b8851f 0x2462284c5090266) (w 0x22c44047358b4e 0xdc61b887e28edf 0x2dba3b0c52f0ec1 0x1066204835f0832)) (q (w 0x1e56400852d0fad 0x59a2dac0830b69 0x20020d6c161035a 0xdc441647618ec2) (w 0x103a1b8c8710862 0x10644c1440f820a 0x41412687148833 0x1e7c0008a911062)))))) (q (q (q (q (q (w 0x2c72446c52f0f6e 0x4ac07848d385d6 0x14b43c987e30e62 0xcc17786ae81e3) (w 0x240c07a80f10f3e 0x31641b880db11d2 0x191431488b110aa 0x1e42258c7d0c82)) (q (w 0x19340ab40338072 0x240c32589b30b9a 0x14b459b403998fa 0x36c01c80f19096) (w 0x16d4019876f0832 0x129400b8c19043e 0xe22019c009148a 0xc6416640f58896))) (q (q (w 0x20c41b8c55f05df 0x18741b888be8713 0x15d21b8c72d0e52 0x18a442a896909be) (w 0x121c25486410c8a 0x1e7c3d187a70abe 0xbbc3d5464d8896 0x14b4177c7e712f6)) (q (w 0x1e4326844b0e53 0xe243db476f802e 0x1e4326844b0ede 0x14b43f14389802e) (w 0xe261c4876f905a 0x212e3cf852d0f25 0x15e426d82d70bc5 0x191449688550aea)))) (q (q (q (w 0x121c2af84a90c82 0x178e3cf87a30f4e 0x1ca43db82a51061 0x178c25486430d0e) (w 0x1ca441842a581fe 0x178c15284870e53 0x1b5a152c0ff002e 0x20ec18c848714be)) (q (w 0x5c2f182a50f76 0x5c019853d01fe 0xc6449942a58712 0x1b1463a84870abe) (w 0x1b5c00b82d708ba 0x3345da8c6508ba 0x14f407f82a50ad6 0xce01980170712))) (q (q (w 0xa9613c81dd04b1 0x1e521c4c5210f01 0x14bc00040338066 0x1e0629787b68bc7) (w 0x2822473c52d0d91 0x21142704919819a 0x1cea207c419081e 0xffc583437186e2)) (q (w 0x1edc038883089c3 0x98432682ef0a5a 0x1e5407a800104b6 0xcc02a804f00f2) (w 0x223400040f5802e 0x3d400b80090ec2 0x41401c879485df 0xbbc2da841901b6))))) (q (q (q (q (w 0x291402a800901ea 0x104400040398066 0x103a07ac039094a 0x117403c80f50b6a) (w 0x2402a80390896 0xe65228033002e 0x3d63dd84e10f7d 0xc3417582250365)) (q (w 0x18342d383390616 0x225c26785690c96 0xc6424382cd0952 0x193407a872900e2) (w 0x1e5403c80ad022e 0x5c01c83710582 0x32c06189830066 0xcc00b803906e2))) (q (q (w 0x15ac065853c81eb 0xe407a845d0b8a 0x1cca019c033002e 0x225a01cc6170a5a) (w 0x14b437540f5863e 0x63c34942cd8de6 0x118c4d282eb8322 0x5a44c9828f02d2)) (q (w 0xbbe019801702da 0xb3201cc5090071 0xe409887810312 0xbbc00080170066) (w 0xe6019801702da 0x16e437381870d41 0x30c09881650112 0x5b40b48509051e)))) (q (q (q (w 0xe4019801705de 0x1f94296882e8067 0xce4437830a8073 0x1b220c3c60b0bfa) (w 0x14339428f82ea 0xdc61c783f485df 0x1c24375844f0f25 0x1046498858a881f)) (q (w 0x184206ec0dd1811 0x61434944638062 0x1426081890a89c3 0x1a522b5c4510d91) (w 0x1ae22dac1810316 0x62c36a44e189c2 0x71428545b98d62 0x157c49941c5836e))) (q (q (w 0x62c007450b864a 0x185e101834e8b8b 0x15fc16b855d1265 0xbfc492464d8b0a) (w 0x1e1a339c1d5039e 0xbfc2c246958a52 0x285450584f90ada 0x1ca60ce84ba8adb)) (q (w 0xc161a783050699 0x34e06982950559 0xcda14ac5b509c1 0x1b92156c9071276) (w 0xc0a270c6c30302 0x25fc3ba47619336 0x1ede4ad88088f03 0x20da417c5290de9))))))) (q (q (q (q (q (q (w 0x7c21f486f8a52 0x4ac23d488d8046 0x24c603b86b69217 0x24ee42789b91215) (w 0x220421f888d06f9 0x2fa4387488d820a 0x1f624a9cb8b0d9e 0xc9c619461b8c36)) (q (w 0x9843068a8492b7 0x1b140b5870492fb 0x5d435c497f8dce 0x26c629487dc934b) (w 0x26ce5538197114d 0x21224ebc2ed0d91 0x1272504cbf701ca 0x1aaa1aec35d06be))) (q (q (w 0xbae17586cf0316 0x1a0a24ec289162d 0x327434e4683876e 0x256c4064a0b8cb6) (w 0x1a4a406c49d093e 0x29760bc8a5b82ea 0x1f5a531c3eb097d 0xa82543c8030a52)) (q (w 0xefc05542a1818a 0x5bc4d240ab876e 0x269613a8b16877f 0x2ad63eb83db1005) (w 0x1c3a562c0810149 0x5b60b687b117ea 0x20421f6c27f07d9 0xa043d84ac78a52)))) (q (q (q (w 0x694531428185d6 0x2b3656387d894c7 0x1b7243cc8790f71 0x25fc1df86bb0302) (w 0x38608d80e0877f 0x25fe3758a0f0e11 0x21a574c5310001 0x7a4278408783d2)) (q (w 0x107c4f94af586f2 0x14a43dc4af78836 0x2c260bb86c2960f 0x2c361f5819b097d) (w 0x27ce4f98af71661 0x198a4bdc97b0fc9 0x29ca57bc40512b2 0x17fa587caa7173a))) (q (q (w 0x218a4acc30b12b2 0x12aa431c3cb0786 0x17343208155078e 0x218c23e863b1162) (w 0x2c1407f81b890c7 0xa4c49e4b1785aa 0x79c51382d505ae 0x24f600f8bb285ab)) (q (w 0x127424f895b17d9 0x2c7612d800092b7 0xdd2503c505140d 0x2934503437585f6) (w 0x281e0e6850505fa 0x16602c80dd0e01 0x206ec1970dcd 0xc7c4784a4d84fa))))) (q (q (q (q (w 0xed61da843a9647 0x1e7a468c8d10865 0x127a594c6f3063e 0x840f84b2b8346) (w 0x2cc645a8a888043 0x2ce617e82fb15a9 0x1f9c3eb83ff12fd 0x213c5f247d58faa)) (q (w 0x1dc0ab497f82a6 0xbbe00f82ee9677 0x285462f82b91749 0x2d1e15c82fe967f) (w 0x2d3643d88471505 0xce416b826114b1 0x160a52cc33b17e6 0x267a5adc2f3168a))) (q (q (w 0x2d7658a8b6107ca 0x2ed25afc597097d 0x3fc48e4b65853e 0x160c281839c96cf) (w 0x1214255439d8b0a 0x2dd42a6458387a6 0x2dae4b5893f0482 0x1aca5b6c20908e9)) (q (w 0x2d146094b6f84fe 0x240854b4585e6 0x63c36b4b758006 0x103405d86109707) (w 0x103660788048177 0x8f6517823d0719 0x2c9a308c5e71071 0x20430e4b8d8a42)))) (q (q (q (w 0x63436b4085810a 0x1f8a5c7c15d0d66 0x2e5e4198b938a52 0x25cc5f64b9f94ae) (w 0x2e7c1948327027e 0x21430e81630032 0x1acc5c187bb02d2 0x665c786d7031a)) (q (w 0x1f8c04485310ed9 0x1acc00c80c302c6 0x660b486d7031a 0x6437b81830dad) (w 0x1c640bb86d68033 0x2140b240198032 0x1acc37b81610262 0x5dc0c681830e32))) (q (q (w 0x660b480190dae 0x21625d8a63154d 0xa2c1f785970979 0x204c4108085172e) (w 0x972042c1690032 0x80c2988001011a 0x2fb430e8289069e 0x1f8c39783270262)) (q (w 0x26a421186df17c2 0x127c4108a3d14d6 0x204c5c9883312b6 0x1acc0b987190032) (w 0x1b7e0b486d7010a 0x1db2144c2890b2d 0x266c13e895b8e6e 0x1b7c258828917da)))))) (q (q (q (q (q (w 0x5a45c98833093e 0x2e5a36fc0191026 0x1c6436f84bb1366 0x208404286b302e6) (w 0x1b5c00c881302d2 0x2fb411f8346810b 0x295c4cd84bf0512 0x20cc14583ef1882)) (q (w 0x5fc38c86b31726 0x1b5c04286f714a6 0x21600c881302d2 0x1872144c00916f9) (w 0x21f460580c31636 0x1c6400c881302d2 0x1b5c0c586b302ea 0x1b7e04287bb04c2))) (q (q (w 0xfbc62085971365 0x1b7c3b682651066 0x5d438c882104c2 0x62c35980191026) (w 0x1eec36b81810dee 0x253c4434265810a 0x97c10a883b0632 0x18743c4802505be)) (q (w 0x30c5c387a3022e 0x4044887d1816 0x1acc0b482650e6e 0x1b5c0ba87190316) (w 0x6440980850f76 0x12ec5868aa684cb 0x9940318ac48dbf 0x1b7c55384b1072e)))) (q (q (q (w 0x62c35981810dee 0x1eec36b81750e32 0x5a400c8813010a 0x4cc0a143979042) (w 0x2c64211826500c6 0x1bdc36f8397097a 0x62c0c087190d66 0x2143dd86d702ea)) (q (w 0x20840b480191026 0x18e0b986c48033 0x2652042c1070e59 0x50e5d8855f11aa) (w 0x121c3d8848f01b9 0x9960f384f081bb 0xe5e08180fd0e59 0x11fa39bc3ff08fd))) (q (q (w 0x196450a476d9372 0x13e453c48d589f2 0x2c0038b90929f 0x24b9cab90017) (w 0x3b43ba49b384be 0x8ac18649b98d8a 0x2a643c04a53845e 0x295e14c88ec8f03)) (q (w 0xb2253cc0c30e59 0x18f40004a998532 0x4ac3b6887a9573 0x2c361ff847a958b) (w 0xd9e1b3897f0f2d 0x25fe5ef82eb0f61 0x2df6002810114d9 0x13a2504c1751411))))) (q (q (q (q (w 0x26d2508ca11070e 0x1440474b8382ea 0x1b2a0eec92103ba 0x60c3654b8f82fe) (w 0x2d725c8c0e30dda 0x226c15e89af009a 0x1a6c17b8a691186 0x2e443f5801708e6)) (q (w 0x54407184170e16 0x38e03c81690fde 0x105e071877b0fd5 0x5443bdc69b002d) (w 0x1b2c0b4818b0f5a 0x2dca3f5c0e30d4e 0x5943f58c2505ea 0x1bb43858151117a))) (q (q (w 0x62c0bf81730f5a 0x1a9c0b480030d96 0x2d0c0a347eb81c6 0x30e42c284b11187) (w 0x2b04027804b002e 0x5fc3768b771136 0x38c35387ef0d96 0x83445287eb082e)) (q (w 0xbd60b482f5069e 0x1a9c17a8c2d0e15 0x2e3c37642f581c6 0x38c35382f5184a) (w 0xb8c0a881690ef6 0x153a071c0e30d4e 0xad45c442e389fa 0x8e011837a85eb)))) (q (q (q (w 0x105e2bf8b470b09 0x8612d802104b1 0x2922258c48908f9 0xe1c01141fd83fa) (w 0x784171825d09da 0xb9457242e389fa 0x2efc2b98a9489db 0x18ec2fa80f71586)) (q (w 0xffc31b8669119e 0x1a9e29687848cd3 0x21c2365c44d0959 0x1dee22684ad11ba) (w 0x1fae3c385270f09 0x12ea258c1230961 0x23452847ef802a 0x27f423389f29137))) (q (q (w 0x97c041829091bb 0x212419c429180a2 0x27f60ba86d49093 0x292607f81070c4d) (w 0x1e3a4fac3ff13e9 0x1e82528c7a505c2 0x382534c8030256 0x22e422740e18966)) (q (w 0x12ce14c8bef089f 0x1a9245cc2790731 0x23345df4ac38a52 0x2d1e0768431119b) (w 0x10ca5aec2df0dad 0x2fbc36b4b8981ee 0x2e460f38788971f 0x26b21f8c87f07e1)))))))) (q (q (q (q (q (q (q (w 0x5d43ae487f832e 0x14c5b14b9f85be 0x165e42085969747 0x1b4a5d2c2730595) (w 0x1c5638a880f02ee 0x22b619d88ad1869 0x2a9c44281a10a45 0x2ece53b810a8a47)) (q (w 0x24162968905085d 0xcea5dcc4211021 0x1c3a5e7c7b918a6 0xf7c4084b35966a) (w 0x9f45b443df95e2 0x2f56294881c97a7 0x1bc57888ab02ad 0x14a43c94be59332))) (q (q (w 0x14a43f24be98f42 0x218c59b4bef906a 0xbfe17f8c1297e7 0x6945fac27b069d) (w 0x3006076843097ef 0xb4c1688a270ea5 0x20fa3a9c01705ee 0x79c41f4c038cae)) (q (w 0x27443ec483f8fc2 0x1f5c0ad8baf0e12 0x13c428a88ff127a 0x16040b483950a0e) (w 0xacc34d8443040e 0x9d456884fb16b6 0x36c17b892504f6 0x300c00b832f018a)))) (q (q (q (w 0xbdc3c987e1107e 0x1c2a062c753002e 0x325c34d42b38a02 0x141e17b81990a03) (w 0x2752280c2f70a01 0x314622444f889e 0x16060ce8bae818b 0xb4c14980db089d)) (q (w 0xd2a385c2f7065e 0x249a178c2f109f6 0x229434d834f0a4a 0xa1c4ff475385ee) (w 0x171c45b840f0526 0x74384811f0c42 0x6940d1819d0dd6 0x5c17b875302d2))) (q (q (w 0x1f7400080c50fce 0xec3ec411f8f26 0x30d208fc001023e 0xc2c0d2c90b0aa6) (w 0x171c45b88f30d0e 0xa1e243887b0256 0xa4c12d815b05a1 0x154e186830b042a)) (q (w 0x16c02f845b0741 0x1a1409e8ac9186a 0x17dc2e08639113e 0x1bac62d85530bfa) (w 0x84c0ca86a50d92 0x1f5c24381690fb6 0xb4406d8a6680b7 0x25cc4b6868107a2))))) (q (q (q (q (w 0x4ac143806f04b6 0x1f5c243805b0e12 0xbdc3ec8b690fc6 0xc443a981690fce) (w 0x1e4c13e80170e96 0xdfa02dc0c5023e 0x5c17b805b0a0a 0x16e062811f04fa)) (q (w 0x2d841d0c4b71201 0x1d2c5b482bd0d22 0x5c3a9811f04fa 0x2c7a2a9c05b018a) (w 0x8d44b5808f00a6 0x7942a98ad50482 0x1bac00e87090e16 0x1f9c0b481a3033a))) (q (q (w 0x1d4c3a5865717ee 0x9f45b4801705ee 0x16c3c980c5023e 0x16e1478708803b) (w 0x252062c44b0951 0xd84356409586c6 0xa3e09882ba823f 0xaca15dcb690b2d)) (q (w 0xa9c3aa42b3917a 0x7ae0a681ea8aa7 0x18ca069c31b01a5 0x132c0fe41b18362) (w 0x2ee1aa80ba83fb 0xb8a18dc1930dbd 0xd7c1f842e384f2 0x8de0e5823686bf)))) (q (q (q (w 0x15241f8c4e30a2d 0x14842de8053163e 0x132e139821b04b2 0x34a019c5710065) (w 0xd8c1af40d385b6 0x8de138823685b7 0xdfa0eec27503b9 0x112c572427189f2)) (q (w 0xdfe4b1870086bf 0x12ea2cbc261184d 0x9f457446338346 0x25ac1a646ad803a) (w 0x28fc36b46df84de 0x723a9c7190d66 0x2f3412247558a62 0x32640a782ce848b))) (q (q (w 0x5c17b8571152e 0x2296498871c907f 0xaf417a8b791129 0x8e400e883f05e2) (w 0x5c34d82f7069e 0x22563aa800085e3 0x2ba2178c2f11682 0x1c5c38588bd83ce)) (q (w 0x7437a87a1106e 0x68c0ce8169002e 0x742948a4505e2 0x1c2e28a84f085e3) (w 0x14a43584901927a 0x27bc0138900924f 0xbdc0f38bb7144e 0x240644a8a45002e)))))) (q (q (q (q (q (w 0x1bc2498c52d101d 0x36c0cf8b7f089e 0xb4c28085070526 0x24c00b82f7065e) (w 0x5c28081690f32 0xbdc6368b4a8a03 0xec40b8501002e 0x1d2a01dc2f10002)) (q (w 0x5c17b803b192e 0x14a45f287168077 0x12c1e08481158e 0x144c44589991766) (w 0x5a410384f10a1a 0x2b4434d83f716b6 0xec32b833f04f6 0x7419782d301b6))) (q (q (w 0x5c17b8571152e 0x2404004800305e2 0x7452288bd148a 0x195c498801c8077) (w 0x5c17b803b04fa 0x2722103c7550002 0x153428b83a307ce 0x140c290821b0996)) (q (w 0x131c5038a39107e 0x401d827d0cae 0xb4e00b82f70eaa 0x9f41a78b6b11d5) (w 0x5c17b87550002 0x2b2431f42f18076 0x2b24376432f917e 0x19041978bb50ff2)))) (q (q (q (w 0x5a41598157108a 0x1d54000827d069e 0x2dcc03782070076 0x5c17b82d101b6) (w 0x2414597858e8567 0x1b6c4b3883a865f 0xacc494832f0e3a 0x20c04d854d0a32)) (q (w 0x1a4406d84430352 0xcc434082bd05a2 0x23ac1888657003a 0x413e834f02d2) (w 0xec00b82f70eaa 0x20fa00ec06f05e2 0x74523832703ba 0x1d5400088eb16e6))) (q (q (w 0xbc400b82f70076 0x17341b38912803b 0x110c49484a90c96 0xaf4168869101b6) (w 0x2f1c340832705ea 0xbc400e825b1242 0x5a44758571152e 0x1d54000827d069e)) (q (w 0x81c00b82f70076 0x11bc421896c803b 0xb442818691020a 0x2f1c34082f5057a) (w 0x15c454b825b12d6 0x6544aa819911d6 0x413e834f003a 0xec00b82f70eaa))))) (q (q (q (q (w 0xb4434082d28137 0xd3c00e809b02b6 0xbdc3aa800104fa 0xa8a00ec0170076) (w 0xe7204dc03b0d02 0x42c46e8a2307c6 0x2404d82d10b02 0xd3c32b819d011e)) (q (w 0x2a5c13e8bf7023e 0x2dcc00e803b0ae2 0x20fa04dc01705ee 0x12741a782390a4a) (w 0xec00b82f70d36 0x47e356803a8217 0x8d401d809b0b79 0x6a600b811f0e96))) (q (q (w 0xac40d18331112a 0x74085811f0e96 0x12dc2a741dd802e 0x74085803b167a) (w 0x25b2103c017023e 0xaf412d8691096e 0x14142b1883f0136 0x74085803b040e)) (q (w 0xb3c012811f0e96 0x5c17b81dd05a2 0x72c0d489fe803b 0x47c0ee8271003a) (w 0x5e00b82f70076 0x760b888c50d9d 0x1df201dc0e50d91 0x1e9204dc6cd01ca)))) (q (q (q (w 0x1e4a085c6c305da 0x47e38487d70256 0x28120d4c21b0041 0x13c09b41dd8402) (w 0x14004808e826f 0x81e1bf871a8403 0x20d211cca510ee5 0xb8454142b18a52)) (q (w 0xaf607283ac8567 0x1fe38b807f0fc1 0x241c37283250f4d 0x12c09b814885a7) (w 0xbc663987d6826f 0x11ca17bc2791749 0xc644f4432f8326 0xe8e2ec8654867f))) (q (q (w 0x131c2ad829311b5 0xc7c41b43ad8986 0xf9e5d5883a8783 0xfde20f884113bd) (w 0x1e603c801702a1 0x1242148c21f0521 0x107e25484ad07ae 0x163c093822d0b31)) (q (w 0x12de19d833903f6 0x114265c2250361 0x1c6a280c30b0612 0x414281c6bb05da) (w 0x1aea168c2d705a2 0xebc24b4505820a 0x30e41f58522892f 0x2c641f782da87d7))))))) (q (q (q (q (q (q (w 0xb6e4428b531312 0x1c1436e83bf1389 0x13e41fb8a7c8a0f 0x148e38988e10a27) (w 0x1c1435d82ed0a0d 0xc942ff868f0c1a 0x1c7436e80170e0a 0x120429187190e36)) (q (w 0x2bda283c713154e 0xffc30745238532 0x1c6c29187028a4b 0x1c0438c88e10a26) (w 0x1b7438e870d0a0e 0x141e4818713154e 0x1e5c08d8be30dc9 0x14a436a4563979a))) (q (q (w 0x166651a81528b03 0x16f637583170f55 0x22dc5df89f912dd 0x17662e488a90b8e) (w 0x1eba340c5291065 0x1df2348c6cd05be 0x21a4366469b98c2 0x1ab63f487af100e)) (q (w 0x14de3a385370dc5 0x5be38b816f0de9 0x1eaa376c4430681 0xf14430405b80b6) (w 0x19042e488cf0862 0xee41c64747908a 0x624362474b964e 0x1bc23aac6b90d9e)))) (q (q (q (w 0x1bc3ae47e98302 0x20fe516830c8ff3 0x1a82420caa71319 0x242a031ca5d00c6) (w 0x2a52334c3ff0cd2 0x2344fb48618abe 0x22563448000910b 0xffc45ec12b08fd)) (q (w 0x29a45c186d4918b 0x211c42749018e2e 0x2d52482ca83108f 0x32344da4907800a) (w 0x164a485c6db0e3a 0x1dac301842b125a 0x244e29486ea8857 0x1da2490c2d7126d))) (q (q (w 0x2a0a29fc5390a7e 0x63400747699142 0x24c607e81031502 0x24de0a78ba1157d) (w 0x5924b1c467097d 0x2240c9815d169e 0xc9c194800c92cf 0x140138a6c92db)) (q (w 0x1c2e28a870b15ce 0x2b9a4c6cc8f101d 0x2dda4ccc1e714de 0x65c0b149c9832e) (w 0x277e0cd8c0a93a3 0x5940b38195138d 0x65453d49e98206 0x97430b81f093ef))))) (q (q (q (q (w 0x5c13d80890332 0x5c0864617800a 0x1ca086c7ed1126 0x117430f402d805a) (w 0xb6e0d082da80e7 0x14240ae8a7b0c39 0x224e2bd88388c3f 0x11f42ee839f042d)) (q (w 0x17dc45885d1061a 0x27145ab86030ad2 0x1746091832505da 0x13e440986590c99) (w 0x14b441c882d0172 0x1d2440283e70ba2 0xc9409c8821103e 0x91c3d1883b0f76))) (q (q (w 0xc9634086d70032 0x1746046808b0c39 0x11b22eec2e51071 0x12b2236c4bb137a) (w 0x2d7c25e49f99692 0x9743448a1a93ff 0x286e13f8832940b 0x1e22516cb3b0e31)) (q (w 0xb941634a3596ba 0x21440ab8718947f 0xc2414988db01b6 0xce430188450bee) (w 0x14416b806f042a 0x79c32b825d04b2 0x2e3a528c95b098e 0xc343c485fd0b4a)))) (q (q (q (w 0x96c12e821503ce 0x1dbc08c831f12b6 0x1e8c41d86f70e32 0x18d45b7883294bb) (w 0x180c42287e31726 0x46418f895b0676 0x9f45cb4a9784c2 0x297454b87bb158f)) (q (w 0x1c6441d816912b6 0x197a52ec7a30dee 0x178610b851d0bc2 0x163c114803f00be) (w 0x16b432f4a97827a 0xfc1d880610a3a 0x4f42c78a970452 0x91c3f1852907ce))) (q (q (w 0x22dc18686870b7e 0x20ec18f81190b8e 0x1c640b4806f0c42 0x1e8c52e895b0dee) (w 0x2c9c2ee82c6807f 0x299432585190bea 0x1eea030c83b0956 0x190c19d84ab172a)) (q (w 0x19ba114c1690c0a 0x105422e85cb0382 0x16342c783d707a6 0x190434284ab1592) (w 0x297c3dd41c1892a 0x8ec51781991072 0x9f451543d787a2 0x297c22e87bb0af6)))))) (q (q (q (q (q (w 0x288220ac95b05ca 0x20e45938c1304fe 0x12ac3228855082a 0x163c2ae851907ae) (w 0x12540b4895b0b1a 0x20e21ebc6f71026 0x8ec22e827f071a 0x227c2558ac907a2)) (q (w 0x79c3c483d70d1a 0x20cc502852d105a 0x12543f1816912b6 0x14a436b86f71026) (w 0x10563f186f7063e 0x172c27a845f0709 0x25c04c83cd00be 0x1f3c1928269005e))) (q (q (w 0x18242d7852912b6 0x1eec36b82ed138a 0x118c04c402f9076 0x146c0168121023a) (w 0xbc1338a5300ba 0x17dc34385af0b1e 0x180c30286090ace 0x1d2417689c51266)) (q (w 0x1e8c18f881f0f9e 0xbe3dd86d71076 0x20cc2c6855d11a9 0x14b42948687105a) (w 0xc9202ec8210452 0x1eec4ad826704d2 0xbc02e883880bf 0x66c359805f02d2)))) (q (q (q (w 0x1e8c18f803f033a 0xbe37b87e31076 0xba02ec4511801 0x48c402402f87ce) (w 0x159c2e58a530133 0x163428c8a2f1072 0xf641ea83e7067e 0x17dc343802f07a2)) (q (w 0x180c302882d1066 0x17c19d852d0a52 0x6740cd87bb0d66 0xfc3f181690f9e) (w 0x1bdc41d87a3063e 0x1e241eb86d6805f 0x1f8c2948833002e 0xb840d9850080bf))) (q (q (w 0x91c40f856911a6 0xce4308826712b6 0x163402f87bb057e 0x20b430685a70d0e) (w 0x12ac296864b0c86 0x20cc359823b015a 0x125429480890ba2 0x1f8c0178813082a)) (q (w 0x256c37b831f007e 0xbe41d81690f46 0x294c10b80b51595 0x1eea01fc30d0616) (w 0x256c130827d154a 0x250c22e858680bf 0x20e436b81a31026 0x23ac3c48b39069a))))) (q (q (q (q (w 0xc7c3dd86f7002e 0x190418683110632 0x172442288b710aa 0x2b64ad88210b8e) (w 0x12ac554845b0385 0x17dc44f8603095a 0x99c134830d0bfa 0x204c55283190476)) (q (w 0x6540cb87bb0dae 0x207c3e78749005e 0x124c15540b58d66 0xce42c5844b0892) (w 0x1a1425684ab088a 0x17f42fb889f0c06 0x4763e78319061a 0xc3443681110bf9))) (q (q (w 0x1d5c1a783111672 0x29ec3fa811d0f76 0x204c11d8a650dee 0x22405a85d11042) (w 0x2b40aa871912b6 0x8c12e40ad80de 0x80c1d2887f147a 0x163c5f683310902)) (q (w 0x266c41085190a42 0x256c0ce834f069a 0x2c9c27988928047 0xd3c16b80230a92) (w 0x144460b4023833a 0x18d403786b304b6 0x17c011871902aa 0x14a42968833105a)))) (q (q (q (w 0x17f42d2895b0fc6 0x17dc34285fb10aa 0x68c0174023861a 0x14643b28302816b) (w 0x20842408a7d0b1e 0x12ec1a7899b002e 0x110c419882d00be 0x1f8c01185290a5a)) (q (w 0x2d418685f70d0a 0xc44563834c8047 0x8e4ad80b50046 0x20b4088c6571469) (w 0xce416b87e30a5a 0x98418685f70c06 0x8c3dd8aa50632 0xb5c088402392b6))) (q (q (w 0x14b4301882d0672 0xc64130830d0bee 0x1aca088c95b154a 0x6540cf87190c6a) (w 0x121c402411d805e 0x204c11d840c8243 0x97428c80ac8367 0x127c4b682030eca)) (q (w 0xd3c1a680231042 0x27b2056c95b00be 0x1bdc19884950482 0x344043861d015a) (w 0x4741a6899b0366 0x227c419882d00be 0x17f4294852d0b4a 0x8c409895b061a))))))))) (q (q (q (q (q (q (q (q (w 0x17e3f181110f76 0x1c6436b82bd1009 0x8ec00b87890eae 0x1a02056c95b015e) (w 0xc7c37b80ad04fa 0x4443dd805f0622 0x8c409895b0fc6 0x2b63d1805f9076)) (q (w 0x8e10a80230f45 0x2be11e84f91421 0x1fd2088c2af11b5 0x4760c98b490c3e) (w 0x6ce00c8a830f45 0x79c01941c385c2 0xf6c50d421783ca 0x2012114c95b0476))) (q (q (w 0x9f43dd883b1536 0x1f8c11485291066 0x1e8c130801912b6 0xaae4fc87f48453) (w 0x20e417280731009 0x20ec00c84f309f2 0x1eec06d893880e7 0x18342fa8a83058e)) (q (w 0x47411d42bd8032 0x129400c84a90956 0x20e208ec64b0242 0xaf416b82e504e2) (w 0x8a40ec883b023a 0x20b429488330dae 0xb8a090c7e30a5a 0x8444e582bd8a1e)))) (q (q (q (w 0x1d5c53d834f12da 0x47441d42bf832a 0x6cc41d411d8c1a 0xafc3dd82df023a) (w 0x48412c80510c3a 0x1b5c114895b1042 0x14b441685291066 0x252c5f6411d8fc6)) (q (w 0x236c18c82af14a2 0x14410d88511076 0x79c32b87bb04b2 0x8a400c895b002e) (w 0x4863f1852d105a 0x22407e823b0555 0x764028825d0c3a 0x36c2f6889f058e))) (q (q (w 0x19ec0d686030c16 0x644ad833305be 0x1bdc36b8229094a 0x6ce0908789023a) (w 0x96410a809900bd 0x1bdc114801912b6 0xaae0908789023a 0x1cc110899b17d9)) (q (w 0x1eec15581e1005e 0x8a44ad811d0366 0x20b429488330dae 0x4843c487e30a5a) (w 0x1cc58d8afe80e7 0x11a039c22912b6 0x192c4ec803f0b86 0x12ac2fb88b101d2))))) (q (q (q (q (w 0xc7c0e08a6500c2 0x20ec37b880507ce 0x764359823b0262 0x85412c85e91476) (w 0x1e24039811700be 0x91c3e787490242 0x1b5c114801912b6 0x14b441685291066)) (q (w 0x2b201fc7a30fc6 0x1e8a023c25b042a 0x201424388630256 0x1c6400c87e31076) (w 0x4ac402403f807e 0x64023895a80c3 0x110c1da84b8808f 0x20e428b82e11316))) (q (q (w 0x9543c485450a86 0x13c413284e913e2 0x1eec00c882114aa 0x1fd401f881304fa) (w 0x65c017407392b6 0x2cec51e8719015b 0x10ec06380db0836 0x204c00c8821087e)) (q (w 0x276c41c411d807e 0x262423386d707c6 0x180c422811d0886 0x20ec3d187e3150a) (w 0x204c00c88210a1a 0x1eec1308073007e 0x1fd413f86b304fa 0x119c62f407392b6)))) (q (q (q (w 0x204c16b840b1072 0xae462f411d807e 0x28b2090c46711aa 0x256c46d80db020a) (w 0x211415783010032 0x6408e833d0c06 0x1dc5a641b38f76 0xf9c09180ce8383)) (q (w 0x20ec00c86f7065a 0x28f2067c7a3100a 0x1c640678197154e 0x1e8c09081b30382) (w 0xcf4302883b100a 0x1cc1bb87e3023a 0x9fc3dd8bed0d66 0x208413e827904e6))) (q (q (w 0xfc409801912b6 0x216a039c2610fea 0x1cc5cb40cf841a 0x20841d0898880e7) (w 0x1fd401f881300e6 0x4740e087188243 0xbc40287bb032e 0x20ec00c87a3016a)) (q (w 0x12e41f786b30fc6 0x20843fa8a3d0242 0x1eea05ac03f1026 0x1a3c4cd860d0386) (w 0x1464290864717da 0x79c27385170f12 0x11c12c83991746 0x48c18f84bf0046)))))) (q (q (q (q (q (w 0x1bdc21d87a3005e 0xda441c8aa70836 0xaec53e880514e6 0x6441080b50d06) (w 0x1fd44ad803f1026 0x1ce5cb883b00e6 0x204a05acba307e1 0x45c0b1803f015a)) (q (w 0x1e8c00c821500be 0x21041f1872e815b 0x58461e80bf154e 0x174457381310a1a) (w 0x10a44108089011a 0x1c640cb8b81172e 0x1e243d1880510ee 0xfc40980730032))) (q (q (w 0x2b412f40bf92b6 0xb1c38c81d9017e 0x180c42285ed10ee 0x1b5c07682df0672) (w 0x643c4832d100a 0xc443d1807312b6 0x2c844c740ad8f76 0x79c64b84fb0656)) (q (w 0x2b65cb895b015a 0xd3c57582bd0ec9 0x2cac0d1832717da 0xfc40980730852) (w 0x2e5c4ad80ad04fa 0x266a090c331023b 0x2d42a641b3805e 0x14844b582590a92)))) (q (q (q (w 0x4740d981210436 0x2e5c4ad80ad04fa 0xf8c1118516815b 0x2d62a4854d09c6) (w 0x181434383e70b1d 0x2d428c8b5d0672 0x96412d81e70f12 0x1e8c41d831f0032)) (q (w 0xbc1a687bb0dee 0x2b401f8813172e 0x264011402f92b6 0x204c00c883b005e) (w 0xbe37b87a3007e 0xf9c0918a9700bd 0x16fc343883b100a 0x1acc484833b0c0a))) (q (q (w 0x98413e827f0f76 0x256c12386f7005e 0x1e8c5cb85330032 0x1241d485e0805f) (w 0x22c419f847d0456 0x52a04cca850c06 0x1204535836300d6 0x17c3a98b810132)) (q (w 0x204c4108533048e 0x211413f8273007e 0x9f43dd8a850c06 0x17e00c826112b6) (w 0x174412b80fb017d 0x4ac38c816302c2 0x180c422805f022e 0x98413e87bb150a))))) (q (q (q (q (w 0x2b43d180730032 0x256c5cb883b005e 0x229c553405f900a 0x2d412c40bf8576) (w 0x45c10d8521008e 0x108c1f7814517c2 0x29ac25e84bb06c6 0x2e5c4ad8821017e)) (q (w 0xbc056803f1026 0x211c542404780be 0x1e8c00c883b100a 0x1c6407381a30f76) (w 0x1b5c0398047032e 0x17e01f8813005e 0x8c5048b9104b1 0x65c38c86d70032))) (q (q (w 0x17c130883b0632 0x68c3dd87a312b6 0xfc409802f008e 0x11c0cb871900c2) (w 0xfc40987a3005e 0x13c53c40198ede 0x4dc58781aa8047 0x13ec15b8b750282)) (q (w 0x2edc46d81e70f6a 0x12c041801715be 0x2b741398b06805f 0x1a1c0ff86e7005e) (w 0x5642e388b711e6 0x643df87af0256 0x2b7c39687050f56 0x2edc57580db0f1e)))) (q (q (q (w 0x8c0f3825900de 0x8e00b88db11fe 0x23c017c27f160d 0x8c00480fb0f56) (w 0x5c0f388ff04b2 0x2c5c385402391b6 0x8e011821f03ce 0x55a017c02f0d41)) (q (w 0x9fc1e686a102e6 0x173431487b90862 0x15ec33f86750a52 0x2f043d587bd08a2) (w 0x1c1436287ad09e6 0x2c1457784ef09e2 0x2c6c0138101003e 0x2edc06d82d70046))) (q (q (w 0x8e0f3801711b6 0x29b4396870b1279 0x2baa013c01703ce 0x2d2c183894b0a2a) (w 0x8c0f38017053e 0x29b45ba8026807f 0x15c40f3814d007e 0xe1c2a58b06804f)) (q (w 0x1eac28788fd06f6 0x252c0ee821115d6 0x27bc55d82af060e 0x9c3828a6f1116) (w 0x5c01181e70ae2 0x96417b88e4804f 0x2d2c17c8add0436 0x8c0f387b5053e))))))) (q (q (q (q (q (q (w 0xfe00b80270f7a 0xfc1518b4511c9 0x8c0f380270f7a 0x9e00b8759002e) (w 0xa8459980cd0879 0x7441398b4b0546 0x14c2a18516807f 0xb2c14f81c90522)) (q (w 0x1ed431e8af5007e 0x2db401181e7002e 0x157c5e8403f91fe 0x5cc3de87bf02ae) (w 0x20c3628b450d42 0x1c1406d89ef0522 0xabc5708a6d16e6 0x79c3da82cb053e))) (q (q (w 0x5c00c80230526 0x9cc472404780de 0x23fc01f84c3008e 0x29b201fcb6d002e) (w 0x87c119829f010a 0x5c3da8b6d007e 0x252a01fc02303ce 0xabc10d82cb0a2a)) (q (w 0x9c01f865704b2 0x1d640f387b50046 0x16043644023802e 0xfe36889a1004f) (w 0x9f436283190d85 0x153436485310002 0x19dc34385890a32 0x110c04a84f30aea)))) (q (q (q (w 0x118401f86d11312 0x2934362403f804e 0x1b0c54280478a62 0x157c2ba867f0c1a) (w 0x28f40b480190db6 0x1b2423386d90886 0x1534130809509e6 0x11844d089890a3e)) (q (w 0xfc2ff404f8da2 0x157c2ba86770d0e 0x13c24086db0032 0x2624221809509e6) (w 0x160423386d90da2 0x239c369403f8d92 0x1b140ce86ba809f 0x18342e689c51676))) (q (q (w 0x106c063405382d2 0x11a02fc4b90876 0x153c023c261115e 0x1ce29886be80c3) (w 0x1b0a023c169008d 0x195c041c6c10a46 0x442a857705ae 0x14642c485310d16)) (q (w 0x18427980470a9a 0x6453e86d90abe 0xddc55386b90d9a 0x12fc240816900be) (w 0x1b2436d86d10972 0x20a02fc03f009e 0x1e02030c6db002e 0x1b145ab82d70cae))))) (q (q (q (q (w 0x123c0b4855f00c2 0x1b2436c8019008e 0x1b2403986db009e 0x1861498bb6808f) (w 0x70416b87811376 0x14c400086c30256 0x65c36286bb00ee 0x12d402386b90c66)) (q (w 0xfc02786c902d2 0x1b6c02f83ef0d26 0x14140c289d4808f 0x1a3c36085cd0046) (w 0x1ce06d84050a46 0x1b0a041c31f0d85 0x1ae421e853100e6 0x11c51e84990836))) (q (q (w 0xfc02786c90db2 0xfbc34986d11342 0x11e36d801900be 0x123c029808318d1) (w 0x1aec0e086c280a7 0x1ae431981970d8a 0xfbc34986c900a6 0x12ec0b486db00be)) (q (w 0x15744e180db007e 0x285453e8b3f05ae 0x13c368804718be 0x11e01386cd007e) (w 0x14e18c86611505 0xdc202fc4090211 0x169c4a44073876e 0x1afa041c2990bea)))) (q (q (q (w 0x9fc0134085988e 0x59406186bd1636 0x2145c08c0b0112 0x4cc09881b8810b) (w 0x2b609886bc812b 0x31e241848511bd 0xa7419980850ea9 0x2160b482eb0d9e)) (q (w 0xa6455582490611 0x47655e869c8213 0x48636a80ed0f0d 0xffc3668451100d) (w 0x27ca09bc4310866 0x11a0a5c2a70a26 0x5c4a0418581ca 0x6ce58c83468357))) (q (q (w 0x54a0e0c0170609 0x4d460241c38bb2 0xfbc4ff41c98fda 0x6145ec41dd8516) (w 0x119c4388150830b 0x148c3de420d8886 0x8a601189168447 0x1e4a11dca090d91)) (q (w 0x14c43f387d7049a 0x95604286c48493 0x1ee2132c443085d 0x12cc37542919202) (w 0x1f9c36487790f26 0x296c34b429d8e12 0x62c0bc86ba853f 0x14943644179853e)))))) (q (q (q (q (q (w 0x4ac18c830a853f 0xa6416c85008543 0xf1c4e642a383f6 0x11343a38157079a) (w 0x9cc5cc42a781ce 0xf744558b3a8557 0x25ec1788ae48577 0xafe1fc871a857b)) (q (w 0x1e82112c2250675 0x9f413842c790f2 0xb6604689e884e3 0x205a175c1951701) (w 0xb84285430198ea 0x12bc2af8018860b 0xc1e3de87b10d8a 0x13ac018803d1495))) (q (q (w 0x98412b8097005a 0xc1c27c8a771112 0x188c49683cf0d8a 0x192c32087b90b62) (w 0x1ec425483dd0a52 0x1ed43d5872b0f66 0x1a840b080dd00de 0x11041b581670112)) (q (w 0x6414c843d0886 0x88c373402d8f1e 0x64016819708ce 0x5843c787bf087a) (w 0xc65988662805b 0x1ef450a843513e1 0x156c2c9855d0986 0x14a449687b90ab2)))) (q (q (q (w 0x1ec41ee84ab0c82 0xa6401886e7032e 0x1a8401683fb0032 0x59c0b0808901ba) (w 0xb63d5878f0f7e 0x227c4e183410f61 0x148c22185fd0f7a 0x1b9c14c843d0cc6)) (q (w 0xb409880190196 0xe5c3c787bf0f5e 0x33c04f8036805b 0x97401584ef072a) (w 0x7a41bc86e102ca 0xe5c016872d15be 0x1ee450c8c128057 0x1ef429482d70d0a))) (q (q (w 0x198c29188ed0bee 0x1ebc37380dd063e 0x59408b81330f56 0x1e3c14c808b11d2) (w 0x1b9c33187ae805b 0x1eaa01bc78f0f7e 0x1ebc06e84ab07ba 0x5740cb86a10f62)) (q (w 0x1b9a01bc7bf006e 0x175c5c081171646 0x17bc44f88b7006e 0xb406d82c90be6) (w 0x7643c787bf0532 0xae00c802b1116 0xe001808b0ba5 0x11a016c02b122d))))) (q (q (q (q (w 0x29ec373897f02fe 0x5940448adf0d42 0xbc3d5403782d2 0xa2436286e702fe) (w 0xdc1cb8b810bae 0x1d52016c02d02d2 0xa6400c402f808e 0xa2408b8261055a)) (q (w 0x16d416f863f1816 0x5a4270802f0302 0x3a017c10301fa 0x2e04540818b12ce) (w 0x5a407e8103005e 0xde0c586bc805f 0x22c0b48a7b15fa 0x16d4023403d811a))) (q (q (w 0x594044803d12fe 0x192a017c169005e 0x231c25482610e6a 0x27e2af8942807b) (w 0x33e30185ed177d 0x52206ec1e70e15 0xb5c5cd40d781ae 0x2160c780848447)) (q (w 0x26d212bc5090fed 0x2c4436042ad93ea 0xc9654f8774860f 0x157c2ff84970b15) (w 0xcb61dd81468657 0x1dd4645865b17e1 0xcfe0bb818f0e02 0x78413b808904b9)))) (q (q (q (w 0x1c040b586c084ef 0xd1e54e877e82d7 0x60c3bf81690fdd 0x1b8a1bbc6e30d82) (w 0x5450f4347868e 0xfbc34a4379868e 0xd1c1bb84a31452 0xc1c3bc816906f2)) (q (w 0xc94371816b0dc6 0xfa408a416b8dc6 0x1e0c25d84bf154e 0x540b58169060f) (w 0x168c243877c864b 0x1e2c18882d70032 0x2d4419f8941069e 0x63c0c687750d3a))) (q (q (w 0x1e340b483250efe 0x1d5a19fc6c102d6 0x5dc3ba8701064e 0xcfc360816b031e) (w 0x1c0418d869c868f 0x266c3ba81750316 0x1e0c1a3877f002a 0xcfc360816b02d2)) (q (w 0x1dfc00a831a868f 0x62c0c787010d3a 0x1b040b5878302ea 0x1a7450585b68637) (w 0x1dd4192877f031a 0x1b040b583470636 0x306a0b5c33f039a 0x1e0c00a81cd8342)))))))) (q (q (q (q (q (q (w 0xc960b585f88637 0xc1e00a8197060d 0x317c16b8a830f19 0xc943c6433f82d6) (w 0x1df2192c775067e 0xc94301884510f6 0x5ac58786330ee6 0xc6c08e829b002a)) (q (w 0x14a43c383070e02 0x1dca19fc7830ef2 0xa6c00a8633064a 0x2642192c5290f0e) (w 0xc9453e877d1526 0x16459d88450c06 0x1e0c360833f02a2 0x1a7414d801502d6))) (q (q (w 0x14a43c3831b023a 0x16618387010ef2 0x9cc000411d8032 0xc6e5eb867a860f) (w 0x15da192c123100d 0x1be219fc2e1144a 0x76c1614325864a 0x5c438741db858a)) (q (w 0x23ec3cc401d803a 0xd1e1f6800082e3 0x29ec0ae85090e59 0x594498873e86ef) (w 0x2ba21bcc16913d2 0x3f44e943859702 0xe560c787e8870f 0x9541ca8b7b0f61)))) (q (q (q (w 0x1bbc0bf86cc872b 0x83c10943978d52 0x17342cf420f8146 0xe6613f874a8427) (w 0x2c021acc7c106b1 0x1e6434f86c30abe 0x1e943d386e50f26 0xed62af860e8743)) (q (w 0x233c3208a1312d1 0x17921eac6371162 0xf5423c83c30792 0x16a443043d587fe) (w 0xf6624383d487af 0xf6e3d088f70de9 0x27ea1f3cbd714c1 0x110c00a88710532))) (q (q (w 0x2340f4825e87db 0xfe641786ea87e3 0x24da204c8730fb1 0x9cc62f8a150572) (w 0x814036427384f2 0x97411b836f0152 0xffc2b2406d810e 0x8164db88148153)) (q (w 0x29fa15cc2e10671 0x1b2205c935129e 0x21c068825b012a 0x1b613d808904ee) (w 0x103616989850f7d 0x2f7420ac52d0fb9 0x108e0ea81cf03a6 0x2072214cae90fb9))))) (q (q (q (q (w 0xc6441444319362 0x2da41f7828c8867 0x134c0e981cf0a8e 0x14ac40e428d89aa) (w 0x108c31e8001051a 0x295a146c4d309a2 0x1e7400c84330256 0x249421b44238ffe)) (q (w 0x74c0e781d505ae 0x73c56e8423086b 0xa343c181d303aa 0x105427588188847) (w 0x76421bc4d309a2 0xbc56e44238846 0x7b43c181d303aa 0x134426984151032))) (q (q (w 0x108c38981cf051a 0x232c15c441597b6 0x643ce84331556 0x75456e84350f06) (w 0x764339882503a6 0x10540e7828d086e 0xfcc13f8ae8839f 0xd842a38b690fba)) (q (w 0x73c26a84d306ca 0xb84225853a839f 0x756083890683a7 0x10a45e981cf0861) (w 0x1db20e7c7dd17aa 0x20f2146c84f0256 0xb4c3c743618506 0x2c243814365881a)))) (q (q (q (w 0x10563068a82881b 0xd8216dc1cf05b5 0xd862bb857b0abe 0x108e108851f1395) (w 0xda2214c1a3134d 0x73c4c44369839e 0x10ce0e789a08863 0x1a006c1cf0019)) (q (w 0x73c53e4007839e 0x10de0e78a76886b 0x1962222c1cf1479 0x73c1654449839e) (w 0x11460e78b188597 0x2b5222dc1cf1659 0x73c5674463839e 0x12160e78c388907))) (q (q (w 0x2e7224bc1cf178d 0x73c55344a3839e 0x12ce0e78972895f 0x2ce2005c1cf0015) (w 0x73c1ce44b5839e 0x13460e78b52873b 0x53a119c1cf0465 0x73c1fb414f839e)) (q (w 0xfae0e783ea87ef 0x144a17bc1cf05ed 0x73c49b44d3839e 0x138e0e7884089ab) (w 0x11aa236c1cf08d9 0x73c587446b839e 0x2fe0e780be89cf 0x16820d9c1cf0365)))))) (q (q (q (q (q (w 0x73c0e644e9839e 0x73e0e78272839b 0x2aba139c0ed147d 0x1b1a275c35506ae) (w 0x5dc363444d889a 0x13c613f89fe89df 0x1f120d0c3ef0342 0x1dc0b98791158a)) (q (w 0xd4c36381a10d46 0x3843e241a186aa 0x68437487d30d8e 0x2a0c3c840e186aa) (w 0x19d44a186c68343 0x13d62af84eb125a 0x9f41388b8d0969 0x2a0c1518a8484e3))) (q (q (w 0x169c13887a90632 0x156c3e8866d0c1a 0xd5c00c829909ea 0x1e4412383550f92) (w 0x13d63e980e10f8e 0x13ee1aa835712c9 0x3843e384ef09e9 0x14c43e040e18f82)) (q (w 0xd541a988bc89df 0x1406277875a89eb 0x110c43240e181c2 0x1f1c0cb84450976) (w 0x11e43748481090e 0x18e43e987c50cc6 0x19b433585a70c5e 0xd541a9829909f6)))) (q (q (q (w 0x1e4407087070032 0x9f419e87a881c3 0xf44279854f04c2 0x190433a84ad0af6) (w 0x10b431886290c1a 0x11e61aa83510896 0x1f04070852d0f95 0x13ee29687c081c3)) (q (w 0x14a43e045058f96 0x48c4e886e88a17 0x13d423f8707022e 0x1f3223fc35506a6) (w 0x10b2070c0e10a16 0x9e412e442d889a 0x1136376805284f3 0x18044c380290ee1))) (q (q (w 0x414099813114da 0x1e42014c0e10eee 0x18943e982d7082a 0x1f2c3ad83cf177a) (w 0x1f04296853107ba 0x1bc0b481930d46 0x414014888102c2 0x5c3d4835306a2)) (q (w 0x11e2014c0e10eee 0x29b43e88aed02d2 0x2aec5e086fd05ae 0x79c4cc82ab1116) (w 0x14c43e687cb0eb6 0x3843bb85290a5a 0xa41a9c7c10f86 0x236c28040298f8e))))) (q (q (q (q (w 0xd4c0708777020a 0xd4e27d87cb0f8e 0xd541a8842d0f85 0x1f4c16b81a086a3) (w 0x14c43ad8a270343 0x1ea41a881050f82 0x14140708777002e 0x19b4335860d0c5e)) (q (w 0x6241a982930ab6 0xd541ab80290dd2 0x3843bb80170f52 0x1a8a014c7c70032) (w 0x195c06d827f1676 0xa4383817d144e 0x3843bb80170f52 0x1f340d085050f8e))) (q (q (w 0xa4383817d0a52 0x3843bb80170f52 0x1f04277875b0f8e 0x156c336860d0b9a) (w 0x641aa83570526 0xcf42cb81568313 0x24420d0c60d0b9a 0x14447f826100de)) (q (w 0x2c1407f8601043e 0xb5c0d0863106a2 0x62446d8bb701b6 0x1ea4014870702fa) (w 0x1ddc0f387c7002e 0x1414277875b01c2 0x18040cb8aec8053 0x1c1c045808d0dd2)))) (q (w 0xd5427a847f15c6 0x140401480e10eee 0x64275866b0c72 0x1ddc28081e70f8a) (w 0x14143c887d301c2 0x298fa2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,1035927981598695563),(3,98967590600839),(5,810744151738220686),(6,98967590600851),(7,657604719695413264),(10,14564114486),(11,1581239),(12,114),(14,123155906789409),(16,8486322025807343861928),(17,127005874454574),(19,1966104),(20,2031683),(21,571993284996987914976263331872),(22,7932964739041500594231),(23,64986847142227972935049249),(24,37782326473739374294351901),(25,1035928528602734689),(27,5387070839943407607825),(28,16644882552),(29,42884644724759),(30,29079742750146929419105613692732178458),(31,123709622509592),(35,15101255704),(39,1884184),(40,96768768655499),(41,7708108006276379231926934898696224),(43,85222285762590),(44,1013409982253522998),(45,105563720106017),(46,12618117929805699014681),(47,7969961830322858606738),(48,1040432681274695731),(49,105562780213279),(50,86871888756769),(54,69822587314175193117843601),(56,309514329630174497402702397472),(57,1121528263443357840),(58,1414224295265525810),(60,1753174),(63,1080950779504091151),(65,1072109273214080734491128037431),(66,123151812403233),(67,1040428282691068039),(74,770202957992124550),(76,170159794518617228824233075964402372706330),(77,100061598179351),(79,113643639274792353150722073),(80,1117015867252219962),(84,103367400765086945107173401),(85,8597178146578054250641),(86,5866771765802547855384),(87,9187564043226314358957),(88,86871888060443),(90,596758434082319724361089867919),(92,5050916748228279694518374927654944),(93,2028471242300489109506482273075206),(95,8892344074952009580701),(96,7932924198398517723281),(98,12987052816778924843040),(99,117269494288334069109948482),(103,11843327641718031310870),(104,96768768483467),(105,126034796605192810220724249),(107,66497856869814173953056908),(108,544757697290793402271590924428),(110,1040449173949112491),(112,548919),(113,14362001441),(119,117570471175457090184601610),(120,1117019166458257497),(122,2535600816706162261670368614023197),(124,118477903405421912725274630),(132,6369444173129812637842476311650351),(133,136343804395577),(134,8301998709603099066502),(136,8523229028602338467990),(138,16107618358),(142,123707273224246),(143,10603839515),(144,1080963973643952151),(146,123615100291544634567647238),(147,114859759342597481028821024),(150,122407096840672632358789126),(155,12618689902352678830102),(157,1080969471202172961),(161,309521584070549423609117614102),(163,66498742218955219549765772),(165,9187564037728085139656),(167,98967590600871),(168,14362787926),(174,87421711687819),(181,12214255649),(182,123158188507169),(183,8855148809891133005857),(184,123154966462497),(188,86871082803233),(194,123698749366295),(195,1059731987518848873676346228762),(208,1072108970650359255324858507286),(210,517286689366230118061172669833153459150879),(212,8486322025807343886504),(213,1116998823077904544),(214,67706930236360894685855894),(216,30225064158939170161885194),(217,68009899565536048059654284),(219,91819019944070),(220,94018043199622),(221,828762946549137542),(222,124804368777350),(224,1116998822272434332),(225,3914940843157395123115444261830678),(226,74962256293718157952106630),(227,95117554827398),(228,8301904115319025287306),(230,123709554925713),(231,9187564043225642967215),(233,36574175444400187866800160),(234,118209782341767),(235,23757373539),(237,767611684168065468537604784168),(238,1085491218207735953),(239,792729753027223687),(245,1288055334098952214),(246,8560329705972183711912),(247,9150593985088197378198),(248,1035927981128999046),(254,277330306866150144393750085666),(255,940939013525403965817992208413),(256,86871284777103),(258,136354475212893),(259,9150449851754554531870),(262,846826250805483333048840445974),(263,477898054135939990069863104652),(265,1950141653927059482),(267,824254950284402785),(268,8892118868581690892434),(270,103371643597287042329468950),(272,1085495066498539680),(273,1085473624812920889),(274,11806208974138261200928),(276,105565397712942),(281,98967926169768),(283,6457139636504540332166),(284,1116998272918437945),(285,2877984842463509209114),(286,1121528813870252205),(289,1080925489058799639),(290,85763987578907),(292,35737282281503),(294,37782289463144991374442527),(298,123158187483160),(299,554662123266328911722218397792),(306,1540350375411466262),(310,2271877479334687806636249575604240),(312,1121528813870129327),(313,11437526309087280939033),(315,1040427732532715665),(316,1085463728806477966),(320,123158188392481),(321,1008923972597653593),(323,2535585955985303143781221217329166),(324,96768768565387),(326,27506087995559712257204246),(327,824246153520504977),(328,10552618579636152827991),(330,85771571175457),(333,15436529718),(334,819742004069949518),(335,36574286205931623916617783),(336,94905288935630121780789279),(337,52174531559270023069093006316749070382),(338,1085468127255675049),(339,29319661214943689786515481),(341,132502896615590),(342,299616249482075199291347124249),(344,136355548954703),(345,96718677800160054364004384),(348,11806461178467179749408),(349,29319845682366284872990737),(350,74957865365070394144784416),(351,1116979575516766238),(355,1080969474155085885),(357,98968060395688),(358,15436316700),(360,74961333740315296645193758),(361,10469515325),(362,4685689757393953241241532473016346),(364,968380034502090887),(365,123709487816849),(366,123617129618052973334986786),(369,8892371099301103132841),(373,869290946021531787),(375,14429577351),(376,6510321742),(378,136904768463029),(379,1085466478256726191),(383,616567892931486949886678958248),(384,136354475245657),(386,309521584070553915114050027549),(387,132503030833198),(397,2332638054761113460441623981957146),(402,1116978477548396571),(405,4237311749011185027091816076414821594164592668),(406,544757698065669245007679430810),(407,824246153520488583),(415,36574286156377732552253472),(416,12987070831177367224352),(417,116010759012502),(419,1085494517279367214),(428,19109721485375914416294164928947044384),(429,14499591248083033849922),(430,15034196169),(431,36574286124867380379582496),(432,931005871208527255603281461304),(434,12886179901),(435,1288115257482666006),(436,14228750536),(439,53198934889708114599313542),(440,1121528262638010512),(442,1121515068766822581),(443,64986847074673984699244608),(444,4543792123771404407108408192352289),(447,7084369466306188484638),(450,720663362090917967),(451,8265109706363072757856),(452,1117025214175502509),(453,1049465171511795922),(454,1121528813870252208),(455,16711819465),(456,12987210468604741615648),(457,7708172398804647232075067671666717),(458,123158188490785),(459,85771571380257),(460,9187564043224904753297),(462,9187564034978970435768),(464,74961665660092745135898679),(465,2957667),(466,72846303919362302492926121),(467,13909362977973501091862),(470,111834013960417611940257874),(474,37783396492984790827851801),(478,1085495068377850032),(479,105563720744993),(480,1080925487314198557),(490,309519770017741720812610314319),(491,2535600816705977789725482202652727),(492,37783175050993312446734415),(493,594258371096455074197872984096),(495,131956428898385),(496,12987016787981905428497),(499,2332638054761113455934175862538257),(501,1121520013012082833),(502,537320987417808517285672173590),(504,1040427732599824519),(507,1085495068377948360),(508,16107405340),(512,9187564032779745624237),(514,114852565094406981922807837),(515,869290946961080477),(516,123159664336974),(517,1121528813870399702),(518,86867928629281),(519,11585266932801019166770),(520,37783211994006760236449824),(523,9187523502581048852648),(524,1035946121862725766),(527,8276094665860160089353458796740640),(528,1080981565830078553),(529,1085480223091663017),(532,1013428677173059741),(533,3579439765654531617179110517549393493321203744),(536,123709622509772),(537,132506252378321),(538,1121528813870358744),(539,136903762043084),(540,117654254460986),(546,1085491220020125856),(547,122408203798455938494070850),(548,1121528813937500377),(550,517287690242628605853346771535619414253600),(551,37781108803955435071840278),(552,123709286916241),(557,1085491220020134100),(561,810744701695393960),(565,1121528813467697312),(566,9187491979582747443345),(568,1035913683047768091),(569,824246703410520199),(570,101167352111273),(577,869293696008708238),(578,1121520016233332893),(584,123315045737123898500644930),(587,98967590625448),(590,1121528811319795872),(591,1085473624679514269),(592,12987016787981636993041),(593,1013431426757615773),(595,12987070831177367224400),(599,123709890822301),(600,12765583798203610259485),(601,1085466477988216974),(602,9187347845152077373612),(603,64475265903537215234865257122017591328),(610,1121523862846480534),(611,1884387),(613,30225064172451068555624458),(616,1013428127618662560),(617,1121528813870358728),(618,9187564043223227007144),(619,869298093920878737),(624,85766269517857),(625,1013424278790725789),(627,1040455223813529757),(628,9187564039927443488925),(630,299616551934913580619228512281),(632,8892344067805116891281),(635,13282160193960348811304),(639,136904701386921),(640,1425475),(641,1116979573369020446),(642,1884227),(643,1013431425616298014),(644,968361891486376071),(645,925763),(654,1639371844329504812),(657,37783396492986988307603485),(658,36574286205931623916429337),(666,37783396492999085485949016),(667,708156714351824009264122552334),(669,36574175444400737622622240),(670,9150449852303505703046),(671,37783101264017565484982304),(681,136904768725208),(689,86871887831067),(693,66526426882126),(694,616566985868164852638690050230),(695,16443408564),(705,12986944727088460570656),(712,14351864145614343323654),(713,13651153631026661179442),(714,14499438098204019736582),(716,27808651527870649867649046),(717,14942159955973048975366),(718,15089733908562725388294),(721,309521584070576447955929595929),(722,3514655),(723,3547451),(725,1035946125889290383),(727,3481873),(729,3219733),(732,1080943082922844193),(733,3449113),(734,864776895597092923),(735,3416349),(736,3514653),(738,44131105699797613446176793),(741,33853944717761840547381292),(742,3547423),(743,14499591230488700059682),(746,10884029392041627942946),(747,788217906391629963),(748,710635919714376543991970873366),(753,1425511),(755,5050916748228279694518374927663136),(756,1085463728873529489),(757,13652184952592550117426),(758,3383607),(760,16926990841650492131688462),(762,3547447),(763,3383611),(767,14020088512500852293692),(774,3547457),(777,50478224155869445255217178),(778,33853944681719847509622818),(779,8486371564852415193233),(780,15052993570294320398402),(781,1008911880251097121),(785,3383631),(787,1080944184179867760),(788,3383639),(790,284755528881373903497283764246),(791,3514711),(793,1013430876934512797),(794,10551893412126692425745),(796,3514715),(798,1044962122311065775),(804,1116972981198831736),(806,616564265231213465769741877280),(807,1884284),(811,1040432681274704047),(814,1819515829424324652),(817,11585118278274758623261),(818,103916265373852),(819,3416435),(820,299616249518986732075724759071),(824,702628070175957020),(828,3121529),(829,11806208973589243494429),(835,3416445),(836,1085463728604979342),(840,105559156531255),(844,1950089428668399638),(845,100059182260251),(851,126456051654710),(854,13873068553797800722522),(869,12986944724889504055321),(879,869290946961080462),(895,11678236702),(901,1040449173949079718),(906,1035951070201561121),(911,1589806406348177440),(912,8486367051903113371681),(914,117659959222411),(916,1013430876934512799),(918,864771402066083904),(921,80273610948686),(923,12765664862997775466522),(925,80273610948698),(927,1008886590141939808),(929,1292601819780579388),(933,1121528813870227632),(935,106115221422141),(942,16926990841650492131713038),(943,1080950782457413665),(944,74960522092585459152912544),(945,15033811040),(946,1085497268072095913),(947,12987052816778589241376),(948,13023964301730452537376),(949,309519768837001462063827255318),(957,284755528844462396549617623062),(960,136352328237113),(970,1884250),(987,85770228949019),(1002,12766110756199155523662),(1013,131956831862838),(1020,43221164334284717909336089),(1030,75264524610566624271114336),(1055,37783211921946417352228890),(1057,123159598211216),(1058,3383583),(1060,19647258430245742634549270),(1061,1884218),(1062,1117024664016519257),(1063,10551947470165694996502),(1065,1292568830941724704),(1066,3449209),(1067,3088705),(1068,1008859099196284955),(1070,34760233285634986286137366),(1071,36574286124865180886564896),(1072,916113412467674390415538610231),(1073,29319845736435318991872026),(1075,299616552599018869327990562838),(1076,13872496542762008059929),(1077,2892091),(1078,136354475982937),(1079,16107143247),(1080,12618090910408166268950),(1081,117654254461006),(1082,1080949679992873053),(1083,86441553801713007995387935),(1085,10551947470165694996494),(1086,1013406134097330321),(1088,968374535870169230),(1089,11437526296992653131814),(1090,1040428282691182727),(1091,11806479192865622130736),(1093,96218408804491),(1094,69521204589664903401562266),(1095,2629947),(1096,1445688469694595114),(1098,1085458779393343534),(1099,309521584070576447957808676896),(1100,1715924790516776992),(1101,968370137890807943),(1102,1044962122311000233),(1103,3514721),(1104,2892097),(1105,1445708812874547232),(1106,711647914283884559),(1107,1085491219751575712),(1108,3449143),(1110,309520072249192106574746091552),(1111,309521584070549411513952895005),(1112,3383643),(1113,29319845736440270149648410),(1114,2842939),(1115,3416379),(1116,1085494515534741673),(1117,12802603403636021887036),(1119,80273610948732),(1120,716158662817660986),(1121,4868323061665964218194920108851340),(1122,104576326557677776622018591),(1124,36574286084320138514333728),(1126,12654984380961251581974),(1128,1292580927314640918),(1129,11806461178465904492561),(1131,26296202859679909463449626),(1132,1035896640617848925),(1133,1040432131183337622),(1134,9187514500331140153544),(1135,14315123807345938333762),(1136,16107421726),(1137,12885827648),(1138,16107700288),(1139,843800),(1141,1085473625686343855),(1143,1121502422235340957),(1144,18136064257745605194104854),(1145,3416411),(1146,869292043183980590),(1147,29319808829438023770046493),(1148,1085494517078286505),(1151,1040432130981970062),(1153,15436333086),(1154,309512515282083774287235506198),(1155,100617059221639),(1157,1288116363168768032),(1158,12885426223),(1159,12886327360),(1160,19647110820264355939139598),(1161,10469908508),(1162,126456722743360),(1163,15436611648),(1164,116010826260627),(1165,1085495067303862445),(1166,972895731307430035),(1167,131956428505135),(1168,3752530530693246216296961308573718),(1169,9150598488137800417440),(1171,131951059656720),(1172,15033663581),(1173,131957301846188),(1174,3383667),(1175,7084382987553988771984),(1177,37783211921949166198521888),(1181,27808651527885493341773846),(1183,869295894897729693),(1185,13872496542762679066649),(1186,1116979576859156510),(1187,15436873824),(1190,136343804387383),(1191,9187564043226314383574),(1192,11585046203638290464813),(1193,123155906691105),(1194,1085473625417785500),(1195,819690870202114073),(1196,309521584070553912365539541018),(1198,85770296336442),(1199,96216797241383),(1200,66525688438839),(1201,1121520016703488160),(1203,7932888169051608719494),(1204,12618090910408166268998),(1207,11585073225236054728730),(1208,1966204),(1210,1035945570160394329),(1211,309521584070535900715876286496),(1212,1013416029702013078),(1213,16643956814),(1214,15975677573690355572768),(1216,1040455773099180175),(1217,1035946125889290374),(1222,1035951066443358295),(1224,284753715345052483775252078606),(1225,824246703410593939),(1226,13872496542762007986201),(1227,113643639274792352479641625),(1229,106115020226720),(1230,1855551773201891388),(1231,62871522186872349894213771),(1233,136904768684244),(1234,1121502421832769696),(1235,123709555318944),(1236,1117016417008984224),(1237,86871083008033),(1238,123709823721632),(1239,1013397337668722827),(1241,93469629595694),(1244,864791189852258327),(1246,1013430876196315281),(1247,127007620407462),(1248,1292566082363932698),(1249,1121520016703504534),(1250,11806479192865420607517),(1251,10470252679),(1252,1013410532143898771),(1253,1085497268139204777),(1255,132505110650929),(1259,66525688504377),(1260,12765709902292852490266),(1262,16926990841650492131721238),(1263,1013406134097363089),(1264,2332704912893443004169322554933273),(1265,1085494518957400233),(1266,12987052816778052313120),(1267,6369444191570174390306302847287351),(1268,968380033428209799),(1269,309517654397557380915957006361),(1273,1035949424827359432),(1275,968380033428332691),(1278,1080925487582421023),(1279,1085491219214500000),(1280,10551929453568162258970),(1281,1116978477213081647),(1282,72846045561347634715918478),(1283,136905372475561),(1286,13651113095329869389874),(1287,12765709898993713274909),(1288,1044962122311319761),(1290,1121530463808970968),(1291,96768164479022),(1294,1425521),(1297,9187514500331140169928),(1299,1040432681274695830),(1303,1121528814205984976),(1304,87971601760395),(1305,9187473962985214902432),(1307,284744042757759830836367278102),(1308,136904768422068),(1312,788210208669253766),(1313,968361341193633882),(1314,1966310),(1315,1085473625417687185),(1316,8855405529915917942896),(1318,132504104607790),(1319,11806461196059701379097),(1321,1414190210337841178),(1324,96722588789153246367678496),(1329,1013428676904624273),(1331,29319845686869884500394006),(1332,131948911779867),(1334,100616455241874),(1335,127005875232903),(1336,14430118089),(1338,1121523315238314134),(1341,968361891486474387),(1343,136905372664009),(1345,11806479192865622130720),(1346,11806479192865622065184),(1347,1966170),(1348,12765561280206010277917),(1349,12214255663),(1350,29319698112935438443741216),(1351,819721659145199670),(1352,8486326528305781686406),(1354,111829918476942290041921591),(1356,11437499272096353927190),(1357,309514329630138468605683433504),(1360,869290946491195534),(1361,14020088505352482938909),(1362,37781330205425513064038426),(1364,11806208973589042167833),(1365,11437499272096421175334),(1366,963870386285666455),(1368,15033311328),(1369,1085473624813813926),(1370,131947905630289),(1371,1445686270402904102),(1372,1044962122311065646),(1375,1121528813870399654),(1376,720663362090942603),(1377,9664602128),(1382,16107962464),(1385,788217906391597191),(1387,1589834447854518322),(1388,284755528881373903497283764250),(1389,7121294485151041167390),(1392,815247750492995727),(1393,37783396492986989851140125),(1394,36574286124867380446691360),(1395,1040455773099180166),(1396,1425487),(1397,101716571013289),(1398,824250002012627091),(1399,96218878623886),(1400,131951059804241),(1401,10469777501),(1402,1040455773166362759),(1403,37783396492986988307562525),(1404,136345952141401),(1405,69520060742900351029821599),(1406,788217355763310608),(1409,7932924197847889428614),(1413,52594139911488624389079174),(1414,12765664863547799822362),(1417,14832705692),(1418,123708548317340),(1419,64986515114354248252702858),(1421,96768768532615),(1422,96768432914478),(1424,1121528813870096557),(1425,309502843506551433487194472470),(1426,12987016787981905813536),(1427,1121528814205984944),(1428,1035913684591624253),(1433,131957033476281),(1434,123155906273310),(1435,136345952133198),(1437,10551893412126692392977),(1439,1121528813870317779),(1441,131955691233424),(1442,9187564043223428407462),(1443,284752808613717738307371589657),(1445,101167352152230),(1446,309512515282083774287235506190),(1451,37783211921949165929889821),(1452,79173159493713),(1453,1121515066753458342),(1457,14027415690),(1458,968375087236817043),(1459,972895731307700371),(1462,100617193644201),(1464,104576695600647841765384221),(1467,824246703410618515),(1470,100616455315591),(1472,788217906391654539),(1474,1884207),(1475,6752296548333794738314),(1476,12617964804669589348383),(1477,86871083065377),(1478,1121528813869990061),(1487,2398324455051618361358),(1488,124806650757288),(1491,131949516464240),(1492,1116978477884440669),(1494,9150404784419448447030),(1496,103367622207080622914215958),(1500,1080987070233444441),(1501,1040437628540108969),(1502,8523364137141049614495),(1503,11437499272096421175318),(1504,1121521114201645228),(1505,925720),(1506,98967590600728),(1508,98967590600782),(1509,828762948898177171),(1511,96722920871102612439957536),(1515,11843327642267988451354),(1519,85771571437601),(1523,117658347847703),(1524,1966138),(1525,810742502202146832),(1527,16644964472),(1529,614047579331285057166515626010),(1530,869295894897623185),(1531,1013416031379906705),(1532,94911671369464737698267180),(1533,15033172015),(1534,13282160193960348950568),(1535,1418650926796947470),(1538,1013416029702013070),(1541,788217906391629969),(1545,1121530463808970936),(1548,1884334),(1550,1841997539315113994),(1551,9664061456),(1552,1015855),(1553,1585403417940729888),(1557,18136064199188363872485390),(1560,117661771554950),(1562,14020088509750865256508),(1565,19647258443769736931442730),(1567,309519770017737215563647942678),(1568,1085491220019667089),(1569,1966127),(1570,1966254),(1573,1040432130646196270),(1574,113643491624268673533354039),(1576,1008927826593251472),(1577,1080949679992610877),(1578,1080949679992332315),(1579,86742604520875811462660118),(1580,206716307021912),(1581,85767141941275),(1583,1121528813870317752),(1586,136345952133178),(1587,111829881506892948957519927),(1594,136347764138073),(1599,475183),(1601,106114751537199),(1604,10469367836),(1605,1121502421430018193),(1606,8321753115),(1608,1080962878159519823),(1609,85768417165345),(1610,1080949679992872993),(1613,869298643206905946),(1614,1085473625686122641),(1617,284753715345052498618726211606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2396177 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e45a28bc11471 0x142c3e68abf0556 0x3843bb81e70052 0x552014c5050a02) (w 0x9e203dc07b0252 0x57439640e183c2 0x55207fc28f065e 0x15840fe417d90a6)) (q (w 0x1b6a0c4c57b0af2 0x3f445f427985da 0x8d424b432f8206 0x1b3416b87f886a3) (w 0xd4e10d893f04b6 0x12d41a484ff1935 0x2c4293880106a6 0xa640e18a690256))) (q (q (w 0x6a60e581a88163 0x1c121a9c9c102a5 0x5e436286a102e6 0xd4e095835286ab) (w 0x1c419e89570d85 0x1c61a0864b0c1a 0xd5e0c8871f07c1 0x24002828f1615)) (q (w 0x10c220ac0fb0262 0x26343f8442d937a 0xe3442189a288f3 0x3d624a80f488ff) (w 0x129a24bc52d0da5 0x2d2a253c9d90786 0x9ec3dc44eb9796 0x314c3a1815489df)))) (q (q (q (w 0x13d641b871702de 0x4f409383b10c29 0x16fc629874509ea 0x27140fd85c70d0e) (w 0x180c5e786f5106e 0xccc38b8155108a 0x180c5e784f5045a 0x1c5c1998155108a)) (q (w 0x8c42cd865c824f 0x2dc00883a90086 0x283c23e813d0b1e 0x22c42df868702a6) (w 0x123c3018605108a 0x236c00040118052 0x5565d38834816f 0xb7c07281750ed5))) (q (q (w 0x8b616b884883f7 0xcce5228c43016d 0x12aa067c0cf0cf5 0x18e444f84b10786) (w 0x1f821e1c96f0bfa 0x200c41b848707aa 0x302a210c4210fe6 0x108400c44b18326)) (q (w 0x1fcc1da88368843 0xedc19643b58daa 0x20d42428b4306e2 0x65c4c98787076a) (w 0xffc21088110262 0xcb600c87f31006 0xcb41b8c9df1889 0xcb609884211022))))) (q (q (q (q (w 0xdc4061887d1889 0x2ee464a83da86e3 0x1fcc1ff83711022 0xdc619688030032) (w 0xffc4088bb907b5 0x1ac40bf88030fe6 0x2421dac6f50daa 0xb1c0918a4505aa)) (q (w 0x3ec3dc81670f42 0x200c0048005002e 0x1bd436a86b102fe 0x33a048c32d06e2) (w 0x99425d40cf85be 0x27842f984810c5e 0x1ca2132c3ff177e 0x18e4106847b0902))) (q (q (w 0xc444b785fd0c5e 0xb5c172834b106a 0x33c3dc819d04ca 0x1e1c358817f0246) (w 0x1bd43d080cf87fe 0xcb41da80910242 0x1b5400c87f306e2 0x3b406740919006)) (q (w 0xccc3c340cf8582 0x30c06487a1019e 0x1bd41b883b50122 0x1b5440187f3065a) (w 0x6c418740918032 0x9a4133839f08ee 0x2aa419e83cf075a 0x18342d38623125a)))) (q (q (q (w 0xf7c256864b0c82 0x5c3dc881b1022 0x1ac400087a10fc2 0x1bd457b88368187) (w 0x30c4e18197106a 0x5a4221836b0c7a 0xb5c599806f0112 0x22044c9843d0882)) (q (w 0x32406687a1144e 0x291419980010526 0x6436a88031886 0xc6a061c09101fa) (w 0x1bd416382df0246 0x5a40ce81970f72 0x148c41b40c98f42 0x1bd406589c3106a))) (q (q (w 0x200c0648a7b02c2 0x1e8407e80190daa 0x32606187870122 0x45c066c3c10785) (w 0x58437a8875192a 0x3f400c880314f6 0x1e1c04887a10fc2 0x33e06488110186)) (q (w 0x1bd443a81230199 0x2a0a066c7a11006 0x20dc106c4871146 0x259c3dc83df05be) (w 0x33c0b480cd13ee 0x43d080c91022 0x200c00287e11886 0x1e1c04880190daa)))))) (q (q (q (q (q (w 0x27f438b40918186 0x1ac431a87e08187 0x24438b8a6905b6 0x2452481870b4a) (w 0x1c5c53480170f72 0xa42064c7a10122 0x1c5c53481870b4a 0x1ee43d083190122)) (q (w 0xc6406487f3002e 0x33e00b87b90f42 0xb9c30182250361 0x1b54422804905d2) (w 0x54c1a98849051a 0x1fcc1ff80cf01b6 0x93400c881b0192 0x24438b8a690632))) (q (q (w 0x200c00b87b90f42 0x5c3dc89fd106e 0x2a52024c0910e2e 0xa643d040c98cce) (w 0xb943f080770eba 0x33e0b98467106a 0x33c25d84e71489 0x1ac402487870032)) (q (w 0x33e04887170daa 0x614240893b0f41 0x1ac40b980490f0e 0xffc04887170daa) (w 0x200c00c80cf0fe6 0x264403b87e0844b 0x1fcc11284bb0886 0x200c3588173019e)))) (q (q (q (w 0x24438b86d50032 0x2445348716819f 0x1cdc1e587e0844b 0x1734479822502b2) (w 0x110c43886310c56 0x1e1c0488717030a 0x73440180190092 0xb6c3f941cd819e)) (q (w 0x28da067c0cf039a 0xb7c0e6c7a114d2 0x33c0b481a30f72 0x640248787030a) (w 0x12636a80910e2e 0x200c41b81ff0f41 0x1a1c47988b70dea 0x12462a81530b8e))) (q (q (w 0x1243af80910e2e 0x24438b81850122 0xb5c48c8982819f 0x440008a8305aa) (w 0x1d14002812700fe 0x2440b7871718aa 0x123c00b87b918a6 0x292437a8803106e)) (q (w 0x1e1c02487a10012 0x90c2cc4005819e 0x123c00287f307fe 0x315437a8803106e) (w 0x5c3dc816f0e2e 0x24402480cf0f0e 0xa422340058032 0x1fe014859a8093))))) (q (q (q (q (w 0x237a067c0290b39 0xa430c41278052 0x5be014835a82a7 0x1652112c0290b21) (w 0xa409242438052 0x99601485ca824b 0x3ba148c0290921 0xa409640ef8052)) (q (w 0xb1e014841e825b 0xcaa063c029018d 0x89425b40298052 0x91609c8244844b) (w 0xaea173c14d0ac5 0x5c07f417b82f6 0xaee274846a81ff 0x14f2153c177054d))) (q (q (w 0x2344500431b802e 0x1254499432b81ee 0xcce0f38b44865b 0x193a1adc13306c9) (w 0x15602a808b11fe 0x1efc1ad83e70d6d 0x14a441b88f504fe 0xa2400c82610fce)) (q (w 0x1bec3d38117048e 0x15602a878d0266 0x24c5ac81911519 0x13e40e7847e8323) (w 0x7e00f890686b7 0xdae0f2870b1095 0x201c36689971215 0xdc603c80db109e)))) (q (q (q (w 0x1aec38d89970e39 0x47a1b8c07906e2 0x2d6c5528443043a 0x2db4005890b0e16) (w 0x2114314885506e2 0x2bbc19e86030c0e 0x98403c836b042a 0x36c080810704ba)) (q (w 0x79400f825f120e 0xc644488a84843b 0xb3c149870b0c9e 0xdac10e82d7042a) (w 0x984483810704be 0x8a40f2801f04ba 0x8a2083c247002e 0x14a44fe421d802e))) (q (q (w 0x5c02d821d11c2 0x5c08383550d12 0x7c4838101048e 0xc2a00fc01903ca) (w 0x1ee2022c309008a 0x2f5c19d40c38186 0xb7c07281cc820f 0x294c2c741cd8daa)) (q (w 0x63436941e5863a 0x25843f242298d5e 0x1d94287889c859f 0x266c18182111776) (w 0x4369827d069e 0xc0a185c5310a5a 0xd3c4cd854f0422 0x2345c5433b84fa))))))) (q (q (q (q (q (q (w 0x22435241df83be 0x127c4cd8bea86d7 0x8a435881e104fa 0x2f7c352852d0a52) (w 0x63425281690502 0x21c04a816286e3 0x22412d899b122e 0x4ec13b84b2875b)) (q (w 0x14a4044818f122e 0x784523882a8277 0x86c23141e18406 0x96c1d6813b03c2) (w 0xdc4044818f02d2 0x13ba09dc5290a5a 0x1b40b141e184fe 0x78409d86e70de6))) (q (q (w 0x60c0b4852d0a52 0x1b61b88089031e 0x28c0af813f1939 0x7a400d8025148a) (w 0xc0a00dc27b0112 0xd3c4cd8203096a 0x5c13d801b046e 0x1b464987ab0112)) (q (w 0x6e0c7816906e2 0x97413d88e303c1 0x63435240258112 0x1b60c7801b004a) (w 0x2bf41d289f71861 0x266c12e846303be 0xaac138827d0676 0x14b429482290d62)))) (q (q (q (w 0xa045ef801700da 0x12940b4801b004a 0x168a00dc18f031a 0x1c7416b871b166a) (w 0x327452382710622 0x129438c88e11206 0x6c0b68953003a 0x250a00dc177094a)) (q (w 0x1f944bd858b0cf2 0xc0c3b285190fce 0xbf426a4025802e 0x291c4cd8311004a) (w 0x1f84145849f193a 0x1f7c000852b0a62 0x324c000852f0a62 0x14c40b4801702d6))) (q (q (w 0x63c487801b0002 0x429886a50036 0x2f1200dc18d0036 0x38413e849f1336) (w 0x14a400086d30daa 0x9636485310a5a 0x1b639985290c4d 0x436982710615)) (q (w 0x1b2436a85310a5a 0x5c00d81691786 0xca41938bea8147 0x129405182548277) (w 0x6c12a413f8036 0x2ffc187415f894a 0xc3445a8b0c8307 0x25ec2948154831b))))) (q (q (q (q (w 0x77e26e855682ab 0xc6409588630f55 0x86e07289dc83c3 0xbc4327852d11b1) (w 0x121c43782f08453 0xb9410d4237950e 0xc2e14c86cf05fb 0xc3a088c111144d)) (q (w 0x1b221b8c88312be 0x1de41d6c29905fa 0xa6417e43b58fca 0x25bc44782b885fb) (w 0x279407780c6876f 0x209c2d2889f00f6 0xb0a063c4870ea2 0xd2412c82d703b2))) (q (q (w 0x25bc1878311042a 0xd2614c85f30bfa 0x1e9463284ed0d85 0xf1c07781568783) (w 0x227c2c184ab024e 0x7f42bb40ef8b4a 0x3bc305867d067a 0x1ebc095878e81df)) (q (w 0x1f412180f8824f 0x1ee03d887b109e 0x203ec01b0d75 0x11c36740f997ea) (w 0x95e53d82568487 0x1cfc1bc808d15d1 0x1f6412b8a7b0266 0xe1a1bcc0a302d2)))) (q (q (q (w 0x1f641bc8161070a 0x3421bcc0a302d2 0xa2c48f438584f6 0xf1c107836e878f) (w 0x58c02683850002 0x5fc35585090102 0x28c12183790de2 0x2243b1420f82d2)) (q (w 0x1aac107838702ca 0x5a41bc86f102fe 0x702107c0a30486 0x15c06589c31906) (w 0x15e0a681c9026a 0x15a0e4c5310e65 0x15e0b4820f05b6 0x15c4bc80fd0391))) (q (q (w 0x15e0b48509041e 0x2c544cf83ef1885 0x15c0ae89af009a 0x1b92026c20f02d2) (w 0x51a02bc69f02fe 0x1baa0e4c4610946 0x1a94222817f09ce 0x5a42988c43170a)) (q (w 0x13410780a30486 0x1ac40bf86f4809b 0x1adc0bf86fa86df 0x1be40bf86b486f3) (w 0x6f40dc8516870b 0x138c1dc83b305b2 0xbac53d84650862 0x10cc16c806c870f)))))) (q (q (q (q (q (w 0xe1c39484bf0932 0x1ca1c3ca7b05d6 0x2b0a0a5c38f0296 0x9f41b7891302fe) (w 0x41c3814b0382 0x12fc0518243009a 0x52e107872902d2 0x641cb85231225)) (q (w 0xcec1bc836f072f 0xe1c233838500ae 0x28c121801702d6 0x83c02680010296) (w 0xe5c02b43b382d2 0xdbc00b816b070a 0x90c1c3846706f2 0x5a402680010146))) (q (q (w 0x52c21883b307c6 0x8d412d4057841e 0x9ec04482db0cca 0x402b8bf709ae) (w 0x1360b4820f009a 0x15fc21d84e504b1 0x298c4f984250836 0x8fc23381b308da)) (q (w 0xcc40e081cb046a 0x2fdc26b82b504f6 0x1aa202bc16905b6 0x8540378c2b0256) (w 0x1a7c188825904ba 0x4ec13a834f0406 0xd3413e89268277 0x5cc07286a50276)))) (q (q (q (w 0x90c0b4801702d6 0x13402b80650146 0xd3413e88e08277 0x238405f84448297) (w 0x4ec0a58adb04ea 0x1340b4805700ca 0xe0c1d184f680af 0x15e455884db03ae)) (q (w 0x199c33a85570aee 0xa645df85ef0bda 0xb9440b80190abe 0x90c0f98c8b102a) (w 0x1d84523413b8f32 0x4ec5668017101a 0x74387827b01ca 0x5ac0b4805712a6))) (q (q (w 0x1340518243002e 0x40518bfa80af 0x12ea09dc2db00ae 0x15c50e414b885a) (w 0x134405583bc8367 0x6cc3af828b07de 0x5a409d801d0296 0x139c5c2401d809a)) (q (w 0x400e895300ca 0x310a032c04d00ae 0x744a98065088a 0x5a402680570002) (w 0x1362218578803b 0x4486818b183d 0x594140808d008e 0x40c00e81690a12))))) (q (q (q (q (w 0x1a840bf86e680af 0xb6c1aa4065852a 0x15c00e80ab877e 0x15e02b801d02da) (w 0x203a081c1690979 0x2ac0b6413b8e42 0x82411940ab803a 0x2fea0a5c25d04be)) (q (w 0x741ca401b8036 0x5fc0b4825682ff 0x5a404283768367 0x5fe0d9817f003a) (w 0x294053820b0069 0x740bf8280806b 0x12ec53884ae814b 0x19402340a78862))) (q (q (w 0x5a400e80a702ff 0x5fe00e817e8367 0x82e34f818b0f1d 0x722107c16909a1) (w 0x1cb2034c13300d2 0x130401f80690b8a 0x740b4849b14f6 0x1a60bf820f00ae)) (q (w 0x1cb4007818b008d 0x5a453d8057003a 0x72622288c2801f 0x12c0e4849b0365) (w 0x5a400781331582 0x3e052817f00d2 0x2034c169097d 0x14c4036817f8bd2)))) (q (q (q (w 0x3f40d9c7330372 0x60464441c980ae 0x7408184a3121e 0x1a40e4887d0002) (w 0x3f448e4069808e 0x71c49585168207 0x114408181bd0372 0x2d8c21883ef00ae)) (q (w 0x3c052806907ca 0x74017802c80d3 0x5a400480c102d6 0x3c1f78069188a) (w 0x19c01a4009814a 0x15c25f84650862 0x1a400481690102 0x16a004c0a5001e))) (q (q (w 0x24055400f8a52 0x7613f80008013 0x16294800500d9 0x6ca016c0a709a1) (w 0x64c2848a7b02ba 0xd616e8576805f 0x11e202bc89f0d95 0xf2419540678a5a)) (q (w 0x1f941ff812b051a 0xc644bb4069900e 0xf1402b85f28103 0xd0202bcb47177e) (w 0xcec00040a58ed2 0x1e5c61f87a6814f 0x4124890e8157 0x40e45c84d48183)))))))) (q (q (q (q (q (q (q (w 0x71e29683d91001 0x3242055c0ab0f31 0x6a20e4cbc909aa 0x20d4c01704de) (w 0x21643fd420f84e2 0x8fe19a82a2846b 0x90e5d0814f1301 0x200a08dc11b0b31)) (q (w 0x3dc54c424983a6 0x2841ec87a684af 0x28603c87970f26 0x1c6c103853b0e2d) (w 0x3dc65142078e0a 0x1df45b886e284eb 0x3dc08d428b823a 0x46e3c586f91752))) (q (q (w 0x14dc14583cd1711 0x19ac2e6862f0c72 0x46c2af85550cda 0x9d4371428b87fe) (w 0x1234247895d0092 0x12445d8b0c8093 0xd9426481d70ca2 0xffc08d828b05ce)) (q (w 0x3dc03487a48093 0xedc08e86e280d3 0x2b9a08dc31915c6 0x52c5134007800e) (w 0x2c9406287e48517 0xad62ea81da8547 0x2198cc591045 0x444145433585aa)))) (q (q (q (w 0xc644b7428b83ce 0xcee3de878b107a 0x1b321b7c0db05a9 0xd9a1bbc7af02ea) (w 0xb2a1bcc2e706de 0x2c5c28a82af13c6 0x9fc068865704b2 0x29b2157c1e70556)) (q (w 0x5ec06d828b0402 0xabc0f3814d0d3e 0x1e6405087a7090e 0x2054102886282f7) (w 0xe5e6118816870b 0x241415082d700c1 0x18642785c7116e 0xa4c0c48b170505))) (q (q (w 0xce419e830f062a 0x195c12c82d7042a 0xe5c4f2827f01a2 0x190403088170ea2) (w 0x211445b88550c06 0x136442785c70b92 0xe140f380230a66 0x14c4000817b0256)) (q (w 0x5f4049826c8313 0x8043a8882703e6 0xc4c165806f05ae 0x289c5368319062a) (w 0xb5446d81110516 0x534155818901b6 0x4ac0f380230a66 0x24e298800102f6))))) (q (q (q (q (w 0x4a422c845301dd 0x218c57283210646 0x1e9c2af84871266 0x1e3c3d287730472) (w 0x13643cc879b0e4e 0x7d415a40ef8a66 0x182c2f9833d1556 0x277418a8313018e)) (q (w 0x1e3414c82e1076e 0x218c2438751104e 0xeda063c12b0a62 0x205c3bf81298632) (w 0x218a063c12b018e 0x1ec43df817b890e 0x3bc0958385018e 0x5340b684d90126))) (q (q (w 0x1dc0fe89108127 0x15dc2bc869f0706 0x68403c867f055e 0x79c29984d90286) (w 0xc8c190855f0e4e 0x29b41578200818f 0x79c06d8be70516 0x1a7c4228b3a81df)) (q (w 0x1e419c82af0c06 0x42c0778143018e 0x1e9c3d2814d0d86 0xc641b78060818f) (w 0xabc04740618256 0x97412c805101ba 0x9e40be405183ce 0x144130827f114a)))) (q (q (q (w 0x4ac00f8061107a 0x40a68023018e 0x19545fe40518a62 0x21542e785770af2) (w 0x172414b826704d2 0x1dc59d8b9f1222 0x149403c82db0d3e 0x1e6c29986c3030a)) (q (w 0x2574182408f8e4e 0x157c04786e5018f 0x1e943b982390f4e 0x14404984d90f1e) (w 0x20f40fd86d8811f 0x1ea06ec7bd0f16 0x1014201868f0b9a 0x1e3437180490236))) (q (q (w 0xbb4170811d0e46 0x445a640498256 0xce4391878d0dc6 0x460958365076e) (w 0x47414c818513b9 0x4ac29980490022 0xbf4362401181ba 0x4ac06e80110eea)) (q (w 0x24c26c8051011e 0x18c1f784f08023 0x4049801102d2 0x1e32008c0190a62) (w 0x25da024c77f02f6 0x201c3668af905da 0xa409c837880a3 0x117c22b88450d0e)))))) (q (q (q (q (q (w 0x2a0c46486030c0a 0xc64366805105da 0x1e5c3fe88090abe 0xa440144051900e) (w 0x104c3438245024a 0x181407983b70706 0xc6419f88c91266 0x20242af82b30ed6)) (q (w 0x1ce4028877d05c2 0x6440387970ffa 0x400887af06ee 0xacc3f340118a62) (w 0x1eac3c987e50ef2 0x934030800080a3 0x18e29286c280c3 0x1eac03dc0610fcd))) (q (q (w 0x23c11d8778811f 0x1e4c08f87e70632 0x23e008814d0f56 0x13cc54288570ae9) (w 0x157c2a6854704c2 0x2a144e785748127 0x1a3c345860d10aa 0xc6404985190b16)) (q (w 0x23c3eb40938abe 0x53402d408f8022 0x46008808f00b7 0x14a400881cd0f0d) (w 0x23e5f4812b076a 0x21ba06ec01117d1 0x4406e807b00c2 0x445438011011e)))) (q (q (q (w 0x440a680c280f7 0x534007408f80f6 0x322007c08f00f6 0x21dc46b85c70ae6) (w 0x3c472407b84ea 0x12aa007c0190022 0x14ea008c3d30926 0x1f943f08b3713ae)) (q (w 0x24e04987e6811f 0x30e06282a31069 0x27940a98453058d 0x13ac0dd40118022) (w 0x241c00040c583ce 0x376007884a8193 0xdc2019c1d50065 0xd5a077c5ed0bee))) (q (q (w 0x1a9c02840f384d6 0x112c30680790066 0x24cc44b868f05c2 0x157c5c280010bfe) (w 0x212c32783190072 0x42e4a382290067 0x694150411b801e 0x18142fb88b10d0e)) (q (w 0xe208ec3190c06 0x1042654125801e 0x5f6007864e8083 0x13a0c4c5190821) (w 0x4ac01441a185da 0x69c132813914a6 0x12e42bb83ef0706 0x12ec2fb868710aa))))) (q (q (q (q (w 0x120420984cd075e 0x110c30186050c0e 0x20454189330822 0x14cc252814d0342) (w 0x49406e83190abe 0x29140be811b001e 0x3c48b4029801e 0xe0413240298052)) (q (w 0x133c266858a81bb 0xa601480188237 0x3c0ba849700b5 0xa600789170052) (w 0x10dc1ad892f18bd 0x8f41c68a2f0a3e 0x317c0e7892e80b7 0x2844057894f071a))) (q (q (w 0xbcc5b240af89f2 0x134c2348434824b 0x5f62348a7e82eb 0x2c9a0d0c2f908e9) (w 0xc6416b855d0312 0x1e3462f8a15039e 0xe741c54189802a 0x10a401641a58b0a)) (q (w 0x119c0c283670346 0x12b41a08ab4805b 0x6ee2b587e4834f 0x194c00881d715ad) (w 0xc744a8858a8023 0x171c16e88b70d0e 0x21320f9c1570be2 0x17aa0facb370a52)))) (q (q (q (w 0x7cc2e386530cce 0x11120abc29902ae 0x201a0f9c4e70346 0x8ee2ab88090abe) (w 0x1b34404855f10cd 0x121c1e04245900e 0x7aa126c7a70abe 0x14c408f879318ae)) (q (w 0x94418741eb829a 0x1f9408f83ac84a3 0x429887930ef2 0x122135c14d002e) (w 0x5c3bc877d0d36 0x14d43f34049894a 0x2fbc11b88630fc2 0x2fca136ca870256))) (q (q (w 0x2a1c095826d046e 0x26c122426d97d2 0x1b2425386da8137 0xd240728639113e) (w 0x5c04d812b0386 0x4ac0bd409b84fa 0x129459b8af90602 0x9ac13680490136)) (q (w 0x9ae2af83c08137 0x9363d2824d0f2d 0x12600c80490136 0x26e11a830b1029) (w 0x1a211ac2b70695 0x1ee095829900f6 0x277417e82b1059d 0x139c3198185007e))))))) (q (q (q (q (q (q (w 0x113c4b8403f8532 0x1e401f83f9030a 0x2a1c14c812b00f6 0x1245668017022a) (w 0x26c3bf403f97d2 0x1b0204dc049002e 0x10f2136c017055a 0x10141fd868f0426)) (q (w 0x9b403c878d15c6 0x1df434d80590dc6 0x26c00b80150f16 0x266c07084b2802b) (w 0xb9c0ab81a300de 0x9f440481c30abe 0x7ac39c87fd0002 0x136407b806900f6))) (q (q (w 0x5414c809b007e 0x1dc16d86a880d3 0x157c22781570dde 0x1f5c4038809030a) (w 0xa6426c87390ffa 0x1ee0c281ea80ef 0x413e81850385 0x1e403b812b00f6)) (q (w 0x26c00a829900d2 0x18c3cb4015807e 0x18e2af80170ee6 0x152432f84f30069) (w 0xea428c822f0a3a 0x215423e85890b1a 0x171c2e488f30d0e 0x7cc173895d06ce)))) (q (q (q (w 0x157c0318079030a 0x14c4000827d0f4e 0x1e5c3c987730f32 0x543cd87270f4a) (w 0x12400b803f0a66 0x9ec1ef40158032 0x218c01d80b114ce 0x4540a68acd046e)) (q (w 0x4ac6218001002e 0x18cc2074035950e 0xf2424088b70fce 0xa3449d84430b8e) (w 0x3dc13a88770656 0xa64095814d07fe 0x97c100805e807f 0x72410a81d906ea))) (q (q (w 0x9ec137830f0592 0x17242ec88b71152 0x119c01681850b8e 0xa6401a803f00f2) (w 0x454543814d0256 0x310c00084ff002e 0x7aa016cbe9002a 0x1e4c3bc82990076)) (q (w 0xb410780170a62 0x1e6200ac019002a 0x123c018402d881a 0xd3c13d8952806b) (w 0x89c0d8403b82d2 0x231402181f70552 0x5645df896f061e 0x17342fa85a711e6))))) (q (q (q (q (w 0x2174318862b0992 0x3dc22183ed10e2 0x5ac14c800901c6 0x5cc36140438256) (w 0x2b3202fc69f0093 0xfd2031c0150146 0x2fba034c4bd135a 0x10c25d84810cd2)) (q (w 0x240718169150e 0x18c621801702d6 0x24845194077802a 0x4ac02184bb0902) (w 0x3dc0b48077150e 0x24071801702d6 0x2fa46218063002a 0x22dc128815880c7))) (q (q (w 0x1de2f985ef0b4a 0x6e298801b0d91 0x1be203dc0150002 0x2c8419484f306c2) (w 0x8545dd84630442 0x22dc4b783090232 0x2efc04185ef0cfe 0xd344cd82d70622)) (q (w 0xa6403d827d0076 0x5ac07b8169029a 0x5400480e3002e 0x540a6802d00c6) (w 0x118c12080b4805b 0x8545dd825904b6 0x2efc2f788b70612 0x266c1a7831105ae)))) (q (q (q (w 0x14c4000827d069a 0x94c0c1403b8532 0x3dc03b8257049e 0x18e43ea40778532) (w 0x229c25d8349095e 0x1dc000804304fa 0x53401d87d7023e 0x5c0b580f702d2)) (q (w 0x18c00a800901c6 0xfbc34f403b805a 0x413e804913fe 0xb401d87930a62) (w 0x6400a816900c6 0x13a016ca45002b 0x23aa01dc0e5002a 0x9f450384b51936))) (q (q (w 0xec0d482e7048a 0x64016812b002a 0x9f401d81c28087 0xee00c8043005a) (w 0xec00b80150535 0x225c1118ae48077 0x5401d8c188087 0xec00a89468077)) (q (w 0x53447387148077 0x251c01d801502ee 0x54425403b802a 0x17201dc03b0093) (w 0xb3c0dd857b09be 0x18e01c87df0d92 0x1e5401c812b05f9 0x1bca03bc1a30576)))))) (q (q (q (q (q (w 0xa74296864f089e 0x5340c2804700ee 0xb400a80170076 0x1e52023c0490532) (w 0x1e401d8015007e 0x5c14d8049008e 0x30aa01fc019002a 0x97410a812b00de)) (q (w 0xc441018aeb1356 0xd3c4cd834d08c6 0x53413e81a900be 0x2407180f7002a) (w 0xb40ee801702d6 0x306401d803f02d2 0x9f40e04015802a 0xee2258358805b))) (q (q (w 0x2a8c1d8823101b9 0x1a1409e84a90956 0x17dc1fe85c1113e 0x11c433180310bfa) (w 0x121c3cf86f31652 0x5448140319002 0x9f425a834e807f 0x22455040478352)) (q (w 0x199453d81b88093 0xb641a7834d15f6 0x400181a904fa 0x17e00b803f170a) (w 0xd3401c831107ad 0x8a4000827d008e 0x212c5c2864f0f2a 0x29144a3805f00f2)))) (q (q (q (w 0x1de00a88e080bf 0x6dc2988ab30001 0x9203dc7330372 0x36c1ef81350ef6) (w 0x234569804902c6 0x4543806d03d2 0xbbc4f440259886 0x1f9c29187e48137)) (q (w 0x2444fb852907f2 0x45c59180548147 0x175c06d81d907f2 0x1b4518888b05d6) (w 0x310c14c80010146 0x238404d8a8717d2 0x69c4374055802a 0x30c17882050896))) (q (q (w 0x2a1c0aa8a948163 0x2840588641125a 0xf8202ac05500f2 0x1bac1b5866310d6) (w 0x3f429481650fce 0x310c000809113ee 0x23c417d874e8163 0x76408b82890906)) (q (w 0x222c2eb808b01b6 0x4058806d1462 0x2fa462182370532 0x54470809b150e) (w 0x1cc443983588163 0x28c205ac0910a52 0x8dc05a80250e4a 0x1540588079150e))))) (q (q (q (q (w 0x136400a801711c2 0x8ea012cacd00be 0x10a02ac29918ce 0x25142988001057e) (w 0x1c2438e8b350e36 0xc7c4ac40b1802a 0x27dc08b89290dde 0x2024521873b02c2)) (q (w 0xc441e140b5900e 0x23d408b86fb069a 0x22fc298816113ee 0x3072061c7e7065e) (w 0x1bac1cf80110a62 0x79419886f90ce2 0x2154331830f08fa 0x19142d388b10d0e))) (q (q (w 0x12a432586410c86 0x110c49482990186 0x58408b80cb087a 0x2d403d89f701fa) (w 0xaf2008c2990a66 0x1ee3f28b37059e 0x14c400082eb0059 0x26c126801100f6)) (q (w 0x9402f80b109b2 0x2c613e88848023 0x1f5c3f282f10075 0xb8c181403b8e62) (w 0x20c33680550986 0x266c1a682d70622 0x14c4000827d069e 0x4403c80a10076)))) (q (q (q (w 0x17c01284d9002e 0xbec17a834a8023 0x127427c822109aa 0x14944fb80788077) (w 0x2c417586cf0e7e 0x148c37885310002 0x1f6440b88150abe 0x4438787990ff6)) (q (w 0x17c00a80250076 0x9f457d834e8023 0xd441a64025802e 0x17e13e80251336) (w 0x454008c0110031 0x2a3c02140a1802e 0x401d878b175a 0x1de429685310f0a))) (q (q (w 0x1dfc00b877d090e 0x2843c68019002e 0x15a008c0170022 0x198c3f3404385ca) (w 0x14a406640578dd6 0x12ac32585a700ae 0x2fa414c8af3150e 0x1dc0cc83df032a)) (q (w 0x28600c8acd0022 0xb9442f83dd0e11 0x1c6438d8945057e 0x9c437f40b58d76) (w 0x67c34b80b50187 0x5401f80a10022 0x376291870c816b 0x2d436e87190e36))))))))) (q (q (q (q (q (q (q (q (w 0x30c00a871d0e06 0x2d60508015007e 0x1b943d2849504d5 0x3d416640c38f4e) (w 0x30c327803901e2 0x6400880b5032a 0x1ae40ff86cc8187 0x1b6c054880881c3)) (q (w 0x1bac22188f68153 0x16ac296843f07f6 0xa64502803102b6 0x193c42587950002) (w 0x26c1be81f1170a 0x14cc00b817d140e 0x4405a81950142 0x19c204409b8186))) (q (q (w 0x17f444f839100cf 0xc4401082150612 0x6a425a88eb12aa 0x212c000829904fa) (w 0x28400b809b170a 0x4405a81950332 0x382010c0190186 0xd243db8325013e)) (q (w 0x1a1c42a800104fa 0x227c29885a71162 0x192c32086430c8a 0x10a03dcc2300f6) (w 0x1b6c41e87e701da 0x66403d83a08087 0x28400c8011032a 0xc7c2c6407b816a)))) (q (q (q (w 0x1a1c37587e70f26 0x304c32185310aba 0x2c9c1e883450956 0x7b4579850d145e) (w 0x13e413884ff0002 0x2d40ca802100f6 0x860508011002e 0x157c55581df0aed)) (q (w 0x148c3fd407b8532 0x26e00c8799102a 0x205c04d82710ec5 0x1c3c0ca86f1128e) (w 0x5400880a10042 0x1e941c9883c8043 0x27e13d80008137 0x119c4b180730e51))) (q (q (w 0x271c0864073833a 0x14444e540a1980a 0x9402f834f0422 0x178c05ac19d04fa) (w 0x2d605a8c188187 0x229c25740e1807e 0x712072c4450946 0x87c00040f1837a)) (q (w 0x236046800081eb 0x207bc2590001 0x22c00040fd83ce 0x22604480008117) (w 0x2086c91b0001 0x23e400041199116 0x4f61238a90823f 0x20abca410001))))) (q (q (q (q (w 0x2bf400041598432 0x58e5c3800082b7 0x20b9cb1b0001 0x21f4000417795c2) (w 0x6165de80008307 0x20cfc4070001 0xe2400041a7854a 0x34606880008373)) (q (w 0x20d6c1ad0001 0x2bd400041c189ae 0x21e04380008387 0x20e2cc0b0001) (w 0xe94000400b8016 0x77636f80008393 0x20efc2f70001 0x2e0400041e58c2e))) (q (q (w 0x7a64ef800083cf 0x2041c0830001 0x85c00041eb8556 0x7c64f3800083db) (w 0x201ec03d0001 0x9dc00041cf839e 0x8061cc800083ef 0x2015c02b0001)) (q (w 0xfc400040038006 0x84616c8000840b 0x2109c2470829 0xd6c00042178962) (w 0x87e19980008433 0x3020a5c14b0001 0x2b4c00040c1848e 0x44608880008443)))) (q (q (q (w 0x200fc01f0001 0xe1c00041a98352 0x40e08180008447 0x2113c36b0001) (w 0x226c000402d805a 0x6860d08000845f 0x2012c0250001 0x31400040498092)) (q (w 0x11e0238000818b 0x20eac1d50001 0x2c400041898312 0x17e02f80008163) (w 0x2077c0ef0001 0x240714001934a 0x80c193800a81c7 0x2240e080f9026a))) (q (q (w 0x6a40e281e50092 0x5a45c280170006 0x51a07cc03f0042 0xfcc421809506ba) (w 0x52c053806b011a 0x266c33282030846 0x9402f834f069a 0x5c52681b90006)) (q (w 0x840b480f9170a 0x2912001ca45007e 0xc0108169008e 0x1f43874003970a) (w 0x53a012c021002a 0x224024899b03ba 0x15e201fc1f7013e 0xc4443680830cfe)))))) (q (q (q (q (q (w 0x29341a7834d05ae 0x157c0b88009159a 0x4fc40a8019102e 0x5a40018025007e) (w 0x4fc56640258042 0xc0108025041e 0x67c121800a8007 0x82000c00111de)) (q (w 0x1a001c0030036 0x319c00c40079742 0x7fc00c400b8986 0x190c2d388b10d0e) (w 0xf74255864b0c82 0x1df4244878d0ef2 0x654371877f0ee6 0x5ac00881990d3a))) (q (q (w 0x5c00180150e02 0xc7c09186128007 0x1b41fc8a310232 0x67405182110446) (w 0x2a1c4b88c430532 0x50411a81aa8023 0x11ec2c681170622 0x26a4034806b0902)) (q (w 0x1a141fc819f03ce 0x19ac49680350c72 0x440a88a0d07fe 0x25c40aa8a87007e) (w 0xc0ce80171886 0x2fa414c8077148a 0x22c00286ea8023 0xffc0508035011a)))) (q (q (q (w 0x2a1c03981510002 0x67400b803f12e2 0x291400c8c430006 0x2fa400c82990022) (w 0x13425d400180ee 0xfa404185070cfe 0xd344ff82d70622 0x1c242988a4d069e)) (q (w 0x5438180010006 0x68c06e86dc800b 0xc38e8945000a 0x1c6400a871b0e06) (w 0x2d40014005802a 0x722008c0050002 0xb418181f306f6 0xd3c4cd89ff07d2))) (q (q (w 0x67400b8a4d0162 0xa7c0a8401b8006 0x1f5c29186eb03e6 0x1e4c3f2897b0fce) (w 0x5c008801b0a62 0x6400180050002 0x10d43948708800b 0x13e410784490a62)) (q (w 0x54000800501c2 0x5c3f580018006 0x540618700800b 0x5c00087850006) (w 0x408a4005800a 0x14c400d4011802e 0x5438080110ef2 0x460008017000a))))) (q (q (q (q (w 0x674008803b0229 0x5c00a80010e02 0x240a000c0050006 0x12b2001c0010052) (w 0x5940c98af1109a 0x190419e826102e6 0x448b40058c06 0x1d0400980ba8023)) (q (w 0x1142c9849308b2 0x2043b5807b1556 0x414c80330252 0x24b42fb85ed05c2) (w 0x46c30388550c06 0xc6415986050d0e 0xf7401786ae802b 0x193c00a8018802f))) (q (q (w 0x564a380111096 0x251c00a80850021 0x8ac0d840158072 0x3944dc81508037) (w 0x16cc32a4021832e 0x15a405e84f701aa 0xb1408981f90ace 0x26542bd842f06da)) (q (w 0x25d402e80ed04e6 0x544031852d0da6 0x21542dd80e50582 0x180c30385ed0c52) (w 0x4e40cb864f0566 0x62012c2e10a66 0x7e400d402d80f6 0xc24208833f01a6)))) (q (q (q (w 0xa642af8aab008a 0x180c2fb85ed05c2 0xae430286870236 0xb437986d30032) (w 0x180c49685ed05c2 0x193c15c860710aa 0x212c01282d3004a 0x540018a450022)) (q (w 0x7405f401b970a 0x1a9437580259882 0x14b4364818b0302 0x94379402d82d2) (w 0x1b4c0c581810d5e 0x29140088169005a 0x2e1400a80030036 0x26e45df40158072))) (q (q (w 0x9629f81068037 0x86a016c3eb077d 0x1c7464686db05be 0x9942fb89508067) (w 0xfe0fd86cc8077 0x227c30186850899 0x2aa023c5fd0bee 0x544361843901da)) (q (w 0x1a62024c7990582 0x1b6c31882df01da 0xa82026c8170152 0x1e54114864f008e) (w 0xa6400889471206 0x186a02ec0151096 0x402e813b0a5a 0xb7c076876a80bb))))))) (q (q (q (q (q (q (w 0x54c02280ce80bf 0x37c07483ab008e 0x8344f5838108aa 0x1b2416f80a50ed6) (w 0xc6414c87db0e62 0x83400b815080c7 0xc436982df00be 0x8a432780630a5a)) (q (w 0xa644a389170f2a 0x14cc00a80011096 0x5e160805d148a 0x5c4a38085122d) (w 0x7c200bc0190002 0x151430185ed0bee 0x107416b857f0672 0x288c22d83e3073a))) (q (q (w 0x119c0be89f311ba 0x54402f804e8063 0x212c32783190062 0x291400a82c10022) (w 0xc600c8b85002e 0xffc01a82bb0599 0x212c32787950532 0x18e06d816080bb)) (q (w 0xc40b4805d01c5 0x6400a8a45002e 0x1c3c2258206802b 0x81c38740178e36) (w 0x1fec12488068063 0x1c3c15f803080bb 0x400a800f0582 0x1a653d80f08063)))) (q (q (q (w 0x1752035c1f51599 0x234c52781db062a 0x1ac436a860d0bea 0x133c2b0864b0e8a) (w 0x2fbc42f84ad0a76 0xbc1ef878100d6 0x2b3414c84d90582 0x14ec06687e080db)) (q (w 0x1b45f782e100d6 0x2fa401888e5159a 0x12018c0150002 0x85c0d9811701de) (w 0xb84566808902ba 0x7f2002c09117de 0x25a4626831506da 0x18a442a82b9067a))) (q (q (w 0x190432285610c1a 0xf7c3b3885f0c96 0x74c3a287e1000a 0x2b345f782e10896) (w 0x17400b829909b2 0x3c5f4815111ca 0x1616080150002 0x2fbc22581d307b5)) (q (w 0x1741ff8005159a 0xb04000815111ca 0x3c47040058062 0x1a200bc0150002) (w 0xc60cb822f03ce 0x2a1c5f7852312e1 0x5c5f4803107f2 0x25c2002c005002a))))) (q (q (q (q (w 0x5e5f781bb0102 0x484018c8cd1761 0x2a1c00b85290daa 0x23944a682c117de) (w 0x140a8800117d2 0x98461d40058582 0x5e4d98a17042a 0x9a02ec15f1599)) (q (w 0x2fbc54381550a4a 0x60c55681e880d3 0x38a035c009052a 0x202002c00500d2) (w 0x1c6c1bf871d057e 0x57c38787050582 0xebc01d40698e1e 0x24cc301841308be))) (q (q (w 0xacc18c80810822 0x14cc35d871d128a 0x2fe201dc2990e36 0x176c2ef81db037e) (w 0xd1c491406d80fe 0x240b4817907de 0x1c0c38280690076 0x3c160871b06fe)) (q (w 0x3e0028001002a 0x319442f83dd0f25 0x1e943cc802f0d3e 0xee00082c10472) (w 0x5441af84870f2d 0x8e43d287990076 0x1b9201dc0010582 0x157c01d8365065a)))) (q (q (q (w 0x1e943c782390f4e 0xee00082c10f32 0x15e433f85f50035 0x1efc0a8855f0896) (w 0xb043c082c10056 0x400a87b10f7a 0xad200dc00f0076 0x192c13382690bea)) (q (w 0x209c3a88c230322 0x217a034cc750d6e 0x31d45ac80690ac2 0x308a034c2e109b2) (w 0x1a4159860b113e 0x2ec2c940698532 0x17dc49683af008a 0x1044499845f01d2))) (q (q (w 0x4a4040876b0c06 0x205c159855f0632 0x1a4367873d1016 0x1a61708299005e) (w 0xb8422580810085 0xacc21580808087 0x1a40a88043102e 0x10e17082990582)) (q (w 0x6bc00980b300d9 0x17dc5558bbf008a 0xae41db86030bda 0xb84021836500d3) (w 0xa64000801509b2 0x10e00d800f0076 0xb1c04b810f0db1 0x1ad4067806f07ba)))))) (q (q (q (q (q (w 0x98400e80b3002e 0x11419d81d90026 0x16bc44f8aab03e2 0x182430585ed0bee) (w 0x2a0c3b587e50c06 0x208c3a682990582 0x20544a6883d0632 0x401d801b0086)) (q (w 0x252009c00f000a 0x740bf81c5010e 0x4c1ca81690502 0x3c00280150002) (w 0x157c29287968027 0x3943d386c302a2 0x3c00282c1032e 0x1e9a00dc7a50026))) (q (q (w 0x1e3c00d86e5018e 0x1eba01dc0010f4a 0x843df86c50286 0xc2010c7810f7a) (w 0xc636d880901da 0x4a43b5811700c5 0x1b62021c1970062 0x84021883d00be)) (q (w 0x65c072878102a2 0xe9c4cb40438582 0x5443c086c51372 0x11616087bf0056) (w 0xd9402282e100d1 0x10c14c801509b2 0x1400780130076 0x1a1c04d40458002)))) (q (q (q (w 0x180c30285f71162 0x10c37c83170672 0x4c01d80450f7a 0x25340008005001e) (w 0xee00080450f7a 0x43c7801b09c1 0x148c3d7401b8076 0x1ef401086e70f7e)) (q (w 0x2b2010c0e30582 0x36c07681610442 0x2184356404383ce 0xb043c080310abe) (w 0x19441b9812c8063 0x6d40eb87e5100e 0x4dc02a80310676 0x18bc45b86670cea))) (q (q (w 0x2efc2f985ef0bda 0xc616087810086 0x18340418261066d 0x84018806a8087) (w 0x5a400480e30036 0xb0400780130076 0x14000801509b2 0x169c0848886800b)) (q (w 0x3e18c860d0bea 0x4e000890d0009 0x17dc184824f1105 0x1f9c30183190bda) (w 0x14c4160800100a2 0x1e4c3f280050532 0x4e00285310026 0x1f6200dcc7f0009))))) (q (q (q (q (w 0x19fa010c53102be 0x1b243f38997001e 0x14c4071890d05c2 0x4c00d85310fca) (w 0x1600c80050002 0x9a007c1fb004d 0x3c470401380be 0x1c0c15386c2801f)) (q (w 0x43c787990f26 0xc602f86cc8037 0x7840e6812b0049 0x25c447288e1046e) (w 0x2fa40008a87159a 0xce40ec8ab6804b 0x22401382df002e 0x169c40d823e802f))) (q (q (w 0x83454d864b0a7e 0xc6400b83df0956 0x2a1c5668971046e 0x25c200bc2990056) (w 0x5c0a888e50026 0xb040008be9004a 0x44724013802a 0x402e8012802f)) (q (w 0x2740a240259886 0x8641c684270292 0x10dc1b481cf142a 0x1c201dc17d02ea) (w 0x1d2c4d182610886 0xc4427c803b06c6 0x424385e706ca 0xec00d81508077)))) (q (q (q (w 0xb043818863022e 0x1e3c0128005002a 0x1e6424387930002 0x81200dc7970f4e) (w 0xec46081c30a2a 0x1e6424385e706ca 0x124000878f0f4e 0x9416087970036)) (q (w 0x5ea00dc015000a 0x1efc3d787ab024e 0xee00087050f62 0xec00d82990065) (w 0xfe01f870c8067 0x1b3a022c4870171 0xfc022870f03f6 0x54012803b0066))) (q (q (w 0x2c9a019c01b000a 0xf642868443039e 0x1ebc3d581510816 0xb043d887bf0056) (w 0x10f4068832e8057 0xee0e78b3f0432 0xb7c13081910d6d 0x10dc36d874b0402)) (q (w 0xee40b803b0886 0xb0401d804d02a1 0xcc015801b0532 0x400a8005004a) (w 0x1a44021864a8077 0x8641e88443095a 0x54201fc02f00b6 0x114494803f0062)))))))) (q (q (q (q (q (q (w 0xc618c82c10172 0x5dc17a83bb01ad 0x26cc081805b086e 0x45c10a801d039e) (w 0xc240f881d90de2 0x17dc16181ff12de 0x18ec34786030bda 0x1b3c16f80430672)) (q (w 0xc6414c84f902ea 0x2c9c4be866c807f 0x544205850d0016 0xec01887fb007e) (w 0x400d80330056 0x1401280150582 0x14540bf82808017 0x2c004840b02da))) (q (q (w 0x1400a80250002 0x2e200dcc210017 0x31fc29887d905e2 0x54000801b121a) (w 0x840058025000a 0x4a005c0010016 0x15bc17f40139886 0x8f45c682851086)) (q (w 0x1416080010026 0x2c0e581d1002a 0x2e3414282808027 0x40058013004a) (w 0x25c2005c015000a 0x3e00b8be9001e 0x17c4d3846702a1 0xfac013838f07ea)))) (q (q (q (w 0x25c41608197090a 0x123c29c899c8027 0x15c37581070bee 0xc6414c852918b6) (w 0x54423380528037 0x17dc1ff86030d0a 0x1bd42478663006a 0x2a1c4b880130036)) (q (w 0x5c5f482990582 0x3e002800b001e 0x15b4104850d164d 0x112462f89a3082e) (w 0xb04000800f09f2 0x3e002800b002a 0x41f5820b0d85 0x43c784e102d2))) (q (q (w 0x14a40c586a48027 0x5a41f585b9004e 0x25c41ff803507f2 0x4c14c80e3150e) (w 0x5c002800b001e 0x11242a9846a8027 0x3c0b4801309f2 0x6400a80050016)) (q (w 0x40148944800b 0x3e0cb82ba8017 0x27fa009c3070801 0x1b2200ac3ef003a) (w 0x2afa00dc6a50316 0x312010c1bd036e 0x285c07a823305e6 0x9607e81a11896))))) (q (q (q (q (w 0x5f421b8b6706d1 0x1cfc0ae86f0804f 0xa4470402b8502 0x1408a40318002) (w 0x2a1a01ac21d0067 0x2fa44708a4500c2 0xd6019803512e2 0x23c00b403b9886)) (q (w 0x29bc522403f8a52 0x2440f681190c4e 0xec019803f106a 0x89c16b80f2807f) (w 0x14a40128185046e 0x5c01d81d5148a 0x1282021c03f0066 0x10241138a591142))) (q (q (w 0x25c453780250632 0x10c5f48a450a52 0xcc01f80170076 0x29b407e8418802f) (w 0x189a012c1d5020a 0x3f401fca6f0232 0xcc00b8091148a 0x5e6218acd0076)) (q (w 0x1eac3ba80231229 0x243201dc0050002 0x40406440438002 0x13608082208093) (w 0x65c4e481e70636 0x55c0de898080a3 0x65c4e481e7004a 0xcd2029c0fd16fa)))) (q (q (q (w 0x1ccc2de8c5b01f6 0x14a400f811900a6 0xd400b800117d2 0x2914019802301fa) (w 0x5c048803e802f 0x291401a803301fa 0x40b680179886 0x5c00082808067)) (q (w 0xa3c0ae831a806b 0x1560008394807f 0xc40b48473007e 0x15e002801702d6) (w 0x3f4044811902c5 0x15c02dcc430306 0x5c0b58a450062 0xd601a8057800a))) (q (q (w 0x310c01180510529 0xc45228057006a 0xc6002801702d6 0x5a4000802d0065) (w 0xd52016c0170062 0xb601680170002 0xa3c07f818f0055 0x11cc12a83950272)) (q (w 0x5ac000828102d2 0x16c522402b800a 0xb4015800502d6 0x310c0294031802e) (w 0x140b5802d0056 0x1b12016ca45002e 0xb4019c29500ca 0x5e00b80010062)))))) (q (q (w 0x1c143818a830e39 0x6fc27b402d8002 0x117c0b782650caa 0x122c2bb8411091a) (w 0x1c3418c85ff0102 0x1c6c299871d0016 0x136438287110e06 0x1c6400b80010052)) (w 0x1814303868710aa 0x1c1428186bb005a 0xe00080290006 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,193),(1,16644292640),(2,55),(3,8523359631341660733606),(4,1761313),(6,98967590600851),(7,1121528813467197597),(8,1884224),(9,9187564032779745599534),(10,1085491215993020462),(11,240),(12,114),(13,79170072223777),(14,132503030603822),(15,12282028078),(16,9187564043220945027206),(17,127005874454574),(18,968374535870103598),(19,9187564034428744687763),(20,16644571167),(21,15033688097),(23,118208171581585),(25,105563586428961),(27,5387070839943407607825),(28,16644882552),(29,524334),(30,23595764546721376950962168625197482010),(31,9150409306713458090118),(32,30225064172451068555624463),(33,524335),(34,5050916748228279694517825171841056),(35,6389575557072351248608943141249056),(36,100615985356846),(38,824246703410438190),(39,1884184),(40,9150598471092081500206),(42,15033663521),(44,1013409982253522998),(51,126458871332953),(58,1414224295265525810),(60,1753174),(67,1040428280677720110),(68,87420906364974),(69,87420772114478),(73,4888575734110644481204783851986976),(74,770202957992124550),(76,170159794518617228824233075964402372706330),(87,75264524642109967228731536),(91,1040432131183132718),(96,105556270645279),(98,8523224524999825080366),(108,544757697290793402271590924428),(113,704545),(114,1085491219684130973),(123,96768433111086),(126,127005875298350),(133,74961887327292792590835744),(134,1085495067303845934),(136,1040432131384459310),(140,91270136553518),(142,6510963002542203947807878729392159),(143,1085494517078237230),(146,1121514516997644435),(158,8486326515111373619247),(171,657603620183785518),(172,8892109857533675585582),(173,716152614697680912),(174,87421711687819),(181,12214255649),(182,123158188507169),(190,136905372655817),(191,1085460979356147758),(195,1059731987518848873676346228762),(196,5050916748230382479209447060520992),(198,284754017687187867269845041178),(208,136901479964718),(210,75264524637600870110429368),(211,1085468126920122414),(214,67706930164301651246235694),(219,91819019944070),(227,69517846831826894301356111),(239,1085466478256726062),(243,720663362090917934),(245,132502762340398),(247,9150593985088197378198),(265,824246153520504879),(267,716158662750642222),(271,9187564043223428407342),(274,4237577169921693101025309759306218522854637574),(276,15435833437),(278,55915217504139753480732694),(286,1121528813870252205),(323,2535585955985303143781221217329166),(326,27506087995559712257204246),(330,85771571175457),(333,15436529718),(349,1121528813467205789),(358,15436316700),(360,74961333740315296645193758),(376,6510321742),(397,1116993322700849286),(410,4685689749835030899639020742246426),(417,116010759012502),(425,27505276271257128777539606),(426,105563720646689),(434,12886179901),(455,16711819465),(479,105563720744993),(490,309519770017741720812610314319),(507,1085495068377948360),(516,123159664336974),(537,132506252378321),(538,1121528813870358744),(548,1121528813937500377),(565,1121528813467697312),(610,1121523862846480534),(611,1884387),(618,9187564043223227007144),(734,864776895597092923),(763,3383611),(774,3547457),(790,284755528881373903497283764246),(796,3514715),(804,1116972981198831736),(806,616564265231213465769741877280),(807,1884284),(835,3416445),(918,864771402066083904),(960,136352328237113),(970,1884250),(1055,37783211921946417352228890),(1057,123159598211216),(1061,1884218),(1066,3449209),(1073,29319845736435318991872026),(1076,13872496542762008059929),(1094,69521204589664903401562266),(1098,1085458779393343534),(1100,1715924790516776992),(1110,309520072249192106574746091552),(1111,309521584070549411513952895005),(1113,29319845736440270149648410),(1134,9187514500331140153544),(1153,15436333086),(1154,309512515282083774287235506198),(1158,12885426223),(1163,15436611648),(1164,116010826260627),(1172,15033663581),(1181,27808651527885493341773846),(1187,15436873824),(1213,16643956814),(1217,1035946125889290374),(1233,136904768684244),(1247,127007620407462),(1265,1085494518957400233),(1281,1116978477213081647),(1303,1121528814205984976),(1334,100616455241874),(1335,127005875232903),(1338,1121523315238314134),(1343,136905372664009),(1345,11806479192865622130720),(1346,11806479192865622065184),(1348,12765561280206010277917),(1349,12214255663),(1364,11806208973589042167833),(1372,1044962122311065646),(1388,284755528881373903497283764250),(1393,37783396492986989851140125),(1398,824250002012627091),(1403,37783396492986988307562525),(1409,7932924197847889428614),(1417,14832705692),(1422,96768432914478),(1424,1121528813870096557),(1451,37783211921949165929889821),(1459,972895731307700371),(1467,824246703410618515),(1474,1884207),(1488,124806650757288),(1494,9150404784419448447030),(1533,15033172015),(1562,14020088509750865256508),(1576,1008927826593251472),(1581,85767141941275),(1617,284753715345052498618726211606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2396177 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x40b6801506a9 0x14c40018169002e 0xe00080290e12 0x102005c0050535) (w 0x2a1418687db05d2 0x11c4318aa91506 0x8a4143812b023a 0x6432783190f2a)) (q (w 0x44425804f128e 0x36c11640298006 0xf8c21f812b034a 0xc6446e837d0f2a) (w 0x2c00f864f14fe 0xc00b84671096 0x12e2016c0110052 0x12042c285170a82))) (q (q (w 0x24ec22182d70736 0x328c4828215051a 0xc643ca835307fe 0x6407384c70c9e) (w 0xb403c884b009e 0x4401480170006 0x2e82008c903170a 0x87c07e81a103d6)) (q (w 0x143b980299572 0x1dd2016c01709f2 0x8e00280010046 0xb401180290311) (w 0xa600b84f9000a 0x4400180010182 0x442988028805b 0x4601687090006)))) (q (q (q (w 0x5a41df82bb02d9 0x5c00080030022 0x4604a82168007 0xb6000810b122d) (w 0xc5c24481230079 0x1df436086e308ba 0x3f43b9877f0f16 0x740438011112a)) (q (w 0x5c002817f0112 0x30d2008c0230006 0x2eb418c84871132 0x1a743be83dd0f1a) (w 0x143b9877f0ef2 0x26fc0f7837a803b 0x278c28785511086 0x77c0d3811f09fa))) (q (q (w 0x44405b8343001a 0x7ac08c831b01f6 0x3f40018a6f002e 0xb40118011003a) (w 0x760028a8a8023 0x92c45640238022 0x316c17885bd107e 0x1e4c4bd87e70fae)) (q (w 0x4400080430a62 0xb40118a6f007e 0x8e0088bfb0006 0x1a9418c82631159) (w 0x1e4c4bd87e70fae 0x44000890d0a62 0x460088bfb0046 0xc0cd80430029))))) (q (q (q (q (w 0x24c3f24023802e 0x110c01185310f26 0x66c00a83ef097e 0x8e00b80110006) (w 0xc002805100b1 0x1e045ab402d8022 0x1b8c3c68bad091e 0xec00280010efa)) (q (w 0xffc16880788063 0x2bdc5718b570526 0xb34327855f091e 0x2d5a01ac84b0f2a) (w 0x3142af848f05ae 0x1e5c37281190f4e 0x3f40018a6f0076 0x17dc03a81a6807b))) (q (q (w 0x2dc301800d0526 0xb5c07d83390222 0x4641b280c50636 0x3f4537800103d6) (w 0x53401d8035007a 0x5c01680030062 0x46407d86488063 0x48c00f80fd066a)) (q (w 0x1e2c01c8807062e 0xb401886f90f4a 0x7e00180050076 0x394364886900f1) (w 0x181c3758855032e 0x25ec3f38a85115e 0x1f943eb86a504c6 0x7c48685310f26)))) (q (q (q (w 0x5c00080110046 0xdc0ad40118006 0x2ddc0f381570e5a 0x140b5804d0002) (w 0x15400fc1690006 0x8c00a82948047 0x5a400b801f0076 0x8e021801f8022)) (q (w 0x6a016cb85003d 0xb4537803f0a62 0x440b580230006 0x38a00dc01f000a) (w 0x6c00f80111406 0x342be810c8023 0x4c4013888d1232 0x940be8983024a))) (q (q (w 0x2c02481a1020a 0x5c007802b0052 0x89200dc0030022 0x4bc075860d0d0e) (w 0x190c39887db0166 0xf54459862d0c96 0x1e403383ff0952 0x1e5418c804f0036)) (q (w 0xec42582290c9e 0x3c0158029128e 0x6e0088003002e 0x314406c401d803a) (w 0x135411e8b211086 0x78c0b384c50096 0x29b409984f914ea 0xbc0828b03027a)))))) (q (q (q (q (w 0x268a00fc213002e 0x28bc1c7884308de 0x840ae80af0a1a 0x400f8b8509f2) (w 0x84c0088017001e 0x3e00d8003003a 0x740078a6f1709 0x2a007c0030036)) (q (w 0x16002816b0052 0x944c180cb0359 0x2e0248001020a 0x24a462d8ad90fad) (w 0x2c03c87930812 0x20c200dc005094a 0x6c033852d038e 0x1294015800b00f2))) (q (q (w 0x44001800f000a 0x10cc009400b928e 0x119c0928b67001a 0x140d08017004a) (w 0x6da006c0110006 0x3dc58e80fb0116 0x26431c8261030e 0x48c0c68a89042a)) (q (w 0x193c3ca83ff091e 0xec166884b062e 0x1402480170a66 0x1e40018011001e) (w 0xca006c00b001a 0x2c0068169002a 0x2e00780170002 0x240038aed02b1)))) (q (q (w 0xa407e821f02d2 0x5c00281a10016 0x2e14002c0110006 0x1f64224864c800f) (w 0x1f9c3eb8045091e 0x14c43c986eb0b7a 0x1c27c8001121a 0x5c008800f000a)) (q (w 0x10d458983f68003 0x40b4802b08d6 0x44007800709f2 0xc8003002e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h59 h61 h76 h95 h97 h103 h117 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2396177 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4127 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),Z2080,Z3613⟩,⟨Z328,Z1222,Z2329,Z3866⟩,⟨Z555,(R Z1443 u76 76),Z2682,Z3964⟩,⟨Z789,(R u34 Z1810 34),(R (R Z3119 u123 123) u128 128),Z4042⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4148 u121 121),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1070 u93 93),(R u98 Z2157 98),Z3670⟩,⟨Z399,(R Z1282 u93 93),(R (R Z2379 u109 109) u126 126),Z3903⟩,⟨Z626,Z1513,(R u117 Z2783 117),Z3982⟩,⟨Z818,(R Z1875 u53 53),Z3331,(R Z4061 u93 93)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1120 82),(R (R Z2222 u111 111) u123 123),Z3758⟩,⟨(R u65 Z440 65),Z1341,(R Z2487 u128 128),(R Z3923 u76 76)⟩,⟨Z718,Z1644,Z2897,Z4005⟩,⟨(R u18 Z894 18),Z1955,Z3456,(R Z4079 u103 103)⟩⟩,⟨⟨(R Z270 u2 2),Z1182,Z2250,Z3823⟩,⟨Z516,Z1401,Z2623,Z3943⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1737 98),Z2969,(R Z4024 u109 109)⟩,⟨Z950,Z2031,Z3525,(R Z4110 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4132 u109 109) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1007 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3617⟩,⟨Z334,Z1226,Z2333,Z3875⟩,⟨(R Z559 u76 76),(R (R Z1469 u31 31) u61 61),Z2697,(R Z3969 u103 103)⟩,⟨Z793,(R u98 Z1827 98),(R (R Z3198 u61 61) u64 64),(R Z4047 u121 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4152 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1082 18),Z2170,Z3716⟩,⟨Z404,(R u18 Z1299 18),(R (R Z2458 u47 47) u64 64),(R Z3908 u109 109)⟩,⟨Z633,Z1540,(R u63 (R u55 Z2814 55) 63),(R Z3986 u93 93)⟩,⟨(R Z825 u76 76),(R u34 Z1911 34),Z3341,Z4065⟩⟩,⟨⟨(R u1 Z213 1),Z1130,Z2228,Z3763⟩,⟨(R u65 Z449 65),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),(R (R Z3928 u76 76) u103 103)⟩,⟨Z722,(R (R Z1654 u95 95) u128 128),(R (R Z2907 u119 119) u128 128),(R Z4011 u121 121)⟩,⟨(R u82 Z903 82),(R u55 Z1970 55),Z3463,Z4087⟩⟩,⟨⟨Z282,Z1199,Z2257,Z3837⟩,⟨Z520,Z1411,(R (R Z2641 u119 119) u123 123),Z3947⟩,⟨Z777,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2978,Z4028⟩,⟨Z962,Z2054,Z3561,(R Z4114 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4137,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),(R u34 Z2126 34),Z3632⟩,⟨(R Z349 u103 103),Z1234,Z2341,Z3881⟩,⟨Z587,Z1500,(R u125 (R u117 Z2735 117) 125),Z3973⟩,⟨Z797,(R u98 Z1837 98),Z3317,(R Z4051 u93 93)⟩⟩,⟨⟨⟨Z159,(R Z4157 u126 126),Z159,Z159⟩,(R u18 Z1095 18),(R (R Z2195 u47 47) u59 59),Z3724⟩,⟨(R u1 Z414 1),(R u82 Z1319 82),Z2472,Z3914⟩,⟨Z645,(R (R Z1551 u93 93) u126 126),(R u63 (R u55 Z2826 55) 63),(R Z3993 u103 103)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1924 34),Z3399,Z4070⟩⟩,⟨⟨(R u65 Z232 65),(R u55 Z1145 55),Z2233,Z3773⟩,⟨Z460,(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),(R Z3933 u76 76)⟩,⟨(R Z746 u47 47),(R u34 (R u1 Z1663 1) 34),(R Z2911 u128 128),(R Z4015 u126 126)⟩,⟨(R u82 Z910 82),Z2011,Z3489,Z4099⟩⟩,⟨⟨Z304,Z1211,(R Z2273 u76 76),Z3849⟩,⟨Z525,Z1421,(R (R Z2646 u119 119) u123 123),Z3952⟩,⟨Z781,Z1763,Z3071,(R Z4033 u126 126)⟩,⟨Z967,(R Z2058 u103 103),Z3575,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4142,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1052,(R u98 Z2145 98),Z3641⟩,⟨Z379,Z1248,Z2368,Z3899⟩,⟨Z621,Z1504,Z2753,(R Z3978 u121 121)⟩,⟨Z811,(R u98 Z1841 98),Z3323,(R Z4056 u93 93)⟩⟩,⟨⟨⟨Z194,(R Z4165 u121 121),Z194,Z194⟩,(R u82 Z1113 82),Z2205,Z3739⟩,⟨(R u1 Z423 1),(R u82 Z1329 82),(R (R Z2482 u111 111) u128 128),(R Z3918 u76 76)⟩,⟨Z671,(R (R Z1629 u31 31) u64 64),(R u55 Z2863 55),(R Z3997 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1943 98),Z3424,Z4075⟩⟩,⟨⟨Z244,(R (R Z1177 u95 95) u119 119),Z2240,Z3810⟩,⟨(R (R Z509 u66 66) u76 76),Z1395,Z2594,(R Z3938 u76 76)⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1719 34),(R (R Z2935 u59 59) u61 61),Z4019⟩,⟨Z917,Z2018,Z3498,(R Z4105 u103 103)⟩⟩,⟨⟨Z310,Z1215,(R (R Z2297 u47 47) u61 61),Z3860⟩,⟨Z536,Z1429,Z2678,Z3959⟩,⟨Z785,Z1792,(R (R Z3094 u59 59) u64 64),(R Z4038 u103 103)⟩,⟨(R u18 Z974 18),(R Z2062 u103 103),Z3591,(R Z4123 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4129 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),Z2083,Z3614⟩,⟨Z329,Z1223,Z2330,Z3868⟩,⟨Z556,(R Z1444 u76 76),Z2690,(R Z3965 u93 93)⟩,⟨Z790,(R u34 Z1813 34),(R (R Z3120 u123 123) u128 128),Z4043⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4149,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,(R u98 Z2158 98),Z3680⟩,⟨Z400,(R (R Z1286 u93 93) u121 121),(R (R Z2380 u109 109) u126 126),Z3904⟩,⟨Z628,Z1515,Z2795,Z3983⟩,⟨Z819,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3333,(R (R Z4062 u93 93) u121 121)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1121 82),Z2223,Z3759⟩,⟨(R u65 Z443 65),(R (R Z1363 u31 31) u59 59),Z2488,(R (R Z3924 u76 76) u93 93)⟩,⟨Z719,Z1646,Z2898,Z4006⟩,⟨(R u18 (R Z900 u2 2) 18),(R u55 Z1961 55),Z3458,Z4081⟩⟩,⟨⟨Z275,Z1190,Z2252,Z3830⟩,⟨Z517,Z1403,Z2624,Z3944⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1739 98),Z2971,Z4025⟩,⟨Z952,Z2051,Z3546,(R (R Z4111 u103 103) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4133,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1008 82),Z2117,Z3618⟩,⟨Z340,Z1228,Z2335,Z3876⟩,⟨(R Z560 u76 76),(R (R Z1470 u31 31) u61 61),Z2699,Z3970⟩,⟨Z794,(R u98 Z1828 98),(R (R Z3199 u61 61) u64 64),Z4048⟩⟩,⟨⟨⟨Z139,Z4154,Z139,Z139⟩,(R u18 Z1083 18),Z2174,Z3718⟩,⟨Z405,(R u18 Z1303 18),(R (R Z2459 u47 47) u64 64),Z3909⟩,⟨Z634,(R (R Z1548 u93 93) u126 126),(R u63 (R u55 Z2815 55) 63),Z3987⟩,⟨(R Z828 u76 76),(R u34 Z1917 34),Z3375,(R Z4067 u103 103)⟩⟩,⟨⟨(R u65 Z221 65),(R u55 Z1133 55),Z2229,Z3764⟩,⟨(R u65 Z450 65),Z1370,(R u34 (R u18 Z2557 18) 34),(R Z3929 u76 76)⟩,⟨Z723,(R (R Z1655 u95 95) u128 128),(R Z2908 u119 119),(R Z4012 u121 121)⟩,⟨(R u82 Z906 82),(R u55 Z1974 55),Z3465,Z4091⟩⟩,⟨⟨(R Z296 u66 66),Z1202,Z2261,Z3840⟩,⟨Z521,Z1412,(R (R Z2642 u119 119) u123 123),(R Z3949 u103 103)⟩,⟨Z778,Z1746,Z2989,Z4030⟩,⟨Z963,Z2055,Z3564,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4138 u121 121),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1012 82),(R u34 Z2128 34),Z3633⟩,⟨Z353,Z1235,Z2343,(R Z3895 u76 76)⟩,⟨Z588,Z1501,(R u125 (R u117 Z2743 117) 125),Z3974⟩,⟨Z805,(R u98 Z1838 98),Z3318,(R (R Z4053 u93 93) u103 103)⟩⟩,⟨⟨⟨Z161,(R Z4162 u121 121),Z161,Z161⟩,(R u82 Z1103 82),(R (R Z2196 u47 47) u59 59),Z3733⟩,⟨(R u1 Z417 1),(R u82 Z1323 82),Z2474,(R Z3915 u121 121)⟩,⟨Z646,Z1606,Z2859,(R Z3994 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),Z3413,Z4071⟩⟩,⟨⟨(R u65 Z233 65),(R u55 Z1148 55),Z2235,Z3774⟩,⟨Z471,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),(R Z3934 u76 76)⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2922,(R Z4016 u126 126)⟩,⟨(R u82 Z912 82),Z2013,Z3491,(R Z4101 u126 126)⟩⟩,⟨⟨Z307,Z1212,(R Z2275 u76 76),Z3854⟩,⟨Z529,Z1424,Z2647,Z3955⟩,⟨Z782,Z1764,Z3087,(R Z4034 u93 93)⟩,⟨Z970,(R Z2059 u103 103),Z3578,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4145,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u117 Z1053 117),(R u98 Z2148 98),Z3651⟩,⟨Z388,Z1256,Z2370,Z3900⟩,⟨Z622,Z1506,Z2773,Z3979⟩,⟨Z812,Z1852,Z3325,(R Z4057 u93 93)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4166 u121 121) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1114 82),(R (R Z2217 u111 111) u123 123),Z3741⟩,⟨(R u1 Z424 1),(R u82 Z1331 82),(R (R Z2484 u111 111) u128 128),(R Z3919 u76 76)⟩,⟨Z694,(R (R Z1630 u31 31) u64 64),(R u55 Z2865 55),(R Z3998 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1944 98),Z3434,(R Z4076 u121 121)⟩⟩,⟨⟨Z249,(R (R Z1179 u95 95) u119 119),Z2241,Z3813⟩,⟨Z512,Z1397,(R u55 Z2595 55),(R (R Z3939 u76 76) u126 126)⟩,⟨Z755,(R u34 (R Z1729 u2 2) 34),(R (R Z2938 u59 59) u61 61),Z4020⟩,⟨Z940,Z2019,Z3505,(R Z4106 u103 103)⟩⟩,⟨⟨Z315,Z1216,(R (R Z2299 u47 47) u61 61),Z3861⟩,⟨Z550,Z1433,Z2679,(R Z3960 u126 126)⟩,⟨Z786,(R (R Z1794 u97 97) u103 103),(R (R Z3096 u59 59) u64 64),Z4039⟩,⟨(R u18 Z981 18),Z2064,Z3593,(R Z4124 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4130 u109 109) u121 121),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),Z2088,Z3615⟩,⟨Z331,Z1224,Z2331,Z3873⟩,⟨Z557,(R Z1445 u76 76),Z2691,Z3966⟩,⟨Z791,Z1824,(R (R Z3122 u123 123) u128 128),Z4044⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4150,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1077 18),(R u98 Z2160 98),Z3688⟩,⟨Z401,(R u18 Z1293 18),Z2435,(R Z3906 u103 103)⟩,⟨Z630,Z1516,(R Z2805 u126 126),Z3984⟩,⟨Z823,Z1905,Z3337,(R Z4063 u93 93)⟩⟩,⟨⟨(R u1 Z211 1),Z1126,Z2224,Z3760⟩,⟨(R u65 Z446 65),(R (R Z1364 u31 31) u59 59),(R Z2511 u53 53),(R Z3925 u76 76)⟩,⟨Z720,Z1649,Z2904,Z4009⟩,⟨(R u82 Z901 82),(R u55 Z1964 55),Z3460,(R Z4083 u109 109)⟩⟩,⟨⟨Z276,Z1191,Z2254,Z3833⟩,⟨Z518,Z1404,Z2630,(R Z3945 u93 93)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1740 98),Z2972,Z4026⟩,⟨Z960,Z2052,Z3553,(R Z4112 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4134,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1009 82),(R u34 Z2122 34),Z3619⟩,⟨Z343,Z1229,Z2337,Z3878⟩,⟨(R Z562 u76 76),(R (R Z1471 u31 31) u61 61),(R u125 (R u117 Z2731 117) 125),(R Z3971 u109 109)⟩,⟨Z795,(R u98 Z1829 98),(R (R Z3200 u61 61) u64 64),(R Z4049 u126 126)⟩⟩,⟨⟨⟨Z146,(R Z4155 u121 121),Z146,Z146⟩,(R u18 Z1089 18),(R (R Z2191 u47 47) u59 59),Z3719⟩,⟨Z406,Z1311,(R (R Z2460 u47 47) u64 64),Z3911⟩,⟨Z637,(R (R Z1549 u93 93) u126 126),(R u63 (R u55 Z2823 55) 63),Z3988⟩,⟨(R Z829 u76 76),(R u34 Z1918 34),Z3380,Z4068⟩⟩,⟨⟨(R u65 Z225 65),(R u55 Z1139 55),Z2230,Z3765⟩,⟨(R u65 Z452 65),Z1381,(R u34 (R u18 Z2560 18) 34),(R (R Z3930 u76 76) u109 109)⟩,⟨Z724,(R (R Z1656 u95 95) u128 128),(R (R Z2909 u119 119) u128 128),Z4013⟩,⟨(R u82 Z907 82),(R u55 Z1977 55),Z3467,Z4095⟩⟩,⟨⟨(R Z298 u66 66),Z1205,Z2266,Z3841⟩,⟨Z522,Z1413,(R Z2643 u119 119),Z3950⟩,⟨Z779,Z1751,Z3007,(R Z4031 u121 121)⟩,⟨Z964,Z2056,Z3572,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4139,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,(R u34 Z2131 34),Z3635⟩,⟨Z377,Z1236,Z2345,Z3896⟩,⟨Z589,Z1502,(R u125 (R u117 Z2744 117) 125),Z3975⟩,⟨Z806,(R u98 Z1839 98),Z3319,(R Z4054 u93 93)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4163,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z1107 82),Z2198,Z3735⟩,⟨(R u1 Z420 1),(R u82 Z1325 82),Z2476,Z3916⟩,⟨(R (R Z669 u93 93) u109 109),Z1617,(R u55 Z2860 55),Z3995⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),Z3415,Z4072⟩⟩,⟨⟨(R u65 Z237 65),Z1156,Z2236,Z3794⟩,⟨(R Z484 u2 2),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),(R Z3936 u76 76)⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R (R Z2933 u59 59) u61 61),Z4017⟩,⟨(R u82 Z914 82),Z2015,Z3495,(R Z4103 u103 103)⟩⟩,⟨⟨Z308,Z1213,Z2283,Z3858⟩,⟨Z530,Z1425,Z2667,Z3957⟩,⟨Z783,Z1769,(R (R Z3092 u59 59) u64 64),Z4035⟩,⟨(R u18 Z971 18),(R Z2060 u103 103),Z3579,(R Z4121 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4146,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u117 Z1059 117),(R u98 Z2151 98),Z3656⟩,⟨Z394,Z1259,(R (R Z2376 u109 109) u126 126),Z3901⟩,⟨Z624,Z1509,(R Z2776 u53 53),(R Z3980 u126 126)⟩,⟨Z813,Z1854,Z3327,(R Z4058 u93 93)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4167 u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1115 82),(R (R Z2219 u111 111) u123 123),Z3745⟩,⟨(R u1 Z426 1),(R u82 Z1332 82),(R (R Z2485 u111 111) u128 128),(R Z3921 u76 76)⟩,⟨Z695,(R (R Z1631 u31 31) u64 64),(R u55 Z2866 55),Z3999⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),Z3439,Z4077⟩⟩,⟨⟨Z261,(R (R Z1180 u95 95) u119 119),Z2242,Z3816⟩,⟨Z513,Z1398,Z2598,Z3940⟩,⟨Z761,(R u98 Z1735 98),Z2965,(R Z4022 u103 103)⟩,⟨Z948,Z2020,Z3521,(R Z4107 u103 103)⟩⟩,⟨⟨Z318,Z1217,(R (R Z2300 u47 47) u61 61),Z3863⟩,⟨Z551,Z1438,Z2680,Z3962⟩,⟨Z787,(R (R Z1795 u97 97) u103 103),Z3117,(R Z4040 u109 109)⟩,⟨(R u18 Z983 18),Z2070,Z3595,(R Z4125 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4131 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1000 82),Z2094,Z3616⟩,⟨Z332,Z1225,Z2332,Z3874⟩,⟨Z558,(R Z1446 u76 76),Z2696,Z3967⟩,⟨Z792,(R u98 Z1826 98),Z3196,Z4046⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4151 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1081 18),(R u98 Z2163 98),Z3704⟩,⟨Z403,(R u18 Z1297 18),(R (R Z2456 u47 47) u64 64),Z3907⟩,⟨Z632,Z1538,(R u63 (R u55 Z2811 55) 63),(R Z3985 u93 93)⟩,⟨(R Z824 u76 76),(R u34 Z1906 34),Z3339,(R (R Z4064 u93 93) u126 126)⟩⟩,⟨⟨(R u1 Z212 1),Z1129,Z2226,Z3762⟩,⟨(R u65 Z447 65),(R (R Z1366 u31 31) u59 59),(R (R Z2538 u97 97) u121 121),(R Z3926 u76 76)⟩,⟨Z721,(R Z1653 u95 95),(R (R Z2906 u119 119) u128 128),Z4010⟩,⟨(R u82 Z902 82),(R u55 Z1968 55),Z3462,Z4085⟩⟩,⟨⟨Z277,Z1196,Z2255,Z3835⟩,⟨Z519,Z1406,Z2636,Z3946⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1742 98),Z2977,Z4027⟩,⟨Z961,Z2053,Z3560,(R (R Z4113 u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4135,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1010 82),(R u34 Z2125 34),Z3620⟩,⟨(R Z348 u103 103),Z1231,Z2339,Z3879⟩,⟨Z574,(R (R Z1473 u31 31) u61 61),(R u117 Z2733 117),Z3972⟩,⟨Z796,(R u98 Z1836 98),(R (R Z3201 u61 61) u64 64),(R Z4050 u93 93)⟩⟩,⟨⟨⟨Z158,Z4156,Z158,Z158⟩,(R u18 Z1094 18),(R (R Z2193 u47 47) u59 59),Z3722⟩,⟨(R u1 Z408 1),(R u82 Z1316 82),(R Z2461 u64 64),Z3912⟩,⟨Z638,(R (R Z1550 u93 93) u126 126),(R u63 (R u55 Z2824 55) 63),Z3991⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),Z3395,(R Z4069 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),(R u55 Z1142 55),Z2231,Z3767⟩,⟨Z459,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),(R Z3931 u76 76)⟩,⟨Z735,(R (R Z1657 u95 95) u128 128),(R (R Z2910 u119 119) u128 128),Z4014⟩,⟨(R u82 Z909 82),(R Z1980 u47 47),Z3488,(R Z4097 u121 121)⟩⟩,⟨⟨Z300,Z1210,(R Z2271 u76 76),Z3848⟩,⟨Z524,Z1414,(R (R Z2645 u119 119) u123 123),(R Z3951 u109 109)⟩,⟨Z780,Z1754,(R (R Z3016 u121 121) u126 126),Z4032⟩,⟨Z966,Z2057,Z3574,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4140 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1046 u53 53),(R u34 Z2137 34),Z3639⟩,⟨Z378,Z1239,Z2351,Z3897⟩,⟨Z618,Z1503,(R (R u117 Z2749 117) u119 119),Z3977⟩,⟨Z807,(R u98 Z1840 98),Z3321,(R (R Z4055 u93 93) u109 109)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),(R Z4164 u126 126),(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,(R u82 Z1108 82),Z2200,Z3737⟩,⟨(R u1 Z421 1),(R u82 Z1328 82),Z2479,(R Z3917 u126 126)⟩,⟨(R (R Z670 u93 93) u109 109),(R (R Z1628 u31 31) u64 64),(R u55 Z2862 55),Z3996⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1942 98),Z3417,Z4073⟩⟩,⟨⟨(R u65 Z238 65),Z1161,Z2239,Z3800⟩,⟨Z491,Z1394,(R u98 (R u82 Z2587 82) 98),(R (R Z3937 u76 76) u121 121)⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R (R Z2934 u59 59) u61 61),(R Z4018 u93 93)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2016,Z3496,(R (R Z4104 u103 103) u109 109)⟩⟩,⟨⟨Z309,Z1214,Z2294,Z3859⟩,⟨Z531,Z1427,Z2670,(R Z3958 u121 121)⟩,⟨Z784,Z1780,(R (R Z3093 u59 59) u64 64),Z4036⟩,⟨(R u18 Z972 18),(R Z2061 u103 103),Z3589,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z4147 u121 121),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u117 Z1065 117),(R u98 Z2154 98),Z3661⟩,⟨Z396,Z1264,(R (R Z2378 u109 109) u126 126),(R Z3902 u93 93)⟩,⟨Z625,Z1510,(R u117 Z2782 117),Z3981⟩,⟨Z817,Z1867,Z3328,(R Z4059 u93 93)⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1119 82),(R (R Z2221 u111 111) u123 123),Z3756⟩,⟨(R u65 Z434 65),Z1337,(R (R Z2486 u111 111) u128 128),(R Z3922 u76 76)⟩,⟨Z705,Z1643,(R u55 Z2869 55),Z4000⟩,⟨(R u18 Z890 18),(R u98 Z1949 98),Z3452,(R Z4078 u126 126)⟩⟩,⟨⟨Z262,(R (R Z1181 u95 95) u119 119),Z2243,Z3817⟩,⟨Z515,Z1400,(R u55 Z2600 55),Z3942⟩,⟨(R Z771 u95 95),(R u98 Z1736 98),Z2966,Z4023⟩,⟨Z949,Z2021,Z3524,(R Z4108 u103 103)⟩⟩,⟨⟨Z320,Z1218,(R (R Z2302 u47 47) u61 61),Z3864⟩,⟨Z554,(R Z1441 u76 76),Z2681,Z3963⟩,⟨Z788,(R u34 Z1803 34),(R (R Z3118 u123 123) u128 128),Z4041⟩,⟨(R u18 Z985 18),Z2076,Z3596,(R Z4126 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
