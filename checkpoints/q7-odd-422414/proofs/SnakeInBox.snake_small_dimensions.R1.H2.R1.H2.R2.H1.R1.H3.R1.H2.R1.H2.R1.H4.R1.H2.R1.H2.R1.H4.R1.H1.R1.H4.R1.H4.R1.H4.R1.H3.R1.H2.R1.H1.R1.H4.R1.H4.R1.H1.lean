import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2524367 : Store4 := (node (node (node (node (node (lf 90119) (lf 4094107701) (lf 193520556802136) (lf 90119)) (node (lf 1812111379) (lf 103366643826842) (lf 8121131097) (lf 1812111379)) (node (lf 120407194820747) (lf 6107537483) (lf 3375425) (lf 120407194820747)) (node (lf 3825606697) (lf 14094483606) (lf 86871619387416) (lf 3825606697))) (node (node (lf 13355835527) (lf 3825655831) (lf 1630375) (lf 13355835527)) (node (lf 1237015) (lf 106115557187765) (lf 139104597409980) (lf 1237015)) (node (lf 1302559) (lf 15906611405) (lf 3162451) (lf 1302559)) (node (lf 11544125578) (lf 136904298930377) (lf 136349911810076) (lf 11544125578))) (node (node (lf 13624270987) (lf 66524816023607) (lf 15906472108) (lf 13624270987)) (node (lf 12282224791) (lf 9298010295745849426076) (lf 3522833) (lf 12282224791)) (node (lf 12953313425) (lf 123159329734800) (lf 3260771) (lf 12953313425)) (node (lf 166029477363750) (lf 53332555816989) (lf 136351656640566) (lf 166029477363750))) (node (node (lf 139279) (lf 136902151184537) (lf 139104933028083) (lf 139279)) (node (lf 50029859659795) (lf 1630279) (lf 3162407) (lf 50029859659795)) (node (lf 434217) (lf 7852433491) (lf 3391869) (lf 434217)) (node (lf 32439284441139) (lf 139103053766813) (lf 136354072559706) (lf 32439284441139)))) (node (node (node (lf 1204359) (lf 12416622771) (lf 123709823844560) (lf 1204359)) (node (lf 14161191059) (lf 35738222026805) (lf 136904835801273) (lf 14161191059)) (node (lf 6862900449933387776138) (lf 13691871370) (lf 3522881) (lf 6862900449933387776138)) (node (lf 11342766217) (lf 66526963769369) (lf 1245208) (lf 11342766217))) (node (node (lf 13745036271623) (lf 101717107957927) (lf 136355079848104) (lf 13745036271623)) (node (lf 87421443301523) (lf 103916399665309) (lf 3162371) (lf 87421443301523)) (node (lf 157232243326990) (lf 183623811153990) (lf 3359067) (lf 157232243326990)) (node (lf 3288702989) (lf 12765561280206010400794) (lf 105563719991326) (lf 3288702989))) (node (node (lf 7453250302387237781643) (lf 106115288719541) (lf 134706483716307) (lf 7453250302387237781643)) (node (lf 48929945346057) (lf 175926223011896) (lf 3391773) (lf 48929945346057)) (node (lf 15100780697) (lf 63228026183699) (lf 3539307) (lf 15100780697)) (node (lf 1450033) (lf 68725987057749) (lf 123157785346106) (lf 1450033))) (node (node (lf 122887) (lf 9150449853405433495704) (lf 139104664576181) (lf 122887)) (node (lf 50031738707987) (lf 1630343) (lf 3408175) (lf 50031738707987)) (node (lf 1482925) (lf 14832804051) (lf 3383707) (lf 1482925)) (node (lf 133603213615283) (lf 123709890863261) (lf 138553498501216) (lf 133603213615283)))) (node (node (node (lf 1006706695) (lf 12685090997) (lf 1908963) (lf 1006706695)) (node (lf 12013756563) (lf 68723570860085) (lf 1121530463204868280) (lf 12013756563)) (node (lf 51131384569877) (lf 7315529805) (lf 3293509) (lf 51131384569877)) (node (lf 15637881001) (lf 14564368537) (lf 86871887822876) (lf 15637881001))) (node (node (lf 2885787659) (lf 101167352135846) (lf 199018181902378) (lf 2885787659)) (node (lf 100615582834823) (lf 139100906021021) (lf 3293443) (lf 100615582834823)) (node (lf 87421510402190) (lf 1712209) (lf 3539291) (lf 87421510402190)) (node (lf 12684992683) (lf 121510733439131) (lf 136350046027806) (lf 12684992683))) (node (node (lf 95118293082253) (lf 106115288719513) (lf 134156727894226) (lf 95118293082253)) (node (lf 14563877015) (lf 12953559217) (lf 3440927) (lf 14563877015)) (node (lf 12953264273) (lf 14295916691) (lf 3309941) (lf 12953264273)) (node (lf 4362477585) (lf 123709890978005) (lf 138550948364346) (lf 4362477585))) (node (node (lf 79174434898054) (lf 1414163272303001642) (lf 1117027414004367540) (lf 79174434898054)) (node (lf 102814874558611) (lf 14564270279) (lf 3162419) (lf 102814874558611)) (node (lf 3691307015) (lf 14564368533) (lf 100065222246416) (lf 3691307015)) (node (lf 133602945163411) (lf 9298167940976811344076) (lf 136355683172466) (lf 133602945163411)))) (node (node (node (lf 11208302727) (lf 9002857885867424759956) (lf 15637995687) (lf 11208302727)) (node (lf 1220629) (lf 68723839311917) (lf 1711436585662906428) (lf 1220629)) (node (lf 14832345243) (lf 14832738507) (lf 3408207) (lf 14832345243)) (node (lf 3959775243) (lf 16711885001) (lf 119857237147676) (lf 3959775243))) (node (node (lf 10403029131) (lf 100617260679318) (lf 1639378441399271468) (lf 10403029131)) (node (lf 10671546515) (lf 139101174472877) (lf 3514795) (lf 10671546515)) (node (lf 15100797085) (lf 123709085556881) (lf 3490145) (lf 15100797085)) (node (lf 15906250925) (lf 120410617757850) (lf 119858981978166) (lf 15906250925))) (node (node (lf 1171471) (lf 136901614297241) (lf 133605831098546) (lf 1171471)) (node (lf 50029859676187) (lf 1679561) (lf 3178789) (lf 50029859676187)) (node (lf 864778000343957648) (lf 16309182611) (lf 3449251) (lf 864778000343957648)) (node (lf 97318323159184) (lf 139103053766869) (lf 136352327729216) (lf 97318323159184))) (node (node (lf 1187857) (lf 103916399648939) (lf 991287) (lf 1187857)) (node (lf 120409073885339) (lf 15638143177) (lf 3391803) (lf 120409073885339)) (node (lf 100066833784966) (lf 14564253847) (lf 1179664) (lf 100066833784966)) (node (lf 1089973376486105234) (lf 9298154428528259072156) (lf 1089973376486105234) (lf 1089973376486105234))))) (node (node (node (node (lf 155655) (lf 3825639445) (lf 193520556802128) (lf 155655)) (node (lf 1812127763) (lf 103366643761306) (lf 8121131065) (lf 1812127763)) (node (lf 120409073901723) (lf 745547) (lf 3408193) (lf 120409073901723)) (node (lf 3288670217) (lf 1777753) (lf 102264782405656) (lf 3288670217))) (node (node (lf 11208417415) (lf 3691405351) (lf 127558517047462) (lf 11208417415)) (node (lf 17044108140563) (lf 106115557187757) (lf 139104597278908) (lf 17044108140563)) (node (lf 1288046537603203086) (lf 14832738445) (lf 3277139) (lf 1288046537603203086)) (node (lf 4094009387) (lf 9150593986187708924056) (lf 138548935098396) (lf 4094009387))) (node (node (lf 11476885643) (lf 35737953542169) (lf 1990771) (lf 11476885643)) (node (lf 12282159239) (lf 9298023808193998979228) (lf 3424537) (lf 12282159239)) (node (lf 15100797073) (lf 123159329702032) (lf 3342691) (lf 15100797073)) (node (lf 166029477363726) (lf 51133398294557) (lf 138550679928886) (lf 166029477363726))) (node (node (lf 2080497675) (lf 136901614182553) (lf 136905641320661) (lf 2080497675)) (node (lf 32437673615371) (lf 179225227747334) (lf 3211559) (lf 32437673615371)) (node (lf 160532187676712) (lf 7852466261) (lf 3416479) (lf 160532187676712)) (node (lf 11289920813158069854226) (lf 139103322218709) (lf 138553095848026) (lf 11289920813158069854226)))) (node (node (node (lf 1204363) (lf 12685058227) (lf 1859683) (lf 1204363)) (node (lf 10403111059) (lf 35738222026797) (lf 136905574121688) (lf 10403111059)) (node (lf 8043492070650799079562) (lf 14631395466) (lf 3547567) (lf 8043492070650799079562)) (node (lf 12416589993) (lf 12691900403601361141784) (lf 133051108442136) (lf 12416589993))) (node (node (lf 900803498022609030) (lf 101717107957911) (lf 199018853187658) (lf 900803498022609030)) (node (lf 100615582834835) (lf 139100906021045) (lf 3187075) (lf 100615582834835)) (node (lf 1288046537603203086) (lf 183623811153934) (lf 3391835) (lf 1288046537603203086)) (node (lf 7315267629) (lf 1558296054712647706) (lf 119857371365406) (lf 7315267629))) (node (node (lf 9887797121270329483274) (lf 101717107974297) (lf 134706483716275) (lf 9887797121270329483274)) (node (lf 10330573028832560988180) (lf 175926223011888) (lf 3522845) (lf 10330573028832560988180)) (node (lf 12953297041) (lf 1522279351851835410) (lf 3260781) (lf 12953297041)) (node (lf 4362477613) (lf 53332555767837) (lf 1523770) (lf 4362477613))) (node (node (lf 253967) (lf 9150449853405299277976) (lf 139104933028053) (lf 253967)) (node (lf 85232590957988797898440714) (lf 5436416071) (lf 3457327) (lf 85232590957988797898440714)) (node (lf 12081004712) (lf 16443416787) (lf 83572547584016) (lf 12081004712)) (node (lf 133602810945683) (lf 139103322218653) (lf 1982578) (lf 133602810945683)))) (node (node (node (lf 2617368583) (lf 16443187381) (lf 15638225095) (lf 2617368583)) (node (lf 14161240211) (lf 68723570860077) (lf 136904768684216) (lf 14161240211)) (node (lf 10478164998020038606868) (lf 5436448781) (lf 3342661) (lf 10478164998020038606868)) (node (lf 8560118009301034123400) (lf 15101272265) (lf 100066027552796) (lf 8560118009301034123400))) (node (node (lf 1812062219) (lf 101167352135830) (lf 1941613) (lf 1812062219)) (node (lf 10268893319) (lf 106115557138589) (lf 3326211) (lf 10268893319)) (node (lf 10671595673) (lf 6510223437) (lf 3318163) (lf 10671595673)) (node (lf 15906218155) (lf 120960977617098) (lf 138549069316126) (lf 15906218155))) (node (node (lf 112711552966797) (lf 136902151184567) (lf 134156727894194) (lf 112711552966797)) (node (lf 14563877013) (lf 12953526449) (lf 3473695) (lf 14563877013)) (node (lf 15100747921) (lf 133605361361107) (lf 3342709) (lf 15100747921)) (node (lf 106114751766673) (lf 123709890977997) (lf 119859653066816) (lf 106114751766673))) (node (node (lf 86871083442314) (lf 1414163272303001626) (lf 1135041812513849524) (lf 86871083442314)) (node (lf 120407060603027) (lf 15638012103) (lf 3309875) (lf 120407060603027)) (node (lf 1324087979945549830) (lf 16443482325) (lf 102264245534736) (lf 1324087979945549830)) (node (lf 133603213598867) (lf 8265136760400524181660) (lf 138554706460786) (lf 133603213598867)))) (node (node (node (lf 13355786375) (lf 1499191) (lf 1859783) (lf 13355786375)) (node (lf 15944596496403) (lf 68723839311901) (lf 1711436585126035516) (lf 15944596496403)) (node (lf 12684861589) (lf 15906480331) (lf 3457359) (lf 12684861589)) (node (lf 483371) (lf 14564270233) (lf 123155772080156) (lf 483371))) (node (node (lf 11476770955) (lf 1515577) (lf 139104127393965) (lf 11476770955)) (node (lf 12282159251) (lf 139101174472861) (lf 3547567) (lf 12282159251)) (node (lf 10671562897) (lf 123709085524113) (lf 3514795) (lf 10671562897)) (node (lf 12684992653) (lf 1810525) (lf 123157516910646) (lf 12684992653))) (node (node (lf 1140973575) (lf 136902151184565) (lf 2007157) (lf 1140973575)) (node (lf 50029725442067) (lf 1745097) (lf 3195173) (lf 50029725442067)) (node (lf 1008893188419813520) (lf 133605361344659) (lf 3187075) (lf 1008893188419813520)) (node (lf 105564995944592) (lf 121510733455517) (lf 138551351017536) (lf 105564995944592))) (node (node (lf 10035389090457605750792) (lf 103916399648923) (lf 942135) (lf 10035389090457605750792)) (node (lf 102815008776339) (lf 14564270217) (lf 3506491) (lf 102815008776339)) (node (lf 1384489) (lf 14497235142) (lf 136349106503696) (lf 1384489)) (node (lf 1482805) (lf 9298167940976408625308) (lf 1482805) (lf 1482805))))) (node (node (node (node (lf 141838208024582) (lf 7852204085) (lf 193520556769360) (lf 141838208024582)) (node (lf 3422773267) (lf 102816283967642) (lf 8120901689) (lf 3422773267)) (node (lf 120409073868947) (lf 6107521035) (lf 3473729) (lf 120409073868947)) (node (lf 11879653543) (lf 53332287332377) (lf 119856968712216) (lf 11879653543))) (node (node (lf 13355901063) (lf 3691405335) (lf 16712016073) (lf 13355901063)) (node (lf 17044108140551) (lf 106115557187741) (lf 139104060407996) (lf 17044108140551)) (node (lf 157232243359766) (lf 8707854109071898132620) (lf 3342675) (lf 157232243359766)) (node (lf 7315234859) (lf 1794139) (lf 100066161770526) (lf 7315234859))) (node (node (lf 13624369291) (lf 35737953443865) (lf 7852679219) (lf 13624369291)) (node (lf 6715326495144419672198) (lf 35738222010417) (lf 3522841) (lf 6715326495144419672198)) (node (lf 15101075615) (lf 1728595) (lf 3359083) (lf 15101075615)) (node (lf 166029477330958) (lf 51133398229021) (lf 105565599039546) (lf 166029477330958))) (node (node (lf 2080497671) (lf 7084382990303170461848) (lf 136905641320629) (lf 2080497671)) (node (lf 50029859659787) (lf 1646791) (lf 3309863) (lf 50029859659787)) (node (lf 1417385) (lf 5973385237) (lf 3506557) (lf 1417385)) (node (lf 102816619602099) (lf 123709890928797) (lf 1835104) (lf 102816619602099)))) (node (node (node (lf 9799024774) (lf 12148170901) (lf 23757471843) (lf 9799024774)) (node (lf 12013723795) (lf 35738222026781) (lf 136905574121656) (lf 12013723795)) (node (lf 8043618171440365453450) (lf 1679437) (lf 3178821) (lf 8043618171440365453450)) (node (lf 15637815465) (lf 15101272277) (lf 136349643374616) (lf 15637815465))) (node (node (lf 900812294652502150) (lf 101717107859607) (lf 199018853187626) (lf 900812294652502150)) (node (lf 10268893331) (lf 103916399599773) (lf 3195139) (lf 10268893331)) (node (lf 10671579287) (lf 183623811121166) (lf 3473755) (lf 10671579287)) (node (lf 7315234829) (lf 1558296054712582170) (lf 123155906297886) (lf 7315234829))) (node (node (lf 95117487743115) (lf 136901614297269) (lf 134706483585203) (lf 95117487743115)) (node (lf 10330573028832560988168) (lf 175926222979120) (lf 3359007) (lf 10330573028832560988168)) (node (lf 15100780689) (lf 14698586323) (lf 3285391) (lf 15100780689)) (node (lf 4362477609) (lf 68725987057741) (lf 133053390143546) (lf 4362477609))) (node (node (lf 87420906365067) (lf 1531963) (lf 139104933028021) (lf 87420906365067)) (node (lf 87421711769747) (lf 5973352521) (lf 3506479) (lf 87421711769747)) (node (lf 1368103) (lf 14832836821) (lf 85771570872336) (lf 1368103)) (node (lf 102816619585683) (lf 139103053717661) (lf 2031736) (lf 102816619585683)))) (node (node (node (lf 2617434119) (lf 12685058197) (lf 1908935) (lf 2617434119)) (node (lf 14161436819) (lf 68723570860061) (lf 2072701) (lf 14161436819)) (node (lf 10478164998020038606860) (lf 7315496973) (lf 3211591) (lf 10478164998020038606860)) (node (lf 1400875) (lf 16711950553) (lf 102265050841116) (lf 1400875))) (node (node (lf 2885902347) (lf 828762948696850582) (lf 8389501005) (lf 2885902347)) (node (lf 12282175639) (lf 139101174472885) (lf 3350935) (lf 12282175639)) (node (lf 10671595665) (lf 6510223433) (lf 3375457) (lf 10671595665)) (node (lf 12685025453) (lf 120960977617050) (lf 102266795671606) (lf 12685025453))) (node (node (lf 774704907479523466) (lf 101717107875993) (lf 134156727763122) (lf 774704907479523466)) (node (lf 1269787) (lf 106115490054320) (lf 3490079) (lf 1269787)) (node (lf 15101075609) (lf 16309248211) (lf 3162487) (lf 15101075609)) (node (lf 106114751733905) (lf 139103322218715) (lf 123158187999296) (lf 106114751733905))) (node (node (lf 86871083442310) (lf 1414163272302936090) (lf 1135043461982617780) (lf 86871083442310)) (node (lf 102814874558603) (lf 13490512009) (lf 3326259) (lf 102814874558603)) (node (lf 12282306727) (lf 16443416725) (lf 119856431841296) (lf 12282306727)) (node (lf 837769598330101906) (lf 9298167940976811344028) (lf 138555109113976) (lf 837769598330101906)))) (node (node (node (lf 10134610055) (lf 3825655859) (lf 1859751) (lf 10134610055)) (node (lf 954862087250813074) (lf 68723570810909) (lf 139104664395965) (lf 954862087250813074)) (node (lf 14832607389) (lf 14832771277) (lf 3490127) (lf 14832607389)) (node (lf 3959775243) (lf 16711884953) (lf 1277980) (lf 3959775243))) (node (node (lf 10403045515) (lf 35737953558581) (lf 16913375436) (lf 10403045515)) (node (lf 100615985488007) (lf 139100905906333) (lf 3244301) (lf 100615985488007)) (node (lf 12953313433) (lf 123159329734856) (lf 3539297) (lf 12953313433)) (node (lf 15906349229) (lf 53332555817037) (lf 1490998) (lf 15906349229))) (node (node (lf 2080514063) (lf 136901614280857) (lf 68727329415221) (lf 2080514063)) (node (lf 50031738724379) (lf 1745101) (lf 3309861) (lf 50031738724379)) (node (lf 1008911880251736216) (lf 1089990970819895442) (lf 3219847) (lf 1008911880251736216)) (node (lf 105564995911824) (lf 139103053766861) (lf 123159932829786) (lf 105564995911824))) (node (node (lf 7674638247921714299016) (lf 102816351084699) (lf 205616728391734) (lf 7674638247921714299016)) (node (lf 120407194820755) (lf 8560262142083443769480) (lf 3522875) (lf 120407194820755)) (node (lf 3288670247) (lf 14497235094) (lf 138548129792016) (lf 3288670247)) (node (lf 4094074931) (lf 1843297) (lf 4094074931) (lf 4094074931))))) (node (node (node (node (lf 1138823) (lf 4094074901) (lf 15101305049) (lf 1138823)) (node (lf 5570453523) (lf 1548349) (lf 136905641238745) (lf 5570453523)) (node (lf 120409073868939) (lf 120410282221707) (lf 3506497) (lf 120409073868939)) (node (lf 12416524455) (lf 53332287234073) (lf 123155503644696) (lf 12416524455))) (node (node (lf 13356032135) (lf 3691307031) (lf 16712016041) (lf 13356032135)) (node (lf 30238650343447) (lf 139101174472891) (lf 1139544861982818492) (lf 30238650343447)) (node (lf 157232243359758) (lf 5436432399) (lf 3211609) (lf 157232243359758)) (node (lf 4094042157) (lf 1558296054712647754) (lf 102265185058846) (lf 4094042157))) (node (node (lf 13624500363) (lf 66524816023577) (lf 7718199347) (lf 13624500363)) (node (lf 1253401) (lf 1441187618913452080) (lf 3293467) (lf 1253401)) (node (lf 12953297049) (lf 63228026200147) (lf 3391851) (lf 12953297049)) (node (lf 166029074677774) (lf 68725718605853) (lf 119859250413626) (lf 166029074677774))) (node (node (lf 2080497671) (lf 9150449853405433594008) (lf 139104664576213) (lf 2080497671)) (node (lf 50031738740763) (lf 13490512007) (lf 3359023) (lf 50031738740763)) (node (lf 1482921) (lf 14564368595) (lf 3539325) (lf 1482921)) (node (lf 133602945179827) (lf 139103322218701) (lf 136354475212896) (lf 133602945179827)))) (node (node (node (lf 1105927) (lf 16443154611) (lf 1982691) (lf 1105927)) (node (lf 14161207443) (lf 68723839311931) (lf 136905573990584) (lf 14161207443)) (node (lf 8043618172539877081226) (lf 5436448843) (lf 3195205) (lf 8043618172539877081226)) (node (lf 12416524425) (lf 16711885013) (lf 138548666662936) (lf 12416524425))) (node (node (lf 1138699) (lf 100617327796375) (lf 199018852991018) (lf 1138699)) (node (lf 10671562903) (lf 139100906021037) (lf 3227907) (lf 10671562903)) (node (lf 10671579279) (lf 183623408467982) (lf 3490139) (lf 10671579279)) (node (lf 11879686315) (lf 1558295504352788506) (lf 1294366) (lf 11879686315))) (node (node (lf 95118293049483) (lf 106115288719529) (lf 133605898215603) (lf 95118293049483)) (node (lf 12416393367) (lf 12953559225) (lf 3408159) (lf 12416393367)) (node (lf 15101075613) (lf 16309199059) (lf 3482023) (lf 15101075613)) (node (lf 3288670225) (lf 68725987057693) (lf 136351925076026) (lf 3288670225))) (node (node (lf 87420906365063) (lf 33539064422427) (lf 1135043461982863540) (lf 87420906365063)) (node (lf 102815008792731) (lf 14027399367) (lf 3522863) (lf 102815008792731)) (node (lf 3691323431) (lf 16443449557) (lf 86871082516496) (lf 3691323431)) (node (lf 133603213631667) (lf 139103053652125) (lf 2064508) (lf 133603213631667)))) (node (node (node (lf 4764917767) (lf 16443220149) (lf 1908903) (lf 4764917767)) (node (lf 7748434236364146507923) (lf 68723839311925) (lf 68727329366077) (lf 7748434236364146507923)) (node (lf 12684861595) (lf 14027432139) (lf 3359055) (lf 12684861595)) (node (lf 3959791659) (lf 15101272217) (lf 105563585773596) (lf 3959791659))) (node (node (lf 9597722763) (lf 101167352037526) (lf 8389500973) (lf 9597722763)) (node (lf 100615985488019) (lf 106115557073053) (lf 3482023) (lf 100615985488019)) (node (lf 12953313437) (lf 6510223377) (lf 3408225) (lf 12953313437)) (node (lf 11879686285) (lf 120960977551514) (lf 105565330604086) (lf 11879686285))) (node (node (lf 918820095555379338) (lf 136901614297257) (lf 1099011914909499570) (lf 918820095555379338)) (node (lf 32437673631771) (lf 178126521466952) (lf 3522847) (lf 32437673631771)) (node (lf 15101075601) (lf 14698569875) (lf 3252619) (lf 15101075601)) (node (lf 105564995944616) (lf 123709890977949) (lf 1572928) (lf 105564995944616))) (node (node (lf 86871016292486) (lf 1414162721943142426) (lf 991347) (lf 86871016292486)) (node (lf 120407060603019) (lf 14564335817) (lf 3359035) (lf 120407060603019)) (node (lf 12282290311) (lf 14564352151) (lf 123154966773776) (lf 12282290311)) (node (lf 1089971177462849682) (lf 9298167940976811278492) (lf 1089971177462849682) (lf 1089971177462849682)))) (node (node (node (lf 11208351879) (lf 3825655847) (lf 15235342503) (lf 11208351879)) (node (lf 954862087519273109) (lf 68723570745373) (lf 139104597410012) (lf 954862087519273109)) (node (lf 8117414155484147122316) (lf 15906513101) (lf 3539279) (lf 8117414155484147122316)) (node (lf 102815948431499) (lf 136904298930389) (lf 133051376877596) (lf 102815948431499))) (node (node (lf 11476787339) (lf 35737953558553) (lf 16913375404) (lf 11476787339)) (node (lf 10671546503) (lf 7084401006900703232156) (lf 3457297) (lf 10671546503)) (node (lf 15100797081) (lf 114912656949392) (lf 3162467) (lf 15100797081)) (node (lf 8707709976289488486540) (lf 68725987057755) (lf 133053121708086) (lf 8707709976289488486540))) (node (node (lf 2080514063) (lf 136902151184553) (lf 13724918087124272185396) (lf 2080514063)) (node (lf 32437673615379) (lf 14228750536) (lf 3326245) (lf 32437673615379)) (node (lf 1008911880117485712) (lf 5973385299) (lf 3375485) (lf 1008911880117485712)) (node (lf 1466419) (lf 121510733389981) (lf 1785946) (lf 1466419))) (node (node (lf 1204243) (lf 103366643826858) (lf 2039929) (lf 1204243)) (node (lf 102815008776331) (lf 1663051) (lf 3350935) (lf 102815008776331)) (node (lf 3825541159) (lf 14497136790) (lf 85772107743256) (lf 3825541159)) (node (lf 7852171315) (lf 1585320401323098192) (lf 7852171315) (lf 7852171315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13322fbc35506f5 0x17e628084cd8ad2 0xb2a2fdc5690a01 0xe242c445fd8bf2) (w 0x4922ffc5ed0bca 0x22c140460181ce 0x142625d85088c07 0x135416684b90a0d)) (q (w 0x181e07385c88c0b 0xb7a304c2f70745 0x15a4273439b8736 0x183626685348c17) (w 0x1846202860f8252 0x13da309c60d0809 0x14cc26e44f78ad2 0x49230ac1630a22))) (q (q (w 0x17ec27346138c26 0x185e11d823289cf 0x135a30cc3550765 0xf042ce44d78976) (w 0x153c269461b8bbe 0xa342ce461d89d6 0x1886059837e8c3f 0x16f2311c0e7024d)) (q (w 0x66c0e1462582ea 0x18a60f9800c8c4f 0x78c26c855b09e1 0x30409844f182c6) (w 0x18b614782c68c57 0xb2317c21308e9 0x10841bf46318032 0x18d630e81268c67)))) (q (q (q (w 0x7d231bc0a70251 0x6cc25046398412 0x13dc280463b8362 0x12dc27581c48c7b) (w 0x190609484d30c7f 0x1152321c39d0925 0x17e4094464588c2 0x158c29b46478596)) (q (w 0x14e2324c4030ac2 0x1936283864b8a76 0x1946165864f8806 0x147228dc54f0a35) (w 0x194e276851d8a76 0x140a32ac60d0805 0x100a32bc5610ac6 0xb2a32cc4b90a72))) (q (q (w 0x14e629c84b90a0e 0x14d432dc5690a51 0x197e25c84fa8cbb 0x133c330c56309f1) (w 0x197e32f852e8cc7 0x199607880f50019 0x199e1f383e305bd 0x13aa1c8c3910735)) (q (w 0x18fc282439b896e 0x13ae0ef8272896f 0xb7a277c4bb09dd 0x158c2b0450587ba) (w 0x12e625c84d48c7f 0x13562d284790b61 0x12d60b184b509bd 0x80e16b82030c29))))) (q (q (q (q (w 0x8e226fc461091d 0x6bc13f46158c66 0xa02334c2a305aa 0x10c13f466b854e) (w 0xfc142466d8502 0x19c630585348cdf 0x3fc339c0fb0019 0x16dc23c85d88ceb)) (q (w 0x16ec23c85e68cef 0x19ee23084528cf3 0x145a33ec4b70595 0x19fe29a85178ad2) (w 0x122a340c5630a55 0x146c269468388c2 0x168a343c32d0d0b 0x4a2344c28f051a))) (q (q (w 0xd441be468b8c0a 0xa840f2827e86a3 0x17a41e385dc8d1b 0x15a42a2468f8b36) (w 0xa540cd82748ad3 0x9a40b382668d23 0x9a60e882cc84cf 0x151225bc4b70599)) (q (w 0x195c16445458bf6 0x82410882808caf 0x1a5628082c88d27 0x136434bc55b0951) (w 0x71a34cc163000a 0x139c165469b8336 0x12a400244e78386 0x158c27444a98956)))) (q (q (q (w 0x9042c644ab89f2 0x40c1da4241847e 0x12ee25d84fc89d3 0xecc27cc3d90a09) (w 0x14161b7847089fb 0x16362528217093d 0x151a217c19b085d 0x10cc25245478ac6)) (q (w 0x1a7e1b984a48d3b 0x1486286855b0a41 0x15e2350c2a70945 0xd541dc46a383a2) (w 0x1a9e1e982de8d4b 0xe02354c2950b2d 0xb7a355c023004e 0xbec16f46ad86da))) (q (q (w 0xe4c16f42fb86de 0xe8416f46af871a 0x1ace0b2826a8d63 0x122c249821308e5) (w 0x1ade1e886a68d6b 0x76e0ee816503b5 0x14320eec20904c9 0x143616b80050d2e)) (q (w 0x1a5e24e821708e9 0xa1235cc1ef0471 0xa8c14146bb83de 0x1afe1b7849e8d7b) (w 0xfda29cc5390801 0xdf21fac3f505ba 0xe4431043f786aa 0x1b061b984508c43)))))) (q (q (q (q (q (w 0x123a361c353076a 0xdf2362c48b0322 0x1f2363c38105e2 0x1002364c31d0646) (w 0xeec365c1250c1a 0xed2366c3b301aa 0x422367c3b90632 0x1162368c09104f6)) (q (w 0x158c26746d383de 0x1b5e33181268dab 0xc0618083050a19 0xdf2182c66304e9) (w 0x6f424f46d9872a 0xecc02283088db7 0xa6c16446dd876a 0x83c22684708dbf))) (q (q (w 0xcac33f83fe8dc3 0x6c17a802c8dc7 0xbd636a852a8037 0x14ae07383ad0c02) (w 0xeb21cfc39f0d61 0x492358c30301b2 0xefc1d646d581ae 0x1b9e32e84008dcb)) (q (w 0x7bc22946e98756 0x1bb61c484008dd7 0x158c377c5370801 0x144c16b45618ac2) (w 0x1bc606a81248a27 0x1bce29e85090dbd 0x961bd802506f9 0x1bc2379c6f30801)))) (q (q (q (w 0x183409346f18c1a 0x1bde1ca84088deb 0x1022324c6490935 0x1be616f8321063e) (w 0x1ba237dc24f0461 0x1b9c1d346fd81ce 0x1c06230849e8dff 0xeb2381c0e704ed)) (q (w 0x144416b470581ce 0x148629082d68a23 0xee2297c53b0a5d 0x17ec294453b820e) (w 0xa9414045298592 0x1c1e02f81268bf7 0x49a384c2e10659 0x123a343c05f0d0e))) (q (q (w 0x624318470b84a6 0x18c61b986968313 0x12258c4b10009 0x12b400244b38966) (w 0x162578004895b 0x58a257c4d902c5 0x13740b144d989b6 0xb5e28782d682c7)) (q (w 0x132223ec55508f9 0x156426144c98ac6 0x12fe2a784be8987 0x1312260c50b0981) (w 0x142c26544c58a16 0x136e2ad853e8997 0x11f226ec55b09c1 0x1574256447d8ab6))))) (q (q (q (q (w 0x13662ae84d8895b 0x1216bc55d05ad 0x15342a040058aae 0x142e2a6854a89c3) (w 0x12c2263c533098d 0x14cc28844b18a66 0x13d627f84f48a1f 0x1b82259c4ff0965)) (q (w 0xba400644ff86d6 0x1462299c0950a23 0x8ac31c45198d02 0x150614682c88a7f) (w 0x6822a5c0430341 0x153614282810362 0x49a2a7c00b0126 0xda4360455585ea))) (q (q (w 0x114c1b584588aaf 0x156e34281268ab3 0x106c1bd455d865e 0xbd41d7438d871a) (w 0x128c0de84408ac7 0xa6614c84b48d2f 0x1162360c3c70d61 0xfc0d046e18816)) (q (w 0x1b5e36b82748e1b 0xcaa387c34508a9 0x1b822adc05f0ab6 0x1bda370c1df068a) (w 0x77c30b431f863e 0x1c4e15384a48e23 0xf4c37b83170c31 0x1c5e1ac83808e2b)))) (q (q (q (w 0x126238cc2e90701 0xd24180471b8c7e 0xd2620a837a8603 0xcba38ec2f50755) (w 0x17e4164471f8a36 0x1c8e15884a28e43 0x127a392c0a106fd 0xdf234bc46b0d2e)) (q (w 0x85c2384727868a 0x1cae01083808e53 0x127e24f87290949 0x69621581a50871) (w 0xe9a21cc5210695 0x19c28645218606 0xfb41f782de80cf 0x1ca6284851e8a1b))) (q (q (w 0x127e24f836d0d7d 0xdfc1bd808f06b9 0x1afe172837e811f 0x1142396c64b0801) (w 0x1cc61b7872f869e 0x1c62397c4670e5d 0xb941bd47338186 0x1cde2b084988e6b)) (q (w 0x1936164864d0801 0x14e239cc2a70505 0xf3c200473b851a 0x1cfe174837e8e7b) (w 0xa14141820b03ed 0x1d0e32a81248e83 0x23a2a7c0950a9d 0x8c23a2c2db05ca))))))) (q (q (q (q (q (q (w 0x1a14195474783de 0x1c7638e81248e93 0xb7a3a5c4b50aa5 0x1cfa3a6c3df07b6) (w 0xb9c1bf474f817e 0x1d4e12982d48ea3 0x19261e782950c91 0x8e411b820903f1)) (q (w 0x1d5605e81770413 0x1d5e172839906fd 0xe3e1cc838f05bd 0x19a3acc0c30e7d) (w 0xdcc35a406780c6 0x1ec06481288eb7 0x1d7614782c88193 0x1d7e1bf8419046d))) (q (q (w 0xb2a3b0c0f30769 0x8b40bc4763851e 0xdfc2118023030e 0x8b620a837e82f3) (w 0x1d96236824d0919 0xb940bcc1790925 0x2ec0f682388ecf 0x1dae126848e8ed3)) (q (w 0x124a3b6c21708e5 0x1dc6213876f84ae 0x129232cc3310cb1 0xd1c18047738876) (w 0xd1e14785388603 0x12623b5c4650ed5 0x109424546578cae 0x14a614785288eeb)))) (q (q (q (w 0xeca3bbc0a70249 0x1c023bcc3210636 0x5dc11b477b87ba 0x1de41c740b18162) (w 0x7bc140477d86aa 0x11940f484548eff 0xe3c3be877a8f03 0x1df615182d48ef7)) (q (w 0xb7a3c1c51f0659 0x1d341db46978d2e 0x143c2a8845e8f0b 0x1e1e18c86ac8aa3) (w 0xdf23a5c74b08bd 0x11423c4c3590176 0xdf23c5c34f08c6 0x82c0fa478d86b2))) (q (q (w 0x1e4600e873e8f1f 0xd723b0c35b0ec1 0x98c249436786ce 0x67434c4793884e) (w 0x1e5616e8440833b 0x8c232fc65f04e9 0x11b4247479783be 0x1e6e23484a28f33)) (q (w 0x124a2aac5550d81 0x6e4250479d84be 0x1e8601b80548f3f 0x12343d1c36f08e5) (w 0x1e9e06e83aa8f4b 0xd1a3d4c0bf0261 0xd941014347877e 0x44c0c081a90626))))) (q (q (q (q (w 0xe5c1bf41a9822a 0xc4e1e786f28407 0x170a1b2c0430019 0xa5424d45c38536) (w 0x1eae1c1837c8de7 0x1eb61c482470c99 0xa5c16482050931 0x72c0e684ae840b)) (q (w 0x38407284b08f5f 0x100c32e83a881c3 0xfa41f282de8753 0x1cee1e0873a8f63) (w 0xa2614482430591 0x58e0e581cd02c5 0x1ece141820b0509 0xfa41f385c30b25))) (q (q (w 0x1ed615882828b87 0x115a353c36d0d4d 0x19fc19541eb83d6 0x1ede0f982808cff) (w 0x1ee60f4846508a5 0x1eee141809104fd 0x49a3dec0dd0d21 0x13e41da47bf81b2)) (q (w 0x1d6e3ad848a8f83 0xed23e1c4ef0385 0xb0a3e2c2df06da 0xd9c1bf47c78416) (w 0x1f2e046800c8f93 0x1164228820f03e9 0x1f3e1aa84588f9b 0xd54228820f08b1)))) (q (q (q (w 0x68e0d186988fa3 0xd543e881f508b1 0x1f1636787c48fa3 0xb7a255c4ab04e1) (w 0xc841f947d385ca 0x9ec3eac4a30942 0xbcc1bf47d788a6 0x12f402547d985f2)) (q (w 0xa542ce4005800a 0x84416782648097 0x1db225ec48f0d8a 0xb943e2476d893a) (w 0xdf23e2c38106fa 0x6e422047db8746 0x1e5a3eec2d50942 0x12ec0e0827102da))) (q (q (w 0x2f43e5479789de 0x1f023efc2370462 0x9c23f0c2df06a6 0x5aa0f0c1e10522) (w 0x26c0894291837e 0x1ac2b7409b81b6 0x19fc20240db80c2 0x16bc06b859c8adf)) (q (w 0x1ac2d4467f8b96 0x1f9608182848fc7 0xd7228cc5190655 0x18ba3f3c3b106d2) (w 0x11c23f4c4530ab2 0x18ec0d0469f8d3e 0x1fae0d984408c77 0x168a237c69f08dd)))))) (q (q (q (q (q (w 0x15fa34fc3bf0782 0x16123f6c5a10712 0xcaa3f7c5e10712 0xc0c19447f18a2e) (w 0x1fd6181832a8fe7 0x1f2635580270f91 0x14b2184c6cf0611 0x1c7e1d382e10e3e)) (q (w 0x3218dc31b0d5d 0x1fde036806f80de 0x4c23fcc1030505 0x1ff63e587fb80e2) (w 0xb6416e835d0fb5 0x16641e785e28fb7 0x118425047ff8d3e 0x200e19084409003))) (q (q (w 0xfe2387c45b0e1d 0x1a3a402c2d905b6 0x200c251468f8ffe 0x9406247ff8942) (w 0xcec16f480386fa 0xb641a1433b8672 0x10c14043418682 0x201e15382d48687)) (q (w 0x1232404c0450211 0xc0c1d6480b84be 0x203e07c83b4901b 0x12240c882f90851) (w 0x5cc0b081e28323 0x21425884e509e6 0x70c13882750026 0x140430584f70382)))) (q (q (q (w 0x9d2009c19b058e 0x182c27b81c30066 0x66c16380130a02 0x5860cd842c8027) (w 0xb7a163c35908b1 0x94c3be442d884a 0x139612984928913 0x83c226809503f1)) (q (w 0xb6c16e833e89e7 0x8c404681f8867f 0x11042534811846e 0x129e33a862a8883) (w 0x204e1bd82f30925 0x20560e981d502d5 0x2640ef845b0431 0x18fc08982730932))) (q (q (w 0x26614a84c90cc2 0x1a9a089c28d0ca1 0xdcc3b642198726 0x1a9e04987e68ca3) (w 0x1d523b6c3991025 0x1c03a47558012 0x11d4229407380e6 0x7439540758ab2)) (q (w 0x1cae1e7872c8ab3 0xb523f3c3370af9 0x82c11948138492 0x7600e8236902f) (w 0x114a02dc05b00f5 0x83c119407b883a 0xc0c2184819891a 0x20760a285e49037))))) (q (q (q (q (w 0x1d2240fc36b06f9 0xa02091c1230606 0x5a4346854b8a96 0x2d4119468d8542) (w 0x20860f787e88e93 0x1aba411c1750e8d 0x15c0df482587d2 0x7940b54057887a)) (q (w 0x209e1b58472887b 0x92414c35508a1 0x294259482b86aa 0xa0c156843c905b) (w 0x75421e482f850a 0x7bc13f483183a6 0x1d1c01182329067 0x19a40b5402383de))) (q (q (w 0x20de0a581d8906b 0x128a237c46f0941 0x1ab241cc4ff0d4e 0x1ab61be838105e2) (w 0x11c241dc039037d 0x1e563ff846f0f2a 0x11ca00ec01f0039 0x11ba41ec1ef03ca)) (q (w 0x8ca41fc7950372 0x5d421e48418176 0x5aa421c233046e 0x1c3c24c484582ea) (w 0x1e94272470f8756 0x211e06182368f4b 0x1e8e24687a30925 0x97e12f8849884e)))) (q (q (q (w 0x1234405825b02d5 0x93412b816a9017 0x21360d981a09097 0x1a92427c2ab0501) (w 0x123a023c043008e 0x153c22a485184ca 0x1b6e36d84a290a7 0x1b8a42ac24f02d5)) (q (w 0x1662371c0610606 0x49c311885781ae 0x216e0cd827090b3 0x1b8a42ec4610919) (w 0x17242e385730782 0xc0c2ee46e38b2a 0x215e073885690bf 0x1282430c3030a55))) (q (q (w 0x11ec2e04863854e 0x11e42df45c18be2 0x162a2dfc5c108ee 0x39c2c845c188ee) (w 0x19c40e145f181ba 0x70c329832a8ce3 0xff419b86e28ca7 0x17431145738ae6)) (q (w 0x21961aa87c48dc7 0xbce17982f90bed 0xbbe17782f70bed 0x1e1c2ab84130bed) (w 0x1b3c35282f305be 0x183a179c355076a 0x1ac19742f780d6 0x1e1e11f82c88c1f)))))))) (q (q (q (q (q (q (q (w 0x1e72433c2530461 0x1ac320479d884e 0x21a603581288c83 0x21ae0e8805d0d15) (w 0x78c22f84f50aa5 0xdc14841e383fe 0x1a8c2eb4037807e 0x62e0c581d68523)) (q (w 0x75e151819f1065 0x1aca22fc1ef08a9 0x197c1d644f582d2 0xa6614b82988aa7) (w 0xf261e683c90a25 0xb7a255c4ab0381 0x3c4140465f8d86 0x100c06a86f48d67))) (q (q (w 0x1594242872c8d87 0x193237ac4990cae 0x120637a84830902 0x1c3a071c0e30951) (w 0x4aa241c63f0d02 0x123a326c2750cc6 0x1d0a37ac46504b6 0x1ac2387c0e7077e)) (q (w 0x1334093472d85ea 0x1334280878690db 0x1e9a437c7770f0f 0x35c13947a78782) (w 0x65e0cb819c90e3 0x9ca0cec4610945 0x1c1a439c2c9043a 0x88c138487589ae)))) (q (q (q (w 0x9c630584f70382 0x18b410e821f0955 0x87e14782710a02 0x126206fc0df01c5) (w 0x7240e240e3877e 0x12ae04a81f484e3 0x120a316c40f0845 0x120243bc3bf01ce)) (q (w 0x13ac43b4879877e 0xc0c38244eb81ce 0xb5c293838a90ef 0x67417c850c8717) (w 0x1ffa17cc4df10ba 0x1ac311452788da 0x10be181842e90f7 0x12236c46d1021))) (q (q (w 0x29418a8031035a 0x45413a849b0146 0x132c25d863f0daa 0xa5429e853709ae) (w 0x3d4417400581ae 0xa140d882c28063 0xc4424d41158502 0x6b611e81630a1e)) (q (w 0x8f6094861d038d 0x15e2161c45b0e35 0x6bc35e4311866e 0x36436543158efa) (w 0x19603280e08a1f 0x20f230ec1190501 0x109c24646cb86e6 0x21f619b84048e37))))) (q (q (q (q (w 0x9fa287c3c10a1d 0x184273454b8a96 0xefc2ba487f83a2 0xa6c2f748818afa) (w 0x3642ef48838b3a 0x11e42dc48858b3a 0xf0439648878bc2 0x22142ef806b024e)) (q (w 0x1efa444c59d0b5e 0x1682445c3c10e5a 0x135c3df488d88f2 0x140406a886c911f) (w 0x22460ba881090db 0xb340b6823b046d 0xa3c2754893838a 0x22342c944eb8cc2))) (q (q (w 0x1c004810a8b27 0x225644182c8911b 0x213e0b5843d109d 0x225e2d0829b0be9) (w 0x43e0038009021d 0x1334330850110e5 0x79c3a44873899e 0xc041d5424b8496)) (q (w 0x7a41404301875a 0x226e1f084a49133 0x123244ec4650919 0x66c381489f8896) (w 0x22861e086b08e07 0x49a451c1af02d5 0x223c29848a581ae 0x229e03587be911f)))) (q (q (q (w 0x2162454c2b902d5 0x22ae2e385ab00d6 0x22b615c82b502d5 0xad43ff48af884e) (w 0x49c2d748b182d2 0x1ef42f048b389ae 0x1ef62e785f50b42 0x16842d880d70d21)) (q (w 0x22aa06bc5cf0bea 0x66c2e547bf8f7e 0x223e44786c0916b 0x22de0b3816903b1) (w 0x165245cc06b0b4d 0x14f420047bf8f7e 0x5b40c947c38f86 0x22ee0ba82308327))) (q (q (w 0x16142c1887b0b01 0x22f623c85ec8b03 0x186c20048bf8b7a 0x172c43d85de9183) (w 0x23161c485ce9187 0x16063f7858110f6 0xcdc2bd83890ad5 0x3222b5c4010806)) (q (w 0x1e62064c4d70982 0xe242fa44c1849a 0x22e43df458f8b1e 0x23142c145a78b4e) (w 0x1e661e785a08b07 0x101420083bf0fcd 0x1f9e1e7859c8f7f 0x135c43d48b98bde)))))) (q (q (q (q (q (w 0x2640b548c58a7a 0x17c446285b30b22 0x14dc1d2869f0b4e 0x163a04cc53d09ae) (w 0x17d22c8c56b077e 0x16443df469f8f32 0x1e6645385a28b23 0x1efe1fe85ff0801)) (q (w 0x20322bac0610ae9 0x231e09388c585ea 0x184606d83110c21 0x56a448c1671121) (w 0xb540e981b91136 0x49430687be9137 0x18361d980d50776 0x219c464c41d08b1))) (q (q (w 0x227e208889e9197 0x233627284150bed 0x8dc467c4210701 0x234e1bc842291a3) (w 0x20a44668487045e 0x20a61aa88cb113e 0xee2464c8c90461 0xdb41fd460d8c1a)) (q (w 0xff41c186110296 0xb9420d865e87f7 0x11436e83fb0bee 0x23243e5860d060e) (w 0x1ccc46880a11052 0x17da1fdc0c706aa 0x115420d862f06de 0xe8a32fc3550fd2)))) (q (q (q (w 0xdf4172841b0e62 0x197c398c22b0702 0xfec12983fd06aa 0x7540ad43fb818e) (w 0x5940b382c105aa 0x169c30088aa8583 0x47a32fc53d09ae 0x6de15b82d5036e)) (q (w 0x74c03e81bb05a9 0x6de0db815a8377 0xb640b581bb07e2 0x641bf83a30c12) (w 0x30c00e8237004e 0x197c3df4019821e 0x1fba087c3fd0d1e 0x133429a84050b22))) (q (q (w 0x52c06d8311024e 0x1fba304c11f01aa 0x18442c1858f0e1e 0x163e087814b0622) (w 0x219c1bb841709c9 0x8da32fc2530466 0x1c2c2468377082e 0x197e129865f09e6)) (q (w 0x234a414c34909c9 0x227c2288829090e 0x197c46888c9045e 0x1fbc43e465f84a6) (w 0x16462b585911102 0x198429a86ed0f79 0xff434784cf099a 0x169c37e88aa8ddb))))) (q (q (q (q (w 0xff434786ed0b02 0x20dc40945a7818e 0x1d42298169042e 0x122376c231083a) (w 0x6bc1f881190632 0x52c16a860900e6 0x340b582b7009e 0x1bb40f3809d0032)) (q (w 0xd3c1ac80c707fa 0xfec32f83450b4e 0x1640e986c88033 0x135c2c081290c22) (w 0x1efc16c853d005a 0x13c30483bb07e2 0x8e405080c3001a 0x1fa442a841d056e))) (q (q (w 0x126124809d07fa 0xb6421487090845 0xadc1fe860907e2 0x14d428b831101b6) (w 0x1f6421140738b22 0x13c16f85330853 0x52c039405380a6 0x8a4115816b00a6)) (q (w 0x92404e8049089e 0xd3c1ac80c70032 0xfec32f83450b4e 0x14f406485788033) (w 0xc442c886110392 0xadc0a582d501b6 0x2840f3816b021e 0x197c06388d11192)))) (q (q (q (w 0x2152024c01907f6 0xdbc1bd40538492 0x1fa422a841b08ea 0xff402482490e62) (w 0x6600c865f018e 0x115a024c41f0701 0x52c308407386de 0xff43ce82c10706)) (q (w 0x5d411b80a10b1e 0x13cc24640c9849e 0x14f426b88c2821f 0x32400c42c18b22) (w 0x10e200cc3fb018e 0x10040438385070e 0x1a0429a87030756 0x133c266830f0cc2))) (q (q (w 0xefc300852b0e1e 0x39c2f1408781ce 0x13c08f40c98ba2 0x5d437d42b7856e) (w 0x11d6061800c87f7 0xa8c0eb82810116 0x14ae0f7868d02d6 0x1ae4129841d1041)) (q (w 0x14ae29581ef0466 0x14aa23ac0bb08e9 0x641fdc1ef07f6 0x56c15988128033) (w 0x1902159c16903b2 0x123410b87530392 0x5b412984170f4a 0x14ce050801910ce))))))) (q (q (q (q (q (q (w 0x160636783070d99 0x14f404c84d71155 0xe3c2c0868f0802 0xff4159814b001a) (w 0x1c2c1c1816904a6 0x83c38580c306ee 0x14cc04681f90416 0x2660508019018e)) (q (w 0x35c105c4770bd5 0x52c43484cf0cc2 0x31c1fe85fe81af 0x35c05086110567) (w 0x26604c80a10032 0x105c12988190f49 0x14ce129823701af 0xb740b5833d0375))) (q (q (w 0xdf400d82e50746 0x2c04a80770702 0x1a7a00dc23303f2 0x168203bc4010416) (w 0x173c2fa869f000a 0x8e404a87c48377 0x22d40e3433d8412 0x35419e816d0b1f)) (q (w 0x14f427784d7024e 0xacc06d8311080a 0xace00c80990a66 0x17cc2cf83cf0009) (w 0x160dd84770b9a 0x1efc03b83890d3d 0x14cc03c814b000a 0x1600c80c70132)))) (q (q (q (w 0x14cc00282b30581 0x1606380190132 0x1403cc24f1121 0x79434640058032) (w 0x10f441884888133 0x26420b87a48377 0x6ec43382b384a6 0x8da160c0a10c22)) (q (w 0xace16082530566 0xb0621e88310ef9 0x14ce04c833d906a 0x52c14086f100ed) (w 0x924115816b0546 0xacc05086110a66 0xb52299c019000a 0x14f415284ef04e2))) (q (q (w 0x36c188840502b6 0x8dc0b682c107fa 0x64421142718466 0x67c00682e90e7e) (w 0xa0414181ed0452 0x167e09380d50583 0xc44202853d09ae 0x169e151840f01b6)) (q (w 0x14f426b806b0b3d 0xa8c2d3814b00ee 0x14cc138824902d6 0x6400282b3081e) (w 0x82c2f64077818e 0x6ee0dd88668417 0x82a138c4770bd9 0x6403b816704be))))) (q (q (q (q (w 0x14d419b87f080ef 0x11cc1b588288567 0xe0c129848f0132 0xe2400280190bda) (w 0xec4446400580ee 0x28432640198232 0x8dc1bb845080ef 0x217426f84170822)) (q (w 0x1143e5438988c2 0xd54464860d076a 0xeec30d80c30142 0x21a426685350802) (w 0xe2405086110296 0xb6445487dc8763 0x234439784f30746 0x5d4210841d06fe))) (q (q (w 0xec4119823703ce 0x1f20f3c3fd0712 0x1043f082fb05de 0x11540e9804d008a) (w 0x5ac306858106f6 0x1f3c1aa841b08ea 0x14d4460404d8142 0x52c177c869099a)) (q (w 0x184402680a10c22 0x94c12480a10456 0xe8a026c1e7049e 0xe04178841b0e5e) (w 0x35445942fb86fa 0x36c20282b70a7a 0xade1fe831102b6 0xade15b814b1111)))) (q (q (q (w 0x36c28b87f50bbd 0x10040a585350622 0x5ac15b83bb07e6 0x3431983a305b2) (w 0xd54127823902ee 0xd64124834f013a 0xade1fe825305f6 0xec63ff82bb1111)) (q (w 0xc8416f82e50851 0xec415c84a30942 0xadc114844f09e6 0x13417d834f06aa) (w 0x31c1fe81e704a6 0x1e7c3ff404d800a 0xe0417883a283cf 0x18cc11b422986fa))) (q (q (w 0xff41c485fe856f 0xec612985fe85e3 0x13406383fd05e2 0x105c236404d800a) (w 0x422178c4e5091e 0xddc1c787c10b02 0x2ec05082f10732 0x14d4200861b0416)) (q (w 0x18440a58869099a 0x94c10541098142 0x13400281090843 0x234420b810e8213) (w 0x43e08482370466 0x10a60b482b50881 0x5ac00d8091036d 0xdc41b6842903f2)))))) (q (q (q (q (q (w 0xdf411482dd06de 0x8dc0bb82331122 0xad40f388128037 0x6c04a84f303f2) (w 0x31c1fe8233021e 0x10840028109009a 0xe0c178401b809a 0x25606383fd0bfe)) (q (w 0x252084c2e50e49 0x6c06383fd0762 0x11c200dc04d000a 0x49a026c505103e) (w 0x100429e84d700d6 0x35442687130776 0x20cc0f782810086 0x1d640064095854e))) (q (q (w 0x10c04a83830f12 0xa9c41981ef0502 0x1c4c00c800c812b 0x1404a801a8033) (w 0x18440ea833c812b 0xd72087c0990142 0x8cc468889b03da 0x79c235810f1086)) (q (w 0xa9c1fe82530ea6 0x13435684a2821f 0x9fc39c822b1072 0x11bc403843b0366) (w 0x43c0dbc83f0f2a 0x1c4a087c099054e 0x6bc0dc882f0232 0x219c0dd843d02b6)))) (q (q (q (w 0x1d4c3ce84e5082e 0x20e41be41bb854e 0x6cc13f87390456 0x20fc3ca846f100e) (w 0x26408783830376 0x10f2087c2a707fa 0x201c1198237030a 0x6c063810e8377)) (q (w 0x13ea002c095000a 0x142d7401b8e56 0x6cc0498018800b 0x75c41986d30502) (w 0x162200cc2a703de 0x6c3484095800a 0x172c0a3867f0b3a 0x76200dc0950bde))) (q (q (w 0x3642e341b98372 0xbc609388590b2a 0x85e45b82170ea5 0x142c480b5056d) (w 0x190a00dc01b0706 0xcf61ce80b50ebe 0x6c1d8c2510b11 0x51c2c4401b800a)) (q (w 0x22a43ea4421800a 0xd3c27983550853 0x92c11b88d102ea 0x9441fe80b50e92) (w 0x108600d80950842 0x22b427981e705a9 0x224405a874911a2 0x6c04a842104a2))))) (q (q (q (q (w 0x79e128833c8037 0x17b2210c09902d5 0x14aa04ac09503ce 0x6c23b858b1046) (w 0x17020f3c005012a 0x79c12780950a56 0x1d20f3c0050036 0x7bc3a38099083a)) (q (w 0x79c23f82510416 0x70a04ac01b012a 0x46439c41e78c6a 0x7640dc81af0e26) (w 0x25221ec15b100e 0x6143a3801b021e 0x25440383fd087a 0xeec361410f8036))) (q (q (w 0x36c0d787130e72 0x201c0ec81b90622 0x1e720d7c01b012a 0xa9c421883f01a2) (w 0x6143a3816502ce 0x6c0d7810f100e 0x75421040d1812a 0x6c40380d103a6)) (q (w 0x16bc00283b1012a 0x1e5a00dc137000b 0x13c204ac19b0096 0x2142bc8437039e) (w 0x216c13a849b03fe 0x72416a82870932 0x86c0cd87e7012a 0x17bc2e584bb0886)))) (q (q (q (w 0x101429e85370c7e 0x30415b40858622 0x6c00280850706 0x1e9410b848c810b) (w 0x216c22285ea812b 0x14dc25d863f0932 0xf3c14a84010a7a 0x3462ce85ef0b96)) (q (w 0x85c087c4171021 0x2540688383091e 0x21410580850036 0x340bb87de810b) (w 0x140a08084812b 0x3460608004810b 0xe04114841f00e5 0x7c41ac87890472))) (q (q (w 0x94c12883fd001a 0x1662039c0d1010a 0x10bc2f141af885e 0x14d42b481af0de6) (w 0x21920e7c5370c7e 0x10743f441d38202 0x10c41d41d58472 0x10cc0b580370c56)) (q (w 0x74c3478591039e 0x92400283fd0b96 0x94400d824f04a6 0x34404282d3059e) (w 0x113c211401b80e6 0x1d6417487330322 0x2f404281770472 0x140a080050036))))))))) (q (q (q (q (q (q (q (q (w 0x6e04282530416 0x180a01bc0610af5 0x59c12f4073811a 0x3461088816810b) (w 0x21120b3c1f310a5 0xfc0f282370d7a 0x8cc0f6801d001a 0x129a00ec62b0182)) (q (w 0x30409781030f92 0x8cc0f6801d025f 0x1c3200ec0c1046e 0x18ac06082830582) (w 0x5aa10bc40f039f 0x1f6c11c827d00ae 0x40c07f80fb025e 0x4dc06083fd042e))) (q (q (w 0x924127813d0282 0x74167825305a6 0x19ca00ec01b000a 0x75c140805782ee) (w 0x1ae411980530546 0x6c060801d03de 0x6cc0b5401b800a 0x14e45b883e803b)) (q (w 0x75e15a88b71025 0xc840e786a70d59 0x11bc20784a305aa 0x75c060804d00a6) (w 0x10c02b4053854e 0x7bc35c88330502 0x50406082a700a6 0x2c04887fc80a7)))) (q (q (q (w 0x11340ba842880af 0xd540eb8233046e 0x1a720e7c2fb069e 0x1e9c16c81af07e6) (w 0x8e431985df0746 0x73c16787d509fe 0x101429a865b0ad2 0xd541a783110ae6)) (q (w 0x4dc06082fb068a 0x14029813d0282 0x73e00d820b07fa 0xf0432d85350ad5) (w 0xd141aa87ef0f4e 0xe0c3f6858306fa 0x6c029820b039e 0x4f40a081370182))) (q (q (w 0x4bc18a41cf800a 0x8dc11981bb03da 0x2402b412f8182 0x94c119812f03f2) (w 0xe240a081d70182 0x1400d81cf04a6 0xecc0f888088037 0x100202bc459076a)) (q (w 0x364091412f877e 0x6ee17087248247 0x16bc33f87070af1 0x21c20e7c14502ae) (w 0x12e438341d7852a 0x1a440ab84fb0af2 0x167433f85af0bca 0xfec00d881d0b96))))) (q (q (q (q (w 0x17920fcc5ef0416 0x7e600d81f9029e 0x1c9a10bc73505bd 0xc0b942498706) (w 0x5f426c84f109c6 0x9d40e381a703fa 0xe6c0cd86270e06 0x39c26784d30cc2)) (q (w 0xa9c04c81b68007 0xd541ea80568133 0x5f615a881280af 0x16aa0dbc65d1019) (w 0x20320fec5f110ae 0x53c0e7424f81ba 0x26604c81f8839f 0x106c23a84490701))) (q (q (w 0x68431d80530032 0x7bc41982810086 0x660fc82a70132 0xe035800310f5) (w 0x16ba00dc01b0bc9 0x11d41c04053828a 0xed41d9841b008a 0x15e1aa83d500ae)) (q (w 0x14c04cc0030bbd 0x82c2e580570886 0x86c0a2814f0032 0x210200cc01b03f2) (w 0xdbc114405383da 0x1e240f880bb08aa 0x1584071405786b2 0xabc427420b877e)))) (q (q (q (w 0x67c42742518506 0x1ed40af425184a2 0x97e098806d007e 0xa0415bc1ed0019) (w 0xbee07e800c8583 0x115218ac13b0b11 0xac4160436f869e 0xdd61ba811e8713)) (q (w 0xbea1d8c28f0901 0x24c22c42fb8202 0x1c4413943cf8122 0x108628384fb0592) (w 0xb1a1b7c46706dd 0xc1c1d942c783e2 0xc1c08383b68853 0x3423a8716885f))) (q (q (w 0x10a436e443d881e 0x7bc07f866e8853 0xe402a4441894e 0xb741a986dc80ab) (w 0x111605c878c86a7 0x114a233c7d30bed 0x77624786c503ba 0x272215c5450855)) (q (w 0x20342f140898112 0x1a041d585de88db 0xbd407383aa88df 0x11e42b842f58c02) (w 0x13bc3138061006e 0xde18183a70a62 0x11c62d5868b0ba5 0x11ce050852f0841)))))) (q (q (q (q (q (w 0x154a250c65b1019 0x154a253c3030be2 0xc0c26cc0dd052a 0x13c609b83f489cb) (w 0x39c2bb88750a61 0x13ce2d6814b0e0a 0x1d2a1a3c3470bad 0x126c0c08361086e)) (q (w 0xa3c102875d01c6 0xc0c1d383470bae 0x14d432d853d0a12 0xd1e20085370c7e) (w 0x13ee2ef88770b5d 0x66c26c887f0ad9 0x129a26cc28f0606 0xfc2253c28f0336))) (q (q (w 0xe9a1f8c2d905b6 0x66c42d84310dc2 0x15a432d84f70606 0x18415984028a57) (w 0x18f43ae42b3866e 0x1954383453384e6 0x11cc4064337866e 0x11ce073867910c2)) (q (w 0x17742e983b10bc1 0x4e426c85d68763 0x13662d781430776 0x4aa253c3bb094d) (w 0xb941bf80a100d6 0xd1423784cf0f62 0x129c1f283e9042e 0x175c07381210776)))) (q (q (q (w 0x17b2095c5df09b2 0xeec14785e50902 0x22fa095c12b0bae 0x4ae095846f8032) (w 0x122a253c35903e9 0x13661f283e9085a 0x9b42ce88b509c9 0x11240bc45458776)) (q (w 0x1ec410b842505ca 0xf941f4817989b2 0x154226cc12b0a8a 0xd1c1d48363066a) (w 0x179422a83450606 0x77c0ff843508b6 0x157c139849b0932 0x2034298865b0976))) (q (q (w 0xcd421c41df8886 0x192c1d3840303ff 0xea628085070cb6 0x1d8c10281810e95) (w 0xd1c1b183a90eba 0x126421a84370606 0xccc0ff43638936 0x192c1d3840306be)) (q (w 0xd8c2af85650cb6 0x110c2f28303068e 0x3a62eb81df01d2 0x11fc074828f0bad) (w 0x3a609583bb09b2 0x3a2095c08d0a7d 0x77e07484f1028a 0x7fe245841308a1))))) (q (q (q (q (w 0x36c07388c50c45 0x21a1b1c14b0b5e 0xeec1b14087814e 0x77c07484d907ea) (w 0x114c12d84a681d3 0x77e385848f08a2 0xdcc1b1c1ff06f5 0x3a42ef43a986d2)) (q (w 0x10d620380e98bde 0xa3c24084730b59 0xc0c3738704886f 0xe0c21b85d50b52) (w 0x16c427586ee886f 0x4cc21b85d90bce 0xe8c1fa83bb0706 0x3a421a83f106da))) (q (q (w 0xec621a83bb0762 0x177c2f28443068d 0xe0c1dd83b108fe 0x18aa1a3c43501d2) (w 0x4dc27943b18232 0xfd42ee83030776 0xfd40a383a2886f 0x3a421a836d07e2)) (q (w 0x21c2de43a3868e 0x1422185890b5e 0xe7421b83f5026e 0x3a421a83a30bbe) (w 0x221a002c5ef068e 0xdfc14880c1006e 0x50c10b82e5068a 0x199c1f183e70776)))) (q (q (q (w 0xbd42d74037800a 0xd141bf80a10bbe 0xeec01b821705ca 0x1433383e307ce) (w 0x21e1738620806f 0x196c443824f0b25 0x166c146842081d3 0x14bc29a87bf0baa)) (q (w 0x18ac06a83ab0cb6 0x341a2815f00da 0x111445f80c106fa 0xa342a9424f8e9e) (w 0x217c0cd82e781ba 0x44c2ce42f58b36 0xa442eb82f50622 0xeec2ef824f0276))) (q (q (w 0xb942864113806e 0x44c45f80c106fe 0xa3434a4113800a 0x16b41468472849f) (w 0x1efa1a3c5d50b36 0x121416443a3836e 0x14242ce85ed051a 0xd141d586e90a62)) (q (w 0x175c1d180b506fa 0x177c2f888bf068e 0xd1e08980370776 0x16b4286810910c1) (w 0x1afc16f41098776 0x196c29a87bf016a 0xd1408488bf0a42 0x141f783ed042e))))))) (q (q (q (q (q (q (w 0xd1c08980370776 0x7d422940378bbe 0x44e06187508213 0x118424584250ccd) (w 0x8b6060822c868f 0xdfc10880af04c9 0x19ec1b784130faa 0x122c26f822d0c72)) (q (w 0x8b622284610d8a 0x19ec20980cf06fd 0xd640ae82590c72 0x118424584df06c6) (w 0x1401b8347045a 0x109428640cf84da 0xdc230848b019e 0x33e2378037800a))) (q (q (w 0xdea116c1470189 0x109420982df06d2 0x77c45688010642 0x33c230848b0d8a) (w 0xde002826d006e 0x1752067c3930ccd 0x3a429a41df85ea 0xeec0ef40e98802)) (q (w 0x77e0028037019e 0xbd6200864b0841 0x18ac2b682c70fed 0xacc06a80dd0816) (w 0xc0c406819b0862 0x100429a865b0ad2 0xe8e30f85d68727 0x17c40dbc1b70801)))) (q (q (q (w 0xeec0ef80e90726 0x3a62ef80370706 0x1407483eb0bc9 0x14e4137867083bf) (w 0xa4418886e907fe 0x1ab402c87f7068a 0x9be1dd80c10762 0x100429a865b09f5)) (q (w 0x15c2eb83bb04de 0xdc1c88383117e 0x1407483ef07d6 0x15e23785df03be) (w 0x217c06e819b0aa5 0x14d2074c3950b36 0xeec07484010a56 0xdb43ea82870706))) (q (q (w 0x15c1ca800508c2 0x1428685df006e 0x1601b80570732 0xb2c06c84a10a01) (w 0x225a01bc59309aa 0x19dc01b85c308f2 0x1b7c2418502806f 0x16242d78885048e)) (q (w 0x1e6202bc5ed0b3a 0x3a62d185b30e5a 0x15e07480570bad 0x15c14383431065) (w 0x1d640f7800d0882 0x142e588bf0f12 0x15e1fa84070776 0x1d2201bc3bb006d))))) (q (q (q (q (w 0xdc0f780b503aa 0xfe40a9813f0522 0xfd400285cb00ae 0xda41c68556806f) (w 0xde2ef83f5006e 0x173c0fc84790b69 0x22fa02bc037000a 0xde01b805707f6)) (q (w 0x195a02bc0d90eed 0x124c11d85d71106 0xd8c1bd845b082a 0x140432d852081b3) (w 0x175c0eac29b0596 0x3641a2859d0522 0x110400640d98bde 0xe540a180d883bf))) (q (q (w 0xd8c161850281b3 0x75414d83450596 0x3a4148859d0bae 0x162411f85bc83ab) (w 0x116c1b141f98dbe 0x18fc2908499068a 0x7e428085030cb6 0x223a0fcc59d0536)) (q (w 0x7e42cb85a90fc6 0x6d441941f981d2 0x5ac01e80430d92 0x1d6408a802d0216) (w 0x1dc43b581ef0f12 0x172c0ea815303f2 0x201400283bb01b2 0xdc1ca83a907f2)))) (q (q (q (w 0x1552016c5df07ea 0x36c01bc5af110a 0x55c2ef80e90b3a 0xfd41dd802d028a) (w 0xdfc1a2871e805b 0x30c35c403d86fa 0x3c400640d982ee 0x3a6419877f0086)) (q (w 0x172c45f80d9023a 0x5e208ac005005a 0x5e61f283e9072a 0x9fc14180f50c51) (w 0x1860308578836b 0xb34280860b0386 0x200c09a82910bae 0x112c248823b04c6))) (q (q (w 0x5ac03981a10cda 0x7560ca837d0f02 0x67c31486b30019 0x9407481b503aa) (w 0xb42e5837b0826 0x206a0dac115000a 0x179420085350ad2 0x3407a8283032a)) (q (w 0x1eda0eac3830816 0xcba0eac1d501e2 0xeec0ea41f98606 0x21a42d741d582f2) (w 0x1794200853d09ae 0xba41c080a1017e 0x172c0da838303aa 0x14016811502f2)))))) (q (q (q (q (q (w 0x113c30e41b58776 0x1401685cb036a 0x7bc42588ba836b 0xb408e81b483ab) (w 0x98e06c80e8836b 0xb340e0823b0325 0x100c29e850909de 0x5ac21385e50622)) (q (w 0x18a40ca819f0bae 0xa0c0ed82910056 0x3bc09981350502 0x3be22681dc8057) (w 0x67c0b587931006 0x1edc14082830c52 0x1ee401587b90cca 0x4ce1dd81790b96))) (q (q (w 0x2cc08c80ef0501 0x172c09980250e7e 0x9608e85cb04c6 0x1624077c0a710d1) (w 0x135c08cc5bd0b5e 0x4ce2f284010a7a 0xac1ce80e90706 0x6dc2f2402b8f72)) (q (w 0x17920c9c38301aa 0x4c40ca80590f86 0x4d405f82830522 0xac06c81930266) (w 0xe741c181790776 0x6d42e58025023a 0x1408a817907e2 0x1fd2012c5df005a)))) (q (q (q (w 0x36c20185350a2e 0x17941dd814b0622 0x4542ef8179026e 0x70a012c02d004a) (w 0xdcc22f402b81b6 0x1b14428402d86d2 0x4561b483730f02 0x172a099c38f0ee9)) (q (w 0xe541a34005800a 0x4561b6811482f3 0x62c0c787f700f9 0x62e208816b10ba) (w 0xddc098825f00dd 0x12f40c584510fae 0x1f5415782ab02be 0xc74230816708c2))) (q (q (w 0x1408a83f30646 0x57401288bf02f2 0x1be01288bf02f2 0x1f5408ac2af02d5) (w 0x1b1412e836306d2 0x5e4037839d09be 0x9445f8461000a 0x223406287d880df)) (q (w 0xd8a0b3c1450cce 0x1eec0b387d506d2 0x96c130801d0e72 0xe3c26f848b0d8a) (w 0x1bc15388630642 0x9445f8461000a 0xfbc2308132803b 0x9445f801d0a1a))))) (q (q (q (q (w 0x20cc0898364803b 0x18c433380cf0efe 0xe9a037c2c70dd6 0xa4423883030a32) (w 0xbf4198833b01b6 0x1ffc155816b031e 0x28405a823b09ea 0xdfc1a284490e8e)) (q (w 0x1074208878903be 0x33c06c82e5042e 0xeec1f3806f0cce 0x1400e802d004a) (w 0x1dfc021883280df 0x1d1c12a815c8267 0xaac157807b02d6 0x77c0068133093a))) (q (q (w 0x1bc0f7802501b2 0x10f2037c01d000a 0x2400582c70836 0x13d2037c01d00de) (w 0x8c16f81a1010e 0xac407488330266 0x14016806f07de 0x7400c801d004a)) (q (w 0xabc0ea816a805b 0x36400681330556 0x14230845f06b2 0x16012801d005a) (w 0x763d888250e89 0xcb2012c05f0251 0xf5c00e402d8376 0xe141c38512803b)))) (q (q (q (w 0xc0c0cd865280df 0x188c2fc875c80f7 0x59e05d8350810f 0x100a0bcc06b0659) (w 0x12ca0c5c333077a 0x3e4417418f8146 0x540bf81a28327 0x7140e18083006a)) (q (w 0x135c2778129024e 0x5cc0e3417f8402 0x5401a84b28347 0x49c0e281c30106) (w 0x1ac266860b10d2 0xd623e84ae802b 0x1424166817f0595 0x32c040812482ff))) (q (q (w 0x13bc44940818146 0x34c04e41b58a12 0xec08f8371041a 0x3d400582830502) (w 0x6de035855c8077 0x6ee0f6808b0509 0x5e20e0c681074d 0x3542ae417985c2)) (q (w 0x70e1d987c105fe 0x71e07385630c45 0x146c20483310655 0x49c46384d30776) (w 0x3fc12841d58606 0x77612d889c83b7 0x149a106c25b05a9 0x33c24f421782d2)))))))) (q (q (q (q (q (q (q (w 0x69c1038698819f 0x20406581830022 0x4609480cd059a 0x2061d988090769) (w 0x33614e829f095d 0xb2208ac2ab0229 0xa1c39040118022 0x177c07385ca8307)) (q (w 0x75e33181d6834f 0x124a103c3790c59 0xa440154255884a 0x96e213816a8057) (w 0xada01bc0370bbd 0xabc3b9425d8186 0xdd441e425f87ce 0xdac1ae42638d96))) (q (q (w 0xe3c1f7803a84df 0xa0607a82510ee2 0x1f54142c4870c59 0x128a14ec2dd07ba) (w 0xe3c1bc829d050a 0x10ec3b8816a850b 0x123c235842d03ca 0x97414082850926)) (q (w 0x129411581ef045e 0x16bc46385de853b 0xaae03585ae853f 0x354083829f853e) (w 0x30414e83bb0506 0x1dc4128429d84ba 0xa04142829d04fa 0x8be12e822f03de)))) (q (q (q (w 0x20ba13ec3770a75 0x7bc3d1818d1146 0x97407a81e50456 0x96c0cf81be8503) (w 0xc8413e83f50502 0x123c1c783190646 0x8ac3d1825d0d96 0x6fe0f7822f03ca)) (q (w 0x123c06983710139 0x7940f68263023e 0x7941158848813b 0xa7a12dc1ef045e) (w 0xa0c06a81070d1e 0x13c04e4263833e 0x96c0b5826301ea 0x30412e81e5037e))) (q (q (w 0x5e2027c22f0456 0x146c37b837b0662 0x209c050886909a6 0x2762d78395091e) (w 0x13c1ca848f0d96 0x8ac0f781e50182 0x129418f87ea81eb 0x1be20bcc04f01ea)) (q (w 0x41c13783950eda 0x129423581790506 0x9740f681ef0946 0x5e607a804f0456) (w 0x5e433383a104a9 0x13e115804f01ea 0x944018827d07e9 0xe3c1ca8319084e))))) (q (q (q (q (w 0x3d6328848f091a 0x1dc42478251104d 0x5e621783b5071e 0xd241b3826f091d) (w 0x9e407a81790926 0x79412e804f04f6 0x6fe11581ef03da 0x2842d782ef0bc9)) (q (w 0x3d40bc81bf0706 0x304027827b04f2 0x79411581ef04ba 0xac4424882e82f3) (w 0x9e413d81e502f2 0x5e60f7822b009e 0x3d40bc81e50139 0x8ac12e80c104f2))) (q (q (w 0x276027827b03de 0x27412883950ee1 0x974027827b02f2 0x21a4342860e809f) (w 0x3d618885e4813b 0x16742d7806b006d 0x95c41140378bde 0x61c349816a82f3)) (q (w 0x75e0eb86d4837f 0x1ca0f2c04f046d 0x6fa0f6c1bb0362 0x320d8c6bb0362) (w 0x7b40d0407380e6 0x1dfa0ddc00b0376 0x7bc11982390362 0x6c420e83ce8363)))) (q (q (q (w 0x6ee0f781bb0472 0x109c0ba82071085 0x6fe12b81650ee2 0x44a0f2c1e50461) (w 0x1220f6c2df071e 0x1142024c7cf06aa 0x4cc039420788c2 0x8ae1e384e480e7)) (q (w 0x6b20bcc179037d 0xde43b741ad858a 0x5d412b82370846 0x17f409341bf884e) (w 0x14420e8c05d03a2 0x74c432838101fa 0xc6c1db41d386aa 0x1e6a067c3d5019e))) (q (q (w 0x217403c422f856a 0x1e600c8253084e 0x124c26084df021d 0x43e00c8253072a) (w 0x35a03cc07902d5 0x79405080d50362 0x94c0e78129024e 0x55c2bc805f0032)) (q (w 0x9d206bc1450b5e 0xa542678661116a 0x172c0e785ef0cfe 0x73e0a781450b3a) (w 0x71427684b901ad 0x73c0f280db02da 0x5140ab801904a6 0x1d4c150816a81af)))))) (q (q (q (q (q (w 0x35a0e2c0190912 0x7940ba81c50392 0x35e00c8253039e 0x129420384170925) (w 0xa9c0c281570372 0x35c00c825303ca 0x55c08780d682af 0x201c15c8078821f)) (q (w 0x35c087875302fa 0x6600d801904a6 0x7fa00dc12b08a9 0x7cc22c407988c6) (w 0x10418540d786b2 0x4ae18185e2821f 0x55e06d829103cd 0x5d60ce81bd0e01))) (q (q (w 0x17420bec19b1035 0x61634485950536 0xf22089c1130019 0x6e62008405066a) (w 0x126c10281ab095d 0x6ae16582c90302 0x206a0d4c2ed0351 0x118436241bd832a)) (q (w 0x161411f85d2838b 0x175c148817e839f 0x1b6c13786d883cf 0x6cc13f804f0f76) (w 0x44a027c2af094a 0x13c0838697073e 0x6cc14187bb04be 0x1b72027c2af094a)))) (q (q (q (w 0x6cc13f84ff04be 0x1b6c02782af094a 0x168403581228227 0x17ac23b85b10bc2) (w 0x28409684750062 0x10241988113009a 0x5940b4804f0a0a 0x12940d982830db6)) (q (w 0x1abc3a24031855e 0x13e0de8282809b 0xf5412f804d0ccd 0x4fc08540318062) (w 0x8c1f583d509ea 0x6cc00684a51002 0x20cc099877f0376 0x8e00c82af0062))) (q (q (w 0x1002018c2590161 0xb2c16484030352 0x133426485010a6a 0x5aa026c28d099e) (w 0x67426f81c50422 0x9d427b824e8163 0x66c10f4113851a 0x6f61aa85588247)) (q (w 0x2262058c1750161 0x22bc40541c58542 0x8460a1807083ff 0x87e19886f701e9) (w 0x14ca118c28f10e5 0x8c430082250442 0x6c2474225851e 0x8de1a7846306fa))))) (q (q (q (q (w 0x1e3a0f5c35903d5 0x1184103845306b2 0xcac1818598849f 0x145c2f78737052a) (w 0x94e34784010a6a 0x94c0bec17d0ae9 0x1a3c20085350ad2 0x4b4367825581ea)) (q (w 0x191422d81370282 0x10440ee81f508aa 0xe0c3e6838f0816 0x22f405c8377072a) (w 0x86c23d85eb04da 0x4c402c832c83bb 0x115c17081f50122 0x11ec2f5821b0702))) (q (q (w 0xd6408441f584da 0x14d428b81f48213 0x7741c18109080a 0x11ec2f5821b04da) (w 0x22f41ca814101ea 0x11b402587368213 0x94c02c813101aa 0x50429a80f50cb6)) (q (w 0x118409b868f0802 0x74c1ca810908b6 0x17ac45e81dd0706 0x1e84192404b88f6) (w 0x1141924109821e 0x4240988055021a 0x114117843e808b 0x4dc0f581410682)))) (q (q (q (w 0x14025816908ca 0xe5413681d3071e 0x11ec2f581dd117a 0x12e32481ae808b) (w 0x88c025849710b5 0x15a40be85ef0b1e 0x3d412a84ef0976 0x10040a0853d0a6a)) (q (w 0x202c0ba81370d1e 0x104420d83810892 0x11420581d3000a 0x9b423d85eb03ba) (w 0x11645e83950706 0x8fc13980dd0afd 0x12ec164821d039e 0x1004344853d0a12))) (q (q (w 0x582025c68f0bae 0x186c20085350ad2 0x1402587010866 0x22f41ce83950706) (w 0x11ec2f5840b008a 0x2e4080800c80ab 0xd540e986cf017e 0x15a40be86268213)) (q (w 0x101429e853509de 0xe0c09a80f50522 0x1542058045072a 0x17ac45e838f0212) (w 0x1d742f7405588f6 0x43411f8588821b 0x586127819c821f 0xe541c181350095))))))) (q (q (q (q (q (q (w 0x12e02288bd073a 0x1f4407e80b90f89 0x584025417d86aa 0x22f402a817d000a) (w 0x86c23d85eb04da 0x142408785d68097 0x12c07a84050a7a 0x1540be800502c2)) (q (w 0x9b423d85eb008a 0x22f41ce83950706 0x22f41ca85e50436 0x6e00d8490808b) (w 0xe3c16f807906f5 0xa6014805a8097 0x21a02ac18f00dd 0x642eb405b80be))) (q (q (w 0x21e3c8807080f3 0x119a087c3470161 0x920b0c00507a2 0xb7a012c05f005a) (w 0x119a016c38f046e 0x17e1ef83db071e 0x16220bec7cf0bd5 0x29c2c4418f82aa)) (q (w 0x73e153854a835f 0x17aa0eec4691161 0x1438041eb8c8a 0x8be1aa85ea83eb) (w 0x17aa0f4c1e90bd5 0x11542f5423788a2 0x94e31485ea849f 0x17aa12ac443081d)))) (q (q (q (w 0x110c0fb425b8892 0x976221835c83ef 0x17aa12fc4610bd5 0xd6c2f54263869e) (w 0x9ee1ac85ea84f3 0x17aa13ec44d0bd5 0x118c2f541ef83de 0x7ce0f985ea84ff)) (q (w 0x17aa0f8c1f10bd5 0x110c35a42818d4a 0xa3635c85ea850b 0x23a14ac7150bd5) (w 0x1e2c2f5408f8886 0xa7622187448537 0x1d5214fc5f70bd5 0x1dec2f542af8886))) (q (q (w 0xade3c485ea856b 0x17aa15cc7610bd5 0x110c10442c38fa2 0xb163dc85ea8413) (w 0x17aa16ac4430eb5 0x19ec2f542ed8f6e 0x1d603a85ea85df 0x17aa17ec82b0bd5)) (q (w 0x1d1c2f5430b9066 0xc6640085ea8623 0x17aa042c4430109 0x11c2f5431b90ba) (w 0xbce17985ea808f 0x17aa18ec8650bd5 0xbe42f5419d833a 0xc7e24185ea85f3))))) (q (q (q (q (w 0x17aa125c24b0bd5 0xdbc2f542c7858e 0xc961e785ea8647 0x17aa195c4430b7d) (w 0x3642f54005800a 0xcb61a985ea81b3 0x17aa197c6190bd5 0x3a42f541338266)) (q (w 0x77e0ef85ea81d3 0x17aa1a0c4670bd5 0x110c3164343888a 0xd2635d85ea868f) (w 0x17aa103c2070bd5 0x1bd42f5434f8d06 0xd4e3bf85ea86a3 0x17aa067c443019d))) (q (q (w 0x1cc2f541b18362 0xd56221874080e7 0x17aa1acc44306cd 0x6ec2f540498092) (w 0x9be221826e8377 0x17aa0bac1750bd5 0x7142f540d781ae 0x74e0e985ea838b)) (q (w 0x17aa025c04b0bd5 0x2c42f5401b8036 0xd6e1fb85ea8163 0x17aa084c1090bd5) (w 0x110c00e41bd837a 0x5860b085ea803b 0x17aa087c10f0bd5 0x17c2f5402d805a)))) (q (q (q (w 0x7760ee85ea80bf 0x172a0fac1f50bd5 0x96419e435d8746 0x46c10a809e867b) (w 0xdf404b80d306e2 0x2e40f982ed04f6 0x8bc18b86dc812f 0x244127409f865e)) (q (w 0xc94046831c81a7 0x1c6208dc2c302fa 0x1aa42ed417d845e 0x9643214215830a) (w 0xbb635182ca8587 0x61610a81850b89 0x85600c80070459 0x200a116c25d0009))) (q (q (w 0xe3c245425d871e 0x67418c832104be 0xc5c212802c862f 0xb60ce83190642) (w 0x6b428982990591 0x6b60e6855f0a02 0x1a5a18bc3bf0dfd 0x1074146436387b2)) (q (w 0xc5e1c18316851b 0x49a192c3250215 0x20b2031c06301ca 0x45c18540e58146) (w 0xd963028126822f 0xb7a077c78701dd 0x40c3d44367869a 0xcee19d840886d7)))))) (q (q (q (q (q (w 0x1fea182c3050249 0x3b40058009026a 0x194092436d816e 0xbe42f740658252) (w 0xdbe1ce858885f3 0xac42eb888510dd 0x22fa1b8c287054e 0xdc41bac005033a)) (q (w 0x2cc2c480d90b7a 0x4621b8c0bf0b5e 0xd7c1d3437981b2 0x62c1df82d7025e) (w 0x1bdc17185e50a2a 0x183c3fa833105d6 0x146c29a88bf0556 0x133c26984cd0d02))) (q (q (w 0xc0c1b885ef06f2 0x2cc05f85af000a 0x3e06c800f0bbe 0x97c391861b0dfd) (w 0x22fc16bc3830bbe 0x1cfc06c83170bde 0xba40078381068a 0xb8e00285df0606)) (q (w 0x1794175c395117d 0x3c39f80d905c6 0xdd409785ee801f 0x3bc26682870a6a) (w 0x16242ef85af0232 0x15e206cc5d70b7a 0xc4c159859d026a 0x102c21540ef877e)))) (q (q (q (w 0xa1c21982370592 0x6740fa825f068a 0x8fc07785ef05ae 0x16241c185d701b2) (w 0xc0c00285bd073a 0x5042bc40d98bbe 0xc0c09b861b0566 0x52c10f40ef8bbe)) (q (w 0xaac445856f0b3a 0xc0c06c80ef0b5e 0x36600283830bbe 0x3208cc5e5117e) (w 0x65a0fac105020e 0xb2c14482750302 0x65e28484bb0a82 0x22e427e82ff036d))) (q (q (w 0xd740cb853d0802 0x2942de80190bae 0x24c06a807f014e 0x3cc2ce81050b96) (w 0x70a0cbc0fd0b5e 0xeec45c83cb00ce 0xcd419985350802 0x65c0928613099a)) (q (w 0xdf436382e10706 0x22c06a807f0702 0x16bc079859d0126 0xaac452406781fa) (w 0x65e2d785cb0b3a 0x102c17f88b50861 0x11dc45f82c7065e 0x179435b86d90bda))))) (q (q (q (q (w 0x151c04986c700ce 0x41407e8197099e 0x11ec2de406781e6 0x44c1108304832f) (w 0x172c2d780d5116a 0x175c082835d0b3a 0x44a07ec0f301fa 0x22c06a88b50c2e)) (q (w 0x4142ce85cb0122 0x3f42de80f30bae 0x3ce1b7835a8123 0x6404588bf00ce) (w 0x24400c85bd08f6 0xd5c23a87c480cf 0x246033800b0b7a 0x11ec13c83090501))) (q (q (w 0x19e033800b0122 0x1672048c0450685 0xc5207ec5af03ae 0x1792082c5af047e) (w 0xe741a14113827e 0x6de2de88bd08f6 0x2c004813b0ff5 0x1eac17a41c38152)) (q (w 0xd742eb85cb0c36 0x35405481130032 0x19c00486750126 0x2a60db81c301da) (w 0x16f4048c47b0121 0x44e11f826881db 0x6de1df864f0eb9 0x246048836d0b79)))) (q (q (q (w 0x179446082490f4d 0x18aa0e1c59d0bbe 0x241be809300e2 0x4a049c0b70016) (w 0x17b413882470d46 0x70c10d8093072a 0xd74210852f0c96 0x642eb80dd04da)) (q (w 0x2dc2ef85890b3a 0x4e03380a90122 0x4a049c8b510fd 0x14bc32581c30286) (w 0x2dc2eb835d0842 0x167406e826d0032 0x3b403385df0122 0x3ec23d80968027))) (w 0x48c0130b96 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,513460389259165727),(2,14832844914),(7,119859317891186),(8,53174921293816300060066955315917275146),(9,10671513659),(10,227076599054367),(12,1581239),(13,616567892599378012461369319538),(14,123709890470003),(17,1139534413333717165),(18,12323713189484033204241),(20,10035389090458142646279),(21,1360192651186536490),(22,1139547607540383858),(24,136901479833735),(26,4427732017738116595752),(27,138553096126620),(29,8117544776917985763467),(30,7969669030370274263054),(34,119307682406455),(35,120407999996018),(36,986386186137419890),(37,1121511769628016754),(38,86744006640066846743830554),(39,13356289488910333788251),(41,102816686727315),(42,240187269024894923367306575878),(43,10551947467966604615705),(45,37782289463144991978414097),(47,1121517817948250226),(48,1179663),(49,157236269932555),(50,1824115085354983446),(51,1794195),(55,1837521980254421017),(57,6936818045460558168178),(58,9298276030114096889970),(59,45639163565476566330982414),(60,1499200),(61,409871550515642382),(64,66499000698567076326113426),(66,1135044008248418419),(67,118756920647818),(68,954879131560116373),(71,981903480251269235),(72,10671513655),(73,102258943950865),(74,828762947421618314),(75,842260551828660338),(76,981847394889416735),(77,85837127803408787347546131),(78,40686628102166),(79,120960977608818),(88,1139547609688113266),(100,9298140900131283918875),(102,1747465378990456861),(103,76473708689116182483255411),(104,103916131229846),(105,1098993768202395762),(107,124257364500594),(108,75263676028810739181305953),(109,10604380175),(111,1751932692720738310),(112,1824007878944710662),(113,14020088509750865256508),(114,1841989291702673418),(116,6936818045460960821362),(119,119859720740961),(121,1121516713805758488),(122,15033565265),(126,5829873757557524676630),(130,653057683922280478),(132,120410281861234),(134,1441290423586218040),(135,1139547610023657586),(137,1441187618577653777),(138,139100906021032),(139,6899906535768206827634),(140,8265123249050208354418),(141,1017933924792713330),(145,562985691509088304),(149,138553095848011),(151,1585335794821455960),(153,846779546564911218),(171,7084261372213248385050),(176,1013431426690416754),(177,222105711312945),(179,118761551487123),(186,1139547609687761010),(188,136901748514985),(190,120406590677106),(191,1950094376000806926),(193,157792602693688),(194,1135012671697158205),(196,109962371203209),(197,193520556793933),(199,15101075480),(200,15638143161),(201,8080516178031825715357),(203,1491059),(206,1139547609687883890),(209,91284746309637316213325830),(210,110025605586140855578214443),(211,119859249930267),(212,5760432135305891039584357900853274),(213,117279825469335655615569980),(214,68457777311929981572785787904364830769),(215,83566574952471),(216,842273745968218226),(218,15975704609032015052814),(219,37782510941179012280967224),(220,1837662170403053656),(221,102816619323506),(222,120406120915058),(223,136904365760681),(224,1878051628255952970),(226,869297544567668850),(227,3357676757270472679438),(231,1139516821147631788),(232,292766963208503313),(233,120407194779762),(234,8302007660718669905934),(237,9334894775043940933771),(238,139101174407282),(239,6899906529720154505330),(240,11585118260682304167978),(241,36272091640008663909163026),(242,1121499123901980838),(243,1950164201431621646),(244,102816485367922),(245,1139547609016713330),(246,1121512869139505287),(247,102816619585650),(248,100617327632498),(249,102816350888050),(250,120409073868934),(251,819754100241612915),(252,183624549318670),(254,981871590654828571),(255,9335174031757620519084),(257,123708346933398),(258,14020966716625669070901),(259,1139547610090717298),(260,6863013045421294633075),(261,4612208489316584456252),(262,1121502422705283248),(264,1013397336930467974),(266,7121154867514808877195),(267,139104932561077),(268,123709890978009),(271,136903962787921),(274,37782289463144991911305242),(276,9150593983438795243670),(277,562999985160142877),(278,995415378645115026),(279,14698569842),(280,10588994084000791715866),(283,134155586912370),(286,189172077151043598),(288,1116976274834137143),(293,100617461899378),(295,134154512908402),(296,9334894775043940892811),(297,842271545871089778),(298,1859699),(301,134705409843314),(302,75263380822356014283292818),(303,139104933027954),(305,14295916658),(307,1116998273120780440),(311,1103501769634365555),(312,2031731),(317,14161174642),(318,134704335839346),(319,136905641074802),(320,120410080493682),(322,9298280537014675341427),(326,1022419932032450674),(328,12886081585),(330,1121520016971898994),(332,1842040971433844776),(333,136904366006386),(334,119861264588915),(335,120411020378226),(341,1294351),(343,837770146676269171),(345,53332488568849),(346,1139547609621012594),(347,118759537926258),(348,990912325082046578),(352,6936818045460759527558),(353,136904768413849),(354,1121520564580032626),(362,9298280537015010918515),(371,27808651491859996669722653),(373,15101272246),(374,175931524653116),(375,1139547610090455154),(376,10552519497145680912398),(377,128107802738802),(379,23689682966),(380,9187325326602909220978),(381,120407194820742),(382,120411019862130),(384,104576326562183575138156550),(389,846779546565165170),(392,842274297670320242),(396,1139547610761625714),(397,1139547610493157490),(398,120406859235442),(399,1032495794575179479632694444058),(401,139102516559986),(402,68312352300297199169912946),(405,16644489331),(406,120960977641586),(411,436899743470403601),(413,1013430876934668433),(414,16711606425),(415,14295900304),(416,986407079878688882),(419,127556637737075),(420,842273747041992818),(423,1139547610493419634),(424,1121515067424546930),(425,846779546565034098),(426,6899902032168378056819),(428,981904029939548275),(429,120411019985010),(430,105565599793213),(433,9335174018015067472072),(434,2398328957551734112270),(435,120410684883144),(437,986391133402808455),(439,16711884824),(452,76471457997153916479946886),(453,4427619444241717592088),(455,16711885004),(456,14564294809),(461,3481903),(465,105563585749051),(528,129361814882671981649944602),(532,120960977617035),(535,990912328303599755),(540,4206235996809310306322),(567,2031809),(570,12282159242),(574,213863065600054),(596,213856219643910),(597,950361788171845811),(598,216055242899462),(599,213308745809960),(600,222652312666118),(602,224853617901608),(603,292764765326196750),(604,3514655),(605,3547451),(607,3481873),(609,3449113),(610,3547417),(611,3318043),(612,3416349),(613,3547421),(614,3383583),(619,3547423),(621,3187043),(622,3186983),(624,3285347),(627,292766964349485070),(628,990912328639144095),(631,3547439),(634,1116998273120706712),(636,139103053766856),(644,3547457),(645,3285357),(646,139103053611165),(647,3579078226246335963158),(651,3383631),(653,3481935),(654,3514703),(656,190221686366290),(660,1562817794536857656),(663,3514715),(669,986403780672577675),(678,102816283836554),(679,14161502355),(685,360328654200455185),(692,3383659),(710,139104060407989),(711,166038738354190),(765,869297544366366874),(768,1288079525166702614),(771,8264979067335235330075),(778,118759538180246),(781,119857237205085),(785,1288079525166702606),(786,11342766134),(789,100615985512590),(791,1135043461982617785),(795,1288059732078305294),(799,3416445),(800,26390829457430),(803,2398346971950243561486),(805,3514721),(811,4612208486566060326968),(812,235859270705244),(813,3383643),(816,3416379),(818,102814874558598),(819,139103322218696),(820,869297544769192109),(821,1139516821147631770),(826,102815008776326),(830,292766964349452302),(831,102265185861659),(832,3416411),(835,360326455177199633),(843,1139547609688015048),(845,166030215528462),(848,1139544860908855483),(849,9664208945),(853,14094229639),(856,1558296054712229917),(859,123709890977992),(862,869297544030929050),(864,1558314196654088221),(867,14094508182),(871,120410617782426),(872,6973675491067398676618),(875,2213875024314985824270),(878,120960977617100),(879,1441220604597829661),(881,1288079525166702609),(882,12765709902292852490266),(884,3579082731499056414746),(891,136904298954960),(895,3579082731499056414794),(897,1414180314733232159),(903,37782510941179011878084630),(908,14094090375),(909,136905573728425),(910,3394610782210705539094),(916,2744641),(921,14094360711),(925,29319808829428677921341469),(926,1585335794821431325),(929,3579082725447916797974),(934,121510733349021),(935,14496817287),(939,16711753878),(940,14497013895),(942,1441220604597854264),(946,1139547610493149365),(947,1121523865732448457),(948,102816619479187),(953,1139531665762648237),(955,1288059732078313497),(956,130306826453197),(958,869297544769175725),(961,237499880882190),(962,986399382491603098),(968,14496686215),(974,136903694753961),(982,4464548965583463874585),(983,213309618290737),(985,102816485294234),(989,103366643761299),(991,1585403418477600860),(992,1139531116342476954),(995,9298023808193931870364),(1001,14228750535),(1009,105563719991311),(1010,986391134678106271),(1017,183624549400646),(1018,183624549400590),(1019,87420973490319),(1020,986391685037899935),(1025,7969939295830436675730),(1029,1121530463204679852),(1031,990912328639144093),(1034,106114953126033),(1037,199018182041642),(1038,12953313376),(1047,6899906535768945041562),(1050,7121285486749356015784),(1059,101167352037511),(1069,172627352576050),(1076,19193389078),(1077,292764764185214993),(1078,176482018385934),(1079,2398346975798534291481),(1084,4612231007314721120316),(1085,157236270161951),(1087,35738154778641),(1089,138548934615101),(1090,119857236664347),(1093,436899193714614286),(1095,562999983280988174),(1098,1441290429693173816),(1104,1558298803491299357),(1105,98967926169768),(1106,1288061931101593614),(1107,157236269932573),(1112,139104597057717),(1114,1523755),(1116,138548934877277),(1118,2031671),(1119,2031798),(1120,1585386926071619672),(1123,414381195577737230),(1127,14094229654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2524367,get4 s2524367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2524367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2c00482870581 0x2a600985cb01f6 0x23041c183030079 0x2a416485070c96) (w 0x12dc14881350c36 0x1da403c823b02da 0x2442de801900a6 0x177c05c813100b2)) (q (w 0x4c2e580fb00ce 0xe5404340798bca 0x25c098814304e2 0x172c07d800b0172) (w 0xdf2009c0790026 0x1e6056827b072e 0x9ec0b58213049d 0x8cc11c818709ea))) (q (q (w 0x2460f880190142 0x16bc033805b0bbd 0xfac0ba405b8026 0x5ac2e5805b0bde) (w 0x175c12682570376 0x8ec0a68579029e 0x16f40d7886a80b7 0x52400985af00b6)) (q (w 0x5342bc814f0bae 0x244435405b8476 0xd92048c0130b5e 0x99a02ec6a300ba) (w 0x52411d805b0122 0x5342bc814f0bae 0x17b4123805c80b7 0x16bc0d385790b12)))) (q (q (q (w 0xbe202ec0670026 0x1740e88287051e 0x16bc03385cb034e 0x53c2eb81490026) (w 0x16e02d814d0af2 0xd24143819510fd 0x175c02d80f106a6 0x16e0a68579029e)) (q (w 0x175c2c4823f10d5 0x6bc0a68579029e 0x16bc0a4805b0b7a 0x3a42e5405b8026) (w 0x175c0048287051e 0x7442bc405d8032 0x175c00985af029a 0x172c0d3828f0032))) (q (q (w 0x175c03380130b5e 0x36c25b40918032 0x5b411d814d0d46 0x4c048876900a6) (w 0xe22048c0190bae 0x25e005800901e2 0x16bc35180db06c9 0x12a410f80288153)) (q (w 0x12bc2f684bf0332 0x91c269828b02ae 0x1b8c0e88201048a 0x177c03f86a30152) (w 0x69c2e580190bae 0x162403380130b5e 0x17bc04b83eb0af2 0xa60a4814d0122))))) (q (q (q (q (w 0xa42de847b00b5 0x16e1ca82708053 0xa40098067006d 0x19c14e86668123) (w 0x59c19d80918122 0x16e23d85bd00b6 0x64014801302b1 0x25e02d847b0b7a)) (q (w 0xb8420483310d0d 0x25c1cb82030122 0x16f423a805b0af2 0xa4442800b08f6) (w 0x16e03380130b5e 0x1b042f7407980f2 0x1a0445f8395021e 0x642de8057099e))) (q (q (w 0x206a02bc5890bbe 0x392048c303034a 0x152426b812500c6 0x1384285840d0122) (w 0xf141a585230a4a 0x1b0435883af0786 0x16bc442859d00fe 0xc0c00980290b12)) (q (w 0x18e03385df00b6 0x18c29884d7114d 0x19c2d7859d0bbe 0xa603c80130052) (w 0x140426682ab024d 0x7c4119823b0592 0x4c2d780190bae 0x19c04c40638156)))) (q (q (q (w 0x1e600985af0436 0x175c2f7805d1105 0x1e42e5405d8032 0x18c143800901d2) (w 0x6c4146832480f3 0x2ac031807906ba 0x6400980670016 0x12ec0f1827280c7)) (q (w 0x82c374853d06c2 0x17bc02e83bf025e 0x11fc0dd85cb03d6 0x86c03385df00fe) (w 0x9ec01485e503e2 0x21e203cc2b70706 0x8a419185ef00ba 0x9ec05d80790bda))) (q (q (w 0x175c0f880670bbe 0x18c01485e50032 0xdf2031c8bf00bb 0xc3c1d64079815a) (w 0x1d0c26784390d02 0xe1c1df81250e3a 0x7ac2c485ef070a 0xdf4050808d015a)) (q (w 0x16bc2ef807f0706 0x9ec01485e50026 0x175a03fc06300ce 0x67414382bb10de) (w 0x100409783bb0bde 0x143c266859d0a6a 0x1e2046c0a7024a 0x1fc0468589073a)))))) (q (q (q (q (q (w 0x1742de827b00c6 0x4c2d780670bbe 0x1c6a02ec0290bca 0x14f428482c90476) (w 0xa9c30d85d70802 0x97c14382b1022a 0x6741d2800480c7 0x18e1d285ef00c6)) (q (w 0x11f411080650209 0x81417682c902c6 0x202a032c2cb0356 0x1942eb82a30822) (w 0x11fc143849908b6 0x122c12d837a80f3 0x6420d841101b2 0x19942b4804e80ff))) (q (q (w 0x1fc2eb80651106 0xe9423f800f00f2 0x13e20583bf092a 0xa642ce814b0bad) (w 0x5ec2a184db019a 0x67c218816b081a 0x15e42b48283032a 0x3541df83030566)) (q (w 0x116c07182870dca 0xc0c37f8345046e 0xb1406b800f001a 0x14241df83a5009e) (w 0x14d432d853d09ae 0x18c09785370c7e 0x15e44428336809f 0x186c09e81510b5e)))) (q (q (q (w 0xefc01e4063874a 0x67406282ab0bde 0x1406b830301de 0x1df4130807f001e) (w 0x19600c83a50546 0xd44032879d02d5 0x1941c1804e80cb 0x56c096837c80cb)) (q (w 0xa0c40a83fd00c6 0x19a413e82d11146 0xd44249818d02d6 0x13c1c182d3091e) (w 0x4dc401406380ca 0x1eec13e8063028e 0x6340b588a30cd2 0xb4c168848f0926))) (q (q (w 0x194027838306a2 0xc0c04e40638032 0xdec1be82e10142 0x70426740658b5e) (w 0x3042d788690606 0x9c00640798142 0x6c411c837f0086 0x7bc13d834500f2)) (q (w 0x100c26581a8804f 0x14dc29886df0596 0xc7c1d5859d0a06 0xd2414380d5022e) (w 0x17bc1df80270616 0x175c0f780050162 0xd141d280630706 0xb340d687f2804f))))) (q (q (q (q (w 0x14b432d85090a36 0xc3418183a70a62 0xdfc17082e505be 0x8fc1c383850706) (w 0x4d444a4043877e 0xacc29885790a12 0x10c0628303074e 0x8fc131827b068a)) (q (w 0x2c42f783bf0b7a 0xe940138383000a 0x3c03185d70b12 0x60c4344027874a) (w 0x10e05080c300e6 0x10c164886d0361 0x190423e87ae8087 0xc44119816d0142))) (q (q (w 0x10c11d82470486 0xaac09985af050e 0x1d642eb800d03be 0x86c00c81ef056e) (w 0x105413e837a80f3 0x31203fc493091e 0x177c0078063103a 0x2460f9829f06fe)) (q (w 0x9f414186751005 0x1054006848b033e 0x5ac151809105d2 0x2460f981e90f3a) (w 0x51402380ef0bc9 0x24204bc6750506 0x24600c839502aa 0x8bc04cc3070a75)))) (q (q (q (w 0x2442f280630bbe 0xb9420d829b05be 0x22fc0f982e9001a 0x2642ef40918032) (w 0xe441bb85e50a1e 0x2660508383072e 0x174054c5fb1109 0x34129808b00ce)) (q (w 0x1e7403f88348117 0x26445f835104c2 0x2c06282150b3a 0x1fe2d7808b0032) (w 0xe3c2f286cf01dd 0x5ac3ce8377072a 0x6445f80970546 0x19d40e28013001a))) (q (q (w 0x7d418e407f80fe 0x25e063818e8117 0x94c02e80d50151 0x98c116405d801a) (w 0x2441bf83810076 0x17400582a50bf6 0xda01dc07f0116 0xec09080050d42)) (q (w 0x22c048838104fa 0x19ac01b405d80fe 0x22c090803b00ba 0x18c45f403b80fe) (w 0x16bc0a2805d8bca 0x22c2ef80190076 0x15c2f2403b80fe 0x177c00c88bf00c6))))))) (q (q (q (q (q (q (w 0x17202bc5af0b3a 0x199433a8057012e 0x1fc04585df0076 0x15e0be803b8032) (w 0xec17e801905d5 0x17bc15a88bc80bb 0x14d402e85e50e7a 0x15c0508125099a)) (q (w 0x167408582fd0706 0x2400380190b7a 0x15e09080d50076 0xec02b80f9001d) (w 0x16bc081800e80af 0xea02bc03b00ae 0x97445f405d801e 0xc7436780b3017e))) (q (q (w 0x2402b805d045e 0x49201dc0190076 0x131400886370066 0x90429e850909ae) (w 0x9742de85890802 0x28406180b30776 0x8bc18e83b50d9e 0x48417e838300ce)) (q (w 0x32c08884008023 0x134426684c30a6a 0x8fc053886f0eee 0x7bc06182388067) (w 0x1624059871880af 0x35407c859d0066 0x179401d85d70022 0x15c2de82fd0706)))) (q (q (q (w 0x16ba008c22f0d56 0x460de801106d6 0xdcc0b282650921 0xe3c1a783410f8e) (w 0xa1c08e87ad0bda 0x1f943fc87b30b12 0x179401d85d7015e 0xeec04582f30d9e)) (q (w 0x11c1a4822f076a 0x440fa8067001a 0xdec170809c8067 0x16bc062839100af) (w 0x11c17f83490066 0x341dc86cf0142 0x8bc00881f50116 0x86402b401180ce))) (q (q (w 0x441dc83b505fe 0x30c1754033845e 0x4401981f505fa 0x8640b040338142) (w 0x2fc33a84e90d9e 0x4411780330b5e 0x4438c808a8023 0x3441354011845e)) (q (w 0x8e409982330c4a 0xec45f847903de 0x44007800d0bda 0xce1cb83950052) (w 0x15e428f85090225 0x1bdc19883390652 0x142de8303117e 0x1624172807905be))))) (q (q (q (q (w 0x442ef803b0bae 0xdf4131837f05c2 0x52401b40478066 0x4409f810f006f) (w 0x107c08a807480af 0x92c11c81330c4a 0x15c45f821b03de 0x34023803306fe)) (q (w 0xce008800f0052 0x1fcc10f813b0555 0xe9c01e852d0a36 0x2c401385ef077e) (w 0x1417085e5009e 0xdfc1be83450606 0xf600885df0066 0xf445f81ef0c29))) (q (q (w 0x11e008800e807b 0xaac30d88c70b5d 0x6c406a86650cea 0xe0c0278047117e) (w 0x179400885df007a 0xbac08c40338066 0x1ca43fa403d8022 0x50c09c8061112a)) (q (w 0x16f42c480c5047e 0x2bc01b40298052 0x177c37b83310052 0x1482014c0050162) (w 0x100c19a838b06be 0x133434085350316 0x2bc2d78869099e 0xde1df80a1018e)))) (q (q (q (w 0x17bc01b802700c9 0x13c23f80050162 0x22fc00780290bca 0xec2eb8033007a) (w 0x10e2013c0110bbe 0x192c1d3809b0316 0x140c283865b0992 0x167444a88830a02)) (q (w 0xc0c1598579026a 0x8fc1c28387004e 0xefc02780370b12 0x17bc00780290bca) (w 0xf445f847f0162 0x177c01d85d70b7a 0x3e00880050066 0x72c12182470069))) (q (q (w 0xa1c32380430302 0x1cc2c485af0556 0x86c06180b50182 0x175c01980a1001e) (w 0x5dc104400f8076 0x9e11783b48023 0x177a014c0a30961 0x39c2e2403383f2)) (q (w 0xc1c3c240358ba6 0xee13d80d2806f 0xf61bf83590701 0xd02021c39d0161) (w 0x11e1c7804b05b6 0x11ec02281090681 0x15e21284f8809f 0xd3a02ec10704a1)))))) (q (q (q (q (q (w 0x177202bc0b100ae 0x19c00640638c0e 0x172c138800280cb 0x1ce2f684790bbe) (w 0x100a03ac21b0005 0x6e203cc333079a 0x1e412184b500de 0x5cc0b1867c80ff)) (q (w 0x6e2045c2450486 0x141c325807900aa 0x12c4271808b0eba 0xa3c05280e5095a) (w 0xed401b836680ab 0x1fc3ae403781ee 0x32045c5010a6a 0x132048c2b90852))) (q (q (w 0x19fc04088a50776 0x48403580670b3a 0x8bc1f08090812f 0x2d417b87be8133) (w 0xeec3a686c70142 0x8bc39980970122 0x17942e5827100e6 0x26c23c85bc8137)) (q (w 0x8d204dc5d70bda 0xafc05d804909ea 0x12941cb80810da2 0x1de420480990b1a) (w 0x9c36e87330852 0x26c1ea822f013e 0x266090807304e2 0xf441e982190681)))) (q (q (q (w 0x1243178234813b 0x20423a81f10076 0xcb401384290122 0x2641178733013a) (w 0x48403982710136 0xf041734027917e 0x12606f84ae8077 0x49a014c0a50051)) (q (w 0xa3c33e404d809a 0x1984223870280e7 0x21ec18184cf038e 0x177c09085cb0556) (w 0x177c03a85ca8103 0xe74046858880eb 0x39c00280b10706 0x2362de85df0b96))) (q (q (w 0x21bc2c380050085 0x18c2dd802d050e 0x1d2016c075011a 0x14a437240438102) (w 0x188c30083270442 0x172c07385ef0462 0x1c3a03ac5bd0bbe 0x16f42f781b70442)) (q (w 0x177c01680750b96 0x1d602180270102 0x18c2f482250b75 0x10c03a85c90bba) (w 0xb60138081005a 0x82423a803702b9 0x13e419e8067082e 0xb40138121084a))))) (q (q (q (q (w 0x136026859c8087 0xaf40ae40638cfe 0x1d634b843b094a 0x5aa040c3990ecd) (w 0x1d9404084f900ea 0xcf412a81bf0086 0x10e013802d0242 0x4841dd874d00c5)) (q (w 0x19fc45c804c80c7 0x11d4008404d8242 0x152008c06700ca 0xdc00840558146) (w 0x9c2128063009a 0xb42e5804300d6 0x21a4266808a809b 0x139c02a81cd0396))) (q (q (w 0x442c4828f005e 0x1ac10d88b50bde 0x9c021804d0586 0x202008c5cb005a) (w 0xad402b4043884a 0x8bc02f8096809b 0xe641a04055804e 0x192031c2d905b6)) (q (w 0x8bc39980550852 0x179401685cb0022 0x3f202ac1970023 0x17c22d8657043a) (w 0x104c214801b0776 0xbf414f80a1001a 0xa3c033822f06b6 0x21ba02fc04d0bde)))) (q (q (q (w 0xe3c2c486cf01aa 0x17bc147805f073a 0x172c090804d045e 0x4401685bd0236) (w 0x16d2016c02700aa 0x16f2001c5b90006 0x15623d804d8032 0x163c111819b04ed)) (q (w 0x8bc14a804680bf 0x7841498048808f 0x5bc2f7827710b6 0x8f4330822302e2) (w 0x21a4035819b099e 0x6740ba81fe8093 0x1474019406784be 0xb84035869b09da))) (q (q (w 0x89c1b780a106fe 0x140338049014e 0xa024c46f0b96 0x13423d80490032) (w 0xdfc1a687d28007 0x29c079404986fa 0x11ec23780030142 0x35402f85ca80cf)) (q (w 0x8bc031804b0d9e 0x133c26986610736 0xc03580670252 0xe026847b08de) (w 0x12e17784ab040d 0x5d418c8321071d 0xc6c1a7880b059e 0x77412f804b0822)))))))) (q (q (q (q (q (q (w 0x12e23d88bd0032 0xa02001c0030b5d 0x8ac17f85df0202 0x1d3c006819b0566) (w 0x16742f788b9008a 0x4dc00985cb0af2 0x11ec02580030282 0x12e00c85bd0bca)) (q (w 0xe02581450005 0x1fd2025c2db06c5 0xc016404d80c2 0x18e00185d700bf) (w 0x11405880570009 0x11ec2e580630b5e 0xc2eb4057917a 0x104c13f801a80c7))) (q (q (w 0x8bc0e9829f009e 0x167411585df0236 0x17c2d78045026a 0x17bc45a81230d46) (w 0x15c2e5847b0436 0x156a00dc063117a 0x3242d9857d0256 0x8c4178404f8b66)) (q (w 0x13c2d785d703fa 0xc0a9814901b6 0x1bdc1988395021e 0x11ec2e58047000a) (w 0x752027c01b117a 0x16a42e980350fc6 0x140408640358006 0x43c0d78869099a)))) (q (q (q (w 0x11c1ca8035047e 0x162445e847b0b96 0xd62d7801b009e 0x140428b804d0bbd) (w 0xa440c285d70596 0x1bdc19881430272 0x1140878047000a 0x11ec0018035117a)) (q (w 0x12a002c01b0b96 0xb42d2401b85ba 0xb600280030b6e 0xb400180110bad) (w 0x142de40118b5e 0xd5c020800c805b 0xd627c87c1076e 0x17ba020c1b50f05))) (q (q (w 0x1fdc01a829100e6 0x175c17d862b00b2 0xd600985cb0006 0xe4210865900f9) (w 0x18ac1d1861b01aa 0x72435187f7026a 0xe606080130bae 0x10607a80610081)) (q (w 0x1a429783870601 0x35433e84210e76 0x18ac1d1859d0c36 0xe402087f7026a) (w 0x106416185890312 0xd42ef803d05c2 0x5b41578757001a 0xc2eb80c10412))))) (q (q (q (q (w 0x9c400880130b96 0xbea016c5e5005a 0x304117831d0e66 0xa44030807a806b) (w 0xec2ce813501ea 0xd42ef88b50606 0xc2eb80050b7a 0x1794008802d0b96)) (q (w 0x4609c835c800b 0x9e00180270b5d 0x18445a801109cd 0x9c2eb81430522) (w 0x1bda008c0050006 0x1d5c02486b70672 0x19fc1ae8076804f 0x14001814d004e))) (q (q (w 0xaac2d785cb0022 0x12e40124027916a 0x79c015851f09da 0x1bdc19880270af2) (w 0x22d412a80430d6e 0x16bc00280110006 0x53433f40258556 0xa3c43f86d70af2)) (q (w 0x9408788b50bde 0xc2eb8011000a 0x9615585af0b96 0x4600883950009) (w 0x942ef81a703a9 0x142d782ab0022 0x9600281430023 0x1409c835d0125)))) (q (q (q (w 0x15e400880030bae 0x161368003804a 0xa008c2a10005 0x40c00140258552) (w 0xae07f8002804f 0xa016c0fb0005 0x1407540358506 0xe60cf8002800b)) (q (w 0xa01dc2ad0005 0x153c00140418cea 0x11e35e8002808b 0xa024c80f0005) (w 0x14c001404b905e 0x13e2178002809b 0xa029c54d0005 0x64c00140578ed2))) (q (q (w 0x17e0ed800280b3 0xa030c1790005 0xd54001406383ca 0x8e011800280cf) (w 0xa034c66b0005 0x454001406b839e 0x3e007800280e7 0x5aa001c05d0005)) (q (w 0x22c2012c0250076 0xee0b4806b041e 0x7b2008c0110419 0xda4251405d8ee6) (w 0x1ae1bd808f04de 0x2ec02288cf00ad 0x13e402e8064808b 0x85c0b580030036)))))) (q (q (q (q (q (w 0x1dcc1c7400380e6 0xb842ce806b0a1a 0x147c29880331142 0x6cc01a401b8bbe) (w 0x49c28680d5094a 0x6c44584d70b3a 0x11402180030bbe 0x184039821702d6)) (q (w 0x1794155819704aa 0x1064031400384e2 0x16241bf82590586 0x17940dc806f0706) (w 0x47c01880888037 0x94028834d00ca 0xeec45c8049006e 0x7ec22e816b0932))) (q (q (w 0x3543ab801b096a 0x133409481270142 0xa4403082c90a02 0x642eb81cd0396) (w 0x179429e80790ace 0x2d42c440258bde 0x1e40dc806f0036 0x38c2ef401b8bca)) (q (w 0xa6425a802508ba 0x17bc29e85670036 0x175c0e681cb0bca 0x40d140258032) (w 0xe9402c8005032a 0x5c07040018436 0x145c00085df0066 0x6c26384dd0a6a)))) (q (q (q (w 0xa6404181630f5e 0x22540948127052e 0x13bc26b86df0592 0x1842f780250a12) (w 0x600c85d7039a 0xb0c05a841906fd 0xa40944005873a 0x1fc0b1853d09ae)) (q (w 0xbc00285890486 0x18c0268177001a 0x72c0e680010476 0x179400c85d70bde) (w 0x18c00285888003 0xb3414c823b048a 0x6c00a85010596 0x17bc000817f0a7a))) (q (q (w 0xaac13880190bae 0xd9a000c1970006 0xe35b8429009e 0x8c039821702d5) (w 0x87c28f87f4800b 0x16740a6801d03ce 0x3400185df111e 0x17bc1ca80430eb2)) (q (w 0x95400c8061000a 0x4155827100b6 0x102000c5af032e 0x4b4016803d05d2) (w 0x16174803c8007 0x9c0014015801a 0x7dc0b481a08007 0x4c200bc05300ce))))) (q (q (q (q (w 0x4038800d0172 0xcf4025815e8037 0x18ac006806d007e 0x1d3a009c01300c2) (w 0x18ac01083470322 0x1c0048177012a 0x4e0cb80010026 0xb400080c10029)) (q (w 0x65c009802b004e 0x12009c2710002 0xd2002c027005a 0x2fc00240158342) (w 0xec0fb8068800b 0x440b5401d8032 0xe4042801183b2 0x8c02380108047))) (q (q (w 0x50400d832b010a 0x4c0008019003a 0x4c40a080708023 0x4008800b0172) (w 0x6400b40118026 0x4400480070026 0x4e00080410023 0x4c00080050021)) (q (w 0x461088130800b 0xb54142833f0ded 0x2e40084013872a 0x184138400b8016) (w 0x36005800d00be 0xe541bf84150025 0x9c431587f70182 0x140cb800b001a)))) (q (q (w 0xe543c8400b8002 0x2fc098832b001b 0x4600580050002 0x3605e800d0261) (w 0x33c27a87c70029 0x21c01e88470472 0x4e40a18009000e 0x2f4098801f0042)) (w 0x40058011001a 0x14000813f000a 0x3c000800300aa 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h56 h59 h80 h95 h107 h115 h119 h125
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u23 := (R (R (R Z4030 u56 56) u87 87) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u53 := (R (R (R Z4158 u56 56) u117 117) u120 120)
  have good : Claims4 f s2524367 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z1299 18),(R (R (R Z2458 u16 16) u47 47) u64 64),(R u1 Z8 1)⟩,⟨(R u1 Z411 1),(R (R Z1496 u95 95) u125 125),(R u59 Z3074 59),(R u1 Z411 1)⟩,⟨Z659,(R u39 Z1854 39),Z3614,Z659⟩,⟨(R u18 Z981 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3919,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z127 65),(R u59 Z1351 59),(R u119 (R u115 Z2639 115) 119),(R u65 Z127 65)⟩,⟨Z512,Z1527,(R (R Z3225 u125 125) u128 128),Z512⟩,⟨Z724,(R u98 Z1948 98),Z3697,Z724⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),Z2266,Z3959,(R (R (R Z1072 u81 81) u87 87) u117 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1401,(R (R (R Z2802 u114 114) u117 117) u120 120),(R u65 Z233 65)⟩,⟨(R u107 Z557 107),Z1551,Z3399,(R u107 Z557 107)⟩,⟨(R u80 Z811 80),(R (R Z2061 u103 103) u120 120),Z3771,(R u80 Z811 80)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2333,Z4048,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R u39 (R u23 Z310 23) 39),Z1439,Z2992,(R u39 (R u23 Z310 23) 39)⟩,⟨Z631,Z1746,Z3498,Z631⟩,⟨(R u18 Z891 18),(R u34 Z2125 34),Z3874,(R u18 Z891 18)⟩,⟨Z1236,Z2365,Z4131,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1316 82),(R (R Z2482 u111 111) u128 128),(R u65 Z25 65)⟩,⟨(R u65 Z441 65),Z1501,Z3117,(R u65 Z441 65)⟩,⟨Z665,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3619,Z665⟩,⟨(R u82 Z999 82),Z2242,(R (R Z3936 u56 56) u120 120),(R u82 Z999 82)⟩⟩,⟨⟨Z146,Z1369,(R (R Z2699 u114 114) u120 120),Z146⟩,⟨Z539,Z1532,Z3317,Z539⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3733,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1088 18),(R Z2298 u47 47),Z3966,(R u18 Z1088 18)⟩⟩,⟨⟨Z244,Z1421,Z2946,Z244⟩,⟨Z574,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3452,Z574⟩,⟨(R u80 Z816 80),Z2083,Z3809,(R u80 Z816 80)⟩,⟨Z1182,Z2341,Z4056,Z1182⟩⟩,⟨⟨(R u39 (R u23 Z319 23) 39),Z1445,Z2998,(R u39 (R u23 Z319 23) 39)⟩,⟨Z637,(R u115 (R u107 Z1792 107) 115),Z3538,Z637⟩,⟨(R u82 Z910 82),(R u98 Z2148 98),Z3881,(R u82 Z910 82)⟩,⟨Z1268,Z2370,Z4140,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1325 82),(R u119 (R u115 Z2621 115) 119),(R u1 Z89 1)⟩,⟨(R u65 Z449 65),Z1507,(R Z3121 u123 123),(R u65 Z449 65)⟩,⟨Z690,(R u34 Z1917 34),Z3639,Z690⟩,⟨(R u82 Z1011 82),(R u107 Z2253 107),Z3940,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1389 u95 95) u123 123),(R (R (R u53 Z2726 53) u55 55) u61 61),(R u1 Z200 1)⟩,⟨Z546,Z1536,Z3325,Z546⟩,⟨(R (R Z776 u95 95) u111 111),Z2011,Z3741,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1107 82),Z2309,Z3979,(R u82 Z1107 82)⟩⟩,⟨⟨Z287,Z1426,(R (R Z2959 u123 123) u125 125),Z287⟩,⟨(R u80 Z598 80),(R u80 Z1646 80),Z3463,(R u80 Z598 80)⟩,⟨(R u80 Z820 80),(R u107 Z2094 107),Z3848,(R u80 Z820 80)⟩,⟨(R u23 Z1190 23),Z2356,Z4064,(R u23 Z1190 23)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R (R Z1469 u31 31) u61 61),(R Z3015 u114 114),(R (R Z349 u87 87) u103 103)⟩,⟨Z650,(R u98 Z1827 98),Z3553,Z650⟩,⟨(R u23 Z934 23),(R u98 Z2158 98),Z3901,(R u23 Z934 23)⟩,⟨Z1277,Z2376,Z4165,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1337,(R u115 Z2630 115),(R u65 Z117 65)⟩,⟨Z459,Z1515,(R (R Z3200 u61 61) u64 64),Z459⟩,⟨(R u80 Z701 80),(R u98 Z1936 98),Z3682,(R u80 Z701 80)⟩,⟨(R u23 Z1037 23),(R u107 Z2257 107),Z3951,(R u23 Z1037 23)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1393 u95 95) u123 123),(R (R Z2779 u50 50) u56 56),(R u65 Z225 65)⟩,⟨(R u107 Z551 107),Z1541,Z3337,(R u107 Z551 107)⟩,⟨(R u80 Z807 80),Z2052,Z3762,(R u80 Z807 80)⟩,⟨(R u82 Z1115 82),(R (R Z2328 u111 111) u125 125),Z4040,(R u82 Z1115 82)⟩⟩,⟨⟨Z300,Z1430,(R (R Z2964 u123 123) u125 125),Z300⟩,⟨Z622,(R u98 Z1735 98),Z3488,Z622⟩,⟨(R u80 Z824 80),(R u107 Z2106 107),Z3861,(R u80 Z824 80)⟩,⟨(R (R Z1231 u87 87) u120 120),Z2361,Z4077,(R (R Z1231 u87 87) u120 120)⟩⟩,⟨⟨Z353,Z1478,(R u63 (R u59 Z3025 59) 63),Z353⟩,⟨Z654,(R u98 Z1839 98),Z3591,Z654⟩,⟨(R (R Z964 u81 81) u87 87),(R u107 Z2205 107),(R (R Z3914 u56 56) u120 120),(R (R Z964 u81 81) u87 87)⟩,⟨(R Z1286 u81 81),Z2380,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1302 18),(R (R (R Z2459 u16 16) u47 47) u64 64),(R u1 Z9 1)⟩,⟨(R u1 Z417 1),(R (R Z1497 u95 95) u125 125),(R u59 Z3075 59),(R u1 Z417 1)⟩,⟨Z660,(R u53 (R u39 Z1866 39) 53),Z3615,Z660⟩,⟨(R u18 Z982 18),Z2223,Z3924,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u59 Z1356 59),(R (R u115 Z2644 115) u123 123),(R u65 Z128 65)⟩,⟨Z513,Z1528,(R (R Z3226 u125 125) u128 128),Z513⟩,⟨(R (R Z746 u16 16) u47 47),(R u98 Z1949 98),Z3703,(R (R Z746 u16 16) u47 47)⟩,⟨(R u18 Z1081 18),Z2275,Z3960,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1406,Z2912,(R u65 Z237 65)⟩,⟨(R u107 Z558 107),Z1552,Z3434,(R u107 Z558 107)⟩,⟨(R u80 Z812 80),(R (R Z2062 u103 103) u120 120),Z3774,(R u80 Z812 80)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2336,Z4049,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨(R u39 Z315 39),Z1440,Z2994,(R u39 Z315 39)⟩,⟨Z632,(R (R (R Z1770 u33 33) u43 43) u51 51),Z3500,Z632⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2131 34),Z3875,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1259 u17 17),Z2367,Z4132,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1319 82),Z2488,(R u65 Z28 65)⟩,⟨(R u65 Z443 65),Z1502,(R (R Z3118 u123 123) u128 128),(R u65 Z443 65)⟩,⟨Z666,(R (R (R Z1904 u97 97) u103 103) u117 117),Z3620,Z666⟩,⟨(R u82 Z1007 82),(R Z2247 u43 43),Z3937,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z189 u66 66),Z1370,(R (R (R u53 Z2721 53) u55 55) u61 61),(R Z189 u66 66)⟩,⟨Z541,Z1533,Z3318,Z541⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3735,(R (R Z750 u31 31) u47 47)⟩,⟨(R u18 Z1089 18),(R (R Z2299 u47 47) u61 61),Z3971,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z270 u2 2),Z1423,Z2947,(R Z270 u2 2)⟩,⟨(R Z588 u16 16),(R (R (R Z1630 u16 16) u31 31) u64 64),Z3458,(R Z588 u16 16)⟩,⟨(R u80 Z817 80),(R (R Z2088 u33 33) u43 43),Z3814,(R u80 Z817 80)⟩,⟨(R u23 Z1184 23),Z2342,(R (R Z4061 u56 56) u120 120),(R u23 Z1184 23)⟩⟩,⟨⟨(R u39 (R u23 Z320 23) 39),Z1446,Z3003,(R u39 (R u23 Z320 23) 39)⟩,⟨Z643,(R u34 Z1800 34),Z3540,Z643⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2151 98),Z3895,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1271,Z2371,(R (R Z4162 u56 56) u120 120),Z1271⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1329 82),(R u115 Z2623 115),(R u1 Z100 1)⟩,⟨(R u65 Z450 65),Z1509,(R (R Z3122 u123 123) u128 128),(R u65 Z450 65)⟩,⟨(R Z694 u16 16),(R u34 Z1918 34),Z3641,(R Z694 u16 16)⟩,⟨Z1021,(R u107 Z2254 107),Z3944,Z1021⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1390 u95 95) u123 123),Z2753,(R u1 Z205 1)⟩,⟨(R u107 Z547 107),Z1538,Z3327,(R u107 Z547 107)⟩,⟨(R u80 Z804 80),(R u39 Z2013 39),Z3756,(R u80 Z804 80)⟩,⟨(R u82 Z1109 82),(R (R Z2323 u111 111) u125 125),Z3980,(R u82 Z1109 82)⟩⟩,⟨⟨Z293,Z1427,(R (R Z2960 u123 123) u125 125),Z293⟩,⟨(R u80 Z604 80),(R u80 Z1649 80),Z3464,(R u80 Z604 80)⟩,⟨(R u80 Z821 80),Z2096,Z3849,(R u80 Z821 80)⟩,⟨Z1222,Z2357,Z4069,Z1222⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),(R (R Z1470 u31 31) u61 61),(R Z3016 u114 114),(R (R Z350 u87 87) u103 103)⟩,⟨Z651,(R u98 Z1828 98),Z3560,Z651⟩,⟨(R (R Z941 u17 17) u51 51),(R u98 Z2160 98),Z3902,(R (R Z941 u17 17) u51 51)⟩,⟨Z1280,Z2377,Z4166,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1341,(R u119 (R u115 Z2632 115) 119),(R u65 Z118 65)⟩,⟨Z460,Z1516,(R (R Z3201 u61 61) u64 64),Z460⟩,⟨(R u80 Z709 80),(R u98 Z1937 98),Z3684,(R u80 Z709 80)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R u107 Z2258 107),Z3952,(R u53 (R u23 Z1038 23) 53)⟩⟩,⟨⟨(R u65 Z226 65),Z1394,Z2799,(R u65 Z226 65)⟩,⟨(R u107 Z554 107),Z1542,Z3339,(R u107 Z554 107)⟩,⟨(R u80 Z808 80),Z2055,Z3763,(R u80 Z808 80)⟩,⟨(R u82 Z1119 82),Z2329,Z4041,(R u82 Z1119 82)⟩⟩,⟨⟨(R u39 Z307 39),Z1433,Z2965,(R u39 Z307 39)⟩,⟨Z625,(R u98 Z1736 98),Z3489,Z625⟩,⟨(R u80 Z825 80),Z2109,Z3866,(R u80 Z825 80)⟩,⟨(R (R Z1232 u87 87) u120 120),Z2362,Z4078,(R (R Z1232 u87 87) u120 120)⟩⟩,⟨⟨(R Z378 u16 16),Z1479,(R u63 (R u59 Z3031 59) 63),(R Z378 u16 16)⟩,⟨Z656,(R u98 Z1840 98),Z3595,Z656⟩,⟨Z970,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3916,Z970⟩,⟨Z1288,Z2381,Z1288,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1303 18),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z423 1),(R (R Z1499 u95 95) u125 125),(R u59 Z3081 59),(R u1 Z423 1)⟩,⟨Z663,(R u39 Z1867 39),Z3617,Z663⟩,⟨(R u82 Z997 82),Z2236,Z3930,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u59 Z1357 59),(R u115 Z2681 115),(R u65 Z129 65)⟩,⟨Z517,Z1529,(R (R Z3227 u125 125) u128 128),Z517⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1955,Z3706,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1083 18),Z2276,Z3964,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1411,(R u59 Z2916 59),(R u65 Z238 65)⟩,⟨Z559,Z1617,Z3439,Z559⟩,⟨(R u80 Z813 80),Z2064,Z3801,(R u80 Z813 80)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2338,Z4050,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨(R u23 Z317 23),Z1441,Z2995,(R u23 Z317 23)⟩,⟨Z633,(R u115 (R u107 Z1780 107) 115),Z3505,Z633⟩,⟨(R u82 Z906 82),(R u34 Z2132 34),Z3878,(R u82 Z906 82)⟩,⟨Z1262,Z2368,(R (R Z4137 u56 56) u120 120),Z1262⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1322 82),(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z446 65),Z1503,(R (R Z3119 u123 123) u128 128),(R u65 Z446 65)⟩,⟨Z669,Z1905,Z3632,Z669⟩,⟨(R u82 Z1009 82),(R u107 Z2250 107),Z3938,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1375,(R (R (R u53 Z2722 53) u55 55) u61 61),(R Z191 u66 66)⟩,⟨(R u107 Z542 107),Z1534,Z3319,(R u107 Z542 107)⟩,⟨(R u80 Z751 80),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3738,(R u80 Z751 80)⟩,⟨(R u18 Z1095 18),(R (R Z2300 u47 47) u61 61),Z3972,(R u18 Z1095 18)⟩⟩,⟨⟨Z276,Z1424,Z2948,Z276⟩,⟨(R Z590 u16 16),(R (R (R Z1631 u16 16) u31 31) u64 64),Z3460,(R Z590 u16 16)⟩,⟨(R u80 Z818 80),(R u107 Z2091 107),Z3823,(R u80 Z818 80)⟩,⟨(R u23 Z1187 23),Z2343,Z4062,(R u23 Z1187 23)⟩⟩,⟨⟨Z328,Z1447,Z3004,Z328⟩,⟨Z645,(R u34 Z1810 34),Z3542,Z645⟩,⟨Z917,(R u98 Z2154 98),Z3896,Z917⟩,⟨Z1273,Z2374,(R (R Z4163 u56 56) u120 120),Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1331 82),(R u119 (R u115 Z2626 115) 119),(R u1 Z102 1)⟩,⟨(R u65 Z452 65),Z1510,Z3177,(R u65 Z452 65)⟩,⟨(R Z695 u16 16),(R u34 Z1924 34),Z3644,(R Z695 u16 16)⟩,⟨Z1023,(R u107 Z2255 107),Z3945,Z1023⟩⟩,⟨⟨(R u1 Z211 1),(R Z1391 u123 123),(R u53 Z2761 53),(R u1 Z211 1)⟩,⟨(R u107 Z548 107),Z1539,Z3328,(R u107 Z548 107)⟩,⟨(R u80 Z805 80),(R u39 Z2016 39),Z3758,(R u80 Z805 80)⟩,⟨(R u82 Z1113 82),(R (R Z2325 u111 111) u125 125),Z4034,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z294 u66 66),Z1428,(R (R Z2961 u123 123) u125 125),(R Z294 u66 66)⟩,⟨Z618,(R (R Z1654 u95 95) u128 128),Z3465,Z618⟩,⟨(R u80 Z822 80),(R u107 Z2102 107),Z3850,(R u80 Z822 80)⟩,⟨Z1225,Z2358,Z4070,Z1225⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),(R (R Z1471 u31 31) u61 61),(R Z3017 u114 114),(R (R Z351 u87 87) u103 103)⟩,⟨Z652,(R u98 Z1829 98),Z3561,Z652⟩,⟨(R u115 Z952 115),(R u98 Z2163 98),Z3908,(R u115 Z952 115)⟩,⟨(R Z1282 u81 81),Z2378,Z4167,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u59 Z1345 59),(R u119 (R u115 Z2633 115) 119),(R u65 Z125 65)⟩,⟨(R Z509 u66 66),Z1519,Z3222,(R Z509 u66 66)⟩,⟨(R u80 Z713 80),(R u98 Z1942 98),Z3686,(R u80 Z713 80)⟩,⟨(R u53 Z1043 53),(R u107 Z2259 107),(R (R Z3957 u56 56) u120 120),(R u53 Z1043 53)⟩⟩,⟨⟨(R u65 Z231 65),Z1395,(R (R (R Z2800 u114 114) u117 117) u120 120),(R u65 Z231 65)⟩,⟨Z555,Z1546,Z3375,Z555⟩,⟨(R u80 Z809 80),(R (R Z2058 u103 103) u120 120),Z3764,(R u80 Z809 80)⟩,⟨(R u82 Z1120 82),Z2331,(R (R Z4046 u56 56) u120 120),(R u82 Z1120 82)⟩⟩,⟨⟨(R u23 Z308 23),Z1436,Z2972,(R u23 Z308 23)⟩,⟨Z628,(R u98 Z1739 98),Z3495,Z628⟩,⟨(R u80 Z826 80),(R Z2115 u97 97),Z3868,(R u80 Z826 80)⟩,⟨(R (R Z1233 u87 87) u120 120),Z2363,Z4124,(R (R Z1233 u87 87) u120 120)⟩⟩,⟨⟨Z402,Z1490,(R u59 (R (R Z3042 u43 43) u51 51) 59),Z402⟩,⟨Z657,Z1850,Z3596,Z657⟩,⟨(R u18 Z971 18),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3917,(R u18 Z971 18)⟩,⟨(R u18 Z1293 18),Z2435,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1305 18),(R u80 Z2474 80),(R u65 Z24 65)⟩,⟨(R u1 Z426 1),Z1500,Z3111,(R u1 Z426 1)⟩,⟨Z664,Z1887,Z3618,Z664⟩,⟨(R u82 Z998 82),Z2241,Z3931,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u59 Z1361 59),(R u115 Z2682 115),(R u65 Z130 65)⟩,⟨Z518,Z1530,(R Z3229 u128 128),Z518⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u39 Z1962 39),Z3726,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1087 18),(R (R Z2297 u47 47) u61 61),Z3965,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1413,(R u59 Z2928 59),(R u65 Z239 65)⟩,⟨Z565,(R (R Z1628 u31 31) u64 64),Z3447,Z565⟩,⟨(R u80 Z815 80),Z2070,Z3803,(R u80 Z815 80)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2339,Z4055,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u39 Z318 39),Z1443,Z2997,(R u39 Z318 39)⟩,⟨Z634,(R u107 Z1781 107),Z3536,Z634⟩,⟨(R u82 Z907 82),(R u98 Z2145 98),Z3879,(R u82 Z907 82)⟩,⟨Z1265,Z2369,Z4139,Z1265⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1323 82),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z88⟩,⟨(R u65 Z447 65),Z1504,(R (R Z3120 u123 123) u128 128),(R u65 Z447 65)⟩,⟨Z670,(R u34 Z1906 34),Z3633,Z670⟩,⟨(R u82 Z1010 82),(R u107 Z2252 107),Z3939,(R u82 Z1010 82)⟩⟩,⟨⟨Z194,Z1381,(R (R (R u53 Z2724 53) u55 55) u61 61),Z194⟩,⟨(R u107 Z545 107),Z1535,Z3321,(R u107 Z545 107)⟩,⟨(R u80 Z752 80),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3739,(R u80 Z752 80)⟩,⟨(R u82 Z1103 82),(R (R Z2302 u47 47) u61 61),(R (R Z3977 u56 56) u120 120),(R u82 Z1103 82)⟩⟩,⟨⟨Z281,Z1425,Z2958,Z281⟩,⟨(R u80 Z597 80),(R u80 Z1644 80),Z3462,(R u80 Z597 80)⟩,⟨(R u80 Z819 80),(R u107 Z2093 107),Z3830,(R u80 Z819 80)⟩,⟨(R u23 Z1188 23),Z2345,Z4063,(R u23 Z1188 23)⟩⟩,⟨⟨Z331,Z1455,(R Z3013 u114 114),Z331⟩,⟨Z647,(R u98 Z1826 98),Z3543,Z647⟩,⟨(R u23 Z922 23),(R u98 Z2157 98),Z3897,(R u23 Z922 23)⟩,⟨Z1274,Z2375,(R (R Z4164 u56 56) u120 120),Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1332 82),(R u119 (R u115 Z2627 115) 119),(R u1 Z103 1)⟩,⟨Z455,Z1513,Z3195,Z455⟩,⟨(R u80 Z700 80),(R u98 Z1932 98),Z3680,(R u80 Z700 80)⟩,⟨(R u53 Z1032 53),(R u107 Z2256 107),Z3946,(R u53 Z1032 53)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1392 u95 95) u123 123),(R u53 Z2762 53),(R u65 Z221 65)⟩,⟨Z550,Z1540,Z3335,Z550⟩,⟨(R u80 Z806 80),(R u39 Z2020 39),Z3759,(R u80 Z806 80)⟩,⟨(R u82 Z1114 82),(R (R Z2326 u111 111) u125 125),Z4035,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z295 u66 66),Z1429,(R Z2962 u123 123),(R Z295 u66 66)⟩,⟨Z621,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3467,Z621⟩,⟨(R u80 Z823 80),(R u107 Z2103 107),Z3854,(R u80 Z823 80)⟩,⟨(R (R Z1230 u87 87) u120 120),Z2359,(R (R Z4075 u56 56) u120 120),(R (R Z1230 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R Z1473 u31 31) u61 61),(R u63 (R u59 Z3019 59) 63),(R (R Z352 u87 87) u103 103)⟩,⟨Z653,(R u98 Z1836 98),Z3589,Z653⟩,⟨(R u115 Z963 115),(R u107 Z2200 107),Z3909,(R u115 Z963 115)⟩,⟨(R Z1285 u81 81),Z2379,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u59 Z1350 59),(R u115 Z2636 115),(R u65 Z126 65)⟩,⟨(R Z511 u66 66),Z1520,(R (R Z3224 u125 125) u128 128),(R Z511 u66 66)⟩,⟨Z722,(R u98 Z1943 98),Z3688,Z722⟩,⟨Z1057,Z2261,Z3958,Z1057⟩⟩,⟨⟨(R u65 Z232 65),Z1400,(R (R (R Z2801 u114 114) u117 117) u120 120),(R u65 Z232 65)⟩,⟨(R u107 Z556 107),Z1547,Z3395,(R u107 Z556 107)⟩,⟨(R u80 Z810 80),(R (R Z2060 u103 103) u120 120),Z3765,(R u80 Z810 80)⟩,⟨Z1126,Z2332,Z4047,Z1126⟩⟩,⟨⟨(R u39 Z309 39),Z1438,(R Z2989 u50 50),(R u39 Z309 39)⟩,⟨Z630,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3496,Z630⟩,⟨(R u80 Z829 80),(R u34 Z2119 34),Z3873,(R u80 Z829 80)⟩,⟨Z1235,Z2364,(R (R Z4129 u56 56) u120 120),Z1235⟩⟩,⟨⟨Z406,(R (R Z1495 u95 95) u125 125),Z3071,Z406⟩,⟨Z658,Z1852,Z3613,Z658⟩,⟨(R u18 Z972 18),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3918,(R u18 Z972 18)⟩,⟨(R u18 Z1297 18),(R (R Z2456 u47 47) u64 64),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
